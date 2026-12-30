// 그림자 광산 세계 서버: 게임 페이지를 내보내고, /ws 로 접속한 플레이어들이 같은 세계를 함께 쓰게 합니다.
// 광석·나무, 몬스터(추격 괴물 포함), 낮과 밤, 지옥 포탈은 서버가 하나만 들고 있고 모두에게 똑같이 보냅니다.
// 재난(운석·쓰나미·화산)과 보스 공격도 서버가 정해서 모두에게 같은 때, 같은 자리로 보냅니다.
// 가방·무기·갑옷·체력·목마름은 각자의 브라우저가 관리합니다.
const http = require("http");
const fs = require("fs");
const path = require("path");
const crypto = require("crypto");
const { WebSocketServer } = require("ws");

const PORT = Number(process.env.PORT) || 8080;
const PUBLIC = path.join(__dirname, "public");
const MAX_PLAYERS = Number(process.env.MAX_PLAYERS) || 30;
const DEBUG = process.env.DEBUG === "1"; // 시험용: 재난·보스를 바로 부르는 메시지 허용

const TYPES = { ".html": "text/html; charset=utf-8", ".js": "text/javascript", ".css": "text/css", ".png": "image/png", ".ico": "image/x-icon" };

const server = http.createServer((req, res) => {
  let url;
  try { url = new URL(req.url, "http://x"); } catch { res.writeHead(400); return res.end(); }
  if (url.pathname === "/healthz") { res.writeHead(200, { "content-type": "text/plain" }); return res.end("ok"); }
  let file;
  try { file = path.normalize(path.join(PUBLIC, decodeURIComponent(url.pathname))); } catch { res.writeHead(400); return res.end(); }
  if (file.includes("\0")) { res.writeHead(400); return res.end(); } // 널 문자(%00)가 든 주소는 파일을 읽을 때 예외가 나 서버가 꺼져요
  if (!file.startsWith(PUBLIC)) { res.writeHead(403); return res.end(); }
  if (url.pathname.endsWith("/")) file = path.join(file, "index.html");
  fs.readFile(file, (err, buf) => {
    if (err) { res.writeHead(404, { "content-type": "text/plain" }); return res.end("not found"); }
    res.writeHead(200, { "content-type": TYPES[path.extname(file)] || "application/octet-stream", "cache-control": "no-cache" });
    res.end(buf);
  });
});

const players = new Map(); // id -> { ws, alive, ready, x, z, ry, h, w, sw, look, name, act }
function send(p, msg) { if (p.ws.readyState === 1) p.ws.send(JSON.stringify(msg)); }
function broadcast(msg, filter) {
  const s = JSON.stringify(msg);
  for (const p of players.values()) if (p.ws.readyState === 1 && (!filter || filter(p))) p.ws.send(s);
}

// ===== 세계 =====
const R = Math.random, rnd = () => R() * 160 - 80;
const r2 = (v) => Math.round(v * 100) / 100;
const KINDS = {
  boar: { n: "멧돼지", hp: 60, atk: 10, sp: 3, s: 1 },
  mage: { n: "마법사", hp: 50, atk: 16, sp: 2, s: 1 },
  cham: { n: "카멜레온", hp: 45, atk: 8, sp: 8, s: 1 },
  beast: { n: "뿔 수인", hp: 1000, atk: 58, sp: 3.5, s: 1.8 },
  stalker: { n: "추격 괴물", hp: null, atk: 45, sp: 4.2, s: 2.2 }, // 체력 없음: 못 이김
  boss: { n: "바위 거인", hp: 3000, atk: 40, sp: 2.6, s: 3 }, // 보스: 밤마다 깨어나고, 함께 잡으면 모두 보상
  dragon: { n: "지옥 불꽃 드래곤", hp: 10000, atk: 70, sp: 3.4, s: 3.2 }, // 더 강한 보스: 지옥에 살고, 쓰러지면 3분 뒤 다시 나타남
};
const VOLC = { x: 60, z: -60 }; // 화산 위치 (화면과 같은 값)
const T0 = Date.now();
const worldTime = () => 60 + (Date.now() - T0) / 1000;

const nodes = [];
const NODE_HP = { diablock: 5 }, nodeHp = (t) => NODE_HP[t] || 3;
function addNode(type, hell) { nodes.push({ id: nodes.length, type, hell, x: r2(hell ? rnd() / 2 : rnd()), z: r2(hell ? rnd() / 2 : rnd()), hp: nodeHp(type) }); }
for (let i = 0; i < 60; i++) addNode("wood", false);
for (const [t, n] of [["stone", 20], ["coal", 14], ["iron", 14], ["gold", 8], ["dia", 3]]) for (let i = 0; i < n; i++) addNode(t, false);
for (let i = 0; i < 8; i++) addNode("diablock", false);
for (let i = 0; i < 10; i++) addNode("master", true);
const nodeMsg = (n) => [n.id, n.type, n.hell ? 1 : 0, n.x, n.z, n.hp];

let mobN = 0;
const mobs = new Map();
const mobMsg = (m) => [m.id, m.k, r2(m.x), r2(m.z), m.hp, m.hell ? 1 : 0];
function spawnMob(k, x, z, hell = false) {
  const K = KINDS[k], m = { id: ++mobN, k, x, z, ry: 0, hp: K.hp, cd: 0, hell, cast: 0 };
  if (k === "boss" || k === "dragon") { m.dmgBy = new Map(); m.slamCd = 4; m.fireCd = 3; }
  mobs.set(m.id, m);
  broadcast({ t: "mob", m: mobMsg(m) });
  return m;
}
const spawnSmall = () => spawnMob(["boar", "mage", "cham"][(R() * 3) | 0], rnd(), rnd());
for (let i = 0; i < 14; i++) spawnSmall();
const stalker = spawnMob("stalker", 55, 55);
let stime = 0, gone = false, portal = null; // portal: {x,z,until}
let bossNight = false, dragonNext = 0;
const clampW = (v) => Math.max(-90, Math.min(90, v));
const isNight = () => Math.sin(worldTime() * Math.PI / 90) < 0; // 화면과 같은 낮밤 계산
// 보스 보상: 한 번이라도 때린 사람 모두 받고, 가장 많이 때린 사람은 더 받음
const REWARD = {
  boss: { all: [["gold", 5], ["dia", 3], ["gbody", 1]], top: [["dia", 2]], txt: "바위 거인의 몸·다이아 광석 3개·금 5개", topTxt: "다이아 2개" },
  dragon: { all: [["master", 3], ["dia", 5], ["dhorn", 1]], top: [["master", 2], ["dia", 3]], txt: "청록색 드래곤의 뿔·마스터광석 3개·다이아 광석 5개", topTxt: "마스터광석 2개·다이아 3개" },
};
function bossReward(mob) {
  const rw = REWARD[mob.k];
  let top = null, tv = 0;
  for (const [pid, v] of mob.dmgBy) {
    if (v > tv) { tv = v; top = pid; }
    const p = players.get(pid);
    if (p) for (const [k, n] of rw.all) send(p, { t: "got", k, n });
  }
  const tp = players.get(top);
  if (tp) for (const [k, n] of rw.top) send(tp, { t: "got", k, n });
  broadcast({ t: "say", s: `🏆 ${KINDS[mob.k].n}을(를) 쓰러뜨렸어요! 함께한 ${mob.dmgBy.size}명 모두 ${rw.txt}` + (tp ? `, 최고 공격 ${tp.name}님은 ${rw.topTxt} 더!` : "") });
}

// ===== 위험 지역: 빨간 원으로 예고한 뒤, 시간이 되면 원 안의 모두에게 피해 =====
const hazards = [];
const inW = (w) => (p) => p.ready && p.h === w;
function hazard(x, z, r, delay, atk, n, w, k) {
  x = clampW(x); z = clampW(z);
  hazards.push({ x, z, r, at: Date.now() + delay, atk, n, w, k });
  broadcast({ t: "warn", x: r2(x), z: r2(z), r, d: delay, k }, inW(w));
}
function castAnim(m) { broadcast({ t: "slam", id: m.id }, inW(m.hell ? 1 : 0)); }

// ===== 재난: 일반 세계에 있는 사람이 있을 때, 매초 0.1% 확률로 하나씩 =====
let disaster = null; // { k, until }
let tsunami = null; // { dx, dz, t0, sp, done:Set }
let erupt = null; // { until, next }
const DIRN = { "1,0": "서", "-1,0": "동", "0,1": "북", "0,-1": "남" }; // 파도가 오는 방향
function startDisaster(k, live) {
  const now = Date.now();
  if (k === "meteor") {
    disaster = { k, until: now + 9000 };
    sayNormal("☄️ 운석이 떨어져요! 빨간 원 밖으로 피하세요!");
    broadcast({ t: "disaster", k }, inNormal);
    for (let i = 0; i < 7; i++) setTimeout(() => {
      const ps = [...players.values()].filter(inNormal);
      if (!ps.length) return;
      const p = ps[(R() * ps.length) | 0], a = R() * 6.283, d = R() * 9;
      hazard(p.x + Math.cos(a) * d, p.z + Math.sin(a) * d, 6, 3000, 80, "운석", 0, "meteor");
    }, i * 700);
  } else if (k === "tsunami") {
    const [dx, dz] = [[1, 0], [-1, 0], [0, 1], [0, -1]][(R() * 4) | 0];
    tsunami = { dx, dz, t0: now + 6000, sp: 9, done: new Set() };
    disaster = { k, until: now + 6000 + 230 / 9 * 1000 };
    broadcast({ t: "tsunami", dx, dz, in: 6000, sp: 9 }, inNormal);
    sayNormal(`🌊 ${DIRN[dx + "," + dz]}쪽에서 쓰나미가 몰려와요! 화산 위로 올라가면 안전해요!`);
  } else if (k === "volcano") {
    erupt = { until: now + 15000, next: now };
    disaster = { k, until: now + 16000 };
    broadcast({ t: "erupt", d: 15000 }, inNormal);
    sayNormal("🌋 화산이 폭발했어요! 화산에서 멀리 떨어지세요!");
  }
}

// ===== 플레이어 =====
const LOOK_KEYS = ["성별", "피부", "머리모양", "머리색", "옷색", "바지색", "모자", "안경", "등", "펫", "펫장식"];
const num = (v, lo, hi, d = 0) => (typeof v === "number" && Number.isFinite(v) ? Math.max(lo, Math.min(hi, v)) : d);
function cleanLook(l) {
  const o = {};
  if (l && typeof l === "object") for (const k of LOOK_KEYS) o[k] = Math.round(num(l[k], 0, 15));
  return o;
}
const cleanName = (s) => (typeof s === "string" ? s.replace(/[\u0000-\u001f\u007f<>]/g, "").trim().slice(0, 12) : "") || "광부";

const inNormal = (p) => p.ready && !p.h;
const sayNormal = (s) => broadcast({ t: "say", s }, inNormal);
const near = (p, x, z, r) => Math.hypot(p.x - x, p.z - z) <= r;

const wss = new WebSocketServer({ server, path: "/ws", maxPayload: 8 * 1024 });
wss.on("connection", (ws) => {
  ws.on("error", () => {}); // 너무 큰 메시지 같은 연결 오류를 받아 두지 않으면 서버가 꺼져요
  if (players.size >= MAX_PLAYERS) { ws.close(1013, "full"); return; }
  const id = crypto.randomBytes(6).toString("hex");
  const me = { id, ws, alive: true, ready: false, x: 0, z: 0, ry: 0, h: 0, w: -1, sw: 0, look: {}, name: "광부", act: 0, pact: 0 };
  players.set(id, me);
  const others = [...players.values()].filter((p) => p !== me).map((p) => [p.id, p.name, p.look, r2(p.x), r2(p.z), p.h]);
  send(me, {
    t: "hello", me: id, tm: worldTime(),
    nodes: nodes.map(nodeMsg), mobs: [...mobs.values()].map(mobMsg),
    portal: portal && [portal.x, portal.z], gone, players: others,
  });

  ws.on("pong", () => { me.alive = true; });
  ws.on("message", (raw) => {
    let m;
    try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m !== "object") return;
    const now = Date.now();
    if (m.t === "p") { // 내 위치와 모습 (초당 10번쯤)
      me.x = num(m.x, -95, 95, me.x); me.z = num(m.z, -95, 95, me.z); me.ry = num(m.ry, -7, 7);
      me.h = m.h ? 1 : 0; me.w = Math.round(num(m.w, -1, 0xffffff, -1)); me.wt = m.wt ? 1 : 0; me.sw = Math.round(num(m.sw, 0, 1e9));
      me.ready = true;
    } else if (m.t === "look") { // 이름·꾸미기
      me.look = cleanLook(m.look); me.name = cleanName(m.name);
      broadcast({ t: "look", id, name: me.name, look: me.look }, (p) => p !== me);
    } else if (m.t === "mine") { // 광석·나무 한 번 캐기
      if (now - me.act < 250) return; me.act = now;
      const n = nodes[m.id | 0];
      if (!n || n.id !== m.id || n.hell !== !!me.h || !near(me, n.x, n.z, 4)) return;
      if (--n.hp <= 0) {
        if (n.type === "diablock") send(me, { t: "got", k: "dia", n: 2 }); else send(me, { t: "got", k: n.type });
        n.x = r2(n.hell ? rnd() / 2 : rnd()); n.z = r2(n.hell ? rnd() / 2 : rnd()); n.hp = nodeHp(n.type);
      }
      broadcast({ t: "node", n: nodeMsg(n), by: id });
    } else if (m.t === "hit") { // 몬스터 공격 (pet:1 이면 펫이 때린 것)
      const isPet = !!m.pet;
      if (isPet) { if (now - me.pact < 900) return; me.pact = now; }
      else { if (now - me.act < 250) return; me.act = now; }
      const mob = mobs.get(m.id), dmg = num(m.dmg, 0, isPet ? 12 : 500); // 가장 센 무기: 드래곤 뿔 검 500
      if (!mob || me.h !== (mob.hell ? 1 : 0) || !dmg) return;
      const K = KINDS[mob.k];
      if (!near(me, mob.x, mob.z, 2 + K.s + (isPet ? 12 : 1.5))) return;
      if (mob.hp === null) return isPet ? undefined : send(me, { t: "say", s: "이 괴물에겐 공격이 안 통해요!" });
      mob.hp = Math.max(0, mob.hp - dmg);
      if (mob.dmgBy) mob.dmgBy.set(id, (mob.dmgBy.get(id) || 0) + dmg);
      broadcast({ t: "mhit", id: mob.id, hp: mob.hp, by: id, pet: isPet ? 1 : 0 });
      if (mob.hp <= 0) {
        mobs.delete(mob.id);
        broadcast({ t: "mdie", id: mob.id });
        if (mob.k === "beast") send(me, { t: "got", k: "horn" });
        else if (mob.k === "boss") bossReward(mob);
        else if (mob.k === "dragon") { bossReward(mob); dragonNext = Date.now() + 180000; }
        else {
          // 50% 돌, 10% 철, 27% 금, 3% 다이아 광석, 10% 꽝
          const r = R() * 100, d = r < 50 ? "stone" : r < 60 ? "iron" : r < 87 ? "gold" : r < 90 ? "dia" : null;
          if (d) send(me, { t: "got", k: d });
          setTimeout(spawnSmall, 5000);
        }
      }
    } else if (m.t === "dead") { // 쓰러지면 추격 괴물은 멀리 돌아감
      if (stalker.target === id) { stalker.x = 55; stalker.z = 55; }
    } else if (m.t === "debug" && DEBUG) { // 시험용 (DEBUG=1 일 때만)
      const live = [...players.values()].filter(inNormal);
      if (["meteor", "tsunami", "volcano"].includes(m.k)) { disaster = null; startDisaster(m.k, live); }
      if (m.k === "dragon") dragonNext = 0;
    }
  });
  ws.on("close", () => { players.delete(id); broadcast({ t: "leave", id }); });
});

// ===== 몬스터와 세계 시뮬레이션 (초당 20번) =====
let secT = 0, sendT = 0;
const DT = 0.05;
setInterval(() => {
  const live = [...players.values()].filter(inNormal), hellLive = [...players.values()].filter(inW(1));
  const now = Date.now();
  // 예고가 끝난 위험 지역 터뜨리기
  for (let i = hazards.length - 1; i >= 0; i--) {
    const h = hazards[i];
    if (now < h.at) continue;
    hazards.splice(i, 1);
    for (const p of players.values()) if (p.ready && p.h === h.w && Math.hypot(p.x - h.x, p.z - h.z) < h.r) send(p, { t: "dmg", n: h.n, atk: h.atk });
    broadcast({ t: "boom", x: r2(h.x), z: r2(h.z), r: h.r, k: h.k }, inW(h.w));
  }
  // 쓰나미: 파도 앞면이 지나가는 순간 맞음 (화산 위는 안전)
  if (tsunami && now > tsunami.t0) {
    const front = -100 + tsunami.sp * (now - tsunami.t0) / 1000;
    for (const p of live) {
      if (tsunami.done.has(p.id)) continue;
      const c = p.x * tsunami.dx + p.z * tsunami.dz;
      if (front < c) continue;
      tsunami.done.add(p.id);
      if (Math.hypot(p.x - VOLC.x, p.z - VOLC.z) < 9) send(p, { t: "say", s: "🌋 화산 위라서 쓰나미를 피했어요!" });
      else send(p, { t: "dmg", n: "쓰나미", atk: 60, push: [tsunami.dx * 10, tsunami.dz * 10] });
    }
    if (front > 115) tsunami = null;
  }
  // 화산 폭발: 용암 덩어리가 화산 주변에 계속 떨어짐
  if (erupt) {
    if (now > erupt.until) erupt = null;
    else if (now >= erupt.next) {
      erupt.next = now + 350;
      const near = live.filter((p) => Math.hypot(p.x - VOLC.x, p.z - VOLC.z) < 40);
      let x, z;
      if (near.length && R() < 0.35) { const p = near[(R() * near.length) | 0]; x = p.x + (R() - 0.5) * 4; z = p.z + (R() - 0.5) * 4; }
      else { const a = R() * 6.283, d = 5 + R() * 30; x = VOLC.x + Math.cos(a) * d; z = VOLC.z + Math.sin(a) * d; }
      hazard(x, z, 3.2, 1500, 40, "용암 덩어리", 0, "lava");
    }
  }
  if (disaster && now > disaster.until) disaster = null;
  if (live.length) {
    stime += DT;
    if (!gone && stime > 30) { gone = true; stime = 0; sayNormal("그림자 괴물이 사라졌습니다"); }
    if (gone && stime > 60) {
      gone = false; stime = 0;
      const p = live[(R() * live.length) | 0];
      stalker.x = Math.max(-95, Math.min(95, p.x + (p.x > 0 ? -30 : 30)));
      stalker.z = Math.max(-95, Math.min(95, p.z + (p.z > 0 ? -30 : 30)));
      sayNormal("그림자 괴물이 나타났습니다!");
    }
  }
  for (const m of mobs.values()) {
    m.cd -= DT;
    if (m.k === "stalker" && gone) continue;
    const pool = m.hell ? hellLive : live;
    let tgt = null, d = 1e9;
    for (const p of pool) { const dd = Math.hypot(p.x - m.x, p.z - m.z); if (dd < d) { d = dd; tgt = p; } }
    m.target = tgt && tgt.id;
    if (!tgt || !(m.k === "stalker" || d < (m.k === "beast" ? 30 : m.k === "boss" ? 45 : m.k === "dragon" ? 50 : 14))) continue;
    if (m.cast > 0) { m.cast -= DT; continue; } // 큰 공격 준비 중엔 멈춤
    if (m.k === "boss") { // 땅 찍기: 1초 예고 뒤 반경 7 피해
      m.slamCd -= DT;
      if (d < 9 && m.slamCd <= 0) { m.slamCd = 7; m.cast = 1; hazard(m.x, m.z, 7, 1000, 30, "바위 거인의 땅 찍기", 0, "slam"); castAnim(m); continue; }
    }
    if (m.k === "dragon") { // 꼬리치기(가까이) + 불덩이(멀리서도)
      m.slamCd -= DT; m.fireCd -= DT;
      if (d < 10 && m.slamCd <= 0) { m.slamCd = 8; m.cast = 1; hazard(m.x, m.z, 8, 1000, 45, "드래곤의 꼬리치기", 1, "slam"); castAnim(m); continue; }
      if (d < 32 && m.fireCd <= 0) {
        m.fireCd = 3.5;
        hazard(tgt.x, tgt.z, 4.5, 1300, 55, "드래곤의 불덩이", 1, "fire");
        broadcast({ t: "fire", id: m.id, x: r2(clampW(tgt.x)), z: r2(clampW(tgt.z)), d: 1300 }, inW(1));
      }
    }
    const K = KINDS[m.k], a = Math.atan2(tgt.x - m.x, tgt.z - m.z), stop = m.k === "mage" ? 7 : 1 + K.s * 0.5;
    m.ry = a;
    if (d > stop) { m.x += Math.sin(a) * K.sp * DT; m.z += Math.cos(a) * K.sp * DT; }
    else if (m.cd <= 0) { m.cd = 1.5; send(tgt, { t: "dmg", n: K.n, atk: K.atk }); broadcast({ t: "matk", id: m.id }, inW(m.hell ? 1 : 0)); }
  }
  secT += DT;
  if (secT >= 1) {
    secT = 0;
    if (portal && Date.now() > portal.until) { portal = null; broadcast({ t: "portal", p: null }); }
    { // 보스: 밤이 되면 한 번 깨어나고, 날이 밝으면 돌아감
      const boss = [...mobs.values()].find((m) => m.k === "boss");
      if (!isNight()) {
        bossNight = false;
        if (boss) { mobs.delete(boss.id); broadcast({ t: "mdie", id: boss.id }); sayNormal("날이 밝자 바위 거인이 땅속으로 돌아갔어요"); }
      } else if (!bossNight && live.length) {
        bossNight = true;
        const p = live[(R() * live.length) | 0];
        spawnMob("boss", clampW(p.x + (p.x > 0 ? -30 : 30)), clampW(p.z + (p.z > 0 ? -30 : 30)));
        sayNormal("👹 밤이 되자 보스 '바위 거인'이 깨어났어요! 함께 쓰러뜨리면 다이아를 받아요");
      }
    }
    { // 지옥 불꽃 드래곤: 지옥에 사람이 있으면 나타나고, 쓰러지면 3분 뒤 다시
      const dragon = [...mobs.values()].find((m) => m.k === "dragon");
      if (!dragon && hellLive.length && Date.now() >= dragonNext) {
        const a = R() * 6.283;
        spawnMob("dragon", r2(Math.cos(a) * 25), r2(Math.sin(a) * 25), true);
        broadcast({ t: "say", s: "🐉 지옥 불꽃 드래곤이 나타났어요! 불덩이의 빨간 원을 피하세요!" }, inW(1));
      }
    }
    if (live.length && !disaster) for (const k of ["meteor", "tsunami", "volcano"]) if (R() < 0.001) { startDisaster(k, live); break; }
    if (live.length) {
      if (!portal && R() < 0.01) {
        const p = live[(R() * live.length) | 0];
        portal = { x: r2(Math.max(-95, Math.min(95, p.x + 8))), z: r2(p.z), until: Date.now() + 120000 };
        broadcast({ t: "portal", p: [portal.x, portal.z] });
        sayNormal("지옥 포탈이 나타났습니다! (2분 뒤 닫혀요)");
      }
      if (R() < 0.02 && ![...mobs.values()].some((m) => m.k === "beast")) {
        const p = live[(R() * live.length) | 0];
        spawnMob("beast", Math.max(-95, p.x - 25), Math.max(-95, p.z - 20));
        sayNormal("뿔 수인이 나타났습니다!");
      }
    }
  }
  sendT += DT;
  if (sendT >= 0.1 && players.size) { // 위치는 초당 10번 보냄
    sendT = 0;
    broadcast({
      t: "s", tm: r2(worldTime()), g: gone ? 1 : 0,
      M: [...mobs.values()].map((m) => [m.id, r2(m.x), r2(m.z), r2(m.ry)]),
      P: [...players.values()].filter((p) => p.ready).map((p) => [p.id, r2(p.x), r2(p.z), r2(p.ry), p.h, p.w, p.sw, p.wt || 0]),
    });
  }
}, DT * 1000);

// 끊긴 연결 정리
setInterval(() => {
  for (const p of players.values()) {
    if (!p.alive) { p.ws.terminate(); continue; }
    p.alive = false;
    p.ws.ping();
  }
}, 15000);

server.listen(PORT, () => console.log(`그림자 광산 세계 서버: http://localhost:${PORT}`));
for (const sig of ["SIGINT", "SIGTERM"]) process.on(sig, () => { wss.close(); server.close(() => process.exit(0)); setTimeout(() => process.exit(0), 2000).unref(); });
