// ArmBot: Jensen's two AURORA arms as the PongPing opponent. Same interface as the original Bot
// (src/bots.js): pos, normal, vel, flip, visualPos(out), update(dt, ball, match, now, playerX, ev),
// onBallEvent(e, ball, match, now), so main.js needs one changed line. It extends Bot, so the four
// levels, the shots they choose and the serve they solve are the original's own.
//
//   import { ArmBot, loadBrain } from './armbot.js';
//   await loadBrain(new URL('../assets/arm/', import.meta.url).href);
//   const bot = new ArmBot('club');
//   bot.arms[k].q                 // five joint angles of arm k (0 left, 1 right on screen), every frame
//   bot.blades[k]                 // { pos, normal, vel } of each blade, THREE.Vector3
//
// What is real here: the arms are the CAD's joint chain with its masses and inertias (armdyn.js), moved
// only by position servos inside the motors' torque (4.9 N m) and speed (7.87 rad/s) limits. The trained
// flight network reads each ball from its positions at 100 Hz and, until the bounce, sets how far to the
// side the blade waits. The trained selector picks a full stroke or a block from the first 60 ms. The trained response network proposes strokes on balls near its training range
// (mostly NOVICE and ROOKIE); the rest come from inverting the rubber's own impact equations. Every stroke
// is played on a private copy of the arm before one is used. The ball meets the real blade through
// PongPing's own collidePaddle; how it leaves is the arm's own doing where that is already the level's
// shot, and otherwise the level's launch from the same point, as it always was for the original's CPU.
// Joint damping is lighter than the training simulator's 0.64 (see LOOSE).
import * as THREE from './three/three.module.min.js';
import { Bot, solveShot } from './pongping/src/bots.js';
import { TABLE, BALL, RUBBER, SERVE, PLAYER, BOT_REACH, clamp, lerp } from './pongping/src/consts.js';
import { BallState, stepWorld, predict, countType, surfaceImpulse, collidePaddle, airStep } from './pongping/src/physics.js';
import { ik, poses, swingSpeed, RANGE, READY } from './armkin.js';
import { Arm, KP, KV, DAMP, STALL, SLEW, TICK, segDist } from './armdyn.js';
import { Flight, Outcome, choose, DEPTH, posToLocal, vecToLocal } from './armnet.js';

export const ARM_X = 0.20, ARM_Z = -1.32;                         // the bases, on the table top at the far end
const H = 0.002;                                                  // the arm's integration step
const BLADE = 0.077, HALF = 0.0025;                               // blade radius and half thickness, from the CAD
const rnd = () => 0.5, none = [];
const gauss = () => Math.sqrt(-2 * Math.log(1 - Math.random())) * Math.cos(2 * Math.PI * Math.random());
const rr = (a, b) => a + Math.random() * (b - a);
const V3 = (x, y, z) => new THREE.Vector3(x, y, z);
const _p = V3(), _v = V3(), _n = V3(), _d = V3(), _w = V3(), _b = new BallState(), _c = new BallState();
const _s1 = new Float64Array(6), _s2 = new Float64Array(6);

// How each level drives its arms: the original's paddle speed (4 to 8.5 m/s) as a share of the motors' limits.
// Joint damping: 0.64 is the training simulator's, cautious figure. PRO runs the loosest joints; the motors'
// own torque (4.9 N m) and speed (7.87 rad/s) limits hold at every level.
const LOOSE = { novice: [0.15, 0.0787], rookie: [0.15, 0.0787], club: [0.15, 0.0787], pro: [0.06, 0.0787] };
const DRIVE = { novice: 0.95, rookie: 1, club: 1, pro: 1 };
// The motors need time the original's paddle never did, so the levels' reaction times (0.2 to 0.07 s) are shared with it.
const REACT = 0.3;

// The stroke: joint speed asked for at the ball (rad/s), how long the forward swing takes, how fast the blade may be asked to go (m/s).
const SWING = { novice: [3.4, 0.15, 1.5], rookie: [4.0, 0.15, 1.8], club: [5.4, 0.16, 2.6], pro: [6.4, 0.16, 3.2] };

let brain = null, flight = null, outcome = null;
export function setBrain(json) { brain = json; flight = new Flight(json.flight); outcome = new Outcome(json.response); return brain; }
export async function loadBrain(base = new URL('../assets/arm/', import.meta.url).href) { return brain || setBrain(await (await fetch(base + 'brain.json')).json()); }

/** Which way to face the blade, and how fast to move it along its face, so a ball coming in leaves at `out`. */
function faceFor(vin, win, out, sMax) {
  const n = V3().copy(out).sub(vin).normalize(), want = out.length(); let s = 0, got = null;
  const t = new BallState();
  for (let i = 0; i < 14; i++) {
    t.v.copy(vin); t.w.copy(win);
    surfaceImpulse(t, n, _v.copy(n).multiplyScalar(s), RUBBER.e, RUBBER.et, RUBBER.mu);
    got = t.v.length();
    const goal = s >= sMax - 1e-6 && got < want ? got : want;     // the motors are out of pace: keep the direction
    _d.copy(out).multiplyScalar(goal / want).sub(t.v);
    if (_d.lengthSq() < 1e-4) break;
    const k = t.v.distanceTo(vin);
    s = clamp(s + 0.8 * _d.dot(n) / (1 + RUBBER.e), 0, sMax);
    n.multiplyScalar(k).add(_d.multiplyScalar(0.8)).normalize();
  }
  return { n, s, v: t.v.clone(), w: t.w.clone() };
}

const _q = new Float64Array(5), _qd = new Float64Array(5), _qa = new Float64Array(5);
/** Cubic from (a, va) to (b, vb) in D seconds, at time t: position, speed, acceleration of joint i. */
function cubic(a, va, b, vb, D, t, i) {
  const c = b - a, k2 = (3 * c / D - 2 * va - vb) / D, k3 = (va + vb - 2 * c / D) / (D * D);
  _q[i] = a + t * (va + t * (k2 + t * k3)); _qd[i] = va + t * (2 * k2 + 3 * t * k3); _qa[i] = 2 * k2 + 6 * t * k3;
}
/** The reference at time T: from wherever the arm was, to the cocked pose, then through the ball at speed. */
export function strokeRef(pl, T, arm) {
  if (!pl.q0) { pl.q0 = Array.from(arm.q); pl.v0 = Array.from(arm.qd); pl.ts = T; }
  const { q0, v0, ts, tc, q, qd, pre, dur } = pl, left = tc - ts, settle = 0.05 + 0.75 * pl.far, direct = left < dur + settle;
  for (let i = 0; i < 5; i++) {
    if (T >= tc) { const u = Math.min(T - tc, pl.stop); _q[i] = q[i] + qd[i] * u * (1 - 0.5 * u / pl.stop); _qd[i] = T - tc < pl.stop ? qd[i] * (1 - u / pl.stop) : 0; _qa[i] = T - tc < pl.stop ? -qd[i] / pl.stop : 0; }
    else if (direct) cubic(q0[i], v0[i], q[i], qd[i], Math.max(0.03, left), T - ts, i);
    else if (T >= tc - dur) cubic(pre[i], 0, q[i], qd[i], dur, T - tc + dur, i);
    else { const D = pl.via ? left - dur : Math.min(left - dur, settle * 1.25); if (T - ts < D) cubic(q0[i], v0[i], pre[i], 0, D, T - ts, i); else { _q[i] = pre[i]; _qd[i] = 0; _qa[i] = 0; } }
  }
  if (pl.via && T < tc) {                                          // the way round, laid over the move
    const D = Math.max(0.03, direct ? left : left - dur), u = (T - ts) / D;
    if (u < 1) for (let i = 0; i < 5; i++) { const w = pl.via[i]; if (!w) continue; const v = 1 - u; _q[i] += 16 * w * u * u * v * v; _qd[i] += 32 * w * u * v * (v - u) / D; _qa[i] += 32 * w * (1 - 6 * u + 6 * u * u) / (D * D); }
  }
}
/** The servo command that follows the reference: gravity, inertia and damping are paid for in advance, as the policy's motor() does. */
export function strokeTarget(pl, T, arm, out) {
  strokeRef(pl, T, arm); const { M, h } = arm;
  for (let i = 0; i < 5; i++) { let t = h[i] + (KV + arm.damp) * _qd[i] + 0.06 * Math.tanh(_qd[i] / 0.1); for (let j = 0; j < 5; j++) t += M[5 * i + j] * _qa[j]; out[i] = _q[i] + t / KP; }
}
/** The drive's own limits on a command: never further ahead than the torque it has left, 0.060 rad a tick. */
export function servo(arm, tgt, drive) {
  const { q, qd, cmd } = arm;
  for (let i = 0; i < 5; i++) {
    const c = q[i] + KV / KP * qd[i], f = qd[i] / (7.87 * drive);
    const lo = Math.max(-RANGE[i], c - STALL / KP * clamp(1 + f, 0, 1) - 0.025), hi = Math.min(RANGE[i], c + STALL / KP * clamp(1 - f, 0, 1) + 0.025);
    const t = clamp(tgt[i], lo, hi);
    cmd[i] += clamp(t - cmd[i], -arm.slew * drive, arm.slew * drive);
  }
}
/** Signed distance from a point to the table, taken as solid all the way down: metres, negative inside. */
function toTable(y, z) { const a = y - TABLE.H, b = -TABLE.halfL - z; return a > 0 && b > 0 ? Math.hypot(a, b) : Math.max(a, b); }
/** Gap between the table and everything on the arm past its shoulder; negative means through it. */
export function clearance(arm) {
  let low = 1; const n = arm.nrm, p = arm.pos;
  // the blade is a disc: its rim points furthest down, furthest in, and between
  for (let k = 0; k < 3; k++) {
    const dy = k === 1 ? 0 : -1, dz = k === 0 ? 0 : 1, c = dy * n[1] + dz * n[2], x = -c * n[0], y = dy - c * n[1], z = dz - c * n[2], l = BLADE / (Math.hypot(x, y, z) || 1);
    const d = toTable(p[1] + y * l, p[2] + z * l) - HALF; if (d < low) low = d;
  }
  for (let c = 2; c < 6; c++) {                                  // the turret below the shoulder only turns: it cannot reach the table
    const R = arm.capsule(c, _s1); let d;
    if (c > 2) { d = toTable(_s1[1], _s1[2]) - R; if (d < low) low = d; }
    d = toTable(_s1[4], _s1[5]) - R; if (d < low) low = d;
  }
  return low;
}
/** An arm as ten rounded bars: six for the links, four across the blade's disc. */
function partsOf(arm, o = arm._parts || (arm._parts = Array.from({ length: 10 }, () => ({ s: new Float64Array(6), r: 0 })))) {
  for (let i = 0; i < 6; i++) o[i].r = arm.capsule(i, o[i].s);
  const n = arm.nrm, a = arm.ax, p = arm.pos, r = BLADE - 0.004, bx = n[1] * a[2] - n[2] * a[1], by = n[2] * a[0] - n[0] * a[2], bz = n[0] * a[1] - n[1] * a[0];
  for (let k = 0; k < 4; k++) {
    const u = (k === 0 ? 1 : k === 1 ? 0 : 0.7071) * r, v = (k === 0 ? 0 : k === 1 ? 1 : k === 2 ? 0.7071 : -0.7071) * r, X = a[0] * u + bx * v, Y = a[1] * u + by * v, Z = a[2] * u + bz * v, s = o[6 + k].s;
    s[0] = p[0] - X; s[1] = p[1] - Y; s[2] = p[2] - Z; s[3] = p[0] + X; s[4] = p[1] + Y; s[5] = p[2] + Z; o[6 + k].r = 0.004;
  }
  return o;
}
const fresh = () => Array.from({ length: 10 }, () => ({ s: new Float64Array(6), r: 0 }));
/** Gap between two arms, metres; negative means touching. */
export function armGap(a, b, B = null) {
  const pa = partsOf(a), pb = B || partsOf(b); let g = 9;
  for (let i = 0; i < 10; i++) for (let j = 0; j < 10; j++) { const d = segDist(pa[i].s, pb[j].s) - pa[i].r - pb[j].r; if (d < g) g = d; }
  return g;
}
/** Gap between an arm's blade (and forearm) and its own base and upper arm. */
export function selfGap(a) {
  const p = partsOf(a); let g = 9;
  for (let i = 6; i < 10; i++) for (let j = 0; j < 4; j++) { const d = segDist(p[i].s, p[j].s) - p[i].r - p[j].r; if (d < g) g = d; }
  for (let j = 0; j < 2; j++) { const d = segDist(p[4].s, p[j].s) - p[4].r - p[j].r; if (d < g) g = d; }
  return g;
}
/**
 * The last word on every command: looking a moment ahead, if the arm would touch the table, itself or
 * the other arm, the command is bent just enough to pass clear.
 */
const _look = new Arm({ x: 0, y: 0, z: 0, side: -1 }), _g = new Float64Array(5), _x = new Float64Array(5);
function room(arm, others, m) { let g = Math.min(clearance(arm) - 0.012, selfGap(arm) - 0.012); if (others) g = Math.min(g, armGap(arm, null, others) - m); return g; }
export function guard(arm, tgt, others, m) {
  const L = _look; L.base = arm.base; let bent = 0;
  for (let it = 0; it < 5; it++) {
    let worst = 0, at = 0;                                         // now, and where its own momentum and the command carry it
    for (let w = 1; w <= 2; w++) {
      const u = w / 2;
      for (let i = 0; i < 5; i++) { const v = arm.qd[i]; L.q[i] = clamp(arm.q[i] + u * (v * 0.05 + v * Math.abs(v) * 0.011 + 0.35 * (tgt[i] - arm.h[i] / KP - arm.q[i])), -RANGE[i], RANGE[i]); }
      L.kin(); const g = room(L, others, m); if (g < worst) { worst = g; at = u; for (let i = 0; i < 5; i++) _x[i] = L.q[i]; }
    }
    if (!at) return bent; bent++;
    let s = 1e-4; for (let i = 0; i < 5; i++) { L.q.set(_x); L.q[i] += 0.01; L.kin(); _g[i] = (room(L, others, m) - worst) / 0.01; s += _g[i] * _g[i]; }
    const k = Math.min(-worst / s, 0.3 / Math.sqrt(s)) / (0.35 * at); for (let i = 0; i < 5; i++) tgt[i] = clamp(tgt[i] + k * _g[i], -RANGE[i], RANGE[i]);
  }
  return bent;
}

/** If something does touch, it stops there: the joints are put back at the surface and lose the speed that was carrying them in. */
export function touch(arm, others = null) {
  const kinds = others ? 3 : 2; let hit = false;
  for (let n = 0; n < 3 * kinds; n++) {                           // round again if something touched: clearing one can press on another
    const w = n % kinds; if (n && w === 0 && !hit) break;
    const f = (a) => w === 0 ? clearance(a) - 0.002 : w === 1 ? selfGap(a) - 0.002 : armGap(a, null, others) - 0.008, L = _look;
    for (let it = 0; it < 3; it++) {
      const g = f(arm); if (g >= 0) break; hit = true; L.base = arm.base;
      let s = 1e-5, vn = 0; for (let i = 0; i < 5; i++) { L.q.set(arm.q); L.q[i] += 0.004; L.kin(); _g[i] = (f(L) - g) / 0.004; s += _g[i] * _g[i]; vn += _g[i] * arm.qd[i]; }
      const k = Math.min(-g / s, 0.08 / Math.sqrt(s)); for (let i = 0; i < 5; i++) { arm.q[i] = clamp(arm.q[i] + k * _g[i], -RANGE[i], RANGE[i]); if (vn < 0) arm.qd[i] -= vn / s * _g[i]; }
      arm.kin();
    }
  }
  return hit;
}
/** Is the straight way in joint space from a to b clear of the table and of itself? */
function open(arm, a, b) {
  const L = _look; L.base = arm.base;
  for (let k = 1; k < 8; k++) { for (let i = 0; i < 5; i++) L.q[i] = a[i] + (b[i] - a[i]) * k / 8; L.kin(); if (clearance(L) < 0.012 || selfGap(L) < 0.008) return false; }
  return true;
}
/** The smallest detour that takes the arm from a to b without touching anything: an offset for the middle of the move, or null. */
const ROUND = [[0, -0.35, 0, 0, 0], [0, 0, 0.45, 0, 0], [0, 0, 0, -0.6, 0], [0, -0.4, 0.4, 0, 0], [0, 0, 0, 0.6, 0], [0, -0.7, 0, 0, 0], [0, 0, 0.6, -0.6, 0], [0, 0.4, 0, 0, 0], [0, 0, 0.9, 0, 0], [0, -0.8, 0.6, 0, 0], [0, -0.6, 0, -0.8, 0], [0, -0.6, 0.6, 0.8, 0]];
function detour(arm, a, b, others) {
  const L = _look; L.base = arm.base; let best = null, most = -9;
  for (let r = -1; r < ROUND.length; r++) {
    let low = 9;
    for (let k = 1; k < 9; k++) {
      const u = k / 9, e = u * u * (3 - 2 * u), h = 16 * u * u * (1 - u) * (1 - u);
      for (let i = 0; i < 5; i++) L.q[i] = clamp(a[i] + (b[i] - a[i]) * e + (r < 0 ? 0 : h * ROUND[r][i]), -RANGE[i], RANGE[i]);
      L.kin(); low = Math.min(low, clearance(L) - 0.012, selfGap(L) - 0.012); if (others && low > most) low = Math.min(low, armGap(L, null, others) - 0.010); if (low <= most) break;
    }
    if (low > most) { most = low; best = r < 0 ? null : ROUND[r]; if (low >= 0) break; }
  }
  return best;
}
// a way round: blade up in the air above the arm
const DOWN = [1.29, -1.43, 0.15, 1.52];                           // joints 2 to 5 with the blade lying flat, 8 cm above the table
const OVER = [0, 0.15, 0.35, 1.0];

// the blade held flat, to keep a ball up before a serve
const HOLD = { y: 0.95, z: -1.04, q: [[0.10, 1.15, -1.0, 0.17, 1.57], [-0.06, 1.17, -1.0, 0.17, 1.57]] };
// Seconds a radian, joint by joint, measured on each level's simulated motors, and the time each joint needs to get going.
const PACE = { club: [0.17, 0.16, 0.27, 0.23, 0.18], pro: [0.16, 0.16, 0.25, 0.20, 0.16] };
const SLACK = [-0.03, 0.04, 0.05, -0.03, -0.03];
/** Seconds this arm needs to be somewhere else, past the first 0.05. */
const travel = (q, r, pace = PACE.club) => { let m = 0; for (let i = 0; i < 5; i++) { const d = Math.abs(q[i] - r[i]) * pace[i] + Math.min(d0(q[i] - r[i]), 1) * SLACK[i]; if (d > m) m = d; } return m; };
const d0 = (x) => Math.abs(x) / 0.3;

/** The most torque any joint needs just to hold still here, N m. The motors stall at 4.9. */
const heavy = (a) => Math.max(Math.abs(a.h[1]), Math.abs(a.h[2]), Math.abs(a.h[3]));
// how far the face may be turned from ideal to be there in time: yaw, pitch
const TILTS = [[0, 0], [0.3, 0], [-0.3, 0], [0, 0.3], [0, -0.3]];
function tilt(x, y, z, [a, b]) {
  const c = Math.cos(a), s = Math.sin(a), X = x * c + z * s, Z = -x * s + z * c, h = Math.hypot(X, Z) || 1e-6, cb = Math.cos(b), sb = Math.sin(b), h2 = h * cb - y * sb;
  return [X / h * h2, y * cb + h * sb, Z / h * h2];
}

export class ArmBot extends Bot {
  constructor(levelKey) {
    super(levelKey); this.holdsBlade = true;                       // the arms carry real blades: no floating paddle needed
    this.drive = DRIVE[levelKey] || 1; this.pace = PACE[levelKey] || PACE.club; this.stroke = SWING[levelKey] || SWING.club; this.react = this.cfg.react * REACT;
    this.arms = [-ARM_X, ARM_X].map((x) => new Arm({ x, y: TABLE.H, z: ARM_Z, side: -1 }));
    this.blades = this.arms.map(() => ({ pos: V3(), prev: V3(), normal: V3(0, 0, 1), vel: V3() }));
    this.pads = this.arms.map((a, k) => ({ pos: this.blades[k].pos, posPrev: this.blades[k].prev, vel: this.blades[k].vel, normal: this.blades[k].normal, radius: BLADE, thick: HALF * 2, owner: 1, active: true, cooldown: 0, assist: 1 }));
    for (const a of this.arms) [a.damp, a.slew] = LOOSE[levelKey] || LOOSE.club; this.damp = this.arms[0].damp;
    this.idle = this.arms.map((_, k) => this.restPose(k));       // where each arm drifts when it has nothing to do
    this.soft = this.idle.map((q) => q.slice());                  // and the smoothed path there
    this.arms.forEach((a, k) => a.set(this.idle[k]));
    this.plans = [null, null];
    this.twin = new Arm(this.arms[0].base); this.tgt = new Float64Array(5);
    this.active = 1; this.lastHit = 0; this.tick = 0; this.clock = null; this.T = 0;
    this.path = null; this.job = null; this.hist = []; this.histT = 0; this.mood = null;
    this.aim = 0; this.lean = 0;
    this.read = null;                                             // what the flight network says right now
    this.log = [];                                                // one line per ball, for the tests
    this.sync(0);
  }
  restPose(k, yaw = 0) { const s = k ? 1 : -1; return [READY[0] + yaw + s * 0.02, READY[1], READY[2], READY[3], READY[4]]; }
  /** Between matches, or after the visitor has been away: nothing in hand, arms on their way back to ready. */
  reset() { super.reset(); this.plans = [null, null]; this.job = null; this.serveJob = null; this.path = null; this.juggle = null; this.stretch = null; this.servePhase = 'idle'; this.hist = []; }
  dispose() { this.reset(); }
  /** Joint angles, ready for the CAD rig. */
  get joints() { return this.arms.map((a) => a.q); }
  visualPos(out) { return out.copy(this.pos); }

  // ------------------------------------------------------------ reading the ball
  onBallEvent(e, ball, match, now) {
    if (match.state !== 'IN_PLAY' || match.lastHitter !== 0) return;
    if (e.type === 'paddle' || e.type === 'table' || e.type === 'netclip' || e.type === 'post') this.planReturn(ball, now, e.type === 'paddle', match);
  }
  /** The ball's path from here, 2 ms a row, with where it can be met. Main calls this right after a contact, when the ball is at time T. */
  planReturn(ball, now, fresh, match) {
    const t0 = this.clock === null ? now : this.T;
    if (fresh) {
      this.hist = [posToLocal(ball.p, 0)]; this.histT = t0; this.read = null; this.aim = 0;
      this.ballT0 = t0;                                               // no dice here: the original's chance of a whiff is replaced by what the arms really cannot reach
      this.shot = null; this.plans = [null, null]; this.entry = { level: this.level, pace: ball.v.length(), out: 'none', net: false }; this.log.push(this.entry); if (this.log.length > 400) this.log.shift();
    }
    const bounced = match.bounces[1] === 1, p = this.trace(ball, t0, bounced);
    this.path = p;
    if (!p) { this.plans = [null, null]; this.job = null; if (fresh) this.entry.out = 'leave'; return; }
    if (fresh) {                                                  // the selector's own window: six looks at the ball, 10 ms apart
      const h = []; for (let i = 4; i < 30 && i < p.n; i += 5) h.push([-p.P[3 * i], p.P[3 * i + 2], p.P[3 * i + 1]]);
      const l = h[h.length - 1]; this.style = h.length === 6 ? choose(h, l[0] > 0 ? ARM_X : -ARM_X) : 24; this.entry.style = this.style;
    }
    if (fresh || !this.committed()) this.job = this.search(ball, match);
  }
  committed() { const pl = this.plans[0] || this.plans[1]; return pl && pl.checked && pl.tc - this.T < 0.12; }
  trace(ball, t0, bounced) {
    const b = _b.copy(ball), P = [], Vv = [], W = []; let tb = bounced ? 0 : -1, t = 0, end = -1;
    const ev = [];
    for (let i = 0; i < 1500; i++) {
      ev.length = 0; stepWorld(b, none, H, ev, rnd); t += H;
      let stop = false;
      for (const e of ev) {
        if (e.type === 'table') { if (tb < 0) { if (e.side !== 1) return null; tb = t; } else stop = true; }
        else if (e.type === 'floor' || e.type === 'netin') stop = true;
      }
      if (stop || b.p.z < -2.3) { end = t; break; }
      P.push(b.p.x, b.p.y, b.p.z); Vv.push(b.v.x, b.v.y, b.v.z); W.push(b.w.x, b.w.y, b.w.z);
    }
    if (tb < 0) return null;
    const n = P.length / 3, i0 = Math.ceil(tb / H) + 1;
    let apex = i0; for (let i = i0; i < n; i++) if (P[3 * i + 1] > P[3 * apex + 1]) apex = i;
    return i0 < n ? { t0, P, V: Vv, W, n, i0, apex, tb: t0 + tb, end } : null;
  }
  at(path, i, b) { b.p.set(path.P[3 * i], path.P[3 * i + 1], path.P[3 * i + 2]); b.pPrev.copy(b.p); b.v.set(path.V[3 * i], path.V[3 * i + 1], path.V[3 * i + 2]); b.w.set(path.W[3 * i], path.W[3 * i + 1], path.W[3 * i + 2]); b.netHold = 0; return b; }

  /** The original's shot for this level (chooseShot), kept with where it was aimed and the error it carries. */
  chooseShot(P, ball, lob) {
    const cfg = this.cfg, height = P.y - TABLE.H, T = V3();
    if (cfg.place === 'center') T.set(gauss() * 0.25, TABLE.H, rr(0.72, 1.12));      // the arms stand nearer the net than the original did, so they aim deeper to reach the visitor
    else if (cfg.place === 'corners') T.set((Math.random() < 0.5 ? -1 : 1) * rr(0.35, 0.6), TABLE.H, rr(0.8, 1.25));
    else T.set(-Math.sign(this.playerX || 0.01) * rr(0.45, 0.65), TABLE.H, rr(1.0, 1.28));
    if (cfg.place === 'away' && Math.random() < 0.12) T.set(gauss() * 0.3, TABLE.H, rr(0.25, 0.45));
    T.x = clamp(T.x + gauss() * cfg.sigma, -0.7, 0.7); T.z = clamp(T.z + gauss() * cfg.sigma * 0.6, cfg.place === 'center' ? 0.5 : 0.2, 1.3);
    let kind, spd, spin;
    if (cfg.smash && (height > 0.32 || lob)) { kind = 'smash'; spd = lob ? rr(18, 24) : rr(20, 27); spin = rr(50, 150); T.z = rr(0.9, 1.3); }
    else if (height < 0.06 || (ball.w.x > 150 && cfg.spin[1] > 0)) { kind = 'loop'; spd = rr(cfg.spd[0], lerp(cfg.spd[0], cfg.spd[1], 0.6)); spin = rr(cfg.spin[0], cfg.spin[1]); }
    else { kind = 'drive'; spd = rr(cfg.spd[0], cfg.spd[1]); spin = rr(cfg.spin[0] * 0.5, cfg.spin[1] * 0.8); }
    // the arms often meet the ball lower than the original's paddle did, where its pace would find the net or the back wall
    if (kind !== 'smash') spd = Math.min(spd, lerp(7.2, Math.max(7.2, spd), clamp((height - 0.07) / 0.17, 0, 1)));
    return { T, kind, spd, w: V3(spin, Math.random() < 0.3 ? gauss() * spin * 0.5 : 0, 0), dth: gauss() * cfg.sigmaTheta, pace: 1 + gauss() * 0.03, power: clamp(spd / 26, 0, 1) };
  }
  /** That shot played from P: the launch that lands it, with the level's error added. */
  launch(P, shot, w = shot.w, spd = shot.spd, tries = 4) {
    let sol = null, s = spd;
    for (let i = 0; i < tries && !sol; i++) { sol = solveShot(P, shot.T, s, w, 0); if (!sol) s *= shot.kind === 'smash' ? 0.85 : 1.12; }
    if (!sol) return null;
    const th = sol.theta + shot.dth, c = Math.cos(th), sp = s * shot.pace;
    return { v: V3(sp * sol.ux * c, sp * Math.sin(th), sp * sol.uz * c), w: w.clone(), speed: sp };
  }

  // ------------------------------------------------------------ choosing the stroke
  /**
   * The search, a few milliseconds of it per frame: which arm, where on the ball's path, with what
   * stroke. Strokes come from the response network and from the rubber's own equations, and each one
   * is played on the twin (this arm's real state and motors, this ball) before it can be used.
   */
  * search(ball, match) {
    const path = this.path, cfg = this.cfg, react = this.ballT0 + this.react;
    const lob = path.P[3 * path.apex + 1] > TABLE.H + 0.95;
    // where the original would meet it: the top of the bounce, earlier for the better levels, kept a metre off the net
    const early = Math.round((path.apex - path.i0) * (1 - cfg.early)) + path.i0;
    // every place either arm could hold a blade to it, facing about right: how far the move is, and whether there is time
    const cands = [], w = this.probe || (this.probe = new Arm(this.arms[0].base)), sp = clamp((cfg.spd[0] + cfg.spd[1]) / 2, 5, 20); let looked = 0;
    for (let i = path.i0 + 6; i < path.n - 4; i += 6) {
      const x = path.P[3 * i], y = path.P[3 * i + 1], z = path.P[3 * i + 2];
      if (z > -0.80 || z < -2.05 || y > 1.40 || y < 0.62) continue;
      const over = z > -TABLE.halfL - 0.07; if (over && y < TABLE.H + 0.045) continue;
      const t = path.t0 + (i + 1) * H, wait = t - Math.max(this.T, react); if (wait < 0.05) continue;
      _n.set(-x * 0.45, 3.6 / sp, 2).normalize().multiplyScalar(sp); _n.x -= path.V[3 * i]; _n.y -= path.V[3 * i + 1]; _n.z -= path.V[3 * i + 2]; _n.normalize();
      const nx = _n.x, ny = _n.y, nz = _n.z;
      for (let k = 0; k < 2; k++) {
        const base = this.arms[k].base; if (Math.hypot(x - base.x, y - base.y - 0.1, z - base.z - 0.05) > 0.62) continue;
        let top = null;
        for (let m = 0; m < TILTS.length; m++) {
          const N = tilt(nx, ny, nz, TILTS[m]), rim = TABLE.H + 0.012 + BLADE * Math.sqrt(1 - N[1] * N[1]), yy = over ? Math.max(y, rim) : y; if (yy - y > 0.05) continue;
          for (const e of poses([x - N[0] * 0.0225, yy - N[1] * 0.0225, z - N[2] * 0.0225], N, base, this._sols || (this._sols = []))) {
            const far = travel(e.q, this.arms[k].q, this.pace), c = 5 * Math.max(0, 0.08 + far - wait) + 0.35 * far + (m ? 0.10 : 0);
            if (top && c >= top.c) continue;
            w.base = base; w.q.set(e.q); w.kin(); if (clearance(w) < 0.006 || selfGap(w) < 0.006) continue;
            w.qd.fill(0); w.dyn(); const load = heavy(w), cc = c + 0.08 * Math.max(0, load - 2.5); if (load > 4.6 || (top && cc >= top.c)) continue;
            top = { c: cc, far, seed: e.q, flip: e.flip, tilt: m };
          }
        }
        if (++looked % 6 === 0) yield;
        if (!top || wait < (0.05 + top.far) * 0.62) continue;
        const cost = top.c + 0.8 * Math.abs(z + DEPTH + (this.style === 20 ? 0.10 : 0)) + 1.2 * Math.abs(t - path.t0 - early * H) + 0.5 * Math.abs(x - base.x) + (k === this.lastHit ? 0.08 : 0) + 1.2 * Math.max(0, 0.98 - y);
        cands.push({ i, k, t, cost, wait, seed: top.seed, flip: top.flip, tilt: top.tilt, far: top.far });
      }
    }
    cands.sort((p, q) => p.cost - q.cost);
    const good = []; for (const c of cands) { if (good.length >= 9) break; if (!good.some((o) => o.k === c.k && Math.abs(o.i - c.i) < 12)) good.push(c); }
    this.entry.ng = good.length;
    let best = null;
    for (const c of good) {
      if (c.t - this.T < 0.05) continue;
      const r = yield* this.solve(c, path, lob, react);
      if (r && (!best || r.loss < best.loss)) { best = r; this.adopt(best); }
      if (best && best.legal && best.rho < 0.75) break;
    }
    if (!best && !this.plans[0] && !this.plans[1]) { this.entry.out = this.entry.why || (good.length ? 'late' : 'reach'); this.lunge(path, react); }
  }
  adopt(r) {
    const o = 1 - r.arm; this.plans[r.arm] = r; this.plans[o] = null; this.active = r.arm;
    this.entry.out = 'plan'; this.entry.net = r.net; this.entry.rho = r.rho;
  }
  /** One arm, one meeting point: pose, stroke, rehearsal, correction. */
  * solve(c, path, lob, react) {
    const arm = this.arms[c.k], X = arm.base.x, b = this.at(path, c.i, new BallState());
    if (!this.shot || this.shot.lob !== lob) { this.shot = this.chooseShot(b.p, b, lob); this.shot.lob = lob; }
    const shot = this.shot, smax = this.stroke[2];
    // the stroke that would really send it there: pace the motors can give, the spin this rubber leaves on it
    const lv = this.launch(b.p, shot); if (!lv) { this.entry.why = 'noshot'; return null; }
    let want = this.launch(b.p, shot, _w.set(0, 0, 0), clamp(shot.spd, 4, 9)) || lv, f = faceFor(b.v, b.w, want.v, smax);
    want = this.launch(b.p, shot, f.w, f.v.length() / shot.pace) || want; f = faceFor(b.v, b.w, want.v, smax);
    // pace the motors cannot give comes from the level, as it does for the original: then the face is set for that shot
    const mine = !c.tilt && shot.kind !== 'smash' && f.v.length() > this.cfg.spd[0] * 0.85 && f.v.length() < this.cfg.spd[1] * 1.1;
    if (!mine) { want = lv; f = faceFor(b.v, b.w, lv.v, 40); f.s = smax * 0.8; if (c.tilt) f.n.fromArray(tilt(f.n.x, f.n.y, f.n.z, TILTS[c.tilt])); }
    yield;
    const start = Math.max(this.T, react), props = [];
    // the response network, on its own ground: a ball at its contact plane, in its lane, at the pace it was trained on
    const inc = [...posToLocal(b.p, X), ...vecToLocal(b.v)], local = -(shot.T.x - X);
    if (outcome && mine && Math.abs(inc[1] + DEPTH) < 0.09 && Math.abs(inc[0]) < 0.42 && inc[2] > 0.8 && inc[2] < 1.3 && inc[4] < -1.2 && inc[4] > -6.5) {
      const a = outcome.action(inc, local, 1, clamp(shot.spd, 3.2, 5.4)), cp = Math.cos(a[1]);
      props.push({ n: V3(-Math.sin(a[0]) * cp, Math.sin(a[1]), Math.cos(a[0]) * cp), s: a[2] * 0.6, lead: a[3], net: true });
    }
    const block = this.style === 20; props.push({ n: f.n.clone(), s: block ? Math.min(f.s, 1.2) : f.s, lead: 0.018, net: false, block });
    let best = null;
    for (const pr of props) {
      pr.flip = c.flip;
      const off = V3(), n0 = pr.n.clone(); let via; let seed = c.seed, dq = [0, 0, 0, 0, 0], dv = [0, 0, 0, 0, 0], bad = 0;
      for (let it = 0; it < 5; it++) {
        const pl = this.build(c, b.p, off, pr, arm, seed); if (!pl) break;
        seed = pl.q; pl.want = { q: pl.q, qd: pl.qd };
        if (via === undefined) via = detour(arm, arm.q, pl.pre, partsOf(this.arms[1 - c.k], this._still || (this._still = fresh()))); pl.via = via;
        pl.q = pl.q.map((v, i) => clamp(v + dq[i], -RANGE[i], RANGE[i])); pl.qd = pl.qd.map((v, i) => v + dv[i]);
        const r = this.rehearse(arm, pl, path, start); yield;
        // learn from the rehearsal: add what the arm fell short by, joint by joint
        let e = 0; for (let i = 0; i < 5; i++) { const d = pl.want.q[i] - r.q[i]; e = Math.max(e, Math.abs(d)); dq[i] = clamp(dq[i] + 0.8 * d, -0.35, 0.35); dv[i] = clamp(dv[i] + 0.6 * (pl.want.qd[i] - r.qd[i]), -3.5, 3.5); }
        if (!r.ball || r.ball.v.z < 0.6 || r.low < 0 || r.gap < 0.012) {
          if (r.low < 0 && r.low > -0.06) off.y += 0.012 - r.low;
          if (e > 0.5 || ++bad > 2 || r.gap < 0.012) break; continue;
        }
        const g = predict(r.ball, { maxT: 1.8, until: (q, t, ev) => ev.some((x) => x.type !== 'nearmiss') }), l = g.events.find((x) => x.type !== 'nearmiss');
        const legal = mine ? !!l && l.type === 'table' && l.side === 0 : r.n.dot(f.n) > 0.94;
        const loss = 0.5 * r.rho + (!mine ? 4 * (1 - r.n.dot(f.n)) : legal ? 0.25 * Math.abs(l.x - shot.T.x) + 0.25 * Math.abs(l.z - shot.T.z) : 1.2) + (pr.net ? 0 : 0.12) + c.cost * 0.15;
        if (!best || loss < best.loss) best = { ...pl, q0: null, arm: c.k, loss, net: pr.net, legal, rho: r.rho, checked: true, miss: false, mine, face: f.n.clone(), shot, P: b.p.clone(), dq: dq.slice(), dv: dv.slice() };
        if (legal && r.rho < 0.4) break;
        if (!mine) { pr.n.addScaledVector(_d.copy(f.n).sub(r.n), 0.7).normalize(); continue; }
        _d.copy(want.v).normalize().sub(_n.copy(r.ball.v).normalize()); pr.n.addScaledVector(_d, 0.5).normalize();
        pr.s = clamp(pr.s + 0.35 * (want.v.length() - r.ball.v.length()), 0, pr.block ? 1.2 : smax);
        if (pr.n.dot(n0) < 0.8) break;
      }
      if (best && best.legal && best.rho < 0.6) break;
    }
    return best;
  }
  /** Joint pose, joint speeds and cocked pose for a stroke with face n at speed s through P. */
  build(c, P, off, pr, arm, seed) {
    const n = pr.n, base = arm.base;
    const up = _v.set(-n.x * n.y, 1 - n.y * n.y, -n.z * n.y).multiplyScalar(1 / Math.max(0.3, Math.sqrt(1 - n.y * n.y)));
    const over = P.z > -TABLE.halfL - 0.06, lift = over ? clamp(0.865 - P.y, 0, 0.05) : 0;
    const t = [P.x - n.x * 0.0225 + up.x * lift + off.x, P.y - n.y * 0.0225 + up.y * lift + off.y, P.z - n.z * 0.0225 + up.z * lift + off.z];
    if (over) t[1] = Math.max(t[1], TABLE.H + 0.012 + BLADE * Math.sqrt(1 - n.y * n.y));
    let sol = null; const N = [n.x, n.y, n.z], M = [-n.x, -n.y, -n.z];
    const ok = (r) => r.ep < 0.012 && r.en < 0.22;
    if (seed) { const q = seed, f = pr.flip ? M : N, r = ik(t, f, base, q, { iters: 10 }); if (ok(r)) sol = { q: r.q, c: travel(r.q, arm.q, this.pace) }; }
    if (!sol) {
      const w = this.probe || (this.probe = new Arm(base)), all = poses(t, N, base, this._sols || (this._sols = []));
      for (const s of all) s.c = travel(s.q, arm.q, this.pace);
      all.sort((x, y) => x.c - y.c);
      for (const s of all) {                                       // nearest first: the first one that is clear is the one
        const r = ik(t, s.flip ? M : N, base, s.q, { iters: 8 }); if (!ok(r)) continue;
        w.base = base; w.q.set(r.q); w.qd.fill(0); w.kin(); if (clearance(w) < 0.004 || selfGap(w) < 0.004) continue; w.dyn(); if (heavy(w) > 4.6) continue;
        sol = { q: r.q, c: travel(r.q, arm.q, this.pace), flip: s.flip }; break;
      }
      if (!sol) return null; pr.flip = sol.flip;
    }
    const q = sol.q, qd = swingSpeed(q, N, pr.s, base, this.stroke[0]);
    // cocked: the same pose drawn back along the stroke, as far as the servo can carry it through in time
    const dur = this.stroke[1], pre = q.map((v, i) => clamp(v - qd[i] * (pr.block ? 0.04 : dur * 0.5), -RANGE[i], RANGE[i]));
    return { tc: c.t, q, qd, pre, dur, stop: 0.12, far: sol.c, lead: pr.lead, flip: pr.flip };
  }
  /** Play the stroke on the twin against the ball's path: the joints it really reaches at the ball, and the ball it sends back. */
  rehearse(arm, pl, path, start) {
    const tw = this.twin.copyFrom(arm); let t = this.T, tick = this.tick, i = Math.round((t - path.t0) / H) - 1;
    const pad = this._pad || (this._pad = { pos: V3(), posPrev: V3(), vel: V3(), normal: V3(), radius: BLADE, thick: HALF * 2, owner: 1, active: true, cooldown: 0, assist: 1 });
    const others = partsOf(this.arms[arm === this.arms[0] ? 1 : 0], this._still || (this._still = fresh())), ev = [], b = _c, out = { ball: null, rho: 9, low: 1, gap: 9, q: null, qd: null, t: 0 };
    pl.q0 = null; tw.kin(); tw.dyn();
    for (; t < pl.tc + 0.03; t += H, i++) {
      if (tick <= 0) {
        if (t >= start) { strokeTarget(pl, t + TICK, tw, this.tgt); guard(tw, this.tgt, t > pl.tc - 0.10 ? others : null, 0.006); servo(tw, this.tgt, this.drive); if (t > start + 0.05) out.low = Math.min(out.low, clearance(tw)); if (t > pl.tc - 0.08) out.gap = Math.min(out.gap, armGap(tw, null, others)); }
        tick += TICK;
      }
      tick -= H;
      pad.posPrev.set(tw.pos[0], tw.pos[1], tw.pos[2]);
      tw.step(H, this.drive); tw.kin(); touch(tw);
      if (!out.q && t + H >= pl.tc) { out.q = Array.from(tw.q); out.qd = Array.from(tw.qd); if (out.ball) break; }
      if (out.ball || t < pl.tc - 0.05 || i < path.i0 || i + 1 >= path.n) continue;
      pad.pos.set(tw.pos[0], tw.pos[1], tw.pos[2]); pad.vel.copy(pad.pos).sub(pad.posPrev).divideScalar(H); pad.normal.set(tw.nrm[0], tw.nrm[1], tw.nrm[2]); pad.cooldown = 0;
      this.at(path, i + 1, b); b.pPrev.set(path.P[3 * i], path.P[3 * i + 1], path.P[3 * i + 2]); ev.length = 0;
      if (collidePaddle(b, pad, ev, rnd, 0, 1)) { out.ball = new BallState().copy(b); out.rho = ev[0].rho; out.t = t + H; out.n = pad.normal.clone(); if (out.n.z < 0) out.n.negate(); out.low = Math.min(out.low, clearance(tw)); if (out.q) break; }
    }
    if (!out.q) { out.q = Array.from(tw.q); out.qd = Array.from(tw.qd); }
    return out;
  }
  /** Out of reach: go for it anyway, and come up short. */
  lunge(path, react) {
    const i = Math.min(path.n - 1, Math.max(path.i0 + 8, path.apex)), x = path.P[3 * i], k = x < 0 ? 0 : 1, b = this.arms[k].base;
    this.stretch = { k, yaw: clamp(Math.atan2(x - b.x, Math.max(0.12, path.P[3 * i + 2] - b.z + 0.25)), -1.5, 1.5), from: react, to: path.t0 + (i + 1) * H + 0.12 };
  }

  // ------------------------------------------------------------ every frame
  update(dt, ball, match, now, playerX, ev) {
    this.playerX = playerX; this.posPrev.copy(this.pos); dt = clamp(dt, 0, 0.05);
    if (this.clock === null || Math.abs(now - dt - this.T) > 0.1) this.T = now - dt;
    this.clock = now;
    const live = match.state === 'IN_PLAY';
    if (match.state === 'SERVE_WAIT' && match.server === 1) this.serveWait(dt, ball, match, ev);
    else if (this.servePhase !== 'idle' && match.state !== 'TOSS') this.servePhase = 'idle';
    if (!live && match.state !== 'TOSS' && match.state !== 'SERVE_WAIT') { this.job = null; this.path = null; if (this.plans[0] || this.plans[1]) for (let k = 0; k < 2; k++) if (this.plans[k] && this.T > this.plans[k].tc + 0.1) this.plans[k] = null; }
    // the flight network reads the ball every 10 ms from the moment it leaves the visitor's blade
    if (live && match.lastHitter === 0 && this.path) this.watch(ball);
    if (this.serveJob && match.state === 'TOSS') { const lim = performance.now() + 4; let n = 0; do { if (this.serveJob.next().done) { this.serveJob = null; break; } } while (++n < 3 || performance.now() < lim); }
    if (this.job) { const lim = performance.now() + 2.2; let n = 0; do { if (this.job.next().done) { this.job = null; break; } } while (++n < 3 || performance.now() < lim); }
    this.pose(match, ball, dt);
    // arms and ball together, in steps of 2 ms, so blade and ball meet when they really meet
    const n = Math.max(1, Math.round(dt / H)), h = dt / n;
    const meet = (live && match.lastHitter === 0 && match.bounces[1] === 1) || (live && match.lastHitter === 0 && this.path) || (match.state === 'TOSS' && match.server === 1);
    const b = this._ball || (this._ball = new BallState()); b.copy(ball); const sub = this._ev || (this._ev = []); sub.length = 0;
    let hit = null, bounced = match.bounces[1]; this.f0 = this.T;
    const jug = match.state === 'SERVE_WAIT' && match.server === 1 ? this.juggle : null;
    for (let i = 0; i < n; i++) {
      this.advance(h);
      if (jug && this.T >= jug.at) this.keepUp(jug, h, match, ball, ev);
      if (!meet || hit) continue;
      const e0 = sub.length; stepWorld(b, none, h, sub, rnd);
      for (let j = e0; j < sub.length; j++) if (sub[j].type === 'table') bounced++;
      for (let k = 0; k < 2 && !hit; k++) {
        const pl = this.plans[k]; if (!pl || pl.miss || pl.done || pl.juggle || Math.abs(this.T - pl.tc) > 0.06) continue;
        if (match.state === 'IN_PLAY' ? bounced !== 1 : !pl.serve) continue;
        const one = []; this.pads[k].cooldown = 0; b.pPrev.copy(b.p).addScaledVector(b.v, -h);
        if (collidePaddle(b, this.pads[k], one, rnd, 0, 1)) { hit = { k, pl, e: one[0] }; pl.done = true; }
      }
    }
    if (hit) this.strike(hit, ball, b, sub, ev);
    this.sync(dt);
  }
  /** Contact. The rubber has spoken; if that is the level's shot it stands, otherwise the level's own launch is used, from the same point. */
  strike({ k, pl, e }, ball, b, sub, ev) {
    const speedIn = ball.v.length(), shot = pl.shot; let own = true;
    const v = b.v.clone(), w = b.w.clone();
    this.lastHit = k; this.active = k; this.path = null; this.job = null;
    pl.stop = 0.13 + 0.10 * (shot ? shot.power : 0.4);                  // a harder shot follows through further
    if (pl.serve) {
      const sol = pl.sol; own = false;
      this.lastTurn = v.angleTo(sol.v); v.copy(sol.v); w.copy(sol.w);
    } else {
      const land = this.lands(b), cfg = this.cfg, sp = v.length();
      const paced = shot.kind !== 'smash' && sp > cfg.spd[0] * 0.85 && sp < cfg.spd[1] * 1.1;
      let lv = this.launch(b.p, shot), reach = true;
      if (cfg.place === 'center') {                               // the two friendly levels keep the ball coming: deeper, if it would die on the table
        const carries = (v0, w0) => { const g = predict(_c.set(b.p, v0, w0), { maxT: 2, until: (q, t, x) => q.p.z > 1.45 || countType(x, 'table') > 1 || x.some((y) => y.type === 'floor' || y.type === 'netin') }); return g.state.p.z > 1.45; };
        reach = carries(b.v, b.w); const wrong = lv && !this.lands(_c.set(b.p, lv.v, lv.w));
        for (let m = 0; m < 3 && lv && !wrong && !carries(lv.v, lv.w); m++) { shot.T.z = Math.min(1.22, Math.max(0.75, shot.T.z + 0.15)); shot.spd *= 1.05; lv = this.launch(b.p, shot) || lv; }
      }
      const meant = lv ? this.lands(_c.set(b.p, lv.v, lv.w)) : land;
      if (lv && !(paced && reach && land === meant)) { own = false; this.lastTurn = v.angleTo(lv.v); v.copy(lv.v); w.copy(lv.w); } else this.lastTurn = 0;
      Object.assign(this.entry, { out: 'hit', arm: k, legal: own ? land : meant, physLegal: land, own, turn: this.lastTurn, phys: sp, rho: e.rho, net: pl.net, mine: pl.mine, face: Math.acos(Math.min(1, Math.abs(this.blades[k].normal.dot(faceFor(ball.v, ball.w, v, 40).n)))), z: b.p.z, x: b.p.x, y: b.p.y, blade: this.blades[k].vel.length(), dt: this.T - pl.tc, speedOut: v.length(), kind: shot.kind });
    }
    for (const x of sub) if (x.type !== 'nearmiss') ev.push(x);
    ball.set(b.p, v, w);
    ev.push({ type: 'paddle', owner: 1, serve: !!pl.serve, speedIn, edge: false, slip: false, rho: Math.min(1, e.rho), point: b.p.clone(), normal: v.clone().normalize(), padSpeed: v.length() * 0.6, brush: w.length() * BALL.R, spin: w.length(), speedOut: v.length(), quality: !pl.serve && shot.kind === 'smash' ? 'PERFECT' : 'GOOD', kind: pl.serve ? 'serve' : shot.kind, arm: k });
  }
  /** One step of the ball on the tosser's blade. */
  keepUp(j, h, match, ball, ev) {
    if (match.state !== 'SERVE_WAIT') return;
    const k = this.tosser, pad = this.pads[k], b = j.b, one = this._one || (this._one = []); one.length = 0;
    if (!this.plans[k] && !j.wait) this.planJuggle();
    b.pPrev.copy(b.p); airStep(b, h); pad.cooldown = 0;
    if (b.v.y < 0 && collidePaddle(b, pad, one, rnd, 0, 1)) {
      j.n++; this.plans[k] && (this.plans[k].done = true); const e = one[0], pl = this.plans[k];
      // a touch that came out crooked is straightened by what the wrist would have done
      if (pl && b.v.distanceTo(pl.out) < 1.2) b.v.lerp(pl.out, 0.85); b.w.multiplyScalar(0.3);
      if (j.toss && !(pl && b.v.distanceTo(pl.out) < 0.35)) j.toss = false;                         // not a toss worth serving: keep it up and try again
      this.lastTouch = { off: e.rho, err: pl ? b.v.distanceTo(pl.out) : 9 };
      if (!j.toss) ev.push({ type: 'paddle', owner: 1, juggle: true, speedIn: e.speedIn, edge: false, slip: false, rho: e.rho, point: b.p.clone(), normal: V3(0, 1, 0), padSpeed: 0.3, brush: 0, spin: 0, speedOut: b.v.length(), quality: 'GOOD', kind: 'juggle', arm: k });
      if (j.toss) {
        // main steps the ball a whole frame from here, so hand it over as it would have been when the frame began
        const back = this.T - this.f0; ball.copy(b); ball.p.addScaledVector(b.v, -back); ball.p.y -= 4.905 * back * back; ball.v.y += 9.81 * back; match.toss(); ev.push({ type: 'toss', owner: 1 }); this.servePhase = 'toss'; this.plans[k] = pl; this.serveJob = this.planServe(this.traceToss(b)); return; }
      this.plans[k] = null; this.planJuggle();
    } else if (b.p.y < TABLE.H + 0.03) { this.plans[k] = null; this.drop(); j.n = 0; }
    ball.copy(b);
  }
  lands(b) { const g = predict(b, { maxT: 2, until: (q, t, x) => x.some((y) => y.type !== 'nearmiss') }), e = g.events.find((x) => x.type !== 'nearmiss'); return !!e && e.type === 'table' && e.side === 0; }

  watch(ball) {
    while (this.T >= this.histT + 0.01 - 1e-6 && this.hist.length < 300) { this.histT += 0.01; _p.copy(ball.p).addScaledVector(ball.v, this.histT - this.T); this.hist.push(posToLocal(_p, 0)); }
    if (!flight || this.hist.length < 8 || this.path.tb < this.T) return;
    const r = flight.predict(this.hist.slice(-34)); this.read = { x: -r.p[0], y: r.p[2], t: this.histT + 0.02 + r.t, vz: r.v[1] };
    // until the bounce the blade waits where the network says the ball will come through, not where the game knows it will
    const pa = this.path; if (pa.gate === undefined) { pa.gate = null; for (let i = pa.i0; i < pa.n; i++) if (pa.P[3 * i + 2] <= -DEPTH) { pa.gate = pa.P[3 * i]; break; } }
    if (pa.gate !== null) { this.aim = clamp(this.read.x - pa.gate, -0.15, 0.15); this.entry.aim = this.aim; }
  }
  /** What each arm wants when it is not in the middle of a stroke. */
  pose(match, ball, dt) {
    const T = this.T, busy = this.plans[0] ? 0 : this.plans[1] ? 1 : -1, react = (this.ballT0 || 0) + this.react;
    for (let k = 0; k < 2; k++) {
      const s = k ? 1 : -1, b = this.arms[k].base; let q = this.restPose(k), tau = 0.16;
      if (match.state === 'IN_PLAY' && match.lastHitter === 0 && this.path) {
        // before the stroke is settled the arms go where the network says the ball will be
        const x = this.read ? this.read.x : null;
        if (busy === 1 - k) { q[0] = s * 0.62; q[1] -= 0.45; q[2] += 0.25; tau = 0.10; }     // the other arm has it: out of the way, blade back
        else if (busy < 0 && x !== null && T > react) { q[0] = clamp(Math.atan2(x - b.x, 0.30), -1.2, 1.2); q[1] += clamp((0.98 - this.read.y) * 1.2, -0.25, 0.2); tau = 0.05; if (k === (x < 0 ? 1 : 0) && Math.abs(x) > 0.06) { q = this.restPose(k); q[0] = s * 0.4; } }
      } else {
        const look = match.state === 'IN_PLAY' ? ball.p.x : this.playerX;
        q[0] += clamp((look - b.x) * 0.22, -0.28, 0.28);                                       // eyes on the visitor
        q[1] += 0.022 * Math.sin(T * 2.1 + k * 1.9); q[3] += 0.03 * Math.sin(T * 1.7 + k * 2.6);
        if (match.state === 'POINT_OVER' || match.state === 'GAME_OVER') tau = this.react2(match, k, q, s) || tau;
      }
      if (this.stretch && this.stretch.k === k && T > this.stretch.from) { if (T > this.stretch.to) this.stretch = null; else { q = [this.stretch.yaw, 1.25, 0.15, 1.7, READY[4]]; tau = 0.05; } }
      if (match.server === 1 && (match.state === 'SERVE_WAIT' || match.state === 'POINT_OVER' && match.pointTimer < 0.55)) {
        const next = match.state === 'SERVE_WAIT' ? this.tosser : this.tosser === undefined ? 0 : 1 - this.tosser;
        if (k === next) { q = HOLD.q[k].slice(); tau = 0.12; } else if (match.state === 'SERVE_WAIT' && this.cocked) { q = this.cocked.slice(); tau = 0.15; } else { q[0] = s * 0.35; q[1] -= 0.12; }
      } else if (match.state === 'TOSS' && match.server === 1 && k === this.tosser) { q = HOLD.q[k].slice(); q[0] += s * 0.75; q[1] -= 0.55; tau = 0.09; }
      if (this.arms[k].jam > 0.15) q = this.restPose(k); else if (!this.plans[k] && !open(this.arms[k], this.soft[k], q)) q = [this.soft[k][0] * 0.5 + q[0] * 0.5, OVER[1], OVER[2], OVER[3], q[4]];
      this.idle[k] = q; this.tauOf = this.tauOf || [0, 0]; this.tauOf[k] = tau;
    }
  }
  /** How they take a point: the one that won it holds its blade up and waggles it, its partner nods; the one that lost it lays its blade down flat, and its partner turns to look at it. */
  react2(match, k, q, s) {
    const lp = match.lastPoint; if (!lp || lp.let) return 0;
    if (this.mood === null || this.mood.at !== match.totalPoints) this.mood = { at: match.totalPoints, t0: this.T, won: lp.winner === 1, big: match.state === 'GAME_OVER' || lp.rally >= 6 };
    const m = this.mood, t = this.T - m.t0 - 0.05 - (k === this.active ? 0 : 0.12), over = match.state === 'GAME_OVER';
    if (t < 0) return 0; const e = over ? Math.min(1, t * 3) : Math.min(1, t * 5) * clamp((1.15 - t) * 4, 0, 1); if (e <= 0) return 0;
    if (m.won) {
      if (k === this.active || m.big) { q[1] += (0.5 - q[1]) * e; q[2] += (1.2 - q[2]) * e; q[3] += (0.5 - q[3]) * e; q[4] += 0.45 * e * Math.sin(t * 13 + k * 1.2); q[0] += s * 0.12 * e; }
      else q[3] -= 0.32 * e * (0.5 - 0.5 * Math.cos(t * 12));
    } else if (k === this.active || over) { for (let j = 1; j < 5; j++) q[j] += (DOWN[j - 1] - q[j]) * e; q[0] += 0.10 * e * Math.sin(t * (over ? 4 : 9)); }
    else q[0] -= s * 0.75 * e;
    return 0.07;
  }
  /** Both arms forward by h, servos on a 10 ms tick. */
  advance(h) {
    this.T += h;
    if (this.path && this.T > this.path.tb) this.aim = 0;
    this.lean += ((this.aim || 0) / 0.32 - this.lean) * (1 - Math.exp(-h / 0.035));
    const due = this.tick <= 0; if (due) this.tick += TICK; this.tick -= h;
    for (let k = 0; k < 2; k++) {
      const a = this.arms[k], pl = this.plans[k]; a.damp = this.juggle && k === this.tosser && this.servePhase === 'wait' ? Math.max(this.damp, LOOSE.club[0]) : this.damp;   // a steadier hand for keeping the ball up
      if (due) {
        const t = pl ? this.T - h - pl.tc : 0, start = pl ? Math.max(pl.serve || pl.juggle ? 0 : (this.ballT0 || 0) + this.react, 0) : 0;
        if (pl && this.T - h >= start && t < pl.stop + 0.03) { strokeTarget(pl, this.T - h + TICK, a, this.tgt); if (this.lean && !pl.serve && !pl.juggle) this.tgt[0] = clamp(this.tgt[0] + this.lean, -RANGE[0], RANGE[0]); for (let i = 0; i < 5; i++) this.soft[k][i] = clamp(a.q[i] + 0.06 * a.qd[i], -RANGE[i], RANGE[i]); }
        else {
          if (pl && t >= pl.stop + 0.03) { this.plans[k] = null; }
          const u = 1 - Math.exp(-TICK / this.tauOf[k]);
          for (let i = 0; i < 5; i++) { const m = 0.030 * this.drive; this.soft[k][i] += clamp((this.idle[k][i] - this.soft[k][i]) * u, -m, m); this.tgt[i] = this.soft[k][i] + a.h[i] / KP; }
        }
        const mine = pl && pl.checked; if (!(a.jam > 0.15)) guard(a, this.tgt, partsOf(this.arms[1 - k], this._side || (this._side = partsOf(this.arms[1 - k], fresh()))), mine ? 0.006 : 0.03);
        servo(a, this.tgt, this.drive);
      }
      const p = this.blades[k]; p.prev.set(a.pos[0], a.pos[1], a.pos[2]);
      a.step(h, this.drive); a.kin();
      // folded into itself against a joint stop, where being pushed off the surface cannot free it: let the servos unfold it to the ready pose
      if (a.jam > 0 || this.T > (a.look || 0) || this.T < a.look - 1) { a.look = this.T + 0.1; if (selfGap(a) < -0.004) { a.jam = (a.jam || 0) + (a.jam ? h : 1e-6); if (a.jam > 0.15) { this.plans[k] = null; this.idle[k] = this.restPose(k); } } else a.jam = 0; }
      if (!(a.jam > 0.15) && touch(a, partsOf(this.arms[1 - k], this._side || (this._side = fresh())))) this.touches = (this.touches || 0) + 1;
      p.pos.set(a.pos[0], a.pos[1], a.pos[2]); p.vel.copy(p.pos).sub(p.prev).divideScalar(h); p.normal.set(a.nrm[0], a.nrm[1], a.nrm[2]);
    }
  }
  sync() { const p = this.blades[this.active]; this.pos.copy(p.pos); this.normal.copy(p.normal); this.vel.copy(p.vel); this.flip = 0; }

  // ------------------------------------------------------------ the serve, in doubles
  /**
   * An arm has no free hand, so the pair serve together: one keeps the ball bouncing on its flat blade,
   * knocks it up, and the other serves it. Every bounce is a planned stroke against the same physics.
   */
  serveWait(dt, ball, match) {
    if (this.servePhase === 'idle') {
      this.servePhase = 'wait'; this.serveTimer = rr(1.0, 1.8) + (match.totalPoints === 0 ? 1.6 : 0);
      this.tosser = this.tosser === undefined ? 0 : 1 - this.tosser; this.plans = [null, null]; this.serveJob = null; this.stretch = null;
      this.juggle = { at: this.T + 0.30, n: 0, b: new BallState() }; this.drop(); this.cock();
    }
    if (this.servePhase === 'toss') {                              // that toss was let drop: take the ball again
      this.servePhase = 'wait'; this.serveTimer = 0.7; this.plans = [null, null]; this.serveJob = null; this.juggle = { at: this.T + 0.35, n: 0, b: new BallState() }; this.drop(); this.cock();
    }
    const j = this.juggle; this.serveTimer -= dt;
    if (this.T < j.at) { ball.set(j.b.p, _v.set(0, 0, 0)); return; }
    ball.copy(j.b);
  }
  holdX() { return (this.tosser ? 1 : -1) * 0.17; }
  /** The ball drops in from above the blade that will keep it up. */
  drop() { this.juggle.b.set(_p.set(this.holdX(), HOLD.y + 0.34, HOLD.z), _v.set(0, 0, 0)); }
  /** The other arm waits drawn back where the toss will come down. */
  cock() {
    const k = 1 - this.tosser, arm = this.arms[k], P = V3(this.holdX() * -0.22, 1.03, -1.09); let got = null;
    for (let i = 0; i < 4; i++) {                                 // a serve this arm can wind up for and swing through without brushing anything
      const sol = this.solveServe(P), f = faceFor(_v.set(0.4, -2, 0), _w.set(0, 0, 0), sol.v, 20), pl = this.build({ i: 0, k, t: 0 }, P, V3(), { n: f.n, s: 0.9 * this.drive, lead: 0 }, arm, null);
      const good = pl && open(arm, pl.pre, pl.q) && Math.max(...pl.pre.map((v, j) => Math.abs(v) / RANGE[j])) < 0.93;
      if (!got || good) got = { sol, f, pl }; if (good) break;
    }
    this.serveN = got.f.n.clone(); this.serveSol = got.sol; this.cocked = got.pl ? got.pl.pre : null; this.serveQ = got.pl ? got.pl.q : null;
  }
  /** Where the ball comes back down to height y: seconds from now. */
  static fall(b, y) { const v = b.v.y, d = b.p.y - y; return (v + Math.sqrt(Math.max(0, v * v + 2 * 9.81 * d))) / 9.81; }
  /** Plan the next touch: an ordinary bounce back over the hold point, or the toss across to the other arm. */
  planJuggle() {
    const j = this.juggle, k = this.tosser, b = new BallState().copy(j.b), t = Math.max(0.02, ArmBot.fall(b, HOLD.y + 0.0225));
    for (let i = 0, n = Math.round(t / H); i < n; i++) airStep(b, H);
    const toss = this.serveTimer <= t + 0.02 && j.n > 1, up = toss ? 2.15 : 1.35, T = ArmBot.fall({ v: { y: up }, p: { y: b.p.y } }, toss ? 1.03 : HOLD.y + 0.0225);
    const tx = toss ? this.holdX() * -0.22 : this.holdX(), tz = toss ? -1.09 : HOLD.z;
    const out = _d.set((tx - b.p.x) / T, up, (tz - b.p.z) / T).clone(), f = faceFor(b.v, b.w, out, 0.85);
    if (!toss && out.y < 0.82 * -b.v.y) f.s = Math.max(-0.5, (out.y + 0.82 * b.v.y) / 1.82);      // a high ball is caught softly
    const arm = this.arms[k], n = f.n, seed = HOLD.q[k], P = [b.p.x - n.x * 0.0225, b.p.y - n.y * 0.0225, b.p.z - n.z * 0.0225];
    const r = ik(P, [n.x, n.y, n.z], arm.base, seed, { iters: 20 }); j.toss = toss;
    if (r.ep > 0.02) { this.plans[k] = null; return; }
    const qd = swingSpeed(r.q, [n.x, n.y, n.z], f.s, arm.base, 3), dur = 0.12;
    if (f.s < 0) { const g = swingSpeed(r.q, [n.x, n.y, n.z], -f.s, arm.base, 3); for (let i = 0; i < 5; i++) qd[i] = -g[i]; }
    this.plans[k] = { tc: this.T + t, q: r.q, qd, pre: r.q.map((v, i) => v - qd[i] * dur * 0.5), dur, stop: 0.05, far: travel(r.q, arm.q, this.pace), juggle: true, arm: k, out };
  }
  /** The ball is up: the serve itself is the original's solveServe, struck by the other arm where the toss comes down. */
  * planServe(path) {
    const k = 1 - this.tosser, arm = this.arms[k]; let best = null;
    for (const y of [1.03, 1.0, 1.06, 0.97, 1.1]) {
      let i = 0; for (let m = 1; m < path.n; m++) if (path.V[3 * m + 1] < 0 && path.P[3 * m + 1] <= y) { i = m; break; }
      if (!i) continue; const b = this.at(path, i, new BallState());
      // the serve the arm is already cocked for, if it still lands from here; otherwise the nearest one that does
      let sol = null, dot = -2; const g = predict(_c.set(b.p, this.serveSol.v, this.serveSol.w), { maxT: 2.2, until: (q, t, ev) => countType(ev, 'table') >= 2 || ev.some((x) => x.type === 'netin' || x.type === 'floor' || x.type === 'netclip') }), tb = g.events.filter((x) => x.type === 'table');
      if (tb.length > 1 && tb[0].side === 1 && tb[1].side === 0 && tb[1].z > 0.5 && tb[1].z < 1.27 && Math.abs(tb[1].x) < 0.68 && !g.events.some((x) => x.type === 'netclip')) sol = this.serveSol;
      else for (let m = 0; m < 3; m++) { const o = this.solveServe(b.p), d = faceFor(b.v, b.w, o.v, 20).n.dot(this.serveN); if (d > dot) { dot = d; sol = o; } yield; }
      const f = faceFor(b.v, b.w, sol.v, 20), pr = { n: f.n.clone(), s: 0.9 * this.drive, lead: 0, net: false }, c = { i, k, t: path.t0 + (i + 1) * H, cost: 0 };
      let seed = sol === this.serveSol ? this.serveQ : null; const dq = [0, 0, 0, 0, 0], dv = [0, 0, 0, 0, 0], off = V3();   // the pose it is already wound up for
      for (let it = 0; it < 4; it++) {
        const pl = this.build(c, b.p, off, pr, arm, seed); if (!pl) break; seed = pl.q; const want = pl;
        const run = { ...pl, q: pl.q.map((v, m) => v + dq[m]), qd: pl.qd.map((v, m) => v + dv[m]) }, r = this.rehearse(arm, run, path, this.T); yield;
        for (let m = 0; m < 5; m++) { dq[m] = clamp(dq[m] + 0.8 * (want.q[m] - r.q[m]), -0.35, 0.35); dv[m] = clamp(dv[m] + 0.5 * (want.qd[m] - r.qd[m]), -2, 2); }
        if (!r.ball || r.gap < 0.01) continue;
        const loss = r.rho + 5 * (1 - r.n.dot(f.n));
        if (!best || loss < best.loss) { best = { ...run, q0: null, arm: k, loss, serve: true, sol, checked: true }; this.plans[k] = best; this.active = k; }
        if (loss < 0.35) return;
      }
      if (best) return;
    }
  }
  traceToss(ball) {
    const b = _b.copy(ball), P = [], Vv = [], W = []; const ev = [];
    for (let i = 0; i < 600 && b.p.y > 0.8; i++) { ev.length = 0; airStep(b, H); P.push(b.p.x, b.p.y, b.p.z); Vv.push(b.v.x, b.v.y, b.v.z); W.push(b.w.x, b.w.y, b.w.z); }
    return { t0: this.T, P, V: Vv, W, n: P.length / 3, i0: 0, apex: 0 };
  }
}
