// The two networks from the AURORA self-play policy, running in plain JS on their trained weights
// (assets/arm/brain.json): Flight reads where a ball is going from its last 34 positions at 100 Hz,
// Outcome predicts what a stroke will do to it and so picks the stroke. Ported from flight.py and
// forward.py. Coordinates are the policy's local frame: the arm stands at y = -1.32 facing +y, z up,
// x measured from the arm's own lane. toLocal() and friends convert from PongPing's frame.
export const DEPTH = 1.085;
const LAGS = [2, 4, 7, 10, 14, 18, 23, 28, 33];
const FLIGHT_Y = [0.065, 0.078, 0.099, 0.43, 0.72, 1.25, 62, 27, 25];
const clip = (v, a, b) => (v < a ? a : v > b ? b : v);

/** Tanh layers, linear at the end. shape [in, out], row-major by input as numpy's x @ w. */
class Net {
  constructor(j, n) {
    this.layers = [];
    for (let i = 0; i < n; i++) { const w = j['w' + i]; this.layers.push({ a: w.shape[0], b: w.shape[1], w: Float64Array.from(w.data), c: Float64Array.from(j['b' + i].data), y: new Float64Array(w.shape[1]) }); }
  }
  run(x) {
    for (let k = 0; k < this.layers.length; k++) {
      const { a, b, w, c, y } = this.layers[k];
      y.set(c);
      for (let i = 0; i < a; i++) { const v = x[i]; if (v === 0) continue; for (let j = 0, p = i * b; j < b; j++, p++) y[j] += v * w[p]; }
      if (k < this.layers.length - 1) for (let j = 0; j < b; j++) y[j] = Math.tanh(y[j]);
      x = y;
    }
    return x;
  }
}

/** Ball history as [x, y, z] rows, newest last, 10 ms apart. */
export class Flight {
  constructor(json) { this.net = new Net(json, 4); this.x = new Float64Array(31); }
  predict(h) {
    const n = h.length, last = h[n - 1], X = this.x, v3 = [0, 0, 0];
    X[0] = last[0] / 0.28; X[1] = last[1] / 0.80; X[2] = (last[2] - 1) / 0.20;
    for (let k = 0; k < 9; k++) {
      const i = Math.min(LAGS[k], n - 1), p = h[n - 1 - i], s = 1 / (0.01 * i);
      const vx = (last[0] - p[0]) * s, vy = (last[1] - p[1]) * s, vz = (last[2] - p[2]) * s;
      if (k === 3) { v3[0] = vx; v3[1] = vy; v3[2] = vz; }
      X[3 + 3 * k] = vx / 0.76; X[4 + 3 * k] = vy + 3.45; X[5 + 3 * k] = (vz - 0.1) / 1.65;
    }
    X[30] = Math.min(n, 34) / 17 - 1;
    for (let i = 0; i < 31; i++) X[i] = clip(X[i], -7, 7);
    const dt = (last[1] + DEPTH) / Math.max(1, -v3[1]) - 0.02;
    const y = this.net.run(X), o = [dt, last[0] + v3[0] * (dt + 0.02), 0.94, v3[0], -3.13, 1.10, 0, 0, 0];
    for (let i = 0; i < 9; i++) o[i] += y[i] * FLIGHT_Y[i];
    // seconds until the ball is at the arm, its position and velocity there, and its spin
    return { t: o[0], p: [o[1], -DEPTH, o[2]], v: [o[3], o[4], o[5]], w: [clip(o[6], -165, 165), clip(o[7], -165, 165), clip(o[8], -165, 165)] };
  }
}

const OC = [0, 0.94, 0, -3.1, 1.2, 0.5], OS = [0.105, 0.073, 0.72, 0.78, 1.1, 0.65];
const AC = [0, 0.13, 1.05, 0.022], AS = [0.15, 0.17, 0.51, 0.017];
const YC = [0, 0.50, 3.5, 1.0], YS = [0.38, 0.62, 1.00, 0.13];
const LOW = [-0.55, -0.24, 0.18, -0.015], HIGH = [0.55, 0.72, 2.55, 0.070], SPREAD = [0.12, 0.135, 0.48, 0.015];

/** The geometric stroke the policy starts from: the face bisects the way in and the way out. */
export function baseAction(inc, goal) {
  const [x, , z, vx, vy, vz] = inc;
  const dx = (goal - x) * 4 / 2.27 - vx, dy = 4 - vy, dz = 1.95 - 1.9 * (z - 0.955) - vz;
  return [Math.atan2(dx, dy), Math.atan2(dz, Math.hypot(dx, dy)), 0.88, 0.018];
}
export class Outcome {
  constructor(json, seed = 875) {
    this.net = new Net(json, 3); this.goals = json.goals.data; this.x = new Float64Array(10);
    // the policy's fixed search pattern: rest, each axis both ways, then 40 normal draws
    let s = seed >>> 0; const u = () => { s = (s + 0x6D2B79F5) >>> 0; let t = Math.imul(s ^ (s >>> 15), 1 | s); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; };
    const g = () => Math.sqrt(-2 * Math.log(1 - u())) * Math.cos(2 * Math.PI * u());
    this.off = [[0, 0, 0, 0]];
    for (const m of [1, -1]) for (let i = 0; i < 4; i++) { const r = [0, 0, 0, 0]; r[i] = m; this.off.push(r); }
    for (let i = 0; i < 40; i++) this.off.push([g(), g(), g(), g()]);
  }
  raw(x) { return this.net.run(x); }
  /** What this stroke does: lateral position at the far arm, bounce depth, speed, height on arrival. */
  outcome(inc, a, repeat = 1) {
    const X = this.x, o = [inc[0], inc[2], inc[3], inc[4], inc[5], repeat];
    for (let i = 0; i < 6; i++) X[i] = (o[i] - OC[i]) / OS[i];
    for (let i = 0; i < 4; i++) X[6 + i] = (a[i] - AC[i]) / AS[i];
    const y = this.net.run(X); return [y[0] * YS[0] + YC[0], y[1] * YS[1] + YC[1], y[2] * YS[2] + YC[2], y[3] * YS[3] + YC[3]];
  }
  /** [yaw, pitch, blade speed, lead] for an incoming [x, y, z, vx, vy, vz] and a lateral goal. */
  action(inc, goal, repeat = 1, speed = this.goals[1], base = baseAction(inc, goal)) {
    let c = base.slice(); c[2] = 1.15; const sp = SPREAD.slice(), tg = [goal, this.goals[0], speed, this.goals[2]];
    for (let r = 0; r < 3; r++) {
      const all = this.off.map((f) => {
        const a = [0, 1, 2, 3].map((i) => clip(c[i] + f[i] * sp[i], LOW[i], HIGH[i])), p = this.outcome(inc, a, repeat);
        let l = ((p[0] - tg[0]) / 0.054) ** 2 + 0.83 * ((p[1] - tg[1]) / 0.18) ** 2 + 0.21 * ((p[2] - tg[2]) / 0.90) ** 2 + 0.32 * ((p[3] - tg[3]) / 0.11) ** 2;
        for (let i = 0; i < 4; i++) l += 0.055 * ((a[i] - base[i]) / AS[i]) ** 2;
        return { a, l };
      }).sort((p, q) => p.l - q.l).slice(0, 4);
      const m = all[0].l; let W = 0; c = [0, 0, 0, 0];
      for (const { a, l } of all) { const w = Math.exp(-Math.min(12, (l - m) / 0.22)); W += w; for (let i = 0; i < 4; i++) c[i] += w * a[i]; }
      for (let i = 0; i < 4; i++) { c[i] /= W; sp[i] *= 0.45; }
    }
    return c;
  }
}
/**
 * Which stroke to answer with, from the first 60 ms of a ball: the selector from AURORA's controller for
 * playing people (aurora-human/player.npz, strategy.py), a small tree fitted to simulated returns of
 * recorded human strokes and generated ones. 24 is the
 * original stroke, 20 a block taken 10 cm later on the ball, 1 a full planned swing.
 */
const TREE = { f: [9, 8, -1, -1, 5, -1, -1], cut: [-0.029693590139045267, -1.3512667383540309, 0, 0, 0.3743674127904063, 0, 0], l: [1, 2, 0, 0, 5, 0, 0], r: [4, 3, 0, 0, 6, 0, 0], a: [24, 20, 24, 20, 24, 24, 1] };
export function choose(hist, lane) {
  const n = hist.length, mean = (i, k) => (hist[i][k] + hist[i + 1][k] + hist[i + 2][k]) / 3, v = [0, 1, 2].map((k) => (mean(n - 3, k) - mean(0, k)) / (0.01 * (n - 3))), [x0, y0, z] = hist[n - 1];
  const t = clip((y0 + DEPTH) / Math.max(1, -v[1]), 0, 0.85), off = x0 + t * v[0] - lane, vy = v[1], vz = v[2];
  const tb = (vz + Math.sqrt(Math.max(0, vz * vz + 19.62 * (z - 0.78)))) / 9.81, bounce = -t * vy - 1.085 + vy * tb * (1 - 0.055 * Math.min(9, -vy) * tb), after = t - tb;
  const c = [off, z, v[0], vy, vz, t, lane, Math.abs(off), bounce, after, 0.78 + 0.84 * (9.81 * tb - vz) * after - 4.905 * after * after];
  let k = 0; while (TREE.f[k] >= 0) k = c[TREE.f[k]] < TREE.cut[k] ? TREE.l[k] : TREE.r[k];
  return TREE.a[k];
}
// PongPing (x right, y up, the far end at z < 0) to the policy's local frame for an arm at the far end in lane X.
export const posToLocal = (p, X) => [X - p.x, p.z, p.y];
export const vecToLocal = (v) => [-v.x, v.z, v.y];
export const spinToLocal = (w) => [-w.x, w.z, w.y];            // both changes of frame are proper rotations
export const localToVec = (l, out) => out.set(-l[0], l[2], l[1]);
