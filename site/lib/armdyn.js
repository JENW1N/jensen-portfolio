// The AURORA arm's rigid-body dynamics in plain JS, from the link masses and inertias in its MuJoCo
// scene (scene.xml). The motors are the policy's: position servos (kp 56, kv 0.70), 4.9 N m at stall
// falling linearly to nothing at 7.87 rad/s, command slew 0.060 rad per 10 ms tick.
// World frame is PongPing's: metres, y up, net along z = 0. No allocation in step().
import { RANGE, NO_LOAD } from './armkin.js';
export const KP = 56, KV = 0.70, DAMP = 0.64, FRICTION = 0.06, ARMATURE = 0.004, STALL = 4.9, TICK = 0.010, SLEW = 0.060;
const L = [
  { d: [0.052198, -0.007089, 0.044962], a: [0, 0, 1], m: 0.653162563, c: [0.037506478, -0.000006533, -0.010292891], I: [0.000223555, 0.000269576, 0.000184113, 2.87e-7, -0.0000304334, 0.0000016198] },
  { d: [0.042374, -0.018421, 0.011719], a: [0.00924, -0.999957, -0.000111], m: 0.939216427, c: [0.00496051, 0.017957069, 0.117157102], I: [0.002389578, 0.00230415, 0.00033558, 0.00000362, -0.000168238, 0.0000116591] },
  { d: [0.028039, -0.000547, 0.152406], a: [0.009129, -0.999958, -0.000111], m: 0.922026265, c: [0.117619251, 0.01897452, 0.000087977], I: [0.000264052, 0.002347755, 0.002488801, -0.00000404785, -0.0000024874, 1.2e-8] },
  { d: [0.173424, 0.00072, 0], a: [-0.009018, 0.999959, 0.000111], m: 0.491214434, c: [0.036503454, 0.018543053, 0.009308849], I: [0.000143763, 0.000191858, 0.000167119, -4.36e-7, -0.0000231431, -5.18e-7] },
  { d: [0.060119, 0.018843, 0.028038], a: [0.999959, 0.009018, -0.000471], m: 0.654439849, c: [0.097656802, 0.000897372, -0.000046504], I: [0.000973019, 0.002439152, 0.001471171, -0.0000120634, 1.06e-7, 1e-9] },
];
for (const l of L) { const n = Math.hypot(...l.a); l.a = l.a.map((v) => v / n); }
export const SPOT = [0.106, 0.00085, 0], FACE = [-0.009018, 0.999959, 0.000111];
// Capsules that wrap the real meshes, in link frames: [link (-1 = base), from, to, radius]
export const CAPS = [
  [-1, [0.0, -0.007, 0.022], [0.035, -0.007, 0.022], 0.040],
  [0, [0.004, 0, -0.018], [0.042, 0, -0.004], 0.026],
  [1, [0.004, 0.018, 0.0], [0.010, 0.018, 0.150], 0.027],
  [2, [0.0, 0.019, 0.0], [0.166, 0.019, 0.0], 0.026],
  [3, [0.0, 0.019, 0.004], [0.044, 0.019, 0.012], 0.026],
  [4, [0.012, 0, 0], [0.060, 0.0008, 0], 0.014],
];
const N = 5;

export class Arm {
  /** base: { x, y, z, side } as in armkin.js */
  constructor(base) { this.damp = DAMP; this.slew = SLEW;
    this.base = base;
    this.q = new Float64Array(N); this.qd = new Float64Array(N); this.cmd = new Float64Array(N); this.tau = new Float64Array(N);
    this.R = new Float64Array(9 * (N + 1)); this.o = new Float64Array(3 * N); this.a = new Float64Array(3 * N); this.c = new Float64Array(3 * N);
    this.pos = new Float64Array(3); this.nrm = new Float64Array(3); this.vel = new Float64Array(3); this.ax = new Float64Array(3);
    this.M = new Float64Array(25); this.h = new Float64Array(N); this.qdd = new Float64Array(N);
    this._w = new Float64Array(3 * N); this._f = new Float64Array(3 * N); this._n = new Float64Array(3 * N); this._A = new Float64Array(25); this._b = new Float64Array(N); this._l = new Float64Array(N); this._I = new Float64Array(9 * N);
    const R = base.side < 0 ? [0, 1, 0, 0, 0, 1, 1, 0, 0] : [0, -1, 0, 0, 0, 1, -1, 0, 0];
    for (let i = 0; i < 9; i++) this.R[i] = R[i];
    this.peak = 0;
  }
  copyFrom(o) { this.base = o.base; this.damp = o.damp; this.slew = o.slew; this.q.set(o.q); this.qd.set(o.qd); this.cmd.set(o.cmd); for (let i = 0; i < 9; i++) this.R[i] = o.R[i]; return this; }
  set(q) { for (let i = 0; i < N; i++) { this.q[i] = q[i]; this.qd[i] = 0; } this.kin(); this.dyn(); for (let i = 0; i < N; i++) this.cmd[i] = q[i] + this.h[i] / KP; return this; }

  /** Frames, joint origins and axes, the blade centre, its face normal and its velocity. */
  kin() {
    const R = this.R, o = this.o, a = this.a, q = this.q;
    let px = this.base.x, py = this.base.y, pz = this.base.z;
    for (let i = 0; i < N; i++) {
      const l = L[i], k = 9 * i, d = l.d, u = l.a;
      px += R[k] * d[0] + R[k + 1] * d[1] + R[k + 2] * d[2]; py += R[k + 3] * d[0] + R[k + 4] * d[1] + R[k + 5] * d[2]; pz += R[k + 6] * d[0] + R[k + 7] * d[1] + R[k + 8] * d[2];
      o[3 * i] = px; o[3 * i + 1] = py; o[3 * i + 2] = pz;
      for (let r = 0; r < 3; r++) a[3 * i + r] = R[k + 3 * r] * u[0] + R[k + 3 * r + 1] * u[1] + R[k + 3 * r + 2] * u[2];
      const c = Math.cos(q[i]), s = Math.sin(q[i]), t = 1 - c, x = u[0], y = u[1], z = u[2];
      const e0 = c + x * x * t, e1 = x * y * t - z * s, e2 = x * z * t + y * s, e3 = y * x * t + z * s, e4 = c + y * y * t, e5 = y * z * t - x * s, e6 = z * x * t - y * s, e7 = z * y * t + x * s, e8 = c + z * z * t;
      for (let r = 0; r < 3; r++) {
        const A = R[k + 3 * r], B = R[k + 3 * r + 1], C = R[k + 3 * r + 2], n = k + 9 + 3 * r;
        R[n] = A * e0 + B * e3 + C * e6; R[n + 1] = A * e1 + B * e4 + C * e7; R[n + 2] = A * e2 + B * e5 + C * e8;
      }
    }
    const k = 9 * N;
    for (let r = 0; r < 3; r++) {
      this.pos[r] = o[12 + r] + R[k + 3 * r] * SPOT[0] + R[k + 3 * r + 1] * SPOT[1];
      this.nrm[r] = R[k + 3 * r] * FACE[0] + R[k + 3 * r + 1] * FACE[1] + R[k + 3 * r + 2] * FACE[2];
      this.ax[r] = R[k + 3 * r];
    }
    let vx = 0, vy = 0, vz = 0;
    for (let i = 0; i < N; i++) {
      const w = this.qd[i], rx = this.pos[0] - o[3 * i], ry = this.pos[1] - o[3 * i + 1], rz = this.pos[2] - o[3 * i + 2], ux = a[3 * i], uy = a[3 * i + 1], uz = a[3 * i + 2];
      vx += w * (uy * rz - uz * ry); vy += w * (uz * rx - ux * rz); vz += w * (ux * ry - uy * rx);
    }
    this.vel[0] = vx; this.vel[1] = vy; this.vel[2] = vz;
    return this;
  }
  /** Mass matrix M (with armature) and bias torque h (gravity, Coriolis, centrifugal), at the last kin(). */
  dyn() {
    const { R, o, a, c, M, h, qd, _w: W, _f: F, _n: T, _I: J } = this;
    let wx = 0, wy = 0, wz = 0, ex = 0, ey = 0, ez = 0;              // omega and its rate with qdd = 0
    let ax = 0, ay = 9.81, az = 0, px = this.base.x, py = this.base.y, pz = this.base.z;   // the base falls up: gravity
    for (let i = 0; i < N; i++) {
      const l = L[i], k = 9 * (i + 1), b = 3 * i, rx = o[b] - px, ry = o[b + 1] - py, rz = o[b + 2] - pz;
      // acceleration of this joint's origin, moving with the previous link
      let cx = wy * rz - wz * ry, cy = wz * rx - wx * rz, cz = wx * ry - wy * rx;
      ax += ey * rz - ez * ry + wy * cz - wz * cy; ay += ez * rx - ex * rz + wz * cx - wx * cz; az += ex * ry - ey * rx + wx * cy - wy * cx;
      px = o[b]; py = o[b + 1]; pz = o[b + 2];
      const ux = a[b] * qd[i], uy = a[b + 1] * qd[i], uz = a[b + 2] * qd[i];
      ex += wy * uz - wz * uy; ey += wz * ux - wx * uz; ez += wx * uy - wy * ux;
      wx += ux; wy += uy; wz += uz;
      const m = l.m, C = l.c;
      const sx = R[k] * C[0] + R[k + 1] * C[1] + R[k + 2] * C[2], sy = R[k + 3] * C[0] + R[k + 4] * C[1] + R[k + 5] * C[2], sz = R[k + 6] * C[0] + R[k + 7] * C[1] + R[k + 8] * C[2];
      c[b] = px + sx; c[b + 1] = py + sy; c[b + 2] = pz + sz;
      cx = wy * sz - wz * sy; cy = wz * sx - wx * sz; cz = wx * sy - wy * sx;
      F[b] = m * (ax + ey * sz - ez * sy + wy * cz - wz * cy); F[b + 1] = m * (ay + ez * sx - ex * sz + wz * cx - wx * cz); F[b + 2] = m * (az + ex * sy - ey * sx + wx * cy - wy * cx);
      // inertia about the centre of mass in world axes: R I R^T
      const I = l.I, r = 9 * i;
      for (let p = 0; p < 3; p++) {
        const A = R[k + 3 * p], B = R[k + 3 * p + 1], D = R[k + 3 * p + 2];
        const x = A * I[0] + B * I[3] + D * I[4], y = A * I[3] + B * I[1] + D * I[5], z = A * I[4] + B * I[5] + D * I[2];
        for (let s = 0; s < 3; s++) J[r + 3 * p + s] = x * R[k + 3 * s] + y * R[k + 3 * s + 1] + z * R[k + 3 * s + 2];
      }
      const Lx = J[r] * wx + J[r + 1] * wy + J[r + 2] * wz, Ly = J[r + 3] * wx + J[r + 4] * wy + J[r + 5] * wz, Lz = J[r + 6] * wx + J[r + 7] * wy + J[r + 8] * wz;
      T[b] = J[r] * ex + J[r + 1] * ey + J[r + 2] * ez + wy * Lz - wz * Ly; T[b + 1] = J[r + 3] * ex + J[r + 4] * ey + J[r + 5] * ez + wz * Lx - wx * Lz; T[b + 2] = J[r + 6] * ex + J[r + 7] * ey + J[r + 8] * ez + wx * Ly - wy * Lx;
      W[b] = wx; W[b + 1] = wy; W[b + 2] = wz;
    }
    M.fill(0); h.fill(0);
    for (let j = 0; j < N; j++) {
      const r = 9 * j, b = 3 * j, m = L[j].m;
      for (let i = 0; i <= j; i++) {
        const p = 3 * i, ux = a[p], uy = a[p + 1], uz = a[p + 2], rx = c[b] - o[p], ry = c[b + 1] - o[p + 1], rz = c[b + 2] - o[p + 2];
        const vx = uy * rz - uz * ry, vy = uz * rx - ux * rz, vz = ux * ry - uy * rx;
        h[i] += vx * F[b] + vy * F[b + 1] + vz * F[b + 2] + ux * T[b] + uy * T[b + 1] + uz * T[b + 2];
        const gx = J[r] * ux + J[r + 1] * uy + J[r + 2] * uz, gy = J[r + 3] * ux + J[r + 4] * uy + J[r + 5] * uz, gz = J[r + 6] * ux + J[r + 7] * uy + J[r + 8] * uz;
        for (let e = 0; e <= i; e++) {
          const s = 3 * e, wx2 = a[s], wy2 = a[s + 1], wz2 = a[s + 2], qx = c[b] - o[s], qy = c[b + 1] - o[s + 1], qz = c[b + 2] - o[s + 2];
          M[5 * i + e] += m * (vx * (wy2 * qz - wz2 * qy) + vy * (wz2 * qx - wx2 * qz) + vz * (wx2 * qy - wy2 * qx)) + gx * wx2 + gy * wy2 + gz * wz2;
        }
      }
    }
    for (let i = 0; i < N; i++) { M[6 * i] += ARMATURE; for (let e = 0; e < i; e++) M[5 * e + i] = M[5 * i + e]; }
    return this;
  }
  /**
   * One step of dt under the position servos holding cmd. The torque limit falls linearly with speed;
   * damping is taken implicitly, as MuJoCo's implicitfast integrator does. drive scales the motors.
   */
  step(dt, drive = 1) {
    this.kin(); this.dyn();
    const { q, qd, cmd, M, h, tau, _A: A, _b: b } = this;
    for (let i = 0; i < 25; i++) A[i] = M[i];
    for (let i = 0; i < N; i++) {
      const f = qd[i] / (NO_LOAD * drive);
      const hi = STALL * Math.max(0, Math.min(1, 1 - f)), lo = -STALL * Math.max(0, Math.min(1, 1 + f));
      const raw = KP * (cmd[i] - q[i]) - KV * qd[i];
      let t = raw, kd = this.damp;
      if (raw > hi) t = hi; else if (raw < lo) t = lo; else kd += KV;
      tau[i] = t;
      A[6 * i] += dt * kd;
      b[i] = t - this.damp * qd[i] - FRICTION * Math.tanh(qd[i] / 0.02) - h[i];
    }
    chol5(A, b, this._l);
    for (let i = 0; i < N; i++) {
      this.qdd[i] = b[i];
      qd[i] += dt * b[i]; q[i] += dt * qd[i];
      if (q[i] > RANGE[i]) { q[i] = RANGE[i]; if (qd[i] > 0) qd[i] = 0; } else if (q[i] < -RANGE[i]) { q[i] = -RANGE[i]; if (qd[i] < 0) qd[i] = 0; }
      const v = NO_LOAD * drive; if (qd[i] > v) qd[i] = v; else if (qd[i] < -v) qd[i] = -v;   // the gearbox will not be driven past its own top speed
      const s = Math.abs(qd[i]); if (s > this.peak) this.peak = s;
    }
  }
  /** Capsule k in world coordinates: fills out[0..5], returns its radius. */
  capsule(k, out) {
    const [l, A, B, r] = CAPS[k], m = 9 * (l + 1), R = this.R;
    const ox = l < 0 ? this.base.x : this.o[3 * l], oy = l < 0 ? this.base.y : this.o[3 * l + 1], oz = l < 0 ? this.base.z : this.o[3 * l + 2];
    out[0] = ox + R[m] * A[0] + R[m + 1] * A[1] + R[m + 2] * A[2]; out[1] = oy + R[m + 3] * A[0] + R[m + 4] * A[1] + R[m + 5] * A[2]; out[2] = oz + R[m + 6] * A[0] + R[m + 7] * A[1] + R[m + 8] * A[2];
    out[3] = ox + R[m] * B[0] + R[m + 1] * B[1] + R[m + 2] * B[2]; out[4] = oy + R[m + 3] * B[0] + R[m + 4] * B[1] + R[m + 5] * B[2]; out[5] = oz + R[m + 6] * B[0] + R[m + 7] * B[1] + R[m + 8] * B[2];
    return r;
  }
}
/** Solve A x = b in place for a symmetric positive definite 5 by 5 A. */
function chol5(A, b) {
  for (let j = 0; j < N; j++) {
    let s = A[6 * j]; for (let k = 0; k < j; k++) s -= A[5 * j + k] * A[5 * j + k];
    const d = Math.sqrt(s > 1e-12 ? s : 1e-12); A[6 * j] = d;
    for (let i = j + 1; i < N; i++) { let t = A[5 * i + j]; for (let k = 0; k < j; k++) t -= A[5 * i + k] * A[5 * j + k]; A[5 * i + j] = t / d; }
  }
  for (let i = 0; i < N; i++) { let t = b[i]; for (let k = 0; k < i; k++) t -= A[5 * i + k] * b[k]; b[i] = t / A[6 * i]; }
  for (let i = N - 1; i >= 0; i--) { let t = b[i]; for (let k = i + 1; k < N; k++) t -= A[5 * k + i] * b[k]; b[i] = t / A[6 * i]; }
}
/** Shortest distance between segments p (6 numbers) and q. */
export function segDist(p, q) {
  const ux = p[3] - p[0], uy = p[4] - p[1], uz = p[5] - p[2], vx = q[3] - q[0], vy = q[4] - q[1], vz = q[5] - q[2], wx = p[0] - q[0], wy = p[1] - q[1], wz = p[2] - q[2];
  const a = ux * ux + uy * uy + uz * uz, b = ux * vx + uy * vy + uz * vz, c = vx * vx + vy * vy + vz * vz, d = ux * wx + uy * wy + uz * wz, e = vx * wx + vy * wy + vz * wz, D = a * c - b * b;
  let s = D > 1e-12 ? (b * e - c * d) / D : 0; s = s < 0 ? 0 : s > 1 ? 1 : s;
  let t = c > 1e-12 ? (b * s + e) / c : 0;
  if (t < 0) { t = 0; s = a > 1e-12 ? -d / a : 0; s = s < 0 ? 0 : s > 1 ? 1 : s; } else if (t > 1) { t = 1; s = a > 1e-12 ? (b - d) / a : 0; s = s < 0 ? 0 : s > 1 ? 1 : s; }
  return Math.hypot(wx + s * ux - t * vx, wy + s * uy - t * vy, wz + s * uz - t * vz);
}
