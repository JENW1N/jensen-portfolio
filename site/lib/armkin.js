// The AURORA arm's joint chain (from its xacro / scene.xml) as plain numbers: forward kinematics,
// the blade Jacobian and a damped-least-squares solver for blade position plus face normal.
// Everything here is in PongPing's frame: metres, y up, the net along z = 0.
export const RANGE = [1.9198621771937625, 1.6580627893946132, 1.9198621771937625, 2.356194490192345, 2.9670597283903604];
export const NO_LOAD = 7.87;                                   // rad/s, the motor's no-load speed
export const READY = [0.0582, 0.9797, -0.2012, 1.9991, 1.6340]; // the trained policy's ready pose
const LINKS = [
  [[0.052198, -0.007089, 0.044962], [0, 0, 1]],
  [[0.042374, -0.018421, 0.011719], [0.00924, -0.999957, -0.000111]],
  [[0.028039, -0.000547, 0.152406], [0.009129, -0.999958, -0.000111]],
  [[0.173424, 0.00072, 0], [-0.009018, 0.999959, 0.000111]],
  [[0.060119, 0.018843, 0.028038], [0.999959, 0.009018, -0.000471]],
];
const SPOT = [0.106, 0.00085, 0], FACE = [-0.009018, 0.999959, 0.000111];
const mul = (R, v) => [R[0] * v[0] + R[1] * v[1] + R[2] * v[2], R[3] * v[0] + R[4] * v[1] + R[5] * v[2], R[6] * v[0] + R[7] * v[1] + R[8] * v[2]];
const mm = (A, B) => { const o = new Array(9); for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) o[i * 3 + j] = A[i * 3] * B[j] + A[i * 3 + 1] * B[3 + j] + A[i * 3 + 2] * B[6 + j]; return o; };
const rot = (a, t) => { const c = Math.cos(t), s = Math.sin(t), k = 1 - c, [x, y, z] = a; return [c + x * x * k, x * y * k - z * s, x * z * k + y * s, y * x * k + z * s, c + y * y * k, y * z * k - x * s, z * x * k - y * s, z * y * k + x * s, c + z * z * k]; };
export const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
export const dot3 = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const unit = (a) => { const l = Math.hypot(a[0], a[1], a[2]) || 1; return [a[0] / l, a[1] / l, a[2] / l]; };

/** base: { x, y, z, side } where side -1 stands at the far end (z < 0) facing the player, +1 at the near end. */
export function fk(q, base, full = false) {
  // the base frame's axes in PongPing's frame: arm x points at the net, arm z points up
  let R = base.side < 0 ? [0, -1, 0, 0, 0, 1, 1, 0, 0] : [0, 1, 0, 0, 0, 1, -1, 0, 0];
  if (base.side < 0) R = [0, 1, 0, 0, 0, 1, 1, 0, 0];
  if (base.side > 0) R = [0, -1, 0, 0, 0, 1, -1, 0, 0];
  let p = [base.x, base.y, base.z];
  const o = [], a = [];
  for (let i = 0; i < 5; i++) {
    const d = mul(R, LINKS[i][0]); p = [p[0] + d[0], p[1] + d[1], p[2] + d[2]];
    o.push(p); a.push(mul(R, LINKS[i][1]));
    R = mm(R, rot(LINKS[i][1], q[i]));
  }
  const s = mul(R, SPOT), pos = [p[0] + s[0], p[1] + s[1], p[2] + s[2]], n = mul(R, FACE);
  return full ? { pos, n, o, a, x: [R[0], R[3], R[6]] } : { pos, n, o, a };
}
/** Columns of the blade's linear and face-normal Jacobian. */
export function jac(f) {
  const Jp = [], Jn = [];
  for (let i = 0; i < 5; i++) { Jp.push(cross(f.a[i], [f.pos[0] - f.o[i][0], f.pos[1] - f.o[i][1], f.pos[2] - f.o[i][2]])); Jn.push(cross(f.a[i], f.n)); }
  return { Jp, Jn };
}
function solve5(A, b) {
  for (let i = 0; i < 5; i++) {
    let m = i; for (let r = i + 1; r < 5; r++) if (Math.abs(A[r][i]) > Math.abs(A[m][i])) m = r;
    if (m !== i) { [A[i], A[m]] = [A[m], A[i]]; [b[i], b[m]] = [b[m], b[i]]; }
    for (let r = i + 1; r < 5; r++) { const k = A[r][i] / A[i][i]; for (let c = i; c < 5; c++) A[r][c] -= k * A[i][c]; b[r] -= k * b[i]; }
  }
  const x = [0, 0, 0, 0, 0];
  for (let i = 4; i >= 0; i--) { let s = b[i]; for (let c = i + 1; c < 5; c++) s -= A[i][c] * x[c]; x[i] = s / A[i][i]; }
  return x;
}
/** Weighted normal equations: task rows (each five wide) with residuals, damping, and a pull toward rest. */
export function dls(rows, res, lambda, rest = null, restW = 0) {
  const A = [], b = [];
  for (let i = 0; i < 5; i++) { A.push([0, 0, 0, 0, 0]); b.push(0); }
  for (let k = 0; k < rows.length; k++) for (let i = 0; i < 5; i++) { b[i] += rows[k][i] * res[k]; for (let j = 0; j < 5; j++) A[i][j] += rows[k][i] * rows[k][j]; }
  for (let i = 0; i < 5; i++) { A[i][i] += lambda; if (rest) { A[i][i] += restW; b[i] += restW * rest[i]; } }
  return solve5(A, b);
}
/**
 * Blade centre at P with the face along N. Returns { q, ep, en } with the position error in metres
 * and the face error in radians. Either rubber may face the ball (the blade has two), so sign is free if both is set.
 */
export function ik(P, N, base, q0, { iters = 28, wn = 0.12, tol = 4e-4 } = {}) {
  let q = q0.slice(), f, ep = 9, en = 9;
  for (let it = 0; it < iters; it++) {
    f = fk(q, base);
    const dp = [P[0] - f.pos[0], P[1] - f.pos[1], P[2] - f.pos[2]];
    const c = Math.max(-1, Math.min(1, dot3(f.n, N)));
    ep = Math.hypot(dp[0], dp[1], dp[2]); en = Math.acos(c);
    if (ep < tol && en < 0.01) break;
    const { Jp, Jn } = jac(f);
    const s = ep > 0.12 ? 0.12 / ep : 1;
    let dn = [N[0] - f.n[0], N[1] - f.n[1], N[2] - f.n[2]];
    if (c < -0.95) dn = cross(f.a[4], f.n);                    // facing exactly away: the gradient vanishes, so turn the wrist
    const rows = [], res = [];
    for (let k = 0; k < 3; k++) { rows.push([Jp[0][k], Jp[1][k], Jp[2][k], Jp[3][k], Jp[4][k]]); res.push(dp[k] * s); }
    for (let k = 0; k < 3; k++) { rows.push([0, 1, 2, 3, 4].map((i) => Jn[i][k] * wn)); res.push(dn[k] * wn); }
    const d = dls(rows, res, 2e-5 + 2e-3 * ep);
    let m = 0; for (const v of d) m = Math.max(m, Math.abs(v));
    const g = m > 0.5 ? 0.5 / m : 1;
    for (let i = 0; i < 5; i++) q[i] = Math.max(-RANGE[i], Math.min(RANGE[i], q[i] + d[i] * g));
  }
  return { q, ep, en, f };
}
/** The joint speeds that move the blade centre at V while the face holds, the fastest the motors allow. */
export function strokeSpeed(q, V, base, limit = NO_LOAD * 0.92) {
  const f = fk(q, base), { Jp, Jn } = jac(f), rows = [], res = [];
  for (let k = 0; k < 3; k++) { rows.push([Jp[0][k], Jp[1][k], Jp[2][k], Jp[3][k], Jp[4][k]]); res.push(V[k]); }
  for (let k = 0; k < 3; k++) { rows.push([0, 1, 2, 3, 4].map((i) => Jn[i][k] * 0.05)); res.push(0); }
  const qd = dls(rows, res, 1e-3);
  let m = 0; for (const v of qd) m = Math.max(m, Math.abs(v));
  if (m > limit) for (let i = 0; i < 5; i++) qd[i] *= limit / m;
  return qd;
}

/**
 * Joint speeds that drive the blade's face at s metres a second. Every joint that helps turns at a
 * rate set by its lever, up to limit; if that is not enough the others make up the rest, so a hard
 * stroke is shoulder, elbow and wrist together.
 */
export function swingSpeed(q, n, s, base, limit = 3.5) {
  const { Jp } = jac(fk(q, base)), g = Jp.map((j) => dot3(j, n)), w = [0.5, 1, 1, 1, 0];
  let k = 0, qd = [0, 0, 0, 0, 0];
  for (let r = 0; r < 6; r++) {
    let have = 0, free = 0;
    for (let i = 0; i < 5; i++) { const at = Math.abs(qd[i]) >= limit - 1e-9; have += g[i] * qd[i]; if (!at) free += g[i] * g[i] * w[i]; }
    if (s - have < 1e-3 || free < 1e-6) break;
    k += (s - have) / free;
    for (let i = 0; i < 5; i++) qd[i] = Math.max(-limit, Math.min(limit, k * w[i] * g[i]));
  }
  return qd;
}

/**
 * Every way the arm can put its blade at P with either face along N, in closed form. The yaw points
 * the arm's plane at P; the handle must lie in that plane at right angles to N, which leaves two
 * directions; the shoulder and elbow close a two-link triangle to the wrist; the roll turns a face to N.
 * The CAD's few-millimetre side offsets are left out here, so finish with a few steps of ik().
 */
const SH = [0.042374, 0.056681], UP_L = Math.hypot(0.028039, 0.152406), UP_A = Math.atan2(0.152406, 0.028039), FORE = 0.173424, HAND = 0.166119, RISE = 0.028038;
export function poses(P, N, base, out = []) {
  out.length = 0;
  // into the arm's own frame: x at the net, y to its left, z up
  const s = base.side, dx = -s * (P[2] - base.z) - 0.052198, dy = -s * (P[0] - base.x) + 0.007089, dz = P[1] - base.y;
  const nx = -s * N[2], ny = -s * N[0], nz = N[1];
  for (let back = 0; back < 2; back++) {
    let yaw = Math.atan2(dy, dx) + (back ? Math.PI : 0); if (yaw > Math.PI) yaw -= 2 * Math.PI;
    if (Math.abs(yaw) > RANGE[0]) continue;
    const cy = Math.cos(yaw), sy = Math.sin(yaw), r = dx * cy + dy * sy, a = nx * cy + ny * sy, side = -nx * sy + ny * cy, m = Math.hypot(a, nz);
    const phis = []; const f0 = Math.atan2(a, -nz);
    phis.push(f0, f0 + Math.PI);
    if (m < 0.3) for (let k = 1; k < 8; k++) phis.push(f0 + k * Math.PI / 8 + (k > 3 ? Math.PI / 8 : 0), f0 - k * Math.PI / 8);   // N nearly across the plane: the handle may point any way
    for (const phi of phis) {
      const c = Math.cos(phi), d = Math.sin(phi), wx = r - HAND * c + RISE * d - SH[0], wz = dz - HAND * d - RISE * c - SH[1], L = Math.hypot(wx, wz);
      if (L > UP_L + FORE - 1e-4 || L < Math.abs(UP_L - FORE) + 1e-4) continue;
      const w = Math.atan2(wz, wx), e = Math.acos((UP_L * UP_L + L * L - FORE * FORE) / (2 * UP_L * L));
      for (const b of [1, -1]) {
        const al = w + b * e, be = Math.atan2(wz - UP_L * Math.sin(al), wx - UP_L * Math.cos(al));
        const q2 = wrap(al - UP_A), q3 = wrap(be - q2), q4 = wrap(be - phi);
        if (Math.abs(q2) > RANGE[1] || Math.abs(q3) > RANGE[2] || Math.abs(q4) > RANGE[3]) continue;
        const roll = Math.atan2(-a * d + nz * c, side);
        for (const flip of [false, true]) { const q5 = wrap(roll + (flip ? Math.PI : 0)); if (Math.abs(q5) <= RANGE[4]) out.push({ q: [yaw, q2, q3, q4, q5], flip }); }
      }
    }
  }
  return out;
}
const wrap = (a) => { while (a > Math.PI) a -= 2 * Math.PI; while (a < -Math.PI) a += 2 * Math.PI; return a; };
