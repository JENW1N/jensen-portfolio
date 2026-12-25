// Splat worker for Figure 7. It unpacks the cut places and the figures, poses the figures, and puts everything in order along one direction:
// the view is orthographic, so the order depends on the angle and on nothing else.
const packs = new Map();
async function unzip(buf) {
  const b = new Uint8Array(buf); if (b[0] !== 0x1f || b[1] !== 0x8b) return b;          // the server already did it
  return new Uint8Array(await new Response(new Blob([b]).stream().pipeThrough(new DecompressionStream('gzip'))).arrayBuffer());
}
async function load(id, url) {
  const r = await fetch(url); if (!r.ok) throw Error(url + ' ' + r.status);
  const raw = await unzip(await r.arrayBuffer()), hl = new DataView(raw.buffer, raw.byteOffset).getUint32(0, true);
  const h = JSON.parse(new TextDecoder().decode(raw.subarray(4, 4 + hl))), n = h.n, B = k => raw.subarray(4 + hl + k * n, 4 + hl + (k + 1) * n);
  const W = 1024, rows = Math.ceil(n / W), pos = new Float32Array(n * 3), A = new Uint32Array(W * rows * 4), D = new Uint32Array(W * rows * 4), fa = new Float32Array(A.buffer);
  for (let a = 0; a < 3; a++) { const lo = B(a), hi = B(a + 3), o = h.lo[a], s = (h.hi[a] - o) / 65535; let q = 0;
    for (let i = 0; i < n; i++) { const z = lo[i] | hi[i] << 8; q = (q + ((z >>> 1) ^ -(z & 1))) & 65535; fa[i * 4 + a] = pos[i * 3 + a] = o + q * s; } }
  const g = B(6), rg = B(7), bg = B(8), al = B(9), s0 = B(10), s1 = B(11), s2 = B(12), r0 = B(13), r1 = B(14), r2 = B(15);
  for (let i = 0; i < n; i++) { A[i * 4 + 3] = ((rg[i] + g[i]) & 255) | g[i] << 8 | ((bg[i] + g[i]) & 255) << 16 | al[i] << 24; D[i * 4] = r0[i] | r1[i] << 8 | r2[i] << 16; D[i * 4 + 1] = s0[i] | s1[i] << 8 | s2[i] << 16; }
  const p = { n, pos };
  if (h.tree) { const t = B(16); for (let i = 0; i < n; i++) D[i * 4 + 2] = t[i]; }                 // how much of the tree's light falls on each splat
  if (h.bones) { p.bi = new Uint8Array(n * 4); p.bw = new Uint8Array(n * 4); for (let k = 0; k < 4; k++) { const b = B(16 + k), w = B(20 + k); for (let i = 0; i < n; i++) { p.bi[i * 4 + k] = b[i]; p.bw[i * 4 + k] = w[i]; } }
    for (let i = 0; i < n; i++) { const j = i * 4; D[j + 2] = p.bi[j] | p.bi[j + 1] << 8 | p.bi[j + 2] << 16 | p.bi[j + 3] << 24; D[j + 3] = (p.bw[j] | p.bw[j + 1] << 8 | p.bw[j + 2] << 16 | p.bw[j + 3] << 24) >>> 0; } }
  packs.set(id, p); postMessage({ type: 'loaded', id, n, rows, A, D, head: h }, [A.buffer, D.buffer]);
}
const NB = 16384, cnt = new Uint32Array(NB + 1); let keys = new Uint16Array(0), dep = new Float32Array(0);
function sort(pts, n, f, pool) {                                                  // far to near along f
  if (keys.length < n) { keys = new Uint16Array(n); dep = new Float32Array(n); }
  const [fx, fy, fz] = f; let lo = 1e9, hi = -1e9; for (let i = 0, j = 0; i < n; i++, j += 3) { const d = dep[i] = pts[j] * fx + pts[j + 1] * fy + pts[j + 2] * fz; if (d < lo) lo = d; if (d > hi) hi = d; }
  cnt.fill(0); const k = (NB - 1) / (hi - lo || 1); for (let i = 0; i < n; i++) { const q = keys[i] = (hi - dep[i]) * k | 0; cnt[q + 1]++; } for (let i = 0; i < NB; i++) cnt[i + 1] += cnt[i];
  const ord = pool?.length === n ? pool : new Uint32Array(n); for (let i = 0; i < n; i++) ord[cnt[keys[i]]++] = i;
  return { ord };
}
let tmp = new Float32Array(0);
function pose(p, dq, yaw, at, sc) {                                              // dual-quaternion skinning, the way the game's renderer does it
  if (tmp.length < p.n * 3) tmp = new Float32Array(p.n * 3);
  const cy = Math.cos(yaw), sy = Math.sin(yaw), { pos, bi, bw, n } = p;
  for (let i = 0; i < n; i++) { let ax = 0, ay = 0, az = 0, aw = 0, bx = 0, by = 0, bz = 0, bb = 0; const o = bi[i * 4] * 8;
    for (let k = 0; k < 4; k++) { let w = bw[i * 4 + k]; if (!w) continue; const b = bi[i * 4 + k] * 8; if (dq[o] * dq[b] + dq[o + 1] * dq[b + 1] + dq[o + 2] * dq[b + 2] + dq[o + 3] * dq[b + 3] < 0) w = -w;
      ax += w * dq[b]; ay += w * dq[b + 1]; az += w * dq[b + 2]; aw += w * dq[b + 3]; bx += w * dq[b + 4]; by += w * dq[b + 5]; bz += w * dq[b + 6]; bb += w * dq[b + 7]; }
    const l = 1 / Math.hypot(ax, ay, az, aw); ax *= l; ay *= l; az *= l; aw *= l; bx *= l; by *= l; bz *= l; bb *= l;
    const x = pos[i * 3], y = pos[i * 3 + 1], z = pos[i * 3 + 2], tx = ay * z - az * y + aw * x, ty = az * x - ax * z + aw * y, tz = ax * y - ay * x + aw * z;
    const X = x + 2 * (ay * tz - az * ty) + 2 * (aw * bx - bb * ax + ay * bz - az * by), Y = y + 2 * (az * tx - ax * tz) + 2 * (aw * by - bb * ay + az * bx - ax * bz), Z = z + 2 * (ax * ty - ay * tx) + 2 * (aw * bz - bb * az + ax * by - ay * bx);
    tmp[i * 3] = (X * cy + Z * sy) * sc + at[0]; tmp[i * 3 + 1] = Y * sc + at[1]; tmp[i * 3 + 2] = (Z * cy - X * sy) * sc + at[2]; }
  return tmp;
}
onmessage = async ({ data: q }) => {
  if (q.type === 'load') { try { await load(q.id, q.url); } catch (e) { postMessage({ type: 'failed', id: q.id, error: String(e) }); } return; }
  const out = [], buf = []; for (const j of q.jobs) { const p = packs.get(j.id); if (!p) continue; const s = sort(j.dq ? pose(p, j.dq, j.yaw, j.at, j.sc) : p.pos, p.n, q.f, j.pool); s.id = j.id; out.push(s); buf.push(s.ord.buffer); }
  postMessage({ type: 'sorted', out, f: q.f }, buf);
};
