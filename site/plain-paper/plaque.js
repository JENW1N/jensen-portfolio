// The Best Website plaque, built from its picture: a board with a hollowed edge, a gold ring of small pyramids round the BEST mark, and an engraved brass plate.
// The board lies on the page, the two pieces come down onto it, and it stands up and leans on its foot. Everything is a function of the scroll.
import * as T from '../lib/three/three.module.min.js';
import { track, clamp, mix, ramp, smooth, out } from './scroll.js';
import { studio } from './medal.js';
const V = (x, y, z) => new T.Vector3(x, y, z), load = (u, colour = true) => new T.TextureLoader().loadAsync(new URL('../assets/plaque/' + u, import.meta.url).href).then(t => { if (colour) t.colorSpace = T.SRGBColorSpace; t.anisotropy = 16; return t; });
const W = 1, H = 1.253, D = .085, IN = .063; // width, height, thickness and the width of the worked edge, measured on the picture
// the worked edge: how far in from the side, how high. A square side, a small step, the hollow, and the lip of the face
const EDGE = [[0, 0], [0, .044], [.006, .05], [.014, .052], [.024, .055], [.034, .06], [.044, .067], [.053, .076], [.057, .081], [.059, .081], [IN, D]], SHARP = new Set([1, 2, 8, 9]);
function board() {
  const pos = [], nor = [], uv = [], put = (x, y, z, n) => { pos.push(x, y, z); nor.push(n.x, n.y, n.z); uv.push(.5 + x / W + (z - D) * n.x * .9, .5 + (y - H / 2) / H + (z - D) * n.y * .9); };
  for (const [nx, ny] of [[1, 0], [0, 1], [-1, 0], [0, -1]]) { const s = V(nx, ny, 0), tx = -ny, ty = nx, a = nx ? W / 2 : H / 2, b = nx ? H / 2 : W / 2, at = ([d, z], e) => [nx * (a - d) + tx * e * (b - d), ny * (a - d) + ty * e * (b - d) + H / 2, z];
    const flat = EDGE.slice(1).map((q, i) => s.clone().multiplyScalar(q[1] - EDGE[i][1]).add(V(0, 0, q[0] - EDGE[i][0])).normalize()), soft = (i, j) => { const k = i + j; return SHARP.has(k) || !flat[k - 1] || !flat[k] ? flat[i] : flat[k - 1].clone().add(flat[k]).normalize(); };
    for (let i = 0; i < EDGE.length - 1; i++) { const p = at(EDGE[i], -1), q = at(EDGE[i], 1), r = at(EDGE[i + 1], 1), t = at(EDGE[i + 1], -1), n0 = soft(i, 0), n1 = soft(i, 1); for (const [v, n] of [[p, n0], [q, n0], [r, n1], [p, n0], [r, n1], [t, n1]]) put(...v, n); } }
  const n = V(0, 0, 1), x = W / 2 - IN, y = H / 2 - IN; for (const [a, b] of [[-1, -1], [1, -1], [1, 1], [-1, -1], [1, 1], [-1, 1]]) put(a * x, b * y + H / 2, D, n); const m = V(0, 0, -1); for (const [a, b] of [[-1, -1], [1, 1], [1, -1], [-1, -1], [-1, 1], [1, 1]]) put(a * W / 2, b * H / 2 + H / 2, 0, m);
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); g.setAttribute('normal', new T.Float32BufferAttribute(nor, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(uv, 2)); return g;
}
// thirty-six pyramids standing in the ring's channel
function pyramids(r0, r1, z, h, n = 36) { const pos = [], P = (r, a, y) => [Math.cos(a) * r, Math.sin(a) * r, y]; for (let i = 0; i < n; i++) { const a = i / n * 2 * Math.PI, b = (i + .97) / n * 2 * Math.PI, c = [P(r0, a, z), P(r1, a, z), P(r1, b, z), P(r0, b, z)], t = P((r0 + r1) / 2, (a + b) / 2, z + h); for (let k = 0; k < 4; k++) pos.push(...c[k], ...c[(k + 1) % 4], ...t); } const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(pos, 3)); g.computeVertexNormals(); return g; }
export async function plaque(stage, { reduced }) {
  const cv = stage.querySelector('canvas'), [wood, best, plate, cut] = await Promise.all([load('wood.webp'), load('best.webp'), load('plate.webp'), load('plate-h.webp', false)]);
  const R = new T.WebGLRenderer({ canvas: cv, antialias: true, alpha: true }); R.setClearColor(0, 0); R.shadowMap.enabled = true; R.shadowMap.type = T.PCFSoftShadowMap; R.toneMapping = T.NoToneMapping;
  const scene = new T.Scene(), cam = new T.OrthographicCamera(-1, 1, 1, -1, .1, 20); scene.environment = studio(R);
  const sun = new T.DirectionalLight('#fff', 1.9); sun.position.set(2.7, 4.4, 1.9); sun.castShadow = true; sun.shadow.mapSize.set(2048, 2048); sun.shadow.radius = 5; sun.shadow.bias = -.0004; sun.shadow.normalBias = .006; Object.assign(sun.shadow.camera, { left: -1.8, right: 1.8, top: 1.8, bottom: -1.8, near: .5, far: 9 }); scene.add(sun);
  const floor = new T.Mesh(new T.PlaneGeometry(8, 8), new T.ShadowMaterial({ color: '#3a3026', opacity: .2 })); floor.rotation.x = -Math.PI / 2; floor.receiveShadow = true; scene.add(floor);
  const timber = new T.MeshPhysicalMaterial({ map: wood, bumpMap: wood, bumpScale: .5, roughness: .5, metalness: 0, clearcoat: .22, clearcoatRoughness: .42, envMapIntensity: .4 }), gold = new T.MeshStandardMaterial({ color: '#e3b450', metalness: 1, roughness: .3 }), facet = new T.MeshStandardMaterial({ color: '#edc873', metalness: 1, roughness: .24, flatShading: true });
  const all = new T.Group(), P = new T.Group(); all.add(P); scene.add(all); const mesh = (g, m, to) => { const o = new T.Mesh(g, m); o.castShadow = o.receiveShadow = true; to.add(o); return o; }; mesh(board(), timber, P);
  // the foot it leans on, hinged high on the back
  const hinge = H * .74, foot = new T.Group(), leg = mesh(new T.BoxGeometry(.2, hinge, .016), timber, foot); leg.position.set(0, -hinge / 2, -.01); foot.position.set(0, hinge, 0); P.add(foot);
  // the ring and the disc it holds
  const seal = new T.Group(), prof = [[.1945, 0], [.1945, .017], [.1975, .0205], [.2015, .0205], [.2045, .016], [.2075, .0125], [.229, .0125], [.2315, .017], [.2345, .021], [.2395, .0205], [.2425, .015], [.2425, 0]].map(([x, y]) => new T.Vector2(x, y)), ring = mesh(new T.LatheGeometry(prof, 160), gold, seal); ring.rotation.x = Math.PI / 2; ring.material.side = T.DoubleSide;
  mesh(pyramids(.2075, .229, .0125, .0095), facet, seal); const disc = mesh(new T.CircleGeometry(.196, 128), new T.MeshPhysicalMaterial({ map: best, roughness: .5, clearcoat: .3, clearcoatRoughness: .2, envMapIntensity: .7 }), seal); disc.position.z = .008; P.add(seal);
  // the plate: brushed brass, the letters cut into it
  const tag = new T.Group(), pw = .7816, ph = .4443, body = mesh(new T.BoxGeometry(pw, ph, .009), gold, tag); body.position.z = .0045; const face = mesh(new T.PlaneGeometry(pw - .003, ph - .003), new T.MeshStandardMaterial({ map: plate, bumpMap: cut, bumpScale: .45, metalness: .42, roughness: .5, color: new T.Color(1.16, 1.14, 1.1), envMapIntensity: 1 }), tag); face.position.z = .0093; P.add(tag);
  // the heavy work is done in pieces, with a frame for the page between them
  const breathe = () => new Promise(r => requestAnimationFrame(() => setTimeout(r)));
  await breathe(); for (const t of [wood, best, plate, cut]) { R.initTexture(t); await breathe(); } await R.compileAsync(scene, cam); await breathe();
  let p = 1, tilt = 0, aim = 0, on = false, dirty = true, drawn = false, frame = 0, w0 = 0, h0 = 0; const LEAN = .2;
  function pose() {
    const a = smooth(ramp(p, .06, .46)), b = smooth(ramp(p, .16, .54)), up = smooth(ramp(p, .5, .97)), lean = mix(Math.PI / 2, LEAN, up);
    seal.position.set(0, H / 2 + .288, D + (1 - a) * .62); seal.rotation.z = (1 - a) * -1.5; tag.position.set(.002, H / 2 - .3, D + (1 - b) * .42); tag.rotation.z = (1 - b) * .16;
    P.rotation.x = -lean; P.position.z = mix(.62, .1, up); foot.visible = up > .25; foot.rotation.x = 2 * LEAN * smooth(ramp(up, .55, 1)); all.rotation.y = mix(.36, .47, up) + mix(.35, 0, smooth(ramp(p, 0, 1))) + tilt;
  }
  function draw() { const w = stage.clientWidth, h = stage.clientHeight; if (!w) return; if (w !== w0 || h !== h0) { w0 = w; h0 = h; R.setPixelRatio(Math.min(devicePixelRatio || 1, 2)); R.setSize(w, h, false); }
    pose(); const up = smooth(ramp(p, .5, .97)), u = Math.max(.76, .69 * h / w); cam.top = u; cam.bottom = -u; cam.right = u * w / h; cam.left = -cam.right - u * .05; cam.right -= u * .05; const c = V(0, mix(.26, .56, up), 0); cam.position.copy(c).add(V(4.6, mix(5.2, 3.5, up), 5.4)); cam.lookAt(c); cam.updateProjectionMatrix(); R.render(scene, cam); drawn = true; dirty = false; }
  const ask = () => { dirty = true; if (on && !frame) frame = requestAnimationFrame(loop); }, loop = () => { frame = 0; if (!on) return; if (Math.abs(aim - tilt) > .002) { tilt += (aim - tilt) * .14; dirty = true; } else tilt = aim; if (dirty) draw(); if (tilt !== aim) frame = requestAnimationFrame(loop); };
  track(stage, q => { p = q; ask(); }, { from: [.86, .35], to: [.44, .5] });
  if (!reduced && matchMedia('(hover:hover)').matches) { const li = stage.closest('.award'); li.addEventListener('pointermove', ev => { const b = stage.getBoundingClientRect(); aim = clamp((ev.clientX - b.left - b.width / 2) / 900, -.4, .4); ask(); }, { passive: true }); li.addEventListener('pointerleave', () => { aim = 0; ask(); }); }
  new ResizeObserver(ask).observe(stage); cv.addEventListener('webglcontextrestored', ask); draw(); void out;
  return { drawn: () => drawn, play(v) { on = v; if (v) ask(); } };
}
