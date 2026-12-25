// The Justin Sun Prize. The two certificates lie on the page; as the entry comes up, the second slides out from under the first and the medal printed on it lifts off, stands up and turns to you.
// Everything is a function of the scroll and is drawn only when that changes. The picture of the medal and the sheets are the ones the prize sent.
import * as T from '../lib/three/three.module.min.js';
import { track, clamp, mix, ramp, smooth, out } from './scroll.js';
const V = (x, y, z) => new T.Vector3(x, y, z), load = u => new T.TextureLoader().loadAsync(new URL('../assets/prize/' + u, import.meta.url).href).then(t => { t.colorSpace = T.SRGBColorSpace; t.anisotropy = 8; return t; });
// what the gold reflects: a white room with a dark floor and one bright window
export const studio = R => { const room = new T.Scene(), panel = (c, k, w, h, p) => { const m = new T.Mesh(new T.PlaneGeometry(w, h), new T.MeshBasicMaterial({ color: new T.Color(c).multiplyScalar(k), side: T.DoubleSide })); m.position.copy(p); m.lookAt(0, 0, 0); room.add(m); }; room.background = new T.Color('#8d8478');
  panel('#fff', 5, 3, 5, V(-3, 3, 3)); panel('#fff', 2, 6, 6, V(0, 6, 0)); panel('#ffe9c4', 2.2, 1.2, 6, V(4, 1, 2)); panel('#2b2118', 1, 12, 12, V(0, -3, 0)); const pm = new T.PMREMGenerator(R), t = pm.fromScene(room, .04).texture; pm.dispose(); return t; };
export async function medal(stage, { reduced }) {
  const cv = stage.querySelector('canvas'), [face, one, two] = await Promise.all(['medal.webp', 'sheet-1.webp', 'sheet-2.webp'].map(load));
  const R = new T.WebGLRenderer({ canvas: cv, antialias: true, alpha: true }); R.setClearColor(0, 0); R.shadowMap.enabled = true; R.shadowMap.type = T.PCFSoftShadowMap; R.toneMapping = T.NoToneMapping;
  const scene = new T.Scene(), cam = new T.OrthographicCamera(-1, 1, 1, -1, .1, 20);
  scene.environment = studio(R);
  const sun = new T.DirectionalLight('#fff', 2.3); sun.position.set(-1.6, 4, 1.5); sun.castShadow = true; sun.shadow.mapSize.set(1024, 1024); sun.shadow.radius = 6; sun.shadow.bias = -.0005; Object.assign(sun.shadow.camera, { left: -1.4, right: 1.4, top: 1.4, bottom: -1.4, near: 1, far: 8 }); scene.add(sun);
  const shade = o => new T.ShadowMaterial({ color: '#3a3026', opacity: o, polygonOffset: true, polygonOffsetFactor: -1, polygonOffsetUnits: -1 });
  const floor = new T.Mesh(new T.PlaneGeometry(6, 6), shade(.16)); floor.rotation.x = -Math.PI / 2; floor.receiveShadow = true; scene.add(floor);
  // a sheet is the certificate itself, white on white, held by its shadow and a hairline
  const A = 2000 / 1414, sheet = (map, y) => { const g = new T.Group(), box = new T.Mesh(new T.BoxGeometry(1, .012, A), new T.MeshBasicMaterial({ color: '#ece7df' })), top = new T.Mesh(new T.PlaneGeometry(1, A), new T.MeshBasicMaterial({ map })), sh = new T.Mesh(top.geometry, shade(.2)); box.castShadow = true; for (const m of [top, sh]) m.rotation.x = -Math.PI / 2; top.position.y = .0062; sh.position.y = .0068; sh.receiveShadow = true;
    const line = new T.LineLoop(new T.BufferGeometry().setFromPoints([[-1, -1], [1, -1], [1, 1], [-1, 1]].map(([x, z]) => V(x * .5, .007, z * A / 2))), new T.LineBasicMaterial({ color: '#ddd8d1' })); g.add(box, top, sh, line); g.position.y = y; scene.add(g); return g; };
  const under = sheet(two, .007), over = sheet(one, .022);
  // the medal: a turned disc with a soft edge; its face is the picture, whose lights and darks also give it a little relief
  const r = .1386, d = .021, disc = new T.Group(), prof = [[0, -d / 2], [r * .95, -d / 2], [r * .985, -d * .42], [r, -d * .2], [r, d * .2], [r * .985, d * .42], [r * .96, d / 2]].map(([x, y]) => new T.Vector2(x, y));
  const gold = new T.MeshStandardMaterial({ color: '#e0b04a', metalness: 1, roughness: .34 }), rim = new T.Mesh(new T.LatheGeometry(prof, 128), gold); rim.castShadow = true;
  const front = new T.Mesh(new T.CircleGeometry(r * .97, 128), new T.MeshStandardMaterial({ map: face, bumpMap: face, bumpScale: 1.4, metalness: .35, roughness: .42, color: new T.Color(1.32, 1.3, 1.24), envMapIntensity: 1.2 })); front.rotation.x = -Math.PI / 2; front.position.y = d / 2 + .0004; disc.add(rim, front); scene.add(disc);
  const home = V((706 / 1414 - .5), .029 + d / 2, (422 / 2000 - .5) * A), qa = new T.Quaternion(), qb = new T.Quaternion(), e = new T.Euler();
  let P = 1, tilt = 0, aim = 0, on = false, dirty = true, drawn = false, frame = 0, W = 0, H = 0;
  function pose(p) {
    const s = smooth(ramp(p, .02, .45)); under.position.x = mix(0, .1, s); under.position.z = mix(0, -.06, s); under.rotation.y = mix(0, -.15, s); over.rotation.y = mix(0, .07, s);
    const up = smooth(ramp(p, .14, .7)), k = mix(1, 3.75, up), end = V(-.02, .67, .02), a = home.clone().applyAxisAngle(V(0, 1, 0), over.rotation.y); disc.scale.setScalar(k);
    disc.position.set(mix(a.x, end.x, up), mix(a.y, end.y, out(ramp(p, .14, .7))), mix(a.z, end.z, up));
    qa.setFromEuler(e.set(0, over.rotation.y, 0)); const yaw = Math.PI / 4 + mix(.75, -.4, smooth(ramp(p, .3, 1))) + tilt; qb.setFromEuler(e.set(0, yaw, 0, 'YXZ')).multiply(new T.Quaternion().setFromAxisAngle(V(1, 0, 0), Math.PI / 2 - .16)); disc.quaternion.slerpQuaternions(qa, qb, up);
  }
  function draw() { const w = stage.clientWidth, h = stage.clientHeight; if (!w) return; if (w !== W || h !== H) { W = w; H = h; R.setPixelRatio(Math.min(devicePixelRatio || 1, 2)); R.setSize(w, h, false); }
    const u = Math.max(.84, .95 * h / w); cam.top = u; cam.bottom = -u; cam.right = u * w / h; cam.left = -cam.right; cam.position.set(5.05, 4.62, 4.95); cam.lookAt(.05, .3, -.05); cam.updateProjectionMatrix(); pose(P); R.render(scene, cam); drawn = true; dirty = false; }
  const ask = () => { dirty = true; if (on && !frame) frame = requestAnimationFrame(loop); }, loop = () => { frame = 0; if (!on) return; if (Math.abs(aim - tilt) > .002) { tilt += (aim - tilt) * .14; dirty = true; } else tilt = aim; if (dirty) draw(); if (tilt !== aim) frame = requestAnimationFrame(loop); };
  track(stage, p => { P = p; ask(); }, { from: [.98, .2], to: [.12, .3], rest: .8 });
  if (!reduced && matchMedia('(hover:hover)').matches) { const li = stage.closest('li'); li.addEventListener('pointermove', ev => { const b = stage.getBoundingClientRect(); aim = clamp((ev.clientX - b.left - b.width / 2) / 700, -.5, .5); ask(); }, { passive: true }); li.addEventListener('pointerleave', () => { aim = 0; ask(); }); }
  new ResizeObserver(ask).observe(stage); cv.addEventListener('webglcontextrestored', ask); draw();
  return { drawn: () => drawn, play(v) { on = v; if (v) ask(); } };
}
