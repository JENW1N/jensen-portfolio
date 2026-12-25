/**
 * What the match is played on: the table, its net, two bats and the ball, lit by one sun, standing on the page.
 * There is no hall. The canvas is clear wherever nothing stands, so the page is the floor, and the table's
 * shadow on it is painted: a soft patch under the top and a small dark one under each castor.
 */
import * as THREE from '../../three/three.module.min.js';
import { ASSET, preloadAssets } from '../assetlib.js';
import { toonify } from './toon.js';
import { TABLE, PALETTE } from './consts.js';

export const SHADE = 0x3a3026;                                  // the shadow colour of the page's other figures

/** A white texture whose alpha is f(u, v), u and v from -1 to 1. */
function alphaTexture(w, h, f) {
  const d = new Uint8Array(w * h * 4);
  for (let j = 0; j < h; j++) for (let i = 0; i < w; i++) {
    const o = (j * w + i) * 4; d[o] = d[o + 1] = d[o + 2] = 255;
    d[o + 3] = Math.round(255 * Math.min(1, Math.max(0, f((i + 0.5) / w * 2 - 1, (j + 0.5) / h * 2 - 1))));
  }
  const t = new THREE.DataTexture(d, w, h, THREE.RGBAFormat);
  t.colorSpace = THREE.SRGBColorSpace; t.minFilter = t.magFilter = THREE.LinearFilter; t.needsUpdate = true;
  return t;
}

/** A round shadow with a soft edge, for the ball. */
export const softDisc = () => alphaTexture(48, 48, (u, v) => { const k = Math.min(1, Math.max(0, (1 - Math.hypot(u, v)) / 0.55)); return k * k * (3 - 2 * k); });

/** The table's shadow on the page. */
function groundShadow(scene) {
  const X = TABLE.halfW + 0.34, Z = TABLE.halfL + 0.3, S = 0.17;
  const edge = (x, a) => { const s = (t) => 1 / (1 + Math.exp(-t / S * 2.4)); return s(x + a) * s(a - x); };
  const tex = alphaTexture(144, 200, (u, v) => {
    const x = u * X, z = v * Z, rim = Math.min(1, Math.min(X - Math.abs(x), Z - Math.abs(z)) / 0.24);
    let a = 0.72 * edge(x, TABLE.halfW - 0.1) * edge(z, TABLE.halfL - 0.18);
    for (const sx of [-1, 1]) for (const sz of [-1, 1]) a += 0.6 * Math.exp(-((x - sx * 0.63) ** 2 + (z - sz * 0.95) ** 2) / (2 * 0.06 ** 2));
    return a * rim * rim * (3 - 2 * rim);
  });
  const m = new THREE.Mesh(new THREE.PlaneGeometry(2 * X, 2 * Z), new THREE.MeshBasicMaterial({ color: SHADE, map: tex, transparent: true, opacity: 0.3, depthWrite: false }));
  m.rotation.x = -Math.PI / 2; m.position.y = 0.001; m.renderOrder = -2;
  scene.add(m);
  return m;
}

function lights(scene, phone) {
  const key = new THREE.DirectionalLight(0xffffff, 2.1);
  key.position.set(1.3, 4.6, 1.5); key.target.position.set(0, TABLE.H, 0);
  key.castShadow = true;
  key.shadow.mapSize.setScalar(phone ? 1024 : 2048);
  Object.assign(key.shadow.camera, { left: -1.9, right: 1.9, top: 2.2, bottom: -2.2, near: 1, far: 7 });
  key.shadow.radius = 3; key.shadow.bias = -0.0006; key.shadow.normalBias = 0.012;
  scene.add(key, key.target, new THREE.HemisphereLight(0xffffff, 0xb9b2aa, 1.25));
}

/** The bats' rubber: a painted highlight, a darker rim, pimple grain. */
function rubberTexture() {
  // the extruded ellipse's UVs are its shape coordinates in metres; repeat/offset map the
  // 0.071 x 0.0735 topsheet onto the canvas
  const S = 256, c = document.createElement('canvas'); c.width = S; c.height = S;
  const x = c.getContext('2d');
  x.fillStyle = '#e6e6e6'; x.fillRect(0, 0, S, S);
  const hi = x.createRadialGradient(S * 0.36, S * 0.3, 0, S * 0.36, S * 0.3, S * 0.36);
  hi.addColorStop(0, 'rgba(255,255,255,0.72)'); hi.addColorStop(0.45, 'rgba(255,255,255,0.22)'); hi.addColorStop(1, 'rgba(255,255,255,0)');
  x.fillStyle = hi; x.fillRect(0, 0, S, S);
  x.fillStyle = 'rgba(0,0,0,0.09)';
  for (let j = 3; j < S; j += 6) for (let i = 3 + ((j / 6) % 2) * 3; i < S; i += 6) { x.beginPath(); x.arc(i, j, 1.1, 0, Math.PI * 2); x.fill(); }
  const t = new THREE.CanvasTexture(c);
  t.wrapS = t.wrapT = THREE.RepeatWrapping;
  t.repeat.set(1 / (2 * 0.075), 1 / (2 * 0.0785)); t.offset.set(0.5, 0.5);
  t.anisotropy = 4; t.colorSpace = THREE.SRGBColorSpace;
  return t;
}

function netTexture() {
  const c = document.createElement('canvas'); c.width = 128; c.height = 64;
  const x = c.getContext('2d');
  x.fillStyle = '#ffffff';
  for (let i = 0; i <= 128; i += 8) x.fillRect(i - 1, 0, 2, 64);
  for (let j = 0; j <= 64; j += 8) x.fillRect(0, j - 1, 128, 2);
  const t = new THREE.CanvasTexture(c);
  t.wrapS = t.wrapT = THREE.RepeatWrapping; t.repeat.set(7.5, 1.15);
  t.anisotropy = 4; t.colorSpace = THREE.SRGBColorSpace;
  return t;
}

export async function buildCourt(scene, { phone = false } = {}) {
  const url = (n) => `./assets/${n}.js`, out = {};
  await preloadAssets(['table', 'ball'].map(url));
  lights(scene, phone);
  out.ground = groundShadow(scene);
  out.table = toonify(await ASSET(url('table')), { outline: 0.006 });
  scene.add(out.table);
  out.net = toonify(await ASSET(url('net'), { keepHierarchy: true }), { outline: 0.0025 });
  if (out.net.userData.cloth) {
    // a net is holes: a grid drawn into a canvas at load time, cut out with alphaTest, so the
    // ball and the far side show through and the cloth still deforms
    const m = out.net.userData.cloth.material.clone();
    m.map = netTexture(); m.alphaTest = 0.5; m.transparent = false; m.side = THREE.DoubleSide;
    m.color.setHex(0x0f1626); m.needsUpdate = true;
    out.net.userData.cloth.material = m;
    out.net.userData.cloth.castShadow = false;
  }
  out.net.position.set(0, TABLE.H - (out.net.userData.net ? out.net.userData.net.surfaceY : 0), 0);
  scene.add(out.net);
  out.paddles = [];
  const rubber = rubberTexture();
  for (let i = 0; i < 2; i++) {
    const p = toonify(await ASSET(url('paddle'), { keepHierarchy: true }), { outline: 0.0028 });
    p.traverse((o) => {
      if (!o.isMesh || o.userData.hull) return;
      o.material = o.material.clone();
      const hex = o.material.userData.srcColor;
      if (hex === 0xc8202b || hex === 0x1a1a1f) { o.material.map = rubber; o.material.needsUpdate = true; }
    });
    out.paddles.push(p);
  }
  // the orange ball of Figure 1: a white one is lost on a white page. Its band stays, darker, so that spin reads
  out.ball = toonify(await ASSET(url('ball')), { outline: 0.0022 });
  out.ball.traverse((o) => {
    if (!o.isMesh || o.userData.hull) return;
    o.castShadow = o.receiveShadow = false;                    // its shadow is the soft disc straight under it, which says where it is
    o.material = o.material.clone();
    o.material.color.setHex(o.material.userData.srcColor === PALETTE.lineWhite ? 0xff7a1a : 0xb8480a);
  });
  return out;
}
