/**
 * The ball as a character, and what happens at every contact, drawn for a white page: nothing glows,
 * because light added to white is white. Everything is ink, or the page's one red, laid over what is there.
 *
 * BallVisual wraps the loaded ball: it spins at a capped rate so the band reads, squashes along
 * the impact normal with a damped spring, stretches along its velocity when fast, keeps a soft shadow
 * straight under itself and draws a thin line of ink where it has just been. Impacts owns the pooled
 * contact rings and the few sparks of a perfect hit. Everything here is built from Three.js
 * constructors; nothing is a file.
 */
import * as THREE from '../../three/three.module.min.js';
import { BALL, clamp } from './consts.js';
import { softDisc, SHADE } from './court.js';

export const INK = 0x1b1713, RED = 0xd2281c;                    // --ink and --red of the page

const UP = new THREE.Vector3(0, 1, 0), Z = new THREE.Vector3(0, 0, 1);
const _q = new THREE.Quaternion(), _a = new THREE.Vector3(), _b = new THREE.Vector3(), _c = new THREE.Vector3();

class Trail {
  constructor(scene, n = 44, w0 = 0.0022, w1 = 0.003, life = 0.3) {
    this.n = n; this.pts = []; this.w0 = w0; this.w1 = w1; this.life = life;
    const geo = new THREE.BufferGeometry();
    this.pos = new Float32Array(n * 2 * 3); this.colors = new Float32Array(n * 2 * 4).fill(1);
    geo.setAttribute('position', new THREE.BufferAttribute(this.pos, 3));
    geo.setAttribute('color', new THREE.BufferAttribute(this.colors, 4));
    const idx = [];
    for (let i = 0; i < n - 1; i++) { const a = i * 2; idx.push(a, a + 1, a + 2, a + 1, a + 3, a + 2); }
    geo.setIndex(idx);
    this.mesh = new THREE.Mesh(geo, new THREE.MeshBasicMaterial({ color: INK, vertexColors: true, transparent: true, depthWrite: false, side: THREE.DoubleSide }));
    this.mesh.frustumCulled = false; this.mesh.renderOrder = 5;
    scene.add(this.mesh);
    this.mesh.visible = false;
  }
  push(p, t, speed) {
    const last = this.pts[0];
    // samples are spaced in time, so the ribbon's length does not depend on the frame rate
    if (last && (last.p.distanceToSquared(p) < 1e-6 || t - last.t < 0.007)) return;
    this.pts.unshift({ p: p.clone(), t, s: speed });
    while (this.pts.length > this.n) this.pts.pop();
  }
  clear() { this.pts.length = 0; this.mesh.visible = false; }
  update(now, camera, strength) {
    while (this.pts.length && now - this.pts[this.pts.length - 1].t > this.life) this.pts.pop();
    const n = this.pts.length;
    if (n < 2 || strength <= 0.01) { this.mesh.visible = false; return; }
    this.mesh.visible = true;
    const camDir = _c;
    for (let i = 0; i < this.n; i++) {
      const k = Math.min(i, n - 1), pt = this.pts[k];
      const prev = this.pts[Math.max(0, k - 1)].p, next = this.pts[Math.min(n - 1, k + 1)].p;
      _a.copy(prev).sub(next);
      if (_a.lengthSq() < 1e-8) _a.set(0, 0, 1);
      camDir.copy(camera.position).sub(pt.p);
      _b.crossVectors(_a, camDir).normalize();
      const fade = 1 - k / Math.max(1, n - 1);
      const w = (this.w0 + this.w1 * strength) * (0.4 + 0.6 * fade);
      const o = i * 6;
      this.pos[o] = pt.p.x + _b.x * w; this.pos[o + 1] = pt.p.y + _b.y * w; this.pos[o + 2] = pt.p.z + _b.z * w;
      this.pos[o + 3] = pt.p.x - _b.x * w; this.pos[o + 4] = pt.p.y - _b.y * w; this.pos[o + 5] = pt.p.z - _b.z * w;
      this.colors[i * 8 + 3] = this.colors[i * 8 + 7] = 0.75 * fade * Math.min(1, strength * 4);   // it fades along its length
    }
    this.mesh.geometry.attributes.position.needsUpdate = true;
    this.mesh.geometry.attributes.color.needsUpdate = true;
  }
}

export class BallVisual {
  constructor(asset, scene, camera) {
    this.camera = camera;
    this.root = new THREE.Group();          // world position
    this.squashG = new THREE.Group();       // oriented along the squash/stretch axis
    this.spinG = new THREE.Group();         // rotates with the ball
    this.root.add(this.squashG); this.squashG.add(this.spinG);
    asset.position.set(0, -BALL.R, 0);      // the loader rests it on y = 0; centre it
    this.spinG.add(asset);
    // where the ball is hidden behind something, a white ring shows through: the ring is
    // drawn only where the depth buffer already holds something nearer (GreaterDepth)
    this.xray = new THREE.Mesh(new THREE.RingGeometry(BALL.R * 1.2, BALL.R * 1.45, 32), new THREE.MeshBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0.9, depthTest: true, depthWrite: false, depthFunc: THREE.GreaterDepth, side: THREE.DoubleSide }));
    this.xray.renderOrder = 12;
    scene.add(this.xray);
    scene.add(this.root);
    this.halo = new THREE.Mesh(new THREE.TorusGeometry(0.03, 0.0014, 6, 32), new THREE.MeshBasicMaterial({ color: RED, transparent: true, opacity: 0, depthWrite: false }));
    this.halo.renderOrder = 4;
    this.root.add(this.halo);
    this.shadow = new THREE.Mesh(new THREE.PlaneGeometry(0.084, 0.084), new THREE.MeshBasicMaterial({ color: INK, map: softDisc(), transparent: true, opacity: 0.6, depthWrite: false }));
    this.shadow.rotation.x = -Math.PI / 2; this.shadow.renderOrder = 1;
    scene.add(this.shadow);
    this.trail = new Trail(scene);
    this.squash = 0; this.sqA = 0; this.sqT = 9; this.axis = new THREE.Vector3(0, 1, 0);
    this.flashT = 0;
    this.spinQ = new THREE.Quaternion();
  }
  /** A red ring that opens round the ball: the timing cue at the top of a toss. */
  flash() { this.flashT = 0.25; }
  impact(normal, strength) {
    this.axis.copy(normal).normalize();
    this.sqA = Math.max(this.sqA * Math.exp(-this.sqT * 16), clamp(strength * 0.55, 0.05, 0.2));
    this.sqT = 0;
  }
  update(dt, ball, now, visible, tableY) {
    this.root.visible = visible; this.shadow.visible = visible; this.xray.visible = visible;
    if (!visible) { this.trail.clear(); this.halo.material.opacity = 0; return; }
    this.root.position.copy(ball.p);
    this.xray.position.copy(ball.p);
    this.xray.lookAt(this.camera.position);
    this.xray.visible = visible && ball.p.z > 0.9;
    this.xray.material.opacity = 0.55 + 0.2 * Math.sin(now * 14);
    // spin: real axis, capped visual rate so direction reads instead of strobing. The spin is
    // kept as our own unit quaternion: reading it back from a world matrix that carries the
    // squash's non-uniform scale shears the axis, the quaternion drifts off unit length, and a
    // non-unit quaternion turns the sphere into a disc that never recovers.
    const ws = ball.w.length();
    if (ws > 1) {
      _a.copy(ball.w).divideScalar(ws);
      _q.setFromAxisAngle(_a, Math.min(ws, 28) * dt);
      this.spinQ.premultiply(_q).normalize();
    }
    // squash: a closed-form damped wobble, stable at any frame rate
    this.sqT += dt;
    this.squash = this.sqT < 0.4 ? this.sqA * Math.exp(-this.sqT * 16) * Math.cos(this.sqT * 30) : 0;
    const speed = ball.v.length();
    const stretch = clamp(speed / 90, 0, 0.16);
    if (Math.abs(this.squash) > 0.01) {
      this.squashG.quaternion.setFromUnitVectors(Z, this.axis);
      const s = this.squash;
      this.squashG.scale.set(1 + s * 0.5, 1 + s * 0.5, 1 - s);
    } else if (speed > 4) {
      _a.copy(ball.v).normalize();
      this.squashG.quaternion.setFromUnitVectors(Z, _a);
      this.squashG.scale.set(1 - stretch * 0.4, 1 - stretch * 0.4, 1 + stretch);
    } else { this.squashG.quaternion.identity(); this.squashG.scale.set(1, 1, 1); }
    this.spinG.quaternion.copy(this.squashG.quaternion).invert().multiply(this.spinQ).normalize();
    this.halo.visible = this.flashT > 0;
    if (this.halo.visible) { this.flashT -= dt; this.halo.material.opacity = Math.max(0, this.flashT / 0.25); this.halo.scale.setScalar(1.9 - 3 * this.flashT); this.halo.quaternion.copy(this.xray.quaternion); }
    this.shade(tableY);
    // trail
    this.trail.push(ball.p, now, speed);
    const strength = clamp((speed - 1.5) / 14, 0, 1);
    this.trail.update(now, this.camera, strength);
  }
  /** Draw the ball at p whatever the physics says: the page carries it to and from a match. */
  place(p, tableY) { this.root.position.copy(p); this.shade(tableY); }
  /** Its shadow, on the table or on the page, straight under it. */
  shade(tableY) {
    const p = this.root.position;
    const overTable = Math.abs(p.x) < 0.7625 && Math.abs(p.z) < 1.37 && p.y > tableY;
    const gy = overTable ? tableY + 0.002 : 0.003;
    const h = Math.max(0, p.y - gy);
    this.shadow.position.set(p.x, gy, p.z);
    const sc = 1 + h * 1.4;
    this.shadow.scale.set(sc, sc, 1);
    this.shadow.material.color.setHex(overTable ? INK : SHADE);
    this.shadow.material.opacity = overTable ? clamp(0.7 - h * 0.35, 0.3, 0.7) : clamp(0.4 - h * 0.18, 0.1, 0.4);
  }
}

/**
 * A speed line: a short, light, translucent streak that tapers to nothing, drawn as a ribbon of
 * recent points facing the camera. Normal blending, so it reads as a pencil stroke, not a light.
 */
class Streak {
  constructor(scene, n = 12, w = 0.003, life = 0.1, color = INK) {
    this.n = n; this.pts = []; this.w = w; this.life = life;
    const geo = new THREE.BufferGeometry();
    this.pos = new Float32Array(n * 2 * 3);
    geo.setAttribute('position', new THREE.BufferAttribute(this.pos, 3));
    const idx = [];
    for (let i = 0; i < n - 1; i++) { const a = i * 2; idx.push(a, a + 1, a + 2, a + 1, a + 3, a + 2); }
    geo.setIndex(idx);
    this.mesh = new THREE.Mesh(geo, new THREE.MeshBasicMaterial({ color, transparent: true, opacity: 0, depthWrite: false, side: THREE.DoubleSide }));
    this.mesh.frustumCulled = false; this.mesh.renderOrder = 5; this.mesh.visible = false;
    scene.add(this.mesh);
  }
  push(p, t) {
    const last = this.pts[0];
    if (last && (last.p.distanceToSquared(p) < 1e-6 || t - last.t < 0.007)) return;
    this.pts.unshift({ p: p.clone(), t });
    while (this.pts.length > this.n) this.pts.pop();
  }
  clear() { this.pts.length = 0; this.mesh.visible = false; }
  update(now, camera, opacity) {
    while (this.pts.length && now - this.pts[this.pts.length - 1].t > this.life) this.pts.pop();
    const n = this.pts.length;
    if (n < 2 || opacity < 0.01) { this.mesh.visible = false; return; }
    this.mesh.visible = true; this.mesh.material.opacity = opacity;
    for (let i = 0; i < this.n; i++) {
      const k = Math.min(i, n - 1), pt = this.pts[k];
      const prev = this.pts[Math.max(0, k - 1)].p, next = this.pts[Math.min(n - 1, k + 1)].p;
      _a.copy(prev).sub(next);
      if (_a.lengthSq() < 1e-8) _a.set(0, 0, 1);
      _c.copy(camera.position).sub(pt.p);
      _b.crossVectors(_a, _c).normalize();
      const fade = 1 - k / Math.max(1, n - 1);
      const w = this.w * fade * fade;                                // to a point at the tail
      const o = i * 6;
      this.pos[o] = pt.p.x + _b.x * w; this.pos[o + 1] = pt.p.y + _b.y * w; this.pos[o + 2] = pt.p.z + _b.z * w;
      this.pos[o + 3] = pt.p.x - _b.x * w; this.pos[o + 4] = pt.p.y - _b.y * w; this.pos[o + 5] = pt.p.z - _b.z * w;
    }
    this.mesh.geometry.attributes.position.needsUpdate = true;
  }
}

/**
 * Three speed lines behind a blade moving across its plane: ink, translucent, a tenth
 * of a second long, spread across the blade as the camera sees it. Very little, and only when
 * the blade really moves; a lunge is left to the ghosts.
 */
export class PaddleTrail {
  constructor(scene, rx = 0.075) {
    this.rx = rx;
    this.lines = [-0.55, 0, 0.55].map((off) => ({ off, s: new Streak(scene) }));
    this.inPlane = new THREE.Vector3(); this.t = new THREE.Vector3(); this.cam = new THREE.Vector3(); this.root = new THREE.Vector3();
    this.strength = 0;
  }
  clear() { for (const l of this.lines) l.s.clear(); this.strength = 0; }
  /** pos: blade centre; normal: face normal; vel: blade velocity, all in world space. */
  update(pos, normal, vel, now, camera, dt) {
    this.inPlane.copy(vel).addScaledVector(normal, -vel.dot(normal));
    const s = this.inPlane.length();
    const want = Math.min(1, Math.max(0, (s - 1.0) / 2.6));
    this.strength += (want - this.strength) * (1 - Math.exp(-16 * dt));
    this.cam.copy(camera.position).sub(pos);
    this.t.crossVectors(this.cam, this.inPlane);
    if (this.t.lengthSq() < 1e-6) this.t.set(0, 1, 0);
    this.t.normalize();
    for (const l of this.lines) {
      l.s.push(this.root.copy(pos).addScaledVector(this.t, l.off * this.rx), now);
      l.s.update(now, camera, this.strength * 0.2);
    }
  }
}

export class Impacts {
  constructor(scene) {
    this.scene = scene;
    this.rings = [];
    for (let i = 0; i < 10; i++) {
      const m = new THREE.Mesh(new THREE.RingGeometry(0.86, 1, 40), new THREE.MeshBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0, side: THREE.DoubleSide, depthWrite: false }));
      m.visible = false; m.renderOrder = 6;
      scene.add(m);
      this.rings.push({ m, t: 1, life: 0.25, size: 0.1 });
    }
    this.sparks = [];
    const sg = new THREE.BoxGeometry(0.004, 0.004, 0.035);
    for (let i = 0; i < 12; i++) {
      const m = new THREE.Mesh(sg, new THREE.MeshBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0, depthWrite: false }));
      m.visible = false; m.renderOrder = 6;
      scene.add(m);
      this.sparks.push({ m, v: new THREE.Vector3(), t: 1, life: 0.3 });
    }
  }
  ring(point, normal, color, size, life = 0.25, lift = 0) {
    let r = this.rings.find((x) => x.t >= 1) || this.rings[0];
    r.t = 0; r.life = life; r.size = size;
    r.m.position.copy(point).addScaledVector(normal, lift); r.m.quaternion.setFromUnitVectors(Z, _a.copy(normal).normalize());
    r.m.material.color.set(color); r.m.visible = true;
  }
  burst(point, normal, color, n, speed) {
    let made = 0;
    for (const s of this.sparks) {
      if (s.t < 1) continue;
      s.t = 0; s.life = 0.22 + Math.random() * 0.18;
      s.v.set(Math.random() - 0.5, Math.random() - 0.5, Math.random() - 0.5).multiplyScalar(2).addScaledVector(normal, 2.2).normalize().multiplyScalar(speed * (0.5 + Math.random()));
      s.m.position.copy(point); s.m.material.color.set(color); s.m.visible = true;
      if (++made >= n) break;
    }
  }
  /** kind: PERFECT | GOOD | EARLY | LATE | BLOCK | EDGE | THIN | BOUNCE | NET. A bounce is a white ring on the blue table, a hit an ink one, and red is for the best and the worst. */
  impact(point, normal, kind, speed) {
    const big = clamp(speed / 22, 0.2, 1.2);
    if (kind === 'PERFECT') { this.ring(point, normal, RED, 0.14 * big, 0.3); this.burst(point, normal, RED, 6, 2 + 2 * big); }
    else if (kind === 'EDGE') this.ring(point, normal, RED, 0.08, 0.22);
    else if (kind === 'BOUNCE') this.ring(point, normal, 0xffffff, 0.05 + 0.06 * big, 0.3, 0.004);
    else this.ring(point, normal, INK, kind === 'GOOD' ? 0.12 * big : 0.07, 0.22);
  }
  update(dt) {
    for (const r of this.rings) {
      if (r.t >= 1) continue;
      r.t = Math.min(1, r.t + dt / r.life);
      const e = 1 - Math.pow(1 - r.t, 2.2);
      const s = r.size * (0.25 + e);
      r.m.scale.set(s, s, s); r.m.material.opacity = (1 - r.t) * 0.9;
      if (r.t >= 1) r.m.visible = false;
    }
    for (const s of this.sparks) {
      if (s.t >= 1) continue;
      s.t = Math.min(1, s.t + dt / s.life);
      s.v.y -= 9.8 * dt; s.v.multiplyScalar(1 - 3 * dt);
      s.m.position.addScaledVector(s.v, dt);
      if (s.v.lengthSq() > 1e-4) { _a.copy(s.m.position).add(s.v); s.m.lookAt(_a); }
      s.m.material.opacity = 1 - s.t;
      if (s.t >= 1) s.m.visible = false;
    }
  }
}
