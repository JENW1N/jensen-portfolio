/* Record two copies of PongPing's CPU against its original ball physics and rules.
 * The near CPU sees the mirrored table, just as the game mirrors serve assistance.
 * No trajectory is authored by hand and no physics runs on the portfolio page.
 */
import * as THREE from 'three';
import { Bot } from './game/bots.js';
import { BallState, stepWorld } from './game/physics.js?v=202609240115';
import { Match } from './game/rules.js';
import { LEVELS, TABLE } from './game/consts.js?v=202609240115';
import { writeFileSync, readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';

const fps = 120, dt = 1 / fps;
const preset = { ...LEVELS.club, speed: 8.5, react: .07, whiff: 0, sigma: .055,
  sigmaTheta: .008, spd: [6.5, 9], spin: [120, 260], smash: false, place: 'center' };
const rounded = n => Math.round(n * 10000);
const mirrorBall = b => {
  b.p.z *= -1; b.pPrev.z *= -1; b.v.z *= -1; b.w.x *= -1; b.w.y *= -1;
  b.netHold *= -1;
  return b;
};
const mirrorEvent = e => ({ ...e, ...(e.owner === undefined ? {} : { owner: 1 - e.owner }),
  ...(e.side === undefined ? {} : { side: 1 - e.side }), ...(e.z === undefined ? {} : { z: -e.z }),
  ...(e.point ? { point: new THREE.Vector3(e.point.x, e.point.y, -e.point.z) } : {}),
  ...(e.normal ? { normal: new THREE.Vector3(e.normal.x, e.normal.y, -e.normal.z) } : {}) });
function seeded(seed) {
  return () => { seed |= 0; seed = seed + 0x6D2B79F5 | 0; let n = Math.imul(seed ^ seed >>> 15, 1 | seed);
    n = n + Math.imul(n ^ n >>> 7, 61 | n) ^ n; return ((n ^ n >>> 14) >>> 0) / 4294967296; };
}
function simulate(seed) {
  Math.random = seeded(seed);
  const match = new Match(); match.startGame(1);
  const nearMatch = {
    get state() { return match.state; }, get server() { return 1 - match.server; },
    get lastHitter() { return match.lastHitter < 0 ? -1 : 1 - match.lastHitter; },
    get bounces() { return [...match.bounces].reverse(); }, get totalPoints() { return match.totalPoints; },
    toss() { match.toss(); }, tossFailed() { match.tossFailed(); }
  };
  const ball = new BallState(), mirrored = new BallState(), bots = [new Bot('club'), new Bot('club')];
  bots.forEach(b => { b.cfg = { ...preset }; });
  const frames = [], events = [], rallies = [], pending = [], pointEvents = [];
  let rallyStart = null;
  const spinQ = new THREE.Quaternion(), dq = new THREE.Quaternion(), spinAxis = new THREE.Vector3();
  const pos = new THREE.Vector3(), aim = new THREE.Vector3(), pivot = new THREE.Object3D();
  const yAxis = new THREE.Vector3(0, 1, 0), backhand = new THREE.Quaternion();
  function notify(e, now) {
    bots[1].onBallEvent(e, ball, match, now);
    mirrorBall(mirrored.copy(ball));
    bots[0].onBallEvent(mirrorEvent(e), mirrored, nearMatch, now);
  }
  function pose(owner) {
    const bot = bots[owner]; bot.visualPos(pos);
    const normal = bot.normal.clone();
    if (owner === 0) { pos.z *= -1; normal.z *= -1; }
    pivot.position.copy(pos); pivot.up.set(0, 1, 0); pivot.lookAt(aim.copy(pos).add(normal));
    pivot.rotateX(-.22); pivot.rotateZ((owner === 0 ? 1 : -1) * (1 - 2 * bot.flip) * .18);
    backhand.setFromAxisAngle(yAxis, bot.flip * Math.PI);
    const q = pivot.quaternion.clone().multiply(backhand);
    return [...pos.toArray(), ...q.toArray()].map(rounded);
  }
  for (let frame = 0; frame < fps * 100 && !match.over; frame++) {
    const now = frame * dt, ev = [];
    for (const e of pending.splice(0)) notify(e, now);
    bots[1].update(dt, ball, match, now, bots[0].pos.x, ev);
    mirrorBall(mirrored.copy(ball));
    const nearEv = [];
    bots[0].update(dt, mirrored, nearMatch, now, bots[1].pos.x, nearEv);
    ball.copy(mirrorBall(mirrored)); ev.push(...nearEv.map(mirrorEvent));
    if (match.state === 'TOSS' || match.state === 'IN_PLAY' || match.state === 'POINT_OVER')
      stepWorld(ball, [], dt, ev, Math.random);
    for (const e of ev) {
      const result = match.onEvent(e, now);
      if (e.type === 'paddle' || e.type === 'table' || e.type === 'netclip') {
        const p = e.point?.toArray() || [e.x, e.type === 'table' ? TABLE.H : e.y, e.z || 0];
        const record = { frame, type: e.type, ...(e.owner === undefined ? {} : { owner: e.owner }),
          ...(e.side === undefined ? {} : { side: e.side }), p: p.map(rounded),
          kind: e.kind || 'bounce', speed: Math.round((e.speedOut || e.speed || 0) * 10),
          spin: Math.round(e.spin || 0), legal: result?.legal !== undefined, serve: result?.serve !== undefined };
        events.push(record);
        if (result?.serve !== undefined) { rallyStart = frame; pointEvents.length = 0; spinQ.identity(); }
        if (rallyStart !== null) pointEvents.push(record);
      }
      if (e.type === 'table') pending.push(e); else notify(e, now);
      if (result?.point !== undefined || result?.let) finish(result, frame);
    }
    const out = match.checkOut(ball); if (out) finish(out, frame);
    if (ball.w.lengthSq() > 0) {
      spinAxis.copy(ball.w).normalize(); dq.setFromAxisAngle(spinAxis, ball.w.length() * dt);
      spinQ.premultiply(dq).normalize();
    }
    frames.push([...ball.p.toArray(), ...spinQ.toArray(), ...pose(0), ...pose(1)].map((v,i) => i < 7 ? rounded(v) : v));
    if (match.update(dt) === 'serve') { bots.forEach(b => b.reset()); pending.length = 0; }
  }
  function finish(result, end) {
    if (rallyStart !== null && !result.let) rallies.push({ start: rallyStart, end,
      winner: result.point, reason: result.reason, events: [...pointEvents],
      hits: pointEvents.filter(e => e.legal).length, score: [...match.score] });
    rallyStart = null;
  }
  return { seed, frames, rallies };
}
const randomOriginal = Math.random;
let chosen;
for (const seed of [404, 16, 2026, 4041]) {
  const game = simulate(seed), rally = game.rallies.sort((a,b) => b.hits - a.hits)[0];
  console.log(`seed ${seed}: ${game.rallies.length} points, longest ${rally?.hits || 0} returns`);
  if (rally && (!chosen || rally.hits > chosen.rally.hits)) chosen = { ...game, rally };
  if (rally?.hits >= 18) break;
}
Math.random = randomOriginal;
if (!chosen || chosen.rally.hits < 8) throw new Error('No sufficiently long legal rally was recorded.');
const { rally, seed } = chosen;
const start = Math.max(0, rally.start - 48), end = Math.min(chosen.frames.length - 1, rally.end + 72);
const frames = chosen.frames.slice(start, end + 1).flat();
const events = rally.events.map(e => ({ ...e, frame: e.frame - start }));
const contacts = events.filter(e => e.legal);
for (let i = 1; i < contacts.length; i++) {
  if (contacts[i].owner === contacts[i-1].owner) throw new Error('CPU contacts must alternate.');
  if (!events.some(e => e.type === 'table' && e.side === contacts[i].owner && e.frame > contacts[i-1].frame && e.frame <= contacts[i].frame))
    throw new Error('Every legal return must follow a receiver-side bounce.');
}
const sources = Object.fromEntries(['bots','physics','rules','consts'].map(name => [name + '.js',
  createHash('sha256').update(readFileSync(new URL(`game/${name}.js`, import.meta.url))).digest('hex')]));
const recording = { version: 1, fps, stride: 21, precision: 10000, frames, events,
  pointFrame: rally.end - start, winner: rally.winner, reason: rally.reason,
  returns: rally.hits, seed, preset: 'club-exhibition', tailFrames: 48 };
writeFileSync(new URL('../../pongping-replay-data.js', import.meta.url),
  '/* A deterministic CPU vs CPU recording; generated by tools/pongping/record.mjs. */\nwindow.PongPingReplayData=' + JSON.stringify(recording) + ';\n');
writeFileSync(new URL('replay-provenance.json', import.meta.url), JSON.stringify({
  repository: 'https://github.com/JENW1N/celluloid', revision: '741d1decda66e4f9d667f0522d840df6bb939f22',
  sourceSHA256: sources, seed, preset, simulationFPS: fps, physicsSubstep: 'at most 1/600 s',
  legalReturns: rally.hits, durationSeconds: (end-start)/fps, winner: rally.winner, reason: rally.reason,
  validation: 'Both CPUs use Bot; returns alternate and follow the correct-side bounce; Match accepts every return.',
  loop: 'After the point, a short dissolve resets the recorded frame. Hover time freezes every part of the replay.'
}, null, 2) + '\n');
console.log(`Recorded ${rally.hits} legal returns in ${((end-start)/fps).toFixed(2)} s; ${frames.length/21} frames.`);
