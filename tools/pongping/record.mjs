/* Record two copies of PongPing's CPU against its original ball physics and rules.
 * The near CPU sees the mirrored table, just as the game mirrors serve assistance.
 * The display loop matches comparable recorded states; no physics runs on the portfolio page.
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
const original = chosen.frames;
const sample = frame => {
  const index = Math.floor(frame), t = frame-index;
  const a = original[index], b = original[index+1] || a;
  const value = [];
  for (const body of [0,7,14]) {
    for (let k=0;k<3;k++) value[body+k]=(a[body+k]*(1-t)+b[body+k]*t)/10000;
    const q = new THREE.Quaternion().fromArray(a,body+3).normalize();
    q.slerp(new THREE.Quaternion().fromArray(b,body+3).normalize(),t).toArray(value,body+3);
  }
  return value;
};
const distance = (a,b,offset=0) => Math.hypot(...a.slice(offset,offset+3).map((v,k)=>v-b[offset+k]));
const angle = (a,b,offset) => new THREE.Quaternion().fromArray(a,offset+3).angleTo(new THREE.Quaternion().fromArray(b,offset+3));
// A periodic display clip starts and ends at comparable net crossings in the
// same direction. No serve, point or transport UI interrupts the repeated rally.
const crossings=[];
for(let frame=rally.start+60;frame<rally.end-40;frame++) {
  const a=original[frame-1][2],b=original[frame][2];
  if(a*b>=0)continue;
  const at=frame-1-a/(b-a),value=sample(at);
  const velocity=[0,1,2].map(k=>(original[frame+1][k]-original[frame-1][k])/10000*fps/2);
  crossings.push({frame:at,direction:Math.sign(b-a),value,velocity});
}
let pair;
for(const a of crossings)for(const b of crossings) {
  if(b.frame-a.frame<fps*7||a.direction!==b.direction)continue;
  const cost=distance(a.value,b.value)+.3*(distance(a.value,b.value,7)+distance(a.value,b.value,14))
    +.018*distance(a.velocity,b.velocity)+.04*(angle(a.value,b.value,7)+angle(a.value,b.value,14));
  if(!pair||cost<pair.cost)pair={a,b,cost};
}
if(!pair)throw new Error('No suitable same-direction periodic clip.');
const {a,b}=pair,intervals=Math.round(b.frame-a.frame),sourceStep=(b.frame-a.frame)/intervals;
const frames=Array.from({length:intervals+1},(_,i)=>sample(a.frame+i*sourceStep));
const events=rally.events.filter(e=>e.frame>a.frame&&e.frame<b.frame)
  .map(e=>({...e,frame:(e.frame-a.frame)/sourceStep}));
const contacts=events.filter(e=>e.legal);
if(contacts.length<8||contacts.length%2)throw new Error('The loop needs an even number of alternating returns.');
const lastStroke=events.filter(e=>e.type==='paddle').at(-1).frame;
const maxCorrections=[0,0,0];
for(const body of [0,7,14]) {
  const first=frames[0].slice(body,body+7),end=frames[intervals].slice(body,body+7);
  const firstVelocity=first.slice(0,3).map((v,k)=>(frames[1][body+k]-v)*fps);
  const endVelocity=end.slice(0,3).map((v,k)=>(v-frames[intervals-1][body+k])*fps);
  const delta=first.slice(0,3).map((v,k)=>v-end[k]);
  const dv=firstVelocity.map((v,k)=>v-endVelocity[k]);
  // Match the ball only after the last recorded stroke, keeping every bounce
  // untouched. The paddles settle over 0.6 s. This small display correction is
  // recorded in provenance; the game physics and bot source remain unchanged.
  const bridgeStart=body===0?Math.ceil(lastStroke)+1:Math.max(0,intervals-Math.round(.6*fps));
  const bridgeFrames=intervals-bridgeStart,span=bridgeFrames/fps;
  if(bridgeFrames<5)throw new Error('Insufficient post-stroke space for closure.');
  const qFirst=new THREE.Quaternion().fromArray(first,3),qEnd=new THREE.Quaternion().fromArray(end,3);
  const rotation=qFirst.clone().multiply(qEnd.clone().invert()).normalize();
  for(let i=0;i<=intervals;i++) {
    const u=Math.max(0,(i-bridgeStart)/bridgeFrames),h01=3*u*u-2*u*u*u,h11=u*u*u-u*u;
    const shift=delta.map((v,k)=>h01*v+h11*span*dv[k]);
    for(let k=0;k<3;k++)frames[i][body+k]+=shift[k];
    maxCorrections[body/7]=Math.max(maxCorrections[body/7],Math.hypot(...shift));
    // A slow phase correction closes the spinning ball's orientation; the
    // paddle correction uses the same gentle settle as its position.
    const phase=body===0?i/intervals:h01;
    const q=new THREE.Quaternion().fromArray(frames[i],body+3);
    new THREE.Quaternion().slerp(rotation,phase).multiply(q).normalize().toArray(frames[i],body+3);
  }
  // Exact endpoints and matching sampled velocity, including orientation.
  for(let k=0;k<3;k++) {
    frames[intervals][body+k]=first[k];
    frames[intervals-1][body+k]=first[k]-firstVelocity[k]/fps;
  }
  const q0=new THREE.Quaternion().fromArray(frames[0],body+3);
  const q1=new THREE.Quaternion().fromArray(frames[1],body+3);
  const step=q1.clone().multiply(q0.clone().invert());
  step.invert().multiply(q0).normalize().toArray(frames[intervals-1],body+3);
  q0.toArray(frames[intervals],body+3);
}
for(let i=0;i<contacts.length;i++) {
  const current=contacts[i],previous=contacts[(i+contacts.length-1)%contacts.length];
  if(current.owner===previous.owner)throw new Error('CPU contacts must alternate across the seam too.');
  const gap=(current.frame-previous.frame+intervals)%intervals;
  if(!events.some(e=>e.type==='table'&&e.side===current.owner&&
    (e.frame-previous.frame+intervals)%intervals<gap&&(e.frame-previous.frame+intervals)%intervals>0))
    throw new Error('Every return must follow its receiver-side bounce, including across the seam.');
}
const sources=Object.fromEntries(['bots','physics','rules','consts'].map(name=>[name+'.js',
  createHash('sha256').update(readFileSync(new URL(`game/${name}.js`,import.meta.url))).digest('hex')]));
const recording={version:2,fps,stride:21,precision:10000,frames:frames.flat().map(rounded),events,
  returns:contacts.length,seed,preset:'club-exhibition',loopFrames:intervals};
writeFileSync(new URL('../../pongping-replay-data.js',import.meta.url),
  '/* A periodic CPU vs CPU display recording; generated by tools/pongping/record.mjs. */\nwindow.PongPingReplayData='+JSON.stringify(recording)+';\n');
writeFileSync(new URL('replay-provenance.json',import.meta.url),JSON.stringify({
  repository:'https://github.com/JENW1N/celluloid',revision:'741d1decda66e4f9d667f0522d840df6bb939f22',
  sourceSHA256:sources,seed,preset,simulationFPS:fps,physicsSubstep:'at most 1/600 s',
  sourceRallyLegalReturns:rally.hits,loopLegalReturns:contacts.length,durationSeconds:intervals/fps,
  sourceFrameRange:[a.frame,b.frame],maxDisplayPositionCorrectionMeters:maxCorrections,
  validation:'Original Match accepts every return. Contacts alternate and follow the receiver-side bounce, including across the loop boundary.',
  loop:'Same-direction net crossings matched with a post-stroke Hermite position correction and periodic orientation. Endpoints and sampled velocities match exactly. No fade, point reset or missing frames. Hover freezes the shared clock.'
},null,2)+'\n');
console.log(`Recorded a seamless ${contacts.length}-return display loop in ${(intervals/fps).toFixed(2)} s; ${intervals+1} frames.`);
console.log('Maximum position corrections (ball, near paddle, far paddle): '+maxCorrections.map(n=>n.toFixed(4)).join(', ')+' m.');
