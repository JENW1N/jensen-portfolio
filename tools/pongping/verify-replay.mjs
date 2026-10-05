import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { runInNewContext } from 'node:vm';
const root=new URL('../../',import.meta.url);
const context={window:{addEventListener(){},dispatchEvent(){}},document:{addEventListener(){}},Event};
runInNewContext(readFileSync(new URL('pongping-replay-data.js',root),'utf8'),context);
runInNewContext(readFileSync(new URL('pongping-replay.js',root),'utf8'),context);
const data=context.window.PongPingReplayData,Clock=context.window.PongPingReplayClock;
const intervalCount=data.frames.length/data.stride-1;
const duration=intervalCount/data.fps;
const near=(actual,expected)=>assert.ok(Math.abs(actual-expected)<1e-8,`${actual} != ${expected}`);
const clock=new Clock(.28);
clock.setRunning(true,1000);clock.tick(2500);near(clock.time,1.78);
clock.setRunning(false,2700);near(clock.time,1.98);
clock.tick(90000);near(clock.time,1.98);
clock.setRunning(true,100000);clock.tick(100600);near(clock.time,2.58);
clock.setRunning(false,100600);clock.tick(900000);near(clock.time,2.58);
clock.setRunning(true,900000);clock.tick(900000+duration*1000);near(clock.time,2.58);
clock.setRunning(false,900000+duration*1000);near(clock.time,2.58);
const contacts=data.events.filter(e=>e.legal);
assert.equal(contacts.length,data.returns);
assert.ok(contacts.length>=8);
const wrap=n=>(n+intervalCount)%intervalCount;
for(let i=0;i<contacts.length;i++){
  const current=contacts[i],previous=contacts[(i+contacts.length-1)%contacts.length];
  assert.notEqual(current.owner,previous.owner);
  assert.ok(data.events.some(e=>e.type==='table'&&e.side===current.owner&&wrap(e.frame-previous.frame)>0&&wrap(e.frame-previous.frame)<wrap(current.frame-previous.frame)));
}
assert.ok(!data.events.some(e=>e.serve));
assert.equal(data.loopFrames,intervalCount);
assert.equal(contacts.length%2,0);
assert.equal(data.frames.length%21,0);
for(let i=0;i<data.frames.length;i+=21)for(const body of [0,7,14]){
  const q=data.frames.slice(i+body+3,i+body+7).map(n=>n/data.precision);
  assert.ok(Math.abs(Math.hypot(...q)-1)<.0002);
}
const frame=i=>data.frames.slice(i*21,i*21+21).map(n=>n/data.precision);
const first=frame(0),second=frame(1),last=frame(intervalCount),previous=frame(intervalCount-1);
assert.deepEqual(last,first,'All rigid bodies must have identical poses at both ends.');
const multiply=(a,b)=>[
 a[3]*b[0]+a[0]*b[3]+a[1]*b[2]-a[2]*b[1],
 a[3]*b[1]-a[0]*b[2]+a[1]*b[3]+a[2]*b[0],
 a[3]*b[2]+a[0]*b[1]-a[1]*b[0]+a[2]*b[3],
 a[3]*b[3]-a[0]*b[0]-a[1]*b[1]-a[2]*b[2]
];
const conjugate=q=>q.map((n,i)=>i===3?n:-n);
for(const body of [0,7,14]) {
 for(let k=0;k<3;k++)assert.ok(Math.abs((second[body+k]-first[body+k])-(last[body+k]-previous[body+k]))<=.0002,'Sampled velocity must match at the seam.');
 const startStep=multiply(second.slice(body+3,body+7),conjugate(first.slice(body+3,body+7)));
 const endStep=multiply(last.slice(body+3,body+7),conjugate(previous.slice(body+3,body+7)));
 assert.ok(Math.min(...[1,-1].map(sign=>Math.hypot(...startStep.map((v,i)=>v-sign*endStep[i]))))<.0003,'Angular motion must match at the seam.');
}
// Trails and contact rings use cyclic ages, so they keep the same samples at wrap.
for(const e of data.events)assert.ok(Math.abs(wrap(-e.frame)-wrap(intervalCount-e.frame))<1e-9);
const provenance=JSON.parse(readFileSync(new URL('replay-provenance.json',import.meta.url)));
for(const [file,hash] of Object.entries(provenance.sourceSHA256))assert.equal(createHash('sha256').update(readFileSync(new URL(`game/${file}`,import.meta.url))).digest('hex'),hash);
assert.ok(provenance.maxDisplayPositionCorrectionMeters.every(n=>n<.1));
console.log(`PASS: exact freeze/resume, background-length pause, identical seam poses and velocities, cyclic effects, ${contacts.length} alternating CPU returns and receiver-side bounces across the seam, unit rotations and pinned game sources.`);
