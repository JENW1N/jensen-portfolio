import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { runInNewContext } from 'node:vm';
const root=new URL('../../',import.meta.url);
const context={window:{addEventListener(){},dispatchEvent(){}},document:{addEventListener(){}},Event};
runInNewContext(readFileSync(new URL('pongping-replay-data.js',root),'utf8'),context);
runInNewContext(readFileSync(new URL('pongping-replay.js',root),'utf8'),context);
const data=context.window.PongPingReplayData,Clock=context.window.PongPingReplayClock;
const duration=(data.frames.length/data.stride-1+data.tailFrames)/data.fps;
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
for(let i=1;i<contacts.length;i++){
  assert.notEqual(contacts[i].owner,contacts[i-1].owner);
  assert.ok(data.events.some(e=>e.type==='table'&&e.side===contacts[i].owner&&e.frame>contacts[i-1].frame&&e.frame<=contacts[i].frame));
}
assert.ok(data.events.find(e=>e.serve));
assert.equal(data.frames.length%21,0);
for(let i=0;i<data.frames.length;i+=21)for(const body of [0,7,14]){
  const q=data.frames.slice(i+body+3,i+body+7).map(n=>n/data.precision);
  assert.ok(Math.abs(Math.hypot(...q)-1)<.0002);
}
const provenance=JSON.parse(readFileSync(new URL('replay-provenance.json',import.meta.url)));
for(const [file,hash] of Object.entries(provenance.sourceSHA256))assert.equal(createHash('sha256').update(readFileSync(new URL(`game/${file}`,import.meta.url))).digest('hex'),hash);
console.log(`PASS: exact freeze/resume, background-length pause, full loop, ${contacts.length} alternating legal CPU returns, receiver-side bounces, unit rotations and pinned game sources.`);
