/**
 * PONG PING. Boot, the frame, and the glue between physics events and everything that reacts
 * to them: rules, sound, effects, the camera, the interface, and the bots.
 *
 * This is the original main.js as something a page can mount. The game's own functions are as they
 * were, in the order they were; what changed is where they look (the element they are given, not the
 * window), who calls frame() (the page), and the functions under "the page around it" at the end.
 * Here it is played on the page itself: no hall, no menu, only what court.js puts on the paper.
 */
import * as THREE from '../../three/three.module.min.js';
import { TABLE, BALL, FLOOR_Y, PLAYER, SERVE, LEVELS, LEEWAY, SWING, PADDLE, INK_RALLY, clamp } from './consts.js';
import { BallState, stepWorld, predict, countType } from './physics.js';
import { PlayerPaddle } from './player.js';
import { Input } from './input.js';
import { Match } from './rules.js';
import { Bot, solveShot } from './bots.js';
import { AudioEngine } from './audio.js';
import { BallVisual, Impacts, PaddleTrail, INK, RED } from './fx.js';
import { NetCloth } from './netcloth.js';
import { buildCourt } from './court.js';
import { UI } from './ui.js';
import { CSS, HTML } from './dom.js';

/** Who is across the net. ArmBot goes here: pass { opponent } to mountPongPing, or change this line. */
const defaultOpponent = (level) => new Bot(level);

/**
 * el: a positioned element that is the game's whole window. opts:
 *   opponent(level, api)   makes the thing across the net, with Bot's interface (see bots.js)
 *   onLeave(why, result)   Escape, the page's Stop, or 'over' with the match report when the match has ended
 *   ui                     { hint(text), muted(on) }: the parts of the interface that stand in the page
 */
export async function mountPongPing(el, opts = {}) {
const makeOpponent = opts.opponent || defaultOpponent;
const root = el.shadowRoot || el.attachShadow({ mode: 'open' });
root.innerHTML = `<style>${CSS}</style><div class="pp">${HTML}</div>`;
const host = root.querySelector('.pp');
const view = { w: el.clientWidth || 1, h: el.clientHeight || 1 };   // the size of the window it thinks it has
const canvas = root.getElementById('c');
const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true, powerPreference: 'high-performance' });
renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
renderer.outputColorSpace = THREE.SRGBColorSpace;
renderer.toneMapping = THREE.NoToneMapping;
renderer.shadowMap.enabled = true;
renderer.shadowMap.type = THREE.PCFShadowMap;
renderer.setClearColor(0, 0);                                      // the page shows through wherever nothing stands
const scene = new THREE.Scene();
const camera = new THREE.PerspectiveCamera(50, 1, 0.05, 120);

const ZERO = new THREE.Vector3(), UP = new THREE.Vector3(0, 1, 0);
const _a = new THREE.Vector3(), _b = new THREE.Vector3(), _c = new THREE.Vector3(), _n = new THREE.Vector3(), _u = new THREE.Vector3(), _f = new THREE.Vector3();
const _ray = new THREE.Raycaster();
const _evA = [], _evR = [], _evM = [];               // event arrays lent to the simulators, so a search makes no garbage

const G = {
  ball: new BallState(), paddle: new PlayerPaddle(), match: new Match(), bot: null, level: 'novice',
  audio: new AudioEngine(), ui: new UI(root, host, opts.ui), input: null, court: null, ballVis: null, fx: null, cloth: null,
  serveX: 0, events: [], time: 0, running: false, ballLive: false, reachZ: null, touch: false,
  camBase: new THREE.Vector3(0, 1.85, 3.4), lookBase: new THREE.Vector3(0, 0.7, -0.35), look: new THREE.Vector3(0, 0.7, -0.35), fovBase: 48,
  camKick: 0, padVis: [], chargeRing: null, hits: 0, overTimer: -1, lowFpsT: 0, dprDropped: false,
  lastPointT: -10, holdingBall: false, whooshT: 0, hitLog: [], focus: 1, apexCued: false,
  ndc: new THREE.Vector2(0, -0.2), hasPointer: false, serveOffset: 0, ghosts: [], padHist: [], gameTime: 0, targetRing: null,
  approach: 1, tCross: null, lastSwing: null, lastBotServe: null,
  slow: [], profAssist: 0, profServe: 0, profEv: '', botPending: null, floorHits: 0, lastFloorT: -1,
  ink: 0, cinema: 0, mstats: null, serveLock: false, tossCursor: null, spinArrow: null, assistMinDepth: 0,
};
const telem = { pos: [0, PLAYER.yNeutral], fps: 60, speed: 0, score: [0, 0], over: false, draws: 0, tris: 0, rally: 0, hits: 0, state: 'LOADING', ball: [0, 0, 0] };

const isPhone = () => Math.min(view.w, view.h) < 600 || Input.prefersTouch();

// ---------------------------------------------------------------- boot
async function boot() {
  G.court = await buildCourt(scene, { phone: isPhone() });
  G.ballVis = new BallVisual(G.court.ball, scene, camera);
  G.fx = new Impacts(scene);
  G.padTrail = new PaddleTrail(scene, PADDLE.rx);
  G.botTrail = new PaddleTrail(scene, PADDLE.rx);
  G.botTrail2 = new PaddleTrail(scene, PADDLE.rx);               // two arms, two blades, a trail each
  G.botPrev = new THREE.Vector3(); G.botVel = new THREE.Vector3();
  G.cloth = new NetCloth(G.court.net);
  setupPaddleVisuals();
  // where the ball will cross your paddle plane: a faint ring to put the blade on
  // the spin to come on a serve: an arrow from the ball the way the sweep goes, longer the harder the brush
  {
    const g = new THREE.Group();
    const m = new THREE.MeshBasicMaterial({ color: RED, transparent: true, opacity: 0.95, depthTest: false, depthWrite: false });
    const shaft = new THREE.Mesh(new THREE.PlaneGeometry(1, 0.012), m); shaft.position.x = 0.5;
    const hs = new THREE.Shape(); hs.moveTo(0, 0.022); hs.lineTo(0.04, 0); hs.lineTo(0, -0.022); hs.closePath();
    const head = new THREE.Mesh(new THREE.ShapeGeometry(hs), m);
    g.add(shaft); g.add(head); g.renderOrder = 20; g.visible = false;
    g.userData = { shaft, head };
    scene.add(g); G.spinArrow = g;
  }
  // red on a white edge, so that it reads over the page and over the blue table alike
  G.targetRing = new THREE.Mesh(new THREE.RingGeometry(0.0745, 0.0865, 48), new THREE.MeshBasicMaterial({ color: RED, transparent: true, opacity: 0.3, depthWrite: false, side: THREE.DoubleSide }));
  G.targetRing.visible = false; G.targetRing.renderOrder = 3;
  {
    const edge = new THREE.Mesh(new THREE.RingGeometry(0.0705, 0.0905, 48), new THREE.MeshBasicMaterial({ color: 0xffffff, transparent: true, opacity: 0.3, depthWrite: false, side: THREE.DoubleSide }));
    edge.position.z = -0.001; edge.renderOrder = 2; G.targetRing.add(edge); G.targetRing.userData.edge = edge.material;
  }
  scene.add(G.targetRing);
  if (opts.dress) await opts.dress(api);                         // the page adds what it needs before the shaders are warmed
  await prewarm();
  G.input = new Input(canvas, G.paddle, hooks, { root, host, live: () => api.engaged });
  if (Input.prefersTouch()) { G.input.enableTouch(); }
  G.ui.setTouch(G.input.touch);
  G.ui.setScore([0, 0], -1);
  resize();
  placeIdle();
  telem.state = 'MENU';
}

const hooks = {
  // where the cursor is, in normalised device coordinates; projected onto the paddle plane each frame
  pointer(nx, ny) { G.ndc.set(nx, ny); G.hasPointer = true; },
  chargeStart() {
    if (!G.running) return;
    // holding the button when it is your serve tosses and charges in one gesture
    if (G.match.state === 'SERVE_WAIT' && G.match.server === 0) { hooks.toss(); G.tossCursor = G.paddle.cursor.clone(); G.serveLock = false; G.paddle.spinIntent.set(0, 0, 0); }
    if (G.paddle.startCharge()) { G.audio.init(); G.audio.chargeStart(); }
  },
  cancelCharge() {
    if (!G.running || !G.paddle.charging) return;
    G.paddle.charging = false; G.paddle.charge = 0;
    G.audio.chargeEnd(0, true);
  },
  release() {
    if (!G.running || !G.paddle.charging) return;
    const serve = G.match.state === 'TOSS';
    // a release made early waits for the ball (the level says how long); the swing's sound and
    // kick come when the blade actually moves, from update()
    let hold = serve ? 0 : swingHoldFor(G.paddle, G.paddle.peakFor(G.paddle.charge));
    if (serve) {
      // the serve can't be mistimed: a release on the way up waits for the top of the toss, and
      // from the release the blade is locked onto the ball, so it always meets it
      const up = Math.max(0, G.ball.v.y) / 9.81;
      hold = clamp(up / Math.max(0.2, G.focus * (LEVELS[G.level].slow || 1)) - SWING.forwardT / 2, 0, 0.3);
      G.serveLock = true;
    }
    if (!serve && !(G.lastSwing && G.lastSwing.auto && G.lastSwing.t === G.time)) G.lastSwing = { auto: false, tCross: G.tCross, hold, t: G.time, focus: G.focus, approach: G.approach };
    G.paddle.release(serve ? SERVE.power : 1, hold);
  },
  toss() {
    if (!G.running) return;
    const m = G.match;
    if (m.state !== 'SERVE_WAIT' || m.server !== 0) return;
    G.serveX = clamp(G.paddle.pos.x + G.serveOffset, -SERVE.xMax, SERVE.xMax);
    const hand = handPos(_a, G.serveX);
    G.ball.set(hand, _b.set(0, SERVE.tossV, 0));
    m.toss(); G.ballLive = true; G.holdingBall = false;
    G.audio.init(); G.audio.toss();
    G.ui.hint(''); G.ui.tossVisible(false);
  },
  serveNudge(dx) { G.serveOffset = clamp(G.serveOffset + dx, -SERVE.offsetMax, SERVE.offsetMax); },
  restart() { if (G.running || G.match.over) startGame(G.level); },
  mute() { G.audio.init(); G.audio.setMuted(!G.audio.muted); G.ui.muted(G.audio.muted); },
  // Escape hands the page back
  menu() { leave('escape'); },
  touchMode(on) { G.touch = on; G.ui.setTouch(on); },
};

function handPos(out, x) { return out.set(x, TABLE.H + SERVE.handY, SERVE.handZ); }

function setupPaddleVisuals() {
  G.padVis = []; G.bladeG = [];
  for (let i = 0; i < 2; i++) {
    const inst = G.court.paddles[i];
    const pivot = new THREE.Group(), bladeG = new THREE.Group();
    const cy = inst.userData.blade ? inst.userData.blade.centerY : PADDLE.centerY;
    inst.position.set(0, -cy, 0);
    bladeG.add(inst); pivot.add(bladeG);
    scene.add(pivot);
    G.padVis.push(pivot); G.bladeG.push(bladeG);
  }
  // two fading ghosts of the blade, shown during the forward swing
  for (let k = 0; k < 2; k++) {
    const gm = new THREE.Mesh(new THREE.CircleGeometry(0.076, 28), new THREE.MeshBasicMaterial({ color: RED, transparent: true, opacity: 0.22 - k * 0.1, depthWrite: false, side: THREE.DoubleSide }));
    gm.matrixAutoUpdate = false; gm.visible = false; gm.renderOrder = 3;
    scene.add(gm); G.ghosts.push(gm);
  }
  for (let k = 0; k < 3; k++) G.padHist.push(new THREE.Matrix4());
  // an arc around the blade that fills as the swing winds up, vertex-coloured so it costs one draw
  const ringGeo = new THREE.RingGeometry(0.108, 0.122, 64, 1);
  ringGeo.setAttribute('color', new THREE.BufferAttribute(new Float32Array(ringGeo.attributes.position.count * 4), 4));
  G.chargeRing = new THREE.Mesh(ringGeo, new THREE.MeshBasicMaterial({ vertexColors: true, transparent: true, opacity: 1, depthWrite: false, depthTest: false, side: THREE.DoubleSide }));
  G.chargeRing.renderOrder = 12; G.chargeRing.visible = false;
  G.padVis[0].add(G.chargeRing);
}

function placeIdle() {
  G.paddle.pos.set(0, PLAYER.yNeutral, PLAYER.z0); G.paddle.posPrev.copy(G.paddle.pos);
  G.ball.set(_a.set(0.2, TABLE.H + 0.12, -SERVE.handZ), ZERO);
  G.ballLive = false; G.holdingBall = true;
}

function startGame(level) {
  G.level = level;
  G.audio.init();
  G.audio.musicReset();
  G.ink = 0; G.cinema = 0;
  G.mstats = { perfect: 0, topSpeed: 0, topSpin: 0 };
  G.ui.result(null); G.ui.show(true);
  G.match.startGame(1);
  if (G.bot && G.bot.dispose) G.bot.dispose();
  G.bot = makeOpponent(level, api);                              // <- the opponent
  G.padVis[1].visible = !G.bot.joints;                           // arms carry their own blades: no floating paddle
  G.paddle.assist = LEVELS[level].assist; G.paddle.wrist = LEVELS[level].wrist;
  G.running = true; over = false; G.hits = 0; G.overTimer = -1; G.reachZ = null; G.serveX = 0; G.serveOffset = 0;
  host.classList.add('playing');
  G.ui.setScore([0, 0], G.match.server);
  G.ui.gamePoint(-1); G.ui.rally(0);
  onNewServe();
  telem.state = 'PLAY';
}

function onNewServe() {
  const m = G.match;
  G.ballLive = false; G.holdingBall = true; G.reachZ = null; G.floorHits = 0;
  G.ui.setScore(m.score, m.server);
  G.ui.gamePoint(m.gamePoint());
  if (m.server === 0) {
    G.serveX = clamp(G.serveX, -SERVE.xMax, SERVE.xMax);
    G.ui.hint(G.input.hand ? 'Your serve. Hold Space to toss, let go to hit. Arrows add spin.' : G.input.touch ? 'Your serve. Hold Toss, lift to hit. Drag for spin.' : 'Your serve. Hold click to toss, let go to hit. Move the mouse for spin.');
    G.serveLock = false; G.tossCursor = null; G.paddle.spinIntent.set(0, 0, 0);
    G.ui.tossVisible(true);
   
  } else {
    G.ui.hint(''); G.ui.tossVisible(false);
  }
}

// ---------------------------------------------------------------- the frame
let over = false, prevT = null, fpsAcc = 0, fpsN = 0, fpsShow = 60;
function frame(tMs) {
  const now = tMs / 1000;
  const realDt = prevT === null ? 1 / 60 : clamp(now - prevT, 0, 0.25);      // the page keeps the clock, and it may restart
  prevT = now;
  fpsAcc += realDt; fpsN++;
  if (fpsAcc >= 0.5) { fpsShow = Math.round(fpsN / fpsAcc); fpsAcc = 0; fpsN = 0; adaptQuality(); }
  const dt = Math.min(realDt, 1 / 30);
  G.time += dt;
  const tA = performance.now();
  if (G.running) update(dt, now, realDt); else idle(dt, now);
  if (over) finish();
  updateCamera(dt);
  const eye = api.onFrame ? api.onFrame(dt, now) || camera : camera;   // the page may look from somewhere else on the way in and out
  const tB = performance.now();
  renderer.render(scene, eye);
  const tC = performance.now();
  // slow frames are kept with what ran in them, so a stutter can be read off the telemetry
  if (tC - tA > 11) { G.slow.push({ t: +now.toFixed(2), up: +(tB - tA).toFixed(1), rd: +(tC - tB).toFixed(1), as: +G.profAssist.toFixed(1), sv: +G.profServe.toFixed(1), ev: G.profEv }); if (G.slow.length > 30) G.slow.shift(); }
  G.profAssist = 0; G.profServe = 0; G.profEv = '';
  telemetry();
}

/**
 * Every material compiled and every texture uploaded behind the loading screen, including the
 * things that only appear in play, so the first point does not stutter on first use.
 */
async function prewarm() {
  const shown = [];
  scene.traverse((o) => { if ((o.isMesh || o.isPoints || o.isLine) && !o.visible) { o.visible = true; shown.push(o); } });
  scene.traverse((o) => {
    const ms = o.material ? (Array.isArray(o.material) ? o.material : [o.material]) : [];
    for (const m of ms) for (const k of ['map', 'emissiveMap', 'alphaMap', 'gradientMap']) if (m[k] && m[k].isTexture) renderer.initTexture(m[k]);
  });
  try { if (renderer.compileAsync) await renderer.compileAsync(scene, camera); else renderer.compile(scene, camera); } catch (err) { console.warn('prewarm', err); }
  renderer.render(scene, camera);
  for (const o of shown) o.visible = false;
}

function idle(dt, now) {
  if (G.hasPointer && !G.input.touch) projectPointer();
  G.paddle.update(dt);
  updatePaddleVisual(0, G.paddle.pos, G.paddle.normal, -1, G.paddle.flip);
  G.padTrail.update(G.paddle.pos, G.paddle.normal, G.paddle.vel, now, camera, dt);
  if (G.bot) updatePaddleVisual(1, G.bot.visualPos(_a), G.bot.normal, 1, G.bot.flip);
  else updatePaddleVisual(1, _a.set(0.2, TABLE.H + 0.24, -PLAYER.z0), _n.set(0, 0, 1), 1, 0);
  G.ballVis.update(dt, G.ball, now, true, TABLE.H);
  G.fx.update(dt);
  G.cloth.update(dt);
  G.ink *= Math.exp(-6 * dt); G.cinema *= Math.exp(-4 * dt);
  G.audio.update(dt, { rally: 0, tension: false, live: false, running: false });
}

function update(dt, now, realDt) {
  const { ball, paddle, match, bot } = G;
  G.input.update(dt);
  if (G.hasPointer && !G.input.touch) projectPointer();
  // the player serves: the ball waits in the hand, beside the paddle
  if (match.state === 'SERVE_WAIT' && match.server === 0) {
    G.serveX = clamp(paddle.pos.x + G.serveOffset, -SERVE.xMax, SERVE.xMax);
    ball.set(handPos(_a, G.serveX), ZERO);
  }
  // paddles
  paddle.reachZ = G.reachZ;
  if (paddle.charging) G.audio.chargeLevel(paddle.charge);
  const serving = match.state === 'TOSS' && match.server === 0;
  if (serving && G.ballLive) {
    // the sweep: where the cursor has gone since the toss is the spin asked for, up for topspin,
    // down for backspin, sideways for sidespin
    if (G.tossCursor && (paddle.charging || paddle.pending)) {
      paddle.spinIntent.set(paddle.cursor.x - G.tossCursor.x, paddle.cursor.y - G.tossCursor.y, 0).multiplyScalar(SERVE.spinSweep);
      if (paddle.spinIntent.length() > SERVE.spinBrushMax) paddle.spinIntent.setLength(SERVE.spinBrushMax);
    }
    // the blade is drawn to the tossed ball, and once released it is locked onto it
    const dx = ball.p.x - paddle.target.x, dy = ball.p.y - paddle.target.y;
    if (G.serveLock) paddle.nudgeMagnet(dx, dy);
    else if (Math.abs(dx) < 0.3 && Math.abs(dy) < 0.34) paddle.nudgeMagnet(dx * 0.75, dy * 0.75);
    if (!G.apexCued && ball.v.y < 0.35) { G.apexCued = true; G.audio.tick(); G.ballVis.flash(); }
    // a charge still held as the ball drops back fires itself
    if (paddle.charging && ball.v.y < -0.9) hooks.release();
  } else G.apexCued = false;
  updateSpinArrow(serving && G.ballLive && (paddle.charging || paddle.pending));
  // leeway: where the ball will cross the blade's plane, how soon, and what the level makes of it
  const L = LEVELS[G.level];
  let mx = 0, my = 0, approachT = 1;
  const meetZ = paddle.meetZ();
  const incoming = G.ballLive && match.state === 'IN_PLAY' && match.lastHitter === 1 && ball.v.z > 0.5 && ball.p.z < meetZ;
  G.tCross = null;
  if (incoming && (L.magnet > 0 || L.approachSlow > 0 || L.autoSwing)) {
    const zp = meetZ - BALL.R;                                 // where the ball will be met, not where the blade rests
    const r = predict(ball, { maxT: 0.7, h: 1 / 300, ev: _evM, until: (b, t, ev) => b.p.z >= zp || ev.some((x) => x.type === 'floor' || x.type === 'netin') });
    if (r.stop && r.state.p.z >= zp - 0.02) {
      const tb = r.t;
      G.tCross = tb;
      if (L.approachSlow > 0 && tb < LEEWAY.approachT) approachT = 1 - L.approachSlow * (1 - tb / LEEWAY.approachT);
      if (L.magnet > 0 && tb < LEEWAY.magnetT) {
        const dx = r.state.p.x - paddle.target.x, dy = r.state.p.y - paddle.target.y, d = Math.hypot(dx, dy);
        if (d < L.magnetR) {
          const f = L.magnet * (1 - tb / LEEWAY.magnetT);
          mx = dx * f; my = dy * f;
          const m = Math.hypot(mx, my);
          if (m > L.magnetMax) { mx *= L.magnetMax / m; my *= L.magnetMax / m; }
        }
      }
      // a charge held as the ball arrives: the wrist snaps on its own, just in time to peak on it
      if (L.autoSwing && paddle.charging && !serving) {
        const tr = timeToPeakReal(paddle, paddle.peakFor(paddle.charge));
        if (tr !== null && tr <= SWING.forwardT * 0.5 + 0.006) { G.lastSwing = { auto: true, tCross: tb, tReal: tr, t: G.time, focus: G.focus, approach: G.approach }; hooks.release(); }
      }
    }
  }
  paddle.magnet.x += (mx - paddle.magnet.x) * (1 - Math.exp(-16 * dt));
  paddle.magnet.y += (my - paddle.magnet.y) * (1 - Math.exp(-16 * dt));
  paddle.update(realDt > 0.05 ? realDt : dt, G.ballLive && (match.lastHitter === 1 || match.state === 'TOSS') ? ball : null, serving);
  if (paddle.takeSwingStart()) { const p = paddle.swingPower; G.audio.chargeEnd(p); G.camKick += 1.5 * p; }
  // winding up slows the world: focus. The paddle keeps real time, everything else dilates. The
  // last moments before contact slow as well, by what the level allows.
  const focusT = paddle.charging ? 1 - 0.32 * paddle.charge : 1;
  G.focus += (focusT - G.focus) * (1 - Math.exp(-14 * dt));
  G.approach += (approachT - G.approach) * (1 - Math.exp(-12 * dt));
  const gdt = dt * G.focus * G.approach * (L.slow || 1) * (G.timeScale || 1);
  G.gameTime += gdt;
  const gnow = G.gameTime;
  if (G.botPending) { const pe = G.botPending; G.botPending = null; bot.onBallEvent(pe, ball, match, gnow); }
  bot.update(gdt, ball, match, gnow, paddle.pos.x, G.events);
  if (match.state === 'TOSS' && match.server === 1) G.ballLive = true;
  // physics
  if (G.ballLive) {
    stepWorld(ball, [paddle], gdt, G.events, Math.random);
    if (ball.netHold) G.cloth.press(ball.p.x, ball.p.y, ball.netHold, Math.abs(ball.p.z));
    const out = match.checkOut(ball);
    if (out) handleOutcome(out, gnow);
    const dead = (ball.p.y - BALL.R < FLOOR_Y + 0.01 && ball.v.length() < 0.5) || (G.floorHits >= 4 && match.state !== 'IN_PLAY') || Math.abs(ball.p.x) > 7 || Math.abs(ball.p.z) > 8 || ball.p.y < -1;
    if (dead) {
      if (match.state === 'IN_PLAY') { const o = match.onEvent({ type: 'gone' }, gnow); if (o) handleOutcome(o, gnow); }
      if (match.state === 'TOSS') { match.tossFailed(); G.serveLock = false; G.tossCursor = null; G.paddle.spinIntent.set(0, 0, 0); onNewServe(); }
      G.ballLive = false;
    }
  }
  for (const e of G.events) handleEvent(e, gnow);
  G.events.length = 0;
  updateTargetRing();
  const tr = match.update(gdt);
  if (tr === 'serve') onNewServe();
  if (G.overTimer >= 0) { G.overTimer -= dt; if (G.overTimer < 0) over = true; }
  // whoosh on a fast swing
  if (paddle.swingT >= 0 && paddle.swingT < 0.02 && G.whooshT < now - 0.2) { G.whooshT = now; }
  // visuals: the player sees the red side of their own blade; the wrist cocks while charging
  updatePaddleVisual(0, paddle.pos, paddle.normal, -1, paddle.flip, paddle.cock(), paddle.charge >= 0.999 && paddle.charging);
  G.padTrail.update(paddle.pos, paddle.normal, paddle.vel, now, camera, dt);
  updatePaddleVisual(1, bot.visualPos(_a), bot.normal, 1, bot.flip);
  G.botVel.copy(_a).sub(G.botPrev).divideScalar(Math.max(dt, 1e-4)); G.botPrev.copy(_a);
  if (bot.blades) { const [L, R] = bot.blades; G.botTrail.update(L.pos, L.normal, L.vel, now, camera, dt); G.botTrail2.update(R.pos, R.normal, R.vel, now, camera, dt); }
  else G.botTrail.update(_a, bot.normal, G.botVel, now, camera, dt);
  updateGhosts(paddle);
  const ch = paddle.charging ? paddle.charge : 0;
  updateChargeRing(ch, paddle.charging);
  const showBall = G.ballLive || G.holdingBall || match.state === 'SERVE_WAIT';
  G.ballVis.update(gdt, ball, now, showBall, TABLE.H);
  G.fx.update(dt * (G.timeScale || 1));
  G.cloth.update(gdt);
  // past a dozen shots, and at match point, the music and the room's sound change; the picture stays as it is
  const inkT = match.state === 'IN_PLAY' && match.rally >= INK_RALLY ? 1 : 0;
  G.ink += (inkT - G.ink) * (1 - Math.exp(-(inkT > G.ink ? 1.5 : 8) * dt));
  const mp = match.gamePoint() >= 0 && (match.state === 'SERVE_WAIT' || match.state === 'TOSS' || match.state === 'IN_PLAY');
  G.cinema += ((mp ? 1 : 0) - G.cinema) * (1 - Math.exp(-(mp ? 1.3 : 3.5) * dt));
  G.ui.rally(match.rally);
  const tension = match.gamePoint() >= 0 && match.state !== 'POINT_OVER' && match.state !== 'GAME_OVER';
  G.audio.update(dt, { rally: match.rally, tension, live: G.ballLive, running: true, ink: G.ink, cinema: G.cinema });
}

/**
 * How long a release made now should wait so the swing peaks on the ball: the ball's time to the
 * plane where the blade will be fastest, in real seconds under the slow-downs still to come,
 * less the time the swing takes to reach its peak. Zero when no ball is coming or it is late.
 */
function timeToPeakReal(paddle, Vp) {
  const L = LEVELS[G.level];
  const { ball, match } = G;
  if (!G.ballLive || match.state !== 'IN_PLAY' || match.lastHitter !== 1 || ball.v.z <= 0.5) return null;
  const zPeak = paddle.pos.z - Vp * SWING.forwardT / Math.PI - BALL.R;
  if (ball.p.z >= zPeak) return null;
  const r = predict(ball, { maxT: 0.9, h: 1 / 300, until: (b, t, ev) => b.p.z >= zPeak || ev.some((x) => x.type === 'floor' || x.type === 'netin') });
  if (!r.stop || r.state.p.z < zPeak - 0.02) return null;
  const slow = L.slow || 1, n = 8, tg = r.t;
  let real = 0;
  for (let i = 0; i < n; i++) {
    const tb = tg * (1 - (i + 0.5) / n);
    const ap = L.approachSlow > 0 ? 1 - L.approachSlow * (1 - Math.min(1, tb / LEEWAY.approachT)) : 1;
    const fo = 1 + (G.focus - 1) * Math.exp(-14 * real);
    real += (tg / n) / (slow * ap * fo);
  }
  return real;
}
function swingHoldFor(paddle, Vp) {
  const maxHold = LEVELS[G.level].swingHold || 0;
  if (maxHold <= 0) return 0;
  const real = timeToPeakReal(paddle, Vp);
  return real === null ? 0 : clamp(real - SWING.forwardT / 2 - 0.02, 0, maxHold);   // trials read a 20 ms late bias
}

function updateTargetRing() {
  const ring = G.targetRing, { ball, paddle, match } = G;
  const meetZ = paddle.meetZ();
  const want = G.running && LEVELS[G.level].aim && G.ballLive && match.state === 'IN_PLAY' && match.lastHitter === 1 && ball.v.z > 0.5 && ball.p.z < meetZ - 0.05;
  if (!want) { ring.visible = false; return; }
  const zp = meetZ - BALL.R;                                     // the plane the ball will be met on
  const r = predict(ball, { maxT: 2, until: (b, t, ev) => b.p.z >= zp - 0.01 || ev.some((x) => x.type === 'floor' || x.type === 'netin' || (x.type === 'table' && x.side === 0 && ev.filter((y) => y.type === 'table' && y.side === 0).length >= 2)) });
  if (!r.stop || r.state.p.z < zp - 0.03) { ring.visible = false; return; }
  ring.visible = true;
  ring.position.set(r.state.p.x, r.state.p.y, zp);
  const near = clamp((ball.p.z + 0.4) / 2.0, 0, 1);            // fades in as the ball crosses the net
  ring.material.opacity = 0.25 + 0.65 * near; ring.userData.edge.opacity = 0.1 + 0.6 * near;
  const s = 1 + 0.6 * (1 - near);
  ring.scale.set(s, s, 1);
}

function computeReach() {
  // the apex of the ball's flight after its bounce on our side, read off the flight as it is
  // simulated: no samples are kept
  let bounced = false, apexY = -1, apexZ = null, passed = false;
  const r = predict(G.ball, { maxT: 2.5, ev: _evR, until: (b, t, ev) => {
    if (!bounced) { for (let i = 0; i < ev.length; i++) if (ev[i].type === 'table' && ev[i].side === 0) { bounced = true; break; } return b.p.z > 2.3 || ev.some((x) => x.type === 'netin' || x.type === 'floor'); }
    if (b.p.z >= PLAYER.z0) { passed = true; return true; }
    if (b.p.y > apexY) { apexY = b.p.y; apexZ = b.p.z; }
    return countType(ev, 'table') >= 2 || ev.some((x) => x.type === 'floor' || x.type === 'netin');
  } });
  G.reachZ = bounced && !passed && apexZ !== null ? clamp(apexZ, PLAYER.reachMin, PLAYER.z0) : null;
}

/**
 * After the player's contact: if the ball would miss by a little, bend it into a legal shot.
 * Every trial is judged by the live integrator, so what the assist promises the table delivers.
 * A shot's fate moves one way as its elevation rises (own side or net, then too close to the
 * net, then inside, then long), so the elevation that lands it is found by bisection; the pace
 * and the spin are only changed when no elevation works. Whole search: a few dozen simulations.
 */
function applyAssist(isServe) { const t0 = performance.now(); const r = applyAssistInner(isServe); G.profAssist += performance.now() - t0; return r; }
function applyAssistInner(isServe) {
  const cfg = LEVELS[G.level];
  const b = G.ball;
  const halfL = TABLE.halfL, halfW = TABLE.halfW;
  let wideSeen = false;
  // where a shot ends, as a sign: below zero it needs more height (net, own side, too close to
  // the net), above zero less (long, wide, the edge), zero when it lands well inside the lines
  const judge = (state) => {
    // a serve is judged at the live step with wider margins: it is slow, it bounces twice, and
    // a millimetre at the first bounce is a centimetre at the net
    const r = predict(state, { h: isServe ? 1 / 600 : 1 / 360, maxT: isServe ? 2.2 : 1.8, ev: _evA, until: (bb, t, ev) => countType(ev, 'table') >= (isServe ? 2 : 1) || ev.some((x) => x.type === 'netin' || x.type === 'floor' || x.type === 'ceiling' || x.type === 'post') });
    const ev = r.events;
    if (ev.some((x) => x.type === 'netin' || x.type === 'post' || x.type === 'netclip' || (x.type === 'nearmiss' && x.clearance < (isServe ? 0.025 : 0.012)))) return -1;
    const tables = ev.filter((x) => x.type === 'table');
    if (tables.length < 1) return r.state.p.z > 0 ? -1 : 1;    // never got past the net: more height; over everything: less
    let land;
    if (isServe) {
      const first = tables[0];
      if (first.side !== 0) return 1;                          // no bounce on the server's side: too far
      if (first.z >= halfL - 0.15) return -1;                  // down almost on the end line: too steep
      if (first.z <= 0.35) return 1;                           // bounced up against the net: too far
      if (tables.length < 2) return 1;                         // over the far end after the bounce
      land = tables[1];
      if (land.side !== 1) return -1;                          // twice on the server's side: too slow
    } else {
      land = tables[0];
      if (land.side !== 1) return -1;                          // own side
    }
    const mz = isServe ? (G.assistMinDepth || 0.2) : 0.12, mx = isServe ? 0.1 : 0.06, me = isServe ? 0.2 : 0.14;
    if (land.z > -mz) return -1;                               // too close to the net
    if (Math.abs(land.x) > halfW - mx) { wideSeen = true; return 1; }
    if (land.z < -halfL + me || land.edge) return 1;
    return 0;
  };
  let o0 = judge(b);
  if (o0 === 0) return 'clean';
  const speed = b.v.length();
  if (speed < 0.8) return 'none';
  const hl = Math.hypot(b.v.x, b.v.z);
  if (hl < 0.3) return 'none';
  // a ball brushed almost straight up is not short for want of height: the search starts from
  // a lob and works down from there
  const th0 = Math.min(Math.atan2(b.v.y, hl), 0.75);
  // a slow ball carries no skill premium: below 7 m/s the lower levels may bend it further, and
  // push it a little harder, so a block met low becomes a lob instead of a pop-up
  const slow = !isServe && speed < 7 && cfg.assistAngle >= 0.15;
  const A = isServe ? SERVE.assist : { angle: cfg.assistAngle, pace: cfg.assistPace, spin: cfg.assistSpin, yaw: cfg.assistYaw };
  const maxA = slow ? Math.max(A.angle, 0.55) : A.angle;
  // a dead block cannot reach the net from behind the end line under about 4.5 m/s, so the
  // lower levels may push a slow ball up to lob pace: the boost is a ceiling on the factor
  const boost = slow ? Math.max(1.45, Math.min(cfg.assistBoost || 1.45, 5.6 / speed)) : 1;
  // a slow ball met with the face down may be lifted to a lob whatever its angle as hit, and a
  // ball popped up may be brought down to a drive: the window is relative to the shot as hit,
  // these two are the absolute ends the lower levels may always reach
  const hiMax = slow ? Math.max(th0 + maxA, 0.62) : th0 + maxA;
  const loMin = !isServe && cfg.assistAngle >= 0.15 ? Math.min(th0 - maxA, 0.04) : isServe ? Math.min(th0 - maxA, -0.15) : th0 - maxA;
  const spinMax = A.spin || 0, paceMin = A.pace || 0.95, paceMax = slow ? boost : (isServe ? 1.25 : 1);
  const topspinSign = b.v.z < 0 ? -1 : 1;                    // topspin for a ball travelling -z is negative x
  let ux = b.v.x / hl, uz = b.v.z / hl;
  const trial = new BallState();
  let budget = 100, wScale = 1;
  const at = (th, s, dw) => {
    budget--;
    trial.copy(b);
    trial.v.set(s * Math.cos(th) * ux, s * Math.sin(th), s * Math.cos(th) * uz);
    trial.w.multiplyScalar(wScale);
    trial.w.x += topspinSign * dw;
    return judge(trial);
  };
  // one pace and spin: 0 when an elevation lands it (trial holds the shot), -1 when even the
  // highest elevation is short of the net (the ball needs pace), +1 when nothing lands it
  const solve = (s, dw) => {
    const oc = s === speed && dw === 0 ? o0 : at(th0, s, dw);
    if (oc === 0) return 0;
    let lo, hi;
    if (oc < 0) {
      lo = th0; hi = hiMax;
      const o = at(hi, s, dw);
      if (o === 0) return 0;
      if (o < 0) return -1;
    } else {
      hi = th0; lo = loMin;
      const o = at(lo, s, dw);
      if (o === 0) return 0;
      if (o > 0) return 1;
    }
    while (hi - lo > 0.004 && budget > 0) {
      const mid = (lo + hi) / 2, o = at(mid, s, dw);
      if (o === 0) return 0;
      if (o < 0) lo = mid; else hi = mid;
    }
    return 1;                                                  // the window is thinner than the search: too fast
  };
  const commit = () => { b.v.copy(trial.v); b.w.copy(trial.w); return 'assisted'; };
  // wide as hit: turn toward the far centre first, by the least that brings the landing in
  // (or by all the level allows), then search pace, spin and height from that direction
  if (wideSeen && (A.yaw || 0) > 0) {
    const ux0 = ux, uz0 = uz;
    const cur = Math.atan2(ux0, uz0), want = Math.atan2(-b.p.x, -1.0 - b.p.z);
    let delta = want - cur;
    while (delta > Math.PI) delta -= 2 * Math.PI;
    while (delta < -Math.PI) delta += 2 * Math.PI;
    const sgn = Math.sign(delta), lim = Math.min(Math.abs(delta), A.yaw);
    for (const step of [0.04, 0.08, 0.12, 0.16, 0.2]) {
      if (step > lim + 0.02 || budget <= 0) break;
      const ya = sgn * Math.min(step, lim), c = Math.cos(ya), sn = Math.sin(ya);
      ux = ux0 * c + uz0 * sn; uz = uz0 * c - ux0 * sn;
      wideSeen = false;
      o0 = at(th0, speed, 0);
      if (o0 === 0) return commit();
      if (!wideSeen) break;
    }
  }
  // the search proper: pace as hit, then spin, then pace, then a coarse sweep of the height
  const run = () => {
    const r = solve(speed, 0);
    if (r === 0) return commit();
    if (r > 0) {
      // too fast: topspin first, then pace comes off (with topspin, then without): the fastest
      // pace that lands, by bisection between the level's floor and the shot as hit
      // topspin is only added to a ball that has none or some already: a chop stays a chop
      const chopped = b.w.x * topspinSign < -40;
      const ts = chopped ? 0 : Math.min(spinMax, 320);
      const paceDown = (dw) => {
        let lo = paceMin, hi = 1;
        const rl = solve(speed * lo, dw);
        if (rl === 0) return commit();
        if (rl > 0) return null;                                 // even the floor is too fast
        while (hi - lo > 0.05 && budget > 0) {
          const mid = (lo + hi) / 2, rm = solve(speed * mid, dw);
          if (rm === 0) return commit();
          if (rm > 0) hi = mid; else lo = mid;
        }
        return null;
      };
      // a serve takes pace off before it takes spin on: what was brushed on it stays its character
      if (isServe && paceMin < 1 - 1e-6) { const p0 = paceDown(0); if (p0) return p0; }
      if (ts > 0 && solve(speed, ts) === 0) return commit();
      if (!chopped && spinMax >= 400 - 1e-6 && budget > 0 && solve(speed, 400) === 0) return commit();
      if (paceMin < 1 - 1e-6) {
        if (ts > 0 && budget > 0) { const p = paceDown(ts); if (p) return p; }
        if (budget > 0) { const p = paceDown(0); if (p) return p; }
      }
    } else {
      for (const sf0 of [1.12, 1.25, 1.45, 1.7, 2.0, 2.4]) {
        if (budget <= 0) break;
        const sf = Math.min(sf0, paceMax);                     // the last rung is the boost ceiling itself
        const rr = solve(speed * sf, 0);
        if (rr === 0) return commit();
        if (rr > 0 || sf0 >= paceMax) break;
      }
    }
    // the fate is not always so tidy (a serve's two bounces): a coarse sweep with what is left
    for (let d = 0.05; d <= maxA + 1e-6 && budget > 0; d += 0.05) {
      if (th0 + d <= hiMax && at(th0 + d, speed, 0) === 0) return commit();
      if (budget > 0 && at(th0 - d, speed, 0) === 0) return commit();
    }
    return 'none';
  };
  let res = run();
  // a wide landing seen anywhere in that search: turn toward the far centre and search again
  if (res === 'none' && wideSeen && (A.yaw || 0) > 0) {
    const ux0 = ux, uz0 = uz;
    const cur = Math.atan2(ux0, uz0), want = Math.atan2(-b.p.x, -1.0 - b.p.z);
    let delta = want - cur;
    while (delta > Math.PI) delta -= 2 * Math.PI;
    while (delta < -Math.PI) delta += 2 * Math.PI;
    const sgn = Math.sign(delta), lim = Math.min(Math.abs(delta), A.yaw);
    for (const frac of [0.5, 1]) {
      const ya = sgn * lim * frac, c = Math.cos(ya), sn = Math.sin(ya);
      ux = ux0 * c + uz0 * sn; uz = uz0 * c - ux0 * sn;
      budget = frac < 1 ? 40 : 30; wideSeen = false;             // the whole assist stays under ~170 simulations
      o0 = at(th0, speed, 0);
      if (o0 === 0) return commit();
      res = run();
      if (res === 'assisted') return res;
    }
  }
  // spin so heavy nothing lands it: keep the stroke, take some of the spin off, look again
  if (res === 'none' && b.w.lengthSq() > 250 * 250) {
    for (const ws of [0.5, 0.25]) {
      wScale = ws; budget = 40; wideSeen = false;
      o0 = at(th0, speed, 0);
      if (o0 === 0) return commit();
      res = run();
      if (res === 'assisted') return res;
    }
  }
  return res;
}

/** The same ball seen from the other end: z and the spin components in the table's plane flip. */
function mirrorZ(b) { b.p.z = -b.p.z; b.pPrev.z = -b.pPrev.z; b.v.z = -b.v.z; b.w.x = -b.w.x; b.w.y = -b.w.y; }

function handleEvent(e, now) {
  const { match, paddle, bot, audio, fx, ballVis, cloth } = G;
  G.profEv += e.type[0] + (e.owner !== undefined ? e.owner : '');
  if (e.type === 'paddle' && e.owner === 1 && e.serve) G.profServe += bot.lastSolveMs || 0;
  switch (e.type) {
    case 'paddle': {
      const isPlayer = e.owner === 0;
      const res = match.onEvent(e, now);
      if (res && (res.serve !== undefined || res.legal !== undefined)) audio.musicHit(e.owner, match.rally, G.cinema > 0.5);
      const timing = isPlayer ? paddle.timing() : { kind: e.quality || 'GOOD' };
      const wasPending = isPlayer && paddle.pending;
      if (wasPending) paddle.cancelSwing();
      // the opponent's serve gets the same two-bounce assist a player's serve gets, seen in the
      // mirror: a bot never faults a serve, whatever the toss gave it
      if (!isPlayer && e.serve && match.state === 'IN_PLAY') { mirrorZ(G.ball); G.assistMinDepth = SERVE.botMinDepth; G.lastBotServe = applyAssist(true); G.assistMinDepth = 0; mirrorZ(G.ball); }
      let q = e.edge ? 'EDGE' : e.slip ? 'THIN' : timing.kind;
      if (isPlayer && e.edge) { G.hitLog.push({ q: 'EDGE', a: '-', serve: !!(res && res.serve !== undefined), speed: +G.ball.v.length().toFixed(1), rho: +e.rho.toFixed(2) }); if (G.hitLog.length > 40) G.hitLog.shift(); }
      if (isPlayer && !e.edge && match.state === 'IN_PLAY') {
        const before = G.ball.v.length(), spin0 = Math.round(G.ball.w.x), wy0 = Math.round(G.ball.w.y);
        if (res && res.serve !== undefined) {
          // a brushed toss can be dragged along the face into a drive: a serve keeps its spin,
          // within reason, but never its pace
          const sp = G.ball.v.length(); if (sp > SERVE.maxSpeed) G.ball.v.multiplyScalar(SERVE.maxSpeed / sp);
          const wl = G.ball.w.length(); if (wl > SERVE.maxSpin) G.ball.w.multiplyScalar(SERVE.maxSpin / wl);
          // nor is it lifted: a brush drags the ball up the face, the launch stays a serve's
          const v = G.ball.v, hzl = Math.hypot(v.x, v.z), elv = Math.atan2(v.y, hzl);
          if (elv > SERVE.maxEl && hzl > 0.1) { const s2 = v.length(); v.y = s2 * Math.sin(SERVE.maxEl); const f = s2 * Math.cos(SERVE.maxEl) / hzl; v.x *= f; v.z *= f; }
        }
        const a = applyAssist(!!(res && res.serve !== undefined));
        if (a === 'assisted' && q === 'PERFECT') q = 'GOOD';
        computeReachLater();
        const v = G.ball.v;
        const sw = G.lastSwing && G.time - G.lastSwing.t < 1.5 ? G.lastSwing : null;
        G.hitLog.push({ q, a, serve: !!(res && res.serve !== undefined), before: +before.toFixed(1), speed: +v.length().toFixed(1), el: +Math.atan2(v.y, Math.hypot(v.x, v.z)).toFixed(3), spin: Math.round(G.ball.w.x), wy: Math.round(G.ball.w.y), wz: Math.round(G.ball.w.z), spin0, wy0, z: +G.ball.p.z.toFixed(2), y: +G.ball.p.y.toFixed(2), pad: +e.padSpeed.toFixed(1),
          swingT: +paddle.swingT.toFixed(3), phase: +timing.phase.toFixed(2), pend: wasPending, sinceSwing: sw ? +(G.time - sw.t).toFixed(3) : null, auto: sw ? sw.auto : null, hold: sw ? +(sw.hold || 0).toFixed(3) : null, tReal: sw ? +(sw.tReal || 0).toFixed(3) : null });
        if (G.hitLog.length > 40) G.hitLog.shift();
        if (G.mstats) {
          if (q === 'PERFECT') G.mstats.perfect++;
          G.mstats.topSpeed = Math.max(G.mstats.topSpeed, v.length());
          G.mstats.topSpin = Math.max(G.mstats.topSpin, G.ball.w.length());
        }
      }
      audio.paddle(e.speedIn + e.padSpeed * 0.5, { quality: q, edge: e.edge, slip: e.slip, brush: e.brush });
      fx.impact(e.point, e.normal, q, e.speedOut);
      ballVis.impact(e.normal, clamp(e.speedIn / 30, 0.1, 0.4));
      if (e.speedOut > 17) { G.camKick += 1.2; }
      if (isPlayer) { G.hits++; G.reachZ = null; }
      bot.onBallEvent(e, G.ball, match, now);
      if (res) handleOutcome(res, now);
      break;
    }
    case 'table': {
      audio.table(e.speed, e);
      fx.impact(_a.set(e.x, TABLE.H, e.z), UP, e.edge ? 'EDGE' : 'BOUNCE', e.speed);
      ballVis.impact(UP, clamp(e.speed / 20, 0.08, 0.3));

      const res = match.onEvent(e, now);
      G.botPending = e;                                   // the bot re-plans next frame, not in the bounce frame
      if (e.side === 0 && match.state === 'IN_PLAY' && match.lastHitter === 1) computeReachLater();
      if (res) handleOutcome(res, now);
      break;
    }
    case 'netclip': {
      audio.net('clip', e.speed);
      cloth.impulse(e.x, e.y, e.dir, 0.035 + 0.04 * e.depth, 0.2);
      fx.impact(_a.set(e.x, e.y, 0), _n.set(0, 0, -e.dir), 'NET', 6);

      const res = match.onEvent(e, now);
      bot.onBallEvent(e, G.ball, match, now);
      if (res) handleOutcome(res, now);
      break;
    }
    case 'netin': {
      audio.net('in', e.speed);
      cloth.impulse(e.x, e.y, e.dir, 0.05 + 0.06 * clamp(e.speed / 15, 0, 1), 0.3);
      const res = match.onEvent(e, now);
      if (res) handleOutcome(res, now);
      break;
    }
    case 'nearmiss': audio.net('zip', e.speed); cloth.impulse(e.x, e.y, e.dir, 0.004 + 0.004 * clamp(e.speed / 15, 0, 1), 0.2); break;
    case 'post': { audio.net('post'); const res = match.onEvent(e, now); if (res) handleOutcome(res, now); break; }
    case 'floor': { G.floorHits++; if (G.time - G.lastFloorT > 0.08 && G.floorHits <= 3) { G.lastFloorT = G.time; audio.floor(e.speed); } const res = match.onEvent(e, now); if (res) handleOutcome(res, now); break; }
    case 'ceiling': { const res = match.onEvent(e, now); if (res) handleOutcome(res, now); break; }
    case 'under': audio.table(e.speed * 0.5); break;
    case 'toss': audio.toss(); break;
    default: break;
  }
}
let reachPending = false;
function computeReachLater() { reachPending = true; }

function handleOutcome(res, now) {
  const { match, ui, audio } = G;
  if (res.serve !== undefined) { ui.hint(''); ui.tossVisible(false); G.serveLock = false; G.tossCursor = null; G.paddle.spinIntent.set(0, 0, 0); return; }
  if (res.tossFailed) { onNewServe(); return; }
  if (res.legal !== undefined) {
    return;
  }
  if (res.let) { audio.padOff(0.4); return; }
  if (res.point !== undefined) {
    const win = res.point === 0;
    const gp = match.lastPoint && match.lastPoint.gamePoint >= 0;
    audio.musicPoint(win, match.lastPoint ? match.lastPoint.rally : 0);
    ui.setScore(match.score, res.gameOver ? -1 : match.server);
    ui.pulse(res.point);
    audio.flap(); clearTimeout(G.flapT); G.flapT = setTimeout(() => audio.flapLand(), 560);   // the umpire's card, still heard
    audio.point(win, gp || !!res.gameOver);
    audio.cheer(win ? (gp ? 1 : 0.55) : 0.25);
    G.lastPointT = now; G.reachZ = null;
    ui.gamePoint(-1);
    if (res.gameOver) { audio.gameOver(win); G.overTimer = 2.4; telem.over = true; }
  }
}

/** The end of a game: what the page writes about it. */
function matchReport() {
  const m = G.match;
  return { win: m.winner === 0, score: [m.score[0], m.score[1]], level: G.level, longest: m.longestRally, topSpeed: G.mstats ? G.mstats.topSpeed : 0 };
}

function updateSpinArrow(on) {
  const a = G.spinArrow;
  if (!a) return;
  const b = G.paddle.spinIntent, s = b.length();
  if (!on || s < 0.35) { a.visible = false; return; }
  a.visible = true;
  const len = 0.05 + 0.13 * Math.min(1, s / SERVE.spinBrushMax);
  const { shaft, head } = a.userData;
  shaft.scale.x = len; shaft.position.x = len / 2 + 0.035; head.position.x = len + 0.035;
  a.position.set(G.ball.p.x, G.ball.p.y, G.ball.p.z + 0.03);
  a.rotation.set(0, 0, Math.atan2(b.y, b.x));
}

const _ringInk = new THREE.Color(INK), _ringRed = new THREE.Color(RED), _ringCol = new THREE.Color();
function updateChargeRing(ch, charging) {
  const ring = G.chargeRing;
  ring.visible = charging && ch > 0.02;
  if (!ring.visible) return;
  const geo = ring.geometry, col = geo.attributes.color, n = col.count;
  _ringCol.copy(_ringInk).lerp(_ringRed, ch >= 0.999 ? 1 : 0.7 * ch);
  const pulse = ch >= 0.999 ? 0.6 + 0.4 * Math.abs(Math.sin(G.time * 18)) : 1;
  // RingGeometry lays vertices out ring by ring around theta; two rings of 65 vertices each
  const per = n / 2;
  for (let i = 0; i < n; i++) {
    const f = (i % per) / (per - 1);
    const lit = f <= ch ? pulse : 0;
    col.setXYZW(i, _ringCol.r, _ringCol.g, _ringCol.b, lit);
  }
  col.needsUpdate = true;
}

/**
 * faceToward: +1 shows the red face along the normal (the far side), -1 shows it to the player.
 * flip 0..1 turns the blade in the hand for a backhand; the handle leans toward the hand.
 */
function updatePaddleVisual(i, pos, normal, faceToward, flip, cock = 0, tremble = false) {
  const pivot = G.padVis[i];
  pivot.position.copy(pos);
  _n.copy(normal).normalize();
  _f.copy(_n).multiplyScalar(faceToward);
  _b.copy(pos).add(_f);
  pivot.up.set(0, 1, 0);
  pivot.lookAt(_b);
  const side = 1 - 2 * flip;                       // +1 forehand, -1 backhand
  // a ready position: the blade leans back so its top rim shows and the grip comes toward
  // you, foreshortened; the handle leans a little toward the hand that is not drawn
  pivot.rotateX(-0.22);
  pivot.rotateZ((i === 0 ? 1 : -1) * side * 0.18);
  G.bladeG[i].rotation.y = flip * Math.PI;         // the other face comes round on a backhand
  if (cock > 0) {
    // the wrist cocks: the blade tilts back and swings out to the side, then whips through
    pivot.rotateX(-0.85 * cock);
    pivot.rotateZ(0.5 * cock);
    pivot.position.addScaledVector(_c.crossVectors(_u, _n), 0.07 * cock).y += 0.03 * cock;
  }
  if (tremble) { pivot.position.x += (Math.random() - 0.5) * 0.006; pivot.position.y += (Math.random() - 0.5) * 0.006; }
}

/** Where the cursor ray meets the paddle plane is where the blade's centre goes. */
function projectPointer() {
  _ray.setFromCamera(G.ndc, camera);
  const o = _ray.ray.origin, d = _ray.ray.direction;
  if (Math.abs(d.z) < 1e-4) return;
  const t = (G.paddle.zBase - o.z) / d.z;
  if (t <= 0) return;
  G.paddle.setTarget(o.x + d.x * t, o.y + d.y * t);
}

/** Two ghosts of the blade trail the forward swing. */
function updateGhosts(paddle) {
  const pivot = G.padVis[0];
  pivot.updateMatrixWorld(true);
  const forward = paddle.swingT >= 0 && paddle.swingT < 0.14;
  G.padHist[2].copy(G.padHist[1]); G.padHist[1].copy(G.padHist[0]); G.padHist[0].copy(pivot.matrixWorld);
  for (let k = 0; k < G.ghosts.length; k++) {
    const gm = G.ghosts[k];
    gm.visible = forward && paddle.swingPower > 0.3;
    if (gm.visible) { gm.matrix.copy(G.padHist[k + 1]); gm.matrixWorldNeedsUpdate = true; }
  }
}

// ---------------------------------------------------------------- camera
function layoutCamera() {
  const a = view.w / view.h;
  if (a < 0.85) { G.camBase.set(0, 2.35, 3.45); G.lookBase.set(0, 0.55, -0.85); G.fovBase = 57; }
  else if (a < 1.3) { G.camBase.set(0, 2.15, 3.5); G.lookBase.set(0, 0.6, -0.4); G.fovBase = 56; }
  else { G.camBase.set(0, 2.15, 3.35); G.lookBase.set(0, 0.54, -0.35); G.fovBase = 46; }
}
const _camT = new THREE.Vector3(), _lookT = new THREE.Vector3();
function updateCamera(dt) {
  const p = G.paddle;
  const px = G.running ? p.pos.x : 0;
  const bx = G.ballLive ? clamp(G.ball.p.x, -1, 1) : 0;
  const ch = p.charging ? p.charge : 0;
  _camT.copy(G.camBase).add(_a.set(px * 0.05 + bx * 0.04, -0.02 * ch, -0.07 * ch));
  _lookT.copy(G.lookBase).add(_a.set(px * 0.03 + bx * 0.1, 0, 0));
  const k = 1 - Math.exp(-6 * dt);
  camera.position.lerp(_camT, k); G.look.lerp(_lookT, k);
  const rallyZoom = clamp((G.match.rally - 4) / 12, 0, 1) * 4;
  const fov = G.fovBase - rallyZoom - ch * 2 + G.camKick * 0.5;
  camera.fov += (fov - camera.fov) * (1 - Math.exp(-8 * dt));
  camera.updateProjectionMatrix();
  camera.lookAt(G.look);
  G.camKick *= Math.exp(-10 * dt);
}
function resize() {
  renderer.setSize(view.w, view.h, false);
  camera.aspect = view.w / view.h;
  layoutCamera();
  camera.updateProjectionMatrix();
}
function adaptQuality() {
  if (G.dprDropped) return;
  if (fpsShow < 28 && G.running) { G.lowFpsT += 0.5; if (G.lowFpsT >= 3) { renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 1.25)); resize(); G.dprDropped = true; } }
  else G.lowFpsT = 0;
}

// ---------------------------------------------------------------- telemetry
const _sp = new THREE.Vector3();
function screenOf(x, y, z) { _sp.set(x, y, z).project(camera); return [(_sp.x + 1) / 2 * view.w, (1 - _sp.y) / 2 * view.h]; }
function telemetry() {
  if (reachPending) { reachPending = false; if (G.match.state === 'IN_PLAY' && G.match.lastHitter === 1) computeReach(); }
  const g = telem, r = renderer.info.render, m = G.match;
  g.pos = [G.paddle.pos.x, G.paddle.pos.y]; g.paddleZ = G.paddle.pos.z;
  // where the blade is on screen and how many pixels a metre is there, so a driver with a
  // real mouse can aim it (the game itself never reads this)
  const p = G.paddle, pad = screenOf(p.pos.x, p.pos.y, p.zBase);
  g.screen = { pad, pxPerM: [(screenOf(p.pos.x + 0.1, p.pos.y, p.zBase)[0] - pad[0]) / 0.1, (screenOf(p.pos.x, p.pos.y + 0.1, p.zBase)[1] - pad[1]) / 0.1] };
  g.fps = fpsShow; g.speed = G.ballLive ? G.ball.v.length() : 0;
  g.score = m.score; g.over = m.over; g.rally = m.rally; g.hits = G.hits; g.points = m.totalPoints;
  g.draws = r.calls; g.tris = r.triangles;
  g.ball = [G.ball.p.x, G.ball.p.y, G.ball.p.z]; g.ballv = [G.ball.v.x, G.ball.v.y, G.ball.v.z]; g.spin = G.ball.w.length();
  g.level = G.level; g.server = m.server; g.match = m.state; g.live = G.ballLive;
  g.last = m.lastPoint ? (m.lastPoint.let ? ['let'] : [m.lastPoint.winner, m.lastPoint.reason, m.lastPoint.rally]) : null;
  g.lastHit = G.hitLog.length ? G.hitLog[G.hitLog.length - 1] : null;
  g.slow = G.slow;
}

// ---------------------------------------------------------------- the page around it
/** Give the stage back. The match keeps its score: resume() plays the interrupted point again, as a let. */
function leave(why) {
  if (!api.engaged) return;
  if (G.overTimer >= 0) return finish();                         // left during the last point's applause: the match is over all the same
  pause();
  if (opts.onLeave) opts.onLeave(why);
}
/** The match is over: the page has its picture back, and the result stays written beside it. */
function finish() {
  over = false; G.overTimer = -1;
  const r = matchReport();
  pause(2600);
  G.ui.show(true); G.ui.result(r); telem.state = 'OVER';
  if (opts.onLeave) opts.onLeave('over', r);
}
function pause(hush = 350) {
  if (!api.engaged) return;
  api.engaged = false;
  G.input.letGo();
  const p = G.paddle;
  if (p.charging) { p.charging = false; p.charge = 0; G.audio.chargeEnd(0, true); }
  p.pending = false; p.swingT = -1;
  api.paused = G.running && !G.match.over;
  G.running = false; G.focus = G.approach = 1; G.camKick = 0;
  host.classList.remove('playing', 'engaged');
  G.ui.show(false); G.ui.hint(''); G.ui.tossVisible(false);
  G.chargeRing.visible = G.targetRing.visible = G.spinArrow.visible = false;
  for (const g of G.ghosts) g.visible = false;
  G.ballLive = false; G.events.length = 0; G.botPending = null; reachPending = false;
  const c = G.audio.ctx;
  if (c && c.state === 'running') { clearTimeout(api.hushT); api.hushT = setTimeout(() => { if (!api.engaged && !api.wantSound) c.suspend().catch(() => {}); }, hush); }
}
/** A new match. The same call the original's PLAY button made. */
function play(level = G.level) { api.engaged = true; api.paused = false; host.classList.add('engaged'); startGame(level); }
/** Back to the match that was left, if there is one. */
function resume() {
  if (!api.paused) return play();
  const m = G.match;
  api.engaged = true; api.paused = false; host.classList.add('engaged');
  G.audio.init(); G.audio.musicReset();
  G.ink = 0; G.running = true; G.hasPointer = false;
  G.ui.show(true);
  if (m.state !== 'GAME_OVER') { m.state = 'SERVE_WAIT'; m.rally = 0; m.serving = false; m.letPending = false; m.bounces = [0, 0]; m.lastHitter = -1; }
  // a fresh opponent of the same level, not bot.reset(): Bot.reset() writes this.swing = -1, a name ArmBot uses for its stroke table
  if (G.bot.dispose) G.bot.dispose();
  G.bot = makeOpponent(G.level, api);
  host.classList.add('playing'); G.ui.rally(0); onNewServe(); telem.state = 'PLAY';
}
function destroy() {
  pause(); clearTimeout(api.hushT);
  G.input && G.input.destroy();
  if (G.bot && G.bot.dispose) G.bot.dispose();
  if (G.audio.ctx) G.audio.ctx.close().catch(() => {});
  scene.traverse((o) => { if (o.geometry) o.geometry.dispose(); for (const mt of o.material ? [].concat(o.material) : []) { for (const k of ['map', 'alphaMap', 'emissiveMap']) if (mt[k]) mt[k].dispose(); mt.dispose(); } });
  renderer.dispose(); renderer.forceContextLoss();
  root.innerHTML = '';
}

const api = {
  G, THREE, scene, camera, renderer, host, root, canvas, hooks, telem, view,
  engaged: false,                                                // the game has the stage: mouse, keys, touch
  paused: false,                                                 // a match was left part way and can be gone back to
  onFrame: null,                                                 // (dt, now) => a camera to look through, or nothing for the game's own
  play, resume, pause, leave, destroy, frame,
  resize(w = el.clientWidth, h = el.clientHeight) { view.w = w || 1; view.h = h || 1; resize(); },
  settleCamera() { layoutCamera(); camera.position.copy(G.camBase); G.look.copy(G.lookBase); camera.fov = G.fovBase; camera.updateProjectionMatrix(); camera.lookAt(G.look); },
  /** The original's console handles, for the tests. */
  dbg: { G, predict, BallState, solveShot, THREE, TABLE, PLAYER, applyAssist, hooks, swingHoldFor, matchReport, startGame, handleOutcome },
};
await boot();
return api;
}
