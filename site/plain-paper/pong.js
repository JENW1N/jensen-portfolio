// Can I beat your robots? PongPing (lib/pongping) on the page itself, with AURORA's arms across the net.
// At rest the table stands on the paper and the scroll walks you round it to your end, while the far arms play one return of a
// recorded rally. Play moves the camera from there to the player's place; the table, the arms and the ball are the same ones, and
// the paper stays the paper. When the match is stopped or over, everything goes back the way it came.
const clamp = (x, a = 0, b = 1) => x < a ? a : x > b ? b : x, mix = (a, b, u) => a + (b - a) * u, ease = u => u * u * (3 - 2 * u);
const IN = .95, OUT = .85;                                    // seconds: the camera's way to your place, and back

// Where the page looks from: the picture at rest, metres, y up, you at +z.
const WIDE = { pos: [0, 3.05, 6.1], look: [0, .52, .06], fov: 19.6 }, TALL = { pos: [0, 3.3, 6.2], look: [0, .5, .1], fov: 25 };
// The way to that seat, which the scroll walks: it starts round the table's right side, higher and further back. az, el in radians, far at least this fraction of the distance.
const ROUND = { wide: { az: .8, el: .3, far: .2 }, tall: { az: .62, el: .24, far: .12 } };
const SIDES = [[.7625, .76, 1.37], [.7625, .76, -1.37], [.93, .76, 0], [.2, .76, 1.7], [.68, 0, .98], [.68, 0, -.98]];   // the table's corners, the net posts, your bat and the castors, which all stay in the frame
const BOUNCE = .93;                                           // the return the scroll plays, seconds: over the net, met by the far arm, and down on your half
const RALLY = 'wide', TOP = .76, R = .02, BALL = 1.2;         // BALL: drawn a little larger than life

const TELL = {                                                // how to play, for the hand that pressed Play
  keys: 'Arrows move your paddle. Hold Space, let go to swing.', touch: 'Drag to move. Hold a second finger, then lift it to swing.', mouse: 'Your paddle follows the cursor. Hold click, let go to swing.' };

export default {
  // ctx.row: the page's own controls, { go, stop, mute, levels, say }
  async mount(el, ctx) {
    const { go, stop, mute, levels, say } = ctx.row, stage = document.createElement('div');
    stage.style.cssText = 'position:absolute;inset:0;touch-action:pan-y'; el.append(stage);
    let W = ctx.w, H = ctx.h, seat = 1, level = 'novice', done = false, byKey = false, dead = false, building = null, teach = null;
    let g = null;                                             // everything that exists once the 3D is built

    const label = () => { const m = g && g.api.paused && g.api.G.match; go.textContent = m ? (m.score[0] + m.score[1] ? `Continue, ${m.score[0]}–${m.score[1]}` : 'Continue') : done ? 'Play again' : 'Play'; };
    const choose = k => { level = k; for (const b of levels.querySelectorAll('button')) b.setAttribute('aria-pressed', b.dataset.level === k); };
    const live = on => { go.hidden = levels.hidden = on; stop.hidden = mute.hidden = say.hidden = !on; ctx.immerse?.(on); };
    const hint = text => { if (!text && teach && g?.api.engaged && !g.api.G.hits) text = teach; if (say.textContent !== text) say.textContent = text; };   // the first lesson stays until your first hit

    async function build() {
      const [THREE, { mountPongPing }, { loadArms }] = await Promise.all([import('../lib/three/three.module.min.js'), import('../lib/pongping/src/main.js'), import('../lib/pongping/src/arms.js')]);
      const base = new URL('../assets/arm/', import.meta.url).href;
      // the two robots across the net; if their module cannot load, the original's CPU plays instead
      const [arms, robots] = await Promise.all([loadArms(base), import('../lib/armbot.js').then(async m => { await m.loadBrain(base); return m; }).catch(e => { console.warn('armbot', e); return null; })]);
      if (dead) return;
      const api = await mountPongPing(stage, {
        opponent: robots ? k => new robots.ArmBot(k) : undefined,
        onLeave: why => g.back(why),
        ui: { hint, muted: on => { mute.textContent = on ? 'Unmute' : 'Mute'; } },
        dress(api) { api.scene.add(arms.group); for (const k of [0, 1]) arms.duck(k, 1); },   // the near end is yours: its two arms stay away
      });
      if (dead) return api.destroy();
      g = make(THREE, api, arms); api.resize(W, H); api.settleCamera(); label(); ctx.wake?.();
    }

    function make(THREE, api, arms) {
      const { G } = api, V = () => new THREE.Vector3(), yup = a => [a[0], a[2], -a[1]];
      const eye = new THREE.PerspectiveCamera(34, 1, .05, 60), cam = new THREE.PerspectiveCamera(34, 1, .05, 60), pos = V(), from = V(), aim = V();
      const S = { mode: 'page', blend: 0, turn: 1, was: null, rest: null };   // blend: 0 the page's camera, 1 the player's. turn: 0 to 1 since the last Play or Stop, over which everything moves from where it was

      const tall = () => H > W * 1.05;
      function seatNow(c) {                                   // seat 1 is the player's end; short of that the page looks from further round and further up
        const s = tall() ? TALL : WIDE, [lx, ly, lz] = s.look, k = 1 - ease(seat), y = s.pos[1] - ly, z = s.pos[2] - lz, D = Math.hypot(y, z), E = Math.atan2(y, z);
        const fov = Math.max(s.fov, Math.atan(.156 * H / W) * 360 / Math.PI), o = tall() ? ROUND.tall : ROUND.wide, back = k => k * (2 - k), t = Math.tan(fov * Math.PI / 360) * W / H * .97;
        let far = o.far; if (k) for (let j = 1; j <= 8; j++) { const a = o.az * j / 8, e = E + o.el * j / 8, C = Math.cos(a), S = Math.sin(a); for (const [u, h, v] of SIDES) for (const x of [u, -u]) far = Math.max(far, ((Math.abs(x * C - (v - lz) * S) / t + (x * S + (v - lz) * C) * Math.cos(e) + (h - ly) * Math.sin(e)) / D - 1) / back(j / 8)); }
        const d = D * (1 + far * back(k)), el = E + o.el * k, az = o.az * k;
        c.fov = fov; c.aspect = W / H; c.position.set(lx + d * Math.cos(el) * Math.sin(az), ly + d * Math.sin(el), lz + d * Math.cos(el) * Math.cos(az)); c.lookAt(lx, ly, lz); c.updateProjectionMatrix();
        return c;
      }
      const poses = [0, 1, 2, 3].map(() => [0, 0, 0, 0, 0]), bat = [G.padVis[0], G.bladeG[0]], ball = G.ballVis;
      const recorded = t => { const j = arms.sample(RALLY, t).joints; for (const a of [2, 3]) for (let i = 0; i < 5; i++) if (Number.isFinite(j[a * 5 + i])) poses[a][i] = j[a * 5 + i]; };
      // where the bat, the arms and the ball are, to be left from on the next change of hands
      const mark = () => { S.was = { poses: poses.map(q => [...q]), p: bat[0].position.clone(), q: bat[0].quaternion.clone(), b: bat[1].quaternion.clone(), ball: ball.root.position.clone() }; S.turn = 0; };
      const carry = () => { if (S.turn >= 1) return; const u = ease(S.turn), w = S.was;
        for (const a of [2, 3]) for (let i = 0; i < 5; i++) poses[a][i] = mix(w.poses[a][i], poses[a][i], u);
        bat[0].position.lerpVectors(w.p, bat[0].position, u); bat[0].quaternion.copy(w.q.clone().slerp(bat[0].quaternion, u)); bat[1].quaternion.copy(w.b.clone().slerp(bat[1].quaternion, u));
        pos.lerpVectors(w.ball, pos, u); pos.y += 1.2 * u * (1 - u); };

      // ten small gear motors: a thin whine whose pitch and loudness follow how fast the joints are really turning
      let hum = null, humV = 0;
      function whirr(bot) {
        const A = G.audio, c = A.ctx; if (!hum && !(bot && c && A.ok())) return;
        if (!hum) {
          const f = c.createBiquadFilter(), g = c.createGain(); f.type = 'bandpass'; f.frequency.value = 1500; f.Q.value = .8; g.gain.value = 0; f.connect(g); g.connect(A.dry);
          hum = { g, o: [0, 1].map(k => { const o = c.createOscillator(); o.type = 'sawtooth'; o.frequency.value = 180 + 23 * k; o.connect(f); o.start(); return o; }) };
        }
        let v = 0; if (bot) for (let k = 0; k < 2; k++) { let s = 0; for (let i = 0; i < 5; i++) s += Math.abs(bot.arms[k].qd[i]); s = Number.isFinite(s) ? s : 0; v += s; hum.o[k].frequency.setTargetAtTime(180 + 23 * k + 48 * Math.min(12, s), c.currentTime, .03); }
        const want = clamp((v - .8) / 14) ** 1.3; if (Math.abs(want - humV) > .004 || !want) { humV = want; hum.g.gain.setTargetAtTime(want * .05, c.currentTime, .025); }
      }

      // ---- called inside the game's own frame, after it has moved everything and before it draws
      api.onFrame = dt => {
        const page = S.mode === 'page', bot = G.bot, armed = !page && bot && bot.joints;
        S.turn = ctx.reduced ? 1 : Math.min(1, S.turn + dt / (page ? OUT : .7)); S.blend = ctx.reduced ? +!page : clamp(S.blend + (page ? -dt / OUT : dt / IN));
        S.rest ||= bat.map(o => [o.position.clone(), o.quaternion.clone()]);
        bat[0].visible = true; G.padVis[1].visible = !page && !armed; ball.root.scale.setScalar(BALL);
        if (page) {
          whirr(null); G.hasPointer = false; G.padTrail.clear(); ball.trail.clear(); ball.xray.visible = ball.halo.visible = false;
          bat.forEach((o, i) => { o.position.copy(S.rest[i][0]); o.quaternion.copy(S.rest[i][1]); });
          recorded(seat * BOUNCE); pos.fromArray(yup(arms.sample(RALLY, seat * BOUNCE).ball)); pos.y = Math.max(pos.y, TOP + R * BALL);
        } else {
          if (armed) for (const a of [0, 1]) for (let i = 0; i < 5; i++) if (Number.isFinite(bot.joints[a][i])) poses[2 + a][i] = bot.joints[a][i];
          whirr(armed && !G.audio.muted ? bot : null); pos.copy(G.ball.p); if (S.turn < 1) ball.trail.clear();
        }
        carry(); for (const a of [2, 3]) arms.pose(a, poses[a]);
        if (page || S.turn < 1) ball.place(pos, TOP); if (page) { G.ball.v.set(0, 0, 0); G.ball.w.set(0, 0, 0); G.ball.p.copy(pos); }
        // the camera: the page's, the player's, or between the two
        const pc = api.camera; if (S.blend >= 1) return pc; seatNow(cam); if (S.blend <= 0) return cam;
        const u = ease(S.blend); eye.position.lerpVectors(cam.position, pc.position, u); eye.quaternion.slerpQuaternions(cam.quaternion, pc.quaternion, u);
        // both look at the table: between them the size of the picture changes evenly, not the angle of the lens
        const size = c => Math.tan(c.fov * Math.PI / 360) * c.position.distanceTo(aim.set(0, TOP, 0)); eye.fov = 360 / Math.PI * Math.atan(size(cam) ** (1 - u) * size(pc) ** u / eye.position.distanceTo(aim));
        eye.aspect = W / H; eye.updateProjectionMatrix(); return eye;
      };

      return { api, S,
        start() {
          if (S.mode === 'game') return; mark(); S.mode = 'game'; if (!S.blend) api.settleCamera();
          const hand = byKey && !G.input.touch; teach = teach === null ? TELL[hand ? 'keys' : G.input.touch ? 'touch' : 'mouse'] : ''; done = false;
          G.hasPointer = false; G.paddle.setTarget(0, .92); G.paddle.smooth.copy(G.paddle.target); G.paddle.flip = G.paddle.flipTarget = 0;   // the bat waits where it lies until your hand moves
          live(true); G.input.byKeys(hand); if (api.paused) api.resume(); else api.play(level);
        },
        back(why) { mark(); S.mode = 'page'; if (why === 'over') done = true; label(); live(false); if (byKey) go.focus({ preventScroll: true }); },
      };
    }

    // with reduced motion the page only draws when something changes, so while a match is on the game keeps its own time
    let own = 0;
    const ownClock = () => { if (!ctx.reduced || own) return; let tail = 4; const run = t => { if (dead || (g.S.mode !== 'game' && --tail <= 0)) { own = 0; ctx.wake?.(); return; } own = requestAnimationFrame(run); g.api.frame(t); }; own = requestAnimationFrame(run); };
    const begin = ev => { if (!g || g.S.mode !== 'page') return; byKey = ev.detail === 0; g.start(); ownClock(); show(ctx.reduced ? 'instant' : 'smooth'); };
    // the score is at the top of the picture and Stop is under it: both have to be in the window, also when the window changes under a match
    const show = behavior => { const r = el.getBoundingClientRect(); if (r.top < 0 || r.bottom > innerHeight - 60) el.closest('figure').scrollIntoView({ block: r.height + 120 > innerHeight || r.top < 0 ? 'start' : 'nearest', behavior }); };
    const refit = () => { if (g?.S.mode === 'game') show('instant'); }; addEventListener('resize', refit);
    go.addEventListener('click', begin); stop.addEventListener('click', () => g?.api.leave('stop'));
    mute.addEventListener('click', ev => { g?.api.hooks.mute(); if (ev.detail) mute.blur(); });   // Space is the paddle's again
    levels.addEventListener('click', ev => { const k = ev.target.dataset?.level; if (!k) return; choose(k); if (g && g.api.paused && g.api.G.level !== k) { g.api.paused = false; label(); } });
    stage.addEventListener('click', ev => { if (ev.composedPath()[0].id === 'c') begin(ev); }); choose(level); label(); live(false);

    // a finger resting on the mouse while you play is not a decision to leave: it takes a real scroll
    let spun = 0, spunAt = 0;
    stage.addEventListener('wheel', ev => {
      if (!g || g.S.mode !== 'game' || ev.ctrlKey) return;
      if (ev.timeStamp - spunAt > 350) spun = 0; spunAt = ev.timeStamp;
      spun += Math.abs(ev.deltaY) * (ev.deltaMode ? 16 : 1);
      if (spun < 170) ev.preventDefault(); else g.api.leave('scroll');
    }, { passive: false });
    // nor can a match go on half out of the window
    let had = false; new IntersectionObserver(([e]) => { const ok = e.intersectionRatio >= .5; if (had && !ok && g?.S.mode === 'game') g.api.leave('scroll'); had = ok; }, { threshold: .5 }).observe(el);
    // a hidden tab makes no sound
    const hush = () => { const A = g && g.api.G.audio, c = A && A.ctx; if (!c) return; if (document.hidden) c.suspend().catch(() => {}); else if (g.S.mode === 'game') c.resume().catch(() => {}); };
    document.addEventListener('visibilitychange', hush);

    return {
      seat(q) { seat = q; },                                  // how far the scroll has walked: 0 round the side, 1 at your end
      frame(t) { if (g && !dead && !own) g.api.frame(t * 1000); },
      enter() { building ||= build().catch(e => { console.warn('game', e); }); },
      leave() { if (g && g.S.mode === 'game') g.api.leave('gone'); },
      resize(w, h) { W = w; H = h; g && g.api.resize(w, h); },
      destroy() { if (dead) return; dead = true; document.removeEventListener('visibilitychange', hush); removeEventListener('resize', refit); g && g.api.destroy(); el.replaceChildren(); },
      get game() { return g; },
    };
  },
};
