/**
 * Mouse, keys and touch, turned into paddle targets and a handful of actions. Real DOM events
 * only, nothing drives the game through a hook.
 *
 * Desktop: the mouse position is the paddle position, the left button charges while held and
 * swings on release (Space does the same), W tosses the serve, the arrow keys slide the serve
 * along the end line, R restarts, M mutes, Escape hands the page back.
 *
 * Touch: the first finger on #stick drags the paddle like a trackpad, a second finger anywhere
 * charges while held and swings when lifted, and #toss serves.
 */
import { PLAYER } from './consts.js';

/** Some drivers send key without code; take either. */
const KEYS = { w: 'KeyW', r: 'KeyR', m: 'KeyM', ' ': 'Space', arrowleft: 'ArrowLeft', arrowright: 'ArrowRight', escape: 'Escape' };
function keyCode(e) {
  if (e.code) return e.code;
  const k = String(e.key || '');
  return KEYS[k.length === 1 ? k.toLowerCase() : k.toLowerCase()] || k;
}

export class Input {
  /** env: { root, host, live() } - the shadow root, the .pp element, and whether the game has the stage. */
  constructor(canvas, paddle, hooks, env) {
    this.env = env; this.off = new AbortController();
    this.canvas = canvas; this.paddle = paddle; this.hooks = hooks;
    this.keys = new Set();
    this.touch = false; this.primary = null; this.chargeId = null; this.tossAt = -1;
    this.last = { x: 0, y: 0 };
    this.mouse = { x: 0.5, y: 0.55 };
    this.SX = 160; this.SY = 250;          // finger pixels per metre, x and y
    this.bind();
  }
  static prefersTouch() {
    return (('ontouchstart' in window) || navigator.maxTouchPoints > 0) && !window.matchMedia('(pointer:fine)').matches;
  }
  enableTouch() {
    if (this.touch) return;
    this.touch = true;
    this.env.host.classList.add('touch');
    this.hooks.touchMode && this.hooks.touchMode(true);
  }
  applyMouse() {
    // normalised device coordinates; the game projects them onto the paddle's plane so the
    // blade's centre sits under the cursor
    this.hooks.pointer((this.mouse.x - 0.5) * 2, (0.5 - this.mouse.y) * 2);
  }
  bind() {
    const h = this.hooks, { root, host, live } = this.env, signal = this.off.signal;
    window.addEventListener('mousemove', (e) => {
      if (this.touch) return;
      if (this.hand) { if (!e.movementX && !e.movementY) return; this.hand = false; }   // a mouse that really moves takes over from the arrows
      const r = host.getBoundingClientRect();
      this.mouse.x = (e.clientX - r.left) / r.width; this.mouse.y = (e.clientY - r.top) / r.height;
      this.applyMouse();
    }, { signal });
    this.canvas.addEventListener('mousedown', (e) => { if (e.button !== 0 || this.touch || !live()) return; e.preventDefault(); h.chargeStart(); }, { signal });
    window.addEventListener('mouseup', (e) => { if (e.button !== 0 || this.touch) return; h.release(); }, { signal });
    this.canvas.addEventListener('contextmenu', (e) => { if (live()) e.preventDefault(); }, { signal });
    window.addEventListener('keydown', (e) => {
      if (!live() || e.metaKey || e.ctrlKey || e.altKey || (e.key === ' ' && e.composedPath()[0].matches?.('button:focus-visible'))) return;       // the page's keys stay the page's until the game has the stage
      if (e.code === 'Space' || e.key === ' ') e.preventDefault();      // held, Space repeats: it must not scroll the page either
      if (/^Arrow/.test(e.code || e.key)) e.preventDefault();          // nor do the arrows, which are the game's
      if (e.repeat) return;
      const code = keyCode(e);
      this.keys.add(code);
      switch (code) {
        case 'KeyW': h.toss(); break;
        case 'Space': e.preventDefault(); h.chargeStart(); break;
        case 'KeyR': h.restart(); break;
        case 'KeyM': h.mute(); break;
        case 'Escape': h.menu(); break;
        default: break;
      }
    }, { signal });
    window.addEventListener('keyup', (e) => { const code = keyCode(e); this.keys.delete(code); if (code === 'Space') h.release(); }, { signal });

    const pad = root.getElementById('stick');
    const start = (e) => {
      this.enableTouch();
      for (const t of e.changedTouches) {
        if (this.primary === null) { this.primary = t.identifier; this.last.x = t.clientX; this.last.y = t.clientY; }
        else if (this.chargeId === null) { this.chargeId = t.identifier; h.chargeStart(); }
      }
      e.preventDefault();
    };
    const move = (e) => {
      for (const t of e.changedTouches) {
        if (t.identifier !== this.primary) continue;
        const dx = t.clientX - this.last.x, dy = t.clientY - this.last.y;
        this.last.x = t.clientX; this.last.y = t.clientY;
        this.paddle.nudge(dx / this.SX, -dy / this.SY);
      }
      e.preventDefault();
    };
    const lift = () => {
      // lifted within a blink of the toss: it was a tap, not a hold. Toss only, no swing.
      this.chargeId = null;
      if (this.tossAt >= 0 && performance.now() - this.tossAt < 180) { this.tossAt = -1; h.cancelCharge(); }
      else { this.tossAt = -1; h.release(); }
    };
    const end = (e) => {
      for (const t of e.changedTouches) {
        if (t.identifier === this.primary) this.primary = null;
        else if (t.identifier === this.chargeId) lift();
      }
      if (e.cancelable) e.preventDefault();
    };
    pad.addEventListener('touchstart', start, { passive: false, signal });
    pad.addEventListener('touchmove', move, { passive: false, signal });
    pad.addEventListener('touchend', end, { passive: false, signal });
    pad.addEventListener('touchcancel', end, { passive: false, signal });
    // a second finger that lands off the pad still charges
    host.addEventListener('touchstart', (e) => {
      if (!this.touch || this.chargeId !== null) return;
      const t = e.changedTouches[0];
      if (!t || (t.target.closest && (t.target.closest('#stick') || t.target.closest('button')))) return;
      if (this.primary === null) return;
      this.chargeId = t.identifier; h.chargeStart();
    }, { passive: true, signal });
    const docEnd = (e) => {
      for (const t of e.changedTouches) if (t.identifier === this.chargeId) lift();
    };
    window.addEventListener('touchend', docEnd, { passive: true, signal });
    window.addEventListener('touchcancel', docEnd, { passive: true, signal });
    const toss = root.getElementById('toss');
    // holding TOSS tosses and draws the swing back in one gesture; lifting the thumb swings
    toss.addEventListener('touchstart', (e) => {
      e.preventDefault(); e.stopPropagation(); this.enableTouch();
      h.toss();
      const t = e.changedTouches[0];
      if (t && this.chargeId === null) { this.chargeId = t.identifier; this.tossAt = performance.now(); h.chargeStart(); }
    }, { passive: false, signal });
    toss.addEventListener('click', () => h.toss(), { signal });
  }
  /** Started from the keyboard: the arrows move the paddle, Space swings and serves. */
  byKeys(on) { this.hand = !!on; }
  /** Everything held is let go: leaving mid-swing must not leave a finger down. */
  letGo() { this.keys.clear(); this.primary = null; this.chargeId = null; this.tossAt = -1; }
  destroy() { this.letGo(); this.off.abort(); }
  /** Held keys that repeat: the serve slides while an arrow is down. */
  update(dt) {
    if (this.hand) {
      const k = this.keys, x = k.has('ArrowRight') - k.has('ArrowLeft'), y = k.has('ArrowUp') - k.has('ArrowDown');
      this.held = x || y ? Math.min(0.3, (this.held || 0) + dt) : 0;
      if (this.held) { const v = (0.7 + 6 * this.held) * dt / Math.hypot(x, y); this.paddle.nudge(x * v, y * v); }
      return;
    }
    if (this.keys.has('ArrowLeft')) this.hooks.serveNudge(-1.4 * dt);
    if (this.keys.has('ArrowRight')) this.hooks.serveNudge(1.4 * dt);
  }
}
