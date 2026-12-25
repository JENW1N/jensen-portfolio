/**
 * What is written on the page during a match, in the page's own type: the score, who serves, the
 * rally, and how the match ended. The row under the picture (the hint, Mute) belongs to the page
 * and is reached through the callbacks. Nothing here touches the scene.
 */
export class UI {
  /** root: the shadow root; host: the .pp element; page: { hint(text), muted(on) }. */
  constructor(root, host, page = {}) {
    this.host = host; this.page = page; this.line = {}; this.server = -1;
    this.e = Object.fromEntries(['hud', 'r0', 'r1', 's0', 's1', 'state', 'said', 'toss'].map((id) => [id, root.getElementById(id)]));
  }
  setTouch(on) { this.host.classList.toggle('touch', on); }
  tossVisible(v) { this.e.toss.classList.toggle('on', v); }
  show(on) { this.e.hud.classList.toggle('on', on); }
  muted(on) { if (this.page.muted) this.page.muted(on); }
  hint(text) { if (this.page.hint) this.page.hint(text); }
  setScore(score, server) {
    const { s0, s1, r0, r1, said } = this.e;
    const say = `You ${score[0]}, robots ${score[1]}.`;
    if (this.e.hud.classList.contains('on') && said.textContent !== say) said.textContent = say;
    s0.textContent = score[0]; s1.textContent = score[1];
    r0.classList.toggle('srv', server === 0); r1.classList.toggle('srv', server === 1);
  }
  /** The number that has just changed is red for a moment. */
  pulse(i) { const el = i ? this.e.s1 : this.e.s0; el.classList.remove('won'); void el.offsetWidth; el.classList.add('won'); }
  /** One line under the score: game point before the rally count, and at the end the result. */
  write(part, text) {
    if (this.line[part] === text) return; this.line[part] = text;
    this.e.state.textContent = this.line.result || this.line.point || this.line.rally || '';
    this.e.state.classList.toggle('end', !!this.line.result);
  }
  rally(n) { this.write('rally', n >= 4 ? `Rally ${n}` : ''); }
  gamePoint(who) { this.write('point', who === 0 ? 'Your game point' : who === 1 ? 'Their game point' : ''); }
  result(r) {
    if (!r) return this.write('result', '');
    const bits = [`longest rally ${r.longest}`]; if (r.topSpeed > 1) bits.push(`fastest shot ${Math.round(r.topSpeed * 3.6)} km/h`);
    this.setScore(r.score, -1);
    this.write('result', `${r.win ? 'You win' : 'The robots win'}. ${bits.join(', ').replace(/^l/, 'L')}.`);
    this.e.said.textContent = `${this.e.state.textContent} You ${r.score[0]}, robots ${r.score[1]}.`;
  }
}
