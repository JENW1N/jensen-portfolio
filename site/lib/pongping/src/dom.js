/** The markup and the stylesheet of the match, inside a shadow root. Fonts and colours are the page's. */
export const CSS = `
  * { box-sizing:border-box; -webkit-tap-highlight-color:transparent; }
  .pp { position:absolute; inset:0; overflow:hidden; color:var(--ink,#1b1713); font:400 16px/1.3 Fam,Arial,sans-serif; font-variant-numeric:lining-nums tabular-nums; -webkit-user-select:none; user-select:none; }
  canvas { display:block; width:100%; height:100%; touch-action:pan-y; cursor:pointer; }
  /* what leaves the picture fades into the page instead of being cut by a line nobody drew */
  canvas { --f:transparent, #000 22px, #000 calc(100% - 22px), transparent; -webkit-mask:linear-gradient(var(--f)), linear-gradient(90deg, var(--f)); -webkit-mask-composite:source-in; mask:linear-gradient(var(--f)), linear-gradient(90deg, var(--f)); mask-composite:intersect; }
  .engaged canvas { touch-action:none; }
  .playing:not(.touch) canvas { cursor:none; }
  #hud { position:absolute; left:0; top:0; max-width:11.5em; pointer-events:none; opacity:0; visibility:hidden; transition:opacity .35s, visibility .35s; }
  #hud.on { opacity:1; visibility:visible; }
  .row { display:grid; grid-template-columns:4em 1.25em auto; align-items:baseline; }
  .row b { font:400 32px/1.08 Bona,Georgia,serif; font-variant-numeric:lining-nums tabular-nums; text-align:right; min-width:1.1em; justify-self:end; }
  .row i { font-style:normal; color:var(--soft,#6a625a); padding-left:.8em; visibility:hidden; }
  .srv i { visibility:visible; }
  .won { animation:won 1.6s ease-in; }
  @keyframes won { 0%, 45% { color:var(--red,#d2281c); } }
  #state { margin:.45em 0 0; color:var(--red,#d2281c); }
  #said { position:absolute; width:1px; height:1px; overflow:hidden; clip-path:inset(50%); }
  #touch { position:absolute; inset:0; display:none; }
  .engaged.touch #touch { display:block; }
  #stick { position:absolute; inset:0; touch-action:none; }
  #toss { position:absolute; right:2px; bottom:14px; width:84px; height:84px; border-radius:50%; display:none; background:#fff; color:inherit; border:1.5px solid var(--red,#d2281c); font:400 18px/1 Fam,Arial,sans-serif; touch-action:none; }
  #toss.on { display:block; }
  @media (max-width:700px) { .pp { font-size:15px; } .row b { font-size:28px; } #hud { max-width:9.6em; }
    #state.end { position:absolute; left:8.6em; top:.35em; width:12em; margin:0; } }   /* beside the score: under it stand the arms */
  @media (prefers-reduced-motion:reduce) { #hud { transition:none; } .won { animation:none; } }
`;

export const HTML = `
<canvas id="c"></canvas>
<div id="hud">
  <div class="row" id="r0"><span>You</span><b id="s0">0</b><i>serve</i></div>
  <div class="row" id="r1"><span>Robots</span><b id="s1">0</b><i>serve</i></div>
  <p id="state"></p>
</div>
<div id="said" role="status"></div>
<div id="touch"><div id="stick"></div><button id="toss" type="button">Toss</button></div>
`;
