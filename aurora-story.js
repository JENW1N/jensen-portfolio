(() => {
  'use strict';
  const story = window.AuroraStory;
  const escape = value => String(value ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  const paragraphs = items => items.map(p => `<p>${escape(p)}</p>`).join('');
  const refs = items => `<div class="notes-sources">${items.map(([id, label]) => `<a href="#source-${escape(id)}">${escape(label)} ↗</a>`).join('')}</div>`;
  const put = (id, html) => { const target = document.getElementById(id); if (target) target.innerHTML = html; };

  put('result-notes', paragraphs([
    'The final report records the April 29 T-shirt demonstration as a completed fold from a wadded starting state, without manual alignment or operator intervention after loading. It identifies Action Chunking Transformer (ACT) as the demonstration policy.',
    'The proposal’s four garment categories, 95% success rate, and timed folding benchmark were targets. The final record does not establish those results across repeated trials.'
  ]) + refs([['final-report', 'Final report · §5.1, p. 12'], ['january-proposal', 'Original performance targets']]));
  put('mechanism-notes', paragraphs([
    'The custom arm export contains five articulated arm joints. The laundry configuration adds a claw actuator, accounting for the six-servo description per arm in the report. Structural drawings document the braced links, servo housings, base, and tool connection.',
    'The interactive pair combines the original arm and paddle meshes with the saved Fusion claw assembly. Its jaws, wrist connector, and servos retain the recovered assembly arrangement. Display poses, lighting, and movement are presentation choices; the physical demonstration hardware is shown in the photographs.'
  ]) + refs([['final-report', 'Final report · Appendices A.1–A.2'], ['cad-export', 'Original CAD geometry']]));
  put('control-notes', paragraphs([
    'The reported observation combines three 320 × 240 camera images with a twelve-value joint-position vector. The report describes 80 demonstrations, 100,000 training steps, and a 30 Hz execution loop. These figures are attributed to the project report.',
    'At execution, camera frames and calibrated joint positions feed the policy. Its joint targets are mapped into each arm’s servo conventions and sent over the serial connection. ACT is the policy identified for the demonstration; earlier proposals explored a Physical Intelligence model.',
    'The diagrams preserve the documented system architecture. They include design provisions and planned control states, so every block should not be read as a separately validated feature of the demonstration.'
  ]) + refs([['final-report', 'Final report · §4, Appendices A.3–A.4 & A.8–A.10']]));
  put('paddle-notes', paragraphs([
    'The calculation sheet explores forward kinematics, Jacobians, paddle pose, ball flight, and constrained swings. It records the mathematical investigation; it does not establish that every equation was integrated into a working controller.',
    'MuJoCo experiments use the custom five-joint arm in two-arm and later four-arm scenes. Simulation-to-real helpers model camera-observation noise and latency, dropped observations, and servo response. The displayed four-arm render is a saved environment at zero training steps.',
    'The next useful tests are measured interception accuracy, contact timing, calibration error, and repeated physical trials. A successful autonomous rally on the physical arms remains to be demonstrated.'
  ]) + refs([['poster-calculations', 'Paddle calculations'], ['simulation-code', 'Simulation source & saved renders']]));

  if (story) {
    put('full-timeline', story.timeline.map(s => `<article><time>${escape(s.date)}</time><div><h4>${escape(s.title)}</h4>${paragraphs(s.paragraphs)}${refs(s.references.map(r => [r.id, r.label]))}</div></article>`).join(''));
    const sources = [...story.sourceCatalog,
      {id:'cad-export', title:'Custom arm, claw, and paddle CAD exports', date:'Original project files', kind:'URDF, STL, and Fusion 3MF geometry'},
      {id:'simulation-code', title:'MuJoCo arm and table-tennis experiments', date:'Project source and saved renders', kind:'Environments, training experiments, and observation/servo models'}
    ];
    document.getElementById('source-list').classList.add('source-list');
    put('source-list', sources.map(s => `<article class="source-item" id="source-${escape(s.id)}"><strong>${s.url ? `<a href="${escape(s.url)}" target="_blank" rel="noopener">${escape(s.title)} ↗</a>` : escape(s.title)}</strong><span>${escape(s.date)} · ${escape(s.kind)}</span></article>`).join(''));
  }
  function revealSource(hash) {
    if (hash.startsWith('#source-')) document.querySelector('.source-register').open = true;
  }
  document.addEventListener('click', event => {
    const link = event.target.closest('a[href^="#source-"]');
    if (link) revealSource(link.hash);
  });
  window.addEventListener('hashchange', () => revealSource(location.hash));
  revealSource(location.hash);
  if (location.hash.startsWith('#source-')) requestAnimationFrame(() => document.getElementById(location.hash.slice(1))?.scrollIntoView());

  function gallery(kind, entries) {
    const buttons = [...document.querySelectorAll(`[data-${kind}]`)];
    const img = document.getElementById(`${kind}-image`);
    const open = document.getElementById(`${kind}-open`);
    const panel = document.getElementById(`${kind}-panel`);
    const caption = document.getElementById(`${kind}-caption`);
    function select(index, focus = false) {
      const entry = entries[index];
      buttons.forEach((button, i) => { button.setAttribute('aria-selected', String(i === index)); button.tabIndex = i === index ? 0 : -1; });
      img.src = entry.src; img.alt = entry.alt; img.width = entry.width; img.height = entry.height;
      open.dataset.image = entry.src; open.dataset.caption = entry.title + ' · ' + entry.reference;
      caption.innerHTML = `${escape(entry.title)} <span>${escape(entry.reference)}</span>`;
      panel.setAttribute('aria-labelledby', buttons[index].id);
      if (focus) buttons[index].focus({preventScroll:true});
    }
    buttons.forEach((button, index) => {
      button.addEventListener('click', () => select(index));
      button.addEventListener('keydown', event => {
        if (!['ArrowLeft','ArrowRight','ArrowUp','ArrowDown','Home','End'].includes(event.key)) return;
        event.preventDefault();
        const next = event.key === 'Home' ? 0 : event.key === 'End' ? buttons.length - 1 : (index + (['ArrowRight','ArrowDown'].includes(event.key) ? 1 : -1) + buttons.length) % buttons.length;
        select(next, true);
      });
    });
  }
  gallery('drawing', [
    {src:'assets/aurora/report/assembly-drawing-and-bom.webp', alt:'Ballooned arm assembly with dimensions and nine-item parts list', width:714, height:552, title:'Full assembly & bill of materials', reference:'Fig. A.2.1'},
    {src:'assets/aurora/report/cross-braced-arm-drawing.webp', alt:'Dimensioned engineering drawing of the cross-braced structural arm link', width:893, height:684, title:'Cross-braced structural link', reference:'Fig. A.2.3'},
    {src:'assets/aurora/report/wrist-claw-connector-drawing.webp', alt:'Dimensioned orthographic and isometric views of the wrist-to-claw connector', width:889, height:683, title:'Wrist-to-claw connector', reference:'Fig. A.2.6'}
  ]);
  gallery('diagram', [
    {src:'assets/aurora/report/power-and-signal-architecture.webp', alt:'Power and signal diagram connecting the supply, servo rails, host, cameras, and arm controllers', width:1550, height:912, title:'Power & signal architecture', reference:'Fig. A.4.1 / p. 31'},
    {src:'assets/aurora/report/system-control-flow.webp', alt:'System flowchart for initialization, camera input, processing, arm movement, and monitoring', width:1536, height:1024, title:'System control flow', reference:'Fig. A.3.1 / p. 30'}
  ]);

  const dialog = document.getElementById('figure-dialog');
  const viewport = dialog.querySelector('.figure-viewport');
  const zoom = document.getElementById('figure-zoom');
  let opener = null;
  function setZoom(enlarged) {
    viewport.dataset.zoom = String(enlarged); zoom.setAttribute('aria-pressed', String(enlarged));
    zoom.textContent = enlarged ? 'Fit to screen' : 'Zoom in'; viewport.scrollTo(0,0);
  }
  document.addEventListener('click', event => {
    const button = event.target.closest('.figure-open');
    if (!button) return;
    opener = button;
    const caption = button.dataset.caption || 'Project figure';
    document.getElementById('figure-dialog-image').src = button.dataset.image;
    document.getElementById('figure-dialog-image').alt = button.querySelector('img')?.alt || caption;
    document.getElementById('figure-dialog-title').textContent = caption.split(' · ')[0];
    document.getElementById('figure-dialog-caption').textContent = caption;
    setZoom(false); dialog.showModal(); document.body.style.overflow = 'hidden';
  });
  zoom.addEventListener('click', () => setZoom(zoom.getAttribute('aria-pressed') !== 'true'));
  document.getElementById('figure-close').addEventListener('click', () => dialog.close());
  dialog.addEventListener('click', event => { if (event.target === dialog) { const r = dialog.getBoundingClientRect(); if (event.clientX < r.left || event.clientX > r.right || event.clientY < r.top || event.clientY > r.bottom) dialog.close(); } });
  dialog.addEventListener('close', () => { document.body.style.overflow = ''; opener?.focus({preventScroll:true}); });

  const links = [...document.querySelectorAll('.story-index nav a')];
  const chapters = [...document.querySelectorAll('.chapter'), document.getElementById('report')];
  const select = document.getElementById('chapter-select');
  const progress = document.querySelector('.reading-line>span');
  select.addEventListener('change', () => document.getElementById(select.value)?.scrollIntoView({behavior:matchMedia('(prefers-reduced-motion: reduce)').matches ? 'instant' : 'smooth', block:'start'}));
  let scheduled = false;
  function updateNavigation() {
    scheduled = false;
    const current = chapters.filter(section => section.getBoundingClientRect().top <= 180).at(-1) || chapters[0];
    links.forEach(link => { if (link.hash === '#' + current.id) link.setAttribute('aria-current','location'); else link.removeAttribute('aria-current'); });
    if (document.activeElement !== select) select.value = current.id;
    const first = chapters[0].offsetTop;
    progress.style.width = `${Math.max(0, Math.min(100, (window.scrollY - first) / (chapters.at(-1).offsetTop - first) * 100))}%`;
  }
  window.addEventListener('scroll', () => { if (!scheduled) { scheduled = true; requestAnimationFrame(updateNavigation); } }, {passive:true});
  updateNavigation();
  window.AuroraCad?.mount(document).catch(error => console.warn('CAD preview unavailable:', error));
})();
