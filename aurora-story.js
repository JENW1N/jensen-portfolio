(() => {
  'use strict';
  const story = window.AuroraStory;
  if (!story) return;
  const escape = value => String(value ?? '').replace(/[&<>"']/g, c => ({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[c]));
  const paragraphs = items => (Array.isArray(items) ? items : [items]).filter(Boolean).map(p => `<p>${escape(p)}</p>`).join('');
  const refs = items => `<div class="source-refs">${(items || []).map(r => `<a href="#source-${escape(r.id)}" title="${escape(r.anchor)}">${escape(r.label)} ↗</a>`).join('')}</div>`;
  const put = (id, html) => { const target = document.getElementById(id); if (target) target.innerHTML = html; };
  put('story-summary', paragraphs([story.summary.lead, ...story.summary.paragraphs]) + refs(story.summary.references));
  put('story-timeline', story.timeline.map((stage, i) => `<div class="timeline-row" id="milestone-${escape(stage.anchor)}"><div class="timeline-date">${escape(stage.date)}</div><details${i === 1 || stage.status === 'Demonstrated' ? ' open' : ''}><summary><h3>${escape(stage.title)}</h3><span class="stage-status">${escape(stage.status)}</span><span aria-hidden="true">+</span></summary><div class="timeline-body">${paragraphs(stage.paragraphs)}${refs(stage.references)}</div></details></div>`).join(''));
  put('story-architecture-intro', paragraphs(story.architecture.lead) + refs(story.architecture.references));
  put('story-architecture', [['The physical system', story.architecture.hardware], ['The reported control loop', story.architecture.control]].map(([title, blocks]) => `<div><h3>${escape(title)}</h3><div class="prose">${blocks.map(b => `<p><strong>${escape(b.title)}.</strong> ${escape(b.paragraphs.join(' '))}</p>`).join('')}</div></div>`).join(''));
  put('story-iterations', story.designIterations.map(item => `<article class="iteration"><h3>${escape(item.title)}</h3><div class="prose">${paragraphs(item.paragraphs)}${refs(item.references)}</div></article>`).join(''));
  put('story-demonstration', paragraphs([story.demonstration.lead, story.demonstration.achieved]) + refs(story.demonstration.references));
  put('story-outcomes', `<article class="outcome-card"><span>Reported achievement</span><h3>A complete physical example.</h3><p>${escape(story.demonstration.achieved)}</p></article><article class="outcome-card"><span>Still to validate</span><h3>Repeatability and range.</h3><p>${escape(story.demonstration.boundary)}</p></article>`);
  put('story-roles', [story.roles.jensen, story.roles.grant].map(person => `<article class="role"><h3>${escape(person.name)} / ${escape(person.focus)}</h3>${paragraphs(person.paragraphs)}</article>`).join('') + `<div class="role-shared">${escape(story.roles.shared)}${refs(story.roles.references)}</div>`);
  put('story-ping-intro', paragraphs([story.pingPong.lead, ...story.pingPong.paragraphs]));
  put('story-ping-details', paragraphs(['The simulation code carries the custom five-joint arm into MuJoCo scenes. Experiments include two-arm control and later four-arm rally environments, plus models of observation noise, command latency, dropped observations, and servo response. These are tools for exploring control and robustness; they do not establish a successful transfer to hardware.', story.pingPong.boundary]) + refs([...story.pingPong.references, {id:'simulation-code', anchor:'URDF assets, training environments, and simulation-to-real helpers', label:'Simulation source and saved renders'}]));
  const allSources = [...story.sourceCatalog, {id:'cad-export', title:'Custom five-joint arm and paddle CAD export', date:'Project design files', kind:'Original URDF and STL geometry'}, {id:'simulation-code', title:'MuJoCo arm and table-tennis experiments', date:'Spring 2026 source and saved renders', kind:'Simulation code; training and robustness experiments'}];
  put('story-sources', allSources.map(s => `<article id="source-${escape(s.id)}" class="source-item"><h3>${s.url ? `<a href="${escape(s.url)}" target="_blank" rel="noopener">${escape(s.title)} ↗</a>` : escape(s.title)}</h3><p>${escape(s.date)} · ${escape(s.kind)}</p>${s.note ? `<p>${escape(s.note)}</p>` : ''}</article>`).join(''));
  put('story-next', `<h3>What I would measure next.</h3><div class="prose">${story.nextSteps.map(s => `<p><strong>${escape(s.title)}.</strong> ${escape(s.paragraphs.join(' '))}</p>`).join('')}</div>`);
  // Open the source register before following a reference into the collapsed list.
  function revealSource(hash) {
    if (!hash.startsWith('#source-')) return;
    const details = document.querySelector('.source-details');
    if (details) details.open = true;
  }
  document.addEventListener('click', event => {
    const link = event.target.closest('a[href^="#source-"]');
    if (link) revealSource(link.getAttribute('href'));
  });
  window.addEventListener('hashchange', () => revealSource(location.hash));
  revealSource(location.hash);
  if (location.hash.startsWith('#source-')) requestAnimationFrame(() => document.getElementById(location.hash.slice(1))?.scrollIntoView());
  const navLinks = [...document.querySelectorAll('.case-nav a')];
  if ('IntersectionObserver' in window) {
    const observer = new IntersectionObserver(entries => {
      for (const entry of entries) if (entry.isIntersecting) {
        for (const link of navLinks) {
          if (link.hash === '#' + entry.target.id) link.setAttribute('aria-current', 'location');
          else link.removeAttribute('aria-current');
        }
      }
    }, {rootMargin:'-10% 0px -65% 0px', threshold:0});
    document.querySelectorAll('.story-section').forEach(section => observer.observe(section));
  }
  window.AuroraCad?.mount(document).catch(error => console.warn('CAD preview unavailable:', error));
})();
