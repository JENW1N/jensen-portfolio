(() => {
  const qs = new URLSearchParams(location.search);
  const design = '12';
  const app = document.getElementById('app');
  const links = {
    x:'https://x.com/jen_w1n', aurora:'https://aurora-arms.com/', ohmlet:'https://ohmlet.io/',
    minecraftish:'https://minecraftish.com/', rocket:'https://rocketwake.io/',
    green47:'https://x.com/jen_w1n/status/2097566559770116113', green51:'https://x.com/jen_w1n/status/2097566756608921897'
  };
  const concepts = [['12', 'Personal index']];
  const out = (key,text,cls='') => `<a class="${cls}" href="${links[key]}" target="_blank" rel="noopener noreferrer">${text}</a>`;
  const sections = [...(design==='12'?[['about','00','About me','Introduction']]:[]),['math','01','Math','Green’s / Erdős'],['projects','02','Projects','Aurora / Ohmlet'],['games','03','Games','Minecraftish / Rocket Wake']];
  const tabs = () => `<div class="category-tabs" role="tablist" aria-label="Portfolio sections">${sections.map(([key,n,label,detail],index)=>`<button type="button" role="tab" id="tab-${key}" data-section="${key}" aria-selected="${index===0}" aria-controls="collection-panel" tabindex="${index===0?0:-1}"><span class="tab-number">${n}</span><span class="tab-name">${label}</span><span class="tab-detail">${detail}</span><span class="tab-pointer" aria-hidden="true">↗</span></button>`).join('')}</div>`;
  const panel = () => `<section id="collection-panel" class="collection-panel" role="tabpanel" aria-labelledby="tab-math" tabindex="0"></section>`;
  const templates = {
    '12': () => `<div class="branch index-console"><header class="index-header"><p class="index-caption"><span aria-hidden="true">[</span> Personal index <span aria-hidden="true">]</span></p>${out('x','@jen_w1n <span aria-hidden="true">↗</span>')}</header><section class="index-identity"><div class="identity-display"><h1 class="identity-wordmark"><span class="sr-only">Jensen Kohlmeyer</span><span class="ascii-lockup" aria-hidden="true"><span class="identity-ascii" data-identity-word="JENSEN"></span><span class="identity-ascii" data-identity-word="KOHLMEYER"></span></span></h1><canvas class="identity-field" aria-hidden="true"></canvas><button class="identity-surface" type="button" aria-label="Send a wave through the dotted name"></button></div><div class="identity-motion-controls"><button class="identity-replay" type="button">Re-form <span aria-hidden="true">↻</span></button></div></section><section class="index-workspace">${tabs()}${panel()}<div class="command-terminal"><div class="command-response" aria-live="polite"></div><form class="command-form"><label for="command-input">~$</label><input id="command-input" aria-label="Terminal command" autocomplete="off" spellcheck="false" placeholder="Enter a command · try help"><button type="submit" aria-label="Run command">↵</button></form></div></section></div>`,
  };
  document.body.dataset.design=design;
  document.title=`Jensen Kohlmeyer — ${concepts.find(c=>c[0]===design)[1]}`;
  app.innerHTML=templates[design]();
  if(design==='12'){
    document.title='Jensen Kohlmeyer — Personal index';
    document.querySelector('meta[name="description"]').content='Engineering and mathematics at Purdue. Mathematical work, robotics, circuit simulation, and browser games by Jensen Kohlmeyer.';
    const favicon='<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 32 32"><rect width="32" height="32" rx="5" fill="#174b3d"/><path d="m7 10 7 6-7 6m12 0h7" fill="none" stroke="#eaf292" stroke-width="3"/></svg>';
    document.querySelector('link[rel="icon"]').href='data:image/svg+xml,'+encodeURIComponent(favicon);
  }
  let active=sections.some(([key])=>key===qs.get('tab'))?qs.get('tab'):sections[0][0];
  let mathGroup='greens';
  const items = {
    projects:[
      {n:'01',name:'Aurora',label:'ROBOTICS',copy:'A robotic arm with claw and paddle attachments.',key:'aurora',action:'Explore Aurora'},
      {n:'02',name:'Ohmlet',label:'CIRCUIT SIMULATION',copy:'A 3D breadboard for building and exploring circuits.',key:'ohmlet',action:'Open Ohmlet'}
    ],
    games:[
      {n:'01',name:'Minecraftish',label:'EVERWILD / VOXEL WORLD',copy:'A browser world for building, wandering, and exploring.',key:'minecraftish',action:'Enter the world'},
      {n:'02',name:'Rocket Wake',label:'BROWSER GAME',copy:'Jet skis, open water, and a reason to take a detour.',key:'rocket',action:'Open Rocket Wake'}
    ],
    greens:[
      {n:'47',name:'Green’s #47',label:'COUNTEREXAMPLE',copy:'Counterexample announcement, with help from Astra.',key:'green47',action:'Read the announcement'},
      {n:'51',name:'Green’s #51',label:'ONE-HALF CASE',copy:'Proof and formalization announcement, with Astra.',key:'green51',action:'Read the announcement'}
    ]
  };
  const titles={about:['About me',''],math:['Mathematics','Following a few open questions.'],projects:['Projects','Things I’ve been making.'],games:['Games','Worlds you can step into.']};
  const card = item => out(item.key,`<span class="item-number">${item.n}</span><div class="item-main"><span class="item-label">${item.label}</span><h3>${item.name}</h3><p>${item.copy}</p><span class="item-action">${item.action} ↗</span></div><span class="item-arrow" aria-hidden="true">↗</span>`,'collection-item');
  function render(){
    document.querySelectorAll('[data-section]').forEach(button=>{const yes=button.dataset.section===active;button.setAttribute('aria-selected',yes);button.tabIndex=yes?0:-1;});
    document.querySelectorAll('[data-path]').forEach(node=>node.textContent=active);
    const content=document.getElementById('collection-panel');
    content.setAttribute('aria-labelledby','tab-'+active);
    content.dataset.section=active;
    const subnav=active==='math'?`<div class="math-tabs" role="tablist" aria-label="Mathematics collections"><button type="button" role="tab" id="tab-greens" aria-selected="${mathGroup==='greens'}" aria-controls="math-results" tabindex="${mathGroup==='greens'?0:-1}" data-math="greens">Green’s</button><button type="button" role="tab" id="tab-erdos" aria-selected="${mathGroup==='erdos'}" aria-controls="math-results" tabindex="${mathGroup==='erdos'?0:-1}" data-math="erdos">Erdős</button></div>`:'';
    let contents;
    if(active==='about'){
      contents=`<div class="about-content"><p class="about-lead">I study engineering and mathematics at Purdue.</p><div class="about-detail"><p>I work on mathematical problems and build interactive projects for the web.</p><p>Here you’ll find my work on Green’s and Erdős problems, projects like Aurora and Ohmlet, and the games I’m making.</p></div></div>`;
    }else if(active==='math'&&mathGroup==='erdos'){
      contents=`<div class="erdos-collection"><div class="erdos-heading"><span class="item-label">ERDŐS PROBLEMS</span><h3>Questions on my radar.</h3><p>Mathematical work listed in my X bio.</p></div><div class="problem-numbers">${['14','96','97','196','272','314(i)','944'].map(n=>`<span>#${n}</span>`).join('')}</div>${out('x','Follow the work on X ↗','erdos-link')}</div>`;
    }else{contents=`<div class="collection-items">${items[active==='math'?'greens':active].map(card).join('')}</div>`;}
    content.innerHTML=`<div class="collection-heading${active==='about'?' about-heading':''}"><div><span class="eyebrow">${active==='math'?'01 / QUESTIONS':active==='projects'?'02 / CONSTRUCTIONS':'03 / PLAY'}</span><h2>${titles[active][0]}<span class="heading-period">.</span></h2><p>${titles[active][1]}</p></div>${subnav}</div>${active==='math'?`<div role="tabpanel" id="math-results" aria-labelledby="tab-${mathGroup}" tabindex="0">${contents}</div>`:contents}${active==='math'&&mathGroup==='greens'?`<div class="collection-note">SEPTEMBER 2026 <span>Also exploring Green’s #15.</span>${out('x','Profile & updates ↗')}</div>`:''}`;
    content.querySelectorAll('[data-math]').forEach(button=>button.addEventListener('click',()=>{mathGroup=button.dataset.math;render();document.getElementById('tab-'+mathGroup).focus({preventScroll:true});}));
    bindArrows(content.querySelector('.math-tabs'));
    const u=new URL(location.href);u.searchParams.set('tab',active);history.replaceState(null,'',u);
  }
  function choose(section){active=section;render();}
  function bindArrows(tablist){if(!tablist)return;tablist.addEventListener('keydown',e=>{const buttons=[...tablist.querySelectorAll('[role="tab"]')];let index=buttons.indexOf(document.activeElement);if(index<0)return;if(['ArrowRight','ArrowDown','ArrowLeft','ArrowUp','Home','End'].includes(e.key)){e.preventDefault();if(e.key==='Home')index=0;else if(e.key==='End')index=buttons.length-1;else index=(index+(['ArrowRight','ArrowDown'].includes(e.key)?1:-1)+buttons.length)%buttons.length;buttons[index].click();const id=buttons[index].id;document.getElementById(id)?.focus({preventScroll:true});}});}
  document.querySelectorAll('[data-section]').forEach(button=>button.addEventListener('click',()=>choose(button.dataset.section)));
  bindArrows(document.querySelector('.category-tabs'));
  document.querySelector('.command-form').addEventListener('submit',event=>{
    event.preventDefault();const input=document.getElementById('command-input');const raw=input.value.trim().toLowerCase();const command=raw.replace(/^cd\s+/, '').replace(/\/$/,'');input.value='';const response=document.querySelector('.command-response');
    if(sections.some(([key])=>key===command)){choose(command);response.textContent='Opened ~/'+command+'/';}
    else if(['greens','green','erdos','erdős'].includes(command)){mathGroup=command.startsWith('green')?'greens':'erdos';choose('math');response.textContent='Opened ~/math/'+mathGroup+'/';}
    else if(command==='clear'){response.textContent='';}
    else if(command==='whoami'||command==='about'){if(design==='12')choose('about');response.textContent='Jensen Kohlmeyer · Engineering and mathematics at Purdue.';}
    else{response.textContent=(command==='help'?'Commands: ':'Try: ')+(design==='12'?'about · ':'')+'math · projects · games · greens · erdos · whoami · clear';}
  });
  render();
})();
