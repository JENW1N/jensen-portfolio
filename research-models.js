(() => {
  'use strict';
  const data=window.ResearchData;
  const gold='#e5edab',teal='#70a8a8',copper='#cba976',dim='#42665a';
  const dot=(x,y,color=gold,size=3)=>({x,y,z:0,color,size,node:true});
  const label=(text,x,y,dy=0)=>({text,x,y,dy});
  const select=(key,text,options)=>`<label>${text}<select data-control="${key}">${options.map(([v,t])=>`<option value="${v}">${t}</option>`).join('')}</select></label>`;
  function line(points,a,b,color=dim,size=.8) {
    const steps=Math.ceil(Math.hypot(b[0]-a[0],b[1]-a[1])*35);
    for(let k=1;k<steps;k++)points.push({...dot(a[0]+(b[0]-a[0])*k/steps,a[1]+(b[1]-a[1])*k/steps,color,size),edge:true});
  }
  function tree(state,key) {
    const row=data.trees[key][Number(state.example)||0],points=[],labels=[];
    row.edges.forEach(([a,b],i)=>{
      line(points,row.points[a],row.points[b],teal,1);
      if(state.labels!=='vertices') {
        const x=(row.points[a][0]+row.points[b][0])/2,y=(row.points[a][1]+row.points[b][1])/2;
        // Offset edge labels perpendicular to their edge, away from its dots.
        const dx=row.points[b][0]-row.points[a][0],dy=row.points[b][1]-row.points[a][1],norm=Math.hypot(dx,dy);
        labels.push({...label(String(row.weights[i]),x-dy/norm*.14,y+dx/norm*.14),color:copper});
      }
    });
    row.points.forEach(([x,y],i)=>{points.push(dot(x,y,gold,5));labels.push({...label(String(row.labels[i]),x,y,y>=0?-14:21),color:gold});});
    return {points,labels,flat:true,fit:{width:3.7,height:3.1},note:`q = ${row.q} edges; five leaves. Vertex labels: ${row.labels.join(', ')}. Sorted edge differences: ${[...row.weights].sort((a,b)=>a-b).join(', ')}. Each label and each difference occurs once. Exact finite example; layout is schematic.`};
  }
  Object.assign(window.MathModels,{
    carmichael1057(state={}) {
      const row=data.carmichael.examples.find(r=>r.n===Number(state.number))||data.carmichael.examples[0];
      const points=[],X=n=>-1.27+(Math.log10(n)-Math.log10(500))/(6-Math.log10(500))*2.54;
      const Y=rank=>-.78+Math.log10(rank)/Math.log10(50)*1.65;
      const labels=[label('C(x)',-1.38,1.19),label('10³',X(1000),-1.05),label('10⁴',X(10000),-1.05),label('10⁵',X(100000),-1.05),label('10⁶',X(1000000),-1.05)];
      [1,5,10,20,40].forEach(rank=>{line(points,[-1.27,Y(rank)],[1.27,Y(rank)],dim,.6);labels.push(label(String(rank),-1.5,Y(rank)));});
      [1000,10000,100000,1000000].forEach(n=>line(points,[X(n),-.78],[X(n),.87],dim,.6));
      data.carmichael.values.forEach((n,i)=>points.push(dot(X(n),Y(i+1),n===row.n?copper:gold,n===row.n?6:2.8)));
      return {points,labels,flat:true,fit:{width:3.85,height:3.1},note:`${row.n} = ${row.factors.join(' × ')} is squarefree and composite. Each p − 1 divides n − 1 = ${row.n-1}; quotients: ${row.quotients.join(', ')}. Korselt’s criterion certifies this Carmichael number. There are exactly 43 below 10⁶. Logarithmic axes; these finite values do not establish exponent-one growth.`};
    },
    quarticMinimal(state={}) {
      const curved=state.surface!=='affine',points=[];
      for(let i=0;i<=36;i++)for(let j=0;j<=36;j++) {
        const x=-1+2*i/36,y=-1+2*j/36,z=curved?x**4+y**4:.2*x-.15*y;
        points.push(dot(.85*x-.65*y,.28*x+.35*y+.65*z-.4,curved?((i===18||j===18)?copper:gold):teal,(i%6===0||j%6===0)?1.5:.8));
      }
      const labels=[label(curved?'z = x⁴ + y⁴':'z = 0.2x − 0.15y',0,1.4),label(curved?'M u(1, 0) = 12 ≠ 0':'M u = 0 everywhere',0,-1.25)];
      return {points,labels,flat:true,fit:{width:3.7,height:3.3},note:curved?'For u = x⁴ + y⁴, at (1,0): ∇u = (4,0), Δu = 12 and ∇uᵀ Hess(u) ∇u = 192. Thus M u = (1+16)·12 − 192 = 12. This quartic surface is not minimal. Fixed isometric projection over [−1,1]².':'Every affine function has zero Hessian and therefore M u = 0. This two-dimensional example is z = 0.2x − 0.15y; the theorem covers all domain dimensions. Fixed isometric projection over [−1,1]².'};
    },
    twoEntryRunner(state={}) {
      const row=data.runners[Number(state.example)||0],points=[],labels=[];
      const xy=(t,r=1)=>[r*Math.sin(2*Math.PI*t),r*Math.cos(2*Math.PI*t)];
      for(let k=0;k<160;k++)points.push(dot(...xy(k/160),dim,.85));
      for(let k=0;k<=50;k++)points.push(dot(...xy(row.valueFloat*k/50,1.07),gold,1.7));
      const clusters=new Map();
      row.positions.forEach((t,i)=>{const key=t.toFixed(10);if(!clusters.has(key))clusters.set(key,{t,speeds:[]});clusters.get(key).speeds.push(row.speeds[i]);});
      clusters.forEach(({t,speeds})=>{points.push(dot(...xy(t),row.inserted.some(v=>speeds.includes(v))?copper:teal,5));const [x,y]=xy(t,1.24);labels.push(label(speeds.join(' · '),x,y));});
      points.push(dot(0,1,gold,6));labels.push(label('0',0,1.25));
      labels.push(label('t = '+row.time,0,.12),label('ML = '+row.value,0,-.15));
      const windows=row.windows.map(w=>`[${w.left}, ${w.right}): ${w.coprimeWitnesses.length?'coprime witness '+w.coprimeWitnesses[0]+' for r = '+w.r:'no integer coprime to '+w.r}`).join('; ');
      return {points,labels,flat:true,fit:{width:3.6,height:3.25},note:`Speeds {${row.speeds.join(', ')}}. Exact maximum ML = ${row.value}, attained at t = ${row.time}. ${row.removed.length?`Replaced ${row.removed.join(', ')} by ${row.inserted.join(', ')}; ML > 1/${row.n}, so this example is not tight. ${windows}.`:'The canonical configuration is tight: ML = 1/n.'} Labels denote speeds, and coincident positions share one marker.`};
    },
    graceful43:(state={})=>tree(state,'source10'),
    graceful333:(state={})=>tree(state,'source11'),
    minimalDimensionEight() {
      const points=[],labels=[];
      for(let k=0;k<=150;k++)points.push(dot(-1.35+2.7*k/150,-.05,dim,.8));
      for(let i=2;i<=5;i++) {
        const x=(i-3.5)*.9;points.push(dot(x,-.05,i===3||i===4?gold:teal,5));labels.push(label(String(i),x,-.29));
      }
      for(let k=1;k<65;k++){const x=-.45+.9*k/65;points.push(dot(x,.34,copper,1.5));}
      // Open endpoints of the forbidden interval.
      for(const x of [-.45,.45])for(let k=0;k<20;k++)points.push(dot(x+.06*Math.cos(k*Math.PI/10),.34+.06*Math.sin(k*Math.PI/10),copper,1));
      labels.push(label('3 < d < 4',0,.73),label('no integer degree',0,1.02),label('d ∈ ℤ',0,-.81));
      return {points,labels,flat:true,fit:{width:3.8,height:3.1},note:'The written argument’s nonlinear case forces an integer degree d with 3 < d < 4. No such integer exists, leaving the affine case. This is a schematic of the degree obstruction; the formal development uses calibrated rigidity and dimension induction.'};
    }
  });
  Object.assign(window.MathControls,{
    carmichael1057:()=>select('number','Inspect a number',data.carmichael.examples.map(r=>[r.n,String(r.n)])),
    quarticMinimal:()=>select('surface','Surface',[['quartic','Quartic counterexample'],['affine','Affine plane']]),
    twoEntryRunner:()=>select('example','Speeds',[[0,'Canonical · n = 6'],[1,'Replace 3, 4 → 6, 8'],[2,'Replace 4, 6 → 8, 12'],[3,'Replace 6, 8 → 12, 16']]),
    graceful43:()=>select('example','Tree',[[0,'Six edges'],[1,'Eight edges']])+select('labels','Show',[["both","Vertices + edges"],["vertices","Vertex labels"]]),
    graceful333:()=>select('example','Tree',[[0,'Seven edges'],[1,'Nine edges']])+select('labels','Show',[["both","Vertices + edges"],["vertices","Vertex labels"]])
  });
})();
