(() => {
 'use strict';
 const D=window.MathData,C=['#e5edab','#70a8a8','#cba976','#91bfa0'],dim='#42665a',tau=Math.PI*2;
 const dot=(x,y,color=C[0],size=3)=>({x,y,z:0,color,size,node:true});
 const graph=(vertices,edges,labels=[])=>{const points=vertices.map((p,i)=>dot(p[0],p[1],C[i%2],3.6));for(const [a,b]of edges){const p=vertices[a],q=vertices[b];const n=Math.ceil(Math.hypot(q[0]-p[0],q[1]-p[1])*28);for(let j=1;j<n;j++){const t=j/n;points.push({...dot(p[0]*(1-t)+q[0]*t,p[1]*(1-t)+q[1]*t,'#91bfa0',.65),edge:true});}}return{points,labels:labels.map((text,i)=>({text,x:vertices[i][0],y:vertices[i][1],dy:vertices[i][1]>0?-17:23})),flat:true};};
 const circle=n=>Array.from({length:n},(_,i)=>[Math.sin(tau*i/n)*1.03,Math.cos(tau*i/n)*1.03]);
 const bin=n=>n.toString(2).padStart(3,'0');
 const cube=()=>Array.from({length:8},(_,i)=>[(i&1?1:-1)*.66+(i&4?.28:-.28),(i&2?1:-1)*.64+(i&4?.28:-.28)]);
 const cubeEdges=()=>Array.from({length:8},(_,i)=>[1,2,4].filter(b=>!(i&b)).map(b=>[i,i|b])).flat();
 const labels=(items)=>items.map(([text,x,y])=>({text,x,y,dy:0}));
 function scatter(values,colors){const points=values.map((p,i)=>dot(p[0],p[1],colors?colors[i]:C[0],2.5));return{points,flat:true,labels:[]};}
 window.MathModels={
 math96(s={}){const d=D.math96,v=s.view||'incidence';if(v==='true-scale'){const points=[];for(const p of d.seed)for(const r of d.subsetProducts){const x=Number(p.x),y=Number(p.y),a=Number(r.real),b=Number(r.imag);points.push(dot((x*a-y*b)*2,(x*b+y*a)*2,p.class==='L'?C[0]:C[1],1.6));}return{points,flat:true,labels:labels([['(0, +½)',.6,1],['(0, −½)',.6,-1],['uniform Euclidean scale',0,0]]),note:'2,048 plotted vertices overlap at screen resolution. Both axes share the same scale; the two arcs are only about 10⁻⁸ units wide.'};}
 if(v==='lenses'){const points=d.seed.map(p=>{const l=p.seedLens;return dot(l.xOverEpsilon/95,(l.yDisplacementOverEpsilonSquared/(p.class==='L'?23438:9074.5))*.85,p.class==='L'?C[0]:C[1],4);});const chosen=d.seed[Number(s.seed||0)];points[chosen.id].size=6;const selectedLabel={text:chosen.label,x:points[chosen.id].x,y:points[chosen.id].y,dy:-17};return{points,flat:true,labels:[...labels([['R seeds',-.92,1.1],['L seeds',.92,1.1]]),selectedLabel],note:'Anisotropic coordinate lenses: x/ε horizontally; (y+½)/ε² for L, (y−½)/ε² for R vertically. L range 0…23,438; R range −9,074.5…0. Distances and angles are not preserved. Selected '+chosen.label+': x/ε='+chosen.seedLens.xOverEpsilon+', vertical coordinate='+chosen.seedLens.yDisplacementOverEpsilonSquared+'.'};}
 if(v==='rotations'){return{points:d.subsetProducts.map(p=>dot(-1.4+p.angleScaled1e21/1.2070477741895562*2.8,0,C[0],2)),flat:true,labels:labels([['0',-1.4,-.4],['1.207',1.35,-.4],['angle × 10²¹',0,.6]]),note:'All 256 subset-rotation angles, magnified by 10²¹. The smallest certified separation is greater than 5.31 × 10⁻²⁷ radians; some dots still overlap.'};}
 const g=graph([[-1.08,.82],[-.36,.82],[.36,.82],[1.08,.82],[-1.08,-.65],[-.36,-.65],[.36,-.65],[1.08,-.65]],d.incidenceEdges.map(e=>[e.left,e.right]),['1','5','25','125','1,25','1,125','5,25','5,125']);g.points.slice(0,8).forEach((p,i)=>{p.color=i<4?C[0]:C[1];p.size=i===Number(s.seed||0)?6:3.6;});g.note='Exact incidence structure: 8 seeds and 8 edges. Positions are arranged for readability. Tiny rotations turn the selected incidences into exact unit pairs.';return g;},
 erdos97(s={}){
  const d=D.erdos97,k=Math.max(0,Math.min(34,Number(s.seed)||0)),neighbors=d.neighbors[k];
  const positions=d.vertices.map((v,i)=>{const n=i%35;return[(i<35?-1.27:.55)+(n%5)*.18,.84-Math.floor(n/5)*.28];});
  const g=graph(positions,neighbors.map(n=>[k,n]));
  g.points.slice(0,70).forEach((p,i)=>{p.color=i===k?C[0]:neighbors.includes(i)?C[2]:dim;p.size=i===k?6.2:neighbors.includes(i)?5.2:2.1;});
  g.labels=labels([['35 three-subsets',-.9,1.18],['35 four-subsets',.9,1.18],['S = '+d.vertices[k].label,0,-1.18]]);
  g.note=`S=${d.vertices[k].label} is contained in ${neighbors.map(i=>d.vertices[i].label).join(', ')}. Four highlighted incidences; the full graph has 70 vertices and 140 edges, with degree 4 at every vertex. Layout is schematic.`;
  return g;
 },
 green47(s={}){const set=s.view==='quadratic'?D.green47.quadraticResidues:D.green47.obstruction;const verts=circle(11),g=graph(verts,[],Array.from({length:11},(_,i)=>String(i)));g.points.forEach((p,i)=>{p.color=set.includes(i)?(i===2?C[2]:C[0]):dim;p.size=set.includes(i)?5.5:2;});for(let i=0;i<220;i++){const a=i*tau/220;g.points.push(dot(Math.sin(a)*1.03,Math.cos(a)*1.03,dim,.65));}g.note=s.view==='quadratic'?'Q={0,1,3,4,5,9}. Six quadratic residues modulo 11.':'T={1,2,3,4,5,9}. M₁=2, M₂=4, while 2M₁²=8 (mod 11): the quadratic-image identity fails.';return g;},
 green51(s={}){const a=Number(s.a||0),b=Number(s.b||1),sum=a^b,g=graph(cube(),cubeEdges(),Array.from({length:8},(_,i)=>bin(i)));g.points.slice(0,8).forEach((p,i)=>{p.color=i===sum?C[2]:i<4?C[0]:i===7?dim:C[1];p.size=i===sum?7:i===7?2:4;});g.note=`${bin(a)} ⊕ ${bin(b)} = ${bin(sum)}. Gold = H={000,001,010,011}; copper = selected sum. The vertex 111 is absent from A+A.`;return g;},
 green40(s={}){const repaired=s.view!=='seed',g=graph(cube(),cubeEdges(),Array.from({length:8},(_,i)=>bin(i)));g.points.slice(0,8).forEach((p,i)=>{p.color=i===1?(repaired?C[2]:dim):C[0];p.size=i===1&&!repaired?2:4.5;});g.note=repaired?'After adding 001, all 8 syndromes are sums of at most two columns. The code {0000,1111} has covering radius 2.':'Γ={000,010,100,111}; Γ+Γ misses exactly 001, shown dimmed.';return g;},
 green15(s={}){const centered=s.view!=='raw',data=D.green15.points,ys=data.map(p=>centered?p.centered:p.F),min=Math.min(...ys),max=Math.max(...ys);const g=scatter(data.map((p,i)=>[-1.4+p.n/128*2.8,-.9+(ys[i]-min)/(max-min)*1.8]),data.map(p=>C[(p.letter.charCodeAt(0)-97)%4]));g.labels=labels([['n = 0',-1.2,-1.15],['128',1.35,-1.15],[centered?'F(n) − 63n':'F(n)',0,1.17]]);g.note=`129 exact points; vertical range ${min}…${max}. ${centered?'The affine shear preserves three-term arithmetic progressions.':'Unmodified graph values with independently scaled display axes.'}`;return g;},
 erdos108(s={}){const d=D.erdos108,k=Number(s.edge||0),verts=circle(10),g=graph(verts,d.edges,d.arcs.map(p=>p.join('→')));g.points.slice(0,10).forEach((p,i)=>{p.color=C[d.coloring[i]];p.size=d.edges[k].includes(i)?7:3.5;});const [a,b]=d.edges[k];g.note=`${d.arcs[a].join('→')} followed by ${d.arcs[b].join('→')} gives one arc-graph edge. 10 vertices, 10 edges, 0 triangles, chromatic number 3.`;return g;},
 erdos10(){const bits=D.erdos10.binaryNMinus2;const points=[...bits].map((b,i)=>dot((i%10-4.5)*.27,.65-Math.floor(i/10)*.62,b==='1'?C[0]:dim,b==='1'?5:2));const ls=[...bits].map((b,i)=>({text:b,x:(i%10-4.5)*.27,y:.65-Math.floor(i/10)*.62,dy:20}));return{points,labels:ls,flat:true,note:'N−2 = 1,117,175,144. Read left to right, row by row: 31 binary digits, 15 ones. Exhaustive remainder checks also rule out all other prime choices with ≤3 powers.'};},
 erdos18b(s={}){const d=D.erdos18b,n=Number(s.target||97),row=d.minimumRepresentations[n],verts=d.divisors.map((_,i)=>[(i%4-1.5)*.65,.92-Math.floor(i/4)*.58]);const g=graph(verts,[],d.divisors.map(String));g.points.forEach((p,i)=>{p.color=row.summands.includes(d.divisors[i])?C[0]:dim;p.size=row.summands.includes(d.divisors[i])?6:2.5;});g.note=`${n} = ${row.summands.length?row.summands.join(' + '):'0 (empty sum)'}. Minimum: ${row.summands.length} distinct divisors. The worst minimum over 0…120 is 4.`;return g;},
 erdos354(s={}){const d=D.erdos354,n=Number(s.target||97),rep=d.representationsThrough100[n],pts=[],ls=[];d.sequences.forEach((seq,k)=>seq.forEach((v,i)=>{const chosen=rep.terms.some(t=>t[0]===k&&t[1]===i);pts.push(dot(-1.3+i*.43,k?-.55:.65,chosen?C[k]:dim,chosen?6:2.5));ls.push({text:String(v),x:-1.3+i*.43,y:k?-.55:.65,dy:24});}));return{points:pts,labels:ls,flat:true,note:`${n} = ${rep.terms.map(t=>t[2]).join(' + ')||'0 (empty sum)'}. Top row: ⌊2ⁿ√2⌋. Bottom row: ⌊2ⁿ√3⌋. Each indexed term is used at most once.`};},
 erdos14(s={}){const d=D.erdos14,n=Number(s.target||4),pts=[],ls=[];d.sums.slice(1).forEach(p=>{const x=-1.38+(p.n-1)/23*2.76;for(let j=0;j<Math.max(1,p.count);j++)pts.push(dot(x,-.5+j*.4,p.n===n?C[2]:p.count===0?dim:p.count===1?C[0]:C[1],p.count===0?1.7:4));if(p.n%4===0)ls.push({text:String(p.n),x,y:-.88,dy:0});});const row=d.sums[n];return{points:pts,labels:ls,flat:true,note:`n=${n}: ${row.pairs.length?row.pairs.map(p=>p.join('+')).join(' = '):'no representation'}. rₐ(${n})=${row.count}; Eₐ(24)=10. One stacked dot per representation; dim dots mark zero.`};},
 erdos196(s={}){const d=D.erdos196,level=Number(s.depth||4),count=1<<level,rev=i=>parseInt(i.toString(2).padStart(level,'0').split('').reverse().join(''),2);const points=[],ls=[];for(let i=0;i<count;i++){const val=rev(i),x=-1.35+i/(count-1)*2.7,y=-.8+val/(count-1)*1.6;points.push(dot(x,y,C[val%2],4));if(level<=3||i%2===0)ls.push({text:String(val),x,y,dy:-15});}return{points,labels:ls,flat:true,note:`Position along x; value along y. Binary residue order modulo ${count}: ${Array.from({length:count},(_,i)=>rev(i)).join(', ')}. This finite ingredient is not the full infinite permutation.`};},
 erdos272(s={}){const d=D.erdos272,a=Number(s.a||0),b=Number(s.b||1),A=d.family[a],B=d.family[b],intersection=A.filter(v=>B.includes(v)),points=[],ls=[];d.family.forEach((set,i)=>{const block=i<11?0:1,row=i%11;for(let n=1;n<=7;n++){const x=-1.45+block*1.65+(n-1)*.18,y=.95-row*.18;points.push(dot(x,y,set.includes(n)?(i===a?C[0]:i===b?C[2]:n===4?C[1]:'#91bfa0'):dim,(i===a||i===b)&&set.includes(n)?4:1.8));}});ls.push(...labels([['1 … 7',-.9,1.17],['1 … 7',.75,1.17]]));return{points,labels:ls,flat:true,note:`A={${A.join(',')}}; B={${B.join(',')}}; A∩B={${intersection.join(',')}}. All 22 sets contain 4. ${a===b?'The same set is selected twice; the pairwise condition applies only to distinct members.':'These distinct sets intersect in one or two elements.'}`};},
 erdos944(s={}){const d=D.erdos944,v=Number(s.vertex||0),g=graph(circle(13),d.edges.filter(e=>!e.includes(v)),Array.from({length:13},(_,i)=>String(i)));g.points.slice(0,13).forEach((p,i)=>{p.color=i===v?dim:C[d.punctures[v].colors[i]];p.size=i===v?2:5;});g.note=`Vertex ${v} removed; every remaining edge joins different colors under cᵥ(u)=((u−v) mod 13) mod 3. This small ingredient is not edge-resilient.`;return g;},
 erdos859(s={}){
  const d=D.erdos859,max=d.maxTarget,t=Math.max(1,Math.min(max,Number(s.target)||13)),row=d.targets[t-1];
  const q=([a,b])=>b===1?String(a):a+'/'+b,num=([a,b])=>a/b,ps='{'+d.primeSet.join(', ')+'}';
  if(s.view==='densities'){
   const pts=[],ls=[];
   d.targets.forEach((r,i)=>{const x=-1.32+i/(max-1)*2.64,sel=r.t===t;pts.push(dot(x,-.95+num(r.density)*1.85,sel?C[2]:C[0],sel?6.5:4));pts.push(dot(x,-.95+num(r.bound)*1.85,sel?C[2]:C[1],sel?6:3.2));if(r.t===1||r.t%4===0)ls.push({text:String(r.t),x,y:-1.04,dy:0});});
   ls.push(...labels([['1',-1.45,.9],['0',-1.45,-.95],['d(t)',-1.06,1.08]]));
   return{points:pts,labels:ls,flat:true,note:`Exact rational values for t = 1…${max}. Gold: d(t). Teal: the Proposition 2.3 lower bound from P = ${ps}. At t = ${t}, ${q(row.bound)} ≤ d(${t}) = ${q(row.density)}. Both series are exact finite computations; twenty-four values carry no information about the t → ∞ lower limit.`};
  }
  const lit=new Set(row.lit),rank=i=>(i&1)+(i>>1&1)+(i>>2&1)+(i>>3&1),tier=[[],[],[],[],[]];
  for(let i=0;i<16;i++)tier[rank(i)].push(i);
  const verts=[];tier.forEach((ids,k)=>ids.forEach((id,j)=>{verts[id]=[(j-(ids.length-1)/2)*(k===2?.45:.54),-.9+k*.45];}));
  const edges=[];
  for(let i=0;i<16;i++)for(const b of[1,2,4,8])if(!(i&b))edges.push([i,i|b]);
  const g=graph(verts,edges,d.subsets.map(x=>String(x.n)));
  g.points.slice(0,16).forEach((p,i)=>{const on=lit.has(i),pick=i===row.example.subset;p.color=pick?C[2]:on?C[0]:dim;p.size=pick?7.5:on?5.8:2.2;});
  const low=row.lit.filter(i=>!row.lit.some(j=>j!==i&&(j&i)===j)).map(i=>d.subsets[i].n).sort((a,b)=>a-b);
  g.note=`t = ${t}. ${row.lit.length} of the 16 divisibility patterns on ${ps} already represent ${t} as a sum of distinct divisors. Their exact mass ${q(row.bound)} ≈ ${num(row.bound).toFixed(6)} is a lower bound for d(${t}) = ${q(row.density)} ≈ ${num(row.density).toFixed(6)}. Copper: n = ${row.example.n}, ${t} = ${row.example.summands.join(' + ')}. Rows are |T| = 0…4 and each edge adds one prime; by Lemma 2.2 the lit set is closed upward, so it is determined by its minimal patterns ${low.join(', ')}.`;
  return g;
 },
 erdos1062(s={}){
  const d=D.erdos1062,max=d.maxN,n=Math.max(1,Math.min(max,Number(s.n)||270)),view=s.view||'grid';
  const gridAt=x=>{let g=d.grids[0];for(const r of d.grids){if(r.s<=x)g=r;else break;}return g;};
  const mesh=pts=>{const at=new Map(pts.map((p,i)=>[p[0]+':'+p[1],i])),e=[];pts.forEach(([a,b],i)=>{const r=at.get((a+1)+':'+b),u=at.get(a+':'+(b+1));if(r!==undefined)e.push([i,r]);if(u!==undefined)e.push([i,u]);});return e;};
  if(view==='ratio'){
   const lo=.64,hi=1,Y=r=>-1+(Math.min(hi,Math.max(lo,r))-lo)/(hi-lo)*1.95,c=Number(d.c.digits.slice(0,12)),pts=[],ls=[];
   for(let x=-1.42;x<=1.42;x+=.04)pts.push(dot(x,Y(c),dim,.9));
   d.f.forEach(([f,,loss],i)=>{const k=i+1,x=-1.4+(k-1)/(max-1)*2.8,sel=k===n;pts.push(dot(x,Y(f/k),sel?C[2]:loss?C[1]:C[0],sel?6.5:2.1));});
   ls.push(...labels([['n = 1',-1.3,-1.14],[String(max),1.38,-1.14],['f(n)/n',0,1.12],['1',-1.58,Y(1)],['c = '+d.c.digits.slice(0,7),1.28,Y(c)-.16]]));
   const [f,sum,loss]=d.f[n-1],brute=n<=d.bruteForceLimit;
   return{points:pts,labels:ls,flat:true,note:`n = ${n}: f(${n}) = ${f}${loss?` = ${sum} − ${loss}`:''}. Over m ≤ n with (m, 6) = 1, Σ R(n/m) = ${sum}${loss?`, and the forced loss of Lemma 3.1 at m = 1 removes ${loss} because ${n} ∈ B`:', and no n/m lies in B, so nothing is lost'}. f(n)/n = ${(f/n).toFixed(6)} against c = ${d.c.digits.slice(0,10)}…; the trivial set (n/3, n] gives ⌈2n/3⌉ = ${Math.ceil(2*n/3)}. The value is pinned exactly by an upper bound summing exhaustive class maxima and a fork-free set of that size from the Section 4 construction${brute?`; brute force over all fork-free subsets of {1, …, ${n}} agrees, and one extremal set is {${d.fSets[n].join(', ')}}`:''}. Teal marks the n with a forced loss. ${max} values say nothing about the limit.`};
  }
  if(view==='loss'){
   const row=d.pairs.find(p=>n>=p.lo&&n<p.hi),L=gridAt(row.s1),Rg=row.s2?gridAt(row.s2):null,lp=L.points,rp=Rg?Rg.points:[];
   const gap=1.6,cols=(L.aMax+1)+(rp.length?Rg.aMax+gap:0),sx=Math.min(.5,3.9/cols),sy=Math.min(.42,1.75/Math.max(1,L.bMax)),x0=-(cols-1)*sx/2;
   const lv=lp.map(([a,b])=>[x0+a*sx,(b-L.bMax/2)*sy]),rv=rp.map(([a,b])=>[x0+(L.aMax+gap+a)*sx,(b-L.bMax/2)*sy]);
   const verts=[...lv,...rv],g=graph(verts,[...mesh(lp),...mesh(rp).map(([i,j])=>[i+lp.length,j+lp.length])],[]);
   const lit=new Set([...row.left,...row.right.map(i=>i+lp.length)]),hot=new Set(row.forced?[...row.forced.left,...row.forced.right.map(i=>i+lp.length)]:[]);
   g.points.slice(0,verts.length).forEach((p,i)=>{const on=lit.has(i),h=hot.has(i);p.color=h?C[2]:on?C[0]:dim;p.size=h?(on?7.5:4.2):on?5.4:2;});
   g.labels=[];verts.forEach((v,i)=>{if(!lit.has(i)&&!hot.has(i))return;const src=i<lp.length?lp[i]:rp[i-lp.length];g.labels.push({text:String(i<lp.length?src[2]:5*src[2]),x:v[0],y:v[1],dy:src[0]%2?-13:22});});
   g.labels.push(...labels([['S(n)',(lv[0][0]+lv[lv.length-1][0])/2,1.42],...(rp.length?[['5 · S(n/5)',(rv[0][0]+rv[rv.length-1][0])/2,1.42]]:[])]));
   const t5=Math.floor(n/5);let j=0;while(4**(j+1)<=n)j++;
   g.note=row.inB?`n = ${n} lies in B: 10·3^${row.forced.b} ≤ n < 12·3^${row.forced.b} and 4^${j} ≤ n < 5·4^${j-1}. Alone, S(${n}) holds R = ${row.RL} and 5·S(${t5}) holds R = ${row.RR}; together they hold only ${row.max} = ${row.RL} + ${row.RR} − 1 (exhaustive). Every largest fork-free subset of S(${n}) contains ${row.forced.values[0]} and ${row.forced.values[1]}, every largest fork-free subset of S(${t5}) contains ${row.forced.values[0]}, so 5·S(${t5}) needs ${row.forced.values[2]}; but ${row.forced.values[0]} divides both ${row.forced.values[1]} and ${row.forced.values[2]}. Copper: the three forced elements. ${row.leftFull?'The lit maximum keeps S(n) whole and drops one element on the right, as the construction assigns each loss to the upper layer 5m.':'The lit set is one maximum of the union.'}`
    :`n = ${n} is not in B. S(${n}) holds R = ${row.RL}${rp.length?` and 5·S(${t5}) holds R = ${row.RR}; a fork-free subset of the union attains ${row.max} = ${row.RL} + ${row.RR}`:`; n/5 < 1, so the class 5·S(n/5) is empty and the union is S(n) itself`} (exhaustive), so nothing is lost between the classes m and 5m here${n<270?`. The first loss appears at n = 270`:`. The next B interval begins at 65,610`}.${rp.length?' Same (a, b) in the two blocks differ by the factor 5; edges double or triple.':''}`;
   return g;
  }
  const g0=gridAt(n),pts=g0.points,sx=Math.min(.55,2.75/Math.max(1,g0.aMax)),sy=Math.min(.5,1.75/Math.max(1,g0.bMax));
  const g=graph(pts.map(([a,b])=>[(a-g0.aMax/2)*sx,(b-g0.bMax/2)*sy]),mesh(pts),pts.map(p=>String(p[2])));
  const lit=new Set(g0.chosen),corner=new Set(g0.corners);
  g.points.slice(0,pts.length).forEach((p,i)=>{p.color=corner.has(i)?C[2]:lit.has(i)?C[0]:dim;p.size=corner.has(i)?7.5:lit.has(i)?5.4:2.2;});
  g.labels.forEach(l=>{l.dy=22;});
  g.labels.push(...labels([['2ᵃ across · 3ᵇ up',1.05,-1.27]]));
  const odd=g0.aStar%2;
  g.note=`n = ${n}: S(${n})${g0.s===n?'':` = S(${g0.s})`} has ${pts.length} points 2ᵃ3ᵇ. Its largest fork-free subset has R(${n}) = ⌊a*/2⌋ + b* + 1 + [a* odd]·δ = ${Math.floor(g0.aStar/2)} + ${g0.bStar} + 1 + ${odd?g0.delta:0} = ${g0.R} elements, equivalently 1 + ⌊log₄ n⌋ + ⌊log₃ n⌋ + 1_E(n) = 1 + ${Math.floor(g0.aStar/2)} + ${g0.bStar} + ${g0.inE}; exhaustive search agrees and finds ${g0.maxima} maximum configuration${g0.maxima===1?'':'s'}. Copper: the maximal elements, one in every ${odd?'odd':'even'} column a, at height ⌊log₃(n/2ᵃ)⌋. Each rectangle between consecutive corners holds its corner plus an antichain, so the deficits of Lemma 2.1 all vanish or equal ½.`;
  return g;
 }
 };
 const select=(key,label,options)=>`<label>${label}<select data-control="${key}">${options.map(([v,t])=>`<option value="${v}">${t}</option>`).join('')}</select></label>`;
 const range=(key,label,min,max,value)=>`<label class="range-control">${label}<input data-control="${key}" type="range" min="${min}" max="${max}" value="${value}"></label>`;
 const nums=(n,start=0)=>Array.from({length:n},(_,i)=>[i+start,String(i+start)]);
 window.MathControls={
 math96:()=>select('view','View',[['incidence','Incidence graph'],['true-scale','True-scale geometry'],['lenses','Magnified seed coordinates'],['rotations','256 subset rotations']])+select('seed','Seed',D.math96.seed.map(p=>[p.id,p.label])),
 erdos97:()=>select('seed','Three-element seed',D.erdos97.vertices.slice(0,35).map(v=>[v.index,v.label])),
 green47:()=>select('view','Residue set',[['obstruction','Replace 0 with 2'],['quadratic','Original squares']]),
 green51:()=>select('a','First vector',[0,1,2,4].map(n=>[n,bin(n)]))+select('b','Second vector',[1,0,2,4].map(n=>[n,bin(n)])),
 green40:()=>select('view','Construction',[['seed','Seed sumset'],['repaired','Add the missing column']]),
 green15:()=>select('view','Coordinates',[['centered','F(n) − 63n'],['raw','F(n)']]),
 erdos108:()=>select('edge','Two-step path',D.erdos108.edges.map(([a,b],i)=>[i,[...D.erdos108.arcs[a],D.erdos108.arcs[b][1]].join(' → ')])),
 erdos10:()=>'',erdos18b:()=>range('target','Target',0,120,97),erdos354:()=>range('target','Target',0,100,97),erdos14:()=>range('target','Sum n',1,24,4),
 erdos196:()=>select('depth','Binary depth',[[4,'4 bits · 16 residues'],[3,'3 bits · 8 residues'],[2,'2 bits · 4 residues']]),
 erdos272:()=>select('a','Set A',nums(22))+select('b','Set B',[...nums(21,1),[0,'0']]),erdos944:()=>select('vertex','Remove vertex',nums(13)),
 erdos859:()=>select('view','View',[['cube','Finite witness cube'],['densities','Exact densities d(t)']])+range('target','Target t',1,D.erdos859.maxTarget,13),
 erdos1062:()=>select('view','View',[['grid','Two-prime grid S(n)'],['loss','Forced loss: S(n) ∪ 5·S(n/5)'],['ratio','Exact f(n)/n for n ≤ 324']])+range('n','n',1,D.erdos1062.maxN,270)
 };
})();
