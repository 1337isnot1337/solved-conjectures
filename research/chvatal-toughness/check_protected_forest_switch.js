
const assert=(b,...x)=>{if(!b)throw Error(JSON.stringify(x));};
function or(A){return A.reduce((s,x)=>s|(1<<x),0)}
function reaches(G,start){
 const p=Array(G.length);p[start]=null;const Q=[start];
 for(let i=0;i<Q.length;i++)for(const a of G[Q[i]])if(p[a.y]===undefined){p[a.y]=a;Q.push(a.y)}
 return p;
}
let instances=0, subsets=0, entries=0, swaps=0, broken=0;
for(let t=2;t<=6;t++)for(let k=2;k<=3;k++)for(let blocked=0;blocked<=1;blocked++){
 if(k*(t+1)>16)continue;
 const b=t+1,n=k*b,L=2*t, full=(1<<n)-1,slots=[],T=new Set(),F=[];
 const comp=v=>Math.floor(v/b);
 function slot(x,y,s,m=1){slots.push({x,y,s,m});return slots.length-1}
 for(let c=0;c<k;c++){
  const z=c*b,A=Array.from({length:b},(_,i)=>z+i), all=or(A);
  for(let i=0;i<b;i++){
   const x=A[i],s=blocked&&i!==0?all&~(1<<z):all;
   slot(x,x,s,L);
  }
  for(let i=0;i<t;i++)T.add(slot(A[i],A[i+1],full));
  F[c]=slot(A[t],A[0],or([A[t],A[0]]));
 }
 const p=Array(n).fill(0);
 for(const {x,y,m} of slots){p[x]+=m/2;p[y]+=m/2}
 for(let S=1;S<full;S++){
  let P=0,N=0;
  for(let v=0;v<n;v++)if(S>>v&1)P+=p[v];
  for(const a of slots)if(a.s&S)N+=a.m;
  assert(N-P>=t,{t,k,blocked,S,P,N});subsets++;
 }
 function graph(protect){
  const g=Array.from({length:n},()=>[]);
  slots.forEach((a,i)=>{
   if(protect.has(i))return;
   for(const x of new Set([a.x,a.y]))for(let y=0;y<n;y++)if(y!==x&&(a.s>>y&1))g[x].push({x,y,i});
  });
  return g;
 }
 const original=graph(T);
 for(let v=0;v<n;v++) {
  const r=reaches(original,v);
  for(let w=0;w<n;w++)assert((r[w]!==undefined)===(comp(v)===comp(w)),{t,k,blocked,v,w});
 }
 const choices=Array.from({length:k},(_,c)=>Array.from(T).filter(e=>comp(slots[e].x)===c));
 for(let off=0;off<t;off++){
  const newT=new Set(T);
  for(let c=0;c<k;c++){
   const e=choices[c][(off+c)%t],f=F[c];
   const g=graph(new Set([...T,f]));
   for(let v=c*b;v<(c+1)*b;v++){
    const a=reaches(g,v);
    assert(a[slots[e].x]!==undefined||a[slots[e].y]!==undefined,{t,k,blocked,c,v,e});entries++;
    if(blocked&&v===c*b+1&&a[c*b]===undefined)broken++;
   }
   newT.delete(e);newT.add(f);
  }
  const g=graph(newT);
  let best=null;
  for(const edges of g)for(const a of edges)if(comp(a.x)!==comp(a.y)){
   const r=reaches(g,a.y);if(r[a.x]===undefined)continue;
   const path=[];for(let w=a.x;w!==a.y;){const edge=r[w];path.push(edge);w=edge.x}
   const cy=[a,...path.reverse()];
   if(!best||cy.length<best.length)best=cy;
  }
  assert(best,{t,k,blocked,off});
  assert(new Set(best.map(a=>a.i)).size===best.length,{t,k,blocked,off,best});
  const remove=new Map(best.map(a=>[a.i,a]));
  const after=slots.map(({x,y},i)=>{const a=remove.get(i);return !a?[x,y]:a.x===x?[a.y,y]:[x,a.y]});
  const deg=Array(n).fill(0),U=Array.from({length:n},()=>[]);
  after.forEach(([x,y],i)=>{deg[x]+=slots[i].m;deg[y]+=slots[i].m;U[x].push({x,y});U[y].push({x:y,y:x});});
  assert(deg.every((d,v)=>d===2*p[v]),{t,k,blocked,off,deg,p});
  assert(after.every(([x,y],i)=>(slots[i].s&(1<<x))&&(slots[i].s&(1<<y))),{t,k,blocked,off});
  assert(reaches(U,best[0].x).filter(x=>x!==undefined).length>=2*b,{t,k,blocked,off,best});
  swaps++;
 }
 instances++;
}
const result={instances,subsets,entries,swaps,changedReachability:broken};

let radoChecks=0, satisfied=0, failed=0;
const graphs=[
 [4,[[0,1],[1,2],[2,3],[3,0]]],
 [5,[[0,1],[1,2],[2,0],[0,3],[3,4],[4,0]]],
 [6,[[0,2],[1,2],[0,3],[1,3],[0,4],[1,4],[0,5],[1,5]]],
 [5,Array.from({length:5},(_,x)=>Array.from({length:5-x-1},(_,j)=>[x,x+1+j])).flat()]
];
let seed=19681214;
const rnd=(n)=>{seed=(1664525*seed+1013904223)>>>0;return (seed>>>12)%n};
for(const [n,E] of graphs)for(let rep=0;rep<384;rep++){
 const k=1+rnd(Math.min(4,n)), owner=Array.from({length:n},(_,v)=>v<k?v:rnd(k));
 const lists=Array.from({length:k},()=>[]);
 for(let e=0;e<E.length;e++){
  for(const i of new Set(E[e].map(v=>owner[v])))if(rnd(4)!==0)lists[i].push(e);
 }
 function comps(D){
  const pi=Array.from({length:n},(_,i)=>i);
  function root(a){while(pi[a]!==a)a=pi[a];return a}
  E.forEach(([a,b],e)=>{if(!(D>>e&1))pi[root(a)]=root(b)});
  return new Set(pi.map((_,v)=>root(v))).size;
 }
 function direct(i,D){
  if(i===k)return comps(D)===1;
  return lists[i].some(e=>!(D>>e&1)&&direct(i+1,D|(1<<e)));
 }
 let ok=true;
 for(let S=1;S<(1<<k);S++){
  let X=new Set(),want=0;
  for(let i=0;i<k;i++)if(S>>i&1){want++;for(const e of lists[i])X.add(e)}
  if(X.size-comps(or([...X]))+1<want)ok=false;
 }
 assert(ok===direct(0,0),{n,E,lists,ok});
 if(ok)satisfied++;else failed++;radoChecks++;
}
const rado={radoChecks,satisfied,failed};
console.log(JSON.stringify({...result,...rado}));

let cycleVariant=0, cycleReserveCuts=0, cycleSwitches=0;
for(let t=3;t<=8;t++)for(let size=1;size<=2;size++)for(let mode=0;mode<3;mode++){
 const k=t+size,n=k+1,r=k,L=2*t,full=(1<<n)-1,K=(1<<t)-1,C=(1<<k)-1,slots=[],F=new Set();
 const add=(x,y,s,m=1)=>{slots.push({x,y,s,m});return slots.length-1};
 for(let i=0;i<k;i++){
  const outer=i>=t;
  add(i,i,outer?K|(1<<i)|(1<<r):K,L);
  F.add(add(i,(i+1)%k,C|(mode===1&&i===t&&size===2?1<<r:0)));
 }
 add(r,r,(1<<r)|(mode===0?1:mode===1?1<<(t-1):K),L);
 const p=Array(n).fill(0);
 for(const {x,y,m} of slots){p[x]+=m/2;p[y]+=m/2}
 for(let I=1;I<full;I++){
  let D=0,N=0;for(let v=0;v<n;v++)if(I>>v&1)D+=p[v];
  for(const {s,m} of slots)if(s&I)N+=m;
  assert(N-D>=t,{t,size,mode,I,D,N});cycleReserveCuts++;
 }
 function arcs(H){
  const g=Array.from({length:n},()=>[]);
  for(let i=0;i<slots.length;i++){
   if(H.has(i))continue;
   const {x,y,s}=slots[i];for(const a of new Set([x,y]))for(let j=0;j<n;j++)if(j!==a&&(s>>j&1))g[a].push({x:a,y:j,i})
  }return g;
 }
 const before=arcs(F);
 assert(reaches(before,r).filter(a=>a!==undefined).length===t+1,{t,size,mode,type:'initial sink'});
 let got=false;
 for(const e of F){
  const tree=new Set(F);tree.delete(e);
  const g=arcs(tree), rr=reaches(g,r);
  for(let i=0;i<k;i++)if(rr[i]!==undefined)for(const a of g[i])if(a.y===r){
   const path=[];for(let v=i;v!==r;){path.push(rr[v]);v=rr[v].x}
   const moves=[a,...path.reverse()]; if(new Set(moves.map(a=>a.i)).size!==moves.length)continue;
   const degrees=Array(n).fill(0),adj=Array.from({length:n},()=>[]);
   for(let q=0;q<slots.length;q++){
    const z=moves.find(m=>m.i===q),{x,y,s,m}=slots[q];
    const [u,v]=!z?[x,y]:z.x===x?[z.y,y]:[x,z.y];
    assert((s>>u&1)&&(s>>v&1),{t,size,mode,type:'eligibility'});
    const moved=z?1:m;degrees[u]+=moved;degrees[v]+=moved;adj[u].push({x:u,y:v});adj[v].push({x:v,y:u});
    if(z&&m>1){degrees[x]+=m-1;degrees[y]+=m-1;adj[x].push({x,y});adj[y].push({x:y,y:x});}
   }
   assert(degrees.every((d,v)=>d===2*p[v]),{t,size,mode,type:'quotas'});
   assert(reaches(adj,r).every((e)=>e!==undefined)&&reaches(adj,r).filter(e=>e!==undefined).length===n,{t,size,mode,type:'connected'});
   got=true;cycleSwitches++;
  }
 }
 assert(got,{t,size,mode,type:'no protected swap'});
 cycleVariant++;
}
const extraCycle={cycleVariant,cycleReserveCuts,cycleSwitches};
console.log(JSON.stringify(extraCycle));
