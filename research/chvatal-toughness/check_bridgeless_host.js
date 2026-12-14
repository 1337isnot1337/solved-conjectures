
const assert=(ok,x)=>{if(!ok)throw Error(JSON.stringify(x));};
const ar=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
const bits=A=>A.reduce((s,v)=>s|(1<<v),0);
const du=G=>G.map(a=>a.length);
function find(G,start){
 const V=Array(G.length);V[start]=null;const Q=[start];
 for(let i=0;i<Q.length;i++)for(const x of G[Q[i]])if(V[x.y]===undefined){V[x.y]=x;Q.push(x.y)}
 return V;
}
let cases=0,cuts=0,oddR=0,optional=0,witnessed=0;
for(let t=5;t<=8;t++)for(let mode=0;mode<=1;mode++){
 const C=2*t,n=C+1,z=C,K=ar(0,t),O=ar(t,C),KS=bits(K),OS=bits(O),Z=1<<z,full=(1<<n)-1;
 const P=new Set(),slot=[],L=2*t, degR=Array(C).fill(0);
 const oddChord=mode?[O[0],O[4]]:[O[0],O[2]];
 const extraVertex=mode?O[2]:O[4];
 const re=ar(0,C).map(v=>[v,(v+1)%C]).concat([oddChord]);
 const extras=[[oddChord[0],extraVertex],[extraVertex,oddChord[1]]];
 const pairs=new Set(re.map(([x,y])=>[x,y].sort((a,b)=>a-b).join(',')));
 for(const [a,b] of extras)assert(!pairs.has([a,b].sort((u,v)=>u-v).join(',')),{t,mode,a,b});
 for(const [a,b] of re){degR[a]++;degR[b]++;P.add(slot.length);slot.push({a,b,s:OS|(1<<a)|(1<<b)|((OS>>a&1)&&(OS>>b&1)?Z:0),m:1});}
 for(const [a,b] of extras)slot.push({a,b,s:OS,m:1});
 for(const a of K)slot.push({a,b:a,s:KS,m:L});for(const a of O)slot.push({a,b:a,s:OS,m:L});
 slot.push({a:z,b:z,s:KS|Z,m:L});
 assert(degR.filter(d=>d%2).length===2,{t,mode,degR});oddR++;
 const p=Array(n).fill(0);for(const {a,b,m} of slot){p[a]+=m/2;p[b]+=m/2;}
 assert(p.every(Number.isInteger),{t,mode,p});
 for(let U=1;U<full;U++){
  let demand=0,supply=0;
  for(let v=0;v<n;v++)if(U>>v&1)demand+=p[v];
  for(const e of slot)if(e.s&U)supply+=e.m;
  assert(supply-demand>=t,{t,mode,U,demand,supply});cuts++;
 }
 function arcs(P){
  const G=Array.from({length:n},()=>[]);
  for(let i=0;i<slot.length;i++){
   if(P.has(i))continue;const {a,b,s}=slot[i];
   for(const x of new Set([a,b]))for(let y=0;y<n;y++)if(y!==x&&(s>>y&1))G[x].push({x,y,i});
  }return G;
 }
 const before=arcs(P), rz=find(before,z);
 assert(K.every(a=>rz[a]!==undefined)&&O.every(a=>rz[a]===undefined),{t,mode,rz});
 const f=t-1, e=re.length-1; // K–O link, and the extra chord on the protected O cycle.
 const R=new Set(P);R.delete(f);R.delete(e);
 const Pg=Array.from({length:C},()=>[]);
 for(const i of R){const {a,b}=slot[i];Pg[a].push({x:a,y:b});Pg[b].push({x:b,y:a});}
 assert(find(Pg,0).filter(v=>v!==undefined).length===C,{t,mode});
 const next=arcs(R), root=find(next,z);
 let best=null;
 for(let v=0;v<z;v++)if(root[v]!==undefined)for(const a of next[v])if(a.y===z){
  const C=[a];for(let w=v;w!==z;){C.push(root[w]);w=root[w].x}
  if(!best||C.length<best.length)best=C;
 }
 assert(best&&new Set(best.map(a=>a.i)).size===best.length,{t,mode,best});
 const G=Array.from({length:n},()=>[]),D=Array(n).fill(0);
 function push(a,b,m){if(!m)return;G[a].push({x:a,y:b});G[b].push({x:b,y:a});D[a]+=m;D[b]+=m;}
 for(let i=0;i<slot.length;i++){
  const a=best.find(a=>a.i===i),{a:v,b:w,s,m}=slot[i];
  if(!a){push(v,w,m);continue;}
  const [x,y]=v===a.x?[a.y,w]:[v,a.y];assert((s>>x&1)&&(s>>y&1),{t,mode,i,x,y});
  push(v,w,m-1);push(x,y,1);
 }
 assert(D.every((d,v)=>d===2*p[v])&&find(G,z).filter(v=>v!==undefined).length===n,{t,mode,best,D,p});
 cases++;optional+=extras.length;witnessed++;
}
console.log(JSON.stringify({cases,cuts,oddR,optional,witnessed}));

let blocks=0,pathTests=0,removedEdgeTests=0,traps=0;
for(let n=2;n<=5;n++){
 const E=ar(0,n).flatMap(a=>ar(a+1,n).map(b=>[a,b]));
 const compCache=new Map(),collCache=new Map();
 function con(M){
  if(compCache.has(M))return compCache.get(M);
  let C=1;
  for(let i=0;i<n;i++)for(let e=0;e<E.length;e++)if(M>>e&1){
   const [a,b]=E[e],P=(1<<a)|(1<<b);if(C&P)C|=P;
  }
  const ok=C===(1<<n)-1;compCache.set(M,ok);return ok;
 }
 function odd(M){
  let O=0;for(let e=0;e<E.length;e++)if(M>>e&1)O^=(1<<E[e][0])^(1<<E[e][1]);return O;
 }
 function collapsible(M){
  if(collCache.has(M))return collCache.get(M);
  if(!con(M)){collCache.set(M,false);return false;}
  const seen=new Set();for(let S=M;S;S=(S-1)&M)if(con(S))seen.add(odd(S));
  const ok=seen.size===(1<<(n-1));collCache.set(M,ok);return ok;
 }
 function use(M,x,y){
  function dfs(a,seen,P){
   if(a===y)return con(M&~P);
   for(let i=0;i<E.length;i++)if((M>>i&1)&&!(P>>i&1)){
    const [b,c]=E[i],v=a===b?c:a===c?b:-1;
    if(v>=0&&!(seen>>v&1)&&dfs(v,seen|(1<<v),P|(1<<i)))return true;
   }
   return false;
  }
  return dfs(x,1<<x,0);
 }
 for(let M=0;M<1<<E.length;M++)if(collapsible(M)){
  blocks++;
  for(let x=0;x<n;x++)for(let y=x+1;y<n;y++){
   assert(use(M,x,y),{n,E,M,x,y});pathTests++;}
  for(let e=0;e<E.length;e++)if(M>>e&1){
   const R=M^(1<<e),[a,b]=E[e];
   if(collapsible(R)){
    for(let x=0;x<n;x++){
     assert(use(R,x,a)&&use(R,x,b),{n,E,M,e,x});
     removedEdgeTests++;
    }
   }else if(n===3&&M===7){
    const x=ar(0,n).find(v=>v!==a&&v!==b);
    assert(!use(R,x,a)&&!use(R,x,b),{n,E,M,e,x});traps++;
   }
  }
 }
}
console.log(JSON.stringify({blocks,pathTests,removedEdgeTests,traps}));

let qShapes=0,oddRank=0;
for(let d=5;d<=14;d++)for(let v=1;v<=2*d-6;v++)for(let k0=1;k0<=v;k0++)
for(let s=2;s<=2*d-v-k0-3;s++)for(let dr=2;dr<=2*s;dr++)
for(let da=0;da<=2*s-dr;da++){
 if((dr+da)%2)continue;
 const r=dr/2,a=da/2,h=s-a-r,u=v-k0,m0=2*d-v-k0-3-s;
 for(let beta=0;beta<=h;beta++)for(let j=0;j<=h-beta;j++){
  const H=s+u-beta-1;
  const g=Math.max(0,Math.floor((H-1)/2));
  const incG=g,K0=a-r+1-g;
  const J0=2*d-2*k0-K0+2*j-Number(h>0);
  const odd=(j===0?0:2*m0);
  const th=Math.floor((J0-1+incG+4*j/3+odd/3-a-r-j)/2+1e-8);
  const to=2*(d-v-K0)-3-s+a+r+u,t=Math.min(th,to);
  assert(25*t<=92*d-276-24*m0,{d,v,k0,s,r,a,h,beta,j,H,g,m0,th,to,t});
  qShapes++;
 }
}
let state=142857;
function rnd(){state=(1664525*state+1013904223)>>>0;return state>>>11;}
function rankGraph(n,E){
 const p=ar(0,n);
 function root(a){while(a!==p[a])a=p[a];return a;}
 for(const [a,b] of E)p[root(a)]=root(b);
 return n-new Set(p.map((_,v)=>root(v))).size;
}
for(let n=3;n<=7;n++)for(let z=0;z<1536;z++){
 const K=1+rnd()%((1<<n)-2), H=[],J=[],edGood=[], dg=Array(n).fill(0),db=Array(n).fill(0),d=Array(n).fill(0),c=Array(n).fill(0);
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(rnd()%4!==0){
  d[a]++;d[b]++;
  if((K>>a&1)||(K>>b&1)){H.push([a,b]);c[a]++;c[b]++;}
  else if(rnd()%2){J.push([a,b]);db[a]++;db[b]++;}
  else{edGood.push([a,b]);dg[a]++;dg[b]++;}
 }
 const n2=ar(0,n).filter(a=>!c[a]&&dg[a]===2&&db[a]>0).length,o=d.filter(x=>x&1).length;
 const gr0=H.length-rankGraph(n,H),gr1=H.length+J.length-rankGraph(n,[...H,...J]);
 assert(3*(n2+gr1)<=3*gr0+4*J.length+o,{n,K,H,J,edGood,n2,o,gr0,gr1});oddRank++;
}
console.log(JSON.stringify({qShapes,oddRank}));

let patchGraphs=0, patchRuns=0, checkedEars=0, earEdges=0;
function build(n,E,M,D=-1){
 const G=Array.from({length:n},()=>[]);
 E.forEach(([a,b],i)=>{if((M>>i&1)&&i!==D){G[a].push({x:a,y:b,i});G[b].push({x:b,y:a,i});}});
 return G;
}
function complete(n,E,patches){
 const nodes=Array.from({length:n},(_,v)=>v);
 const fixed=new Set;
 for(const P of patches){for(const edge of P.ids)fixed.add(edge);for(const v of P.nodes)nodes[v]=P.nodes[0];}
 const C=[...new Set(nodes)], c=C.length, rank=new Map(C.map((v,i)=>[v,i]));
 const graph=E.map(([a,b])=>[rank.get(nodes[a]),rank.get(nodes[b])]);
 const live=new Set([0]),used=new Set;
 while(live.size<c){
  const e=graph.findIndex(([a,b])=>live.has(a)!==live.has(b));
  assert(e>=0,{n,E,patches,live:[...live]});
  const [a,b]=graph[e], outside=live.has(a)?b:a;
  const map=v=>live.has(v)?c:v;
  const G=Array.from({length:c+1},()=>[]);
  for(let i=0;i<graph.length;i++)if(i!==e){
   const [a,b]=graph[i].map(map);if(a!==b){G[a].push({x:a,y:b,i});G[b].push({x:b,y:a,i});}
  }
  const p=find(G,outside);assert(p[c]!==undefined,{graph,live:[...live],e});
  used.add(e);live.add(outside);
  let cnt=1,added=1;
  for(let y=c;y!==outside;){const arc=p[y];used.add(arc.i);if(arc.x!==outside){assert(!live.has(arc.x),{arc,live:[...live]});live.add(arc.x);added++;}y=arc.x;cnt++;}
  assert(cnt<=2*added,{cnt,added});checkedEars++;earEdges+=cnt;
 }
 const ids=new Set([...fixed,...used]), mask=bits([...ids]), bound=2*(c-1)+fixed.size;
 assert(ids.size<=bound,{n,E,patches,ids:[...ids],bound});
 const connect=(skip)=>find(build(n,E,mask,skip),0).filter(x=>x!==undefined).length===n;
 assert(connect(-1)&&Array.from(ids).every(connect),{n,E,patches,ids:[...ids]});
 patchRuns++;
}
for(let n=3;n<=6;n++){
 const all=ar(0,n).flatMap(a=>ar(a+1,n).map(b=>[a,b]));
 for(let S=0;S<1<<all.length;S++){
  const E=all.filter((_,i)=>S>>i&1),D=du(build(n,E,(1<<E.length)-1));
  if(D.some(d=>d<2||d%2)||find(build(n,E,(1<<E.length)-1),0).filter(x=>x!==undefined).length!==n)continue;
  patchGraphs++;
  const candidates=[];
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++){
   const nodes=[a,b,c], ids=[[a,b],[b,c],[a,c]].map(([a,b])=>E.findIndex(([u,v])=>u===a&&v===b));
   if(ids.every(i=>i>=0))candidates.push({nodes,ids});
  }
  complete(n,E,[]);
  if(candidates.length)complete(n,E,[candidates[0]]);
  let pair=null;
  for(const A of candidates)for(const B of candidates)if(A.nodes.every(v=>!B.nodes.includes(v))){pair=[A,B];break;}
  if(pair)complete(n,E,pair);
 }
}
console.log(JSON.stringify({patchGraphs,patchRuns,checkedEars,earEdges}));
