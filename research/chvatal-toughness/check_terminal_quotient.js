
const assert=(ok,ctx)=>{if(!ok)throw Error(JSON.stringify(ctx));};
const bits=a=>a.reduce((s,v)=>s|(1<<v),0);
const ar=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
function paths(G,start){
 const V=Array(G.length);V[start]=null;const Q=[start];
 for(let i=0;i<Q.length;i++)for(const x of G[Q[i]])if(V[x.y]===undefined){V[x.y]=x;Q.push(x.y)}
 return V;
}
function cycle(a){return a.map((v,i)=>[v,a[(i+1)%a.length]])}
let cases=0, cuts=0, kCycle=0, oCycle=0, witnessed=0, links=0;
for(let t=3;t<=7;t++) for(const type of ['K','O'])for(let pathlen=0;pathlen<=Math.max(0,t-4);pathlen++){
 if(type==='K'&&t<4)continue;
 if(type==='O'&&pathlen>0)continue;
 const n=2*t+1,z=n-1,k=type==='K'?t-1:t;
 const K=ar(0,k),O=ar(k,2*t),KS=bits(K),OS=bits(O),full=(1<<n)-1, out=1<<z;
 const innerTrace=type==='K'?ar(0,k-pathlen):O;
 const outerTrace=type==='K'?[0,...ar(k-pathlen,k),...O]:[O[0],...K];
 const Q=[...cycle(innerTrace),...cycle(outerTrace)];
 assert(Q.length===2*t+1,{t,type,pathlen,err:"edges"});
 const m=2*t, slots=[],P=new Set(),Eligible=(s,v)=>Boolean(s>>v&1);
 const add=(x,y,s,m=1)=>{slots.push({x,y,s,m});return slots.length-1};
 const eIds=[];
 for(const [x,y] of Q){
  const e=add(x,y,OS|(1<<x)|(1<<y)|((OS>>x&1)&&(OS>>y&1)?out:0));
  P.add(e);eIds.push(e);
 }
 for(const x of K)add(x,x,KS,m);
 for(const x of O)add(x,x,OS,m);
 add(z,z,KS|out,m);
 const p=Array(n).fill(0);for(const {x,y,m} of slots){p[x]+=m/2;p[y]+=m/2;}
 for(let I=1;I<full;I++){
  let demand=0,visible=0;
  for(let v=0;v<n;v++)if(I>>v&1)demand+=p[v];
  for(const e of slots)if(e.s&I)visible+=e.m;
  assert(visible-demand>=t,{t,type,pathlen,I,demand,visible});
  cuts++;
 }
 function graph(protect){
  const g=Array.from({length:n},()=>[]);
  for(let i=0;i<slots.length;i++){
   if(protect.has(i))continue;
   const {x,y,s}=slots[i];for(const a of new Set([x,y]))for(let b=0;b<n;b++)if(a!==b&&Eligible(s,b))g[a].push({x:a,y:b,i});
  }
  return g;
 }
 const g=graph(P), reach=Array.from({length:n},(_,i)=>paths(g,i));
 const W=ar(0,n).filter(i=>reach[i][z]!==undefined);
 assert(W.length===1&&W[0]===z&&K.every(x=>reach[z][x]!==undefined),{t,type,pathlen,W});
 const I=new Set(innerTrace);let pair=null;
 if(type==='K'){pair=[eIds[0],eIds.find(i=>{const {x,y}=slots[i];return Eligible(OS,x)&&Eligible(OS,y)})];kCycle++;}
 else {
  const WJ=ar(0,n).filter(i=>innerTrace.some(j=>reach[i][j]!==undefined)), WJS=bits(WJ);
  pair=[eIds.find(i=>{const {x,y,s}=slots[i];return (Eligible(KS,x)||Eligible(KS,y))&&Boolean(s&WJS)}),eIds[0]];
  oCycle++;
 }
 const [f,e]=pair;assert(f!==undefined&&e!==undefined&&f!==e,{t,type,pathlen,pair});
 const remain=new Set(P);remain.delete(f);remain.delete(e);
 const qg=Array.from({length:2*t},()=>[]);
 for(const i of remain){const {x,y}=slots[i];qg[x].push({x,y});qg[y].push({x:y,y:x});}
 assert(paths(qg,0).filter(x=>x!==undefined).length===2*t,{t,type,pathlen,pair});
 const next=graph(remain), qz=paths(next,z);let best=null;
 for(let x=0;x<2*t;x++)for(const a of next[x]){
  if(a.y!==z||qz[x]===undefined)continue;
  const route=[a];for(let v=x;v!==z;){const h=qz[v];route.push(h);v=h.x;}
  if(best===null||route.length<best.length)best=route;
 }
 assert(best&&new Set(best.map(a=>a.i)).size===best.length,{t,type,pathlen,pair,best});
 const D=Array(n).fill(0),G=Array.from({length:n},()=>[]);
 function edge(x,y,count){D[x]+=count;D[y]+=count;if(count){G[x].push({x,y});G[y].push({x:y,y:x});}}
 for(let i=0;i<slots.length;i++){
  const a=best.find(a=>a.i===i),{x,y,s,m}=slots[i];
  if(!a){edge(x,y,m);continue;}
  edge(x,y,m-1);
  const [u,v]=x===a.x?[a.y,y]:[x,a.y];
  assert(Eligible(s,u)&&Eligible(s,v),{t,type,pathlen,pair,u,v});
  edge(u,v,1);
 }
 assert(D.every((d,v)=>d===2*p[v])&&paths(G,z).filter(x=>x!==undefined).length===n,{t,type,pathlen,pair,D,p});
 cases++;links+=best.length;witnessed++;
}
const summary={cases,cuts,kCycle,oCycle,links,witnessed};

console.log(JSON.stringify(summary));

let nearCases=0, nearCuts=0, nearK=0, nearO=0, nearLinks=0;
for(let t=5;t<=7;t++)for(const type of ['four','two-triangle']){
 const k=type==='four'?t-2:t, o=type==='four'?t+1:t+1, n=k+o+1,z=n-1,
   K=ar(0,k), O=ar(k,n-1), KS=bits(K),OS=bits(O), out=1<<z, full=(1<<n)-1, L=2*t;
 const strong=type==='four'?K:O.slice(2);
 const kEdges=type==='four'?cycle(K):K.slice(1).map((v,i)=>[K[i],v]);
 const oEdges=type==='four'?cycle(O):[...cycle(O.slice(0,3)),...cycle(O.slice(2))];
 const seam=type==='four'?[[K[0],O[0]],[O[0],K[1]],[K[1],O[1]],[O[1],K[0]]]
                      :[[K[0],O[2]],[K[k-1],O[2]]];
 const slots=[],P=new Set();
 const add=(x,y,s,m=1)=>{slots.push({x,y,s,m});return slots.length-1};
 for(const [x,y] of kEdges)P.add(add(x,y,OS|(1<<x)|(1<<y)));
 for(let i=0;i<oEdges.length;i++){
  const [x,y]=oEdges[i], hidden=type==='four'?(i===0):(i===0||i===1);
  P.add(add(x,y,OS|(hidden?0:out)));
 }
 for(const [x,y] of seam)P.add(add(x,y,OS|(1<<x)|(1<<y)));
 assert(P.size===2*t+3,{t,type,size:P.size});
 for(const x of K)add(x,x,KS,L);
 for(const x of O)add(x,x,OS,L);
 add(z,z,KS|out,L);
 const p=Array(n).fill(0);for(const {x,y,m} of slots){p[x]+=m/2;p[y]+=m/2;}
 for(let I=1;I<full;I++){
  let demand=0,visible=0;
  for(let v=0;v<n;v++)if(I>>v&1)demand+=p[v];
  for(const e of slots)if(e.s&I)visible+=e.m;
  assert(visible-demand>=t,{t,type,I,demand,visible});nearCuts++;
 }
 function graph(H){
  const g=Array.from({length:n},()=>[]);
  for(let i=0;i<slots.length;i++){
   if(H.has(i))continue;
   const {x,y,s}=slots[i];for(const v of new Set([x,y]))for(let w=0;w<n;w++)if(v!==w&&(s>>w&1))g[v].push({x:v,y:w,i});
  }
  return g;
 }
 const A=new Set();
 for(const i of P){const {x,y,s}=slots[i];if(s&out){A.add(x);A.add(y);}}
 const dA=Array.from(P,i=>slots[i]).reduce((d,{x,y})=>d+Number(A.has(x))+Number(A.has(y)),0);
 assert(dA>=2*t+2,{t,type,dA});
 const S=new Set(strong);
 const f=type==='four'?Array.from(P).find(i=>{const {x,y}=slots[i];return S.has(x)&&S.has(y)})
   :Array.from(P).find(i=>{const {x,y,s}=slots[i];return (KS>>x&1||KS>>y&1)&&strong.some(v=>s>>v&1)});
 const e=Array.from(P).find(i=>{const {x,y,s}=slots[i];return (s&out)&&(type==='four'||S.has(x)&&S.has(y));});
 assert(f!==undefined&&e!==undefined&&f!==e,{t,type,f,e});
 const R=new Set(P);R.delete(f);R.delete(e);
 const qg=Array.from({length:n-1},()=>[]);
 for(const i of R){const {x,y}=slots[i];qg[x].push({x,y});qg[y].push({x:y,y:x});}
 assert(paths(qg,0).filter(v=>v!==undefined).length===n-1,{t,type,f,e});
 const next=graph(R), pred=paths(next,z);let best=null;
 for(let v=0;v<z;v++)if(pred[v]!==undefined)for(const a of next[v]){
  if(a.y!==z)continue;
  const C=[a];for(let w=v;w!==z;){C.push(pred[w]);w=pred[w].x}
  if(!best||C.length<best.length)best=C;
 }
 assert(best&&new Set(best.map(a=>a.i)).size===best.length,{t,type,best});
 const G=Array.from({length:n},()=>[]), D=Array(n).fill(0);
 function push(x,y,m){if(!m)return;G[x].push({x,y});G[y].push({x:y,y:x});D[x]+=m;D[y]+=m;}
 for(let i=0;i<slots.length;i++){
  const a=best.find(a=>a.i===i),{x,y,s,m}=slots[i];
  if(!a){push(x,y,m);continue;}
  const [u,v]=x===a.x?[a.y,y]:[x,a.y];
  assert((s>>u&1)&&(s>>v&1),{t,type,i,u,v});
  push(x,y,m-1);push(u,v,1);
 }
 assert(D.every((v,i)=>v===2*p[i])&&paths(G,z).filter(v=>v!==undefined).length===n,{t,type,D,p,best});
 nearCases++;nearLinks+=best.length;if(type==="four")nearK++;else nearO++;
}
const near={nearCases,nearCuts,nearK,nearO,nearLinks};
console.log(JSON.stringify(near));

let checked=0, pairs=0;
for(const [k,o,c,kin] of [[2,5,6,1],[2,4,6,0],[2,4,4,1]]){
 const total=k+o, O=ar(k,total);
 const lists=O.flatMap(a=>O.filter(b=>b>a).map(b=>[a,b]));
 const crosses=ar(0,k).flatMap(a=>O.map(b=>[a,b]));
 function ok(E,ignore=null){
  const G=Array.from({length:total},()=>[]);
  E.forEach(([a,b],i)=>{if(ignore&&ignore.has(i))return;G[a].push({x:a,y:b});G[b].push({x:b,y:a})});
  return paths(G,k).filter(x=>x!==undefined).length;
 }
 const pc=x=>{let y=0;for(;x;x&=x-1)y++;return y};
 for(let x=0;x<1<<lists.length;x++){
  if(pc(x)!==o-1)continue;
  const E0=lists.filter((_,i)=>x>>i&1);
  if(ok(E0)!==o)continue;
  for(let z=0;z<1<<crosses.length;z++){
   if(pc(z)!==c)continue;
   const E=E0.concat(crosses.filter((_,i)=>z>>i&1),kin?[[0,1]]:[]);
   let D=Array(total).fill(0);for(const [a,b] of E){D[a]++;D[b]++}
   if(D.some(d=>d<2||d%2)||ok(E)!==total)continue;
   const f=ar(E0.length,E.length).find(f=>ar(0,E0.length).every(e=>ok(E,new Set([f,e]))===total));
   assert(f!==undefined,{E,D,k,o,c});checked++;pairs+=E0.length;
  }
 }
}
console.log(JSON.stringify({checked,pairs}));
