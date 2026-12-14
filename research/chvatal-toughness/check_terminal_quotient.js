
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
