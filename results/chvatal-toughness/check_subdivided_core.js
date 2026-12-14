
const assert=(ok,x)=>{if(!ok)throw Error(JSON.stringify(x));};
const ar=(a,b)=>Array.from({length:b-a},(_,i)=>a+i);
const bits=A=>A.reduce((x,v)=>x|1<<v,0);
function connected(n,E,D=new Set){
 const S=new Set([0]);for(let j=0;j<n;j++)for(let i=0;i<E.length;i++)if(!D.has(i)){
  const [a,b]=E[i];if(S.has(a)||S.has(b)){S.add(a);S.add(b)}
 }return S.size===n;
}
function usable(n,E,start,e){
 const target=new Set(E[e]),D=new Set([e]);
 function dfs(v,R){
  if(target.has(v)&&connected(n,E,D))return true;
  for(let i=0;i<E.length;i++)if(!D.has(i)){const [a,b]=E[i],w=v===a?b:v===b?a:-1;
   if(w<0||R>>w&1)continue;
   D.add(i);if(dfs(w,R|1<<w))return true;D.delete(i);
  }return false;
 }
 return dfs(start,1<<start);
}
let records=0, incidence=0, cutChecks=0, local=0, goodRepairs=0;
const variants=[[4,0,3],[6,0,4],[8,0,5],[10,0,6],[6,1,5],[6,2,6],[8,2,7]];
for(const [m,l,t] of variants){
 const E=[],ends=[],mill=[],fromA=new Set([0]),fromB=new Set([1]);let n=2;
 for(let i=0;i<m;i++){
  const x=n++,y=i<l?n++:x;
  ends.push([E.length,0]);E.push([0,x]);fromA.add(x);
  if(x!==y){mill.push(E.length);E.push([x,y]);}
  ends.push([E.length,1]);E.push([y,1]);fromB.add(y);
 }
 for(let x=0;x<n;x++)for(const [i,b] of ends){
  const claim=(b===0?fromA:fromB).has(x);
  if(claim)assert(usable(n,E,x,i),{m,l,t,n,E,x,i,b});
  if(l===0)assert(usable(n,E,x,i)===claim,{m,l,t,n,E,x,i,b,claim});
  local++;
 }
 for(const i of mill)for(let x=0;x<n;x++)assert(usable(n,E,x,i)===E[i].includes(x),{m,l,t,n,E,x,i});
 const z=n,N=n+1, C=(1<<n)-1,FULL=(1<<N)-1;
 const deg=Array(n).fill(0);for(const [a,b] of E){deg[a]++;deg[b]++;}
 const allowedMasks=[];
 for(let K=1;K<C;K++){
  const sum=ar(0,n).filter(x=>K>>x&1).reduce((s,x)=>s+deg[x],0);
  if(sum>=2*t&&2*E.length-sum>=2*t)allowedMasks.push(K);
 }
 assert(allowedMasks.length,{m,l,t,n,E,deg});
 const med=[allowedMasks[0],allowedMasks.at(-1)];
 for(const K of med){
  const O=C^K, A=ar(0,n).filter(x=>K>>x&1);
  assert(A.some(x=>fromA.has(x))&&A.some(x=>fromB.has(x)),{m,l,t,K,A});
  const marks=new Set(ends.filter(([i,b])=>b===1).slice(0,t).map(([i])=>i));
  const slots=E.map(([a,b],i)=>({a,b,s:C|(marks.has(i)?1<<z:0),m:1}));
  for(let x=0;x<n;x++)slots.push({a:x,b:x,s:(K>>x&1)?K:O,m:2*t});
  slots.push({a:z,b:z,s:K|1<<z,m:2*t});
  const p=Array(N).fill(0);for(const {a,b,m} of slots){p[a]+=m/2;p[b]+=m/2;}
  for(let X=1;X<FULL;X++){
   const d=ar(0,N).filter(v=>X>>v&1).reduce((s,v)=>s+p[v],0);
   const V=slots.reduce((s,e)=>s+((e.s&X)?e.m:0),0);
   assert(V-d>=t,{m,l,t,n,K,X,V,d});cutChecks++;
  }
  const choices=[...marks].flatMap(i=>A.filter(v=>usable(n,E,v,i)).map(v=>[i,v]));
  assert(choices.length>0,{m,l,t,n,K,marks:[...marks]});
  goodRepairs+=choices.length;records++;
 }
 incidence+=E.length;
}
console.log(JSON.stringify({records,incidence,cutChecks,local,goodRepairs}));

let oneSide=0,oneSideCuts=0,oneSidePairs=0,arithmetic=0;
for(let t=3;t<=32;t++)for(let m=3;m<=2*t-2;m++)for(let l=0;l<=Math.min(m,2*t-2-m);l++)
for(let k=0;k<=l;k++)if(m+2*k>=2*t)for(let u=0;u<=2*t-2-m-l;u++){
 assert(t-u>1+l-k,{t,m,l,k,u});
 assert(t+m/2>u+m+l-k,{t,m,l,k,u});arithmetic++;
}
for(let t=4;t<=7;t++){
 const m=2*t-4,l=2, E=[], branchEnds=[],edgeChannel=[],K=new Set([0]);let n=2;
 for(let i=0;i<m;i++){
  const x=n++,y=i<l?n++:x;if(i<l)K.add(x);
  E.push([0,x]);edgeChannel.push(i);if(i<l){E.push([x,y]);edgeChannel.push(i);}branchEnds.push(E.length);E.push([y,1]);edgeChannel.push(i);
 }
 const z=n,N=n+1,C=(1<<n)-1,FULL=(1<<N)-1, KM=bits([...K]),OM=C^KM,
   marked=new Set(branchEnds.slice(0,t));
 const s=E.map(([a,b],i)=>({a,b,A:C|(marked.has(i)?1<<z:0),m:1}));
 for(let v=0;v<n;v++)s.push({a:v,b:v,A:K.has(v)?KM:OM,m:2*t});
 s.push({a:z,b:z,A:KM|1<<z,m:2*t});
 const p=Array(N).fill(0);for(const {a,b,m} of s){p[a]+=m/2;p[b]+=m/2;}
 for(let I=1;I<FULL;I++){
  const d=ar(0,N).filter(v=>I>>v&1).reduce((d,v)=>d+p[v],0);
  const vis=s.reduce((d,e)=>d+((e.A&I)?e.m:0),0);
  assert(vis-d>=t,{t,I,vis,d,E});oneSideCuts++;
 }
 for(const e of marked)for(const v of K)assert(!usable(n,E,v,e),{t,e,v,E});
 // A protected K-source reaching the b-pole permits another-channel return.
 for(let f=0;f<E.length;f++)if(E[f].some(v=>K.has(v))){
  const e=branchEnds.find(i=>marked.has(i)&&edgeChannel[i]!==edgeChannel[f]);
  assert(e!==undefined&&connected(n,E,new Set([f,e])),{t,E,f,e});oneSidePairs++;
 }
 oneSide++;
}
console.log(JSON.stringify({oneSide,oneSideCuts,oneSidePairs,arithmetic}));

let rankThree=0,independentCuts=0,oneEnd=0,centerPair=0;
for(let k=2;k<=5;k++)for(let o=2;o<=5;o++){
 const n=k+o, fixed=ar(1,k).map(v=>[v-1,v]).concat(ar(k+1,n).map(v=>[v-1,v]));
 const pool=ar(0,k).flatMap(v=>ar(k,n).map(w=>[v,w]));
 for(let a=0;a<pool.length;a++)for(let b=a+1;b<pool.length;b++)for(let c=b+1;c<pool.length;c++)for(let d=c+1;d<pool.length;d++){
  const cuts=[a,b,c,d].map(i=>pool[i]),E=[...fixed,...cuts],deg=Array(n).fill(0);
  for(const [x,y] of E){deg[x]++;deg[y]++;}
  if(deg.some(d=>d%2))continue;
  const outward=ar(fixed.length,E.length), O=ar(k-1,fixed.length);
  const f=outward.find(i=>O.every(e=>connected(n,E,new Set([i,e]))));
  assert(f!==undefined,{k,o,E,cuts,deg});
  if(deg[k]===4||deg[n-1]===4)oneEnd++;else centerPair++;
  independentCuts+=O.length;rankThree++;
 }
}
console.log(JSON.stringify({rankThree,independentCuts,oneEnd,centerPair}));
