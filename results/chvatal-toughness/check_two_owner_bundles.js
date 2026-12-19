'use strict';
const assert=require('node:assert/strict');
let seed=781447;
const rand=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
function connected(E,n,mask){
 let have=1,old;
 do{
  old=have;
  E.forEach(([a,b],i)=>{if(mask>>i&1){const bits=(1<<a)|(1<<b);if(have&bits)have|=bits;}});
 }while(old!==have);
 return have===(1<<n)-1;
}
function balanced(E,n,mask){
 const d=new Int16Array(n);
 E.forEach(([a,b],i)=>{if(mask>>i&1){d[a]++;d[b]--;}});
 return d.every(x=>x===0);
}
let fixtures=0,backbones=0,pairs=0,cutTests=0,feasible=0;
for(let j=0;j<220;j++){
 const n=2+rand(5),m=n+rand(7),D=[];
 for(let i=0;i<m;i++){const a=rand(n),b=(a+1+rand(n-1))%n;D.push([a,b]);}
 const all=((1<<m)-1);
 if(!connected(D,n,all))continue;
 fixtures++;
 const fs=[];
 for(let i=0;i<=all;i++)if(balanced(D,n,i))fs.push(i);
 const possible=new Set();
 for(const a of fs)for(const b of fs){++pairs;possible.add(a^b);}
 for(let S=1;S<=all;S++){
  if(!connected(D,n,S))continue;
  let parity=0;D.forEach(([a,b],i)=>{if(S>>i&1) parity^=(1<<a)|(1<<b);});
  if(parity)continue;
  ++backbones; let ok=true;
  for(let k=1;k<(1<<n)-1;k++){
   let out=0,inc=0,cross=0;
   D.forEach(([a,b],i)=>{
    const x=(k>>a)&1,y=(k>>b)&1;
    if(x===y)return;
    if(x)out++;else inc++;
    if(S>>i&1)cross++;
   });
   assert.equal(cross%2,0);
   if(cross/2>Math.min(out,inc))ok=false;++cutTests;
  }
  if(ok)feasible++;
  assert.equal(possible.has(S),ok);
 }
}
let funnels=0,funCuts=0;
for(let t=1;t<=8;t++) for(let l=1;l<=2*t+2;l++){
 const n=l+2, D=[];
 for(let i=0;i<l;i++)for(let j=0;j<t;j++)D.push([0,2+i],[2+i,1]);
 for(let j=0;j<t;j++)D.push([1,0]); ++funnels;
 if(n<=13)for(let k=1;k<(1<<n)-1;k++){
  let out=0,inc=0;for(const [a,b] of D){const x=(k>>a)&1,y=(k>>b)&1;if(x&&!y)out++;if(!x&&y)inc++;}
  assert(Math.min(out,inc)>=t);++funCuts;
 }
 function reverse(indices,remaining){
  const s=new Set();for(const i of indices){s.add(2*t*i);s.add(2*t*i+1);}
  for(let j=0;j<remaining;j++)s.add(2*t*l+j);
  const balance=new Int16Array(n);for(const f of s){const [a,b]=D[f];balance[a]++;balance[b]--;}
  assert(balance.every(x=>!x));return s;
 }
 const first=Array.from({length:Math.min(l,t)},(_,i)=>i);
 const second=Array.from({length:Math.min(l-first.length,t)},(_,i)=>t+i);
 const F=reverse(first,first.length),G=reverse(second,second.length);
 const E=D.filter((_,i)=>F.has(i)!==G.has(i));
 const reached=new Set([0]); let before;
 do{before=reached.size;for(const [a,b] of E)if(reached.has(a)||reached.has(b)){reached.add(a);reached.add(b);}}while(before!==reached.size);
 assert.equal(reached.size===n,l<=2*t);
}
assert(backbones&&feasible&&backbones>feasible);
console.log(JSON.stringify({fixtures,backbones,pairs,cutTests,feasible,funnels,funCuts}));

let arbitrary=0,noRigid=0,flexMixed=0,singleBack=0,auditedCuts=0;
for(let z=0;z<26000;z++){
 const l=rand(9),n=l+2,t=Math.max(1,Math.ceil(l/2));
 const E=[],arc=Array.from({length:n},()=>Array.from({length:n},()=>[]));
 function edge(a,b,k){while(k--) {arc[a][b].push(E.length);E.push([a,b]);}}
 for(let j=2;j<n;j++){
  const kind=rand(4);
  if(kind===0){edge(0,j,t+rand(2));edge(j,1,t+rand(2));}
  else if(kind===1){edge(1,j,t+rand(2));edge(j,0,t+rand(2));}
  else for(const h of [0,1]){edge(h,j,rand(t+2));edge(j,h,rand(t+2));}
 }
 edge(0,1,rand(t+2));edge(1,0,rand(t+2));
 let strong=true;
 for(let k=1;k<(1<<n)-1;k++){
  let out=0;for(const [a,b] of E)if((k>>a&1)&&!(k>>b&1))out++;
  auditedCuts++;if(out<t){strong=false;break;}
 }
 if(!strong)continue;
 const first=[], second=[], L=[[],[]], flex=[];
 const ownerProof=(a,b,v)=>[arc[a][v],arc[v][b]];
 let direction=0;
 for(let v=2;v<n;v++){
  const h=[0,1].find(h=>arc[h][v].length&&arc[v][h].length);
  if(h!==undefined){flex.push({v,digon:[arc[h][v][0],arc[v][h][0]]});continue;}
  const f=arc[0][v].length&&arc[v][1].length;
  assert(f||arc[1][v].length&&arc[v][0].length);
  L[f?0:1].push(v);
 }
 if(L[1].length>L[0].length)direction=1;
 const plus=L[direction],minus=L[1-direction],a=direction,b=1-direction;
 if(plus.length){
  if(flex.length)flexMixed++;
  first.push(...flex.flatMap(q=>q.digon));
  const k=Math.max(0,plus.length-t), split=[plus.slice(0,k),plus.slice(k)];
  const negative=[minus.slice(0,k),minus.slice(k)], seen=[new Map(),new Map()];
  for(let j=0;j<2;j++){
   const FF=j===0?first:second, want=split[j].length;
   for(const v of split[j])FF.push(...ownerProof(a,b,v).map(q=>q[0]));
   for(const v of negative[j])seen[j].set(v,1);
   let remaining=want-negative[j].length;
   const dead=new Set(FF);
   for(let v=2;v<n;v++){
    const arms=ownerProof(b,a,v).map(q=>q.filter(i=>!dead.has(i)));
    const cap=Math.min(...arms.map(q=>q.length)), prior=seen[j].get(v)||0;
    assert(prior<=cap);
    const x=Math.min(remaining,cap-prior);seen[j].set(v,prior+x);remaining-=x;
   }
   const direct=arc[b][a].slice(0,remaining);assert(direct.length===remaining);FF.push(...direct);
   for(let v=2;v<n;v++){
    const amt=seen[j].get(v)||0;
    if(!amt)continue;
    const arms=ownerProof(b,a,v).map(q=>q.filter(i=>!dead.has(i)));
    const move=j===1&&minus.includes(v)&&seen[0].get(v)===amt;
    if(move){assert(arms[0].length>amt);FF.push(...arms[0].slice(1,amt+1),...arms[1].slice(0,amt));}
    else FF.push(...arms[0].slice(0,amt),...arms[1].slice(0,amt));
   }
  }
 } else {
  ++noRigid;
  function options(a,b){
   const acc=[];if(arc[a][b].length)acc.push({v:-1,arcs:[arc[a][b][0]]});
   for(let v=2;v<n;v++){const p=ownerProof(a,b,v);if(p.every(q=>q.length))acc.push({v,arcs:p.map(q=>q[0])});}
   return acc;
  }
  const X=options(0,1),Y=options(1,0);assert(X.length&&Y.length);
  let x=X[0],y=Y[0],good=false;
  for(const p of X)for(const q of Y)if(p.v===-1||q.v===-1||p.v!==q.v){x=p;y=q;good=true;}
  if(!good)singleBack++;
  for(const leaf of flex)if(good||leaf.v!==x.v)first.push(...leaf.digon);
  second.push(...x.arcs,...y.arcs);
 }
 function flow(F){const degree=new Int16Array(n);F.forEach(i=>{const [a,b]=E[i];degree[a]++;degree[b]--;});return degree.every(x=>x===0);}
 assert.equal(new Set(first).size,first.length);assert.equal(new Set(second).size,second.length);
 assert(flow(first)&&flow(second));
 const F=new Set(first),G=new Set(second),vis=new Set([0]),W=[0];
 const adj=Array.from({length:n},()=>[]);
 E.forEach(([a,b],i)=>{if(F.has(i)!==G.has(i)){adj[a].push(b);adj[b].push(a);}});
 for(let j=0;j<W.length;j++)for(const v of adj[W[j]])if(!vis.has(v)){vis.add(v);W.push(v);}
 assert.equal(vis.size,n);
 ++arbitrary;
}
assert(noRigid>0&&flexMixed>0&&singleBack>0);
console.log(JSON.stringify({arbitrary,noRigid,flexMixed,singleBack,auditedCuts}));
