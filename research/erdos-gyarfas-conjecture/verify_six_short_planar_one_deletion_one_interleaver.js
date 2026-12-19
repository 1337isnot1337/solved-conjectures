
const R=[0,1,2,3,4,5], raw=process.argv[2]||'1', z=+raw, I=new Set([0]), cubic=new Set([2,5]), mate=u=>u===2?5:2;
const C=(A,k)=>k===0?[[]]:A.flatMap((u,i)=>C(A.slice(i+1),k-1).map(p=>[u,...p]));
const P=A=>A.length?A.flatMap((u,i)=>P(A.filter((v,j)=>j!==i)).map(p=>[u,...p])):[[]];
const es=f=>f.map((u,i)=>[u,f[(i+1)%f.length]]), ek=(u,v)=>u<v?u*1024+v:v*1024+u;
const co=u=>u<6?+(u>=3):u%2;
const counts={};const bump=k=>counts[k]=(counts[k]??0)+1;
const subsets=[...C(R,3),...C(R,2),...C(R,1)];
const keyf=f=>f.map((_,i)=>f.slice(i).concat(f.slice(0,i)).join(',')).sort()[0];
const cfg=process.argv[3]||'33';
let nDone=0;const stream=process.argv[4]==='--stream';
function run(T){
 const target=R.map(u=>T.filter(t=>t.includes(u)).length);
 const F=[];
 function interfaceInfo(complete){
  const E=[...new Set([...F.flatMap(es).map(([u,v])=>ek(u,v)),ek(2,5)])],D={};
  for(let e of E){let u=e>>10,v=e%1024;(D[u]??=[]).push(v);(D[v]??=[]).push(u);}
  if(Object.keys(D).some(u=>D[u].length>(u<6&&!cubic.has(+u)?4:3)))return null;
  const OP=[];
  for(const u of R){
   if(!D[u]){OP.push([{}]);continue;}
   const turns=[];
   for(let j=0;j<F.length;j++){let f=F[j],k=f.indexOf(u);if(k!==-1)turns.push([f[(k+f.length-1)%f.length],f[(k+1)%f.length],+T[j].includes(u)]);}
   if(I.has(u)&&target[u]===2&&turns.length===2&&!turns[0].slice(0,2).some(x=>turns[1].slice(0,2).includes(x)))return null;
   const N=D[u],d=cubic.has(u)?3:4,rot0=[...N,...Array.from({length:d-N.length},(_,i)=>-1-i)],M=new Map();
   for(const rot of P(rot0.slice(1)).map(x=>[rot0[0],...x])){
    if(turns.some(([u,v])=>rot[(rot.indexOf(u)+1)%d]!==v))continue;
    let b=cubic.has(u)?[0,0,1]:I.has(u)?[0,1,0,1]:[0,0,1,1];
    for(let h=0;h<d;h++){
     if(!cubic.has(u)&&b[h]!==0)continue;
     const T=Object.fromEntries(rot.map((v,j)=>[v,b[(h+j)%d]]));
     if(cubic.has(u)&&T[mate(u)]!==0)continue;
     if(turns.some(([u,v,s])=>(T[u]^T[v])!==s))continue;
     M.set(JSON.stringify(N.map(v=>T[v])),T);
     if(!complete)break;
    }
    if(!complete&&M.size)break;
   }
   if(!M.size)return null;OP.push([...M.values()]);
  }
  return {E,D,OP};
 }
 function done(S){
  const {E,D,OP}=S;
  const seenDouble=F.reduce((n,f,j)=>n+ +es(f).some(([u,v])=>ek(u,v)===ek(2,5)),0);
  if(seenDouble>1)return;
  for(let j=0;j<F.length;j++)if(es(F[j]).some(([u,v])=>ek(u,v)===ek(2,5)) && !(T[j].includes(2)!==T[j].includes(5)))return;
  bump('layouts');
  for(let e of E){
   let u=e>>10,v=e%1024;if(I.has(u)&&I.has(v)&&F.filter(f=>es(f).some(([a,b])=>ek(a,b)===e)).length===1){bump('unpaired');return;}
  }
  let M=[];
  function expand(r){
   if(r<6){for(let m of OP[r]){M.push(m);expand(r+1);M.pop();}return;}
   const a={};function edge(u,v){(a[u]??=[]).push(v);(a[v]??=[]).push(u);}
   for(let u=0;u<6;u++){edge(500+3*u,501+3*u);edge(501+3*u,502+3*u);}
   for(let e of E){let u=e>>10,v=e%1024;edge(u<6?500+3*u+2*M[u][v]:u,v<6?500+3*v+2*M[v][u]:v);}
   function go(p){for(let w of a[p.at(-1)]){if(w===p[0]&&[4,8,16].includes(p.length))return true;if(w>p[0]&&!p.includes(w)&&p.length<16&&go([...p,w]))return true;}return false;}
   edge(508,517);
   bump('physical');
   if(Object.keys(a).some(u=>go([+u]))){bump('cycle');return;}
   bump('residual');if(stream)console.log(JSON.stringify({F,T,M}));
  }expand(0);
 }
 function visit(k,old){
  if(k===2){const S=interfaceInfo(true);if(S)done(S);return;}
  const t=T[k],L=10-2*t.length;
  // Anchor first switched root; then traverse the face, using switched or silent vertices and anonymous ordinary slots.
  let f=[t[0]];
  function fill(j,more){
   if(j===L){
    if(!t.every(x=>f.includes(x)))return;
    // Two faces may meet in one vertex, or one oppositely oriented common edge.
    for(let g of F){const p=f.filter(u=>g.includes(u));if(p.length>2)return;
      if(p.length===2&&!es(f).some(([u,v])=>p.includes(u)&&p.includes(v)&&es(g).some(([a,b])=>u===b&&v===a)))return;}
    if(k&&JSON.stringify(T[k])===JSON.stringify(T[k-1])&&keyf(f)<keyf(F[k-1]))return;
    if(f.includes(2)&&f.includes(5)&&!es(f).some(([u,v])=>ek(u,v)===ek(2,5)))return;
    F.push(f.slice());if(interfaceInfo(false))visit(k+1,more);F.pop();return;
   }
   const cl=co(t[0])^(j%2);
   const lack=t.filter(v=>!f.includes(v));const availColor=lack.filter(v=>co(v)===cl);
   const need=availColor.length, avail=Math.ceil((L-j)/2);if(need>avail)return;
   const u=20+2*more.length+cl;
   const opts=[...availColor,...(need<avail?[...R.filter(v=>!I.has(v)&&!t.includes(v)&&co(v)===cl),...more.filter(x=>co(x)===cl),u]:[])];
   for(const v of opts){
    if(f.includes(v))continue;
    if(F.some(g=>g.includes(v)&&f.filter(x=>g.includes(x)).length>=2))continue;
    f.push(v);fill(j+1,v===u?[...more,v]:more);f.pop();
   }
  }fill(1,old);
 }
 visit(0,[]);
}
function choose(k,T,lo){
 if(k===2){
  if(!R.every(u=>{let n=T.filter(t=>t.includes(u)).length;return cubic.has(u)?n<=2:I.has(u)?n===2:n>=1&&n<=2;}))return;
  if(R.some(u=>R.some(v=>u<v&&T.filter(t=>t.includes(u)&&t.includes(v)).length>(co(u)===co(v)?1:2))))return;
  bump('signatures');
  nDone++;run(T);return;
 }
 let n=+cfg[k];
 for(let i=lo;i<subsets.length;i++){
  const t=subsets[i];if(t.length!==n)continue;
  if(T.some(s=>s.filter(v=>t.includes(v)).length>2))continue;
  choose(k+1,[...T,t],i);
 }
}
choose(0,[],0);
require('node:assert/strict').deepEqual(counts,cfg==='32'?{signatures:3,layouts:28,physical:28,residual:28}:{signatures:8,layouts:28,physical:48,residual:8,cycle:40});
console.error(JSON.stringify({z,cfg,counts}));
