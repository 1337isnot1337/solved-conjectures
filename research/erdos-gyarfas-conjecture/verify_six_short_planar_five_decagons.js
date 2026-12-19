
const R=[0,1,2,3,4,5], raw=process.argv[2]||'1', z=+raw, I=new Set([0,1,3,4,5]);
const C=(A,k)=>k===0?[[]]:A.flatMap((u,i)=>C(A.slice(i+1),k-1).map(p=>[u,...p]));
const P=A=>A.length?A.flatMap((u,i)=>P(A.filter((v,j)=>j!==i)).map(p=>[u,...p])):[[]];
const es=f=>f.map((u,i)=>[u,f[(i+1)%f.length]]), ek=(u,v)=>u<v?u*1024+v:v*1024+u;
const co=u=>u<6?+(u>=3):u%2;
const counts={};const bump=k=>counts[k]=(counts[k]??0)+1;
const subsets=[...C(R,4),...C(R,3),...C(R,2),...C(R,1)];
const V=[10,10,10,10,10];
const keyf=f=>f.map((_,i)=>f.slice(i).concat(f.slice(0,i)).join(',')).sort()[0];
const cfg=process.argv[3]||'3333';
let nDone=0;const stream=process.argv[4]==='--stream';
function run(T){
 const target=R.map(u=>T.filter(t=>t.includes(u)).length);
 const F=[];
 const allowedEdge={};
 for(let u of I)for(let v of I)if(u<v)allowedEdge[ek(u,v)]=T.filter(t=>t.includes(u)&&t.includes(v)).length;
 function interfaceInfo(complete){
  const E=[...new Set(F.flatMap(es).map(([u,v])=>ek(u,v)))],D={};
  for(let e of E){let u=e>>10,v=e%1024;(D[u]??=[]).push(v);(D[v]??=[]).push(u);}
  if(Object.keys(D).some(u=>D[u].length>(u<6?4:3)))return null;
  for(const e of E){const x=e>>10,y=e%1024;if(I.has(x)&&I.has(y)&&allowedEdge[e]!==2)return null;}
  for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++){
    const v=T[i].find(u=>I.has(u)&&target[u]===2&&T[j].includes(u));
    if(v!==undefined&&F[i].filter(u=>F[j].includes(u)).length!==2)return null;
  }
  const OP=[];
  for(const u of R){
   if(!D[u]){OP.push([{}]);continue;}
   const turns=[];
   for(let j=0;j<F.length;j++){let f=F[j],k=f.indexOf(u);if(k!==-1)turns.push([f[(k+f.length-1)%f.length],f[(k+1)%f.length],+T[j].includes(u)]);}
   if(I.has(u)&&target[u]===2&&turns.length===2&&!turns[0].slice(0,2).some(x=>turns[1].slice(0,2).includes(x)))return null;
   const N=D[u],rot0=[...N,...Array.from({length:4-N.length},(_,i)=>-1-i)],M=new Map();
   for(const rot of P(rot0.slice(1)).map(x=>[rot0[0],...x])){
    if(turns.some(([u,v])=>rot[(rot.indexOf(u)+1)%4]!==v))continue;
    let b=I.has(u)?[0,1,0,1]:[0,0,1,1];
    for(let h=0;h<4;h++){
     if(b[h]!==0)continue;
     const T=Object.fromEntries(rot.map((v,j)=>[v,b[(h+j)%4]]));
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
   bump('physical');
   if(Object.keys(a).some(u=>go([+u]))){bump('cycle');return;}
   bump('residual');if(stream)console.log(JSON.stringify({F,T,M}));
  }expand(0);
 }
 function visit(k,old){
  if(k===cfg.length){const S=interfaceInfo(true);if(S)done(S);return;}
  const t=T[k],L=V[k]-2*t.length;
  // Anchor first switched root; then traverse the face, using switched or silent vertices and anonymous ordinary slots.
  let f=[t[0]];
  function fill(j,more){
   if(j===L){
    if(!t.every(x=>f.includes(x)))return;
    // Two faces may meet in one vertex, or one oppositely oriented common edge.
    for(let g of F){const p=f.filter(u=>g.includes(u));if(p.length>2)return;
      if(p.length===2&&!es(f).some(([u,v])=>p.includes(u)&&p.includes(v)&&es(g).some(([a,b])=>u===b&&v===a)))return;}
    if(k>0&&JSON.stringify(T[k])===JSON.stringify(T[k-1])&&keyf(f)<keyf(F[k-1]))return;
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
 if(k===cfg.length){
  if(!R.every(u=>{let n=T.filter(t=>t.includes(u)).length;return I.has(u)?n>=2&&n<=4:n>=1&&n<=2;}))return;
  if(R.some(u=>R.some(v=>u<v&&T.filter(t=>t.includes(u)&&t.includes(v)).length>(co(u)===co(v)?1:2))))return;
  bump('signatures');
  const word=A=>A.slice().sort((a,b)=>b.length-a.length || a.join(',').localeCompare(b.join(','))).map(a=>a.join(',')).join(';');
  const key=word(T);
  for(const p of P([0,1]))for(const q of P([3,4,5])){
    const map=[...p,2,...q];
    if(word(T.map(w=>w.map(x=>map[x]).sort((a,b)=>a-b)))<key)return;
  }
  bump('orbits');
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
const expected={
'32222':{signatures:252,orbits:26,layouts:446,physical:446,cycle:374,residual:72},
'33221':{signatures:792,orbits:72},
'33222':{signatures:2448,orbits:223,layouts:210,physical:210,cycle:210},
'33311':{signatures:150,orbits:15},
'3332':{signatures:126,orbits:12},
'33321':{signatures:2414,orbits:213},
'33322':{signatures:5090,orbits:446,layouts:22,physical:22,cycle:22},
'3333':{signatures:126,orbits:14},
'33331':{signatures:1160,orbits:107},
'33332':{signatures:2766,orbits:240,layouts:12,physical:12,cycle:12},
'33333':{signatures:288,orbits:25,layouts:4,physical:4,cycle:4}};
require('node:assert/strict').deepEqual(counts,expected[cfg]);
console.error(JSON.stringify({z,cfg,counts}));
