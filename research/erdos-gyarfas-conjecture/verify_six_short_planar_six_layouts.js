
const R=[0,1,2,3,4,5], raw=process.argv[2]||'1', z=+raw, I=new Set(R);
const C=(A,k)=>k===0?[[]]:A.flatMap((u,i)=>C(A.slice(i+1),k-1).map(p=>[u,...p]));
const P=A=>A.length?A.flatMap((u,i)=>P(A.filter((v,j)=>j!==i)).map(p=>[u,...p])):[[]];
const es=f=>f.map((u,i)=>[u,f[(i+1)%f.length]]), ek=(u,v)=>u<v?u*1024+v:v*1024+u;
const co=u=>u<6?+(u>=3):u%2;
const counts={};const bump=k=>counts[k]=(counts[k]??0)+1;
const subsets=[...C(R,4),...C(R,3),...C(R,2),...C(R,1)];
const V=process.argv[4].split(',').map(Number);
const keyf=f=>f.map((_,i)=>f.slice(i).concat(f.slice(0,i)).join(',')).sort()[0];
const cfg=process.argv[3]||'3333';
let nDone=0;const stream=process.argv[5]==='--stream';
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
    if(k>0&&V[k]===V[k-1]&&JSON.stringify(T[k])===JSON.stringify(T[k-1])&&keyf(f)<keyf(F[k-1]))return;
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
  for(let i=0;i<T.length;i++){
    const t=T[i],s=t.length,ell=V[i]-2*s;
    let a=0;for(let j=0;j<s;j++)for(let k=j+1;k<s;k++)
      if(T.some((h,z)=>z!==i&&h.includes(t[j])&&h.includes(t[k])))a++;
    if(s===ell ? a!==s : s && (s-a<1 || s-a>ell-s))return;
    if(a>T.length-1)return;
  }
  bump('compatible-edge-count');
  const sig=(TT)=>TT.map((v,i)=>[V[i],v.length,v.join(',')]).sort((a,b)=>b[0]-a[0]||b[1]-a[1]||a[2].localeCompare(b[2])).map(x=>x[2]).join(';');
  const key=sig(T);
  for(const p of P([0,1,2]))for(const q of P([3,4,5]))for(const mp of [p.concat(q),q.concat(p)]){
    if(sig(T.map(w=>w.map(x=>mp[x]).sort((a,b)=>a-b)))<key)return;
  }
  bump('orbits');
  nDone++;run(T);return;
 }
 let n=+cfg[k];
 for(let i=lo;i<subsets.length;i++){
  const t=subsets[i];if(t.length!==n)continue;
  if(T.some(s=>s.filter(v=>t.includes(v)).length>2))continue;
  choose(k+1,[...T,t],V[k+1]===V[k]&&cfg[k+1]===cfg[k]?i:0);
 }
}
choose(0,[],0);
const expected={"18,10,10,10/6333":{},"18,10,10,10/6332":{},"18,10,10,10/6331":{},"18,10,10,10/633":{},"18,10,10,10/6322":{},"18,10,10,10/6321":{},"18,10,10,10/6222":{},"18,10,10,10/5333":{},"18,10,10,10/5332":{},"18,10,10,10/5331":{},"18,10,10,10/5322":{},"18,10,10,10/4333":{"signatures":252},"18,10,10,10/4332":{"signatures":288},"18,10,10,10/3333":{"signatures":192},"14,14,10,10/4433":{"signatures":126,"compatible-edge-count":54,"orbits":2,"layouts":2,"physical":2,"cycle":2},"14,14,10,10/4432":{"signatures":324,"compatible-edge-count":36,"orbits":1},"14,14,10,10/4431":{"signatures":72},"14,14,10,10/4422":{"signatures":72,"compatible-edge-count":18,"orbits":1,"layouts":12,"physical":12,"cycle":10,"residual":2},"14,14,10,10/4333":{"signatures":756},"14,14,10,10/4332":{"signatures":576},"14,14,10,10/4233":{"signatures":288},"14,14,10,10/3333":{"signatures":288},"14,10,10,10,10/43333":{"signatures":234,"compatible-edge-count":72,"orbits":2,"layouts":4,"physical":4,"cycle":4},"14,10,10,10,10/43221":{"signatures":1260},"14,10,10,10,10/33222":{"signatures":1416},"14,10,10,10,10/23333":{"signatures":2772},"14,10,10,10,10/43332":{"signatures":3996,"compatible-edge-count":72,"orbits":1},"14,10,10,10,10/43331":{"signatures":2052},"14,10,10,10,10/23332":{"signatures":5976},"14,10,10,10,10/4333":{"signatures":252},"14,10,10,10,10/23331":{"signatures":756},"14,10,10,10,10/42222":{"signatures":216,"compatible-edge-count":18,"orbits":1,"layouts":286,"physical":286,"cycle":244,"residual":42},"14,10,10,10,10/43322":{"signatures":7920,"compatible-edge-count":252,"orbits":5,"layouts":24,"physical":24,"cycle":22,"residual":2},"14,10,10,10,10/23322":{"signatures":2088},"14,10,10,10,10/33333":{"signatures":2340},"14,10,10,10,10/13333":{"signatures":756},"14,10,10,10,10/43321":{"signatures":4428,"compatible-edge-count":36,"orbits":1},"14,10,10,10,10/13332":{"signatures":756},"14,10,10,10,10/33332":{"signatures":11088},"14,10,10,10,10/4332":{"signatures":288},"14,10,10,10,10/43311":{"signatures":342},"14,10,10,10,10/33331":{"signatures":3024},"14,10,10,10,10/3333":{"signatures":192},"14,10,10,10,10/43222":{"signatures":3312},"14,10,10,10,10/33322":{"signatures":9072},"14,10,10,10,10/33321":{"signatures":2268},"10,10,10,10,10,10/33331":{"signatures":756},"10,10,10,10,10,10/333333":{"signatures":144,"compatible-edge-count":42,"orbits":2,"layouts":4,"physical":4,"cycle":4},"10,10,10,10,10,10/3333":{"signatures":48},"10,10,10,10,10,10/333332":{"signatures":4212},"10,10,10,10,10,10/333331":{"signatures":2916},"10,10,10,10,10,10/33333":{"signatures":468},"10,10,10,10,10,10/333222":{"signatures":36570,"compatible-edge-count":90,"orbits":3},"10,10,10,10,10,10/332222":{"signatures":19233,"compatible-edge-count":45,"orbits":2,"layouts":622,"physical":622,"cycle":622},"10,10,10,10,10,10/333322":{"signatures":23292,"compatible-edge-count":108,"orbits":3,"layouts":30,"physical":30,"cycle":30},"10,10,10,10,10,10/333221":{"signatures":33564,"compatible-edge-count":48,"orbits":2},"10,10,10,10,10,10/33322":{"signatures":3024},"10,10,10,10,10,10/332221":{"signatures":14688},"10,10,10,10,10,10/333321":{"signatures":21492},"10,10,10,10,10,10/33222":{"signatures":708},"10,10,10,10,10,10/333211":{"signatures":7854,"compatible-edge-count":6,"orbits":1},"10,10,10,10,10,10/33332":{"signatures":2772},"10,10,10,10,10,10/33321":{"signatures":756},"10,10,10,10,10,10/333311":{"signatures":4272},"10,10,10,10,10,10/332211":{"signatures":2538},"10,10,10,10,10,10/333111":{"signatures":336},"10,10,10,10,10,10/322222":{"signatures":3114,"compatible-edge-count":18,"orbits":1,"layouts":340,"physical":340,"cycle":340},"10,10,10,10,10,10/322221":{"signatures":1512}};
require('node:assert/strict').deepEqual(counts,expected[process.argv[4]+'/'+cfg]);
console.error(JSON.stringify({cfg,virtual:process.argv[4],counts}));
