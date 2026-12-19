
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
let samples=[];let nDone=0;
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
   bump('residual');if(process.argv[5]==='--stream')console.log(JSON.stringify({F,T,M}));else if(samples.length<3)samples.push({F:F.map(f=>f.slice()),T,M:M.slice()});
  }expand(0);
 }

 function visit(k,old){
  if(k===6){const S=interfaceInfo(true);if(S)done(S);return;}
  const t=T[k],L=6;
  for(let off=2;off<=4;off++){
   if((co(t[0])^co(t[1]))!==(off%2))continue;
   const slots=Array(6).fill(null);slots[0]=t[0];slots[off]=t[1];
   const obligations=[];
   for(let a=0;a<F.length;a++){
    const g=F[a];
    for(const ri of [0,off]){
     const r=slots[ri],j=g.indexOf(r);
     if(j<0)continue;
     obligations.push([[ (ri+1)%6,g[(j+5)%6] ],[(ri+5)%6,g[(j+1)%6]]]);
    }
   }
   function oblig(h){
    if(h<obligations.length){
     for(const [j,u] of obligations[h]){
      if(u<6)continue;
      if(slots[j]!==null&&slots[j]!==u||slots.some((v,i)=>v===u&&i!==j))continue;
      const v=slots[j];slots[j]=u;oblig(h+1);slots[j]=v;
     }
     return;
    }
    const f=slots.slice();
    function fill(j,more){
     if(j===L){
      for(let g of F){const p=f.filter(u=>g.includes(u));if(p.length>2)return;
       if(p.length===2&&!es(f).some(([u,v])=>p.includes(u)&&p.includes(v)&&es(g).some(([a,b])=>u===b&&v===a)))return;
       if(p.length===1&&p[0]>=6)return; // at a cubic vertex two incident faces must share an edge
      }
      F.push(f.slice());if(interfaceInfo(false))visit(k+1,more);F.pop();return;
     }
     if(f[j]!==null){fill(j+1,more);return;}
     const cl=co(t[0])^(j%2), n=20+2*more.length+cl;
     for(const v of [...more.filter(x=>co(x)===cl),n]){
      if(f.includes(v))continue;
      if(F.some(g=>g.includes(v)&&f.filter(x=>x!==null&&g.includes(x)).length>=2))continue;
      f[j]=v;fill(j+1,v===n?[...more,v]:more);f[j]=null;
     }
    }
    fill(0,old);
   }
   oblig(0);
  }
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
  nDone++;
  const groups=[];const rem=T.map((_,j)=>j);
  while(rem.length){let order=[rem.shift()];for(;;){let j=rem.findIndex(v=>T[v].some(u=>T[order.at(-1)].includes(u)));if(j<0)break;order.push(rem.splice(j,1)[0]);}groups.push(order);}
  if(groups.some(k=>k.length===2))return;
  bump('cyclic-profile');
  T=groups.flat().map(i=>T[i]);
  const chunk=+process.env.CHUNK||0, chunks=+process.env.CHUNKS||1;
  if(nDone%chunks===chunk)run(T);return;
 }
 let n=+cfg[k];
 for(let i=lo;i<subsets.length;i++){
  const t=subsets[i];if(t.length!==n)continue;
  if(T.some(s=>s.filter(v=>t.includes(v)).length>2))continue;
  choose(k+1,[...T,t],V[k+1]===V[k]&&cfg[k+1]===cfg[k]?i:0);
 }
}
choose(0,[],0);
require('node:assert/strict').deepEqual(counts,{signatures:103,'compatible-edge-count':103,orbits:8,'cyclic-profile':5,layouts:9344,physical:9344,cycle:8962,residual:382});
console.error(JSON.stringify({z,cfg,counts}));
