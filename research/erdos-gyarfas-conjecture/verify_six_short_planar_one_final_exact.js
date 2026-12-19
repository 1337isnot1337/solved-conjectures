
const R=[0,1,2,3,4,5], raw=process.argv[2]||'1', z=+raw, I=new Set((process.argv[5]||'').split('').map(Number).filter(u=>u>=0)), pairs=process.argv[2]==='3'?[[0,3],[1,4],[2,5]]:process.argv[2]==='2'?[[1,4],[2,5]]:[[2,5]], cubic=new Set(pairs.flat()), mate=u=>u<3?u+3:u-3;
const C=(A,k)=>k===0?[[]]:A.flatMap((u,i)=>C(A.slice(i+1),k-1).map(p=>[u,...p]));
const P=A=>A.length?A.flatMap((u,i)=>P(A.filter((v,j)=>j!==i)).map(p=>[u,...p])):[[]];
const es=f=>f.map((u,i)=>[u,f[(i+1)%f.length]]), ek=(u,v)=>u<v?u*1024+v:v*1024+u;
const co=u=>u<6?+(u>=3):u%2;
const counts={};const bump=k=>counts[k]=(counts[k]??0)+1;
const subsets=[...C(R,6),...C(R,5),...C(R,4),...C(R,3),...C(R,2),...C(R,1)];
const VF=process.argv[4].split(',').map(Number);
const keyf=f=>f.map((_,i)=>f.slice(i).concat(f.slice(0,i)).join(',')).sort()[0];
const cfg=process.argv[3]||'33';
let samples=[];let nDone=0;
function run(T){
 let plans=[VF.map(()=>[])];
 for(const [u,v] of pairs){
   const au=T.some(t=>t.includes(u)),bv=T.some(t=>t.includes(v));
   if(au&&bv)continue;
   if(!au&&!bv)return;
   const w=au?u:v;
   plans=plans.flatMap(P=>T.flatMap((t,i)=>t.includes(w)?[P.map((row,j)=>j===i?[...row,[u,v]]:row)]:[]));
 }
 for(const plan of plans)runPlan(T,plan);
}
function runPlan(T,plan){
 const target=R.map(u=>T.filter(t=>t.includes(u)).length);
 const F=[], stable=T.map((t,i)=>(VF[i]-6)/4-pairs.filter(([a,b])=>t.includes(a)&&t.includes(b)).length);
 const dst=R.map(u=>T.filter((t,i)=>stable[i]>0&&t.includes(u)).length);
 const pre={};for(const u of I)for(const v of I)if(u<v)pre[ek(u,v)]=T.filter(t=>t.includes(u)&&t.includes(v)).length;
 function interfaceInfo(complete){
  const E=[...new Set([...F.flatMap(es).map(([u,v])=>ek(u,v)),...pairs.map(([u,v])=>ek(u,v))])],D={};
  for(let e of E){let u=e>>10,v=e%1024;(D[u]??=[]).push(v);(D[v]??=[]).push(u);}
  if(Object.keys(D).some(u=>D[u].length>(u<6&&!cubic.has(+u)?4:3)))return null;
  for(const e of E){const u=e>>10,v=e%1024;if(I.has(u)&&I.has(v)&&pre[e]!==2)return null;}
  for(let i=0;i<F.length;i++)for(let j=i+1;j<F.length;j++)if(T[i].some(u=>I.has(u)&&target[u]===2&&T[j].includes(u))&&F[i].filter(u=>F[j].includes(u)).length!==2)return null;
  for(let i=0;i<F.length;i++)if(stable[i]>0)for(let j=i+1;j<F.length;j++)if(stable[j]>0&&T[i].some(u=>I.has(u)&&dst[u]===2&&T[j].includes(u))){
    if(F[i].filter(x=>F[j].includes(x)).length!==2)return null;
  }
  const forced=F.map(f=>f.slice()),EE=new Set(E);
  for(const [u,v] of pairs){
   const fu=F.findIndex((f,i)=>T[i].includes(u)),fv=F.findIndex((f,i)=>T[i].includes(v));
   if(fu<0||fv<0)continue;
   const U=F[fu],W=F[fv],i=U.indexOf(u),j=W.indexOf(v);
   const A=U[(i+U.length-1)%U.length],B=U[(i+1)%U.length],C=W[(j+W.length-1)%W.length],D=W[(j+1)%W.length];
   for(const q of [[u,v,C,B],[v,u,A,D]]){
    const [r,s,w,x]=q;
    if(new Set(q).size!==4||I.has(w)||I.has(x))return null;
    if(forced.some(f=>{const z=q.filter(u=>f.includes(u));if(z.length<2)return z.length===1&&z[0]>=6;if(z.length>2)return true;
      return !es(q).some(([u,v])=>z.includes(u)&&z.includes(v)&&es(f).some(([a,b])=>a===v&&b===u));}))return null;
    es(q).forEach(([a,b])=>EE.add(ek(a,b)));forced.push(q);
   }
  }
  const deg={};for(const e of EE){const a=e>>10,b=e%1024;deg[a]=(deg[a]??0)+1;deg[b]=(deg[b]??0)+1;}
  if(Object.keys(deg).some(a=>deg[a]>(a<6&&!cubic.has(+a)?4:3)))return null;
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
  for(const [a,b] of pairs){
   const e=ek(a,b);
   if(!F.some(f=>es(f).some(([u,v])=>ek(u,v)===e))&&!(T.some(t=>t.includes(a))&&T.some(t=>t.includes(b))))return;
  }
  // Only count excess that remains after directing all moveable tokens away.
  for(const u of R){
    let stable=0;for(let i=0;i<T.length;i++)if(T[i].includes(u)){
      const give=pairs.filter(([a,b])=>T[i].includes(a)&&T[i].includes(b)&&es(F[i]).some(([x,y])=>ek(x,y)===ek(a,b))).length;
      if((VF[i]-6)/4>give&&(!cubic.has(u)||!F[i].includes(mate(u))))++stable;
    }
    if(stable<(I.has(u)?2:1))return;
  }
  bump('layouts');
  for(let e of E){
   let u=e>>10,v=e%1024;if(I.has(u)&&I.has(v)&&F.filter(f=>es(f).some(([a,b])=>ek(a,b)===e)).length===1){bump('unpaired');return;}
  }
  let M=[];
  function expand(r){
   if(r<6){for(let m of OP[r]){M.push(m);expand(r+1);M.pop();}return;}
   const Fplus=F.map(f=>f.slice());const EE=new Set(E);
   for(const [u,v] of pairs){
     const opposite=x=>F.find(f=>f.includes(x)&&!f.includes(mate(x)));
     const U=opposite(u),W=opposite(v);
     if(!U||!W)throw Error('missing opposite switching face');
     const i=U.indexOf(u),j=W.indexOf(v);
     const A=U[(i+U.length-1)%U.length],B=U[(i+1)%U.length],C=W[(j+W.length-1)%W.length],D=W[(j+1)%W.length];
     for(const q of [[u,v,C,B],[v,u,A,D]]){
       const [r,s,w,x]=q;
       if(F.some(f=>es(f).some(([a,b])=>a===r&&b===s)))continue;
       let k=+(M[r][s]!==M[r][x])+ +(M[s][r]!==M[s][w]);
       if(k>1)return;
       if(!k)continue;
       if(new Set(q).size!==4||I.has(w)||I.has(x))return;
       if(Fplus.some(f=>{const z=q.filter(u=>f.includes(u));if(z.length<2)return z.length===1&&z[0]>=6;if(z.length>2)return true;
          return !es(q).some(([u,v])=>z.includes(u)&&z.includes(v)&&es(f).some(([a,b])=>a===v&&b===u));}))return;
       es(q).forEach(([a,b])=>EE.add(ek(a,b)));Fplus.push(q);
     }
   }
   const temp={};for(const e of EE){let a=e>>10,b=e%1024;temp[a]=(temp[a]??0)+1;temp[b]=(temp[b]??0)+1;}
   if(Object.keys(temp).some(a=>temp[a]>(a<6&&!cubic.has(+a)?4:3)))return;
   bump('forced-neighborhood-compatible');
   const a={};function edge(u,v){(a[u]??=[]).push(v);(a[v]??=[]).push(u);}
   for(let u=0;u<6;u++){edge(500+3*u,501+3*u);edge(501+3*u,502+3*u);}
   for(let e of E){let u=e>>10,v=e%1024;edge(u<6?500+3*u+2*M[u][v]:u,v<6?500+3*v+2*M[v][u]:v);}
   function go(p){for(let w of a[p.at(-1)]){if(w===p[0]&&[4,8,16].includes(p.length))return true;if(w>p[0]&&!p.includes(w)&&p.length<16&&go([...p,w]))return true;}return false;}
   for(const [u,v] of pairs)edge(502+3*u,502+3*v);
   bump('physical');
   if(Object.keys(a).some(u=>go([+u]))){bump('cycle');return;}
   bump('residual');if(process.argv[6]==='--stream')console.log(JSON.stringify({F,T,M,pairs,I:[...I]}));else if(samples.length<2)samples.push({F:F.map(f=>f.slice()),T,M:M.slice()});
  }expand(0);
 }
 function visit(k,old){
  if(k===cfg.length){const S=interfaceInfo(true);if(S)done(S);return;}
  const t=T[k],L=VF[k]-2*t.length,needAll=[...new Set([...t,...plan[k].flat()])];
  // Anchor first switched root; then traverse the face, using switched or silent vertices and anonymous ordinary slots.
  let f=[t[0]];
  function fill(j,more){
   if(j===L){
    if(!needAll.every(x=>f.includes(x)))return;
    if(t.some(u=>cubic.has(u)&&target[u]===1&&f.includes(mate(u))))return;
    // Two faces may meet in one vertex, or one oppositely oriented common edge.
    for(let g of F){const p=f.filter(u=>g.includes(u));if(p.length>2||(p.length===1&&p[0]>=6))return;
      if(p.length===2&&!es(f).some(([u,v])=>p.includes(u)&&p.includes(v)&&es(g).some(([a,b])=>u===b&&v===a)))return;}
    if(k&&VF[k]===VF[k-1]&&JSON.stringify(T[k])===JSON.stringify(T[k-1])&&keyf(f)<keyf(F[k-1]))return;
    if(pairs.some(([u,v])=>f.includes(u)&&f.includes(v)))return;
    F.push(f.slice());if(interfaceInfo(false))visit(k+1,more);F.pop();return;
   }
   const cl=co(t[0])^(j%2);
   const lack=needAll.filter(v=>!f.includes(v));const availColor=lack.filter(v=>co(v)===cl);
   const need=availColor.length, avail=Math.ceil((L-j)/2);if(need>avail)return;
   const u=20+2*more.length+cl;
   const opts=[...availColor,...(need<avail?[...R.filter(v=>!I.has(v)&&!needAll.includes(v)&&co(v)===cl),...more.filter(x=>co(x)===cl),u]:[])];
   for(const v of opts){
    if(f.includes(v))continue;
    if(F.some(g=>g.includes(v)&&f.filter(x=>g.includes(x)).length>=2))continue;
    f.push(v);
    const bad=pairs.some(([x,y])=>{
     const ix=f.indexOf(x),iy=f.indexOf(y);
     if(ix>=0&&iy>=0)return Math.abs(ix-iy)!==1&&Math.abs(ix-iy)!==L-1;
     if(!plan[k].some(([a,b])=>a===x&&b===y))return false;
     const h=Math.max(ix,iy);return h>0&&h<f.length-1;
    });
    if(!bad)fill(j+1,v===u?[...more,v]:more);
    f.pop();
   }
  }fill(1,old);
 }
 visit(0,[]);
}
function choose(k,T,lo){
 if(k===cfg.length){
  if(!R.every(u=>{let n=T.filter(t=>t.includes(u)).length;return cubic.has(u)?n>=1&&n<=2:I.has(u)?n>=2&&n<=4:n>=1&&n<=2;}))return;
  if(R.some(u=>R.some(v=>u<v&&T.filter(t=>t.includes(u)&&t.includes(v)).length>(co(u)===co(v)?1:2))))return;
  if(pairs.some(([a,b])=>!T.some(t=>t.includes(a)||t.includes(b))))return;
  if(pairs.some(([u,v])=>!T.some(t=>t.includes(u)&&!t.includes(v))||!T.some(t=>t.includes(v)&&!t.includes(u))))return;
  const stable=T.map((t,i)=>(VF[i]-6)/4-pairs.filter(([a,b])=>t.includes(a)&&t.includes(b)).length);
  if(stable.some(q=>q<0))return;
  if(R.some(u=>T.filter((t,i)=>stable[i]>0&&t.includes(u)&&(!cubic.has(u)||!t.includes(mate(u)))).length<(I.has(u)?2:1)))return;
  bump('signatures');
  for(let j=0;j<T.length;j++){
   const marks=T[j].filter(u=>I.has(u)),s=marks.length,L=VF[j]-2*T[j].length;
   let a=0;for(let k=0;k<s;k++)for(let l=k+1;l<s;l++)if(T.some((t,i)=>i!==j&&t.includes(marks[k])&&t.includes(marks[l])))a++;
   if(s===L?a!==s:s&&(s-a<1||s-a>L-s))return;
  }
  bump('runs');
  if(pairs.length===1&&I.size===4){
    const word=TT=>TT.map((r,i)=>[VF[i],r.length,r.join(',')]).sort((a,b)=>b[0]-a[0]||b[1]-a[1]||a[2].localeCompare(b[2])).map(r=>r[2]).join(';');
    const key=word(T);for(const a of P([0,1]))for(const b of P([3,4]))for(const mp of [a.concat([2],b,[5]),b.concat([5],a,[2])])if(word(T.map(t=>t.map(x=>mp[x]).sort((a,b)=>a-b)))<key)return;
  }
  if(pairs.length===3){
   const word=U=>U.map((r,i)=>[VF[i],r.length,r.join(',')]).sort((a,b)=>b[0]-a[0]||b[1]-a[1]||a[2].localeCompare(b[2])).map(q=>q[2]).join(';');
   const key=word(T);
   for(const p of P([0,1,2]))for(const m of [p.concat(p.map(x=>x+3)),p.map(x=>x+3).concat(p)])if(word(T.map(v=>v.map(u=>m[u]).sort((a,b)=>a-b)))<key)return;
  }
  bump('orbits');nDone++;
  const chunk=+process.env.CHUNK||0, chunks=+process.env.CHUNKS||1;
  if(nDone%chunks===chunk)run(T);return;
 }
 let n=+cfg[k];
 for(let i=lo;i<subsets.length;i++){
  const t=subsets[i];if(t.length!==n)continue;
  if(T.some(s=>s.filter(v=>t.includes(v)).length>2))continue;
  choose(k+1,[...T,t],VF[k+1]===VF[k]&&cfg[k+1]===cfg[k]?i:0);
 }
}
choose(0,[],0);
console.log(JSON.stringify({z,cfg,counts,samples}));
