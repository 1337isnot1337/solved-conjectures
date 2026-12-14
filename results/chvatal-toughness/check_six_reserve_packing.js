'use strict';
const A=require('node:assert/strict');const bit=v=>1n<<BigInt(v);
function matching(prof,d){
 const n=d.length,N=prof.length+n+2,source=N-2,sink=N-1,G=Array.from({length:N},()=>[]);
 function arc(a,b,c){G[a].push({b,c,r:G[b].length});G[b].push({b:a,c:0,r:G[a].length-1});}
 prof.forEach((m,i)=>{arc(source,i,1);for(let v=0;v<n;v++)if(m&bit(v))arc(i,prof.length+v,1);});
 d.forEach((p,v)=>arc(prof.length+v,sink,2*p));
 let total=0;
 for(;;){
  const L=Array(N).fill(-1),Q=[source];L[source]=0;
  for(let i=0;i<Q.length;i++)for(const e of G[Q[i]])if(e.c&&L[e.b]<0){L[e.b]=L[Q[i]]+1;Q.push(e.b);}
  if(L[sink]<0)break;
  const p=Array(N).fill(0);
  function dfs(u,f){
   if(u===sink)return f;
   for(;p[u]<G[u].length;p[u]++){
    const e=G[u][p[u]];
    if(e.c&&L[e.b]===L[u]+1){
     const x=dfs(e.b,Math.min(f,e.c));
     if(x){e.c-=x;G[e.b][e.r].c+=x;return x;}
    }
   }
   return 0;
  }
  for(let f;(f=dfs(source,1e9));)total+=f;
 }
 A.equal(total,prof.length);
 return prof.map((_,i)=>G[i].find(e=>e.b>=prof.length&&e.b<prof.length+n&&!e.c).b-prof.length);
}

let seed=18691;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return(seed>>>8)%n;}
function pop(x){let n=0;for(;x;x&=x-1)n++;return n;}
function closure(P,H){
 for(;;){
  const e=H.find(e=>P.filter(s=>s&e).length===2);
  if(e===undefined)return P;
  const a=P.filter(s=>s&e),b=P.filter(s=>!(s&e));P=b.concat(a[0]|a[1]);
 }
}
let low=0,pack=0,exact=0;
for(let i=0;i<3800;i++){
 const n=4+rand(2),U=(1<<n)-1,E=[];
 for(let j=0;j<n;j++)for(let k=0;k<1+rand(3);k++){
  let m=1<<j;while(pop(m)<3)m|=1<<rand(n);
  if(rand(5)===0)m|=1<<rand(n);
  E.push({m,o:j,w:1+rand(3)});
 }
 let t=Infinity;
 for(let s=1;s<U;s++)t=Math.min(t,E.filter(e=>!(s&(1<<e.o))&&(s&e.m)).reduce((x,e)=>x+e.w,0));
 if(!t)continue;
 const H=E.flatMap(e=>Array(e.w).fill(e.m)),D=H.reduce((x,m)=>x+pop(m)-2,0);
 if(n===5)for(let c=0;c<5;c++)for(let L=1;L<U;L++)if(!(L&(1<<c))&&pop(L)===2){
  const R=U^L^(1<<c), M=H.filter(e=>pop(e)===3&&(e&L)&&(e&R)).length;
  A(D+M>=6*t);pack++;
 }
 if(D<=6*t-1){
  low++;const ok=H.some(e=>pop(e)===3&&H.filter(a=>e===a).length>=3&&closure([e,...Array.from({length:n},(_,i)=>1<<i).filter(v=>!(e&v))],H).length===1);
  // Replicating all slots by 5 preserves all projected types, ratios,
  // and ensures at least three copies of any candidate triple.
  if(t>=5)A(ok);else A(H.some(e=>pop(e)===3&&closure([e,...Array.from({length:n},(_,i)=>1<<i).filter(v=>!(e&v))],H).length===1));
 }
}
A(pack>0&&low>0);
{
 const n=11,U=bit(n)-1n,t=5,p=Array(n).fill(0), H=[],S=[],s=9,u=10;
 function add(e,v,pr){A(e&bit(v));const j=H.length;H.push(e);S.push(pr||[e,e]);p[v]++;return j;}
 for(let k=0;k<3;k++)for(let i=0;i<3;i++){
  const a=3*k+i,b=3*k+(i+1)%3;
  for(let j=0;j<t;j++)add(bit(a)|bit(b),a,i<2&&j===0?[bit(a),bit(b)]:null);
 }
 const T=bit(0)|bit(3)|bit(s),R=bit(3)|bit(6)|bit(u);
 const l=[],r=[];
 for(let j=0;j<t;j++){
  l.push(add(T,0),add(T,s),add(T,3));
  r.push(add(R,6),add(R,u),add(R,3));
 }
 A.equal(l.length+r.length,6*t); A.equal(H.filter(e=>(e&bit(3))===0n&&(e&bit(0))&&(e&bit(6))).length,0);
 S[l[0]]=[bit(0),bit(3)];S[r[0]]=[bit(3),bit(6)];
 S[l[1]]=[bit(s),bit(0)|bit(3)];S[r[1]]=[bit(u),bit(3)|bit(6)];
 for(let X=1n;X<U;X++){
  const d=p.reduce((a,v,i)=>a+((X&bit(i))?v:0),0);
  A(H.filter(e=>e&X).length-d>=t);
  A(S.flat().filter(e=>e&X).length>=2*d);
 }
 const res=matching(S.flat(),p),par=Array.from({length:n},(_,i)=>i);
 function root(v){while(par[v]!==v)v=par[v];return v;}
 for(let i=0;i<H.length;i++)par[root(res[2*i])]=root(res[2*i+1]);
 A(par.every((_,v)=>root(v)===root(0)));exact++;
}
console.log('Six-reserve packing: '+pack+' weighted wing comparisons, '+low+' low-excess closure checks, and '+exact+' full-width two-sponsor matching at sharp packing excess.');
