'use strict';
const A=require('node:assert/strict');
const n=6,G=[3,12,48],U=(1<<n)-1;
const bit=v=>1<<v;
function roles(e,X){const m=G.map(g=>!!(e&X&g));return m.filter(Boolean).length<2?[]:m.flatMap((v,i)=>v?[i]:[]);}
function saves(e,i,X){return Boolean(e&X&G[i])&&Boolean(e&X&(U^G[i]));}
function brute(E,Z,D){
 function go(i,used,opts){
  if(i===3)return opts.filter(([e,r])=>saves(e,r,Z)).length>=2&&D.every(x=>opts.some(([e,r])=>saves(e,r,Z^bit(x))));
  for(let j=0;j<E.length;j++)if(!used.has(j)){
   used.add(j);if(go(i+1,used,[...opts,[E[j],i]]))return true;used.delete(j);
  }
  return false;
 }
 return go(0,new Set,[]);
}
let st=641395;function p(n){st=(Math.imul(st,1664525)+1013904223)>>>0;return(st>>>8)%n;}
let checked=0,repeat=0;
for(let z=0;z<10000;z++){
 const E=Array.from({length:3+p(5)},()=>1+p(U)), Z=1+p(U);
 if(E.filter(e=>roles(e,Z).length>=2).length<2)continue;
 const D=Array.from({length:n},(_,i)=>i).filter(i=>(Z&bit(i))&&E.filter(e=>roles(e,Z^bit(i)).length>=2).length>=2);
 if(!D.length)continue;
 A(brute(E,Z,D),JSON.stringify({E,Z,D}));
 checked++;repeat+=Number(D.length>=2);
}
A(checked>0&&repeat>0);
console.log('Deletion-safe isolate selection: '+checked+' eligible random menus, including '+repeat+' with at least two deletions; all checked by role enumeration.');

function matching(prof,d){
 const n=d.length,N=prof.length+n+2,source=N-2,sink=N-1,G=Array.from({length:N},()=>[]);
 function arc(a,b,c){G[a].push({b,c,r:G[b].length});G[b].push({b:a,c:0,r:G[a].length-1});}
 prof.forEach((m,i)=>{arc(source,i,1);for(let v=0;v<n;v++)if(m&(1n<<BigInt(v)))arc(i,prof.length+v,1);});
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

{
 const t=11,n=23,U=(1n<<23n)-1n,b=v=>1n<<BigInt(v);
 const P=[[0,1,2,3,4],[5,6,7,8,9],[10],[11,12,13,14,15,16],[17,18,19,20,21,22]];
 const M=P.map(L=>L.reduce((m,v)=>m|b(v),0n)), macro=[M[0]|M[1]|M[2],M[3],M[4]];
 const E=[],S=[],p=Array(n).fill(0),F=[],T=[],Q=[];
 const add=(e,v,pair)=>{A(e&b(v));const i=E.length;E.push(e);S.push(pair||[e,e]);p[v]++;return i;};
 for(const L of P)if(L.length>1)for(let i=0;i<L.length;i++){
  const u=L[i],v=L[(i+1)%L.length];
  for(let j=0;j<t;j++){
   const fixed=j===0&&i+1<L.length,id=add(b(u)|b(v),u,fixed?[b(u),b(v)]:null);
   if(fixed)F.push(id);
  }
 }
 const types=[[0,3,4],[0,1,2],[0,1,2],[0,3,4],[1,3,4]], r=P.map(L=>L[0]);
 for(let k=0;k<5;k++)for(let j=0;j<t;j++){
  const e=types[k].reduce((m,v)=>m|b(r[v]),0n),i=add(e,r[k]);
  (types[k].includes(2)?T:Q).push(i);
 }
 for(let a=0;a<5;a++){
  const seen=new Set([a]),q=[a];for(let i=0;i<q.length;i++)for(const v of types[q[i]])if(!seen.has(v)){seen.add(v);q.push(v);}
  A.equal(seen.size,5);
 }
 for(const miss of [-1,...F])for(let cfg=0;cfg<32;cfg++){
  let I=0n,z=0;
  for(let j=0;j<5;j++){
   let x=(cfg>>j)&1;
   P[j].forEach((v,k)=>{if(k&&F[z++]!==miss)x^=1;if(x)I|=b(v);});
  }
  if(!I||I===U)continue;
  const s=E.filter(e=>e&I).length-p.reduce((a,d,v)=>a+((I&b(v))?d:0),0);
  A(s>t);
 }
 for(let i=0;i<3;i++){
  S[T[i]]=[E[T[i]]&M[i],E[T[i]]&(U^M[i])];
  S[Q[i]]=[E[Q[i]]&macro[i],E[Q[i]]&(U^macro[i])];
 }
 const actual=matching(S.flat(),p),par=Array.from({length:n},(_,i)=>i);
 function root(v){while(par[v]!==v)v=par[v];return v;}
 for(let j=0;j<E.length;j++)par[root(actual[2*j])]=root(actual[2*j+1]);
 A(par.every((_,v)=>root(v)===root(0)));
 console.log('Full-width t=11 D=5t: two different singleton-free link triples; quotient reserve, all near cuts, and connected matching checked.');
}
