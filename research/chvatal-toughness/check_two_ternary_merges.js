'use strict';
const A=require('node:assert/strict');
const bit=i=>1n<<BigInt(i);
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
let tested=0;
for(const sizes of [[8,8,9,8,8],[9,8,9,8,9]])for(const second of [true,false]){
 const n=sizes.reduce((x,y)=>x+y,0),t=(n-1)/2,U=bit(n)-1n;
 let cur=0;const parts=sizes.map(s=>Array.from({length:s},()=>cur++));
 const mask=P=>P.reduce((m,v)=>m|bit(v),0n), pm=parts.map(mask), I=mask(parts.flatMap(P=>P.filter((_,i)=>!(i%2)))),J=U^I;
 const sides=[pm[0]|pm[1]|pm[2],pm[2]|pm[3]|pm[4]];
 const S=[],E=[],d=Array(n).fill(0),internal=[],cross=[[],[]];
 const pick=(m)=>{for(let i=0;i<n;i++)if(m&bit(i))return i;throw Error('empty');};
 let mixed=0;
 function add(e,u,p){A(e&bit(u));const z=E.length;E.push(e);d[u]++;S.push(p||[e,e]);return z;}
 function shared(e,p){return add(e,pick(e&(mixed++<t?I:J)),p);}
 for(const P of parts)for(let k=1;k<P.length;k++){
  const a=bit(P[k-1]),b=bit(P[k]);internal.push(shared(a|b,[a,b]));
 }
 for(let k=0;k<2;k++)for(let z=0;z<2;z++)cross[k].push(shared(sides[k]));
 A.equal(mixed,2*t);
 if(!second)cross[0].push(add(sides[0],pick(sides[0]&I)));
 for(let u=0;u<n;u++)for(let k=0;k<2;k++)if(sides[k]&bit(u)){
  const e=sides[k]&(bit(u)&I?I:J);
  for(let z=0;z<t+1;z++)cross[k].push(add(e,u));
 }
 const cuts=new Set();
 for(const miss of [-1,...internal]){
  for(let roles=0;roles<32;roles++){
   let X=0n, j=0;
   for(let b=0;b<5;b++){
    let c=(roles>>b)&1;
    for(let v=0;v<parts[b].length;v++){
     if(v>0&&internal[j++]!==miss)c^=1;
     if(c)X|=bit(parts[b][v]);
    }
   }
   if(X&&X!==U)cuts.add(X);
  }
 }
 function surplus(X){return E.filter(e=>e&X).length-d.reduce((a,w,v)=>a+((X&bit(v))?w:0),0);}
 const crit=[...cuts].filter(m=>surplus(m)===t);
 A(crit.includes(I));A.equal(crit.length,second?2:1);if(second)A(crit.includes(J));
 for(let k=0;k<2;k++){
  const group=k===0?[0,1,2]:[2,3,4],used=new Set(),roles=new Set();
  for(const X of crit){
   const j=cross[k].find(j=>!used.has(j)&&group.filter(g=>E[j]&pm[g]&X).length>=2);
   const g=group.find(g=>!roles.has(g)&&(E[j]&pm[g]&X));
   A(j!==undefined&&g!==undefined);used.add(j);roles.add(g);S[j]=[E[j]&pm[g],E[j]&~pm[g]];
  }
  for(const g of group)if(!roles.has(g)){
   const j=cross[k].find(x=>!used.has(x));used.add(j);S[j]=[E[j]&pm[g],E[j]&~pm[g]];
  }
 }
 for(const X of cuts)A(S.flat().filter(e=>e&X).length>=2*d.reduce((s,w,v)=>s+((X&bit(v))?w:0),0));
 const M=matching(S.flat(),d),p=Array.from({length:n},(_,v)=>v);
 function root(v){while(p[v]!==v)v=p[v];return v;}
 for(let j=0;j<E.length;j++)p[root(M[2*j])]=root(M[2*j+1]);
 A(p.every((_,v)=>root(v)===root(0)));
 tested++;
}
console.log('Two overlapping ternary merges: '+tested+' large five-part models, all zero/one-miss cuts and actual connected seat matchings replayed.');
