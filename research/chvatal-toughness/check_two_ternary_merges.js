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
for(const sizes of [[2,2,5,2,4],[3,3,2,3,4],[8,8,9,8,8],[9,8,9,8,9]])for(const second of [true,false]){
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
  const a=bit(P[k-1]),b=bit(P[k])|(k===1&&P.length>=4?bit(P[3]):0n);internal.push(shared(a|b,[a,b]));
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

// Plant a tight alternating cut Z and a tight cut Z-minus-one-center-leaf.
// Deliberately fragile ternary choices fail their one-miss cut unless one
// block is protected by a qualifying slot visible after the removal.
{
 const sizes=[3,3,3,3,3],n=15,U=bit(n)-1n,t=7,parts=sizes.map((_,i)=>[3*i,3*i+1,3*i+2]);
 const mask=P=>P.reduce((m,v)=>m|bit(v),0n), pm=parts.map(mask), x=parts[2][0], y=parts[2][1];
 const Z=mask(parts.flatMap(P=>[P[0],P[2]])), H=Z^bit(x), O=U^Z;
 const type=[pm[0]|pm[1]|pm[2],pm[2]|pm[3]|pm[4]], cross=[[],[]];
 const E=[],S=[],d=Array(n).fill(0),F=[];
 function add(m,v,p){A(m&bit(v));const j=E.length;E.push(m);S.push(p||[m,m]);d[v]++;return j;}
 for(const P of parts)for(let j=1;j<P.length;j++){
   const u=P[j-1],v=P[j],a=bit(u),b=bit(v);
   F.push(add(a|b,(a&Z)?u:v,[a,b]));
 }
 for(let j=0;j<t-1;j++)add(bit(x)|bit(y),x);
 for(let j=0;j<t;j++)add(bit(x)|bit(parts[2][2]),parts[2][2]);
 for(let u=0;u<n;u++)if(u!==x)for(let k=0;k<2;k++)if(bit(u)&type[k]){
  const m=type[k]&(bit(u)&H?H:O);
  for(let j=0;j<t+1;j++)cross[k].push(add(m,u));
 }
 for(let j=0;j<t;j++){
  const k=j%2,v=parts[k===0?0:4][1];cross[k].push(add(type[k]&~bit(x),v));
 }
 const f0=bit(parts[0][0])|bit(parts[1][1])|bit(x), f1=bit(parts[3][0])|bit(parts[4][1])|bit(x);
 const e0=add(f0,parts[0][0]),e1=add(f1,parts[3][0]);cross[0].push(e0);cross[1].push(e1);
 const deficit=[];
 for(let X=1n;X<U;X++){
   const req=d.reduce((a,z,v)=>a+((X&bit(v))?z:0),0);
   const sur=E.filter(e=>e&X).length-req;A(sur>=t);
   const miss=F.filter(j=>Boolean(S[j][0]&X)===Boolean(S[j][1]&X)).length;
   if(sur===t&&miss<=1)deficit.push(X);
 }
 A(deficit.includes(H)&&deficit.includes(Z));
 const safe=cross[1].find(j=>(E[j]&pm[3]&H)&&(E[j]&pm[2]&H));
 A(safe!==undefined&&safe!==e1);
 function splitBlock(k,j,iso){
  const family=k===0?[0,1,2]:[2,3,4];
  const used=new Set([j]);S[j]=[E[j]&pm[iso],E[j]&~pm[iso]];
  for(const z of family)if(z!==iso){
   const g=cross[k].find(e=>!used.has(e)&&e!==(k===0?e0:e1));
   used.add(g);S[g]=[E[g]&pm[z],E[g]&~pm[z]];
  }
 }
 splitBlock(0,e0,0);splitBlock(1,safe,3);
 for(let X=1n;X<U;X++){
  const req=d.reduce((a,z,v)=>a+((X&bit(v))?z:0),0);
  A(S.flat().filter(e=>e&X).length>=2*req);
 }
 const M=matching(S.flat(),d),p=Array.from({length:n},(_,v)=>v);
 function root(v){while(p[v]!==v)v=p[v];return v;}
 for(let j=0;j<E.length;j++)p[root(M[2*j])]=root(M[2*j+1]);
 A(p.every((_,v)=>root(v)===root(0)));
 console.log('Center-fragility replay: planted tight Z and Z-minus-leaf; the repaired choices pass every literal Hall cut.');
}

{
 const links=[
  [1n,10n],[2n,4n],[8n,16n], // a robust path with one broad side on labels 0..4
  [32n,64n],[64n,128n]      // other part labels 5..7
 ];
 // The broad side of slot 0 lies in the other path-side component both
 // before and after replacing 0-1 by 0-3.
 const U=(1n<<8n)-1n;
 const F=[];
 const hit=(p,X)=>Number(!!(p[0]&X))+Number(!!(p[1]&X));
 function pop(x){let n=0;for(;x;x&=x-1n)n++;return n;}
 for(let X=1n;X<U;X++)if(links.filter(p=>hit(p,X)!==1).length<=1)F.push(X);
 let pairs=0, moves=0;
 for(const I of F)for(const J of F){
  if(!(I&J)||(I|J)===U)continue;
  if(links.some(([a,b])=>((a|b)&I)&&((a|b)&J)&&!((a|b)&I&J)))continue;
  pairs++;A(pop(I^J)<=2);
  const e=links.findIndex(p=>hit(p,I)!==1),f=links.findIndex(p=>hit(p,J)!==1);
  if(e>=0&&f>=0&&e!==f&&pop(I&~J)===1&&pop(J&~I)===1){
   moves++;
   if(hit(links[e],I)===0)A(links.every(p=>hit(p,I|J)===1));
   else A(Boolean(((I&~J)&(links[e][0]|links[e][1]))));
  }
 }
 A(pairs>0&&moves>0);
 console.log('Pair-adapted robust trees: '+pairs+' eligible overlap comparisons and '+moves+' two-flip transitions audited on mixed-depth profiles.');
}

for(const sizes of [[1,1,8,1,1],[8,1,1,1,1]]){
 const n=12,t=6,U=bit(n)-1n;
 let cur=0;const parts=sizes.map(s=>Array.from({length:s},()=>cur++)),a=sizes.indexOf(8),L=parts[a];
 const mask=P=>P.reduce((m,v)=>m|bit(v),0n),pm=parts.map(mask),I=mask(L.filter((_,i)=>i%2===0)),O=U^I;
 const group=[[0,1,2],[2,3,4]],types=group.map(g=>g.reduce((m,i)=>m|pm[i],0n)),S=[],E=[],d=Array(n).fill(0),cross=[[],[]];
 function add(e,v,p){A(e&bit(v));const z=E.length;E.push(e);S.push(p||[e,e]);d[v]++;return z;}
 for(let j=1;j<L.length;j++){
  const x=bit(L[j-1]),y=bit(L[j]);
  add(x|y,(x&I)?L[j-1]:L[j],[x,y]);
 }
 for(let v=0;v<n;v++)for(let k=0;k<2;k++)if(types[k]&bit(v)){
   for(let w=0;w<t+1;w++)cross[k].push(add(types[k]&(bit(v)&I?U:O),v));
 }
 const k=group.findIndex(P=>P.includes(a));
 for(let j=0;j<t;j++)cross[k].push(add(types[k],L[1]));
 const tight=[];
 for(let X=1n;X<U;X++){
  const req=d.reduce((s,p,v)=>s+((X&bit(v))?p:0),0),sur=E.filter(e=>e&X).length-req;
  A(sur>=t);if(sur===t)tight.push(X);
 }
 A.deepEqual(tight,[I]);
 for(let k=0;k<2;k++){
   const z=cross[k].find(j=>!(E[j]&I)),rest=cross[k].filter(j=>j!==z);
   A(z!==undefined);
   [z,...rest.slice(0,2)].forEach((j,v)=>{const g=group[k][v];S[j]=[E[j]&pm[g],E[j]&~pm[g]];});
 }
 const actual=matching(S.flat(),d),p=Array.from({length:n},(_,v)=>v);
 function root(v){while(p[v]!==v)v=p[v];return v;}
 for(let j=0;j<E.length;j++)p[root(actual[2*j])]=root(actual[2*j+1]);
 A(p.every((_,v)=>root(v)===root(0)));
}
console.log('One-width slack: both placements of a sole nonsingleton part passed literal Hall with a planted tight family seeing no singleton.');
