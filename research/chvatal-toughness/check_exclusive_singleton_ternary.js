'use strict';
const A=require('node:assert/strict');
const bit=v=>1n<<BigInt(v);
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

const n=15,U=bit(n)-1n,t=7,parts=[[0,1,2],[3],[4,5,6],[7,8,9,10],[11,12,13,14]],s=3,x=4,y=5;
const mask=P=>P.reduce((m,v)=>m|bit(v),0n),pm=parts.map(mask),Z=mask(parts.flatMap(P=>P.length===1?[]:P.filter((_,i)=>i%2===0))),H=Z^bit(x),O=U^Z;
const G=[[0,1,2],[2,3,4]],types=G.map(g=>g.reduce((m,i)=>m|pm[i],0n)),E=[],S=[],p=Array(n).fill(0),F=[],cross=[[],[]];
function add(mask,v,pr){A(mask&bit(v));const j=E.length;E.push(mask);S.push(pr||[mask,mask]);p[v]++;return j;}
for(const P of parts)for(let k=1;k<P.length;k++){
 const u=P[k-1],v=P[k];
 F.push(add(bit(u)|bit(v),Z&bit(u)?u:v,[bit(u),bit(v)]));
}
for(let j=0;j<t-1;j++)add(bit(x)|bit(y),x);
for(let j=0;j<t;j++)add(bit(x)|bit(6),6);
for(let v=0;v<n;v++)if(v!==x)for(let b=0;b<2;b++)if(bit(v)&types[b]){
 const e=types[b]&(bit(v)&H?(H|bit(s)):O);
 for(let j=0;j<t+1;j++)cross[b].push(add(e,v));
}
for(let i=0;i<t;i++){
 const b=i%2;
 cross[b].push(add(types[b]&~bit(x),b===0?1:8));
}
const left=add(bit(0)|bit(s)|bit(x),0),right=add(bit(7)|bit(12)|bit(x),7);cross[0].push(left);cross[1].push(right);
const crit=[];
for(let X=1n;X<U;X++){
 const d=p.reduce((a,v,i)=>a+((X&bit(i))?v:0),0),r=E.filter(e=>e&X).length-d;
 A(r>=t);
 const misses=F.filter(j=>Boolean(S[j][0]&X)===Boolean(S[j][1]&X)).length;
 if(r===t&&misses<=1)crit.push(X);
}
A(crit.includes(Z)&&crit.includes(H));
const safe=cross[1].find(j=>(E[j]&H&pm[3])&&(E[j]&H&pm[2]));A(safe!==undefined&&safe!==right);
function split(b,j,a){
 S[j]=[E[j]&pm[a],E[j]&~pm[a]];
 const used=new Set([j]);
 for(const p of G[b])if(p!==a){const i=cross[b].find(k=>!used.has(k));S[i]=[E[i]&pm[p],E[i]&~pm[p]];used.add(i);}
}
split(0,left,0);split(1,safe,3);
for(let X=1n;X<U;X++){
 const d=p.reduce((a,v,i)=>a+((X&bit(i))?v:0),0);
 A(S.flat().filter(e=>e&X).length>=2*d);
}
const M=matching(S.flat(),p),parent=Array.from({length:n},(_,i)=>i);
function root(v){while(parent[v]!==v)v=parent[v];return v;}
for(let i=0;i<E.length;i++)parent[root(M[2*i])]=root(M[2*i+1]);
A(parent.every((_,j)=>root(j)===root(0)));
console.log('Exclusive singleton at full width: planted zero-miss and center-removal cuts pass literal Hall and connected seat matching.');
