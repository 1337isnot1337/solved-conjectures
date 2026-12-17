'use strict';
const A=require('node:assert/strict');
const bits=(n,mask)=>Array.from({length:n},(_,i)=>i).filter(i=>mask&(1<<i));
const maskOf=v=>1<<v;
function tree(n,es){
 const p=Array.from({length:n},(_,i)=>i);
 function root(v){while(p[v]!==v)v=p[v];return v;}
 if(es.length!==n-1)return false;
 for(const [u,v] of es){
  const a=root(u),b=root(v);if(a===b)return false;p[a]=b;
 }
 return true;
}
function bruteRobust(n,profiles){
 function dfs(i,es){
  if(i===profiles.length)return tree(n,es);
  const [a,b]=profiles[i];
  for(const u of bits(n,a))for(const v of bits(n,b))if(!dfs(i+1,[...es,[u,v]]))return false;
  return true;
 }
 return dfs(0,[]);
}
function depsRobust(n,profiles){
 const es=profiles.map(([a,b])=>[bits(n,a)[0],bits(n,b)[0]]);
 if(!tree(n,es))return false;
 const adj=Array.from({length:n},()=>[]),D=es.map(()=>new Set());
 es.forEach(([u,v],i)=>{adj[u].push([v,i]);adj[v].push([u,i]);});
 function path(u,v,p){
  if(u===v)return [];
  for(const [w,e] of adj[u])if(w!==p){const z=path(w,v,u);if(z!==null)return [e,...z];}
  return null;
 }
 for(let i=0;i<profiles.length;i++){
  const [a,b]=profiles[i];
  for(const u of bits(n,a))for(const v of bits(n,b)){
   const z=path(u,v,-1);
   if(!z.includes(i))return false;
   z.filter(e=>e!==i).forEach(e=>D[i].add(e));
  }
 }
 const mark=D.map(()=>0);
 function cyc(i){
  if(mark[i])return mark[i]===1;
  mark[i]=1;
  for(const j of D[i])if(cyc(j))return true;
  mark[i]=2;return false;
 }
 return !D.some((_,i)=>cyc(i));
}
function options(P,H){
 const out=[];
 H.forEach((e,i)=>{
  const J=P.map((a,j)=>a&e?j:-1).filter(j=>j>=0);
  if(J.length===2){const [a,b]=J;out.push({P:P.filter((_,j)=>j!==a&&j!==b).concat(P[a]|P[b]).sort((x,y)=>x-y),i,profiles:[P[a]&e,P[b]&e]});}
 });
 return out;
}
function greedy(n,H){
 let P=Array.from({length:n},(_,i)=>1<<i), marked=new Map();
 for(;;){
  const z=options(P,H)[0];if(!z)return {P,marked};
  A(!marked.has(z.i));marked.set(z.i,z.profiles);P=z.P;
 }
}
function terminals(n,H){
 const endings=new Set(),seen=new Set();
 function work(P){
  const key=P.join(',');if(seen.has(key))return;seen.add(key);
  const o=options(P,H);
  if(!o.length)endings.add(key);
  for(const z of o)work(z.P);
 }
 work(Array.from({length:n},(_,i)=>1<<i));
 return endings;
}
function matching(n,profiles,quotas){
 const clones=[];
 quotas.forEach((p,v)=>{for(let k=0;k<2*p;k++)clones.push(v);});
 const owner=clones.map(()=>-1);
 function augment(i,seen){
  for(let j=0;j<clones.length;j++)if((profiles[i]&(1<<clones[j]))&&!seen[j]){
   seen[j]=true;
   if(owner[j]===-1||augment(owner[j],seen)){owner[j]=i;return true;}
  }
  return false;
 }
 for(let i=0;i<profiles.length;i++)if(!augment(i,owner.map(()=>false)))return null;
 const out=profiles.map(()=>-1);
 owner.forEach((i,j)=>out[i]=clones[j]);
 return out;
}
let seed=13671;
function pick(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let pass=0;
for(let k=0;k<3500;k++){
 const n=2+pick(4),U=(1<<n)-1,profiles=[];
 for(let i=1;i<n;i++){
  const a=1+pick(U-1);let b=pick(U+1)&(U^a);
  if(!b)b=(U^a)&-(U^a);
  profiles.push([a,b]);
 }
 const x=depsRobust(n,profiles);A.equal(x,bruteRobust(n,profiles));pass+=Number(x);
}
A(pass>0&&pass<3500);
let connected=0;
for(let k=0;k<2000;k++){
 const n=3+pick(4),U=(1<<n)-1,t=Math.ceil((n-1)/2), H=Array.from({length:3+pick(8)},()=>1+pick(U));
 const {P,marked}=greedy(n,H);
 A.deepEqual([...terminals(n,H)],[P.join(',')]);
 if(P.length!==1)continue;
 connected++;
 A(depsRobust(n,[...marked.values()]));
 const quotas=Array(n).fill(t);
 H.forEach(x=>quotas[bits(n,x)[0]]++);
 const full=H.flatMap((x,j)=>marked.get(j)||[x,x]);
 for(let j=0;j<n*t;j++)full.push(U,U);
 const result=matching(n,full,quotas);A(result);
 const es=[];for(let j=0;j<H.length;j++)if(marked.has(j))es.push([result[2*j],result[2*j+1]]);
 A(tree(n,es));
}
A(connected>0&&connected<2000);
console.log('Split seats: 3500 dependency-vs-brute comparisons ('+pass+' robust); 2000 greedy confluence comparisons ('+connected+' connected exact assignments).');
