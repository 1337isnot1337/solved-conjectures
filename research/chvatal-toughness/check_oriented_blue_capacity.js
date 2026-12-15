'use strict';
const assert=require('node:assert/strict');
let seed=611392;
const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
let cases=0,marked=0,caps=0,odd=0;
for(let test=0;test<80;test++){
 const n=7+rand(10), b=Array.from({length:n},()=>32+rand(16)), r=b.map(x=>x+rand(x+1));
 if(r.reduce((a,x)=>a+x,0)%2){const i=r.findIndex((x,i)=>x<2*b[i]);if(i>=0)r[i]++;else throw Error('even totals when all demands are full');}
 const d=r.slice(), arcs=[];
 while(d.some(Boolean)){
  const p=d.map((_,i)=>i).sort((a,b)=>d[b]-d[a]),u=p[0],v=p[1];
  assert.ok(d[v]>0);d[u]--;d[v]--;arcs.push([u,v,false]);
 }
 const O=r.map((m,i)=>m%2?i:-1).filter(i=>i>=0);odd+=O.length;
 for(let j=0;j<O.length;j+=2)arcs.push([O[j],O[j+1],true]);
 const inc=b.map(()=>[]);
 arcs.forEach(([u,v],i)=>{inc[u].push(i);inc[v].push(i);});
 const seen=new Set(), orient=[];
 for(let root=0;root<n;root++){
  const walk=[root];
  while(walk.length){
   const u=walk.at(-1);
   if(!inc[u].length){walk.pop();continue;}
   const i=inc[u].pop();
   if(seen.has(i))continue;seen.add(i);
   const [a,z,dummy]=arcs[i],v=a===u?z:a;
   if(!dummy)orient.push([u,v]);
   walk.push(v);
  }
 }
 const out=b.map(()=>0),ins=b.map(()=>0);
 orient.forEach(([u,v])=>{out[u]++;ins[v]++;});
 for(let v=0;v<n;v++){
  assert.equal(out[v]+ins[v],r[v]);assert.ok(Math.abs(out[v]-ins[v])<=1);
 }
 const R=b.map(x=>Math.floor(x/8)), cap=b.map(x=>Math.ceil(x/4)), N=2*n+2, src=2*n,sink=src+1;
 const c=Array.from({length:N},()=>Array(N).fill(0));
 for(let i=0;i<n;i++){
  c[src][i]=R[i];c[n+i][sink]=cap[i];assert.ok(out[i]>=4*R[i]&&ins[i]<=b[i]);
 }
 orient.forEach(([u,v])=>c[u][n+v]++);
 let value=0;
 for(;;){
   const par=c.map(()=>-1),Q=[src];par[src]=src;
   for(let j=0;j<Q.length&&par[sink]<0;j++)
     for(let i=0;i<N;i++)if(par[i]<0&&c[Q[j]][i]>0){par[i]=Q[j];Q.push(i);}
   if(par[sink]<0)break;
   for(let i=sink;i!==src;i=par[i]){c[par[i]][i]--;c[i][par[i]]++;}
   value++;
 }
 assert.equal(value,R.reduce((a,x)=>a+x,0));
 for(let i=0;i<n;i++){
   assert.ok(c[sink][n+i]<=cap[i]);caps++;
 }
 marked+=value;cases++;
}
console.log('Oriented capacity preflight: '+cases+' multigraphs, '+marked+' marked arcs, '+caps+' checked receiving caps, '+odd+' odd-degree incidences balanced.');
