'use strict';
const assert=require('node:assert/strict');
let seed=7472;
const rand=m=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>16)%m;
function capped(adj,marks){
 const rev=adj.map(()=>[]), tags=adj.map(()=>new Map()), queue=[];
 adj.forEach((row,v)=>row.forEach(w=>rev[w].push(v)));
 function put(v,c,parent){
  if(tags[v].has(c)||tags[v].size===2)return;
  tags[v].set(c,parent);queue.push([v,c]);
 }
 for(const [v,c] of marks) put(v,c,null);
 for(let j=0;j<queue.length;j++){
  const [v,c]=queue[j]; for(const w of rev[v])put(w,c,v);
 }
 return tags;
}
function full(adj,marks,s){
 const seen=new Set([s]), q=[s];
 for(let j=0;j<q.length;j++)for(const w of adj[q[j]])if(!seen.has(w)){seen.add(w);q.push(w);}
 return new Set(marks.filter(([v])=>seen.has(v)).map(([v,c])=>c));
}
let vertices=0,subsets=0,scan=0,paths=0;
for(let rep=0;rep<2000;rep++){
 const n=2+rand(12),cN=1+rand(7);
 const adj=Array.from({length:n},()=>Array.from({length:rand(5)},()=>rand(n)));
 const marks=Array.from({length:rand(2*n)},()=>[rand(n),rand(cN)]);
 const charge=adj.map(()=>rand(9)), f=Array.from({length:cN},()=>rand(8));
 const got=capped(adj,marks), want=adj.map((_,v)=>full(adj,marks,v));
 const dH=want.reduce((s,z,i)=>s+(z.size?charge[i]:0),0), B=f.map(()=>0);
 for(let v=0;v<n;v++){
  ++vertices;assert.equal(got[v].size,Math.min(2,want[v].size));
  if(want[v].size===1) B[[...want[v]][0]]+=charge[v];
  for(const c of got[v].keys()){
   assert(want[v].has(c)); let w=v,len=0;
   while(got[w].get(c)!==null){
    const x=got[w].get(c); assert(adj[w].includes(x)); w=x;
    assert(++len<n);
   }
   assert(marks.some(([x,i])=>x===w&&i===c));++paths;
  }
 }
 for(let c=0;c<cN;c++)for(let j=0;j<3;j++){
  const targets=Array.from({length:rand(n+1)},()=>rand(n));
  assert.equal(targets.some(v=>[...got[v].keys()].some(i=>i!==c)),
               targets.some(v=>[...want[v]].some(i=>i!==c))); ++scan;
 }
 const formula=dH+f.reduce((s,x,i)=>s+Math.max(0,2*x-B[i]),0);
 let max=-Infinity;
 for(let I=0;I<1<<cN;I++){
  let val=0;
  for(let i=0;i<cN;i++)if(I&(1<<i))val+=2*f[i];
  for(let v=0;v<n;v++){
   if(want[v].size&&f.every((_,i)=>!(I&(1<<i))||[...want[v]].some(c=>c!==i)))val+=charge[v];
  }
  max=Math.max(max,val); ++subsets;
 }
 assert.equal(formula,max);
}
const cycles=[[0,1,2],[1,3,4,5],[3,6,7],[0,8,9,10,11],[1,12,13,14,15,16]];
const es=cycles.flatMap((path,c)=>path.map((x,i)=>[x,path[(i+1)%path.length],c]));
const n=17,t=9,u=1,K=new Set([4,5,8,9,10,12,13,14,15]);
const marks=new Set([0,1,2,3,7,8,9,14,20]), M=es.filter((_,i)=>marks.has(i));
const degree=Array(n).fill(0), F=cycles.map(()=>0), al=degree.map(()=>new Set());
for(const [x,y,c] of es){degree[x]++;degree[y]++;if(K.has(x)||K.has(y))F[c]++;}
for(const [x,y,c] of M){assert(!K.has(x)&&!K.has(y));al[x].add(c);al[y].add(c);}
const total=es.length+u, dK=[...K].reduce((s,v)=>s+degree[v],0);
assert.equal(dK,2*t); assert.equal(M.length,t); assert(n+u<=2*t); assert.equal(total-F.reduce((a,b)=>a+b),t+1);
const BB=F.map(()=>0);let da=0;al.forEach((tags,v)=>{if(tags.size)da+=degree[v];if(tags.size===1)BB[[...tags][0]]+=degree[v];});
const cl=new Set(M.map(e=>e[2]));
const old=2*t+da+2*F.reduce((s,f,i)=>s+(cl.has(i)?0:f),0);
const joint=2*t+da+F.reduce((s,f,i)=>s+Math.max(0,2*f-BB[i]),0);
assert.equal(total,22);assert.equal(old,42);assert.equal(joint,62);
let pairs=0;
for(let i=0;i<es.length;i++)for(let j=i+1;j<es.length;j++){
 let mask=1, old;
 do { old=mask;es.forEach(([x,y],k)=>{if(k!==i&&k!==j&&mask&((1<<x)|(1<<y)))mask|=(1<<x)|(1<<y);});}while(mask!==old);
 assert.equal(mask===(1<<n)-1,es[i][2]!==es[j][2]);++pairs;
}
console.log(JSON.stringify({digraphs:2000,vertices,paths,subsets,scan,pairs,fixture:[old/2,joint/2,total]}));
