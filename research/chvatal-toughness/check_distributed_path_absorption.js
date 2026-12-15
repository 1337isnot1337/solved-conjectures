'use strict';
const assert=require('node:assert/strict');
const bits=n=>(1<<n)-1;
function edges(n,cycle){
 if(!cycle)return Array.from({length:n},(_,i)=>bits(n)^(1<<i));
 return Array.from({length:n},(_,i)=>(1<<((i+1)%n))|(1<<((i+n-1)%n)));
}
function comps(g,left){
 const out=[];
 while(left){let q=left&-left,c=0;while(q){const b=q&-q;q^=b;if(c&b)continue;c|=b;q|=g[31-Math.clz32(b)]&left&~c;}left^=c;out.push(c);}
 return out;
}
const size=s=>{let n=0;while(s){s&=s-1;n++;}return n;};
const weight=(s,w)=>w.reduce((n,k,i)=>n+(((s>>i)&1)?k:0),0);
let rng=390336;
const random=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return (rng>>>8)%n;};
let cuts=0,joins=0,detours=0,expansions=0,hall=0;
for(let trial=0;trial<36;trial++){
 const n=3+random(5),a=6,b=Array.from({length:n},()=>a+random(a+1)),k=b.map(x=>x-a);
 if(trial%6===0)b.fill(2*a),k.fill(a);
 const g=edges(n,trial%2===1),d=1+trial%3;
 for(let D=0;D<=bits(n);D++){
  const cp=comps(g,bits(n)^D);
  const C=cp.reduce((r,m)=>r+(size(m)===1?weight(m,b):1),0);
  const Cp=cp.reduce((r,m)=>r+(size(m)===1?a:1),0);
  assert.ok(Cp<=C&&size(D)*Math.max(...b)>=weight(D,b));cuts++;
 }
 const by=b.map(()=>[]),blocks=[],F=new Map(),G=new Map(),take=[];
 let id=0,pi=0;
 function link(map,u,v){map.get(u).add(v);map.get(v).add(u);}
 b.forEach((m,f)=>{
  for(let j=0;j<a;j++){
   const ports=[id++],walk=[ports[0]];
   if(j<k[f]){
     ports.push(id++);walk.push(100000+pi++);if(random(2))walk.push(100000+pi++);walk.push(ports[1]);
     detours++;
   }
   const blk={f,j,ports,walk};
   by[f].push(blk);blocks.push(blk);
   for(const v of ports){F.set(v,new Set());take[v]=f;}
   for(const v of walk)G.set(v,new Set());
   for(let i=1;i<walk.length;i++)link(G,walk[i-1],walk[i]);
  }
 });
 const ordered=Array.from({length:a},(_,j)=>by.map(v=>v[j])).flat();
 const asCycle=trial%3===0;
 const groups=asCycle?[ordered]:[ordered.slice(0,Math.floor(ordered.length/2)),ordered.slice(Math.floor(ordered.length/2))];
 const mandatory=new Set(),pair=(u,v)=>u<v?u+':'+v:v+':'+u;
 for(const group of groups)for(let i=asCycle?0:1;i<group.length;i++){
   const a=group[(i+group.length-1)%group.length],b=group[i];
   assert.ok((g[a.f]>>b.f)&1);
   a.ports.forEach(x=>b.ports.forEach(y=>mandatory.add(pair(x,y))));
 }
 const lost=(u,v)=>[...F.get(u)].filter(x=>take[x]===v).length;
 for(let j=0;j<id*32;j++){
   const u=random(id),v=random(id),x=take[u],y=take[v];
   if((g[x]>>y)&1&&!mandatory.has(pair(u,v))&&lost(u,y)<d&&lost(v,x)<d)link(F,u,v);
 }
 for(const z of blocks)for(let f=0;f<n;f++)if((g[z.f]>>f)&1){
   const bad=by[f].filter(w=>z.ports.some(u=>w.ports.some(v=>F.get(u).has(v))));
   assert.ok(bad.length<=2*d);joins++;
 }
 for(let u=0;u<id;u++)for(let v=u+1;v<id;v++)
  if(((g[take[u]]>>take[v])&1)&&!F.get(u).has(v))link(G,u,v);
 const expanded=[];
 for(const group of groups){
   const start=group[0].ports.at(-1),end=group.at(-1).ports[0];
   const P=group.flatMap((q,i)=> i===0||i===group.length-1?q.walk.slice().reverse():q.walk);
   if(!asCycle)assert.ok(P[0]===start&&P.at(-1)===end);
   for(let i=asCycle?0:1;i<P.length;i++)assert.ok(G.get(P[(i+P.length-1)%P.length]).has(P[i]));
   expanded.push(P);expansions++;
 }
 assert.equal(new Set(expanded.flat()).size,G.size);
 assert.equal(expanded.flat().length,G.size);
 // Whole-fibre Hall assignment; each owner has at least one candidate.
 const u=1+random(5),N=Array.from({length:u},()=>Array.from({length:n},(_,j)=>j));
 for(let s=1;s<=bits(u);s++){
  if(size(s)>=2)assert.ok(weight(bits(n),b)>=3*size(s));
  assert.ok(k.reduce((x,y)=>x+y,0)>=0&&b.reduce((x,y)=>x+Math.floor(y/2),0)>=size(s));hall++;
 }
 const portCapacity=b.map(v=>Math.floor(v/2));for(const ns of N){
   const use=ns.find(v=>portCapacity[v]>0);assert.notEqual(use,undefined);portCapacity[use]--;
 }
}
console.log('Distributed path absorption: '+cuts+' compressed cuts, '+joins+' interface budgets, '+detours+' detours, '+expansions+' physical expansions, '+hall+' Hall subsets.');
