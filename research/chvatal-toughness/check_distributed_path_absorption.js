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
let routeCases=0,splices=0,pointSplices=0,crossRed=0,fullPorts=0;
for(let t=0;t<24;t++){
 const pathMode=t%3!==0,n=t%4===0?14:8,b=6,m=n*b;
 const sameEnds=t%3===2;
 const endpoints=pathMode?[0,sameEnds?1:b*(n-1)]:[];
 const E=[],add=(u,v,red,ports=[])=>E.push({u,v,red,ports});
 const fibre=x=>Math.floor(x/b),deg=Array(n).fill(0),need=Array(n).fill(2*b);
 endpoints.forEach(v=>need[fibre(v)]--);
 const port=Array.from({length:m},(_,i)=>i).filter(i=>!endpoints.includes(i));
 for(let i=port.length-1;i>0;i--){const j=random(i+1);[port[i],port[j]]=[port[j],port[i]];}
 let redCount=t%2===0?port.length/2:Math.floor(port.length/4);
 if(redCount===m/2)fullPorts++;
 for(let i=0;i<redCount;i++){
   const x=port[2*i],y=port[2*i+1],a=fibre(x),b=fibre(y);
   add(a,b,true,[x,y]);deg[a]++;deg[b]++;if(a!==b)crossRed++;
 }
 for(let i=0;i+1<n;i++){add(i,i+1,false);need[i]--;need[i+1]--;}
 need.forEach((_,i)=>{need[i]-=deg[i];assert.ok(need[i]>=2);});
 const bad=(i,j)=>n===14&&((i===0&&j===2)||(i===2&&j===0));
 function complete(R){
   if(R.every(x=>x===0))return true;
   const order=R.map((_,i)=>i).sort((a,b)=>R[b]-R[a]),u=order[0];
   if(order.some(i=>R[i]>R.reduce((x,z,j)=>x+(i!==j&&!bad(i,j)?z:0),0)))return false;
   for(const v of order.slice(1))if(R[v]>0&&!bad(u,v)){
      R[u]--;R[v]--;add(u,v,false);
      if(complete(R))return true;
      E.pop();R[u]++;R[v]++;
   }
   return false;
 }
 assert.ok(complete(need.slice()));
 const fibreOf=h=>h%2?E[h>>1].v:E[h>>1].u;
 const isRed=h=>E[h>>1].red;
 const hs=Array.from({length:2*E.length},(_,i)=>i),mate=hs.map(()=>-1),fixed=Array(n).fill(0);
 endpoints.forEach(u=>fixed[fibre(u)]++);
 const join=(a,b)=>{mate[a]=b;mate[b]=a;};
 for(let v=0;v<n;v++){
  const inc=hs.filter(x=>fibreOf(x)===v);
  const rr=inc.filter(isRed),bb=inc.filter(x=>!isRed(x));
  bb.splice(0,fixed[v]);
  for(const a of rr)join(a,bb.pop());
  while(bb.length)join(bb.pop(),bb.pop());
 }
 function parts(){
  const group=hs.map(()=>-1);let k=0;
  for(const h of hs)if(group[h]<0){
    const stack=[h];group[h]=k;
    while(stack.length){
      const a=stack.pop();
      for(const v of [a^1,mate[a]])if(v>=0&&group[v]<0){group[v]=k;stack.push(v);}
    }k++;
  }
  return {group,k};
 }
 let q=parts();
 while(q.k>1){
  let done=false;
  for(let v=0;v<n&&!done;v++){
    const inc=hs.filter(h=>fibreOf(h)===v);
    for(const i of inc){
      const j=inc.find(k=>q.group[k]!==q.group[i]);
      if(j===undefined)continue;
      const a=mate[i],b=mate[j];
      if(a<0||b<0){
        const loose=a<0?i:j,x=loose===i?j:i,y=mate[x];assert.ok(y>=0&&!isRed(loose));
        const next=!isRed(x)?x:y,other=next===x?y:x;
        assert.ok(!isRed(next));mate[next]=-1;join(loose,other);pointSplices++;
      }else{
        const valid=(x,y)=>!(isRed(x)&&isRed(y));
        if(valid(i,j)&&valid(a,b)){join(i,j);join(a,b);}
        else{assert.ok(valid(i,b)&&valid(a,j));join(i,b);join(a,j);}
      }
      done=true;splices++;break;
    }
  }
  assert.ok(done);
  const before=q.k;
  q=parts();assert.equal(q.k,before-1);
 }
 if(pathMode)assert.deepEqual(hs.filter(h=>mate[h]<0).map(fibreOf).sort((a,b)=>a-b),endpoints.map(fibre).sort((a,b)=>a-b));
 const free=hs.filter(h=>mate[h]<0),start=pathMode?free.find(h=>fibreOf(h)===fibre(endpoints[0])):0;
 const route=[];let h=start;
 do{route.push(h);h=mate[h^1];}while(h>=0&&h!==start);
 assert.equal(route.length,E.length);
 assert.equal(new Set(route.map(v=>v>>1)).size,E.length);
 const occurrences=route.map((h,i)=>[i?route[i-1]^1:(pathMode?-1:route.at(-1)^1),h]);
 if(pathMode)occurrences.push([route.at(-1)^1,-1]);
 const chosen=occurrences.map(([a,b],i)=>{
   const pins=[a,b].filter(h=>h>=0&&isRed(h));assert.ok(pins.length<=1);
   if(pathMode&&i===0){assert.equal(pins.length,0);return endpoints[0];}
   if(pathMode&&i===occurrences.length-1){assert.equal(pins.length,0);return endpoints[1];}
   return pins.length?E[pins[0]>>1].ports[pins[0]%2]:-1;
 });
 const seen=new Set(chosen.filter(x=>x>=0));
 occurrences.forEach(([a,b],i)=>{
   const v=fibreOf(a>=0?a:b);
   if(chosen[i]<0){let u=v*6;while(seen.has(u))u++;assert.ok(u<(v+1)*6);chosen[i]=u;seen.add(u);}
   assert.equal(fibre(chosen[i]),v);
 });
 assert.equal(new Set(chosen).size,m);assert.equal(chosen.length,m);
 route.forEach((h,i)=>{
   const e=E[h>>1],a=chosen[i],b=chosen[(i+1)%chosen.length];
   if(e.red){assert.equal(a,e.ports[h%2]);assert.equal(b,e.ports[1-h%2]);}
   else assert.ok(fibre(a)!==fibre(b)&&!bad(fibre(a),fibre(b)));
 });
 routeCases++;
}
console.log('Two-colour transitions: '+routeCases+' quotient routes, '+splices+' splices, '+pointSplices+' endpoint splices, '+crossRed+' cross-fibre detours, '+fullPorts+' saturated-port cycle fixtures.');
