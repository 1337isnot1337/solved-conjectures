"use strict";
const assert = require("node:assert/strict");
let seed=867, instances=0, privateWitnesses=0;
function rand(n){seed^=seed<<13;seed^=seed>>>17;seed^=seed<<5;return(seed>>>0)%n;}
for(let trial=0;trial<300;++trial){
  const n=5+rand(4), min=3+rand(2), max=5+rand(2);
  const adj=Array.from({length:n},()=>Array(n).fill(-1)), edge=[];
  for(let a=0;a<n;++a)for(let b=a+1;b<n;++b)if(rand(10)<2+trial%6){
    adj[a][b]=adj[b][a]=edge.length;edge.push([a,b]);
  }
  const cycles=[];
  function extend(path,es){
    const start=path[0],last=path.at(-1);
    if(path.length>=min && adj[last][start]>=0 && path[1]<last)
      cycles.push({verts:path,edges:[...es,adj[last][start]]});
    if(path.length===max)return;
    for(let v=start+1;v<n;++v)
      if(adj[last][v]>=0&&!path.includes(v))extend([...path,v],[...es,adj[last][v]]);
  }
  for(let u=0;u<n;++u)extend([u],[]);
  if(!cycles.length)continue;
  const inc=Array(n).fill(0);
  cycles.forEach(c=>c.verts.forEach(a=>++inc[a]));
  const D=Math.max(...inc),F=new Set(cycles.flatMap(c=>c.edges));
  for(const e of [...F]){
    F.delete(e);
    if(cycles.some(c=>!c.edges.some(x=>F.has(x))))F.add(e);
  }
  const hits=new Set(), load=Array(n).fill(0), deg=Array(n).fill(0);
  for(const e of F){
    const i=cycles.findIndex(c=>c.edges.includes(e)&&c.edges.filter(x=>F.has(x)).length===1);
    assert(i>=0&&!hits.has(i));hits.add(i);
    const [a,b]=edge[e];++deg[a];++deg[b];
    for(const u of cycles[i].verts)if(u!==a&&u!==b)++load[u];
    ++privateWitnesses;
  }
  assert(deg.every(x=>x<=D)&&load.every(x=>x<=D));
  assert(cycles.every(c=>c.edges.some(e=>F.has(e))));
  ++instances;
}
for(let D=1;D<=1024;++D)for(const L of [2,20]){
  const t=L*(D+1)**2,n=2*t+2;
  assert(n >= (L+D)*(D+1));
}
console.log("Private-cycle bypasses: "+instances+" short-cycle hitting fixtures and "+
  privateWitnesses+" distinct private witnesses.");
