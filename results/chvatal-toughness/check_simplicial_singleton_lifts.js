// Replay of singleton reserves, prescribed endpoints, and the all-leaves obstruction.
'use strict';
const assert = require('node:assert/strict');
function comps(g, mask) {
  let left = mask, out = [];
  while (left) {
    let add = left & -left, seen = 0;
    while (add) {
      const bit = add & -add;
      add ^= bit;
      if (seen & bit) continue;
      seen |= bit;
      add |= g[31 - Math.clz32(bit)] & left & ~seen;
    }
    left ^= seen;
    out.push(seen);
  }
  return out;
}
function sum(w, s) { return w.reduce((n,x,i)=>n+((s>>i)&1)*x,0); }
function size(s) { let n=0; for (;s;s&=s-1) n++; return n; }
function complete(n, missing=[]) {
  const g=Array.from({length:n},(_,i)=>((1<<n)-1)^(1<<i));
  for(const [i,j] of missing){g[i]^=1<<j;g[j]^=1<<i;} return g;
}
function cutData(g,b) {
  const all=(1<<g.length)-1, cuts=[];
  for(let d=0;d<=all;d++){
    const c=comps(g,all^d);
    const q=c.reduce((v,s)=>v+(size(s)===1?sum(b,s):1),0);
    cuts.push([d,c,q]);
  }
  return cuts;
}
function fullTough(g,b) {
  return Math.min(...cutData(g,b).filter(x=>x[2]>=2).map(([d,,q])=>sum(b,d)/q));
}
function residual(g, a) {
  const u=a.findIndex(x=>x>0);
  if(u<0) return [];
  let best=null;
  for(let v=0;v<g.length;v++) if(a[v]>0 && ((g[u]>>v)&1)){
    a[u]--;a[v]--;
    const s=residual(g,a);
    a[u]++;a[v]++;
    if(s!==null){best=[[u,v],...s];break;}
  }
  return best;
}

function skeleton(n, missing, homes) {
  const core = complete(n, missing), g = [...core, ...homes.map(()=>0)];
  homes.forEach((ns,k)=>ns.forEach(v=>{g[v]|=1<<(n+k);g[n+k]|=1<<v;}));
  return g;
}
let cuts=0,lifts=0,removedZero=0;
for(const [nb,bcore,missing,homes,assignment] of [
 [8,[3,3,3,3,3,3,3,4],[],[Array.from({length:8},(_,i)=>i),Array.from({length:8},(_,i)=>i)],[1,2]],
 [10,[3,3,3,3,3,3,3,3,3,3],[],[[1,2,4],[1,3,5],[2,3,6]],[1,3,6]],
 [10,Array(10).fill(3),[[0,2]],[[2,3,4,5,6,7,8,9],[2,3,4,5,6,7,8,9],[2,3,4,5,6,7,8,9]],[2,3,4]],
]) {
  const g=skeleton(nb,missing,homes), b=[...bcore,...homes.map(()=>1)], n=b.length;
  assert.ok(fullTough(g,b)>=4);
  const h=homes.length, all=(1<<n)-1;
  for(let u=1;u<(1<<h);u++) {
    let ns=0;
    homes.forEach((hh,i)=>{if((u>>i)&1)hh.forEach(v=>{ns|=1<<v;});});
    assert.ok(size(u)<=sum(bcore.map(x=>Math.floor(x/2)),ns));
  }
  const tree=Array.from({length:nb-1},(_,i)=>[i,i+1]).concat(assignment.map((v,i)=>[v,nb+i]));
  const dt=g.map(()=>0);
  for(const [u,v] of tree){assert.ok((g[u]>>v)&1);dt[u]++;dt[v]++;}
  for(const endpoints of [[],[0,0],[nb-1,nb-1],[0,nb-1],[0,nb],[nb,nb+1]]){
    const e=g.map((_,v)=>endpoints.filter(u=>u===v).length);
    assert.ok(dt.slice(0,nb).every((d,v)=>d<=b[v]+1-e[v]));
    const r=b.map((m,i)=>2*m-e[i]-dt[i]);
    const z=r.reduce((s,x,i)=>s|((x===0?1:0)<<i),0);
    for(let d=0; d<=all;d++)if(!(d&z)){
      const c=comps(g,all^(z|d));
      const C=c.reduce((q,s)=>q+(size(s)===1?sum(b,s):1),0);
      if(C>=2)assert.ok(sum(b,d)+size(z)>=4*C);
      const demand=c.reduce((q,s)=>q+(size(s)===1?sum(r,s):sum(r,s)%2),0);
      assert.ok(sum(r,d)>=demand);
      cuts++;
    }
    removedZero+=size(z);
    const more=residual(g,r.slice());
    assert.ok(more);
    const inc=g.map(()=>[]), edges=[...tree,...more], seen=new Set();
    edges.forEach(([u,v],i)=>{inc[u].push([v,i]);inc[v].push([u,i]);});
    const stack=[endpoints[0]??0], rev=[];
    while(stack.length){
      const u=stack.at(-1);
      if(inc[u].length){
        const [v,i]=inc[u].pop();
        if(!seen.has(i)){seen.add(i);stack.push(v);}
      }else rev.push(stack.pop());
    }
    const walk=rev.reverse(), visits=g.map(()=>0);
    if(endpoints.length) assert.equal(walk.at(-1),endpoints[1]);
    else assert.equal(walk.pop(),walk[0]);
    for(const v of walk)visits[v]++;
    assert.deepEqual(visits,b);
    for(let i=1;i<walk.length;i++)assert.ok((g[walk[i-1]]>>walk[i])&1);
    lifts++;
  }
}
let barriers=0;
for(let t=4;t<=18;t++){
  const n=t*t,m=6*t, blocks=Array.from({length:2},(_,p)=>Array.from({length:3*n},(_,i)=>p*3*n+i));
  const a0=6*n;
  const walk=[...blocks[0],a0,...blocks[1],a0+1];
  const need=m-2;
  for(let j=0;j<need;j++)walk.splice(2*j+1,0,a0+2+j);
  assert.equal(new Set(walk).size,6*n+m);
  assert.ok(walk.every((u,i)=>{
    const v=walk[(i+1)%walk.length];
    if(u>=a0||v>=a0)return (u>=a0)!==(v>=a0);
    return Math.floor(u/(3*n))===Math.floor(v/(3*n))&&u%n!==v%n;
  }));
  assert.ok(Math.min(m/6,6*n/m)>=t);
  barriers++;
}
console.log('Simplicial singletons: '+cuts+' residual cuts, '+lifts+' Euler lifts, '+removedZero+' omitted endpoints, '+barriers+' all-leaves obstructions.');
