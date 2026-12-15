// Replay of weighted quotient cuts, Tutte completion lifts, and the square-deletion bound.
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
let count=0;
for (const [g,b] of [
  [complete(3),[2,3,3]], [complete(4,[[0,1]]),[2,2,2,2]],
  [complete(4,[[0,2],[1,3]]),[2,3,2,3]], [complete(4),[2,4,2,3]],
]) {
  const c=b.flatMap((m,i)=>Array(m).fill(i)), N=c.length, all=(1<<N)-1;
  const expanded=c.map(i=>c.reduce((s,j,k)=>s|(((g[i]>>j)&1)<<k),0));
  let tau=Infinity;
  for(let d=0;d<=all;d++){
    const q=comps(expanded,all^d).length;
    if(q>=2) tau=Math.min(tau,size(d)/q);
    count++;
  }
  assert.equal(tau,fullTough(g,b));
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
let lifts=0, paths=0;
for (const [g,b,threshold] of [
  [complete(4),[2,2,2,2],3],
  [complete(7),[2,3,2,3,3,2,2],4],
  [complete(10,[[0,2]]),Array(10).fill(2),4],
  [complete(9,[[0,2]]),[2,2,2,3,4,2,2,2,2],4],
  [complete(8),[3,4,3,5,4,3,3,4],3],
]) {
  const n=g.length;
  assert.ok(fullTough(g,b)>=threshold);
  for(const endpoints of [[],[0,n-1],[0,0]]) {
  const e=g.map((_,v)=>endpoints.filter(u=>u===v).length);
  const tree=Array.from({length:n-1},(_,i)=>[i,i+1]);
  for(const [u,v] of tree) assert.ok((g[u]>>v)&1);
  const r=b.map((m,i)=>2*m-e[i]-(i===0||i===n-1?1:2));
  assert.ok(r.every((v,i)=>v>=b[i]-1&&v<=2*b[i]-1));
  for(const [d,c] of cutData(g,b)){
    const need=c.reduce((v,s)=>v+(size(s)===1?sum(r,s):sum(r,s)%2),0);
    assert.ok(sum(r,d)>=need);
  }
  const m=residual(g,r.slice());
  assert.ok(m);
  const edges=[...tree,...m], inc=g.map(()=>[]);
  edges.forEach(([u,v],i)=>{inc[u].push([v,i]);inc[v].push([u,i]);});
  const stack=[0], reverse=[], seen=new Set();
  while(stack.length) {
    const u=stack.at(-1);
    if(inc[u].length){
      const [v,i]=inc[u].pop();
      if(!seen.has(i)){seen.add(i);stack.push(v);}
    } else reverse.push(stack.pop());
  }
  const walk=reverse.reverse();
  if(endpoints.length) {
    assert.equal(walk[0],endpoints[0]);
    assert.equal(walk.at(-1),endpoints[1]);
  } else assert.equal(walk.pop(),walk[0]);
  const visits=g.map(()=>0);
  const clones=walk.map(v=>[v,visits[v]++]);
  assert.deepEqual(visits,b);
  assert.equal(new Set(clones.map(x=>x.join(':'))).size,clones.length);
  assert.ok(clones.every(([v],i)=> (endpoints.length&&i===clones.length-1)||
    ((g[v]>>clones[(i+1)%clones.length][0])&1)));
  if(endpoints.length) paths++; else lifts++;
  }
}
let repaired=0, seed=17231;
const rand=(n)=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n;};
for(const d of [1,2]) for(let trial=0;trial<40;trial++) {
  const n=4*d+2, N=4*n;
  const gone=Array.from({length:N},()=>new Set());
  for(let i=0;i<N*12;i++){
    const u=rand(N), v=rand(N);
    if(u%n===v%n||Math.floor(u/n)===Math.floor(v/n)||gone[u].size===d||gone[v].size===d)continue;
    gone[u].add(v);gone[v].add(u);
  }
  for(const path of [false,true]){
    const lab=Array(N).fill(-1);
    if(path){lab[0]=rand(n);lab[N-1]=3*n+rand(n);}
    const nb=i=>path?[i-1,i+1].filter(j=>j>=0&&j<N):[(i+N-1)%N,(i+1)%N];
    for(let part=0;part<4;part++){
      const s=Array.from({length:n},(_,k)=>4*k+part).filter(i=>lab[i]<0);
      const fixed=new Set(lab.filter(v=>v>=0&&Math.floor(v/n)===part));
      const v=Array.from({length:n},(_,k)=>n*part+k).filter(j=>!fixed.has(j));
      const m=new Map();
      function augment(i,seen){
        for(const id of v){
          if(seen.has(id)||nb(i).some(j=>lab[j]>=0&&gone[id].has(lab[j])))continue;
          seen.add(id);
          if(!m.has(id)||augment(m.get(id),seen)){m.set(id,i);return true;}
        }
        return false;
      }
      for(const i of s)assert.ok(augment(i,new Set()));
      for(const [id,i] of m)lab[i]=id;
    }
    assert.equal(new Set(lab).size,N);
    assert.ok(lab.every((v,i)=>v>=0&&Math.floor(v/n)===i%4&&nb(i).every(j=>!gone[v].has(lab[j]))));
    repaired++;
  }
}
let squares=0;
for(let mask=0;mask<1<<16;mask++){
  const rows=[0,1,2,3].map(i=>(mask>>(4*i))&15);
  if(rows.some((x,i)=>rows.slice(i+1).some(y=>size(x&y)>1))) continue;
  const cols=[0,1,2,3].map(j=>rows.reduce((s,x,i)=>s|(((x>>j)&1)<<i),0));
  const min=Math.min(...rows.map(size),...cols.map(size));
  assert.ok(min*(min-1)<=3);
  squares++;
}
console.log('Independent fibres: '+count+' clone cuts, '+lifts+' Euler cycle lifts, '+paths+' prescribed path lifts, '+repaired+' missing-edge repairs, '+squares+' square-free biclique subgraphs.');
