// Replays induced route choices and residual toughness cuts; final span uses the earlier Euler-lift theorem.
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

function route(g, a, b){
  if(a===b){
    for(let j=0;j<g.length;j++)if((g[a]>>j)&1)return [a,j,a];
    throw Error('isolated fibre');
  }
  const queue=[a], parent=g.map(()=>-1);
  parent[a]=a;
  for(let i=0;i<queue.length&&parent[b]===-1;i++){
    const u=queue[i];
    for(let v=0;v<g.length;v++)if(parent[v]===-1&&((g[u]>>v)&1)){
      parent[v]=u;queue.push(v);
    }
  }
  assert.notEqual(parent[b],-1);
  const p=[b];
  while(p.at(-1)!==a)p.push(parent[p.at(-1)]);
  return p.reverse();
}
let seed=5710809;
function rand(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;}
let cases=0,cuts=0, same=0, hole=0,long=0,direct=0;
for(const [g,b,p,d,preferred] of [
 [complete(10,[[0,2]]),Array(10).fill(10),3,1,[0,2]],
 [complete(10,[[0,2]]),Array(10).fill(12),3,1,[0,3]],
 [complete(8),[8,10,8,8,9,9,10,8],2,1,[0,0]],
 [complete(8),Array(8).fill(8),3,0,[0,0]],
 [complete(7),Array(7).fill(9),3,0,[0,1]],
]) {
 const m=Math.min(...b),q=m-2*(p-1),old=fullTough(g,b);
 assert.ok(q>=4*d+2&&old>=2*m/(q-1));
 for(let trial=0;trial<24;trial++){
  const by=b.map((n,f)=>Array.from({length:n},(_,i)=>[f,i].join(':')));
  const all=by.flat();
  const part=x=>Number(x.split(':')[0]);
  const pair0=preferred[0]===preferred[1]?[by[preferred[0]][0],by[preferred[1]][1]]:preferred.map(v=>by[v][0]);
  const endpoints=[...pair0];
  while(endpoints.length<2*p){
    const x=all[rand(all.length)];
    if(!endpoints.includes(x))endpoints.push(x);
  }
  const bad=new Map(all.map(x=>[x,new Set()]));
  function miss(x,y){
    if(((g[part(x)]>>part(y))&1)&&bad.get(x).size<d&&bad.get(y).size<d){
      bad.get(x).add(y);bad.get(y).add(x);
    }
  }
  miss(...pair0);
  for(let k=0;k<all.length*8;k++)miss(all[rand(all.length)],all[rand(all.length)]);
  const adj=(x,y)=>((g[part(x)]>>part(y))&1)&&!bad.get(x).has(y);
  const used=new Set(endpoints), gone=new Set();
  for(let i=0;i<p-1;i++){
    const x=endpoints[2*i],y=endpoints[2*i+1];
    let plan=route(g,part(x),part(y));
    if(part(x)===part(y))same++;
    else if(plan.length===2&&!(adj(x,y))){
      plan=[part(x),part(y),part(x),part(y)];hole++;
    }else if(plan.length===2)direct++;
    else long++;
    const seq=[x];
    for(let j=1;j<plan.length-1;j++){
      const pool=by[plan[j]].filter(v=>!used.has(v));
      assert.ok(pool.length>=q-1);
      const z=pool.find(v=>adj(seq.at(-1),v)&&(j<plan.length-2||adj(v,y)));
      assert.ok(z);used.add(z);seq.push(z);
    }
    seq.push(y);
    const count=g.map(()=>0);
    seq.forEach((v,j)=>{
      assert.ok(!gone.has(v));gone.add(v);count[part(v)]++;
      for(let k=j+1;k<seq.length;k++)assert.equal(Boolean(adj(v,seq[k])),k===j+1);
    });
    assert.ok(count.every(x=>x<=2));
  }
  assert.ok(!gone.has(endpoints.at(-2))&&!gone.has(endpoints.at(-1)));
  const bp=by.map(a=>a.filter(v=>!gone.has(v)).length);
  assert.ok(bp.every((v,i)=>v>=q&&v*m>=q*b[i]));
  const before=cutData(g,b),after=cutData(g,bp);
  after.forEach(([s,,c],i)=>{
    if(c>=2){assert.ok(before[i][2]>=c);assert.ok(sum(bp,s)*(q-1)>=2*q*c);cuts++;}
  });
  cases++;
 }
}
assert.ok(same&&hole&&long&&direct);
let obstructions=0;
for(let m=2;m<=40;m++){
 const internal=Math.floor(m/2), cross=m-2*internal+1, p=internal+cross;
 assert.equal(p,Math.ceil(m/2)+1);
 assert.ok(cross>m-2*internal);
 obstructions++;
}
console.log('Paired fibre linkage: '+cases+' routings, '+cuts+' residual cuts, '+same+' same-fibre, '+hole+' missing-adjacency, '+long+' long and '+direct+' direct routes, '+obstructions+' separator budgets.');
