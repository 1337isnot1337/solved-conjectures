"use strict";
const assert = require("node:assert/strict");
let cutRows = 0, arithmeticRows = 0, quotientRows = 0;
for (let n = 6; n <= 14; ++n) {
  const w = Array.from({length:n}, () => Array(n).fill(0));
  const edge = (a,b,z) => { w[a][b] = w[b][a] = z; };
  for (let i=0; i<3; ++i) {
    edge(i,(i+1)%3,1);
    edge(i+3,(i+1)%3+3,1);
  }
  edge(1,4,2); edge(2,5,2);
  if (n===6) edge(0,3,2);
  else { edge(0,6,2); for(let j=6;j<n-1;++j) edge(j,j+1,2); edge(n-1,3,2); }
  const D=20*(n-1);
  const mixed=w.map((row,i)=>row.map((z,j)=>i===j?0:9*(n-1)*z+4));
  for(let i=0;i<n;++i) assert.equal(mixed[i].reduce((a,b)=>a+b,0),2*D);
  for(let mask=1;mask<(1<<(n-1));++mask){
    let sum=0;
    for(let a=0;a<n;++a) for(let b=a+1;b<n;++b)
      if(((mask>>a)^(mask>>b))&1) sum += mixed[a][b];
    assert(sum>=2*D);
    ++cutRows;
  }
  let odd=0;
  for(let a=0;a<3;++a) for(let b=3;b<n;++b)
    odd += w[a][b]===2 ? D-mixed[a][b] : mixed[a][b];
  assert(odd<D);
}
for (let m=0; m<=128; ++m) for(let c=3;c<=256;++c) {
  assert((16+m)*Math.ceil(c/2)-2*m >= 8*c); ++arithmeticRows;
}

let seed=271;
function rand(n) { seed ^= seed<<13; seed ^= seed>>>17; seed ^= seed<<5; return (seed>>>0)%n; }
for (let i=0;i<2500;++i) {
  const c=2+rand(8), parts=[], part=[];
  for(let j=0;j<c;++j){
    const size=1+rand(7); parts.push([]);
    for(let k=0;k<size;++k){parts[j].push(part.length);part.push(j);}
  }
  const match=[], used=new Set();
  for(let k=0;k<4*part.length;++k){
    const a=rand(part.length),b=rand(part.length);
    if(part[a]!==part[b]&&!used.has(a)&&!used.has(b)){match.push([a,b]);used.add(a);used.add(b);}
  }
  const reps=parts.map(v=>v[0]);
  const joined=(a,b)=>match.some(([u,v])=>(u===a&&v===b)||(u===b&&v===a));
  if(c===2 && joined(...reps)){
    if(parts[0].length>=2) reps[0]=parts[0][1];
    else if(parts[1].length>=2) reps[1]=parts[1][1];
  }
  const repSet=new Set(reps), del = new Set();
  for(const [a,b] of match) {
    if(!repSet.has(a)) del.add(a);
    else if(!repSet.has(b)) del.add(b);
  }
  assert(del.size <= match.length && reps.every(v=>!del.has(v)));
  let merges=0;
  for(const [a,b] of match) if(!del.has(a)&&!del.has(b)){
    assert(repSet.has(a)&&repSet.has(b)); ++merges;
  }
  assert(c-merges>=Math.ceil(c/2));
  if(c===2&&part.length>=3) assert.equal(merges,0);
  ++quotientRows;
}
console.log("Laminar factor transfer: "+cutRows+" rooted cut checks, "+arithmeticRows+
  " debt comparisons, "+quotientRows+" matching-deletion quotient fixtures.");
