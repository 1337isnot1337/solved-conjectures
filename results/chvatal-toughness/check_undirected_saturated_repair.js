'use strict';
const assert = require('node:assert/strict');
let state=994193, tours=0, two=0, three=0;
const rand = n => {
  state=(Math.imul(state,1664525)+1013904223)>>>0;
  return Math.floor(state / 4294967296 * n);
};
function key(a,b){return a<b ? a+':'+b : b+':'+a;}
for(let d=1;d<=16;d++)for(let trial=0;trial<35;trial++){
  const m=5*d-1, n=2*m;
  const missing=new Set([key(0,m)]);
  const rows=Array(m).fill(0), cols=Array(m).fill(0);
  rows[0]=cols[0]=1;
  for(let k=0;k<5*m*d;k++){
    const v=rand(m),w=rand(m),s=key(v,m+w);
    if(rows[v]<d&&cols[w]<d&&!missing.has(s)){rows[v]++;cols[w]++;missing.add(s);}
  }
  let c=[];
  const left=v=>v<m;
  for(let i=0;i<m;i++){
    const reverse=i>0&&(trial%3===0?false:trial%3===1?true:rand(2)===1);
    if(reverse)c.push(m+i,i);else c.push(i,m+i);
  }
  const red = ()=>c.filter((_,i)=>i%2===1)
    .map((v,i)=>key(v,c[(2*i+2)%n])).sort();
  const initialRed=red();
  const errors=()=>c.filter((v,i)=>i%2===0&&missing.has(key(v,c[i+1]))).length;
  for(let badCount=errors();badCount;badCount=errors()){
    const i=c.findIndex((v,i)=>i%2===0&&missing.has(key(v,c[i+1])));
    c=c.slice(i).concat(c.slice(0,i));
    const [a,b]=c, same=[], opposite=[];
    for(let j=2;j<n;j+=2)(left(a)===left(c[j])?same:opposite).push(j);
    if(same.length+1>=3*d+1){
      const j=same.findIndex(i=>!missing.has(key(a,c[i+1])));
      assert(j>=0&&j<d);
      const u=same[j],v=same.slice(j+1).find(i=>!missing.has(key(c[u],c[i+1]))&&!missing.has(key(c[i],b)));
      assert(v!==undefined);
      c=[a,...c.slice(u+1,v+1),...c.slice(1,u+1),...c.slice(v+1)];
      three++;
    }else{
      assert(opposite.length>=2*d-1);
      const j=opposite.find(i=>!missing.has(key(a,c[i]))&&!missing.has(key(b,c[i+1])));
      assert(j!==undefined);
      c=[a,...c.slice(1,j+1).reverse(),...c.slice(j+1)];
      two++;
    }
    assert(c.length===n&&new Set(c).size===n);
    assert(c.every((v,i)=>i%2===1||left(v)!==left(c[i+1])));
    assert.deepEqual(red(),initialRed);
    assert(errors()<badCount);
  }
  tours++;
}
assert(tours===560&&two>0&&three>0);
console.log('Undirected saturated repair:',tours,'tours,',two,'opposite-direction two-switches,',three,'same-direction three-switches.');
