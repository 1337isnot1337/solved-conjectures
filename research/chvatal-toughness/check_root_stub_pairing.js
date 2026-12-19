'use strict';
const assert=require('node:assert/strict');
for(const g of [12,13,24,37])for(const different of [false,true]){
 if(different&&g<13) continue;
 const r=g-(different?1:0),a=2*r+1,k=g+1,t=k,z=a;
 const edgeTo=i=>(i+1)%a,elig=[], endpoints=[];
 function add(E,x,y){
  assert(E.includes(x)&&E.includes(y));
  elig.push(E); endpoints.push([x,y]);
 }
 for(let i=0;i<a;i++)for(let j=0;j<k;j++){
  const E=[i,edgeTo(i),z];
  if(!i&&!j) continue;
  if(!j) add(E,i,edgeTo(i)); else add(E,i,i);
 }
 const left=[0,1],right=different?[0,1,2]:left;
 add([...left,z],0,z);add([...right,z],1,z);
 for(let i=0;i<t-1;i++)add(Array.from({length:a+1},(_,j)=>j),z,z);
 assert.equal(elig.length,a*k+t);
 const counts=Array(a+1).fill(0), graph=counts.map(()=>new Set());
 for(const [x,y] of endpoints){counts[x]++;counts[y]++;graph[x].add(y);graph[y].add(x);}
 assert(counts.slice(0,a).every(x=>x===2*k)); assert.equal(counts[z],2*t);
 const Q=[z], seen=new Set(Q);
 for(let i=0;i<Q.length;i++)for(const v of graph[Q[i]])if(!seen.has(v)){seen.add(v);Q.push(v);}
 assert.equal(seen.size,a+1);
 const I=3;
 assert.equal(elig.filter(E=>E.includes(I)).length-k,t+g);
 let discrepancy=0;
 for(let m=0;m<8;m++){
  const sees=E=>Number(E.some(x=>m&(1<<x)));
  discrepancy=Math.max(discrepancy,sees(left)+sees(right)-2*sees(left.filter(x=>right.includes(x))));
 }
 assert.equal(discrepancy,different?1:0);
 assert(a-2>g);
}
console.log('Twin/asymmetric root stubs: 7 explicit high-gap examples, degrees, support connectivity, surplus witness and exact two-profile loss checked.');
