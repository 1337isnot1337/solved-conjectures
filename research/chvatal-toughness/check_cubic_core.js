'use strict';
const assert=require('node:assert/strict');
const cores=[[[0,1],[0,1],[0,1]],[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]];
for(let n=3;n<=12;n++){
 const es=[];for(let i=0;i<n;i++){es.push([i,(i+1)%n]);es.push([n+i,n+(i+1)%n]);es.push([i,n+i]);}cores.push(es);
}
let cases=0,pairs=0,shapes=0;
for(const C of cores)for(let d=0;d<=Math.min(5,C.length-1);d++){
 let n=Math.max(...C.flat())+1;
 const R=C.flatMap(([a,b],i)=>i<d?[[a,b,i]]:[[a,n,i],[n++,b,i]]);
 if(new Set(R.map(([a,b])=>[a,b].sort((x,y)=>x-y).join(','))).size!==R.length)continue;
 cases++;
 for(let a=0;a<R.length;a++)for(let b=a+1;b<R.length;b++)if(R[a][2]!==R[b][2]){
  let seen=new Set([0]), sz;
  do{sz=seen.size;R.forEach(([x,y],i)=>{if(i===a||i===b)return;if(seen.has(x))seen.add(y);if(seen.has(y))seen.add(x);});}while(seen.size!==sz);
  assert.equal(seen.size,n);pairs++;
 }
}
for(let h=2;h<=80;h+=2)for(let d=0;d<1.5*h;d++)for(let u=0;u<=24;u++)for(let sig=0;sig<=6;sig++){
 const m=1.5*h,J=m-d; if((h+J+u+sig)%2)continue;
 const t=(h+J+u+sig)/2,b=Math.ceil(u/2),P=m+J+u;
 if(u>=t)continue;
 assert(P<3*t);
 const Z=Math.ceil((2*t+3)/6);
 const rich=Math.max(0,Math.ceil((t-u+b-h+Z)/2));
 if(t+Math.ceil(3*rich/2)<=P-(t+2)) assert(2*d>=10+3*b-u+6*sig);
 shapes++;
}
console.log(JSON.stringify({cases,pairs,shapes}));
