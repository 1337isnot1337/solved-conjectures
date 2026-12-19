'use strict';
const A=require('node:assert/strict');
const n=5,K=(1<<n)-1,labels=2*n+2,U=(1<<labels)-1;
const triples=[];
for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)triples.push([a,b,c]);
const v=i=>2+2*i,w=i=>3+2*i,bit=i=>1<<i;
let yes=0;
for(let m=0;m<(1<<triples.length);m++){
 const C=triples.filter((_,i)=>m&bit(i));
 const direct=Array.from({length:K+1},(_,i)=>i).some(X=>C.every(([a,b,c])=>{
  const e=bit(a)|bit(b)|bit(c);const z=X&e;return z!==0&&z!==e;
 }));
 const S=[];
 for(let i=0;i<n;i++)S.push([bit(v(i)),3],[bit(w(i)),3],[1,bit(v(i))|bit(w(i))],[2,bit(v(i))|bit(w(i))]);
 for(const [a,b,c] of C)S.push([bit(w(a)),bit(v(b))|bit(v(c))]);
 let actual=false;
 for(let X=2;X<U;X+=2){
  const Y=U^X;
  const all=S.every(([p,q])=>Boolean((p&X)&&(q&X))||Boolean((p&Y)&&(q&Y)));
  if(all){actual=true;break;}
 }
 A.equal(direct,actual);yes+=Number(actual);
}
A(yes>0&&yes<(1<<triples.length));
console.log('Robust split-seat recognition: '+(1<<triples.length)+' monotone NAE hypergraphs vs literal avoidance cuts ('+yes+' two-colorable).');
