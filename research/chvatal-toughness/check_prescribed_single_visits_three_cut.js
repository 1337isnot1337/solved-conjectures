'use strict';
const A=require('node:assert/strict');
let cutRows=0,strongRows=0;
for(let t=3;t<=90;t++){
 const cap=Math.floor((3*t-1)/2);
 for(let a=0;a<=2*t-1;a++)for(let c=0;c<=120;c++){
  if(c<=2||a<=cap||c>=4){
   A(c<=2||t*c-2*a>=c-2);
   if(a<=cap)cutRows++;else strongRows++;
  }
 }
 if(t<7)A(2*t-cap>=(cap-1)/2);
 else A(t-cap/2>=2);
}
function verify(N,Aset,allowed,E){
 const d=Array(N).fill(0),G=d.map(()=>[]);
 for(const [u,v] of E){A(allowed(u,v));d[u]++;d[v]++;G[u].push(v);G[v].push(u);}
 for(let i=0;i<N;i++)A.equal(d[i],Aset.has(i)?2:4);
 const Q=[0],seen=new Set(Q);
 for(let i=0;i<Q.length;i++)for(const v of G[Q[i]])if(!seen.has(v)){
  Q.push(v);seen.add(v);
 }
 A.equal(seen.size,N);
}
const range=(a,b)=>Array.from({length:b-a},(_,i)=>i+a);
const cycle=L=>L.map((v,i)=>[v,L[(i+1)%L.length]]);
for(let t=3;t<=20;t++){
 const a=Math.floor((3*t-1)/2),c=3*t,N=c+3,Aset=new Set(range(0,a));
 const T=[], B=range(a,c), leaves=range(c,N);
 // First six clique vertices suffice to place the three independent survivors.
 B.splice(1,0,leaves[0]);B.splice(3,0,leaves[1]);B.splice(5,0,leaves[2]);
 for(let i=1;i<B.length;i++)T.push([B[i-1],B[i]]);
 for(let i=0;i<a;i++)T.push([i,a+i]);
 const residual=Array.from({length:N},(_,i)=>Aset.has(i)?2:4);
 for(const [x,y] of T){residual[x]--;residual[y]--;}
 A(residual.every(x=>1<=x&&x<=3));
 const extra=[];
 for(const u of leaves)while(residual[u]){
  const v=range(0,c).sort((x,y)=>residual[y]-residual[x])[0];
  A(residual[v]>0);residual[u]--;residual[v]--;extra.push([u,v]);
 }
 for(;;){
  const [x,y]=range(0,c).sort((u,v)=>residual[v]-residual[u]);
  if(!residual[x])break;
  A(residual[y]>0);residual[x]--;residual[y]--;extra.push([x,y]);
 }
 verify(N,Aset,(u,v)=>u!==v&&Math.min(u,v)<c,[...T,...extra]);
}
for(let t=5;t<=20;t++){
 const a=Math.floor((3*t-1)/2),c=2*t,N=c+2,Aset=new Set(range(0,a));
 A(N<2*a);
 const b=[c,a,c+1,...range(a+1,c)],all=[...range(0,a),...b];
 verify(N,Aset,(x,y)=>x!==y&&Math.min(x,y)<c,[...cycle(all),...cycle(b)]);
}
console.log('Prescribed single visits: '+cutRows+' ordinary and '+strongRows+' three-cut reduction rows; 18 tree completions and 16 dense-case exact-degree walks checked.');
