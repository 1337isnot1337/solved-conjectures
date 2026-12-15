'use strict';
const A=require('node:assert/strict');
const sizes=[5,6,7,8]; let pairs=0,coords=0,objectives=0;
for(const n of sizes){
 const U=(1<<n)-1, e=[];
 for(let u=0;u<n;u++)for(let v=u+1;v<n;v++)e.push([u,v]);
 const cut=(S,[u,v])=>((S>>u)^(S>>v))&1;
 const marks=[[],[[0,1]],[[0,1],[1,2],[2,3]],[[0,1],[2,3],[3,4]]];
 const b=(S,F,end)=>2-(end?Number(!!(S&2)):0)-F.reduce((r,x)=>r+cut(S,x),0);
 for(let s=2;s<U;s+=2) for(let t=s+2;t<U;t+=2){
  const i=s&t,u=s|t;
  if(!i||i===s||i===t)continue;
  for(const x of e){
   A(cut(i,x)+cut(u,x)<=cut(s,x)+cut(t,x));coords++;
  }
  for(const F of marks)for(const p of [false,true]){
   A(b(i,F,p)+b(u,F,p)>=b(s,F,p)+b(t,F,p));objectives++;
  }
  pairs++;
 }
}
// Petersen graph: outer pentagon, inner pentagram, matching of spokes.
const P=[],n=10,full=(1<<n)-1;
for(let i=0;i<5;i++){
 P.push([i,(i+1)%5,1],[5+i,5+(i+2)%5,1],[i,5+i,2]);
}
const d=Array(n).fill(0),nbr=Array(n).fill(0);
for(const [u,v,w] of P){nbr[u]|=1<<v;nbr[v]|=1<<u;if(u===0&&v===5)continue;d[u]+=w;d[v]+=w;}
A.deepEqual(d,[2,4,4,4,4,2,4,4,4,4]);
let minNum=100,minDen=1;
for(let m=1;m<full;m++){
 let cut=0;
 for(const [u,v,w] of P)if((u!==0||v!==5)&&((m>>u)^(m>>v))&1)cut+=w;
 const separated=!!((m^(m>>5))&1);
 A(cut>= (separated?2:4)); // weights doubled
 let rem=full^m,q=0;
 while(rem){
  q++; let todo=rem&-rem; rem^=todo;
  while(todo){const v=todo&-todo;todo^=v;const h=nbr[Math.log2(v)]&rem;rem^=h;todo|=h;}
 }
 if(q>1){
  let count=0;for(let x=m;x;x&=x-1)count++;
  if(count*minDen<minNum*q){minNum=count;minDen=q;}
 }
}
const dp=new Map();
function ham(u,seen){
 if(seen===full)return u===5;
 if(u===5)return false;
 const key=(seen<<4)|u;
 if(dp.has(key))return dp.get(key);
 for(let todo=nbr[u]&~seen;todo;todo&=todo-1){
  const q=todo&-todo;if(ham(Math.log2(q),seen|q)){dp.set(key,true);return true;}
 }
 dp.set(key,false);return false;
}
A(!ham(0,1));
A.equal(3*minNum,4*minDen);
console.log('Endpoint and marked dual uncrossing: '+pairs+' rooted crossing pairs, '+coords+' edge loads, '+objectives+' residual objective comparisons.');
console.log('Petersen: 1022 exact fractional cut bounds, adjacent-endpoint integral infeasibility, toughness 4/3.');
