'use strict';
const assert=require('node:assert/strict');
const pop=s=>{let n=0;for(;s;s&=s-1)n++;return n;};
function mincover(g,A){
 const seen=new Map();
 function path(u,rem){
  if(!rem)return [u];
  for(let n=g[u]&rem;n;n&=n-1){
   const b=n&-n,v=31-Math.clz32(b),p=path(v,rem^b);
   if(p)return [u,...p];
  }
  return null;
 }
 function solve(s){
  if(!s)return [];
  if(seen.has(s))return seen.get(s);
  let best=null;
  for(let m=s;m;m=(m-1)&s)if(m&(s&-s)){
   let p=null;
   for(let n=m;n&&!p;n&=n-1){const bit=n&-n;p=path(31-Math.clz32(bit),m^bit);}
   if(p){const tail=solve(s^m);if(!best||tail.length+1<best.length)best=[p,...tail];}
  }
  seen.set(s,best);return best;
 }
 return solve(A);
}
let seed=7817901;
const rng=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n;};
let families=0,checks=0,insertions=0,terminals=0;
for(let trial=0;trial<54;trial++){
 const k=2+rng(5),p=1+rng(3),n=64+8*k,t=k/2+p+1,H=Array.from({length:n},(_,i)=>k+i);
 const Z=Array.from({length:k},()=>0);
 for(let i=0;i<k;i++)for(let j=i+1;j<k;j++)if(rng(3)){
   Z[i]|=1<<j;Z[j]|=1<<i;
 }
 const nei=Z.map((_,i)=>new Set(H.filter(v=>((v*3+i*5+trial)%7)!==0)));
 const T=[];
 for(let i=0;i<2*p;i++){
   let u;
   do{u=trial%3===0?k+rng(n):rng(n+k);}while(T.includes(u));
   T.push(u);
 }
 if(trial%5===1){T[0]=0;if(T.slice(1).includes(0))T[T.lastIndexOf(0)]=k+n-1;}
 if(new Set(T).size!==T.length)continue;
 const R=new Set(T.filter(x=>x>=k)), termPort=new Map();
 for(const v of T)if(v<k){
   const a=[...nei[v]].find(x=>!R.has(x));assert.notEqual(a,undefined);
   R.add(a);termPort.set(v,a);terminals++;
 }
 assert.equal(R.size,2*p);
 const mask=((1<<k)-1)^T.filter(v=>v<k).reduce((m,v)=>m|(1<<v),0), cover=mincover(Z,mask);
 assert.equal(pop(mask),new Set(cover.flat()).size);
 const slots=cover.flatMap((P,i)=>[[P[0],i],[P.at(-1),i]]);
 const cand=slots.map(([u])=>[...nei[u]].filter(v=>!R.has(v)));
 for(let mask=1;mask<(1<<slots.length);mask++){
   const subset=slots.filter((_,i)=>(mask>>i)&1), U=new Set(subset.map(x=>x[0])), j=new Set(subset.map(x=>x[1])).size;
   const union=new Set(subset.flatMap(([u])=>[...nei[u]]));
   assert.ok(subset.length<=2*j&&U.size>=j);
   if(j>=2)assert.ok(union.size>=t*j-k+U.size);
   assert.ok([...union].filter(v=>!R.has(v)).length>=subset.length);
   checks++;
 }
 const assignment=new Map();
 function aug(i,used){
   for(const v of cand[i])if(!used.has(v)){used.add(v);if(!assignment.has(v)||aug(assignment.get(v),used)){assignment.set(v,i);return true;}}
   return false;
 }
 for(let i=0;i<slots.length;i++)assert.ok(aug(i,new Set()));
 const port=new Map([...assignment].map(([v,i])=>[i,v]));
 const res=H.filter(v=>!R.has(v)&&!assignment.has(v));
 let first=true;const final=[];
 for(let i=0;i<p;i++){
   const x=T[2*i],y=T[2*i+1],tx=termPort.get(x)??x,ty=termPort.get(y)??y;
   const segments=(i===0?cover:[]).map((P,j)=>[port.get(2*j),...P,port.get(2*j+1)]);
   let u=tx,cur=x<k?[x]:[];
   for(const q of [...segments,[ty]]){
     cur.push(u);
     if(first){cur.push(...res);first=false;}
     cur.push(...q);u=cur.pop();
   }
   cur.push(ty);
   if(y<k)cur.push(y);
   final.push(cur);
 }
 const adjacency=(a,b)=>a>=k&&b>=k?a!==b:a<k&&b<k?Boolean(Z[a]&(1<<b)):nei[Math.min(a,b)].has(Math.max(a,b));
 assert.equal(new Set(final.flat()).size,k+n);
 assert.equal(final.flat().length,k+n);
 final.forEach((P,i)=>{
  assert.equal(P[0],T[2*i]);assert.equal(P.at(-1),T[2*i+1]);
  for(let j=1;j<P.length;j++)assert.ok(adjacency(P[j-1],P[j]));
 });
 families++;insertions+=cover.length;
}
assert.ok(terminals>0&&insertions>0);
console.log('Exceptional wide core: '+families+' paired covers, '+checks+' Hall subsets, '+insertions+' inserted paths, '+terminals+' exceptional terminal ports.');
