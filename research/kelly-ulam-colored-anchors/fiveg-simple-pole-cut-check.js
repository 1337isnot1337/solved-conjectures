// Exact structural certificate for 5g. No graph-order enumeration.
"use strict";
const assert=(c,m)=>{if(!c)throw Error(m)};
const names=["a","b","c","d","e"];
const pairs=[];
for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
const edges=new Set(["0,1","0,3","1,2","1,3","1,4","2,4"]);
const pc=m=>{let n=0;for(;m;m>>=1)n+=m&1;return n};
const cuts=[];
for(let a=1;a<32;a++)if(pc(a)===2)
 for(let b=1;b<32;b++)if(!(a&b)&&(pc(b)===3||(pc(b)===2&&a<b))){
  const sep=pairs.map(([i,j])=>{const forward=(a&(1<<i))&&(b&(1<<j));const reverse=(a&(1<<j))&&(b&(1<<i));return Number(Boolean(forward||reverse));});
  cuts.push({a,b,sep});
 }
assert(cuts.length===25,"nonzero cuts");
cuts.push({a:0,b:0,sep:pairs.map(()=>0)});
const compatible=(x,y)=>{
 if(!x.a||!y.a)return true;
 const s=(x.a|x.b)&(y.a|y.b), diff=s&(x.a^y.a), same=s&~diff;
 return pc(diff)!==1&&pc(same)!==1;
};
function inspect(indices,n){
 const c=pairs.map((_,j)=>indices.reduce((s,i)=>s+cuts[i].sep[j],0));
 return c.every((k,j)=>edges.has(pairs[j].join(","))?k>=(n===4?2:1):(n===4?k!==1&&k!==2:k!==1));
}
function multiset(n,visit,idx=[],start=0){
 if(idx.length===n){visit(idx);return}
 for(let i=start;i<cuts.length;i++)multiset(n,visit,idx.concat(i),i);
}
function goodOrth(idx){return idx.every((i,k)=>idx.slice(k+1).every(j=>compatible(cuts[i],cuts[j])))}
let tripleCover=0,triplePass=0,fourCover=0,fourPass=[];
multiset(2,idx=>{if(inspect(idx,2)){tripleCover++;if(goodOrth(idx))triplePass++}});
multiset(4,idx=>{if(inspect(idx,4)){fourCover++;if(goodOrth(idx))fourPass.push(idx.map(i=>cuts[i]))}});
assert(triplePass===0,"three-root leftover");
assert(fourCover===26&&fourPass.length===4,"four-root count");
// Every surviving multiset has a repeated 2+3 cut and a 2+2 witness.
// The witness omits one vertex of the triple side, and its old/new
// orthogonality separates the shared four vertices into two pairs each
// consisting of one minority vertex and one triple-side vertex.
function witness(P,Q){
 if(pc(P.a)!==2||pc(P.b)!==3||pc(Q.a)!==2||pc(Q.b)!==2)return false;
 const s=(Q.a|Q.b), d=s&(P.a^Q.a), t=s&~d;
 return pc(s&P.a)===2&&pc(s&P.b)===2&&pc(d&P.a)===1&&pc(d&P.b)===1&&pc(t&P.a)===1&&pc(t&P.b)===1;
}
let rows=[];
for(const row of fourPass){
 let ok=false;
 for(let i=0;i<row.length;i++)for(let j=i+1;j<row.length;j++)
  if(row[i].a===row[j].a&&row[i].b===row[j].b)
   for(let k=0;k<row.length;k++)if(k!==i&&k!==j&&witness(row[i],row[k]))ok=true;
 assert(ok,"missing proportionality witness");
 rows.push(row.map(x=>[x.a,x.b]));
}
const result={cuts:cuts.length,threeRootCover:tripleCover,threeRootCompatible:triplePass,fourRootCover:fourCover,fourRootCompatible:rows.length,rows};

console.log(JSON.stringify(result,null,2));
