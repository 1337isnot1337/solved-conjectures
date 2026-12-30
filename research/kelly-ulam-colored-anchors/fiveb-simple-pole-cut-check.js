// Exact 5b structural cut reduction. No graph-order enumeration.
"use strict";
const assert=(ok,msg)=>{if(!ok)throw Error(msg)};
const pc=m=>{let n=0;for(;m;m>>=1)n+=m&1;return n};
const edges=new Set(["0,1","0,2","0,4","1,3","2,3","2,4"]);
const pairs=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
const cuts=[];for(let a=1;a<32;a++)for(let b=a+1;b<32;b++)
 if(!(a&b)&&pc(a&15)!==1&&pc(b&15)!==1){
 const sep=pairs.map(([i,j])=>Number(Boolean((a&(1<<i))&&(b&(1<<j))||(a&(1<<j))&&(b&(1<<i)))));
 cuts.push({a,b,sep});
 }
cuts.push({a:0,b:0,sep:pairs.map(()=>0)});
assert(cuts.length===21,"cuts");
const orth=(x,y)=>{if(!x.a||!y.a)return true;let s=(x.a|x.b)&(y.a|y.b),d=s&(x.a^y.a);return pc(d)!==1&&pc(s&~d)!==1};
function inspect(n){
 let count=0,compatible=[];
 function rec(indices,start){
  if(indices.length===n){
   let c=pairs.map((_,j)=>indices.reduce((s,i)=>s+cuts[i].sep[j],0));
   if(!c.every((k,i)=>edges.has(pairs[i].join(","))?k>=(n===2?1:2):n===2?k!==1:k!==1&&k!==2))return;
   count++;
   if(indices.every((i,k)=>indices.slice(k+1).every(j=>orth(cuts[i],cuts[j]))))compatible.push(indices.map(i=>cuts[i]));
   return;
  }
  for(let i=start;i<cuts.length;i++)rec(indices.concat(i),i);
 }
 rec([],0);return {count,compatible};
}
let r2=inspect(2),r4=inspect(4);
assert(r2.count===6&&r2.compatible.length===1,"three-root cuts");
assert(r4.count===24&&r4.compatible.length===4,"four-root cuts");
// For a repeated cut R with all four circuit types and a different
// partition Q with all four circuit types, the shared circuit splits
// into two pairs each meeting both sides of R. If R has no e, one
// two-term restricted inner product forces its circuit ratio. If R
// and Q both have e, the group without e fixes that ratio and the
// other group fixes the e coordinate. Either way R vectors collinear.
function kills(R,Q){
 if(((R.a|R.b)&15)!==15||((Q.a|Q.b)&15)!==15)return false;
 let d=(R.a^Q.a)&15,s=15&~d;
 if(pc(d)!==2||pc(s)!==2||pc(d&R.a)!==1||pc(d&R.b)!==1||pc(s&R.a)!==1||pc(s&R.b)!==1)return false;
 let Re=Boolean((R.a|R.b)&16),Qe=Boolean((Q.a|Q.b)&16);
 return !Re||Qe;
}
let survivors=[];
for(let row of r4.compatible){
 let killed=false;
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)if(row[i].a===row[j].a&&row[i].b===row[j].b)
  for(let k=0;k<4;k++)if(k!==i&&k!==j&&kills(row[i],row[k]))killed=true;
 if(!killed)survivors.push(row);
}
assert(survivors.length===1,"four-root survivors");
const format=r=>r.map(row=>row.map(c=>[c.a,c.b]));
const result={cuts:cuts.length,threeRootCoverage:r2.count,threeRootCompatible:format(r2.compatible),fourRootCoverage:r4.count,fourRootCompatible:format(r4.compatible),fourRootSurvivors:format(survivors)};

console.log(JSON.stringify(result,null,2));
