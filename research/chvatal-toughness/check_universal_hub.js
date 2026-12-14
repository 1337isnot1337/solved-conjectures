'use strict';
const assert=require('node:assert/strict');
let s=987392;
const r=n=>((s=(Math.imul(s,1664525)+1013904223)>>>0)>>>8)%n;
function cover(L,U,can){
 const W=U.flatMap(v=>[v,v]), owner=Array(W.length).fill(-1);
 for(let l=0;l<L;l++){
  const seen=Array(W.length).fill(false);
  function augment(v){
   for(let i=0;i<W.length;i++)if(!seen[i]&&can(v,W[i])){
    seen[i]=true;
    if(owner[i]<0||augment(owner[i])){owner[i]=v;return true;}
   }
   return false;
  }
  if(!augment(l))return null;
 }
 return owner;
}
function run(width){
let tested=0,odd=0,cuts=0,deletions=0,choices=0;
for(let trial=0;trial<(width?1100:2600);trial++){
 const t=width?2+r(3):1+r(4),L=width?t+1+r(t):1+r(2*t),p=Array(L+1).fill(t);
 const D=width?2*t-L:L%2,d=width?D+1:1,K=Math.max(0,L-t-1);
 const budget=t*d;
 for(let j=r(width?2*budget+1:t);j;j--)p[r(p.length)]++;
 const top=p.slice(0,L).map(x=>x-t).sort((a,b)=>b-a).slice(0,K).reduce((a,b)=>a+b,0);
 if(width&&p[L]-t+top>=budget)continue;
 const n=p.reduce((a,x)=>a+x),prob=30+r(65), E=Array.from({length:n},()=>Array.from({length:L},()=>r(100)<prob));
 let ok=true;
 for(let I=1;I<1<<L;I++){
  const members=Array.from({length:L},(_,i)=>i).filter(i=>I>>i&1);
  cuts++;
  if(E.filter(row=>members.some(i=>row[i])).length < members.reduce((a,i)=>a+p[i],0)+t){ok=false;break;}
 }
 if(!ok)continue;
 tested++;if(L%2)odd++;
 const k=Math.ceil(L/2);
 let U=null,got=null;
 function visit(A,start){
  if(A.length===k){choices++;const D=cover(L,A,(i,s)=>E[s][i]);if(D){U=A.slice();got=D;return true;}return false;}
  for(let j=start;j<=n-(k-A.length);j++)if(visit([...A,j],j+1))return true;
  return false;
 }
 assert(visit([],0));
 const elig=E.map(row=>[...row,L].map((x,i)=>x?i:-1).filter(i=>i>=0));
 const fill=p.flatMap((q,i)=>Array(q-(i===L?U.length:0)).fill(i));
 const use=Array(n).fill(-1);
 for(const j of U)use[j]=-2;
 for(let j=0;j<fill.length;j++){
  const seen=Array(n).fill(false);
  function aug(v){
   for(let i=0;i<n;i++)if(use[i]!==-2&&!seen[i]&&elig[i].includes(fill[v])){
    seen[i]=true;if(use[i]<0||aug(use[i])){use[i]=v;return true;}
   }
   return false;
  }
  assert(aug(j));
 }
 const A=use.map(j=>j===-2?L:fill[j]),B1=A.slice(),B2=A.slice();
 got.forEach((leaf,i)=>{if(leaf<0)return;const S=U[i>>1],T=A.indexOf(leaf),B=i%2?B2:B1;assert(E[S][leaf]); B[S]=leaf;B[T]=L;});
 for(const B of [B1,B2]){
  assert(B.every((x,i)=>elig[i].includes(x)));
  p.forEach((v,i)=>assert.equal(B.filter(x=>x===i).length,v));
 }
 for(let i=0;i<L;i++)assert.notEqual(B1[A.indexOf(i)],B2[A.indexOf(i)]);
 for(let z=0;z<15;z++){
  const p=10+r(55),del=Array.from({length:L+2*n},()=>r(100)<p),adj=Array.from({length:del.length},()=>[]);
  function edge(x,y){if(!del[x]&&!del[y]){adj[x].push(y);adj[y].push(x);}}
  for(let i=0;i<n;i++){const x=L+2*i,y=x+1;edge(x,y);E[i].forEach((b,j)=>{if(b){edge(j,x);edge(j,y);}});}
  let oddC=0,c=0;const seen=new Set();
  for(let i=0;i<del.length;i++)if(!del[i]&&!seen.has(i)){
   const W=[i];seen.add(i);for(let j=0;j<W.length;j++)for(const v of adj[W[j]])if(!seen.has(v)){seen.add(v);W.push(v);}
   if(W.length%2)oddC++;if(W.some(v=>v<L))c++;
  }
  const killed=del.slice(0,L).filter(Boolean).length;
  let f=0;for(let i=0;i<n;i++)if(del[L+2*i]&&del[L+2*i+1])f++;
  assert(c<=killed+2*f+d);assert(oddC<=del.filter(Boolean).length+D);deletions++;
 }
}
assert(tested&&odd);
console.log(JSON.stringify({width,tested,odd,cuts,deletions,choices}));
}
run(false);run(true);
