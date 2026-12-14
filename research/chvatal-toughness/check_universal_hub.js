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

{
const A=require('node:assert/strict');
let seed=18742;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
let cases=0,cutChecks=0,swaps=0;
for(let rep=0;rep<1300;rep++){
 const n=2+rnd(8),m=n*(1+rnd(4)),h=rnd(n), E=[];
 for(let i=0;i<m;i++){const a=i%n,choices=new Set([a]);for(let j=0;j<1+rnd(n);j++)choices.add(rnd(n));E.push([a,[...choices]]);}
 let t=1000;
 for(let I=1;I<(1<<n)-1;I++){
  const c=E.filter(([a,V])=>!(I>>a&1)&&V.some(v=>I>>v&1)).length;
  t=Math.min(t,c);cutChecks++;
 }
 if(t<1)continue;
 const candidates=Array.from({length:n},(_,i)=>i).filter(i=>i!==h&&E.some(([a,V])=>a===i&&V.includes(h)));
 if(!candidates.length)continue;
 const nt=1+rnd(Math.min(t,candidates.length)),T=new Map();
 for(let j=0;j<nt;j++){const i=candidates.splice(rnd(candidates.length),1)[0]; const C=E.map(([a,V],s)=>(a===i&&V.includes(h)?s:-1)).filter(x=>x>=0);T.set(i,C[rnd(C.length)]);}
 const R=new Set(T.values()),F=new Set();
 for(let j=rnd(t-nt+1);j;j--){const C=E.map((_,s)=>s).filter(s=>!F.has(s)&&!R.has(s));if(!C.length)break;F.add(C[rnd(C.length)]);}
 const src=h,sink=n+m, G=Array.from({length:sink+1},()=>[]);
 function add(a,b,cap){const e={b,cap,rev:G[b].length};G[a].push(e);G[b].push({b:a,cap:0,rev:G[a].length-1});return e;}
 const gates=new Map();
 E.forEach(([a,V],s)=>{if(!R.has(s)&&!F.has(s)){
   const g=add(a,n+s,1),entries=V.filter(v=>v!==a).map(v=>[v,add(n+s,v,1)]);gates.set(s,[g,entries]);
 }});
 for(const i of T.keys())add(i,sink,1);
 let value=0;
 while(true){
  const Q=[src],prev=Array(sink+1).fill(null);prev[src]=[-1,-1];
  for(let j=0;j<Q.length;j++){
   const a=Q[j];G[a].forEach((e,k)=>{if(e.cap&&!prev[e.b]){prev[e.b]=[a,k];Q.push(e.b);}});
  }
  if(!prev[sink])break;
  for(let v=sink;v!==src;){const [a,k]=prev[v],e=G[a][k];e.cap--;G[v][e.rev].cap++;v=a;}
  value++;
 }
 A.equal(value,nt); const next=E.map(x=>x[0]);
 for(const [s,[g,es]] of gates)if(g.cap===0){const used=es.filter(([,e])=>e.cap===0);A.equal(used.length,1);next[s]=used[0][0];}
 for(const [i,s] of T){A.equal(E[s][0],i);next[s]=h;swaps++;}
 for(const s of F)A.equal(next[s],E[s][0]);
 for(let a=0;a<n;a++)A.equal(next.filter(v=>v===a).length,E.filter(([v])=>v===a).length);
 A(next.every((a,s)=>E[s][1].includes(a)));cases++;
}
A(cases&&swaps);
console.log(JSON.stringify({cases,cutChecks,swaps}));

}

{
const assert=require('node:assert/strict');
let seed=38391;const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
let cases=0,positive=0,matchings=0,cuts=0;
for(let trial=0;trial<1700;trial++){
 const n=2+rnd(3),m=n*(1+rnd(2)),h=rnd(n),E=[],quota=Array(n).fill(0);
 for(let s=0;s<m;s++){const a=s%n,elig=new Set([a]); if(a!==h&&rnd(4)<3)elig.add(h);
  for(let j=0;j<rnd(n+1);j++)elig.add(rnd(n)); E.push([a,[...elig]]);quota[a]++;}
 const W=new Map();let possible=true;
 for(let i=0;i<n;i++)if(i!==h){const cand=E.map(([a,V],s)=>a===i&&V.includes(h)?s:-1).filter(s=>s>=0);if(!cand.length){possible=false;break;}W.set(cand[rnd(cand.length)],i);}
 if(!possible)continue;
 let yes=true;
 for(let I=1;I<1<<n;I++)if(!(I>>h&1)){
  const a=E.filter(([v,V],s)=>!W.has(s)&&!(I>>v&1)&&V.some(u=>I>>u&1)).length;
  let k=0;for(let v=0;v<n;v++)if(I>>v&1)k++;
  if(2*a<k)yes=false;cuts++;
 }
 const q=quota.slice(),patterns=new Set();
 function rec(s,bits){if(s===m){patterns.add(bits);matchings++;return;}
  const V=W.has(s)?[W.get(s),h]:E[s][1];
  for(const v of V)if(q[v]){q[v]--;rec(s+1,(W.has(s)&&v===h)?bits|(1<<W.get(s)):bits);q[v]++;}
 }
 rec(0,0);const all=((1<<n)-1)^(1<<h);
 assert.equal([...patterns].some(b=>patterns.has(all^b)),yes);
 if(yes)positive++;cases++;
}
assert(cases>positive&&positive>0);
console.log(JSON.stringify({twoFanCases:cases,positive,matchings,cuts}));
}
