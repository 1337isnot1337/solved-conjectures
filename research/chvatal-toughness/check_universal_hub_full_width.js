'use strict';
const assert=require('node:assert/strict');
let seed=2928897;
const rnd=n=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>10)%n;
function network(n){
 const G=Array.from({length:n},()=>[]);
 function add(a,b,cap){
  const e={b,cap,init:cap,rev:G[b].length};G[a].push(e);G[b].push({b:a,cap:0,init:0,rev:G[a].length-1});return e;
 }
 function run(src,dst){
  let f=0;
  while(true){
   const q=[src],prev=Array(n).fill(null);prev[src]=[-1,-1];
   for(let i=0;i<q.length;i++){
    const a=q[i];G[a].forEach((e,j)=>{if(e.cap&&!prev[e.b]){prev[e.b]=[a,j];q.push(e.b);}});
   }
   if(!prev[dst])return f;
   let ncap=1e9;
   for(let v=dst;v!==src;){const [a,j]=prev[v];ncap=Math.min(ncap,G[a][j].cap);v=a;}
   for(let v=dst;v!==src;){const [a,j]=prev[v],e=G[a][j];e.cap-=ncap;G[v][e.rev].cap+=ncap;v=a;}
   f+=ncap;
  }
 }
 return {add,run};
}
function cycle(n,rows){
 const color=Array(n).fill(0),before=Array(n).fill(null);
 const adj=Array.from({length:n},()=>[]);
 rows.forEach((e,j)=>{if(e.x>0)adj[e.a].push(j);});
 function dfs(a){
  color[a]=1;
  for(const j of adj[a]){
   const b=rows[j].b;
   if(color[b]===1){const z=[j];for(let v=a;v!==b;){const i=before[v];z.push(i);v=rows[i].a;}return z;}
   if(!color[b]){before[b]=j;const r=dfs(b);if(r)return r;}
  }
  color[a]=2;return null;
 }
 for(let a=0;a<n;a++)if(!color[a]){const z=dfs(a);if(z)return z;}
 return null;
}
let feasible=0,wide=0,unbalanced=0,swaps=0,sameGate=0,erased=0,usedReturn=0,cuts=0,maxUse=0;
for(let rep=0;rep<2604;rep++){
 const hard=rep<4,t=hard?2+rep:1+rnd(5),L=hard?2*t:1+rnd(2*t),n=L+1,h=0, p=Array.from({length:n},()=>t+rnd(9)), E=[];
 if(hard||rep%4===0)for(let a=0;a<n;a++)p[a]=hard?t:t+1;
 const sparse=rep%4===0, prob=20+rnd(75);
 for(let a=0;a<n;a++)for(let j=0;j<p[a];j++){
  const V=new Set([a,h]);
  if(hard){
   if(!a){V.add(1);V.add(2);}
   else if(a===1){if(j<2)V.add(3+j);else{V.add(5+2*(j-2));V.add(6+2*(j-2));}}
   else if(a>2)for(let v=3;v<n;v++)V.add(v);
  }else if(sparse&&a===h) V.add(1);
  else for(let v=1;v<n;v++)if(rnd(100)<prob)V.add(v);
  E.push([a,[...V]]);
 }
 const m=E.length;let pass=true;
 for(let I=1;I<(1<<n)-1;I++){
  cuts++;if(E.filter(([a,V])=>!(I>>a&1)&&V.some(v=>I>>v&1)).length<t){pass=false;break;}
 }
 if(!pass)continue;
 feasible++;if(L===2*t)wide++;if(p.some(x=>x!==p[0]))unbalanced++;
 if(L===1){assert(E.some(([a,V])=>a===h&&V.includes(1)));continue;}
 function visible(){return [...new Set(E.filter(x=>x[0]===h).flatMap(x=>x[1]).filter(x=>x!==h))];}
 let V=visible();
 if(V.length===1){
  const v=V[0],x=E.findIndex(([a,x])=>a===h&&x.includes(v)),y=E.findIndex(([a,x])=>a===v&&x.some(b=>b!==h&&b!==v));
  assert(x>=0&&y>=0);E[x][0]=v;E[y][0]=h;V=visible();swaps++;
 }
 assert(V.length>=2);
 const forcedTargets=V.slice(0,2), locks=Array(m).fill(0), rows=[];
 for(const v of forcedTargets){const j=E.findIndex(([a,V],i)=>a===h&&V.includes(v)&&locks[i]<2);assert(j>=0);locks[j]++;rows.push({a:h,b:v,s:j,x:1});}
 if(locks.includes(2))sameGate++;
 const sink=n+m, N=network(sink+1), ref=[];
 E.forEach(([a,V],j)=>{
  const cap=2-locks[j];N.add(a,n+j,cap);
  for(const v of V)if(v!==a&&v!==h)ref.push([{a,b:v,s:j,x:0},N.add(n+j,v,cap)]);
 });
 for(let v=1;v<n;v++)if(!forcedTargets.includes(v))N.add(v,sink,1);
 assert.equal(N.run(h,sink),L-2);
 for(const [v,e] of ref)if(e.init>e.cap){v.x=e.init-e.cap;rows.push(v);}
 if(!hard&&rep%3===0){
  const loads=E.map(()=>0);for(const e of rows)loads[e.s]+=e.x;
  let pair=null;
  for(let i=0;i<m&&!pair;i++)if(E[i][0]!==h&&loads[i]<2)for(let j=i+1;j<m;j++)if(E[j][0]!==h&&loads[j]<2&&E[i][0]!==E[j][0]&&E[i][1].includes(E[j][0])&&E[j][1].includes(E[i][0])){pair=[i,j];break;}
  if(pair){const [i,j]=pair;rows.push({a:E[i][0],b:E[j][0],s:i,x:1},{a:E[j][0],b:E[i][0],s:j,x:1});}
 }
 let cy;while((cy=cycle(n,rows))){for(const j of cy)rows[j].x--;erased++;}
 const count=E.map(()=>0),out=p.map(()=>0);
 for(const e of rows){count[e.s]+=e.x;out[e.a]+=e.x;}
 for(let v=1;v<n;v++){
  assert(out[v]<=L-1);maxUse=Math.max(maxUse,out[v]);
  let j=E.findIndex(([a],s)=>a===v&&count[s]===0);
  if(j<0){j=E.findIndex(([a],s)=>a===v&&count[s]===1);usedReturn++;}
  assert(j>=0);rows.push({a:v,b:h,s:j,x:1});count[j]++;
 }
 const cir=[];
 for(let j=0;j<m;j++)if(count[j])cir.push({a:E[j][0],b:n+j,x:count[j]});
 for(const row of rows)if(row.x)cir.push({a:n+row.s,b:row.b,x:row.x,row});
 const D=Array(sink).fill(0),M=network(sink+2),P=[];
 for(const e of cir){const l=e.x>>1;D[e.a]-=l;D[e.b]+=l;
  P.push([e,l,e.x%2?M.add(e.a,e.b,1):null]);}
 let supply=0;for(let v=0;v<sink;v++)if(D[v]>0){M.add(sink,v,D[v]);supply+=D[v];}else if(D[v]<0)M.add(v,sink+1,-D[v]);
 assert.equal(M.run(sink,sink+1),supply);
 const a=E.map(x=>x[0]),b=a.slice(),C=[new Set(),new Set()];
 for(const [e,l,ref] of P)if(e.row){
  const g=l+(ref?ref.init-ref.cap:0);
  for(const [color,x,ans] of [[0,g,a],[1,e.x-g,b]])if(x){assert.equal(x,1);assert(!C[color].has(e.row.s));C[color].add(e.row.s);ans[e.row.s]=e.b;}
 }
 for(const o of [a,b])for(let v=0;v<n;v++)assert.equal(o.filter(x=>x===v).length,p[v]);
 for(const o of [a,b])assert(o.every((x,j)=>E[j][1].includes(x)));
 const linked=new Set([h]);let old;do{old=linked.size;for(let j=0;j<m;j++)if(linked.has(a[j])||linked.has(b[j])){linked.add(a[j]);linked.add(b[j]);}}while(old<linked.size);
 assert.equal(linked.size,n);
}
assert(feasible&&wide&&unbalanced&&swaps&&erased&&usedReturn);
console.log(JSON.stringify({feasible,wide,unbalanced,swaps,sameGate,erased,usedReturn,cuts,maxUse}));
