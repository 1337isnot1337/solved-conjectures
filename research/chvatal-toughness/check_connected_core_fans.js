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
let cases=0,strict=0,noUniversal=0,originPairs=0,sourceVar=0,cutChecks=0;
for(let rep=0;rep<1100;rep++){
 const t=1+rnd(4),L=2+rnd(2*t-1),k=2+rnd(5),n=L+1;
 const E=[], P=[];
 const allC=Array.from({length:k},(_,i)=>i),out=Array.from({length:L},(_,i)=>i+k);
 for(let a=0;a<k;a++) P.push({a,allow:allC});
 for(let a=0;a<k;a++)for(let i=0;i<t;i++){
  const V=rep%3===0?out:out.filter(()=>rnd(5)>0);
  E.push({a,allow:[a,...V]});
 }
 for(const a of out){
  const good=Math.ceil(L/2)+rnd(3)
  for(let j=0;j<good;j++)E.push({a,allow:[a,...allC,...out.filter(v=>v!==a&&rnd(4)===0)]});
  for(let j=0;j<rnd(5);j++)E.push({a,allow:[a,rnd(k),...out.filter(v=>v!==a&&rnd(4)===0)]});
 }
 const m=E.length, agg=v=>v<k?0:v-k+1;
 const own=E.map(x=>agg(x.a)),tar=E.map(x=>[...new Set(x.allow.map(agg))]);
 let pass=true;
 for(let I=1;I<1<<L;I++){
  const has=v=>v>0&&!!(I>>(v-1)&1);
  if(E.filter((_,s)=>!has(own[s])&&tar[s].some(has)).length<t){pass=false;break;}
  cutChecks++;
 }
 if(!pass)continue;
 const V=[...new Set(tar.filter((_,i)=>!own[i]).flat().filter(Boolean))];
 if(V.length<2)continue;
 const p=Array(k+L).fill(0); E.forEach(x=>p[x.a]++);P.forEach(x=>p[x.a]++);
 const locks=Array(m).fill(0),rows=[];
 for(const v of V.slice(0,2)){
  const group=E.map((_,s)=>s).filter(s=>own[s]===0&&tar[s].includes(v)&&locks[s]<2);
  assert(group.length);
  // Deliberately try different actual origins for the two direct targets.
  const j=rows.length?group.find(s=>E[s].a!==E[rows[0].s].a)??group[0]:group[0];
  locks[j]++;rows.push({a:0,b:v,s:j,x:1});
 }
 if(E[rows[0].s].a!==E[rows[1].s].a)sourceVar++;
 const sink=n+m,N=network(sink+1), refs=[];
 E.forEach((_,s)=>{
  const cap=2-locks[s];N.add(own[s],n+s,cap);
  for(const v of tar[s])if(v!==own[s]&&v!==0)refs.push([{a:own[s],b:v,s,x:0},N.add(n+s,v,cap)]);
 });
 for(let v=1;v<n;v++)if(!V.slice(0,2).includes(v))N.add(v,sink,1);
 assert.equal(N.run(0,sink),L-2);
 for(const [row,e] of refs)if(e.init>e.cap){row.x=e.init-e.cap;rows.push(row);}
 let cy;while((cy=cycle(n,rows)))for(const j of cy)rows[j].x--;
 const count=E.map(()=>0),tot=Array(n).fill(0);
 for(const e of rows){count[e.s]+=e.x;tot[e.a]+=e.x;}
 for(let v=1;v<n;v++){
  assert(tot[v]<=L-1);const opts=E.map((s,j)=>[s,j]).filter(([s,j])=>own[j]===v&&allC.every(a=>s.allow.includes(a))).map(([,j])=>j);
  const j=opts.find(j=>count[j]===0)??opts.find(j=>count[j]===1);
  assert(j!==undefined);rows.push({a:v,b:0,s:j,x:1,ret:true});count[j]++;
 }
 const F=[];for(let s=0;s<m;s++)if(count[s])F.push({a:own[s],b:n+s,x:count[s]});
 for(const row of rows)if(row.x)F.push({a:n+row.s,b:row.b,x:row.x,row});
 const div=Array(sink).fill(0),A=network(sink+2),refs2=[];
 for(const e of F){const l=e.x>>1;div[e.a]-=l;div[e.b]+=l;refs2.push([e,l,e.x%2?A.add(e.a,e.b,1):null]);}
 let need=0;
 for(let v=0;v<sink;v++)if(div[v]>0){A.add(sink,v,div[v]);need+=div[v];}else if(div[v]<0)A.add(v,sink+1,-div[v]);
 assert.equal(A.run(sink,sink+1),need);
 const color=[[],[]],ans=[E.map(x=>x.a),E.map(x=>x.a)];
 for(const [e,l,x] of refs2)if(e.row){
  const g=l+(x?x.init-x.cap:0);for(const [i,z] of [[0,g],[1,e.x-g]])if(z){assert.equal(z,1);color[i].push(e.row);}
 }
 const indeg=Array(n).fill(0),adj=Array.from({length:n},()=>new Set());
 for(const {a,b,x,ret} of rows)if(x&&!ret&&!adj[a].has(b)){adj[a].add(b);indeg[b]++;}
 const sorted=indeg.map((d,v)=>[d,v]).filter(([d])=>!d).map(([,v])=>v);
 for(let j=0;j<sorted.length;j++)for(const v of adj[sorted[j]])if(!--indeg[v])sorted.push(v);
 assert.equal(sorted.length,n);
 for(let i=0;i<2;i++){
  const used=new Set(),inQueue=Array.from({length:n},()=>[]);
  for(const a of sorted){
   for(const row of color[i].filter(e=>e.a===a&&e.ret)){
    assert(!used.has(row.s));used.add(row.s);const from=inQueue[a].pop();assert(from!==undefined);
    ans[i][row.s]=from;originPairs++;
   }
   for(const row of color[i].filter(e=>e.a===a&&!e.ret)){
    assert(!used.has(row.s));used.add(row.s);
    const from=a===0?E[row.s].a:inQueue[a].pop();assert(from!==undefined);
    inQueue[row.b].push(from);ans[i][row.s]=row.b+k-1;
   }
   assert.equal(inQueue[a].length,0);
  }
 }
 const all=[...E,...P], aa=[...ans[0],...allC],bb=[...ans[1],...allC.map(a=>(a+1)%k)];
 for(const B of [aa,bb]){
  assert(B.every((a,j)=>all[j].allow.includes(a)));
  for(let v=0;v<p.length;v++)assert.equal(B.filter(x=>x===v).length,p[v]);
 }
 const reached=new Set([0]);let prev;
 do{prev=reached.size;aa.forEach((a,i)=>{const b=bb[i];if(reached.has(a)||reached.has(b)){reached.add(a);reached.add(b);}});}while(reached.size!==prev);
 assert.equal(reached.size,k+L);
 if(all.every(()=>true)&&!Array.from({length:k+L},(_,i)=>i).some(v=>all.every(s=>s.allow.includes(v))))noUniversal++;
 if(k+L>2*t+1)strict++;
 cases++;
}
assert(cases&&strict&&noUniversal&&sourceVar);
console.log(JSON.stringify({cases,strict,noUniversal,originPairs,sourceVar,cutChecks}));
{
let cases=0,strict=0,noUniversal=0,originPairs=0,sourceVar=0,cutChecks=0,savings=0;
for(let rep=0;rep<1100;rep++){
 const t=1+rnd(4),L=2+rnd(2*t-1),k=2+rnd(5),n=L+1,dir=2+rnd(L-1),minGood=Math.floor((L-dir+1)/2)+1;
 const E=[], P=[];
 const allC=Array.from({length:k},(_,i)=>i),out=Array.from({length:L},(_,i)=>i+k);
 for(let a=0;a<k;a++) P.push({a,allow:allC});
 for(let a=0;a<k;a++)for(let i=0;i<t;i++){
  const V=rep%3===0?out:out.filter(()=>rnd(5)>0);
  E.push({a,allow:[a,...V]});
 }
 for(const a of out){
  const good=minGood+rnd(2)
  for(let j=0;j<good;j++)E.push({a,allow:[a,...allC,...out.filter(v=>v!==a&&rnd(4)===0)]});
  for(let j=0;j<rnd(5);j++)E.push({a,allow:[a,rnd(k),...out.filter(v=>v!==a&&rnd(4)===0)]});
 }
 const m=E.length, agg=v=>v<k?0:v-k+1;
 const own=E.map(x=>agg(x.a)),tar=E.map(x=>[...new Set(x.allow.map(agg))]);
 let pass=true;
 for(let I=1;I<1<<L;I++){
  const has=v=>v>0&&!!(I>>(v-1)&1);
  if(E.filter((_,s)=>!has(own[s])&&tar[s].some(has)).length<t){pass=false;break;}
  cutChecks++;
 }
 if(!pass)continue;
 const V=[...new Set(tar.filter((_,i)=>!own[i]).flat().filter(Boolean))];
 if(V.length<dir)continue;
 const p=Array(k+L).fill(0); E.forEach(x=>p[x.a]++);P.forEach(x=>p[x.a]++);
 const locks=Array(m).fill(0),rows=[];
 for(const v of V.slice(0,dir)){
  const group=E.map((_,s)=>s).filter(s=>own[s]===0&&tar[s].includes(v)&&locks[s]<2);
  if(!group.length)break;
  // Deliberately try different actual origins for the two direct targets.
  const j=rows.length?group.find(s=>E[s].a!==E[rows[0].s].a)??group[0]:group[0];
  locks[j]++;rows.push({a:0,b:v,s:j,x:1});
 }
 if(rows.length!==dir)continue;
 if(E[rows[0].s].a!==E[rows[1].s].a)sourceVar++;
 if(minGood<Math.ceil(L/2))savings++;
 const sink=n+m,N=network(sink+1), refs=[];
 E.forEach((_,s)=>{
  const cap=2-locks[s];N.add(own[s],n+s,cap);
  for(const v of tar[s])if(v!==own[s]&&v!==0)refs.push([{a:own[s],b:v,s,x:0},N.add(n+s,v,cap)]);
 });
 for(let v=1;v<n;v++)if(!V.slice(0,dir).includes(v))N.add(v,sink,1);
 assert.equal(N.run(0,sink),L-dir);
 for(const [row,e] of refs)if(e.init>e.cap){row.x=e.init-e.cap;rows.push(row);}
 let cy;while((cy=cycle(n,rows)))for(const j of cy)rows[j].x--;
 const count=E.map(()=>0),tot=Array(n).fill(0);
 for(const e of rows){count[e.s]+=e.x;tot[e.a]+=e.x;}
 for(let v=1;v<n;v++){
  assert(tot[v]<=L-dir-1+(V.slice(0,dir).includes(v)?1:0));const opts=E.map((s,j)=>[s,j]).filter(([s,j])=>own[j]===v&&allC.every(a=>s.allow.includes(a))).map(([,j])=>j);
  const j=opts.find(j=>count[j]===0)??opts.find(j=>count[j]===1);
  assert(j!==undefined);rows.push({a:v,b:0,s:j,x:1,ret:true});count[j]++;
 }
 const F=[];for(let s=0;s<m;s++)if(count[s])F.push({a:own[s],b:n+s,x:count[s]});
 for(const row of rows)if(row.x)F.push({a:n+row.s,b:row.b,x:row.x,row});
 const div=Array(sink).fill(0),A=network(sink+2),refs2=[];
 for(const e of F){const l=e.x>>1;div[e.a]-=l;div[e.b]+=l;refs2.push([e,l,e.x%2?A.add(e.a,e.b,1):null]);}
 let need=0;
 for(let v=0;v<sink;v++)if(div[v]>0){A.add(sink,v,div[v]);need+=div[v];}else if(div[v]<0)A.add(v,sink+1,-div[v]);
 assert.equal(A.run(sink,sink+1),need);
 const color=[[],[]],ans=[E.map(x=>x.a),E.map(x=>x.a)];
 for(const [e,l,x] of refs2)if(e.row){
  const g=l+(x?x.init-x.cap:0);for(const [i,z] of [[0,g],[1,e.x-g]])if(z){assert.equal(z,1);color[i].push(e.row);}
 }
 const indeg=Array(n).fill(0),adj=Array.from({length:n},()=>new Set());
 for(const {a,b,x,ret} of rows)if(x&&!ret&&!adj[a].has(b)){adj[a].add(b);indeg[b]++;}
 const sorted=indeg.map((d,v)=>[d,v]).filter(([d])=>!d).map(([,v])=>v);
 for(let j=0;j<sorted.length;j++)for(const v of adj[sorted[j]])if(!--indeg[v])sorted.push(v);
 assert.equal(sorted.length,n);
 for(let i=0;i<2;i++){
  const used=new Set(),inQueue=Array.from({length:n},()=>[]);
  for(const a of sorted){
   for(const row of color[i].filter(e=>e.a===a&&e.ret)){
    assert(!used.has(row.s));used.add(row.s);const from=inQueue[a].pop();assert(from!==undefined);
    ans[i][row.s]=from;originPairs++;
   }
   for(const row of color[i].filter(e=>e.a===a&&!e.ret)){
    assert(!used.has(row.s));used.add(row.s);
    const from=a===0?E[row.s].a:inQueue[a].pop();assert(from!==undefined);
    inQueue[row.b].push(from);ans[i][row.s]=row.b+k-1;
   }
   assert.equal(inQueue[a].length,0);
  }
 }
 const all=[...E,...P], aa=[...ans[0],...allC],bb=[...ans[1],...allC.map(a=>(a+1)%k)];
 for(const B of [aa,bb]){
  assert(B.every((a,j)=>all[j].allow.includes(a)));
  for(let v=0;v<p.length;v++)assert.equal(B.filter(x=>x===v).length,p[v]);
 }
 const reached=new Set([0]);let prev;
 do{prev=reached.size;aa.forEach((a,i)=>{const b=bb[i];if(reached.has(a)||reached.has(b)){reached.add(a);reached.add(b);}});}while(reached.size!==prev);
 assert.equal(reached.size,k+L);
 if(all.every(()=>true)&&!Array.from({length:k+L},(_,i)=>i).some(v=>all.every(s=>s.allow.includes(v))))noUniversal++;
 if(k+L>2*t+1)strict++;
 cases++;
}
assert(cases&&strict&&noUniversal&&sourceVar&&savings);
console.log(JSON.stringify({cases,strict,noUniversal,originPairs,sourceVar,cutChecks,savings}));

}
