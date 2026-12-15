'use strict';
const assert=require('node:assert/strict');
function pop(x){let n=0;while(x){x&=x-1;n++;}return n;}
function components(g,left){
 const out=[];
 while(left){
  let q=left&-left,s=0;
  while(q){const bit=q&-q;q^=bit;if(s&bit)continue;s|=bit;q|=g[31-Math.clz32(bit)]&left&~s;}
  left^=s;out.push(s);
 }
 return out;
}
function kappa(g,s){
 let k=pop(s)-1;
 for(let d=s;;d=(d-1)&s){
   if(pop(d)<k&&components(g,s^d).length>=2)k=pop(d);
   if(!d)return k;
 }
}
let seed=24586213;
function rnd(n){seed=(Math.imul(1664525,seed)+1013904223)>>>0;return (seed>>>8)%n;}
let fixtures=0, subsets=0, proofs=0, nonGlobal=0, pathCount=0;
function test(J,b,missing,routed=[]){
 const part=b.flatMap((m,i)=>Array(m).fill(i)),n=part.length,a=(1<<n)-1;
 const groups=b.map((_,v)=>part.reduce((s,u,i)=>s|(u===v?1<<i:0),0));
 const X=part.map(u=>part.reduce((s,v,i)=>s|(((J[u]>>v)&1)<<i),0));
 const F=X.map(()=>0), load=X.map(()=>b.map(()=>0));
 function del(u,v){
   if(((X[u]>>v)&1)&&!(F[u]&(1<<v))&&!load[u][part[v]]&&!load[v][part[u]]){
     F[u]|=1<<v;F[v]|=1<<u;load[u][part[v]]++;load[v][part[u]]++;
   }
 }
 if(Array.isArray(missing))missing.forEach(([u,v])=>del(u,v));
 else for(let i=0;i<n*7;i++)del(rnd(n),rnd(n));
 const Y=X.map((s,i)=>s&~F[i]);
 const d=b.map((_,v)=>Math.max(...load.map(x=>x[v])));
 nonGlobal+=F.filter(x=>pop(x)>Math.max(...d)).length;
 let gone=0;
 for(const P of routed){
   P.forEach((u,i)=>{assert.ok(!(gone&(1<<u)));gone|=1<<u;for(let j=i+1;j<P.length;j++)assert.equal(!!(Y[u]&(1<<P[j])),j===i+1);});
   pathCount++;
 }
 if(!routed.length&&missing===true)gone=1<<rnd(n);
 const r=groups.map(f=>pop(f&gone)), m=a^gone;
 let h=0;
 b.forEach((x,i)=>{assert.ok(x-r[i]>=2*d[i]+1);if((x-r[i]-2*d[i])*b[h]<(b[h]-r[h]-2*d[h])*x)h=i;});
 const num=b[h]-r[h]-2*d[h],den=b[h], k=kappa(X,a);
 const ky=kappa(Y,m);assert.ok(ky*den>=num*k);
 for(let s=m;;s=(s-1)&m){
   const rem=m^s,cs=components(Y,rem);
   if(cs.length>=2||pop(rem)<=1){
     const D=groups.reduce((w,f,i)=>w|(pop(f&rem)<=2*d[i]?f:0),0);
     assert.ok(pop(D)*num<=pop(s)*den);
     const thick=rem&~D, comps=components(Y,thick);
     let t=D;
     if(thick&&comps.length===1&&pop(rem)>1){
       const outside=cs.find(c=>!(c&thick));assert.ok(outside);
       const u=part[31-Math.clz32(outside&-outside)];
       t=groups.reduce((w,f,v)=>w|(((J[u]>>v)&1)?f:0),0);
     }
     assert.equal(t&~D,0);
     assert.ok(pop(a^t)<=1||components(X,a^t).length>=2);
     proofs++;
   }
   subsets++;
   if(s===0)break;
 }
 fixtures++;
}
for(let t=0;t<28;t++)test(t%2?[6,5,3]:[2,5,2],t%3?[4,4,4]:[3,5,4],true);
test([2,5,2],[4,4,4],[],[[0,4,8]]);
test([6,5,3],[5,5,5],[[0,5],[0,10]],[[0,6,1,5]]);
test([6,5,3],[5,5,5],[[0,5],[0,10],[1,6]],[[0,7,1]]);
test([2,5,2],[5,5,5],[],[[0,5,10],[1,6,11]]);
assert.ok(nonGlobal>0);
console.log('Fibre connectivity: '+fixtures+' fixtures, '+subsets+' residual subsets, '+proofs+' rounded cut witnesses, '+pathCount+' induced paths, '+nonGlobal+' clones above the per-interface budget globally.');
function evenCycle(w){
 const n=w.length;
 function dfs(start,seq,seen){
   const v=seq.at(-1);
   if(seq.length>=4&&seq.length%2===0&&w[v][start]>0)return seq;
   for(let u=start+1;u<n;u++)if(!(seen&(1<<u))&&w[u][v]>0){
     const ans=dfs(start,[...seq,u],seen|1<<u);
     if(ans)return ans;
   }
   return null;
 }
 for(let s=0;s<n;s++){const hits=dfs(s,[s],1<<s);if(hits)return hits;}
 return null;
}
const matrix=n=>Array.from({length:n},()=>Array(n).fill(0));
const degrees=w=>w.map(r=>r.reduce((a,x)=>a+x,0));
function undirected(w,i,j,d){w[i][j]+=d;w[j][i]+=d;}
let sparse=0, cancelled=0, repaired=0;
for(let trial=0;trial<18;trial++){
 const n=7+trial%3,t=matrix(n),w=matrix(n),d=1+trial%2;
 const mode=trial%3, root=0, end=mode===2?n-1:0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)undirected(w,i,j,10+2*rnd(4));
 for(let i=1;i<n;i++) {const p=rnd(i);undirected(t,p,i,1);undirected(w,p,i,1);}
 if(mode===2)undirected(w,root,end,-1);
 const before=degrees(w);
 let seq;
 while((seq=evenCycle(w))){
  const dec=Math.min(...seq.filter((_,i)=>i%2===0).map((u,i)=>w[u][seq[2*i+1]]));
  seq.forEach((u,i)=>undirected(w,u,seq[(i+1)%seq.length],i%2?dec:-dec));
  cancelled++;
 }
 assert.deepEqual(degrees(w),before);
 const h=w.map((r,i)=>r.map((v,j)=>v+t[i][j]));
 const todo=new Set(h.map((_,i)=>i)), order=[];
 while(todo.size){
  const v=[...todo].find(u=>[...todo].filter(j=>h[u][j]).length<=4);
  assert.notEqual(v,undefined);todo.delete(v);order.push(v);
 }
 order.reverse();sparse++;
 const inc=h.map(()=>[]);let count=0;
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=0;k<h[i][j];k++){
   inc[i].push([j,count]);inc[j].push([i,count++]);
 }
 const stack=[root], reverse=[], used=new Set();
 while(stack.length){
  const u=stack.at(-1);
  if(inc[u].length){const [v,i]=inc[u].pop();if(!used.has(i)){used.add(i);stack.push(v);}}
  else reverse.push(stack.pop());
 }
 const path=reverse.reverse();assert.equal(used.size,count);assert.equal(path.at(-1),end);
 if(mode===0)path.pop();
 const b=h.map((_,i)=>path.filter(v=>v===i).length);
 assert.ok(b.every(x=>x>=10*d+4));
 const vertices=b.map((k,i)=>Array.from({length:k},(_,j)=>i*1000+j));
 const group=i=>Math.floor(i/1000);
 const pool=vertices.flat(), bad=new Map(pool.map(v=>[v,new Set()]));
 const partmiss=(u,j)=>[...bad.get(u)].filter(v=>group(v)===j).length;
 for(let i=0;i<pool.length*18;i++){
  const u=pool[rnd(pool.length)],v=pool[rnd(pool.length)],a=group(u),b=group(v);
  if(a!==b&&!bad.get(u).has(v)&&partmiss(u,b)<d&&partmiss(v,a)<d){
    bad.get(u).add(v);bad.get(v).add(u);
  }
 }
 const lab=Array(path.length).fill(-1);
 if(mode){lab[0]=vertices[root][0];lab[lab.length-1]=vertices[end][end===root?1:0];}
 const nb=i=>(mode?[i-1,i+1].filter(j=>j>=0&&j<lab.length):[(i+lab.length-1)%lab.length,(i+1)%lab.length]);
 for(const v of order){
   const idx=path.map((u,i)=>u===v&&lab[i]<0?i:-1).filter(i=>i>=0);
   const existing=new Set(lab.filter(u=>u>=0&&group(u)===v));
   const avail=vertices[v].filter(u=>!existing.has(u));
   assert.equal(idx.length,avail.length);
   const forbidden=(i,u)=>nb(i).some(j=>lab[j]>=0&&bad.get(u).has(lab[j]));
   assert.ok(idx.every(i=>avail.filter(u=>forbidden(i,u)).length<=2*d));
   assert.ok(avail.every(u=>idx.filter(i=>forbidden(i,u)).length<=8*d+2));
   const match=new Map();
   function aug(i,seen){
      for(const u of avail)if(!seen.has(u)&&!forbidden(i,u)){
        seen.add(u);
        if(!match.has(u)||aug(match.get(u),seen)){match.set(u,i);return true;}
      }
      return false;
   }
   for(const i of idx)assert.ok(aug(i,new Set()));
   for(const [u,i] of match)lab[i]=u;
 }
 assert.equal(new Set(lab).size,pool.length);
 assert.ok(lab.every((u,i)=>group(u)===path[i]&&nb(i).every(j=>!bad.get(u).has(lab[j]))));
 repaired++;
}
console.log('Sparse fibre support: '+sparse+' support orders, '+cancelled+' cancellations, '+repaired+' per-interface matching repairs.');
