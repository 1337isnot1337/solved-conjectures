// Exact 6g both-six shared-induced-shore profile certificate.
// No bound on neutral exterior cardinalities. Run with node.
const T=[[1,0],[0,1],[-1,-1]], pair=[2,0,1], B=[[1,-1],[0,1]],BT=[[1,0],[-1,1]];
const assert=(x,m)=>{if(!x)throw Error(m)};
const dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0);
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((z,x,i)=>z+x*B[i][j],0)));
const mv=(A,b)=>A.map(r=>dot(r,b));
const bits=m=>Array.from({length:6},(_,i)=>m>>i&1),enc=a=>a.reduce((z,x,i)=>z+(x<<i),0);
const perms=a=>!a.length?[[]]:a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const cyc=p=>{let seen=new Set(),out=[];for(let i=0;i<6;i++)if(!seen.has(i)){let j=i,n=0;do{seen.add(j);n++;j=p[j]}while(j!==i);out.push(n)}return out.sort().join()};
const ds=(a,b)=>dot(a,mv(B,b)),spectrumMask=(A,side)=>{
 // Both-six Gram G=[[4,2],[2,4]]; adjugate [[4,-2],[-2,4]].
 let mask=0;
 for(let i=0;i<3;i++){let w=mv([[4,-2],[-2,4]],T[i]),u=side?[0,0,...w]:[...w,0,0],used=0;
  for(let k=1;k<=3;k++){u=mv(A,u);for(let j=0;j<3;j++)if(dot(T[j],side?u.slice(0,2):u.slice(2)))used|=1<<j}
  if(used===7)mask|=1<<i;
 }return mask
};
function shape(balanced){
 const X=T.flatMap(t=>[t,t.map(x=>balanced?-x:x)]),Q=X.map((r,i)=>X.map((s,j)=>12*Number(i===j)-2*dot(r,mv([[4,-2],[-2,4]],s))));
 const good=[];for(let m=0;m<64;m++)if(mv(Q,bits(m)).every(x=>x===0||x===12))good.push(m);
 const active=good.map((m,i)=>i).filter(i=>!eq(mv(Q,bits(good[i])),bits(good[i]).map(x=>12*x)));
 const acts=perms([0,1,2,3,4,5]).filter(p=>["3,3","6"].includes(cyc(p))&&p.every((_,i)=>p.every((_,j)=>Q[i][p[j]]===Q[j][p[i]])));
 const maps=acts.map(p=>good.map(m=>{let x=bits(m),y=Array(6);p.forEach((j,i)=>y[j]=x[i]);let z=mv(Q,y);assert(z.every(x=>x===0||x===12),"Q U binary");let h=good.indexOf(enc(z.map(x=>x/12)));assert(h>=0,"alphabet");return h}));
 maps.forEach(m=>assert(m.every((j,i)=>m[j]===i),"involution"));
 // Independent brute enumeration of all 15 possible internal edges, rather
 // than enumerating permutation edge orbits. Keep the full H, not just F.
 const edges=[];for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)edges.push([i,j]);
 const graphs=[];
 for(let m=0;m<1<<15;m++){
  let H=Array.from({length:6},()=>Array(6).fill(0));
  edges.forEach(([i,j],k)=>H[i][j]=H[j][i]=m>>k&1);
  let HX=mm(H,X),F=[HX[0],HX[2]];
  if(!eq(HX,mm(X,F)))continue;
  let allowed=acts.map((p,k)=>k).filter(k=>acts[k].every((j,i)=>acts[k].every((l,h)=>H[j][l]===H[i][h])));
  if(allowed.length)graphs.push({H,F,allowed})
 }
 return {X,Q,good,active,acts,maps,graphs,Fs:[...new Map(graphs.map(g=>[String(g.F),g.F])).values()]}
}
// The old cross block is forced at changed entries; balanced zero blocks
// are constant, unbalanced zero blocks permutation matrices.
function crosses(s,balanced){
 return Array.from({length:8},(_,m)=>s.X.map((a,i)=>s.X.map((b,j)=>{
  let d=ds(a,b);return d?(1-d)/2:balanced?(m>>(i>>1)&1):Number((i&1)^ (j&1) ^ (m>>(i>>1)&1)) 
 })))
}
// Weighted union-find relative potentials: weight[x]=value[x]-value[parent[x]].
// A distinguished fixed-zero vertex imposes fixed active multiplicities.
function feasible(n,edges,fixed){
 const p=Array.from({length:n+1},(_,i)=>i),w=Array(n+1).fill(0);
 function find(x){if(p[x]!==x){let q=p[x];p[x]=find(q);w[x]+=w[q]}return p[x]}
 function join(i,j,d){let a=find(i),b=find(j),z=d-w[i]+w[j];if(a===b)return z===0;p[a]=b;w[a]=z;return true}
 for(let [i,j,d] of edges)if(!join(i,j,d))return false;
 for(let [i,k] of fixed)if(!join(i,n,k))return false;
 let a=find(n),z=w[n];for(let i=0;i<n;i++)if(find(i)===a&&w[i]-z<0)return false;
 return true
}
function test(s,C,mask,g,degree){
 const ids=C.map(c=>s.good.indexOf(enc(c)));
 assert(ids.every(i=>s.active.includes(i)),"opposite column active");
 const req=[...new Set(ids.filter((_,i)=>mask>>(i>>1)&1))];
 const fixed=s.active.map(i=>[i,ids.filter(j=>j===i).length]);
 const allowed=g?g.allowed:s.acts.map((_,i)=>i);
 const choices=req.map(c=>allowed.map(k=>{
  const b=s.maps[k],x=bits(s.good[c]),q=mv(s.Q,x).map(x=>x/12);
  return {e:b.map((j,i)=>i<j?[i,j,Number(i===c)-Number(j===c)]:null).filter(Boolean),
    d:s.acts[k].map((j,i)=>[j,i,q[j]-x[i]])}
 }));
 function dfs(i,e,d){if(i===choices.length)return true;
  for(let z of choices[i]){let E=e.concat(z.e),D=d.concat(z.d);
   if(feasible(s.good.length,E,fixed)&&(!degree||feasible(6,D,[]))&&dfs(i+1,E,D))return true
  }return false}
 if(!degree)return dfs(0,[],[]);
 // Degree-class balance: either each balanced pair has equal degree, or
 // corresponding signed degrees all agree. In unbalanced case equal unordered pairs.
 let cases=degree==="b"?[[[0,1,0],[2,3,0],[4,5,0]],[[0,2,0],[0,4,0],[1,3,0],[1,5,0]]]:
  Array.from({length:4},(_,m)=>[2,4].flatMap((j,i)=>[[0,j+(m>>i&1),0],[1,j+1-(m>>i&1),0]]));
 return cases.some(d=>dfs(0,[],d))
}
let stats={};
for(let balanced of [true,false]){
 let s=shape(balanced),kind=balanced?"b":"u",Cs=crosses(s,balanced);
 assert(s.good.length===22&&s.Fs.length===14&&s.acts.length===(balanced?8:32)&&s.graphs.length===(balanced?16:46),"shape catalogue");
 let counts={};
 for(let FL of s.Fs)for(let FR of s.Fs){
  let C=mm(B,[[4,2],[2,4]]).map(r=>r.map(x=>-x/2)),E=mm(BT,[[4,2],[2,4]]).map(r=>r.map(x=>-x/2));
  let A=FL.map((r,i)=>r.concat(C[i])).concat(FR.map((r,i)=>E[i].concat(r)));
  let m=spectrumMask(A,0),m2=spectrumMask(A,1),n=bits(m).reduce((a,b)=>a+b,0);
  assert(m2===Array.from({length:3},(_,i)=>m>>i&1?1<<pair[i]:0).reduce((a,b)=>a|b,0),"paired mask");
  if(!n)continue;
  let count=[0,0,0];
  for(let c of Cs){let ct=c[0].map((_,i)=>c.map(r=>r[i]));
   if(!test(s,c,m,null,null)||!test(s,ct,m2,null,null))continue;count[0]++;
   let L=s.graphs.filter(g=>eq(g.F,FL)),R=s.graphs.filter(g=>eq(g.F,FR));
   if(!R.some(g=>test(s,c,m,g,null))||!L.some(g=>test(s,ct,m2,g,null)))continue;count[1]++;
   if(R.some(g=>test(s,c,m,g,kind))&&L.some(g=>test(s,ct,m2,g,kind)))count[2]++;
  }
  counts[n]??={old:0,shared:0,degree:0,realizations:[0,0,0]};
  ["old","shared","degree"].forEach((k,i)=>{if(count[i])counts[n][k]++;counts[n].realizations[i]+=count[i]})
 }
 stats[kind]=counts
}
assert(eq([stats.b[2].old,stats.b[3].old,stats.u[2].old,stats.u[3].old],[96,84,96,84]),"old profile counts");
assert(eq([stats.b[2].shared,stats.b[3].shared,stats.u[2].shared,stats.u[3].shared],[96,84,30,0]),"shared graph profile counts");
assert(eq([stats.b[2].degree,stats.b[3].degree,stats.u[2].degree,stats.u[3].degree],[96,84,30,0]),"degree check profile counts");
console.log(JSON.stringify(stats,null,2));
