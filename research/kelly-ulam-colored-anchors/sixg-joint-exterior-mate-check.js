// Exact 6g joint exterior-mate certificate for both-six profiles.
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

// Local necessary involution on five surviving source sites and their exterior mates.
// b sends an active source column either to an active source column or a neutral
// column for a distinct exterior mate. Do NOT require source invariance.
function localLift(s,ids,v,k,H){
 const b=s.maps[k],sites=[0,1,2,3,4,5].filter(i=>i!==v);
 const moved=sites.filter(i=>!s.active.includes(b[ids[i]]));
 const retained=sites.filter(i=>s.active.includes(b[ids[i]]));
 const neutral=s.good.filter((m,i)=>!s.active.includes(i)).map(bits);
 for(let p of perms(retained)){
  let f=Array(6);retained.forEach((i,h)=>f[i]=p[h]);
  if(retained.some(i=>f[f[i]]!==i||ids[f[i]]!==b[ids[i]]))continue;
  if(retained.some(i=>retained.some(j=>H[i][j]!==H[f[i]][f[j]])))continue;
  const opts=moved.map(i=>neutral.filter(c=>retained.every(j=>c[f[j]]===H[i][j])));
  function dfs(h,a){if(h===moved.length)return true;
   for(let c of opts[h])if(a.every((d,j)=>c[moved[j]]===d[moved[h]])&&dfs(h+1,a.concat([c])))return true;
   return false
  }if(dfs(0,[]))return true
 }
 return false
}
function pairTest(s,C,mask,g,H,kind){
 const ids=C.map(c=>s.good.indexOf(enc(c)));
 const req=[0,1,2,3,4,5].filter(i=>mask>>(i>>1)&1);
 const fixed=s.active.map(i=>[i,ids.filter(j=>j===i).length]);
 const choices=req.map(v=>g.allowed.filter(k=>localLift(s,ids,v,k,H)).map(k=>{
  let c=ids[v],b=s.maps[k],x=bits(s.good[c]),q=mv(s.Q,x).map(x=>x/12);
  return {e:b.map((j,i)=>i<j?[i,j,Number(i===c)-Number(j===c)]:null).filter(Boolean),
          d:s.acts[k].map((j,i)=>[j,i,q[j]-x[i]])}
 }));
 function dfs(i,e,d){if(i===choices.length)return true;
  for(let z of choices[i]){let E=e.concat(z.e),D=d.concat(z.d);
   if(feasible(s.good.length,E,fixed)&&feasible(6,D,[])&&dfs(i+1,E,D))return true
  }return false}
 let cases=kind==="b"?[[[0,1,0],[2,3,0],[4,5,0]],[[0,2,0],[0,4,0],[1,3,0],[1,5,0]]]:
  Array.from({length:4},(_,m)=>[2,4].flatMap((j,i)=>[[0,j+(m>>i&1),0],[1,j+1-(m>>i&1),0]]));
 return cases.some(d=>dfs(0,[],d))
}


// Enumerate the neutral-column pair of every forced exterior mate. The target
// neutral column of a mate has multiplicity exactly one, because the other
// endpoint of its b-orbit is a unique active column.
function localOptions(s,ids,v,k,H){
 const b=s.maps[k],sites=[0,1,2,3,4,5].filter(i=>i!==v);
 const moved=sites.filter(i=>!s.active.includes(b[ids[i]]));
 const retained=sites.filter(i=>s.active.includes(b[ids[i]]));
 const neutral=s.good.map((m,i)=>i).filter(i=>!s.active.includes(i));
 let out=new Map();
 for(let p of perms(retained)){
  let f=Array(6);retained.forEach((i,h)=>f[i]=p[h]);
  if(retained.some(i=>f[f[i]]!==i||ids[f[i]]!==b[ids[i]]))continue;
  if(retained.some(i=>retained.some(j=>H[i][j]!==H[f[i]][f[j]])))continue;
  const opts=moved.map(i=>neutral.filter(h=>retained.every(j=>bits(s.good[h])[f[j]]===H[i][j])));
  function dfs(h,a){if(h===moved.length){let z=moved.map((i,j)=>[b[ids[i]],a[j]]).sort((a,b)=>a[0]-b[0]);out.set(JSON.stringify(z),z);return}
   for(let c of opts[h])if(a.every((d,j)=>bits(s.good[c])[moved[j]]===bits(s.good[d])[moved[h]]) )dfs(h+1,a.concat(c));
  }dfs(0,[])
 }
 return [...out.values()]
}
function solveCounts(n,edges,fixed){
 const p=Array.from({length:n+1},(_,i)=>i),w=Array(n+1).fill(0);
 function find(x){if(p[x]!==x){let q=p[x];p[x]=find(q);w[x]+=w[q]}return p[x]}
 function join(i,j,d){let a=find(i),b=find(j),z=d-w[i]+w[j];if(a===b)return z===0;p[a]=b;w[a]=z;return true}
 for(let [i,j,d] of edges)if(!join(i,j,d))return null;
 for(let [i,k] of fixed)if(!join(i,n,k))return null;
 let a=find(n),z=w[n];let res=Array.from({length:n},(_,i)=>find(i)===a?w[i]-z:null);
 return res.some(x=>x!==null&&x<0)?null:res
}
function simultaneousOptions(s,C,mask,g,H,kind){
 const ids=C.map(c=>s.good.indexOf(enc(c)));
 assert(new Set(ids).size===6,"distinct active columns");
 const req=[0,1,2,3,4,5].filter(i=>mask>>(i>>1)&1);
 const fixed=s.active.map(i=>[i,ids.filter(j=>j===i).length]);
 const choices=req.map(v=>g.allowed.flatMap(k=>{
  let c=ids[v],b=s.maps[k],x=bits(s.good[c]),q=mv(s.Q,x).map(x=>x/12);
  let e=b.map((j,i)=>i<j?[i,j,Number(i===c)-Number(j===c)]:null).filter(Boolean),d=s.acts[k].map((j,i)=>[j,i,q[j]-x[i]]);
  return localOptions(s,ids,v,k,H).map(a=>({e,d,a}))
 }));
 let out=new Map();
 function dfs(i,e,d,a){
  if(i===choices.length){let counts=solveCounts(s.good.length,e,fixed);
   let cell=[...a].sort((a,b)=>a[0]-b[0]);let o={counts,cell};out.set(JSON.stringify(o),o);return}
  for(let z of choices[i]){let E=e.concat(z.e),D=d.concat(z.d);
   if(z.a.some(([i,j])=>a.has(i)&&a.get(i)!==j))continue;
   if(feasible(s.good.length,E,fixed)&&feasible(6,D,[]) )dfs(i+1,E,D,new Map([...a,...z.a]))
  }
 }
 let cases=kind==="b"?[[[0,1,0],[2,3,0],[4,5,0]],[[0,2,0],[0,4,0],[1,3,0],[1,5,0]]]:
  Array.from({length:4},(_,m)=>[2,4].flatMap((j,i)=>[[0,j+(m>>i&1),0],[1,j+1-(m>>i&1),0]]));
 for(let d of cases)dfs(0,[],d,new Map());
 return [...out.values()]
}
function compatible(s,L,R){
 let cells=new Set([...L.cell.map(([i,j])=>[i,j].join()),...R.cell.map(([j,i])=>[i,j].join())]);
 const c=[...cells].map(a=>a.split(",").map(Number));
 for(let i of s.good.keys())if(!s.active.includes(i)&&((L.counts[i]!==null&&c.filter(([j,k])=>i===j).length>L.counts[i])||(R.counts[i]!==null&&c.filter(([j,k])=>i===k).length>R.counts[i])))return false;
 return true
}

let stats={},finalProfiles=[];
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
  let count=[0,0,0,0,0];
  for(let c of Cs){let ct=c[0].map((_,i)=>c.map(r=>r[i]));
   if(!test(s,c,m,null,null)||!test(s,ct,m2,null,null))continue;count[0]++;
   let L=s.graphs.filter(g=>eq(g.F,FL)),R=s.graphs.filter(g=>eq(g.F,FR));
   if(!R.some(g=>test(s,c,m,g,null))||!L.some(g=>test(s,ct,m2,g,null)))continue;count[1]++;
   if(R.some(g=>test(s,c,m,g,kind))&&L.some(g=>test(s,ct,m2,g,kind)))count[2]++; else continue;
   if(L.some(a=>R.some(b=>pairTest(s,c,m,b,a.H,kind)&&pairTest(s,ct,m2,a,b.H,kind))))count[3]++;else continue;
   let witnesses=[];
   for(let a of L)for(let b of R){
    let j=simultaneousOptions(s,ct,m2,a,b.H,kind),k=simultaneousOptions(s,c,m,b,a.H,kind);
    if(j.some(x=>k.some(y=>compatible(s,x,y))))witnesses.push([a.H,b.H])
   }
   if(witnesses.length){
    count[4]++;
    assert(balanced&&n===2&&witnesses.length===1,"last profile shape / unique H pair");
    const degs=witnesses[0].map(H=>H.map(r=>r.reduce((a,b)=>a+b,0))),
          cd=c.map(r=>r.reduce((a,b)=>a+b,0));
    assert(degs.every(d=>d.every(x=>x===d[0])),"regular shore");
    const d=degs.map(d=>d[0]).sort((a,b)=>a-b),row=cd[0];
    assert(cd.every(x=>x===row)&&(eq(d,[1,3])&&row===2||eq(d,[2,4])&&row===4),"last shore degrees");
    const cp=[1];let M=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>+(i===j)));
    for(let k=1;k<=4;k++){M=mm(A,M);let a=-M.reduce((z,r,i)=>z+r[i],0)/k;cp.push(a);for(let i=0;i<4;i++)M[i][i]+=a}
    assert(eq(cp,[1,2,-7,-8,15]),"last characteristic polynomial");
    let factors=[];
    for(let side of [0,1]){
     const idx=[0,1,2].find(i=>!((side?m2:m)>>i&1)),w=mv([[4,-2],[-2,4]],T[idx]),
           u=side?[0,0,...w]:[...w,0,0],z=mv(A,u),zz=mv(A,z),j=u.findIndex(x=>x!==0),
           h=z.findIndex((x,i)=>z[j]*u[i]-x*u[j]),det=z[j]*u[h]-z[h]*u[j];
     assert(h>=0&&det!==0,"cyclic dimension at least two");
     let tau=(zz[j]*u[h]-zz[h]*u[j])/det,nu=(zz[j]*z[h]-zz[h]*z[j])/det;
     assert(zz.every((x,i)=>x===tau*z[i]-nu*u[i]),"cyclic dimension two");
     let aa=cp[1]+tau,bb=cp[2]+tau*aa-nu,fc=mv(side?FR:FL,w);
     assert(tau===-1&&aa===1&&[nu,bb].sort((a,b)=>a-b).join()==="-5,-3"&&cp[3]===-tau*bb+nu*aa&&cp[4]===nu*bb,"quadratic factors");
     assert(fc[0]*w[1]===fc[1]*w[0],"split planes");
     factors.push([nu,bb])
    }
    finalProfiles.push({FL,FR,m,m2,c,H:witnesses[0],factors})
   }
  }
  counts[n]??={old:0,shared:0,degree:0,lift:0,joint:0,realizations:[0,0,0,0,0]};
  ["old","shared","degree","lift","joint"].forEach((k,i)=>{if(count[i])counts[n][k]++;counts[n].realizations[i]+=count[i]})
 }
 stats[kind]=counts
}
assert(eq([stats.b[2].old,stats.b[3].old,stats.u[2].old,stats.u[3].old],[96,84,96,84]),"old profile counts");
assert(eq([stats.b[2].shared,stats.b[3].shared,stats.u[2].shared,stats.u[3].shared],[96,84,30,0]),"shared graph profile counts");
assert(eq([stats.b[2].degree,stats.b[3].degree,stats.u[2].degree,stats.u[3].degree],[96,84,30,0]),"degree check profile counts");
assert(eq([stats.b[2].joint,stats.b[3].joint,stats.u[2].joint,stats.u[3].joint],[12,0,0,0]),"joint counts");
assert(finalProfiles.length===12,"12 exact profile-cross realizations");

// All surviving finite core pairs are equivalent under shore exchange, full
// graph complementation, and within-shore pair-preserving relabeling.
const rowTypes=T.flatMap(t=>[t,t.map(x=>-x)]),DD0=rowTypes.map(a=>rowTypes.map(b=>ds(a,b)));
const pairMaps=perms([0,1,2]).flatMap(p=>Array.from({length:8},(_,m)=>p.flatMap((j,i)=>[2*j+(m>>i&1),2*j+1-(m>>i&1)])));
const transpose=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const canonical=finalProfiles[0],equiv=[];
for(let target of finalProfiles){
 let witness=null;
 for(let ex of [0,1])for(let comp of [0,1]){
  let H=canonical.H.map(h=>h.map((r,i)=>r.map((x,j)=>comp?(i===j?0:1-x):x))),
      C=canonical.c.map(r=>r.map(x=>comp?1-x:x)), DD=DD0.map(r=>r.map(x=>comp?-x:x));
  if(ex){H=H.slice().reverse();C=transpose(C);DD=transpose(DD)}
  let L=pairMaps.filter(q=>q.every((j,i)=>q.every((k,h)=>H[0][i][h]===target.H[0][j][k]))),
      R=pairMaps.filter(q=>q.every((j,i)=>q.every((k,h)=>H[1][i][h]===target.H[1][j][k])));
  for(let l of L)for(let r of R)if(l.every((j,i)=>r.every((k,h)=>C[i][h]===target.c[j][k]&&DD[i][h]===DD0[j][k])))witness={ex,comp,l,r}
 }
 assert(witness!==null,"single canonical signed core pair");
 equiv.push(witness)
}
console.log(JSON.stringify({stats,finalProfiles,canonical,equiv},null,2));

