// Exact local spectral / column-profile certificate, 6g signed core.
// No graph-order bound: the neutral exterior counts are arbitrary nonnegative integers.
const T=[[1,0],[0,1],[-1,-1]], match=[2,0,1], inv=[1,2,0];
const perms=a=>!a.length?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[v,...p]));
const bits=(m,n)=>Array.from({length:n},(_,i)=>m>>i&1);
const enc=a=>a.reduce((s,v,i)=>s+(v<<i),0);
const dot=(a,b)=>a.reduce((s,v,i)=>s+v*b[i],0);
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,v,i)=>s+v*B[i][j],0)));
const mv=(A,u)=>A.map(r=>dot(r,u)), adj=G=>[[G[1][1],-G[0][1]],[-G[1][0],G[0][0]]];
const D=(a,b)=>a[0]*(b[0]-b[1])+a[1]*b[1];
const types=s=>s.sizes.flatMap((v,i)=>Array(v).fill(i));
const assert=(c,m)=>{if(!c)throw Error(m)};
const cycleLengths=P=>{
 let seen=new Set(),out=[];
 for(let i=0;i<P.length;i++)if(!seen.has(i)){
  let v=i,k=0;while(!seen.has(v)){seen.add(v);k++;v=P[v]}out.push(k)
 }
 return out.sort((a,b)=>a-b).join(",")
};
const shapes=[];
for(let type of ["6b","6u","8a","8b","8c"]){
 let sizes=[2,2,2];if(type[0]==="8")sizes["abc".indexOf(type[1])]=4;
 let rows=[];
 for(let i=0;i<3;i++)for(let j=0;j<sizes[i];j++)
  rows.push(T[i].map(v=>(type==="6u"||j%2===0?1:-1)*v));
 let n=rows.length,G=mm([[...rows.map(r=>r[0])],[...rows.map(r=>r[1])]],rows);
 let det=G[0][0]*G[1][1]-G[0][1]**2,Q=rows.map((a,i)=>rows.map((b,j)=>
  det*Number(i===j)-2*dot(a,mv(adj(G),b))));
 let seen=new Set(),actions=[],Fs=new Map(),good=[],active=new Set(),maps=[];
 for(let m=0;m<1<<n;m++){
  let v=bits(m,n),q=mv(Q,v);
  if(!q.every(z=>z===0||z===det))continue;
  good.push(m);if(q.some((z,i)=>z!==det*v[i]))active.add(m);
 }
 let ix=new Map(good.map((m,i)=>[m,i]));
 for(let p of perms([...Array(n).keys()])){
  let P=p;
  if(n===6){if(!["6","3,3"].includes(cycleLengths(P)))continue;}
  else{
   P=Array(n);for(let j=0;j<4;j++){P[p[j]]=p[(j+1)%4];P[p[j+4]]=p[4+(j+1)%4]}
   let key=P.join(",");if(seen.has(key))continue;seen.add(key)
  }
  if(P.some((_,i)=>P.some((_,j)=>Q[i][P[j]]!==Q[j][P[i]])))continue;
  actions.push(P);
  let map=good.map(m=>{
   let v=bits(m,n),w=Array(n);P.forEach((j,i)=>w[j]=v[i]);
   let q=mv(Q,w);assert(q.every(z=>z===0||z===det),"bad binary reflection");
   let j=ix.get(enc(q.map(z=>z/det)));assert(j!==undefined,"bad alphabet map");return j
  });
  assert(map.every((j,i)=>map[j]===i),"not involution");maps.push(map);
  let marked=new Set(),orbs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
   let a=i,b=j,o=[];
   while(!marked.has([Math.min(a,b),Math.max(a,b)].join(","))){
    let e=[Math.min(a,b),Math.max(a,b)];marked.add(e.join(","));o.push(e);[a,b]=[P[a],P[b]]
   }
   if(o.length)orbs.push(o)
  }
  for(let m=0;m<1<<orbs.length;m++){
   let HR=Array.from({length:n},()=>[0,0]);
   orbs.forEach((o,i)=>{if(m>>i&1)o.forEach(([a,b])=>{
    for(let j=0;j<2;j++){HR[a][j]+=rows[b][j];HR[b][j]+=rows[a][j]}
   })});
   let F=[HR[0],HR[sizes[0]]];
   if(rows.some((r,i)=>HR[i].some((v,j)=>v!==r[0]*F[0][j]+r[1]*F[1][j])))continue;
   Fs.set(F.flat().join(","),F)
  }
 }
 shapes.push({type,sizes,rows,G,det,Fs:[...Fs.values()],actions,good,active:new Set([...active].map(m=>ix.get(m))),maps,ix})
}
assert(shapes.map(s=>s.actions.length).join()==="8,32,8,8,8","action counts");
assert(shapes.map(s=>s.Fs.length).join()==="14,14,12,12,12","F counts");
assert(shapes.map(s=>s.good.length).join()==="22,22,52,52,52","alphabet counts");

// Test full-support masks with the necessary column-multiset condition.
// Active multiplicities are fixed. Neutral multiplicities are unknown integers >=0.
// Each chosen residual imposes edges n_i-n_j=1[i=c]-1[j=c]. Relative-potential
// components check consistency and exact nonnegative feasibility.
let memo=new Map();
function countFeasible(sh,cols,ty,mask){
 let m=sh.good.length,ids=cols.map(c=>sh.ix.get(enc(c))),counts=Array(m).fill(0);
 assert(ids.every(i=>i!==undefined&&sh.active.has(i)),"bad active column");
 ids.forEach(i=>counts[i]++);
 let required=[...new Set(ids.filter((_,i)=>mask>>ty[i]&1))].sort((a,b)=>a-b);
 let key=sh.type+":"+counts.join(",")+":"+required.join(",");
 if(memo.has(key))return memo.get(key);
 let opts=required.map(c=>sh.maps.map(map=>map.map((j,i)=>i<j?[i,j,Number(i===c)-Number(j===c)]:null).filter(Boolean)));
 function consistent(edges){
  let adj=Array.from({length:m},()=>[]);
  for(let [a,b,d] of edges){adj[a].push([b,-d]);adj[b].push([a,d])}
  let seen=Array(m).fill(null);
  for(let i=0;i<m;i++)if(seen[i]===null){
   seen[i]=0;let que=[i],fixed=null,min=0;
   for(let v of que){
    min=Math.min(min,seen[v]);
    if(sh.active.has(v)){
     let value=counts[v]-seen[v];if(fixed!==null&&fixed!==value)return false;fixed=value
    }
    for(let [w,d] of adj[v]){
     let z=seen[v]+d;
     if(seen[w]===null){seen[w]=z;que.push(w)}
     else if(seen[w]!==z)return false
    }
   }
   if(fixed!==null&&fixed+min<0)return false
  }
  return true
 }
 function dfs(k,edges){
  if(k===opts.length)return true;
  for(let o of opts[k]){let e=edges.concat(o);if(consistent(e)&&dfs(k+1,e))return true}
  return false
 }
 let ok=dfs(0,[]);memo.set(key,ok);return ok
}
function crossBlocks(L,R){
 let bs=[],delta=L.rows.map(a=>R.rows.map(b=>D(a,b)));
 for(let i=0,ia=0;i<3;ia+=L.sizes[i++])
  for(let j=0,ja=0;j<3;ja+=R.sizes[j++]){
   if(delta[ia][ja]!==0)continue;
   let is=Array.from({length:L.sizes[i]},(_,k)=>ia+k),
    js=Array.from({length:R.sizes[j]},(_,k)=>ja+k),choices=[];
   for(let mask=0;mask<1<<(is.length*js.length);mask++){
    let X=is.map((_,u)=>js.map((_,v)=>mask>>(u*js.length+v)&1)),ok=true;
    for(let u=0;u<is.length;u++)for(let c=0;c<2;c++){
     let s=0;for(let t=0;t<R.rows.length;t++)s+=R.rows[t][c]*(js.includes(t)?2*X[u][js.indexOf(t)]:1);
     if(s)ok=false
    }
    for(let v=0;v<js.length;v++)for(let c=0;c<2;c++){
     let s=0;for(let t=0;t<L.rows.length;t++)s+=L.rows[t][c]*(is.includes(t)?2*X[is.indexOf(t)][v]:1);
     if(s)ok=false
    }
    if(ok)choices.push(X)
   }
   bs.push({is,js,choices})
  }
 return bs
}
let countStats={};
for(let L of shapes)for(let R of shapes){
 let key=L.type+R.type,bs=crossBlocks(L,R),lt=types(L),rt=types(R),A=L.rows.map(a=>R.rows.map(b=>(1-D(a,b))/2)),stat=Array(8).fill(0),n=0;
 function rec(k){
  if(k===bs.length){
   n++;let rs=A.map(r=>r.slice()),cs=R.rows.map((_,j)=>A.map(r=>r[j]));
   for(let mask=1;mask<8;mask++){
    let m2=0;for(let i=0;i<3;i++)if(mask>>i&1)m2|=1<<match[i];
    if(countFeasible(R,rs,lt,mask)&&countFeasible(L,cs,rt,m2))stat[mask]++
   }
   return
  }
  let b=bs[k];for(let X of b.choices){b.is.forEach((i,u)=>b.js.forEach((j,v)=>A[i][j]=X[u][v]));rec(k+1)}
 }
 rec(0);countStats[key]={n,stat}
}
let B=[[1,-1],[0,1]],BT=[[1,0],[-1,1]],I=Array.from({length:4},(_,i)=>Array.from({length:4},(_,j)=>Number(i===j)));
function char(A){
 let M=I.map(r=>r.slice()),c=[1];
 for(let k=1;k<=4;k++){
  M=mm(A,M);let z=-M.reduce((s,r,i)=>s+r[i],0)/k;
  assert(Number.isInteger(z),"noninteger char coefficient");c.push(z);
  for(let i=0;i<4;i++)M[i][i]+=z
 }
 return c
}
function full(A,sh,side){
 return T.map(r=>{
  let w=mv(adj(sh.G),r),u=side?[0,0,...w]:[...w,0,0],changed=[false,false,false];
  for(let k=1;k<=3;k++){u=mv(A,u);for(let j=0;j<3;j++)if(dot(T[j],side?u.slice(0,2):u.slice(2)))changed[j]=true}
  return changed.every(Boolean)
 })
}
let spectral=0,raw=[0,0,0,0],survivors=[],n1Polys=new Map(),after={},pencilRows={},coupledSigns={};
for(let L of shapes)for(let R of shapes){
 let C=mm(B,R.G).map(r=>r.map(v=>-v/2)),E=mm(BT,L.G).map(r=>r.map(v=>-v/2));
 for(let FL of L.Fs)for(let FR of R.Fs){
  let A=FL.map((r,i)=>r.concat(C[i])).concat(FR.map((r,i)=>E[i].concat(r)));
  let fL=full(A,L,0),fR=full(A,R,1),mask=fL.reduce((s,b,i)=>s+(b?1<<i:0),0),n=fL.filter(Boolean).length;
  assert(fL.every((v,i)=>v===fR[match[i]]),"inconsistent support");
  spectral++;raw[n]++;
  let key=L.type+R.type;if(!countStats[key].stat[mask])continue;
  survivors.push({key,n,A,fL,fR});
  if(n===1){
   let cp=char(A).join(","),z=n1Polys.get(cp)||0;n1Polys.set(cp,z+1);
   assert((R.type[0]==="8"&&fL.some((b,i)=>!b&&R.sizes[match[i]]===2))||
          (L.type[0]==="8"&&fR.some((b,i)=>!b&&L.sizes[inv[i]]===2)),"missing small zero type");
   continue
  }
  if(!after[key])after[key]=[0,0,0,0];after[key][n]++;
  if(L.type[0]==="8"||R.type[0]==="8"){
   assert(n===2,"unexpected full-support count");
   if(R.type[0]==="8")assert(fL.every((b,i)=>b===(R.sizes[match[i]]===2)),"wrong nonfull target");
   if(L.type[0]==="8")assert(fR.every((b,i)=>b===(L.sizes[inv[i]]===2)),"wrong nonfull target");
   for(let side of [0,1]){
    let target=side?L:R;if(target.type[0]!=="8")continue;
    let source=side?R:L,idx=(side?fR:fL).findIndex(b=>!b);
    let w=mv(adj(source.G),T[idx]),u=side?[0,0,...w]:[...w,0,0],v=mv(A,u),v2=mv(A,v);
    let j=u.findIndex(z=>z!==0),h=v.findIndex((z,k)=>v[j]*u[k]-z*u[j]!==0);
    assert(h!==-1,"Krylov degree one");
    let det=v[j]*u[h]-v[h]*u[j],tau=(v2[j]*u[h]-v2[h]*u[j])/det,
        nu=(v2[j]*v[h]-v2[h]*v[j])/det;
    assert(Number.isInteger(tau)&&Number.isInteger(nu)&&v2.every((z,i)=>z===tau*v[i]-nu*u[i]),"visible quadratic");
    let cp=char(A),a=cp[1]+tau,b=cp[2]+tau*a-nu,disc=a*a-4*b;
    assert(cp[3]===-tau*b+nu*a&&cp[4]===nu*b,"quadratic division");
    assert(disc>0&&!Array.from({length:disc+1},(_,i)=>i*i).includes(disc),"unseen reducible");
    assert(a!==-tau||b!==nu,"equal visible and unseen factor");
    let z=mv(side?FR:FL,w),split=w[0]*z[1]===w[1]*z[0],key=[split?"split":"coupled",a,b].join(",");
    pencilRows[key]=(pencilRows[key]||0)+1;
    if(!split){
      assert(source.type==="6b"&&target.type[0]==="8"&&a===1&&b===-7,"unexpected coupled shape");
      // Normalize u by the actual leading s row; w is the signed source line vanishing on idx.
      const X=source.rows,Y=target.rows,sourceTypes=types(source),
        Delta=X.map(x=>Y.map(y=>side?D(y,x):D(x,y))),
        s=Delta[sourceTypes.indexOf(idx)],uf=mv(Delta,s).map(z=>z/2),
        wf=X.map(x=>dot(x,[-T[idx][1],T[idx][0]])),
        uu=[uf[0],uf[source.sizes[0]]],ww=[wf[0],wf[source.sizes[0]]],
        fu=mv(side?FR:FL,uu),z=fu.map((v,i)=>2*v+uu[i]);
      assert(dot(uf,uf)===12&&dot(wf,wf)===4&&dot(s,s)===4,"coupled line norms");
      let ep=[1,-1].find(e=>z.every((v,i)=>v===3*e*ww[i]));
      assert(ep!==undefined,"coupled visible tilt");
      coupledSigns[ep]=(coupledSigns[ep]||0)+1
    }
   }
  }
 }
}
assert(spectral===4096&&raw.join()==="130,60,1056,2850","spectral catalogue counts");
assert(survivors.length===708,"count survivors");
assert([...n1Polys.values()].reduce((s,v)=>s+v,0)===36,"one-type survivors");
assert([...n1Polys.keys()].sort().join("|")===["1,3,-7,-15,18","1,1,-10,-4,24","1,2,-12,-18,27","1,2,-12,-8,32"].sort().join("|"),"one-type spectra");
assert(Object.values(after).flat().reduce((s,v)=>s+v,0)===672,"remaining profiles");
assert(Object.values(pencilRows).reduce((s,v)=>s+v,0)===396,"nonfull pencil count");
assert(pencilRows['coupled,1,-7']===24&&Object.keys(pencilRows).filter(k=>k.startsWith('coupled')).length===1,"coupled unseen profile");
assert(coupledSigns['1']===12&&coupledSigns['-1']===12,"coupled tilt counts");
console.log(JSON.stringify({shapes:shapes.map(s=>({type:s.type,actions:s.actions.length,F:s.Fs.length,alphabet:s.good.length})),countStats,spectral,raw,afterCount:survivors.length,n1Polys:[...n1Polys],after,pencilRows,coupledSigns},null,2));
