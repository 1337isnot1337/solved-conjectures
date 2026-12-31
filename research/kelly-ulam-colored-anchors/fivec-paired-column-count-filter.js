// Exact finite structural reduction for nonscalar 5c. Not graph-order enumeration.
// All sizes follow from the analytic support bounds. Outside vertices are arbitrary.
const range=(a,b)=>Array.from({length:b-a+1},(_,i)=>a+i);
const perms=a=>a.length?a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p])):[[]];
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const mv=(A,v)=>A.map(r=>dot(r,v));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
const eye=n=>range(0,n-1).map(i=>range(0,n-1).map(j=>+(i===j)));
function rank(A){
 A=A.map(r=>r.map(BigInt));let k=0;
 for(let j=0;j<A[0].length;j++){
  let p=A.findIndex((r,i)=>i>=k&&r[j]!==0n);if(p<0)continue;
  [A[k],A[p]]=[A[p],A[k]];
  for(let i=k+1;i<A.length;i++){let t=A[i][j],u=A[k][j];if(t)A[i]=A[i].map((x,l)=>u*x-t*A[k][l]);}k++;
 }return k
}
function cycles(p){
 let seen=new Set(),cs=[];
 for(let i=0;i<p.length;i++)if(!seen.has(i)){let c=[];for(let j=i;!seen.has(j);j=p[j]){seen.add(j);c.push(j)}cs.push(c)}return cs
}
function rowsR(H,G,M,S){return [[H,S,1,0],[G,S,-1,1],[M,-S,0,1]].flatMap(([n,s,a,b])=>range(0,n-1).map(i=>i<(n+s)/2?[a,b]:[-a,-b]))}
function quarterPerms(rows,det,adj){
 let n=rows.length,out=[];
 for(let c=0;c<=8-n;c++){
  let a=[...rows,...Array.from({length:c},()=>[0,0])],N=a.length;
  let Q=a.map((x,i)=>a.map((y,j)=>det*+(i===j)-2*dot(x,mv(adj,y))));
  let count=0,pass=[];
  for(let p of perms(range(0,N-1))){
   let cs=cycles(p);
   if(cs.some(c=>c.length<3)||cs.reduce((s,c)=>s+c.length-(c.length%2?1:2),0)!==4)continue;
   if(!cs.every(c=>[0,1].every(j=>c.reduce((s,k)=>s+a[k][j],0)===0&&(c.length%2||c.reduce((s,k,i)=>s+(-1)**i*a[k][j],0)===0))))continue;
   count++;
   if(Q.every((r,i)=>r.every((_,j)=>Q[i][p[j]]===Q[j][p[i]])))pass.push(p);
  }out.push({c,count,pass})
 }return out
}
function invariantGraphs(rows,ps){
 let n=rows.length,edges=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)edges.push([i,j]);
 let graphMap=new Map();
 for(let p of ps){
  let seen=new Set(),orbits=[];for(let [i0,j0] of edges){
   if(seen.has(i0*n+j0))continue;
   let o=[],i=i0,j=j0;
   while(!seen.has(i*n+j)){seen.add(i*n+j);o.push([i,j]);[i,j]=[p[i],p[j]].sort((a,b)=>a-b)}
   orbits.push(o)
  }
  for(let b=0;b<2**orbits.length;b++){
   let vals=rows.map(()=>[0,0]),mask=0;
   for(let k=0;k<orbits.length;k++)if(b>>k&1)for(let [i,j] of orbits[k]){
    vals[i][0]+=rows[j][0];vals[i][1]+=rows[j][1];vals[j][0]+=rows[i][0];vals[j][1]+=rows[i][1];
    mask+=2**edges.findIndex(e=>e[0]===i&&e[1]===j)
   }
   let u=rows.findIndex(x=>x[0]!==0&&x[1]===0),v=rows.findIndex(x=>x[0]===0&&x[1]!==0);
   let a=vals[u][0]/rows[u][0],b0=vals[v][0]/rows[v][1],c=vals[u][1]/rows[u][0],d=vals[v][1]/rows[v][1];
   if(!rows.every(([x,y],i)=>vals[i][0]===x*a+y*b0&&vals[i][1]===x*c+y*d))continue;
   let rec=graphMap.get(mask)||{mat:[a,b0,c,d].join(","),ps:[]};rec.ps.push(p);graphMap.set(mask,rec)
  }
 }return graphMap
}
function degreePatterns(rows,p,j){
 let N=rows.length,inactive=rows.map((r,i)=>r[j]===0?i:-1).filter(i=>i>=0),s=inactive.reduce((s,i)=>s+rows[i][1-j],0),out=new Set(),cs=cycles(p);
 for(let b=0;b<2**inactive.length;b++){
  if(inactive.reduce((s,i,k)=>s+((b>>k)&1)*rows[i][1-j],0)*2!==s)continue;
  let a=rows.map(r=>r[j]===0?0:(1-r[j])/2);inactive.forEach((i,k)=>a[i]=(b>>k)&1);
  let z=a.map((x,i)=>x+rows[i][j]),d=rows.map(()=>0),ok=true;
  for(let c of cs){for(let i=0;i<c.length-1;i++)d[c[i+1]]=d[c[i]]+z[c[i+1]]-a[c[i]];if(d[c[0]]!==d[c.at(-1)]+z[c[0]]-a[c.at(-1)])ok=false}
  if(!ok)continue;
  for(let sh=cs.length===2?-2*N:0;sh<=(cs.length===2?2*N:0);sh++){
   let q=d.slice();if(cs.length===2)for(let i of cs[1])q[i]+=sh;
   let levels=[...new Set(q)].sort((a,b)=>a-b);
   if(levels.every(v=>[0,1].every(j=>rows.reduce((s,r,i)=>s+(q[i]===v?r[j]:0),0)===0)))out.add(q.map(x=>levels.indexOf(x)).join(","));
  }
 }return out
}
function Rtable(H,G,M,S){
 let rows=rowsR(H,G,M,S),a=H+G,b=-G,c=G+M,ps=quarterPerms(rows,a*c-b*b,[[c,-b],[-b,a]]);
 if(ps.some(x=>x.c&&x.pass.length))throw Error("Unexpected collar");
 let graphs=invariantGraphs(rows,ps[0].pass),result=new Map();
 for(let rec of graphs.values()){
  let sets=[new Set(),new Set()];
  for(let p of rec.ps)for(let j of [0,1])for(let d of degreePatterns(rows,p,j))sets[j].add(d);
  let x=result.get(rec.mat)||{f:false,k:false,both:false};
  x.f||=sets[0].size>0;x.k||=sets[1].size>0;x.both||=[...sets[0]].some(v=>sets[1].has(v));result.set(rec.mat,x)
 }return {ps:ps.map(x=>[x.c,x.count,x.pass.length]),graphs:graphs.size,result}
}
function RR(H,G,M,S){
 const sizes=[H,G,M],evals=[[1,0],[-1,1],[0,1]],ss=[S,S,-S],rows=[];
 for(let t=0;t<3;t++)for(let s of [-1,1]){
  if((sizes[t]+s*ss[t])/2===0)continue;
  let vals=sizes.map((n,j)=>range(-(n-ss[j])/2+ +(j===t&&s===-1),(n+ss[j])/2- +(j===t&&s===1)));
  let set=new Set();for(let a of vals[0])for(let b of vals[1])for(let c of vals[2])set.add([a-b,b+c].join(","));
  rows.push({t,s,set})
 }
 let J=[[H+G,-G],[-G,G+M]],out=[];
 for(let x of range(-8,8))for(let y of range(-8,8))for(let z of range(-8,8))for(let w of range(-8,8)){
  if(J[0][0]*z+J[0][1]*w!==J[1][0]*x+J[1][1]*y)continue;
  if(rows.every(({t,s,set})=>set.has([s*dot(evals[t],[x,y]),s*dot(evals[t],[z,w])].join(","))))out.push([x,y,z,w])
 }return out
}
function LL(m,n){let out=[];for(let a of range(-m/2,m/2-1))for(let d of range(-n/2,n/2))for(let b of range(-m/2,m/2))for(let c of range(-n/2,n/2-1))if(b*n===d*m)out.push([a,b,d,c]);return out}
function info(A,H,G,M){
 let J=[[H+G,-G],[-G,G+M]];
 let uR=[[1,0],[-1,1],[0,1]].map(([x,y])=>[0,0,J[1][1]*x+G*y,G*x+J[0][0]*y]);
 let X=eye(4),pows=[];for(let i=0;i<4;i++){pows.push(X);X=mul(A,X)}
 let roots=rank(pows.map(x=>x.flat()));if(roots<3)return null;
 let dirs=[[1,0,0,0],[0,1,0,0],...uR],evals=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,-1,1],[0,0,0,1]];
 let vis=dirs.map(v=>rank(pows.map(X=>mv(X,v))));
 let supp=dirs.map((v,i)=>evals.map((e,j)=>((i<2)!==(j<2))&&pows.slice(1).some(P=>dot(mv(P,v),e)!==0)).map(Number).join(""));
 return {roots,miss:vis.map(x=>roots-x),supp}
}
let lr=[[1,0],[1,0],[-1,0],[-1,0],[0,1],[0,1],[0,-1],[0,-1]],lp=quarterPerms(lr,16,[[4,0],[0,4]])[0].pass;
let L=new Set([...invariantGraphs(lr,lp).values()].map(x=>x.mat));
let before=0,afterLeaf=0,afterR=0,profileCounts=[],survivors=[];
let tables=[];
for(let [H,G,M] of [[2,2,2],[4,2,2],[2,4,2],[2,2,4]])for(let S of [0,2]){
 let rs=RR(H,G,M,S),table=Rtable(H,G,M,S),N=H+G+M;
 tables.push({H,G,M,S,ps:table.ps,graphs:table.graphs,result:[...table.result]});
 for(let [m,n] of [[2,4],[4,2],[4,4]]){
  let cnt=[0,0,0];
  for(let [a,b,d,c] of LL(m,n))for(let [x,y,z,w] of rs){
   let A=[[a,d,-(H+G)/2,G/2],[b,c,G/2,-(G+M)/2],[-m/2,0,x,z],[0,-n/2,y,w]],v=info(A,H,G,M);
   if(!v)continue;before++;cnt[0]++;
   if(m===4&&n===4? !L.has([a,b,d,c].join(",")) : ![0,-1].includes(m===4?a:c))continue;
   afterLeaf++;cnt[1]++;
   let f=v.supp[0]==="00111"&&(v.miss[0]===0||(N===8&&v.miss[0]<=1&&n===4));
   let k=v.supp[1]==="00111"&&(v.miss[1]===0||(N===8&&v.miss[1]<=1&&m===4));
   let T=table.result.get([x,y,z,w].join(","));
   if(f&&!T?.f||k&&!T?.k||f&&k&&!T?.both)continue;
   afterR++;cnt[2]++;
   survivors.push({m,n,H,G,M,S,a,b,d,c,x,y,z,w,...v,f,k})
  }profileCounts.push({m,n,H,G,M,S,cnt})
 }
}
if(before!==24044||afterLeaf!==9016||afterR!==1800||survivors.some(x=>x.H+x.G+x.M===8&&x.S===2))throw Error("Unexpected structural result");

function leafConfigs(rows,j,m){
 const N=rows.length,idx=rows.map((r,i)=>r[j]===0?i:-1).filter(i=>i>=0),sum=idx.reduce((s,i)=>s+rows[i][1-j],0),pats=[];
 for(let b=0;b<2**idx.length;b++)if(idx.reduce((s,i,k)=>s+((b>>k)&1)*rows[i][1-j],0)*2===sum)pats.push(b);
 let k=m/2,lists=k===1?pats.map(x=>[x]):pats.flatMap((x,i)=>pats.slice(i).map(y=>[x,y]));
 let out=[];
 for(let p of lists)for(let q of lists){
  if(!idx.every((_,i)=>p.reduce((s,b)=>s+(b>>i&1),0)===q.reduce((s,b)=>s+(b>>i&1),0)))continue;
  let cnt=new Map(),cols=[];
  for(let sign of [1,-1])for(let b of sign===1?p:q){
   let c=rows.map(r=>r[j]===0?0:(1-sign*r[j])/2);
   idx.forEach((i,k)=>c[i]=b>>k&1);let v=c.reduce((s,x,i)=>s+2**i*x,0);
   cnt.set(v,(cnt.get(v)||0)+1);cols.push({v,j,sign});
  }out.push({cnt,cols});
 }return out
}
function exactDP(rows,p,v,j,sign){
 let N=rows.length,a=rows.map((_,i)=>v>>i&1),z=a.map((x,i)=>x+sign*rows[i][j]),d=rows.map(()=>0),cs=cycles(p),ok=true,out=new Set();
 for(let c of cs){for(let i=0;i<c.length-1;i++)d[c[i+1]]=d[c[i]]+z[c[i+1]]-a[c[i]];if(d[c[0]]!==d[c.at(-1)]+z[c[0]]-a[c.at(-1)])ok=false}
 if(!ok)return out;
 for(let sh=cs.length===2?-2*N:0;sh<=(cs.length===2?2*N:0);sh++){
  let q=d.slice();if(cs.length===2)for(let i of cs[1])q[i]+=sh;
  let levels=[...new Set(q)].sort((a,b)=>a-b);
  if(levels.every(v=>[0,1].every(j=>rows.reduce((s,r,i)=>s+(q[i]===v?r[j]:0),0)===0)))out.add(q.map(x=>levels.indexOf(x)).join(","))
 }return out
}
function buildActions(H,G,M,S){
 let rows=rowsR(H,G,M,S),N=rows.length,A=H+G,B=-G,C=G+M,det=A*C-B*B,adj=[[C,-B],[-B,A]],qs=quarterPerms(rows,det,adj)[0].pass;
 let Q=rows.map((x,i)=>rows.map((y,j)=>det*+(i===j)-2*dot(x,mv(adj,y))));
 let ext=range(0,2**N-1).filter(v=>[0,1].every(j=>rows.reduce((s,r,i)=>s+r[j]*(v>>i&1),0)===0)),extset=new Set(ext);
 let maps=qs.map(p=>{let q=range(0,2**N-1).map(v=>{let w=0;for(let i=0;i<N;i++){let x=0;for(let j=0;j<N;j++)if(v>>j&1)x+=Q[i][p[j]];if(x!==0&&x!==det)return -1;if(x===det)w+=2**i}return w});return {p,q}});
 let byP=new Map(maps.map(x=>[x.p.join(","),x]));
 let gs=invariantGraphs(rows,qs), byMat=new Map();
 for(let rec of gs.values()){let a=byMat.get(rec.mat)||[];a.push(rec.ps.map(p=>byP.get(p.join(","))));byMat.set(rec.mat,a)}
 return {rows,ext,extset,byMat,dp:new Map()}
}
function colConstraints(act,extset,cnt,v){
 let eq=[],fix=[],q=act.q,known=c=>(cnt.get(c)||0)-(c===v?1:0);
 for(let a=0;a<q.length;a++){
  let b=q[a],ae=extset.has(a),be=extset.has(b);
  if(b<0){if(ae)fix.push([a,0]);else if(known(a)!==0)return null;continue}
  if(b<a)continue;
  if(ae&&be)eq.push([a,b]);
  else if(ae)fix.push([a,known(b)]);
  else if(be)fix.push([b,known(a)]);
  else if(known(a)!==known(b))return null;
 }
 return {eq,fix}
}
function feasible(ext,cs){
 let parent=new Map(ext.map(x=>[x,x])),root=x=>{while(parent.get(x)!==x)x=parent.get(x);return x};
 for(let c of cs)for(let [a,b] of c.eq){a=root(a);b=root(b);if(a!==b)parent.set(a,b)}
 let val=new Map();
 for(let c of cs)for(let [a,b] of c.fix){a=root(a);if(b<0||val.has(a)&&val.get(a)!==b)return false;val.set(a,b)}
 return true
}

function degreeD(rows,p,v,delta){
 let N=rows.length,a=rows.map((_,i)=>v>>i&1),z=a.map((x,i)=>x+dot(rows[i],delta)),d=rows.map(()=>0),cs=cycles(p),ok=true,out=new Set();
 for(let c of cs){for(let i=0;i<c.length-1;i++)d[c[i+1]]=d[c[i]]+z[c[i+1]]-a[c[i]];if(d[c[0]]!==d[c.at(-1)]+z[c[0]]-a[c.at(-1)])ok=false}
 if(!ok)return out;
 for(let sh=cs.length===2?-2*N:0;sh<=(cs.length===2?2*N:0);sh++){
  let q=d.slice();if(cs.length===2)for(let i of cs[1])q[i]+=sh;
  let levels=[...new Set(q)].sort((a,b)=>a-b);
  if(levels.every(v=>[0,1].every(j=>rows.reduce((s,r,i)=>s+(q[i]===v?r[j]:0),0)===0)))out.add(q.map(x=>levels.indexOf(x)).join(","))
 }return out
}
function actionGeneral(rows,det,adj){
 let N=rows.length,Q=rows.map((x,i)=>rows.map((y,j)=>det*+(i===j)-2*dot(x,mv(adj,y))));
 let qs=quarterPerms(rows,det,adj)[0].pass,ext=range(0,2**N-1).filter(v=>[0,1].every(j=>rows.reduce((s,r,i)=>s+r[j]*(v>>i&1),0)===0)),extset=new Set(ext);
 let maps=qs.map(p=>{let q=range(0,2**N-1).map(v=>{let w=0;for(let i=0;i<N;i++){let x=0;for(let j=0;j<N;j++)if(v>>j&1)x+=Q[i][p[j]];if(x!==0&&x!==det)return -1;if(x===det)w+=2**i}return w});return {p,q}});
 let byP=new Map(maps.map(x=>[x.p.join(","),x])),gs=invariantGraphs(rows,qs),byMat=new Map();
 for(let rec of gs.values()){let a=byMat.get(rec.mat)||[];a.push(rec.ps.map(p=>byP.get(p.join(","))));byMat.set(rec.mat,a)}
 return {rows,ext,extset,byMat,dp:new Map()}
}
function feasibleSide(ac,mat,cols,quals){
 let cnt=new Map();for(let c of cols)cnt.set(c.v,(cnt.get(c.v)||0)+1);
 let targets=[...new Map(cols.filter(c=>quals[c.j]).map(c=>[c.v,c])).values()];
 if(!targets.length)return true;
 for(let graph of ac.byMat.get(mat)||[]){
  let opts=[];for(let t of targets){
   let os=[];for(let act of graph){
    let cs=colConstraints(act,ac.extset,cnt,t.v);if(!cs||!feasible(ac.ext,[cs]))continue;
    let dk=[act.p.join(","),t.v,t.delta.join(",")].join("|"),d=ac.dp.get(dk);
    if(!d){d=degreeD(ac.rows,act.p,t.v,t.delta);ac.dp.set(dk,d)}
    if(d.size)os.push({cs,d})
   }if(!os.length)break;opts.push(os)
  }
  if(opts.length!==targets.length)continue;opts.sort((a,b)=>a.length-b.length);
  let dfs=(i,cs,d)=>{if(i===opts.length)return true;for(let o of opts[i]){let nd=d?[...d].filter(v=>o.d.has(v)):[...o.d];if(nd.length&&feasible(ac.ext,[...cs,o.cs])&&dfs(i+1,[...cs,o.cs],nd))return true}return false};
  if(dfs(0,[],null))return true
 }return false
}
function orderedLeafCols(rows,j,m){
 let N=rows.length,idx=rows.map((r,i)=>r[j]===0?i:-1).filter(i=>i>=0),sum=idx.reduce((s,i)=>s+rows[i][1-j],0),pats=[];
 for(let b=0;b<2**idx.length;b++)if(idx.reduce((s,i,k)=>s+((b>>k)&1)*rows[i][1-j],0)*2===sum)pats.push(b);
 let k=m/2,lists=k===1?pats.map(x=>[x]):pats.flatMap(x=>pats.map(y=>[x,y]));
 let out=[];
 for(let p of lists)for(let q of lists){
  if(!idx.every((_,i)=>p.reduce((s,b)=>s+(b>>i&1),0)===q.reduce((s,b)=>s+(b>>i&1),0)))continue;
  let cols=[];
  for(let sign of [1,-1])for(let b of sign===1?p:q){
   let c=rows.map(r=>r[j]===0?0:(1-sign*r[j])/2);idx.forEach((i,k)=>c[i]=b>>k&1);
   cols.push({v:c.reduce((s,x,i)=>s+2**i*x,0),j,delta:j===0?[sign,0]:[0,sign]})
  }out.push(cols)
 }return out
}
let acR=new Map(), acL=actionGeneral(lr,16,[[4,0],[0,4]]),crossCache=new Map(),sideCache=new Map(),surv3=[],ct={},tested=0;
for(let x of survivors){
 let {m,n,H,G,M,S,f,k}=x,ak=[H,G,M,S].join(","),ar=acR.get(ak);if(!ar){let rows=rowsR(H,G,M,S),a=H+G,b=-G,c=G+M;ar=actionGeneral(rows,a*c-b*b,[[c,-b],[-b,a]]);acR.set(ak,ar)}
 let ck=[m,n,ak].join(","),cfg=crossCache.get(ck);if(!cfg){
  cfg=[];
  for(let a of orderedLeafCols(ar.rows,0,m))for(let b of orderedLeafCols(ar.rows,1,n)){
   let rc=[...a,...b],lc=ar.rows.map((r,i)=>({v:rc.reduce((s,c,j)=>s+((c.v>>i&1)*2**j),0),j:i<H?0:i<H+G?1:2,delta:r}));
   cfg.push({rc,lc})
  }crossCache.set(ck,cfg)
 }
 let Rq=[f,k],Lq=x.miss.slice(2).map((b,i)=>m===4&&n===4&&b<=1&&x.supp[i+2]==="11000");
 let matR=[x.x,x.y,x.z,x.w].join(","),matL=[x.a,x.b,x.d,x.c].join(",");
 let good=false;
 for(let c of cfg){
  let rk=["r",ak,matR,+f,+k,...c.rc.map(x=>x.v).sort((a,b)=>a-b)].join("|");
  // Include each column's type/delta in key: disjoint projections identify them, but explicit is safest.
  rk=["r",ak,matR,+f,+k,...c.rc.map(x=>[x.v,x.j,x.delta.join(",")].join(":")).sort()].join("|");
  let r=sideCache.get(rk);if(r===undefined){r=feasibleSide(ar,matR,c.rc,Rq);sideCache.set(rk,r);tested++}
  if(!r)continue;
  if(m!==4||n!==4){good=true;break}
  let lk=["l",matL,...Lq.map(Number),...c.lc.map(x=>[x.v,x.j,x.delta.join(",")].join(":")).sort()].join("|");
  let l=sideCache.get(lk);if(l===undefined){l=feasibleSide(acL,matL,c.lc,Lq);sideCache.set(lk,l);tested++}
  if(l){good=true;break}
 }
 if(good)surv3.push(x);
 let key=[m,n,H,G,M,S].join(",");ct[key]=(ct[key]||0)+ +good;
}

if(surv3.length!==872)throw Error("Unexpected paired-column count");
let eq=surv3.filter(x=>x.m===4&&x.n===4);
if(eq.length!==64||eq.some(x=>x.H!==2||x.M!==2||x.S!==0||x.miss.join("")!=="00020"||x.a!==x.c||x.b!==x.d||x.x!==x.w||x.y!==x.z||x.supp[0]!=="00111"||x.supp[1]!=="00111"||!x.f||!x.k))
 throw Error("Unexpected equal-leaf remainder");
const highRemain=[];
for(let x of eq){
 let {m,n,H,G,M,S,f,k}=x,ak=[H,G,M,S].join(","),ar=acR.get(ak),ck=[m,n,ak].join(","),cfg=crossCache.get(ck);
 let matR=[x.x,x.y,x.z,x.w].join(","),matL=[x.a,x.b,x.d,x.c].join(","),good=false;
 for(let c of cfg){
  let rk=["r",ak,matR,+f,+k,...c.rc.map(x=>[x.v,x.j,x.delta.join(",")].join(":")).sort()].join("|");
  let r=sideCache.get(rk);if(r===undefined){r=feasibleSide(ar,matR,c.rc,[f,k]);sideCache.set(rk,r)}
  if(!r)continue;
  let lk=["l",matL,1,1,1,...c.lc.map(x=>[x.v,x.j,x.delta.join(",")].join(":")).sort()].join("|");
  let l=sideCache.get(lk);if(l===undefined){l=feasibleSide(acL,matL,c.lc,[true,true,true]);sideCache.set(lk,l)}
  if(l){good=true;break}
 }
 if(good)highRemain.push(x)
}
if(highRemain.length)throw Error("Unexpected double-four survivor");
let afterMoment=[],afterDelta=[];
for(let x of surv3.filter(x=>x.m!==x.n)){
 let m4=x.m===4,eps=-(m4?x.d:x.b),low=x.miss[m4?2:4]<=1,coeff=m4?x.y:x.z;
 if(low&&coeff!==eps)continue;
 afterMoment.push(x);
 let alpha=m4?x.x:x.w,bt=m4?x.c:x.a,delta=x.G/2+eps*(bt-alpha);
 if(low&&delta!==0)continue;
 afterDelta.push(x);
}
if(afterMoment.length!==280||afterDelta.length!==104)throw Error("Unexpected unequal exterior moment count");
console.log(JSON.stringify({tested,paired:surv3.length,equalBeforeHigh:eq.length,equalAfterHigh:highRemain.length,unequalAfterMoment:afterMoment.length,unequalAfterDelta:afterDelta.length,ct,survivors:afterDelta},null,2));
