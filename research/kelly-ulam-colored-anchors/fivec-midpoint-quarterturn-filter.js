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
console.log(JSON.stringify({L:[...L],tables,before,afterLeaf,afterR,profileCounts,survivors},null,2));
