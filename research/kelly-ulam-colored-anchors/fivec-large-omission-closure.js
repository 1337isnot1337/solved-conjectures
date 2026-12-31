// Exact structural certificate for final unequal 5c. Arbitrary exterior.
// Node: node fivec-large-omission-closure.js
// The previous certificate is read from the same directory.
// No graph-order enumeration, floating-point spectral tests, or exterior size bounds.
function run(raw, previous){
 if(!previous){new Function("console",raw)({log:s=>previous=JSON.parse(s)})}
 let a=previous.survivors.filter(x=>x.miss[x.m===4?2:4]<=1&&(x.m===4?x.H+x.G:x.G+x.M)===4);
 if(a.length!==64)throw Error("64 input tuples expected");
 for(let x of a){
  let m4=x.m===4,eps=-(m4?x.d:x.b),alpha=m4?x.x:x.w,aa=m4?x.a:x.c,A=[[x.a,x.d,-(x.H+x.G)/2,x.G/2],[x.b,x.c,x.G/2,-(x.G+x.M)/2],[-x.m/2,0,x.x,x.z],[0,-x.n/2,x.y,x.w]],T=A.reduce((s,r,i)=>s+r[i],0)-aa-alpha,T2=A.reduce((s,r,i)=>s+r.reduce((z,v,j)=>z+v*A[j][i],0),0)-aa*aa-alpha*alpha-12,C=(T*T-T2)/2,disc=T*T-4*C;
  Object.assign(x,{eps,alpha,aa,T,C,disc});
 }
 function localCertificate(console){

const range=n=>Array.from({length:n},(_,i)=>i);
function* choose(a,k,i=0,b=[]){if(!k){yield b;return}for(let j=i;j<=a.length-k;j++)yield*choose(a,k-1,j+1,[...b,a[j]])}
function* perm(a){if(!a.length){yield [];return}for(let i=0;i<a.length;i++)for(let b of perm(a.filter((_,j)=>i!==j)))yield[a[i],...b]}
const mod=x=>(x%101+101)%101;
function rank4(A,limit=4){A=A.map(r=>r.map(mod));let k=0;for(let j=0;j<A.length&&k<=limit;j++){let p=A.findIndex((r,i)=>i>=k&&r[j]);if(p<0)continue;[A[k],A[p]]=[A[p],A[k]];let u=A[k][j];for(let i=k+1;i<A.length;i++){let v=A[i][j];if(v)for(let l=j;l<A.length;l++)A[i][l]=mod(u*A[i][l]-v*A[k][l])}k++}return k}
function rowsR(H,G,M,S){return [[H,S,1,0],[G,S,-1,1],[M,-S,0,1]].flatMap(([n,s,a,b])=>range(n).map(i=>i<(n+s)/2?[a,b]:[-a,-b]))}
function run(H,G,M,S,j,eps){
 const rows=rowsR(H,G,M,S),n=rows.length+2,N=n+12,
 t=[...rows.map(x=>x[j]),0,0,...Array(12).fill(0)],
 u=[...rows.map(x=>x[1-j]),0,0,...Array(12).fill(0)],
 y=[...Array(n-2).fill(0),1,-1,...Array(12).fill(0)],s=t.map((v,i)=>v+eps*y[i]),
 core=range(n).filter(i=>t[i]),rest=range(n).filter(i=>!t[i]),k=u.reduce((a,x)=>a+x*x,0),D=4*k-4,
 Q1=range(N).map(i=>range(N).map(j=>3*+(i===j)-s[i]*s[j])),
 Q2=range(N).map(i=>range(N).map(j=>D*+(i===j)-D*y[i]*y[j]-2*(k*t[i]*t[j]+2*(t[i]*u[j]+u[i]*t[j])+4*u[i]*u[j]))); 
 let counts={},good=[],P=range(N),cycs=[];
 function valid(c,v){return c.reduce((a,i)=>a+v[i],0)===0&&(c.length%2||c.reduce((a,i,j)=>a+(-1)**j*v[i],0)===0)}
 function test(d,r){
  counts[r]=(counts[r]||0)+1;
  let sym2=true;for(let i=0;i<d&&sym2;i++)for(let j=0;j<i;j++)if(Q2[i][P[j]]!==Q2[j][P[i]]){sym2=false;break}
  if(r===6&&!sym2)return;
  if(!sym2&&r===4&&!cycs.every(c=>valid(c,s)))return;
  if(!sym2&&r===4&&range(n).some(i=>s[i]&&!cycs.some(c=>c.includes(i))))return;
  let A=range(d).map(i=>range(d).map(j=>Q1[i][P[j]]-Q1[j][P[i]])),z=rank4(A);if(z>4)return;
  if(!sym2){if(z===4)return;let B=range(d).map(i=>range(d).map(j=>Q2[i][P[j]]-Q2[j][P[i]]));if(rank4(B,4-z)>4-z)return}
  good.push({P:P.slice(0,d),cycs:cycs.map(c=>c.slice()),r,z,sym2});
 }
 function pair(a,d,r){
  if(!a.length){test(d,r);return}
  let [v,...b]=a;
  if(y[v]){let w=n-2+n-1-v;if(!b.includes(w))return;P[v]=w;P[w]=v;pair(b.filter(i=>i!==w),d,r);P[v]=v;P[w]=w;return}
  pair(b,d,r);
  for(let w of b)if(!y[w]){P[v]=w;P[w]=v;pair(b.filter(i=>i!==w),d,r);P[v]=v;P[w]=w}
  P[v]=d;P[d]=v;pair(b,d+1,r);P[v]=v;P[d]=d;
 }
 function add(c,d,r,a,fn){
  if(c.includes(n-2)!==c.includes(n-1))return;
  if(r===6&&![t,u,y].every(v=>c.reduce((a,i)=>a+v[i],0)===0))return;
  for(let b of perm(c.slice(1))){let z=[c[0],...b];if(r===6&&![t,u,y].every(v=>valid(z,v)))continue;
   z.forEach((v,i)=>P[v]=z[(i+1)%z.length]);cycs.push(z);fn(a,d,r);cycs.pop();z.forEach(v=>P[v]=v)}
 }
 function extras(a,d,r,left,lo){
  // At rank six, saturation requires every signed coordinate in the moving cycles.
  if(left===0){if(r===6){if(!a.length)test(d,r)}else pair(a,d,r);return}
  for(let L of [3,4,5,6]){let rk=L-(L%2?1:2);if(rk>left)continue;
   // Require increasing smallest signed site for the extra cycles.
   for(let l=1;l<=Math.min(a.length,L);l++)for(let b of choose(a,l)){
    if(b[0]<=lo)continue;let c=[...b,...range(L-l).map(i=>d+i)];
    add(c,d+L-l,r,a.filter(i=>!b.includes(i)),(aa,dd,rr)=>extras(aa,dd,rr,left-rk,b[0]))
   }
  }
 }
 for(let r of [2,4,6])for(let L=4;L<=8;L++){
  let rk=L-(L%2?1:2);if(rk>r)continue;
  for(let l=0;l<=Math.min(rest.length,L-4);l++)for(let b of choose(rest,l)){
    let c=[...core,...b,...range(L-4-l).map(i=>n+i)];
    add(c,n+L-4-l,r,rest.filter(i=>!b.includes(i)),(aa,dd,rr)=>extras(aa,dd,rr,r-rk,-1))
  }
 }
 return {H,G,M,S,j,eps,counts,good}
}
let out=[];for(let [H,G,M,S,j] of [[2,2,2,0,0],[2,2,2,2,0],[2,2,2,0,1],[2,2,2,2,1],[2,2,4,0,0],[4,2,2,0,1]])for(let eps of [-1,1]){let o=run(H,G,M,S,j,eps);out.push(o);console.log(JSON.stringify({H,G,M,S,j,eps,counts:o.counts,good:o.good.length,by:o.good.reduce((a,x)=>(a[[x.r,x.z,x.sym2]]=(a[[x.r,x.z,x.sym2]]||0)+1,a),{})}))}
return out

 }
 function squareFilter(a,local){
const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0),mv=(A,v)=>A.map(r=>dot(r,v)),range=n=>Array.from({length:n},(_,i)=>i),rowsR=(H,G,M,S)=>[[H,S,1,0],[G,S,-1,1],[M,-S,0,1]].flatMap(([n,s,a,b])=>range(n).map(i=>i<(n+s)/2?[a,b]:[-a,-b]));
function act(x,mot){
 const {H,G,M,S,eps}=x,j=x.m===4?0:1,rows=rowsR(H,G,M,S),n=rows.length+2,d=mot.P.length,P=mot.P,t=range(d).map(i=>rows[i]?.[j]||0),u=range(d).map(i=>rows[i]?.[1-j]||0),y=range(d).map(i=>i===n-2?1:i===n-1?-1:0),s=t.map((v,i)=>v+eps*y[i]),k=dot(u,u),D=4*k-4;
 let w1=y.map((v,i)=>2*v-eps*t[i]),w2=u.map((v,i)=>3*v+s[i]),W=[w1,w2];
 let Mat=j===0?[[x.c,x.G/2,-(x.G+x.M)/2],[0,x.x,x.z],[-1,x.y,x.w]]:[[x.a,x.G/2,-(x.H+x.G)/2],[0,x.w,x.y],[-1,x.z,x.x]];
 let AW=[[2,-eps,0],[eps,1,3]].map(v=>{let z=mv(Mat,v);return y.map((v,i)=>z[0]*v+z[1]*t[i]+z[2]*u[i])});
 let Q1=range(d).map(i=>range(d).map(j=>3*+(i===j)-s[i]*s[j])),Q2=range(d).map(i=>range(d).map(j=>D*+(i===j)-D*y[i]*y[j]-2*(k*t[i]*t[j]+2*(t[i]*u[j]+u[i]*t[j])+4*u[i]*u[j])));
 if(AW.some(w=>dot(w,s)!==0))throw Error("W invariance");
 for(let Q of [Q1,Q2]){
  let B=range(d).map(i=>range(d).map(j=>Q[i][P[j]])),K=B.map((r,i)=>r.map((v,j)=>v-B[j][i])),Z=W.map(w=>mv(K,mv(K,w))),gram=W.map(w=>W.map(v=>dot(w,v))),det=gram[0][0]*gram[1][1]-gram[0][1]**2;
  for(let z of Z){let v=dot(w1,z),u=dot(w2,z),c1=v*gram[1][1]-u*gram[0][1],c2=u*gram[0][0]-v*gram[0][1];if(z.some((v,i)=>det*v!==c1*w1[i]+c2*w2[i]))return false}
  if(dot(AW[0],Z[1])!==dot(W[0],mv(K,mv(K,AW[1]))))return false;
  if(dot(AW[0],mv(B,W[1]))!==dot(W[0],mv(B,AW[1])))return false;
 }
 return true
}
return a.map(x=>{let o=local.find(o=>['H','G','M','S','eps'].every(k=>o[k]===x[k])&&o.j===(x.m===4?0:1));let good=o.good.filter(m=>act(x,m));return {x,good}})
 }
 function crossFilter(out,f){
const colMove=(p,v)=>p.reduce((u,i,j)=>u+((v>>j&1)<<i),0);
function dc(ext,nold,nnew,p,N){
 let res=[],vars=new Set(ext);
 for(let v=0;v<2**N;v++){let u=colMove(p,v),a=vars.has(v),b=vars.has(u),delta=(nnew.get(u)||0)-(nold.get(v)||0);
 if(!a&&!b&&delta!==0)return null;
 if(a||b)res.push([a?v:-1,b?u:-1,delta]);
 }return res
}
function feasible(ext,eq){
 let adj=new Map([-1,...ext].map(x=>[x,[]]));for(let [a,b,d] of eq){adj.get(a).push([b,-d]);adj.get(b).push([a,d])}
 let dist=new Map();for(let v of adj.keys()){if(dist.has(v))continue;let stack=[v];dist.set(v,0);while(stack.length){let a=stack.pop();for(let [b,d] of adj.get(a)){let w=dist.get(a)+d;if(!dist.has(b)){dist.set(b,w);stack.push(b)}else if(dist.get(b)!==w)return false}}}
 let seen=new Set([-1]),stack=[-1];while(stack.length){let a=stack.pop();if(a!==-1&&dist.get(a)<0)return false;for(let [b] of adj.get(a))if(!seen.has(b)){seen.add(b);stack.push(b)}}return true
}
const cnt=cols=>{let a=new Map();for(let c of cols)a.set(c,(a.get(c)||0)+1);return a};
let results=[];
for(let {x,good} of out){
 let rows=f.rowsR(x.H,x.G,x.M,x.S),N=rows.length,j=x.m===4?0:1,ext=Array.from({length:2**N},(_,i)=>i).filter(v=>[0,1].every(k=>rows.reduce((a,r,i)=>a+r[k]*(v>>i&1),0)===0)),ps=[...new Map(good.map(m=>[m.P.slice(0,N).join(","),m.P.slice(0,N)])).values()],g=0,total=0;
 if(ps.length)for(let a of f.orderedLeafCols(rows,0,x.m))for(let b of f.orderedLeafCols(rows,1,x.n)){
  let cols=[...a,...b],targets=cols.map((c,i)=>c.j===j?i:-1).filter(i=>i>=0),opts=[];
  for(let v of targets){let old=cnt(cols.filter((_,i)=>i!==v).map(c=>c.v)),nw=cnt(cols.filter((_,i)=>i!==v).map(c=>c.v+(c.j===j?rows.reduce((s,r,i)=>s+(r[j]*c.delta[j])*2**i,0):0))),os=[];
   for(let p of ps){let eq=dc(ext,old,nw,p,N);if(eq&&feasible(ext,eq))os.push(eq)}if(!os.length)break;opts.push(os)}
  if(opts.length!==targets.length)continue;
  total++;
  let dfs=(i,eq)=>i===opts.length||opts[i].some(c=>feasible(ext,[...eq,...c])&&dfs(i+1,[...eq,...c]));if(dfs(0,[]))g++;
 }results.push({x,g,total})
}return results
 }
 function combinedFilter(out,f){
const colMove=(p,v)=>p.reduce((u,i,j)=>u+((v>>j&1)<<i),0);
function dc(ext,nold,nnew,p,N){
 let res=[],vars=new Set(ext);
 for(let v=0;v<2**N;v++){let u=colMove(p,v),a=vars.has(v),b=vars.has(u),delta=(nnew.get(u)||0)-(nold.get(v)||0);
 if(!a&&!b&&delta!==0)return null;
 if(a||b)res.push([a?v:-1,b?u:-1,delta]);
 }return res
}
function feasible(ext,eq){
 let adj=new Map([-1,...ext].map(x=>[x,[]]));for(let [a,b,d] of eq){adj.get(a).push([b,-d]);adj.get(b).push([a,d])}
 let dist=new Map();for(let v of adj.keys()){if(dist.has(v))continue;let stack=[v];dist.set(v,0);while(stack.length){let a=stack.pop();for(let [b,d] of adj.get(a)){let w=dist.get(a)+d;if(!dist.has(b)){dist.set(b,w);stack.push(b)}else if(dist.get(b)!==w)return false}}}
 let seen=new Set([-1]),stack=[-1];while(stack.length){let a=stack.pop();if(a!==-1&&dist.get(a)<0)return false;for(let [b] of adj.get(a))if(!seen.has(b)){seen.add(b);stack.push(b)}}return true
}
const cnt=cols=>{let a=new Map();for(let c of cols)a.set(c,(a.get(c)||0)+1);return a};

let results=[];
for(let {x,good} of out){
 let rows=f.rowsR(x.H,x.G,x.M,x.S),N=rows.length,j=x.m===4?0:1,ext=Array.from({length:2**N},(_,i)=>i).filter(v=>[0,1].every(k=>rows.reduce((a,r,i)=>a+r[k]*(v>>i&1),0)===0)),ps=[...new Map(good.map(m=>[m.P.slice(0,N).join(","),m.P.slice(0,N)])).values()],g=0,total=0,mats=[x.x,x.y,x.z,x.w].join(",");
 if(!ps.length){results.push({x,g,total});continue}
 let A=x.H+x.G,B=-x.G,C=x.G+x.M,qs=f.quarterPerms(rows,A*C-B*B,[[C,-B],[-B,A]])[0].pass;
 let gs=f.invariantGraphs(rows,[...ps,...qs]),pkeys=new Set(ps.map(p=>p.join(","))),qkeys=new Set(qs.map(p=>p.join(",")));
 for(let rec of gs.values()){
  if(rec.mat!==mats)continue;let px=rec.ps.filter(p=>pkeys.has(p.join(","))),py=rec.ps.filter(p=>qkeys.has(p.join(",")));if(!px.length||!py.length)continue;
  for(let a of f.orderedLeafCols(rows,0,x.m))for(let b of f.orderedLeafCols(rows,1,x.n)){
   let cols=[...a,...b],opts=[];
   for(let v=0;v<cols.length;v++){let large=cols[v].j===j,old=cnt(cols.filter((_,i)=>i!==v).map(c=>c.v)),nw=cnt(cols.filter((_,i)=>i!==v).map(c=>c.v+((!large||c.j===j)?rows.reduce((s,r,i)=>s+(r[c.j]*c.delta[c.j])*2**i,0):0))),os=[];
    for(let p of large?px:py){let eq=dc(ext,old,nw,p,N);if(!eq||!feasible(ext,eq))continue;let d=f.degreeD(rows,p,cols[v].v,cols[v].delta);if(d.size)os.push({eq,d})}if(!os.length)break;opts.push(os)}
   if(opts.length!==cols.length)continue;total++;
   opts.sort((a,b)=>a.length-b.length);
   let dfs=(i,eq,d)=>i===opts.length||opts[i].some(c=>{let nd=d?[...d].filter(v=>c.d.has(v)):[...c.d];return nd.length&&feasible(ext,[...eq,...c.eq])&&dfs(i+1,[...eq,...c.eq],nd)});if(dfs(0,[],null))g++;
  }
 }results.push({x,g,total})
}return results
 }
 let local=localCertificate({log:()=>{}}),sq=squareFilter(a,local);
 if(sq.filter(o=>o.good.length).length!==48)throw Error("skew-square count");
 const pre=raw.slice(0,raw.indexOf("let lr=")),olc=raw.slice(raw.indexOf("function degreeD"),raw.indexOf("let acR="));
 const f=new Function(pre+olc+"return {rowsR,orderedLeafCols,invariantGraphs,degreeD,quarterPerms};")();
 let cache=new Map();
 for(let rec of sq){
  let x=rec.x,rows=f.rowsR(x.H,x.G,x.M,x.S),key=[x.H,x.G,x.M,x.S],mat=[x.x,x.y,x.z,x.w].join(",");
  rec.good=rec.good.filter(m=>{
    if(m.P.slice(0,rows.length).some(v=>v>=rows.length)||m.cycs[0].length!==rows.length||m.cycs[0].some(v=>v>=rows.length))throw Error("not exact R cycle");
    let p=m.P.slice(0,rows.length),k=[key,p].join("|"),gs=cache.get(k);if(!gs){gs=f.invariantGraphs(rows,[p]);cache.set(k,gs)}return [...gs.values()].some(g=>g.mat===mat)
  })
 }
 if(sq.filter(o=>o.good.length).length!==32)throw Error("R adjacency count");
 let cross=crossFilter(sq,f);
 if(cross.filter(o=>o.g).length!==16||cross.some(o=>o.g&&o.x.disc!==13))throw Error("R column count");
 let combined=combinedFilter(sq,f);
 if(combined.some(o=>o.g))throw Error("Unexpected final survivor");
 return {input:a.length,afterSquare:48,afterRGraph:32,afterLargeColumns:16,afterBothColumnsAndDegree:0,finalNonemptyIndividualOptions:combined.reduce((n,o)=>n+o.total,0),profiles:combined.map(({x,g,total})=>({m:x.m,n:x.n,H:x.H,G:x.G,M:x.M,S:x.S,T:x.T,C:x.C,g,total}))};
}
if(typeof module!=="undefined")module.exports=run;
if(typeof require!=="undefined"&&require.main===module){
 const fs=require("node:fs"),path=require("node:path");
 console.log(JSON.stringify(run(fs.readFileSync(path.join(__dirname,"fivec-paired-column-count-filter.js"),"utf8")),null,2));
}
