// Reproduce the 6h decoupled active-core and mixed-card count reduction.
// All arbitrary exterior multiplicities are unbounded; integer potentials only.
function coreCatalogue(){
const rows0=[[0,0,0,1],[0,1,-1,0],[0,1,0,1],[0,1,1,0],[1,0,0,0],[1,0,1,0]],dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0),B=[[0,1,0,-1],[1,0,0,0],[0,0,0,1],[-1,0,1,0]],mv=(A,b)=>A.map(r=>dot(r,b));
let all=[],catalogue={};
for(let m of [1,2]){
 let sz=[2,m,2,m,2,2],sg=[],signs=0,profiles=0,stat={};
 function signRec(i){
  if(i<6){for(let p=0;p<=sz[i];p++){sg[i]=p;signRec(i+1)}return}
  let balance=Array(4).fill(0);for(let i=0;i<6;i++)for(let j=0;j<4;j++)balance[j]+=(2*sg[i]-sz[i])*rows0[i][j];if(balance.some(Boolean))return;
  // normalize global sign reversal (both yield identical D).
  let key=sg.join(""),opp=sg.map((v,i)=>sz[i]-v).join("");if(key>opp)return;signs++;
  let rows=rows0.flatMap((r,i)=>Array.from({length:sz[i]},(_,j)=>r.map(x=>j<sg[i]?x:-x))),N=rows.length;
  let X=rows.map(([f,h,k,g])=>[f,g,2*h-g,2*k-f]),D=rows.map(r=>rows.map(s=>dot(r,mv(B,s))));
  let opts=[];
  for(let i=0;i<N;i++){
   let zeros=[];for(let j=0;j<N;j++)if(j!==i&&D[i][j]===0)zeros.push(j);let base=[0,0,0,0];for(let j=0;j<N;j++)if(D[i][j])for(let k=0;k<4;k++)base[k]+=X[j][k];
   let o=[];for(let z=0;z<1<<zeros.length;z++){
    let sum=base.slice(),bits=Array(N).fill(null);bits[i]=0;
    for(let q=0;q<zeros.length;q++){let j=zeros[q],v=z>>q&1;bits[j]=v;for(let k=0;k<4;k++)sum[k]+=2*v*X[j][k]}
    let F=[];let ok=true;for(let k=0;k<4;k++){if(!X[i][k]){if(sum[k])ok=false;F[k]=null}else{if(sum[k]%X[i][k])ok=false;F[k]=sum[k]/X[i][k]}}
    if(ok)o.push({bits,F})
   }opts.push(o)
  }
  let A=Array.from({length:N},(_,i)=>Array.from({length:N},(_,j)=>i===j?0:D[i][j]?(1-D[i][j])/2:null)),done=Array(N).fill(false);
  function allowed(i,o,P){return o.F.every((v,k)=>v===null||P[k]===null||v===P[k])&&o.bits.every((v,j)=>v===null||A[i][j]===null||A[i][j]===v)}
  function rec(k,P){
   if(k===N){profiles++;let pk=P.join(",");stat[pk]=(stat[pk]||0)+1;all.push({m,sg:sg.slice(),rows,X,D,A:A.map(r=>r.slice()),P});return}
   let i=-1,L=null;for(let j=0;j<N;j++)if(!done[j]){let O=opts[j].filter(o=>allowed(j,o,P));if(!O.length)return;if(i<0||O.length<L.length){i=j;L=O}}
   done[i]=true;
   for(let o of L){let changes=[];for(let j=0;j<N;j++)if(A[i][j]===null&&o.bits[j]!==null){A[i][j]=A[j][i]=o.bits[j];changes.push(j)}
    rec(k+1,P.map((v,k)=>v===null?o.F[k]:v));for(let j of changes)A[i][j]=A[j][i]=null;
   }done[i]=false
  }
  rec(0,[null,null,null,null])
 }signRec(0);catalogue[m]={signs,profiles,params:Object.keys(stat).length,stat}
}
return {all,catalogue};
}
function mixedFilter(INPUT){
const perms=a=>!a.length?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p])),s=[1,1,-1,-1],sites=[0,1,2,3,4,5,6,7],f=s.concat([0,0,0,0]),g=[0,0,0,0].concat(s);
const dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0),mv=(A,b)=>A.map(r=>dot(r,b)),bits=m=>sites.map(i=>m>>i&1),enc=x=>x.reduce((z,v,i)=>z+(v<<i),0),eq=(a,b)=>String(a)===String(b);
const Q=sites.map(i=>sites.map(j=>2*Number(i===j)-f[i]*f[j]-g[i]*g[j]));
function cycles(p){let seen=new Set(),l=[];for(let i of sites)if(!seen.has(i)){let j=i,n=0;do{seen.add(j);n++;j=p[j]}while(j!==i);l.push(n)}return l.sort().join()}
const good=Array.from({length:256},(_,i)=>i).filter(m=>mv(Q,bits(m)).every(x=>x===0||x===2)),active=good.map((m,i)=>i).filter(i=>!eq(mv(Q,bits(good[i])),bits(good[i]).map(x=>2*x)));
const actions=perms(sites).filter(p=>cycles(p)==="4,4"&&sites.every(i=>f[p[p[i]]]===-f[i]&&g[p[p[i]]]===-g[i])&&sites.every(i=>sites.every(j=>Q[i][p[j]]===Q[j][p[i]]))).map(p=>{let map=good.map(m=>{let x=bits(m),y=Array(8);p.forEach((j,i)=>y[j]=x[i]);let z=mv(Q,y);if(!z.every(x=>x===0||x===2))throw Error("nonbinary");return good.indexOf(enc(z.map(x=>x/2)))});if(!map.every((j,i)=>map[j]===i))throw Error("not involution");return {p,map,separate:p.every((j,i)=>(j<4)===(i<4))}});
function feasible(n,edges,fixed){
 const p=Array.from({length:n+1},(_,i)=>i),w=Array(n+1).fill(0);
 function find(x){if(p[x]!==x){let q=p[x];p[x]=find(q);w[x]+=w[q]}return p[x]}
 function join(i,j,d){let a=find(i),b=find(j),z=d-w[i]+w[j];if(a===b)return z===0;p[a]=b;w[a]=z;return true}
 for(let [i,j,d] of edges)if(!join(i,j,d))return false;for(let [i,k] of fixed)if(!join(i,n,k))return false;
 let a=find(n),z=w[n];for(let i=0;i<n;i++)if(find(i)===a&&w[i]-z<0)return false;return true
}
function test(x){
 let order=[];for(let k of [0,3])for(let sg of [1,-1])x.rows.forEach((r,i)=>{if(r[k]===sg)order.push(i)});
 let outside=x.rows.map((_,i)=>i).filter(i=>!order.includes(i)),H=order.map(i=>order.map(j=>x.A[i][j])),Hp=order.map(i=>order.map(j=>x.A[i][j]+x.D[i][j])),cs=outside.map(i=>order.map(j=>x.A[i][j])),ids=cs.map(c=>good.indexOf(enc(c)));if(order.length!==8||ids.some(i=>!active.includes(i)))throw Error("active profile");
 let [a,b,c,d]=x.P.map(v=>v/2),n=2*x.m+1,scalar=(a+c===b+d&&a*c===b*d);
 let allowed=actions.filter(({p,separate})=>(!scalar||separate)&&H.every((r,i)=>r.every((z,j)=>Hp[p[i]][p[j]]===z)));
 let fixed=active.map(i=>[i,ids.filter(j=>j===i).length]),choices=ids.map(c=>allowed.map(({p,map})=>{
  let z=bits(good[c]),q=mv(Q,z).map(x=>x/2);return {ce:map.map((j,i)=>i<j?[i,j,Number(i===c)-Number(j===c)]:null).filter(Boolean),de:p.map((j,i)=>[j,i,q[j]-z[i]])}
 }));
 let cases=Array.from({length:4},(_,m)=>[0,4].flatMap((j,i)=>[[j,j+2+(m>>i&1),0],[j+1,j+3-(m>>i&1),0]]));
 function dfs(i,e,d,degree){if(i===choices.length)return true;for(let o of choices[i]){let E=e.concat(o.ce),D=d.concat(o.de);if(feasible(good.length,E,fixed)&&(!degree||feasible(8,D,[]))&&dfs(i+1,E,D,degree))return true}return false}
 return {scalar,local:!!allowed.length,count:dfs(0,[],[],false),degree:cases.some(d=>dfs(0,[],d,true))}
}
let stats={},surv=[];for(let x of INPUT){let z=test(x),k=x.m+":"+z.scalar;stats[k]??=[0,0,0,0];[true,z.local,z.count,z.degree].forEach((b,i)=>{if(b)stats[k][i]++});if(z.degree)surv.push(x)}
return {actions:actions.length,sep:actions.filter(a=>a.separate).length,stats,surv};
}
const built=coreCatalogue(),filter=mixedFilter(built.all);
const assert=(x,m)=>{if(!x)throw Error(m)};
assert(built.catalogue[1].signs===2&&built.catalogue[1].profiles===144&&built.catalogue[2].signs===3&&built.catalogue[2].profiles===576,"core catalogue");
assert(filter.actions===32&&filter.sep===16,"permutation list");
assert(JSON.stringify(filter.stats["1:false"])==="[80,0,0,0]"&&JSON.stringify(filter.stats["1:true"])==="[64,0,0,0]"&&JSON.stringify(filter.stats["2:true"])==="[240,32,0,0]"&&JSON.stringify(filter.stats["2:false"])==="[336,40,8,8]","mixed filter");
assert(filter.surv.every(x=>String(x.sg)==="1,1,1,1,1,1"),"balanced survivors");
// Compare every survivor to two canonical full signed-core block pairs.
const perms=a=>!a.length?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p]));
const maps=perms([0,1,2,3,4,5]).flatMap(p=>Array.from({length:64},(_,m)=>p.flatMap((j,i)=>[2*j+(m>>i&1),2*j+1-(m>>i&1)])));
function witness(p,q){for(let P of maps)for(let c of [0,1])for(let sw of [0,1]){
 let d=(c===sw)?1:-1;
 if(!p.D.every((r,i)=>r.every((v,j)=>d*v===q.D[P[i]][P[j]])))continue;
 if(p.A.every((r,i)=>r.every((v,j)=>i===j||(c?1-(v+sw*p.D[i][j]):v+sw*p.D[i][j])===q.A[P[i]][P[j]])))return {P,c,sw}
 }return null}
const canonical=[],equiv=[];for(let p of filter.surv){let w=null;for(let i=0;i<canonical.length;i++){let v=witness(canonical[i],p);if(v){w={i,...v};break}}
 if(!w){w={i:canonical.length,P:Array.from({length:12},(_,i)=>i),c:0,sw:0};canonical.push(p)}equiv.push(w)}
assert(canonical.length===2,"two canonical signed cores");
assert(canonical.every(x=>String(x.P)==="2,-2,2,-2"&&x.m===2),"canonical invisible quadratics");

function joint(INPUT){
const ids=[0,1,2,3,4,5,6,7],s=[1,1,-1,-1],f=s.concat([0,0,0,0]),g=[0,0,0,0].concat(s),perms=a=>!a.length?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[v,...p])),dot=(a,b)=>a.reduce((z,x,i)=>z+x*b[i],0),mv=(A,b)=>A.map(r=>dot(r,b)),bits=(m,n=8)=>Array.from({length:n},(_,i)=>m>>i&1),enc=x=>x.reduce((z,v,i)=>z+(v<<i),0),eq=(a,b)=>String(a)===String(b);
function cycles(p){let seen=new Set(),l=[];for(let i of ids)if(!seen.has(i)){let j=i,n=0;do{seen.add(j);n++;j=p[j]}while(j!==i);l.push(n)}return l.sort().join()}
const ps=perms(ids).filter(p=>cycles(p)==="4,4");
function solveCounts(n,edges,fixed){
 const p=Array.from({length:n+1},(_,i)=>i),w=Array(n+1).fill(0);
 function find(x){if(p[x]!==x){let q=p[x];p[x]=find(q);w[x]+=w[q]}return p[x]}
 function join(i,j,d){let a=find(i),b=find(j),z=d-w[i]+w[j];if(a===b)return z===0;p[a]=b;w[a]=z;return true}
 for(let [i,j,d] of edges)if(!join(i,j,d))return null;for(let [i,k] of fixed)if(!join(i,n,k))return null;
 let a=find(n),z=w[n],res=Array.from({length:n},(_,i)=>find(i)===a?w[i]-z:null);return res.some(x=>x!==null&&x<0)?null:res
}
function getData(x,dir,local){
 let order,g1,h1,Q;
 if(dir===0){order=[];for(let k of [0,3])for(let sg of [1,-1])x.rows.forEach((r,i)=>{if(r[k]===sg)order.push(i)});g1=f;h1=g;Q=ids.map(i=>ids.map(j=>2*Number(i===j)-f[i]*f[j]-g[i]*g[j]))}
 else{let R=x.X.map(r=>[r[dir===1?1:0],r[dir===1?2:3]]);order=R.map((r,i)=>i).filter(i=>R[i].some(Boolean));g1=order.map(i=>R[i][0]);h1=order.map(i=>R[i][1]);if(order.length!==8||dot(g1,g1)!==4||dot(h1,h1)!==20||dot(g1,h1))throw Error('target norm');Q=ids.map(i=>ids.map(j=>10*Number(i===j)-5*g1[i]*g1[j]-h1[i]*h1[j]))}
 let scale=dir===0?2:10,source=x.rows.map((_,i)=>i).filter(i=>!order.includes(i)),H=order.map(i=>order.map(j=>x.A[i][j])),Hp=order.map(i=>order.map(j=>x.A[i][j]+x.D[i][j]));
 let acts=ps.filter(p=>ids.every(i=>g1[p[p[i]]]===-g1[i]&&h1[p[p[i]]]===-h1[i])&&ids.every(i=>ids.every(j=>Q[i][p[j]]===Q[j][p[i]]))&&H.every((r,i)=>r.every((z,j)=>Hp[p[i]][p[j]]===z)));
 let good=Array.from({length:256},(_,i)=>i).filter(m=>mv(Q,bits(m)).every(x=>x===0||x===scale)),active=good.map((m,i)=>i).filter(i=>!eq(mv(Q,bits(good[i])),bits(good[i]).map(x=>scale*x)));
 let cs=source.map(i=>order.map(j=>x.A[i][j])),colIds=cs.map(c=>good.indexOf(enc(c)));if(colIds.some(i=>!active.includes(i))||new Set(colIds).size!==4)throw Error("distinct active columns");
 let maps=acts.map(p=>{let map=good.map(m=>{let u=bits(m),v=Array(8);p.forEach((j,i)=>v[j]=u[i]);let z=mv(Q,v);if(!z.every(x=>x===0||x===scale))throw Error("nonbinary");return good.indexOf(enc(z.map(v=>v/scale)))});if(!map.every((j,i)=>map[j]===i))throw Error("not inv");return {p,map}});
 return {dir,order,source,Q,scale,good,active,cs,colIds,maps}
}
function opts(x,d,neutral){
 let {order,source,good,active,colIds,maps}=d,N=x.rows.length,HS=source.map(i=>source.map(j=>x.A[i][j])),targets=new Map();
 for(let v of neutral){let b=good.indexOf(enc(order.map(i=>v>>i&1)));if(b<0||active.includes(b))throw Error("bad neutral");if(!targets.has(b))targets.set(b,[]);targets.get(b).push(v)}
 let fixed=active.map(i=>[i,colIds.filter(j=>j===i).length]).concat(good.map((_,i)=>i).filter(i=>!active.includes(i)&&!targets.has(i)).map(i=>[i,0]));
 function local(v,mp){
  let sites=[0,1,2,3].filter(i=>i!==v),ret=sites.filter(i=>active.includes(mp[colIds[i]])),mov=sites.filter(i=>!active.includes(mp[colIds[i]])),out=[];
  for(let p of perms(ret)){let f=Array(4);ret.forEach((i,j)=>f[i]=p[j]);
   if(ret.some(i=>f[f[i]]!==i||colIds[f[i]]!==mp[colIds[i]]))continue;
   if(ret.some(i=>ret.some(j=>HS[i][j]!==HS[f[i]][f[j]])))continue;
   let cand=mov.map(i=>(targets.get(mp[colIds[i]])||[]).filter(z=>ret.every(j=>(z>>source[f[j]]&1)===HS[i][j])));
   function dfs(k,ls){if(k===mov.length){out.push(mov.map((i,h)=>[mp[colIds[i]],ls[h]]));return}for(let z of cand[k])if(ls.every((w,j)=>(z>>source[mov[j]]&1)===(w>>source[mov[k]]&1)))dfs(k+1,ls.concat(z))}
   dfs(0,[])
  }return out
 }
 let choices=colIds.map((c,v)=>maps.flatMap(({p,map})=>{let E=map.map((j,i)=>i<j?[i,j,Number(i===c)-Number(j===c)]:null).filter(Boolean);return local(v,map).map(A=>({E,A}))}));
 let out=new Map();
 function dfs(i,e,a){if(i===choices.length){let counts=solveCounts(good.length,e,fixed),cell=[...a].sort((a,b)=>a[0]-b[0]);if(!counts)throw Error("counts");out.set(JSON.stringify([counts,cell]),{counts,cell});return}
  for(let o of choices[i]){let E=e.concat(o.E);if(o.A.some(([i,j])=>a.has(i)&&a.get(i)!==j)||!solveCounts(good.length,E,fixed))continue;dfs(i+1,E,new Map([...a,...o.A]))}}
 dfs(0,[],new Map());return [...out.values()]
}
function compatible(ds,ws){
 let patterns=new Set(ws.flatMap(w=>w.cell.map(([i,m])=>m)));
 for(let k=0;k<ds.length;k++){let d=ds[k],w=ws[k];let cnt=Array(d.good.length).fill(0);for(let m of patterns){let j=d.good.indexOf(enc(d.order.map(i=>m>>i&1)));if(j<0)throw Error("bad pattern");cnt[j]++}if(cnt.some((z,i)=>w.counts[i]!==null&&z>w.counts[i]))return false}
 return true
}
let result=[];
for(let i=0;i<INPUT.length;i++){let x=INPUT[i],N=x.rows.length,neutral=Array.from({length:1<<N},(_,i)=>i).filter(m=>x.X[0].every((_,k)=>x.X.reduce((z,r,i)=>z+r[k]*(m>>i&1),0)===0)),
 ds=[0,1,2].map(k=>getData(x,k)),os=ds.map(d=>opts(x,d,neutral));let n=0,ex=null,all=[];for(let a of os[0])for(let b of os[1])for(let c of os[2])if(compatible(ds,[a,b,c])){n++;ex??=[a,b,c];all.push([a,b,c])}
 result.push({neutral:neutral.length,actions:ds.map(x=>x.maps.length),opts:os.map(x=>x.length),n,ex,all,ds,neutralMasks:neutral})
}return result;
}
function complete(INPUT,RR){
function enc(a){return a.reduce((s,v,i)=>s+(v<<i),0)}
function iso(A,B){let N=A.length,ca=A.map(r=>r.reduce((s,v)=>s+v,0)),cb=B.map(r=>r.reduce((s,v)=>s+v,0));
 for(let k=0;k<N;k++){let f=(A,c)=>A.map((r,i)=>c[i]+":"+r.map((v,j)=>v?c[j]:null).filter(v=>v!==null).sort().join(",")),a=f(A,ca),b=f(B,cb),V=[...new Set([...a,...b])].sort();ca=a.map(x=>V.indexOf(x));cb=b.map(x=>V.indexOf(x))}
 let P=Array(N).fill(-1),used=new Set(),out=[];
 function rec(i){if(i===N){out.push(P.slice());return}let k=P.findIndex(x=>x<0);for(let j=0;j<N;j++)if(!used.has(j)&&ca[k]===cb[j]&&P.every((l,h)=>l<0||A[k][h]===B[j][l])){P[k]=j;used.add(j);rec(i+1);used.delete(j);P[k]=-1}}
 rec(0);return out
}
let summary=[];
for(let t=0;t<RR.length;t++){let r=RR[t],x=INPUT[t],stat=[];
 for(let w of r.all){
  let forced=[...new Set(w.flatMap(q=>q.cell.map(([i,m])=>m)))].sort((a,b)=>a-b),allowed=r.neutralMasks.filter(m=>r.ds.every((d,i)=>w[i].counts[d.good.indexOf(enc(d.order.map(j=>m>>j&1)))]!==0));
  let free=allowed.filter(m=>!forced.includes(m)),paired=m=>[0,2,4,6,8,10].every(j=>(m>>j&1)===(m>>(j+1)&1));
  if(forced.length!==3||free.length!==64||!free.every(paired))throw Error("collar alphabet");
  let A=Array.from({length:15},()=>Array(15).fill(0));for(let i=0;i<12;i++)for(let j=0;j<12;j++)A[i][j]=x.A[i][j];forced.forEach((m,k)=>{for(let i=0;i<12;i++)A[i][12+k]=A[12+k][i]=m>>i&1});
  let actions=[],edges=new Map();
  for(let k=0;k<3;k++){let d=r.ds[k],z=w[k],cells=new Map(z.cell);for(let v=0;v<4;v++){
   let c=d.colIds[v],valid=[];
   for(let {p,map} of d.maps){
    if(z.counts.some((n,i)=>n!==null&&z.counts[map[i]]!==null&&n-Number(i===c)!==z.counts[map[i]]-Number(map[i]===c)))continue;
    let dest=[],ok=true;
    for(let i=0;i<4;i++)if(i!==v){let b=map[d.colIds[i]];if(d.active.includes(b)){let j=d.colIds.indexOf(b);if(j<0||j===v){ok=false;break}dest[i]=d.source[j]}
     else{if(!cells.has(b)){ok=false;break}let h=forced.indexOf(cells.get(b));if(h<0)throw Error("missing mate");dest[i]=12+h}}
    if(ok)valid.push({p,dest});
   }
   if(valid.length!==1)throw Error("nonunique actual choice "+valid.length);
   let {p,dest}=valid[0];if(dest.filter(j=>j!==undefined).some(j=>j<12)||new Set(dest.filter(j=>j!==undefined)).size!==3)throw Error("retained source");
   let perm=Array(15).fill(-1);d.order.forEach((i,j)=>perm[i]=d.order[p[j]]);d.source.forEach((i,j)=>{if(j!==v){perm[i]=dest[j];perm[dest[j]]=i}});
   actions.push(perm);for(let i of d.source)if(i!==d.source[v])for(let j of d.source)if(j>i&&j!==d.source[v]){let e=[perm[i],perm[j]].sort((a,b)=>a-b).join();if(edges.has(e)&&edges.get(e)!==A[i][j])throw Error("edge conflict");edges.set(e,A[i][j])}
  }}
  if(edges.size!==3)throw Error("not all mate edges");for(let [k,v] of edges){let [i,j]=k.split(",").map(Number);A[i][j]=A[j][i]=v}
  let Ap=A.map((r,i)=>r.map((v,j)=>v+(i<12&&j<12?x.D[i][j]:0)));let valid=actions.every(p=>A.every((r,i)=>p[i]<0||r.every((v,j)=>p[j]<0||Ap[p[i]][p[j]]===v)));if(!valid)throw Error("collar card");
  let set=new Set(Array.from({length:512},(_,m)=>enc(Array.from({length:6},(_,i)=>m>>i&1).flatMap(v=>[v,v]).concat([m>>6&1,m>>7&1,m>>8&1]))));
  for(;;){let bad=[];for(let m of set){for(let p of actions){let y=Array(15).fill(-1);for(let i=0;i<15;i++)if(p[i]>=0)y[p[i]]=m>>i&1;let v=p.indexOf(-1);y[v]=y[v^1];if(!set.has(enc(y))){bad.push(m);break}}}if(!bad.length)break;for(let m of bad)set.delete(m)}
  let ep=[];for(let i=12;i<15;i++)for(let j=i+1;j<15;j++)if([...set].every(m=>(m>>i&1)===(m>>j&1)))ep.push([i,j]);if(ep.length!==1||set.size!==256)throw Error("free group profiles");
  let groups=[0,2,4,6,8,10].map(i=>[i,i+1]);groups.push(ep[0],[ [12,13,14].find(i=>!ep[0].includes(i)) ]);let gi=Array(15);groups.forEach((g,i)=>g.forEach(j=>gi[j]=i));
  function induced(p){let inv=Array(15).fill(-1);for(let i=0;i<15;i++)if(p[i]>=0)inv[p[i]]=gi[i];let v=p.indexOf(-1);if(v>=0)inv[v]=inv[v^1];let q=groups.map(g=>inv[g[0]]);if(!groups.every((g,i)=>g.every(j=>inv[j]===q[i]))||new Set(q).size!==8)return null;return q}
  let gen=actions.map(induced);if(gen.some(x=>x===null))throw Error("nonpermutation on groups");
  let isos=iso(A,Ap),desired=isos.map(induced),seen=new Map(),I=[0,1,2,3,4,5,6,7],queue=[I];seen.set(I.join(),[]);
  for(let p of queue)for(let j=0;j<gen.length;j++){let q=gen[j].map(i=>p[i]),k=q.join();if(!seen.has(k)){seen.set(k,seen.get(p.join()).concat(j));queue.push(q)}}
  let win=desired.findIndex(p=>p&&seen.has(p.join()));if(win<0)throw Error("no global extension");
  let word=seen.get(desired[win].join()),check=I;for(let j of word)check=gen[j].map(i=>check[i]);if(String(check)!==String(desired[win]))throw Error("word");
  const pi=isos[win];if(!A.every((r,i)=>r.every((v,j)=>v===Ap[pi[i]][pi[j]])))throw Error("full collar iso");
  function pushColumn(m,p){let z=Array(15).fill(-1);for(let i=0;i<15;i++)if(p[i]>=0)z[p[i]]=m>>i&1;let v=p.indexOf(-1);if(v>=0)z[v]=z[v^1];return enc(z)}
  for(let m of set){let z=m;for(let j of word)z=pushColumn(z,actions[j]);if(z!==pushColumn(m,pi))throw Error("column word orientation");}
  stat.push({forced,eqMate:ep[0],group:seen.size,iso:isos[win],desired:desired[win],word})
 }summary.push(stat)
}return summary
}
const records=joint(filter.surv);assert(records.every(r=>r.neutral===72&&r.n===4&&String(r.actions)==="6,4,4"&&String(r.opts)==="8,4,4"),"joint witness counts");
const closure=complete(filter.surv,records);assert(closure.length===8&&closure.every(r=>r.length===4&&r.every(w=>w.group===16&&w.word.length===3)),"full collar extension results");
console.log(JSON.stringify({stats:filter.stats,closure},null,2));
