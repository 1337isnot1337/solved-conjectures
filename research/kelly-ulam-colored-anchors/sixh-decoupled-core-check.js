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
console.log(JSON.stringify({catalogue:built.catalogue,actions:filter.actions,stats:filter.stats,canonical,equiv},null,2));
