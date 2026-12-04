// Exact necessary relaxation excluding 480 crossing in A5 × C6 exterior. See the accompanying mathematical proof.

function catalog(data, non) {
const permutations=a=>a.length?a.flatMap((v,i)=>permutations(a.filter((x,j)=>i!==j)).map(s=>[v,...s])):[[]];
const G=permutations([0,1,2,3,4]).filter(a=>a.reduce((s,x,i)=>s+a.slice(i+1).filter(y=>y<x).length,0)%2===0);
const dict=new Map(G.map((x,i)=>[x.join(""),i])), mul=(i,j)=>dict.get(G[j].map(x=>G[i][x]).join(""));
const inv=i=>dict.get(G[i].map((_,j)=>G[i].indexOf(j)).join(""));
const A24=BigInt(data.a)|BigInt(data.anchor10[0]);
const mt=(i,j)=>((i/3|0)^(j/3|0))*3+((i%3+((non&&i>=3)?-(j%3):j%3)+3)%3);
const mask=a=>a.reduce((s,i)=>s|1n<<BigInt(i),0n);
function sub(N,prod){
  const close=gen=>{const q=[0],v=new Set(q);for(const a of q)for(const b of gen){const c=prod(a,b);if(!v.has(c)){q.push(c);v.add(c)}}return [q,mask(q)];};
  const sub=[{g:[],l:[0],m:1n}],known=new Set([1n]);
  for(const a of sub)for(let k=1;k<N;k++)if(!(a.m&(1n<<BigInt(k)))){
    const g=[...a.g,k],[l,m]=close(g);if(!known.has(m)){known.add(m);sub.push({g,l,m});}
  }
  return sub;
}
const small=sub(60,mul),classes={};
for(const q of small)if(q.l.length<12)classes[q.l.length]??=q.l.sort((a,b)=>a-b);
const packed=new Map(), group={};
let raw=0;
for(const P of Object.values(classes)){
 const local=new Map(P.map((x,i)=>[x,i]));
 const S=sub(6*P.length,(x,y)=>6*local.get(mul(P[x/6|0],P[y/6|0]))+mt(x%6,y%6));
 const templates=S.map(x=>x.l).filter(z=>new Set(z.map(e=>e/6|0)).size===P.length);
 const conjs=[...new Map(G.map((_,u)=>{const z=P.map(p=>mul(u,mul(p,inv(u))));return [z.join(","),z]})).values()];
 if(new Set(conjs.map(mask)).size!==small.filter(a=>a.l.length===P.length).length)throw Error('missing A5 subgroup conjugates');
 for(const L of conjs){
  const cos=new Map();
  for(let s=0;s<60;s++){
   const Q=L.map(x=>mul(s,x)),Z=mask(Q);if(!(Z&A24)){
    // All representatives of an allowed A5 coset are needed for coupled subgroups.
    cos.set(String(Q),Q);
   }
  }
  for(const z of templates){
   const T=[...new Set(z.map(x=>x%6))],sz=T.length,
    span=T.some(t=>t>=3)?2:1;
   const h=360/z.length, key=[h,span,sz].join("/");
   const set=packed.get(key)??new Set();packed.set(key,set);
   for(const Q of cos.values())for(let s=0;s<6;s++){
    let M=0n;
    for(const n of z){const a=Q[n/6|0],t=mt(s,n%6);M|=1n<<BigInt(t*60+a);}
    if(!set.has(M)){set.add(M);raw++;}
   }
  }
 }
}
return {raw,groups:[...packed].map(([k,v])=>[k,[...v].map(String)])};
}

function reduceStates(data,states,non,s) {
 const perm=a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>j!==i)).map(r=>[x,...r])):[[]];
 const S=perm([0,1,2,3,4]);const G=S.filter(a=>a.reduce((q,x,i)=>q+a.slice(i+1).filter(y=>y<x).length,0)%2===0);
 const dic=new Map(G.map((a,i)=>[String(a),i]));
 const m=(a,b)=>b.map(x=>a[x]),inv=a=>a.map((_,i)=>a.indexOf(i));
 const inds=z=>G.flatMap((_,i)=>z&(1n<<BigInt(i))?[i]:[]);
 const im=(z,p)=>inds(z).reduce((n,i)=>n|1n<<BigInt(p[i]),0n);
 const A=BigInt(data.a),B=BigInt(data.anchor10[0]),da=inds(A).map(i=>G[i]);
 const aut=S.map(q=>G.map(x=>dic.get(String(m(q,m(x,inv(q))))))).filter(p=>im(A,p)===A),ops=[],orbit=new Set();
 for(const p of aut)for(const a of da)for(const b of da)for(const rev of [false,true]){
  const q=p.map(i=>dic.get(String(m(a,m(rev?inv(G[i]):G[i],b)))));
  orbit.add(String(im(B,q)));if(im(B,q)===B)ops.push([q,rev]);
 }
 if(orbit.size!==data.anchor10.length||data.anchor10.some(x=>!orbit.has(x)))throw Error('incomplete anchor orbit');
 const mt=(i,j)=>((i/3|0)^(j/3|0))*3+((i%3+((non&&i>=3)?-(j%3):j%3)+3)%3);
 const it=i=>[0,1,2,3,4,5].find(j=>mt(i,j)===0);
 const chosen=states.filter(([a,z])=>z.s===s),todo=new Set(chosen.map(x=>x[0])), reps=[];
 for(const row of chosen){
  if(!todo.has(row[0]))continue;
  reps.push(row);
  const blocks=[0,1,2,3,4,5].map(i=>BigInt(row[0])>>(60n*BigInt(i))&((1n<<60n)-1n));
  for(const [op,rev] of ops){
   const B=blocks.map(z=>im(z,op));
   for(const flip of [false,true])for(const neg of [false,true]){
    const tmap=i=>{let j=rev?it(i):i;if(neg)j=(j/3|0)*3+(3-j%3)%3;return flip?mt(3,j):j;};
    let M=0n;for(let i=0;i<6;i++)M|=B[i]<<(60n*BigInt(tmap(i)));
    todo.delete(String(M));
   }
  }
  todo.delete(row[0]);
 }
 return {before:chosen.length,after:reps.length,reps};
}

function prefix(dat, nonabelian, allowOptional=true, cap=1000000) {
 const masks=Object.fromEntries(Object.entries(dat.cosets).map(([k,v])=>[+k,v.map(BigInt)]));
 const a=BigInt(dat.a),b=BigInt(dat.anchor10[0]),base=a|b;
 // Only one anchor-320 coset is needed: the symmetry census found its orbit has size 50.
 const allowed={},jpairs=nonabelian?Array.from({length:9},(_,i)=>[i%3,3+(i/3|0)]):[[0,3],[1,4],[2,5]];
 for(const k of [6,10,12,15,20,30])allowed[k]=masks[k].filter(z=>!(base&z));
 const all=[0,1,2,3,4,5], even=[0,1,2], odd=[3,4,5];
 const mark=(X,T)=>T.reduce((r,k)=>r | (X<<BigInt(k*60)),0n);
 const build=(n,T)=>allowed[n].map(X=>mark(X,T));
 const cyclic=(n,T)=>{
   const out=build(n,T),t0=T.filter(i=>i<3),t1=T.filter(i=>i>=3);
   if(!t0.length||!t1.length)return out;
   const big=new Set(allowed[n/2]);
   for(const a of allowed[n])for(const b of allowed[n])if(!(a&b)&&big.has(a|b))out.push(mark(a,t0)|mark(b,t1));
   return out;
 };
 const uniq=x=>[...new Set(x)];

 const groups={
  384:uniq([...cyclic(12,all),...build(6,even),...build(6,odd)]),
  480:jpairs.flatMap(T=>build(10,T)),
  576:jpairs.flatMap(T=>build(6,T)),
  640:uniq([...cyclic(20,all),...build(10,even),...build(10,odd)]),
  768:[...build(12,even),...build(12,odd)]
 };
 const ds=[384,480,576,640,768];

 const found=new Set();
 function go(i,A){
   if(i===ds.length){found.add(String(A));return;}
   for(const z of groups[ds[i]])if(!(A&z))go(i+1,A|z);
 }
 for(const q of build(6,[0,3]))go(0,q);
 return [...found].map(x=>[x,{s:0}]);
}

const gcd=(a,b)=>b?gcd(b,a%b):a;
const v=(n,p)=>n%p?0:1+v(n/p,p);
const smooth=n=>n===2**v(n,2)*3**v(n,3)*5**v(n,5);
function checkX(N,cap=90000,mandatory=[192,320]) {
 const decom=(r,isCross)=>{const a=v(r,2),b=v(r,3),c=v(r,5),out=[];
  if(!smooth(r)||[2,3,5].filter(p=>r%p===0).length<2)return out;
  for(let j=isCross?1:0;j<=b;j++)for(let k=0;k<=c;k++){
   if(a<Math.max(0,b-j-(c-k))||a>2*(b-j+c-k))continue;
   const t=3**j*5**k,l=r/t;
   if(gcd(l,6)===1||gcd(l,10)===1)continue;
   out.push({t,l,r});
  }
  return out;
 };
 const rows=[];
 for(let d=1;d<=N;d++){
  const opts=[];
  for(const [h,mask,cross] of [[32,3,false],[64,1,false],[64,2,false],[16,3,true],[32,1,true],[32,2,true]])if(d%h===0)for(const t of decom(d/h,cross))opts.push({...t,mask});
  if(opts.length)rows.push({d,opts});
 }

 return rows;
}


function exactCross480(reps,catalog,cut,cap=500000) {
 const gcd=(a,b)=>b?gcd(b,a%b):a,v=(n,p)=>n%p?0:1+v(n/p,p),smooth=n=>n===2**v(n,2)*3**v(n,3)*5**v(n,5);
 const inD=n=>smooth(n)&&v(n,2)<=2*(v(n,3)+v(n,5));
 const mon=n=>smooth(n)&&Math.max(0,v(n,3)-v(n,5))<=v(n,2)&&v(n,2)<=2*(v(n,3)+v(n,5));
 const skip=new Set([192,288,320,384,480,576,640,768]),rows=[];
 const candidates=checkX(cut).filter(q=>!skip.has(q.d));
 const U=[418n,8n,30n,...candidates.map(r=>BigInt(r.d))].reduce((a,b)=>a/gcd(a,b)*b,1n);
 const wt=n=>{const z=BigInt(n);if(U%z)throw Error("nonintegral "+n);return U/z;};
 const slack=387n*wt(418)+wt(8)-U-wt(30);
 const cat=catalog.groups.map(([k,M])=>({x:k.split("/").map(Number),m:M.map(BigInt)}));
 for(const r of candidates){
  const best=r.opts.reduce((m,o)=>{const w=wt((o.mask===3?1:2)*o.r);return w>m?w:m;},0n);
  const opts=new Map();
  for(const o of r.opts){
   const pair=o.mask===3,cross=r.d/o.r===(pair?16:32),rel=(pair?1:2)*o.r;
   if(r.d===1152&&rel!==72||best-wt(rel)>slack)continue;
   for(const {x:[h,sp,sz],m} of cat){
    if((pair?2:1)!==sp||cross&&sz>sp||((pair?1:2)*o.t)%(6/sz)||rel%h||!inD(rel/h)||o.l%(h/(6/sz)))continue;
    const m0=h/(6/sz),ll=[];
    if(mon(o.l/m0))ll.push(o.l/m0);
    if([12,20].includes(m0)&&o.l%60===0&&mon(o.l/60))ll.push(o.l/60);
    for(const l of ll)if((rel/h)%l===0){
     const t=rel/h/l;
     for(const M of m)opts.set(M+"."+rel+"/"+h+"/"+t+"/"+l,{M,loss:best-wt(rel),weight:wt(rel/h),t,l});
    }
   }
  }
  rows.push({d:r.d,best,ops:[...opts.values()]});
 }
 const lists=new Map(),list=m=>{let a=lists.get(m);if(a)return a;a=[];for(let i=0;i<360;i++)if(m&(1n<<BigInt(i)))a.push(i);lists.set(m,a);return a};
 let nodes=0,attempts=0;
 for(const [key] of reps){
  attempts++;
  const A=BigInt(key),C=new Array(360).fill(0n),placed=[],
        rr=rows.map(r=>({...r,ops:r.ops.filter(o=>!(o.M&A))}));
  function dfs(set,s,path){
   if(++nodes>cap)throw Error(JSON.stringify({attempts,nodes,cap,path}));
   if(!set.length)throw Error(JSON.stringify({open:true,path,attempts,nodes}));
   let best=null,cost=Infinity,left=[];
   for(const r of set){
    const opts=r.ops.filter(o=>o.loss<=s&&placed.every(q=>gcd(q.t,o.t)>1||gcd(q.l,o.l)>1||!(q.M&o.M))&&list(o.M).every(i=>C[i]+o.weight<=U));
    if(!opts.length){s-=r.best;if(s<0n)return;continue;}
    const n={...r,ops:opts};
    const cost1=opts.length*(r.best>s?1:1000);
    if(cost1<cost){best=n;cost=cost1;}left.push(n);
   }
   if(!best)throw Error(JSON.stringify({open:true,path,attempts,nodes}));
   const next=left.filter(r=>r.d!==best.d);
   for(const o of best.ops){
    if(o.loss>s)continue;
    const L=list(o.M);for(const i of L)C[i]+=o.weight;placed.push(o);
    dfs(next,s-o.loss,[...path,best.d]);
    placed.pop();for(const i of L)C[i]-=o.weight;
   }
   if(best.best<=s)dfs(next,s-best.best,path);
  }
  dfs(rr,slack,[]);
 }
 return {attempts,nodes};
}
function maskData(){
 const permutations=a=>a.length?a.flatMap((v,i)=>permutations(a.filter((x,j)=>i!==j)).map(s=>[v,...s])):[[]];
 const G=permutations([0,1,2,3,4]).filter(a=>a.reduce((s,x,i)=>s+a.slice(i+1).filter(y=>y<x).length,0)%2===0);
 const index=new Map(G.map((x,i)=>[x.join(""),i]));
 const mul=(i,j)=>index.get(G[j].map(x=>G[i][x]).join(""));
 const close=xs=>{const a=[0],v=new Set(a);for(const i of a)for(const j of xs){let z=mul(i,j);if(!v.has(z)){v.add(z);a.push(z)}}return a.sort((a,b)=>a-b)};
 const subs=[[0]], seen=new Set([String([0])]);for(const a of subs)for(let i=0;i<60;i++)if(!a.includes(i)){const b=close([...a,i]), k=String(b);if(!seen.has(k)){seen.add(k);subs.push(b);}}
 const mask=a=>a.reduce((s,i)=>s|1n<<BigInt(i),0n),cosets={};
 for(const h of subs){const z=60/h.length;if(z===1)continue;const set=cosets[z]??=new Set();
  for(let x=0;x<60;x++)set.add(mask(h.map(y=>mul(x,y))));}
 const a=mask(subs.find(a=>a.length===10));
 const B=[...cosets[10]].filter(b=>!(a&b));
 if(subs.length!==59||B.length!==50)throw Error("unexpected anchor data");
 return {a:String(a),anchor10:B.map(String),cosets:Object.fromEntries(Object.entries(cosets).map(([k,v])=>[k,[...v].map(String)]))};
}
const data=maskData();
const C=catalog(data,false), states=prefix(data,false), reduced=reduceStates(data,states,false,0).reps;
const z=exactCross480(reduced,C,3200,100000);
if(C.raw!==9568||states.length!==8320||z.attempts!==260||z.nodes!==17972)throw Error(JSON.stringify(z));
console.log({quotient:"A5 x C6",catalog:C.raw,prefix:states.length,...z});
