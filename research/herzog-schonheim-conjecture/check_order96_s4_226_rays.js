// GAP input: gap -q -b classify_order96_s4.g | node check_order96_s4_226_rays.js
const raw=require("node:fs").readFileSync(0,"utf8");
const data=[...raw.matchAll(/HS96\s*([\s\S]*?)(?=HS96|COUNT)/g)].map(m=>JSON.parse(m[1]));
if(data.length!==17||data.reduce((a,g)=>a+g[2].length,0)!==19)throw Error("incomplete GAP stream");
const report=console.log;
const autos=require('./order96_226_stabilizer_generators.json');
function catalog(M){
 const n=M.length, bs=Array.from({length:n},(_,j)=>1n<<BigInt(j));
 const H=new Map([[1n,[[0],[]]]]);
 for(const [h,g] of H.values()){
  const hm=new Set(h);
  for(let x=1;x<n;x++)if(!hm.has(x)){
   const gs=[...g,x],list=[0];let set=1n;
   for(const a of list)for(const b of gs){const z=M[a][b];
    if(!(set&bs[z])){set|=bs[z];list.push(z);}
   }
   if(!H.has(set))H.set(set,[list,gs]);
  }
 }
 const cs={};
 for(const [h] of H.values()){
   const bucket=cs[n/h.length]??=new Set();
   for(let x=0;x<n;x++)bucket.add(h.reduce((s,y)=>s|bs[M[x][y]],0n));
 }
 return {n,H,cs,bs};
}


function table(perms){
 const n=perms[0].length,words=[[]],Q=[0];
 for(const h of Q)for(let j=0;j<perms.length;j++){
   const k=perms[j][h];
   if(!words[k]){words[k]=[...words[h],j];Q.push(k);}
 }
 if(Q.length!==n)throw Error("generators do not cover");
 return words.map((_,i)=>words.map(w=>w.reduce((h,j)=>perms[j][h],i)));
}
function geom(M){
 const {cs,bs}=catalog(M);
 const bits=m=>bs.map((b,i)=>m&b?i:-1).filter(i=>i>=0);
 const opts=Object.fromEntries(Object.keys(cs).map(h=>[h,[...cs[h]].map(m=>({m,at:bits(m),h:Number(h)}))]));
 return {opts,bs,bits};
}


const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const v=(n,p)=>n%p?0:1+v(n/p,p);

const atlas=new Map();
let atlasHit=0, atlasNew=0;
function geometryKey(X,occupied,opts,bs){
 const I=bs.map((b,i)=>!(b&occupied)?i:-1).filter(i=>i>=0);
 const H=[6,12,24,32,48,96];
 const es=H.flatMap(h=>(opts[h]??[]).filter(c=>!(c.m&occupied)).map(c=>[h,c.at.map(k=>I.indexOf(k))]));
 const lane=I.map(k=>X&bs[k]?1:0);
 const adj=I.map((_,i)=>es.filter(([,a])=>a.includes(i)));
 let colors=lane.slice(), key;
 for(let r=0;r<4;r++){
   const sig=I.map((_,i)=>JSON.stringify([colors[i],adj[i].map(([h,a])=>[h,...a.map(k=>colors[k]).sort((a,b)=>a-b)].join()).sort()]));
   const all=[...new Set(sig)].sort();
   key=all.join("|");
   colors=sig.map(s=>all.indexOf(s));
 }
 const E=es.map(([h,L])=>[h,L.reduce((s,k)=>s|(1<<k),0),L]);
 const colorOrders=[...new Set(colors)].map(c=>colors.map((v,i)=>c===v?i:-1).filter(i=>i>=0)).sort((a,b)=>a.length-b.length);
 const colorCount=colors.reduce((m,c)=>(m[c]=(m[c]??0)+1,m),{});
 return {key:key+"#"+JSON.stringify(colorCount),E,colors,colorOrders,lane};
}

function areIso(A,B){
 const seq=A.colorOrders.flat(), n=seq.length, bins=B.colorOrders.reduce((m,L)=>(m[B.colors[L[0]]]=L,m),{});
 if(A.E.length!==B.E.length)return false;
 function adjacency(G){
  if(G.adj)return G.adj;
  const Z=Array.from({length:n},()=>Array.from({length:n},()=>Array(6).fill(0)));
  const hs=[6,12,24,32,48,96];
  for(const [h,_,ls] of G.E){
   const k=hs.indexOf(h);
   for(const i of ls)for(const j of ls)Z[i][j][k]++;
  }
  G.adj=Z.map(r=>r.map(q=>q.join(",")));
  return G.adj;
 }
 const aj=adjacency(A),bj=adjacency(B), chosen=[];
 const all=new Set(B.E.map(([h,m])=>h+":"+m));
 let steps=0;
 function go(k,used){
   if(k===n){
    const dest=new Int8Array(n);for(let i=0;i<n;i++)dest[seq[i]]=chosen[i];
    return A.E.every(([h,_,ls])=>all.has(h+":"+ls.reduce((s,x)=>s|(1<<dest[x]),0)));
   }
   if(++steps>700)return false;
   const v=seq[k];
   for(const i of bins[A.colors[v]]){
    if((used&(1<<i))||A.lane[v]!==B.lane[i]||aj[v][v]!==bj[i][i])continue;
    if(!chosen.every((j,m)=>aj[v][seq[m]]===bj[i][j]))continue;
    chosen.push(i);
    const yes=go(k+1,used|(1<<i));
    chosen.pop();
    if(yes)return true;
   }
   return false;
 }
 return go(0,0);
}


function affineMaps(M,A,L,C,autos,bs){
  const n=M.length, idx=bs.map((_,i)=>i);
  for(const f of autos){
    if(f.length!==n||new Set(f).size!==n||f[0]!==0)throw Error("invalid automorphism permutation");
    for(const i of idx){
      if(!!(bs[i]&A)!==!!(bs[f[i]]&A))throw Error("automorphism moves anchor");
      if((C[i]===C[0])!==(C[f[i]]===C[0]))throw Error("automorphism moves quotient kernel");
      for(const j of idx)if(M[f[i]][f[j]]!==f[M[i][j]])throw Error("automorphism fails multiplication");
    }
  }
  const G=[];
  let H=new Set([0]);
  for(const x of L)if(!H.has(x)){
    G.push(x);const Q=[0];H=new Set(Q);
    for(const y of Q)for(const z of G)if(!H.has(M[y][z])){H.add(M[y][z]);Q.push(M[y][z]);}
  }
  const perms=G.flatMap(i=>[idx.map(k=>M[i][k]),idx.map(k=>M[k][i])]).concat(autos);
  const Q=[Uint8Array.from(idx)], K=new Set([String.fromCharCode(...idx)]);
  for(const f of Q)for(const g of perms){
   const t=Uint8Array.from(f,k=>g[k]), k=String.fromCharCode(...t);
   if(!K.has(k)){K.add(k);Q.push(t);}
  }
  return Q;
}
function experiment(gr,mi,branch,N=450,omit=0,cap=300000,extra=[],noFiveRay=true){
 const [id,perms,classes,anchors]=gr, M=table(perms), {opts,bs,bits}=geom(M);
 const C=classes[mi], A=anchors[mi].reduce((s,b,j)=>s|(b?bs[j]:0n),0n), n=M.length;
 const E0=[6,12,24,32,48,96], force=new Set([6,8,12,16,18,24,32,36,48,...extra]);
 const P=[];
 for(let d=6;d<=N;d+=2){
  if(d===omit||(v(d,3)===1&&v(d,5)>0&&(v(d,2)<=3||(branch===8&&v(d,2)===3))))continue;
  const u=v(d,2), j=v(d,3), w=v(d,5);
  if(noFiveRay?u===5&&j===0&&w>0:w===0&&j>0&&u>=5&&u-5>2*(j-1))continue;
  if(2**u*3**j*5**w!==d||!(d===8||d===16||u>=1&&j>=1&&u<=3+2*(j+w)||u>=5&&u<=5+2*(j+w)))continue;
  const O=[];
  for(const h of d===8||d===16?[d]:E0){
   if(d%h)continue;
   const r=d/h,x=v(r,2),y=v(r,3),z=v(r,5);
   for(let a=0;a<=y;a++)for(let b=0;b<=z;b++){
    if(x<Math.max(0,y-a-(z-b))||x>2*(y-a+z-b))continue;
    const t=3**a*5**b, l=r/t;
    if(d!==h&&(h===6||h===12||h===24)&&t%3)continue;
    for(const c of opts[h]??[]){
      if((c.m&A)||(d===8&&24/new Set(c.at.map(k=>C[k])).size!==branch))continue;
      O.push({...c,t,l,r});
    }
   }
  }
  P.push({d,opts:O});
 }
 const unit=[128,352,24,48,96,4,8,16,24,128,384,836*96,836*48,omit||1,...P.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const W=d=>unit/BigInt(d);
 const slack=W(4)+W(8)+W(16)+15n*W(24)-15n*W(384)+2175n*W(836*96)+2175n*W(836*48)-(omit?W(omit):0n)-W(24)-W(48)-W(96)-(noFiveRay?W(128):3n*W(352))-unit;
 for(const row of P)row.w=W(row.d);
 const lanes=bs.map(()=>[]),memo=new Map();
 function local(Z){
   if(Z.length<2)return true;
   const key=Z.map(o=>o.t+'.'+o.l).sort().join();
   if(memo.has(key))return memo.get(key);
   let ok=Z.reduce((s,o)=>s+W(o.t*o.l),0n)<=unit;
   for(let i=0;i<Z.length&&ok;i++)for(let j=0;j<i;j++)if(gcd(Z[i].t,Z[j].t)===1&&gcd(Z[i].l,Z[j].l)===1){ok=false;break;}
   if(ok){
     const a=Z.find(x=>x.l===1&&(x.t===3||x.t===5));
     if(a){
       const xs=Z.filter(x=>x!==a).map(x=>({t:x.t/a.t,l:x.l})).sort((a,b)=>a.t*a.l-b.t*b.l);
       const bins=Array.from({length:a.t-1},()=>[]);
       function go(i){
         if(i===xs.length)return true;
         const z=xs[i];let tried=new Set();
         for(const b of bins){
           const k=b.map(x=>x.t+'.'+x.l).join();
           if(tried.has(k))continue;tried.add(k);
           b.push(z);const yes=local(b)&&go(i+1);b.pop();if(yes)return true;
         }
         return false;
       }
       ok=go(0);
     }
   }
   memo.set(key,ok);return ok;
 }
 const maps=affineMaps(M,A,bits(A),C,autos,bs);
 const transform=(m,O)=>O.at.reduce((x,k)=>x|bs[m[k]],0n);
 let nodes=0, ends=0;
 const order=[6,8,16,32,12,24,...(branch===8?[48]:[]),18];
 function dfs(R,s,sym,path,occupied){
  if(++nodes>cap)throw Error(JSON.stringify({nodes,cap,path}));
  const r=[];
  for(const x of R)if(x.opts.length)r.push(x);else{if(force.has(x.d))return;s-=x.w;}
  if(s<0n)return;
  if(!r.length){ends++;throw Error(JSON.stringify({nodes,open:true,path,slack:Number(s)/Number(unit)}));}
  let z;
  for(const d of order){z=r.find(x=>x.d===d);if(z)break;}
  if(!z){
    const score=x=>(x.opts.length+1)*x.d*(force.has(x.d)||x.w>s?1:1e6);
    z=r.reduce((a,b)=>score(a)<score(b)?a:b);
  }
  const rest=r.filter(x=>x!==z);
  if(!force.has(z.d)&&z.w<=s)dfs(rest,s-z.w,sym,path,occupied);
  for(const o of z.opts)if(sym.every(m=>transform(m,o)>=o.m)){
    const full=o.r===1;
    if(!full)for(const k of o.at)lanes[k].push(o);
    const occ=full?occupied|o.m:occupied;
    const rp=rest.map(q=>({...q,opts:q.opts.filter(b=>!(b.m&occ)&&(!(b.m&o.m)||b.at.every(k=>b.r===1?!lanes[k].length:local([...lanes[k],b]))))}));
    dfs(rp,s,sym.filter(m=>transform(m,o)===o.m),[...path,[z.d,o.h,o.t,o.l,o.at]],occ);
    if(!full)for(const k of o.at)lanes[k].pop();
  }
 }

 const from=[6,8,16,32,12,24,48,18];
 const coverOpts=P.filter(x=>from.includes(x.d));
 const rest=P.filter(x=>!from.includes(x.d));
 let basic=0;
 const seen=new Set();
 function shapes(i,occ,sym,path){
   const d=from[i],row=coverOpts.find(r=>r.d===d);
   for(const o of row.opts){
    if(o.m&occ||!sym.every(m=>transform(m,o)>=o.m))continue;
    const next=sym.filter(m=>transform(m,o)===o.m);
    if(d!==18){shapes(i+1,occ|o.m,next,[...path,[d,o.h,o.t,o.l,o.at]]);continue;}
    basic++;
    const fixed=occ+":"+o.m;if(seen.has(fixed))continue;seen.add(fixed);
    const key=geometryKey(o.m,occ,opts,bs), bucket=atlas.get(key.key+':'+noFiveRay)??[];
    if(bucket.some(a=>areIso(a,key))){atlasHit++;continue;}
    for(const k of o.at)lanes[k].push(o);
    const R=rest.map(q=>({...q,opts:q.opts.filter(c=>!(c.m&occ)&&(!(c.m&o.m)||(c.r!==1&&local([o,c]))))}));
    dfs(R,slack,next,[...path,[d,o.h,o.t,o.l,o.at]],occ);
    for(const k of o.at)lanes[k].pop();
    bucket.push(key);atlas.set(key.key+':'+noFiveRay,bucket);atlasNew++;
   }
 }
 shapes(0,A,maps,[]);
 return [nodes,basic];
}

const g=data.find(x=>x[0]===226);
for(const h of [4,8])for(const f of [true,false])
 console.log(h,f,experiment(g,0,h,1000,0,230000,[],f),atlasNew,atlasHit);
