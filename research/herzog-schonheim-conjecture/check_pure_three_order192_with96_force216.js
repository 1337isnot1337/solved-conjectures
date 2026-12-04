// Exact order-48 action check for Erdős #274. Run with Node.js, no dependencies.

const perm = a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(b=>[x,...b])):[[]];
const gp=perm([0,1,2,3]), ix=new Map(gp.map((p,i)=>[p.join(),i]));
const mul=gp.map(p=>gp.map(q=>ix.get(q.map(x=>p[x]).join())));
function catalog(M){
 const n=M.length, bs=Array.from({length:n},(_,j)=>1n<<BigInt(j));
 const H=new Map([[1n,[0]]]);
 for(const h of H.values())for(let x=1;x<n;x++)if(!h.includes(x)){
   const list=[...h,x];let set=list.reduce((s,j)=>s|bs[j],0n);
   for(let i=1;i<list.length;i++)for(let j=1;j<list.length;j++){const z=M[list[i]][list[j]];
     if(!(set&bs[z])){set|=bs[z];list.push(z);}
   }
   if(!H.has(set))H.set(set,list);
 }
 const cs={};
 for(const h of H.values()){
   const bucket=cs[n/h.length]??=new Set();
   for(let x=0;x<n;x++)bucket.add(h.reduce((s,y)=>s|bs[M[x][y]],0n));
 }
 return {n,H,cs,bs};
}






const even=p=>p.reduce((s,x,i)=>s+p.slice(i+1).filter(y=>y<x).length,0)%2===0;
const ev=gp.map((p,i)=>even(p)?i:-1).filter(i=>i>=0);
const mapG=ids=>ids.map(i=>ids.map(j=>ids.indexOf(mul[i][j])));
const d8=gp.map((p,i)=>Math.floor(p[0]/2)===Math.floor(p[1]/2)?i:-1).filter(i=>i>=0);
const v4=gp.map((p,i)=>p.every((x,j)=>p[x]===j)&&p.every((x,j)=>x!==j)?i:-1).filter(i=>i>=0);v4.unshift(0);
const ids=[gp.map((_,i)=>i),ev,d8,v4], B=ids.map(mapG);
const anchors=ids.map(L=>L.reduce((m,i,j)=>m|(gp[i][0]===0?1n<<BigInt(j):0n),0n));

const cyc=gp.map((p,i)=>{let k=0;const x=[];for(let j=0;j<4;j++){x.push(k);k=(k+1)%4;} const v=([0,1,2,3]).some(s=>p.every((x,j)=>x===(j+s)%4));return v?i:-1;}).filter(i=>i>=0);
const all4=[...B,mapG(cyc)];
const Four=all4.map((M,i)=>{
 const {cs,n,bs}=catalog(M), A=i<4?anchors[i]:1n;
 return {n, opts:Object.entries(cs).flatMap(([h,S])=>[...S].filter(m=>!(m&A)).map(m=>[Number(h),bs.map((b,i)=>m&b?i:-1).filter(i=>i>=0)]))};
});

const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const v=(n,p)=>n%p?0:1+v(n/p,p);
function check(normal,shape,N,omit=0,a=0,cap=220000,force=[],f185=false,omit2=0,extType=0,at192=-1,extMode=0) {
 const pxBase=(shape===2?32:16);
 const E=32/pxBase;
 const mult=(x,y)=>E===4&&extType===1?x^y:(x+y)%E;
 const em=Array.from({length:E},(_,i)=>Array.from({length:E},(_,j)=>mult(i,j)));
 const ecat=catalog(em), extN=shape===2?2:1;
 const eo=Array.from({length:extN},(_,e)=>Object.entries(ecat.cs).flatMap(([h,S])=>[...S].filter(m=>e!==at192||!(m&1n)).map(m=>[Number(h),ecat.bs.map((b,i)=>m&b?i:-1).filter(i=>i>=0)])));
 const es=Array.from({length:extN},(_,e)=>em.flatMap((_,i)=>em.map((_,j)=>em.map((_,k)=>em[em[i][k]][j])))).map((s,e)=>e===at192?s.filter(m=>m[0]===0):s);
 const eKey=(z,m)=>z.at.reduce((s,p)=>s|(1<<(m?m[(p-2*cardinal)%E]:(p-2*cardinal)%E)),0);

 const rows=[],forced=new Set([18,27,...force]);
 const omitted=[...(at192>=0?[96,192]:[]),3,6,9,12,24,27,36,54,48,96,81,72,...(f185?[18]:[])];
 const anchors=[...(at192>=0?[192]:[]),3,6,9,12,24,48,96];
 const fact=(r,cap2,cap3,need=1)=>{
   const u=v(r,2),j=v(r,3),w=v(r,5), out=[];
   for(let x=0;x<=Math.min(u,cap2);x++)for(let y=0;y<=Math.min(j,cap3);y++)
    for(let z=0;z<=w;z++){
     const t=2**x*3**y*5**z, i=u-x,b=j-y,c=w-z;
     if(t%need===0&&Math.max(0,b-c)<=i&&i<=2*(b+c))out.push([t,r/t]);
    }
   return out;
 };
 const lowEdges=[[0,2],[0,3],[1,2],[1,3]];
 const topMasks=[[0],[1],[2],[0,1],[0,2],...shape===2?[[3],[2,3],[1,3]]:[]];
 const topH=m=>m.length===1?6:3;
 const fac=n=>[v(n,2),v(n,3),v(n,5)];
 const lowMasks=normal?[[0],[1]]:[[0],[1],[2],[3],...lowEdges];
 const lowH=m=>normal||m.length===2?3:6;
 const cardinal=normal?2:4;
 const permutations = a=>a.length?a.flatMap((x,i)=>permutations(a.filter((_,j)=>i!==j)).map(b=>[x,...b])):[[]];
 const graphMaps=permutations(Array.from({length:cardinal},(_,i)=>i)).filter(m=>normal||(m[0]<2)===(m[1]<2));
 function keyfor(z){return z.at.reduce((s,p)=>s|(1<<(p%cardinal)),0);}
 function canonical(z,sm){const k=keyfor(z);return sm.every(m=>z.at.reduce((s,p)=>s|(1<<m[p%cardinal]),0)>=k);}

 for(let d=4;d<=N;d++){
   if(anchors.includes(d)||d===omit||d===omit2||d%3)continue;
   const [u,j,w]=fac(d/3);
   if(2**u*3**j*5**w!==d/3||a&&j>u+w+a-1||u>6+2*(j+w))continue;
   if(w>0&&omitted.includes(d/5**w))continue;
   if(at192>=0&&u>=7&&((j===0&&w>=1&&u-6<=2*w)||(j>=1&&[2*(j+w)-1,2*(j+w)].includes(u-6))))continue;
   const options=[];
   for(const m of d===27?[[0,1]]:topMasks){
    const h=topH(m);if(d%h!==0)continue;
    const px=shape===2?32:16, r=d/h, hasX=m.some(p=>p>=2), meetsU=m[0]<2, need=(hasX?px:1)*(meetsU?3:1);
    for(const [t,l] of fact(r,5,a?a-1:v(r,3),need)){
     const hp=h*2**v(t,2);
     if(extMode===2&&d===864&&(!hasX||hp!==48||t/2**v(t,2)!==3||l!==6))continue;
     if(extMode===2&&hasX&&hp===48&&l===5**v(l,5))continue;
     if((hp===3&&d!==27&&d!==81&&v(t,3)<4)||(hp===6&&d!==18&&d!==54&&v(t,3)<3)||(hp===12&&d!==36&&v(t,3)<2)||(hp===24&&d!==72&&v(t,3)<2))continue;
     let opts=[[]];
     for(const p of m){
      const q=p>=2?eo[p-2].filter(([h])=>t%(px*h)===0&&v(t/(px*h),2)===0).map(([h,L])=>({at:L.map(i=>2*cardinal+(p-2)*E+i),t:t/(px*h),l,ext:p-2})):lowMasks.filter(m=>t%lowH(m)===0&&(normal||v(t/lowH(m),2)<=4)).map(m=>({at:m.map(i=>p*cardinal+i),t:t/lowH(m),l}));
      opts=opts.flatMap(o=>q.map(z=>[...o,z]));
     }
     options.push(...opts.filter(O=>{
  if(O.some(z=>z.ext!==undefined&&z.at.some(i=>i===2*cardinal+(at192>=0?1:0))&&extMode===1&&z.t%3!==0))return false;
  if(extMode===2&&O.some(z=>z.ext!==undefined&&(r=>r===1||[2,3,5].some(p=>p**v(r,p)===r))(z.t*z.l)))return false;
  if(m.length<2)return true;
  if(m.every(p=>p<2)){
    if(O[0].t!==O[1].t)return false;
    if(normal)return true;
    const x=O[0].at.map(i=>i%4),y=O[1].at.map(i=>i%4);
    return x.length===2?x[0]===y[0]&&x[1]===y[1]:x[0]===y[0]||(x[0]<2)!==(y[0]<2);
  }
  const u=O.find(z=>z.ext===undefined),e=O.find(z=>z.ext!==undefined);
  return !u||!e||e.at.length>1||u.at.length===1;
 }).map(O=>O.map(z=>({...z,hp,d}))));
    }
   }
   rows.push({d,options});
 }
 const BOX=6;
 const unit=[2n**BigInt(4*BOX+6)*3n**BigInt(BOX)*5n**BigInt(BOX+1),6,24,48,96,36,72,192,836*64,42,27,256,384,omit||1,omit2||1,72,a?14*3**(a-2):1,108,384,768,53504,324,288,...rows.map(o=>o.d)].map(BigInt).reduce(lcm,1n);
 // E5 minus the allowed case's family omissions and the 3-part-27 tail.
 let slack=unit/6n-5n*(unit/256n)+725n*(unit/(64n*836n));
 if(at192>=0)slack-=unit*135n/53504n;
 for(const d of [...(at192>=0?[768]:[]),24,48,96,192,36,108,144,216,384,324,288,...(f185?[72]:[]),...(omit?[omit]:[]),...(omit2?[omit2]:[]),...(a?[14*3**(a-2)]:[])])slack-=unit/BigInt(d);
 for(const r of rows)r.w=unit/BigInt(r.d);
 const lanes=Array.from({length:2*cardinal+E*extN},()=>[]), wt=n=>unit/BigInt(n);
 const sums=lanes.map(()=>0n);
 const projClasses=at192>=0?[[192,0],[96,1]]:shape===1?[[192,0],[96,0],[48,1]]:[[192,0],[96,0]];
 const bit=(u,j,w)=>(u?1:0)|(j?2:0)|(w?4:0);
 const pFlag=z=>(bit(0,v(z.t,3),v(z.t,5))<<3)|bit(v(z.l,2),v(z.l,3),v(z.l,5));
 function possibilities(u,j,w,need){
   if(u<0||j<0)return [];
   const F=new Set();
   for(let k=need;k<=j;k++)for(let q=0;q<=w;q++){
    if(u<Math.max(0,j-k-(w-q))||u>2*(j-k+w-q))continue;
    F.add((bit(0,k,q)<<3)|bit(u,j-k,w-q));
   }
   return [...F];
 }
 const tailRows=[];
 for(let j=1;j<=BOX;j++)for(let w=0;w<=BOX;w++)for(let u=4;u<=6+2*(j-1+w);u++){
  const d=2n**BigInt(u)*3n**BigInt(j)*5n**BigInt(w);
  if(d<=BigInt(N)||w&&omitted.some(m=>BigInt(m)*5n**BigInt(w)===d))continue;
  const opts=projClasses.map(([h,need])=>[BigInt(h)*wt(d),possibilities(u-v(h,2),j-1,w,need)]).filter(z=>z[1].length);
  if(opts.length)tailRows.push(opts);
 }
 const oddRemainder=15n*BigInt(projClasses.length)*(wt(4*3**BOX)+wt(4*5**(BOX+1)));
 const extCache=new Map();
 function outsideTail(zs){
   const F=[...new Set(zs.map(pFlag))].filter((x,i,A)=>!A.some(y=>x!==y&&(x&y)===y)).sort((a,b)=>a-b);
   const key=F.join(",");if(extCache.has(key))return extCache.get(key);
   let r=oddRemainder;
   for(const row of tailRows){
    const yes=row.find(([w,P])=>P.some(p=>F.every(q=>p&q)));
    if(yes)r+=yes[0];
   }
   extCache.set(key,r);return r;
 }
 function exteriorCapacity(R){
   const need=[];
   for(let e=0;e<E*extN;e++) {
    if(at192>=0&&e===at192*E)continue;
    const p=2*cardinal+e, n=unit-sums[p]-outsideTail(lanes[p]);
    if(n>0n)need.push([p,n]);
   }
   if(!need.length)return true;
   for(const r of R){
    const best=need.map(_=>0n);
    for(const O of r.options)for(const z of O)if(z.ext!==undefined) {
      const w=wt(z.t*z.l);
      for(let k=0;k<need.length;k++)if(w>best[k]&&z.at.includes(need[k][0]))best[k]=w;
    }
    for(let k=0;k<need.length;k++)need[k][1]-=best[k];
    if(need.every(x=>x[1]<=0n))return true;
   }
   return false;
 }
 const intersect=(a,b)=>gcd(a.t,b.t)===1&&gcd(a.l,b.l)===1;
 const lc=new Map();
 function local(terms,oddOnly=false){
   if(terms.length<2)return true;
   const k=(oddOnly?"odd/":"")+terms.map(z=>z.t+"."+z.l).sort().join(",");
   if(lc.has(k))return lc.get(k);
   let ok=terms.reduce((m,z)=>m+wt(z.t*z.l),0n)<=unit;
   for(let i=0;i<terms.length&&ok;i++)for(let j=0;j<i;j++)if(intersect(terms[i],terms[j])){ok=false;break;}
   if(ok){
    const anchor=terms.find(z=>z.l===1&&(z.t===2||z.t===3||z.t===4));
    if(anchor){
      const p=anchor.t, rest=terms.filter(z=>z!==anchor).sort((a,b)=>a.t*a.l-b.t*b.l);
      function shape(n,options){
        const L=Array.from({length:n},()=>[]);
        function add(i){
          if(i===rest.length)return true;
          const z=rest[i];
          for(const m of options){
            const h=n===4&&m.length===1?6:p;if(z.t%h)continue;
            for(const x of m)L[x].push({t:z.t/h,l:z.l});
            const f=m.every(x=>local(L[x],oddOnly))&&add(i+1);
            for(const x of m)L[x].pop();
            if(f)return true;
          }
          return false;
        }
        return add(0);
      }
      if(p===4){
        ok=Four.some(({n,opts})=>{
          const L=Array.from({length:n},()=>[]);
          function place(i){
            if(i===rest.length)return true;
            const z=rest[i];
            for(const [h,m] of opts)if(z.t%h===0){
              for(const x of m)L[x].push({t:z.t/h,l:z.l});
              const yes=m.every(x=>local(L[x]))&&place(i+1);
              for(const x of m)L[x].pop();
              if(yes)return true;
            }
            return false;
          }
          return place(0);
        });
      }else ok=p===2?shape(1,[[0]]):(shape(2,[[0],[1]])||!oddOnly&&shape(4,[[0],[1],[2],[3],...lowEdges]));
    }
   }
   lc.set(k,ok);return ok;
 }
 const d27=[null,null];
 const valid=o=>o.every(z=>{
  if((z.hp===3&&z.d!==27||z.hp===6&&z.d!==18||z.hp===12&&z.d!==36)&&z.at[0]<2*cardinal){
   const k=d27[Math.floor(z.at[0]/cardinal)];
   if(k!==null&&(keyfor(z)&k)!==keyfor(z))return false;
  }
  return z.at.every(p=>sums[p]+wt(z.t*z.l)<=unit&&local([...lanes[p],z],z.ext!==undefined));
 });
 let nodes=0;
 function dfs(rr,s,path,maps){
   if(++nodes>cap)throw Error(JSON.stringify({cap:true,nodes,path}));
   if(s<0n)return;
   let cand=null,score=Infinity;
   const left=[];
   for(const r of rr) {
     if(!r.options.length){
       if(forced.has(r.d))return;
       s-=r.w;
     }else left.push(r);
   }
   if(s<0n)return;
   if(!exteriorCapacity(left))return;
   if(!left.length)throw Error(JSON.stringify({open:true,path,slack:Number(s)/Number(unit)}));
   for(const r of left){
     const q=(r.options.length+1)*r.d*(forced.has(r.d)||r.w>s?1:1e6);
     if(q<score){score=q;cand=r;}
   }
   const rest=left.filter(x=>x!==cand);
   if(!forced.has(cand.d)&&cand.w<=s)dfs(rest,s-cand.w,path,maps);
   for(const o of cand.options){
     if(!valid(o))continue;
     const u=o.filter(z=>z.ext===undefined),ext=o.filter(z=>z.ext!==undefined);
     const jkey=(m)=>u.reduce((s,z)=>s|z.at.reduce((r,p)=>r|(1<<(Math.floor(p/cardinal)*cardinal+(m?m[p%cardinal]:p%cardinal))),0),0);
     if(ext.some(z=>maps[2+z.ext].some(m=>eKey(z,m)<eKey(z))))continue;
     if(normal?u.some(z=>!canonical(z,maps[Math.floor(z.at[0]/cardinal)])):maps[0].some(m=>jkey(m)<jkey(null)))continue;
     const next=maps.slice();
     if(normal)for(const z of u){
       const k=keyfor(z), side=Math.floor(z.at[0]/cardinal);
       next[side]=next[side].filter(m=>z.at.reduce((s,p)=>s|(1<<m[p%cardinal]),0)===k);
     }
     if(!normal)next[0]=next[0].filter(m=>jkey(m)===jkey(null));
     for(const z of ext)next[2+z.ext]=next[2+z.ext].filter(m=>eKey(z,m)===eKey(z));
     if(cand.d===27)for(const z of o)d27[Math.floor(z.at[0]/cardinal)]=keyfor(z);
     for(const z of o)for(const p of z.at){lanes[p].push(z);sums[p]+=wt(z.t*z.l);}
     dfs(rest.map(r=>({...r,options:r.options.filter(valid)})),s,[...path,[cand.d,o.map(z=>[z.at,z.t,z.l])]],next);
     for(const z of o)for(const p of z.at){lanes[p].pop();sums[p]-=wt(z.t*z.l);}
     if(cand.d===27)d27.fill(null);
   }
 }
 if([...forced].some(d=>!rows.some(r=>r.d===d)))throw Error("missing mandatory row");
 dfs(rows,slack,[],[graphMaps,graphMaps,...es]);return nodes;
}



for(const [at,shape,mode] of [[-1,2,1],[-1,1,1],[-1,1,2],[0,1,1],[0,2,1]])for(const normal of [true,false]){
 const n=check(normal,shape,1750,216,0,100000,[36,54,72,81,108,144,...mode===2?[864]:[]],true,at<0?192:0,0,at,mode);
 console.log([at,shape,mode,normal,n]);
}
