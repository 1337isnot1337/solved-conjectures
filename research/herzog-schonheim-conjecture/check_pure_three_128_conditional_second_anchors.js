undefinedfunction no36(normal,shape,N,omit=0,a=0,cap=220000,force=[],f185=false,omit2=0) {
 const rows=[],forced=new Set([18,27,...force]);
 const omitted=[3,6,9,12,24,...(f185?[18]:[])];
 const anchors=[3,6,9,12,24];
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
   if(anchors.includes(d)||d===48||d===omit||d===omit2||d%3)continue;
   const [u,j,w]=fac(d/3);
   if(2**u*3**j*5**w!==d/3||a&&j>u+w+a-1||u>7+2*(j+w))continue;
   if(w>0&&omitted.includes(d/5**w))continue;
   const options=[];
   for(const m of d===27?[[0,1]]:topMasks){
    const h=topH(m);if(d%h!==0)continue;
    const px=shape===2?8:4, r=d/h, hasX=m.some(p=>p>=2), meetsU=m[0]<2, need=(hasX?px:1)*(meetsU?3:1);
    for(const [t,l] of fact(r,6,a?a-1:v(r,3),need)){
     let opts=[[]];
     for(const p of m){
      const q=p>=2?[{at:[2*cardinal+p-2],t:t/px,l}]:lowMasks.filter(m=>t%lowH(m)===0&&(normal||v(t/lowH(m),2)<=5)).map(m=>({at:m.map(i=>p*cardinal+i),t:t/lowH(m),l}));
      opts=opts.flatMap(o=>q.map(z=>[...o,z]));
     }
     options.push(...opts.filter(O=>!(m.length===2&&m.every(p=>p<2))||(O[0].t===O[1].t&&(normal||(O[0].at.length===2?keyfor(O[0])===keyfor(O[1]):keyfor(O[0])===keyfor(O[1])||(O[0].at[0]%4<2)!==(O[1].at[0]%4<2))))));
    }
   }
   rows.push({d,options});
 }
 const unit=[6,24,48,96,36,72,192,836*128,42,27,512,omit||1,omit2||1,72,a?14*3**(a-2):1,...rows.map(o=>o.d)].map(BigInt).reduce(lcm,1n);
 // E5 minus the allowed case's family omissions and the 3-part-27 tail.
 let slack=unit/6n-5n*(unit/512n)+725n*(unit/(128n*836n));
 for(const d of [24,48,96,36,...(f185?[72]:[]),...(omit?[omit]:[]),...(omit2?[omit2]:[]),...(a?[14*3**(a-2)]:[])])slack-=unit/BigInt(d);
 for(const r of rows)r.w=unit/BigInt(r.d);
 const lanes=Array.from({length:2*cardinal+(shape===2?2:1)},()=>[]), wt=n=>unit/BigInt(n);
 const sums=lanes.map(()=>0n);
 const intersect=(a,b)=>gcd(a.t,b.t)===1&&gcd(a.l,b.l)===1;
 const lc=new Map();
 function local(terms){
   if(terms.length<2)return true;
   const k=terms.map(z=>z.t+"."+z.l).sort().join(",");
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
            const f=m.every(x=>local(L[x]))&&add(i+1);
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
      }else ok=p===2?shape(1,[[0]]):(shape(2,[[0],[1]])||shape(4,[[0],[1],[2],[3],...lowEdges]));
    }
   }
   lc.set(k,ok);return ok;
 }
 const valid=o=>o.every(z=>z.at.every(p=>sums[p]+wt(z.t*z.l)<=unit&&local([...lanes[p],z])));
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
   if(!left.length)throw Error(JSON.stringify({open:true,path,slack:Number(s)/Number(unit)}));
   for(const r of left){
     const q=(r.options.length+1)*r.d*(forced.has(r.d)||r.w>s?1:1e6);
     if(q<score){score=q;cand=r;}
   }
   const rest=left.filter(x=>x!==cand);
   if(!forced.has(cand.d)&&cand.w<=s)dfs(rest,s-cand.w,path,maps);
   for(const o of cand.options){
     const next=maps.slice();
     let skip=false;
     for(const z of o)if(z.at[0]<2*cardinal){
       const k=keyfor(z), side=Math.floor(z.at[0]/cardinal);
       if(!canonical(z,next[side])){skip=true;break;}
       const f=m=>z.at.reduce((s,p)=>s|(1<<m[p%cardinal]),0)===k;
       if(normal)next[side]=next[side].filter(f);else next[0]=next[1]=next[0].filter(f);
     }
     if(skip)continue;
     for(const z of o)for(const p of z.at){lanes[p].push(z);sums[p]+=wt(z.t*z.l);}
     dfs(rest.map(r=>({...r,options:r.options.filter(valid)})),s,[...path,[cand.d,o.map(z=>[z.at,z.t,z.l])]],next);
     for(const z of o)for(const p of z.at){lanes[p].pop();sums[p]-=wt(z.t*z.l);}
   }
 }
 if([...forced].some(d=>!rows.some(r=>r.d===d)))throw Error("missing mandatory row");
 dfs(rows,slack,[],[graphMaps,graphMaps]);return nodes;
}



console.log("without 48 or 27",no48(1300,true,150000));
for(const sh of [1,2])for(const n of [true,false])console.log("with 48, without 27",sh,n,no27(n,sh,1300,27,0,200000));
for(const sh of [1,2])for(const n of [true,false])console.log("without 48 or 36",sh,n,no36(n,sh,1300,48,0,250000,[54],false,36));
for(const sh of [1,2])console.log("without 48, with 36, normal lower",sh,no36(true,sh,1300,48,0,250000,[36],true));

function no37(normal,shape,N,omit=0,a=0,cap=220000,force=[],f185=false,omit2=0) {
 const rows=[],forced=new Set([18,27,...force]);
 const omitted=[3,6,9,12,24,48,...(f185?[18]:[])];
 const anchors=[3,6,9,12,24,48];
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
   if(2**u*3**j*5**w!==d/3||a&&j>u+w+a-1||u>7+2*(j+w))continue;
   if(w>0&&omitted.includes(d/5**w))continue;
   const options=[];
   for(const m of d===27?[[0,1]]:topMasks){
    const h=topH(m);if(d%h!==0)continue;
    const px=shape===2?16:8, r=d/h, hasX=m.some(p=>p>=2), meetsU=m[0]<2, need=(hasX?px:1)*(meetsU?3:1);
    for(const [t,l] of fact(r,6,a?a-1:v(r,3),need)){
     let opts=[[]];
     for(const p of m){
      const q=p>=2?[{at:[2*cardinal+p-2],t:t/px,l}]:lowMasks.filter(m=>t%lowH(m)===0&&(normal||v(t/lowH(m),2)<=5)).map(m=>({at:m.map(i=>p*cardinal+i),t:t/lowH(m),l}));
      opts=opts.flatMap(o=>q.map(z=>[...o,z]));
     }
     options.push(...opts.filter(O=>!(m.length===2&&m.every(p=>p<2))||(O[0].t===O[1].t&&(normal||(O[0].at.length===2?keyfor(O[0])===keyfor(O[1]):keyfor(O[0])===keyfor(O[1])||(O[0].at[0]%4<2)!==(O[1].at[0]%4<2))))));
    }
   }
   rows.push({d,options});
 }
 const unit=[6,24,48,96,36,72,192,836*128,42,27,512,omit||1,omit2||1,72,a?14*3**(a-2):1,...rows.map(o=>o.d)].map(BigInt).reduce(lcm,1n);
 // E5 minus the allowed case's family omissions and the 3-part-27 tail.
 let slack=unit/6n-5n*(unit/512n)+725n*(unit/(128n*836n));
 for(const d of [24,48,96,192,36,...(f185?[72]:[]),...(omit?[omit]:[]),...(omit2?[omit2]:[]),...(a?[14*3**(a-2)]:[])])slack-=unit/BigInt(d);
 for(const r of rows)r.w=unit/BigInt(r.d);
 const lanes=Array.from({length:2*cardinal+(shape===2?2:1)},()=>[]), wt=n=>unit/BigInt(n);
 const sums=lanes.map(()=>0n);
 const intersect=(a,b)=>gcd(a.t,b.t)===1&&gcd(a.l,b.l)===1;
 const lc=new Map();
 function local(terms){
   if(terms.length<2)return true;
   const k=terms.map(z=>z.t+"."+z.l).sort().join(",");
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
            const f=m.every(x=>local(L[x]))&&add(i+1);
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
      }else ok=p===2?shape(1,[[0]]):(shape(2,[[0],[1]])||shape(4,[[0],[1],[2],[3],...lowEdges]));
    }
   }
   lc.set(k,ok);return ok;
 }
 const valid=o=>o.every(z=>z.at.every(p=>sums[p]+wt(z.t*z.l)<=unit&&local([...lanes[p],z])));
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
   if(!left.length)throw Error(JSON.stringify({open:true,path,slack:Number(s)/Number(unit)}));
   for(const r of left){
     const q=(r.options.length+1)*r.d*(forced.has(r.d)||r.w>s?1:1e6);
     if(q<score){score=q;cand=r;}
   }
   const rest=left.filter(x=>x!==cand);
   if(!forced.has(cand.d)&&cand.w<=s)dfs(rest,s-cand.w,path,maps);
   for(const o of cand.options){
     const next=maps.slice();
     let skip=false;
     for(const z of o)if(z.at[0]<2*cardinal){
       const k=keyfor(z), side=Math.floor(z.at[0]/cardinal);
       if(!canonical(z,next[side])){skip=true;break;}
       const f=m=>z.at.reduce((s,p)=>s|(1<<m[p%cardinal]),0)===k;
       if(normal)next[side]=next[side].filter(f);else next[0]=next[1]=next[0].filter(f);
     }
     if(skip)continue;
     for(const z of o)for(const p of z.at){lanes[p].push(z);sums[p]+=wt(z.t*z.l);}
     dfs(rest.map(r=>({...r,options:r.options.filter(valid)})),s,[...path,[cand.d,o.map(z=>[z.at,z.t,z.l])]],next);
     for(const z of o)for(const p of z.at){lanes[p].pop();sums[p]-=wt(z.t*z.l);}
   }
 }
 if([...forced].some(d=>!rows.some(r=>r.d===d)))throw Error("missing mandatory row");
 dfs(rows,slack,[],[graphMaps,graphMaps]);return nodes;
}




for(const sh of [1,2])for(const n of [true,false]){
 console.log("with 48, without 36 or 72",sh,n,no37(n,sh,1300,36,0,250000,[],false,72));
 console.log("with 48 and 72, without 36",sh,n,no37(n,sh,1450,36,0,250000,[72],true));
}
