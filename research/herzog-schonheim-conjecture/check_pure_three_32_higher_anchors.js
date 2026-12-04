// Node.js, no dependencies. Three exact pure-three anchor tests.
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

function noHigher(N,has48=false,cap=150000) {
 const forced=new Set([6,9,12,18,24,...(has48?[48]:[])]);
 const removed=[3,6,12,24,...(has48?[48]:[])], rows=[];
 const fact=(r,need)=>{
  const u=v(r,2),j=v(r,3),w=v(r,5),out=[];
  for(let x=0;x<=Math.min(u,4);x++)for(let y=0;y<=j;y++)for(let z=0;z<=w;z++){
   const t=2**x*3**y*5**z,b=j-y,c=w-z,i=u-x;
   if(t%need===0&&Math.max(0,b-c)<=i&&i<=2*(b+c))out.push([t,r/t]);
  }
  return out;
 };
 const lowEdges=[[0,2],[0,3],[1,2],[1,3]];
 const topMasks=[[0],[1],[2],[3],...lowEdges];
 for(let d=4;d<=N;d++){
   if(d%3||(!has48&&d===48)||d>=27&&3**v(d,3)===d)continue;
   const q=d/3,u=v(q,2),j=v(q,3),w=v(q,5);
   if(2**u*3**j*5**w!==q||u>5+2*(j+w)||w>0&&removed.includes(d/5**w))continue;
   const opts=[];
   for(const m of d===27?[[0,2]]:topMasks){
    const h=m.length===1?6:3;
    if(d%h)continue;
    for(const [t,l] of fact(d/h,d!==27&&m.some(p=>p===0||p===2)?3:1))opts.push({m,t,l});
   }
   rows.push({d,opts});
 }
 const unit=[96,32*836,24,12,36,18,192,...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=n=>unit/BigInt(n);
 const slack=wt(6)-5n*wt(128)+725n*wt(32*836)-wt(24)-wt(48)-wt(96)-wt(18)-(has48?wt(192):wt(48));
 for(const r of rows)r.w=wt(r.d);
 const lanes=Array.from({length:4},()=>[]);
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

 const valid=o=>o.m.every(p=>local([...lanes[p],o]));
 let nodes=0;
 function dfs(rr,s,path){
  if(++nodes>cap)throw Error(JSON.stringify({cap:true,path}));
  const left=[];
  for(const r of rr){if(!r.opts.length){if(forced.has(r.d))return;s-=r.w;}else left.push(r);}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const cand=left.reduce((x,y)=>score(x)<=score(y)?x:y);
  function score(r){return (r.opts.length+1)*r.d*(forced.has(r.d)||r.w>s?1:1e6);}
  const rest=left.filter(x=>x!==cand);
  if(!forced.has(cand.d)&&cand.w<=s)dfs(rest,s-cand.w,path);
  for(const o of cand.opts){
   for(const p of o.m)lanes[p].push(o);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(valid)})),s,[...path,[cand.d,o]]);
   for(const p of o.m)lanes[p].pop();
  }
 }
 dfs(rows,slack,[]);return nodes;
}
function no48(N,mode=0,cap=150000) {
 const forced=new Set([6,9,12,18,24,27]);
 const removed=[3,6,9,12,24], rows=[];
 const fact=(r,need)=>{
  const u=v(r,2),j=v(r,3),w=v(r,5),out=[];
  for(let x=0;x<=Math.min(u,4);x++)for(let y=0;y<=j;y++)for(let z=0;z<=w;z++){
   const t=2**x*3**y*5**z,b=j-y,c=w-z,i=u-x;
   if(t%need===0&&Math.max(0,b-c)<=i&&i<=2*(b+c))out.push([t,r/t]);
  }
  return out;
 };
 const lowEdges=[[0,2],[0,3],[1,2],[1,3]];
 const topMasks=[[0],[1],[2],[3],...lowEdges];
 for(let d=4;d<=N;d++){
   if(d%3||d===48)continue;
   const q=d/3,u=v(q,2),j=v(q,3),w=v(q,5);
   if(2**u*3**j*5**w!==q||u>5+2*(j+w)||w>0&&removed.includes(d/5**w))continue;
   const opts=[];
   for(const m of d===27?[[0,2]]:topMasks){
    const h=m.length===1?6:3;
    if(d%h)continue;
    for(const [t,l] of fact(d/h,d!==27&&m.some(p=>p===0||p===2)?3:1))opts.push({m,t,l});
   }
   rows.push({d,opts});
 }
 const unit=[96,32*836,24,12,36,...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=n=>unit/BigInt(n);
 const slack=wt(6)-5n*wt(128)+725n*wt(32*836)-wt(24)-2n*wt(48)-wt(96)-wt(36);
 for(const r of rows)r.w=wt(r.d);
 const lanes=Array.from({length:4},()=>[]);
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

 const valid=o=>o.m.every(p=>local([...lanes[p],o]));
 let nodes=0;
 function dfs(rr,s,path){
  if(++nodes>cap)throw Error(JSON.stringify({cap:true,path}));
  const left=[];
  for(const r of rr){if(!r.opts.length){if(forced.has(r.d))return;s-=r.w;}else left.push(r);}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const cand=left.reduce((x,y)=>score(x)<=score(y)?x:y);
  function score(r){return (r.opts.length+1)*r.d*(forced.has(r.d)||r.w>s?1:1e6);}
  const rest=left.filter(x=>x!==cand);
  if(!forced.has(cand.d)&&cand.w<=s)dfs(rest,s-cand.w,path);
  for(const o of cand.opts){
   for(const p of o.m)lanes[p].push(o);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(valid)})),s,[...path,[cand.d,o]]);
   for(const p of o.m)lanes[p].pop();
  }
 }
 dfs(rows,slack,[]);return nodes;
}

console.log('no higher power (48 absent):',noHigher(550,false));
console.log('no higher power (48 present):',noHigher(550,true));
console.log('48 absent:',no48(900));
function no27(N,omit27=false,cap=150000) {
 const forced=new Set([6,9,12,18,24,48,omit27?81:27]);
 const removed=[3,6,9,12,24,48], rows=[];
 const fact=(r,need)=>{
  const u=v(r,2),j=v(r,3),w=v(r,5),out=[];
  for(let x=0;x<=Math.min(u,4);x++)for(let y=0;y<=j;y++)for(let z=0;z<=w;z++){
   const t=2**x*3**y*5**z,b=j-y,c=w-z,i=u-x;
   if(t%need===0&&Math.max(0,b-c)<=i&&i<=2*(b+c))out.push([t,r/t]);
  }
  return out;
 };
 const lowEdges=[[0,2],[0,3],[1,2],[1,3]];
 const topMasks=[[0],[1],[2],[3],...lowEdges];
 for(let d=4;d<=N;d++){
   if(d%3||omit27&&d===27)continue;
   const q=d/3,u=v(q,2),j=v(q,3),w=v(q,5);
   if(2**u*3**j*5**w!==q||u>5+2*(j+w)||w>0&&removed.includes(d/5**w))continue;
   const opts=[];
   for(const m of d===(omit27?81:27)?[[0,2]]:topMasks){
    const h=m.length===1?6:3;
    if(d%h)continue;
    for(const [t,l] of fact(d/h,d!==27&&m.some(p=>p===0||p===2)?3:1))opts.push({m,t,l});
   }
   rows.push({d,opts});
 }
 const unit=[96,32*836,24,12,36,192,27,...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=n=>unit/BigInt(n);
 const slack=wt(6)-5n*wt(128)+725n*wt(32*836)-wt(24)-wt(48)-wt(96)-wt(192)-wt(36)-(omit27?wt(27):0n);
 for(const r of rows)r.w=wt(r.d);
 const lanes=Array.from({length:4},()=>[]);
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

 const valid=o=>o.m.every(p=>local([...lanes[p],o]));
 let nodes=0;
 function dfs(rr,s,path){
  if(++nodes>cap)throw Error(JSON.stringify({cap:true,path}));
  const left=[];
  for(const r of rr){if(!r.opts.length){if(forced.has(r.d))return;s-=r.w;}else left.push(r);}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const cand=left.reduce((x,y)=>score(x)<=score(y)?x:y);
  function score(r){return (r.opts.length+1)*r.d*(forced.has(r.d)||r.w>s?1:1e6);}
  const rest=left.filter(x=>x!==cand);
  if(!forced.has(cand.d)&&cand.w<=s)dfs(rest,s-cand.w,path);
  for(const o of cand.opts){
   for(const p of o.m)lanes[p].push(o);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(valid)})),s,[...path,[cand.d,o]]);
   for(const p of o.m)lanes[p].pop();
  }
 }
 dfs(rows,slack,[]);return nodes;
}

console.log('27 absent:',no27(900,true));
