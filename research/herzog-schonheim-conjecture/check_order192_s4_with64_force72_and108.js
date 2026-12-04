// Two separate full-tail omission checks.
{
// Node.js; exact pure-two reductions at quotient 2-part 64.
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


const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const v=(n,p)=>n%p?0:1+v(n/p,p);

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

const fiber=gp.map((_,i)=>Math.min(...v4.map(k=>mul[i][k])));
function check(M,A,omit,N=600,raw=false,must=[],cap=120000,lines=[],filter=()=>true,extra=[],noHall=false,sparse={}) {
 const {n,cs,bs}=catalog(M);
 const rows=[], forced=new Set(must);
 const ghost=sparse.ghost?[...cs[6]].find(m=>!(m&A)):0n;
 
 for(let d=4;d<=N;d+=2){
  if(d===4||d===omit||extra.includes(d)||lines.some(m=>v(d,5)>0&&d/5**v(d,5)===m)||!filter(d,0,0,0))continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||u>6+2*(j+w)||(u===1&&j===0&&w>0))continue;
  if(![4,6,8,16,32,64].includes(d)&&!(u>=1&&j>=1&&u<=4+2*(j+w)||u>=sparse.hp&&u<=6+2*(j+w)))continue;
  const opts=[];
  for(const h of Object.keys(cs).map(Number).filter(h=>h%2===0)){
   if(d%h)continue;
   const r=d/h,b=v(r,2),c=v(r,3),f=v(r,5);
   for(let x=0;x<=Math.min(6-v(n,2),b);x++)for(let y=0;y<=c;y++)for(let z=0;z<=f;z++){
    const u=b-x,v=c-y,w=f-z,t=2**x*3**y*5**z;
    if(u<Math.max(0,v-w)||u>2*(v+w))continue;
    for(const mask of cs[h]??[])if(!(mask&A)&&(!(mask&ghost)||d%5===0)&&filter(d,h,t,r/t)){
 const at=bs.map((z,k)=>mask&z?k:-1).filter(k=>k>=0);
 const hp=h*2**x;if(hp===6&&d!==6&&t%3!==0)continue; const settled=[4,6,8,16,32,64].includes(d);
 const sz=hp%3===0?0:hp;
 if(!settled && sz && sz<2**sparse.hp)continue;
 if(!settled && sz && sparse.exhaust && at.some(i=>even(gp[i])))continue;
 if(sparse.exhaust&&[32,64].includes(d)&&d>sparse.exhaust&&at.some(i=>even(gp[i])))continue;
 if(d===sparse.exhaust && at.some(i=>!even(gp[i])))continue;
 if(d===64&&sparse.y64&&sparse.exhaust===64&&at.some(i=>!even(gp[i])))continue;
 if(!settled&&sz&&sparse.onlyContained&&at.some(i=>even(gp[i]))&&at.some(i=>!even(gp[i]))&&sz<2**sparse.cross)continue;
 if(!settled&&sz&&sparse.onlyContained&&!(at.some(i=>even(gp[i]))&&at.some(i=>!even(gp[i])))&&sz<2**sparse.contained)continue;
 const cnt=new Map();for(const i of at)cnt.set(fiber[i],(cnt.get(fiber[i])||0)+1);
 const footprint=[...cnt].map(([hip,k])=>[hip,k*8/2**x]); 
 if((hp===12&&d!==12||hp===24&&d!==24||sparse.y64&&hp===48&&d!==48)&&t%3!==0)continue;
 opts.push({mask,at,t,l:r/t,d,footprint,hp,pt:8/2**x,odd:t/2**x});
}
   }
  }
  rows.push({d,opts});
 }
 const unit=[2,4,8,836*32*96,omit||1,...extra,...lines.map(m=>4*m),...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=r=>unit/BigInt(r), w=j=>15n*wt(4)+2175n*wt(836*2**j)-15n*wt(4*2**j),slack0=(sparse.hp===4?(wt(4)+wt(8)+w(5)/6n+w(2)/24n):sparse.hp===5?(wt(4)+wt(8)+wt(16)+w(5)/6n+w(1)/48n):(wt(4)+wt(8)+wt(16)+wt(32)+w(5)/6n+w(0)/96n))-(omit?wt(omit):0n)-lines.reduce((s,m)=>s+wt(4*m),0n)-extra.reduce((s,m)=>s+wt(m),0n)-unit;
 for(const r of rows)r.w=wt(r.d);
 const lanes=Array.from({length:n},()=>[]);
 const intersect=(a,b)=>gcd(a.t,b.t)===1&&gcd(a.l,b.l)===1;
 const lowEdges=[[0,2],[0,3],[1,2],[1,3]];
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


 const is3arm=o=>o.d!==6&&o.hp===6;
 const armOk=(o,arm)=>!arm||(is3arm(o)?o.mask===arm:(o.hp===12&&o.d!==12||o.hp===24&&o.d!==24||sparse.y64&&o.hp===48&&o.d!==48)?(o.mask&arm)!==0n:true);
 const fit=Z=>{
  // Z's last row is new, and older rows already passed this condition.
  const a=Z.at(-1);
  const cmp=(x,y)=>gcd(x.odd,y.odd)===1&&gcd(x.l,y.l)===1;
  function clique(C,slack){
   if(C.reduce((sum,v)=>sum+v.pt,0)<=slack)return true;
   for(let j=0;j<C.length;j++)if(C[j].pt>slack||!clique(C.slice(j+1).filter(x=>cmp(x,C[j])),slack-C[j].pt))return false;
   return true;
  }
  return clique(Z.slice(0,-1).filter(x=>cmp(x,a)),8-a.pt);
 };
 const orig=bs.map((z,i)=>z&A?i:-1).filter(i=>i>=0), maps=orig.flatMap(i=>orig.filter(j=>even(gp[i])===even(gp[j])).map(j=>bs.map((_,k)=>bs[M[M[i][k]][j]])));
 const mapMask=(o,m)=>o.at.reduce((s,i)=>s|m[i],0n);
 let nodes=0;
 const remaining=Array(24).fill(24), anchor=o=>o.odd===1&&o.l===1;
 function footprints(o,arm) {
  return o.footprint.every(([f,k])=>{
     const debit=arm&&o.odd%3!==0?8*bs.filter((b,i)=>(b&arm)!==0n&&fiber[i]===f).length:0;
     return k+debit<=remaining[f];
  });
 }
 function dfs(rr,s,path,sym,arm=0n) {
  if(++nodes>cap)throw Error(JSON.stringify({cap,nodes,path}));
  const left=[];
  for(const r of rr)if(r.opts.length)left.push(r);else{if(forced.has(r.d))return;s-=r.w;}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const score=r=>(r.opts.length+1)*r.d*(r.w>s||forced.has(r.d)?1:1e6);
  const r=left.reduce((a,b)=>score(a)<=score(b)?a:b),rest=left.filter(x=>x!==r);
  if(r.w<=s&&!forced.has(r.d))dfs(rest,s-r.w,path,sym,arm);
  for(const o of r.opts)if(armOk(o,arm)&&footprints(o,arm)&&sym.every(m=>mapMask(o,m)>=o.mask)){
   if(anchor(o))for(const [f,k] of o.footprint)remaining[f]-=k;
   for(const z of o.at)lanes[z].push(o);
   const nextArm=arm||(is3arm(o)?o.mask:0n);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(o=>armOk(o,nextArm)&&footprints(o,nextArm)&&o.at.every(p=>{const Z=[...lanes[p],o];return fit(Z)&&local(Z);}))})),s,[...path,[r.d,o.t,o.l,o.at]],sym.filter(m=>mapMask(o,m)===o.mask),nextArm);
   for(const z of o.at)lanes[z].pop();
   if(anchor(o))for(const [f,k] of o.footprint)remaining[f]+=k;
  }
 }
 dfs(rows,slack0,[],maps.filter(m=>!ghost||bs.reduce((s,b,i)=>s|(b&ghost?m[i]:0n),0n)===ghost));return nodes;
}

for(const shape of [[8,8,8],[4,8,8],[4,4,8],[4,4,4]]){
 const [a,b,c]=shape,ex=a===8?8:b===8?16:c===8?32:64;
 const n=check(B[0],anchors[0],72,950,false,[6,8,12,16,18,24,32,36,48,54,64,96],55000,[6,12,18,24,36,48],
   (d,h,t,l)=>!h||(d!==8||h===a)&&(d!==16||h===b)&&(d!==32||h===c)&&(d!==64||h===8)&&(d!==108||h*2**v(t,2)===12&&t/2**v(t,2)===9&&l===1),
   [],false,{hp:6,exhaust:ex,onlyContained:false,cross:5,contained:6,y64:true});
 console.log([shape,n]);
}
}
{
// Node.js; exact pure-two reductions at quotient 2-part 64.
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


const gcd=(a,b)=>b?gcd(b,a%b):a;
const lcm=(a,b)=>a/gcd(a,b)*b;
const v=(n,p)=>n%p?0:1+v(n/p,p);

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

const fiber=gp.map((_,i)=>Math.min(...v4.map(k=>mul[i][k])));
function check(M,A,omit,N=600,raw=false,must=[],cap=120000,lines=[],filter=()=>true,extra=[],noHall=false,sparse={}) {
 const {n,cs,bs}=catalog(M);
 const rows=[], forced=new Set(must);
 const ghost=sparse.ghost?[...cs[6]].find(m=>!(m&A)):0n;
 
 for(let d=4;d<=N;d+=2){
  if(d===4||d===omit||extra.includes(d)||lines.some(m=>v(d,5)>0&&d/5**v(d,5)===m)||!filter(d,0,0,0))continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||u>6+2*(j+w)||(u===1&&j===0&&w>0))continue;
  if(![4,6,8,16,32,64].includes(d)&&!(u>=1&&j>=1&&u<=4+2*(j+w)||u>=sparse.hp&&u<=6+2*(j+w)))continue;
  const opts=[];
  for(const h of Object.keys(cs).map(Number).filter(h=>h%2===0)){
   if(d%h)continue;
   const r=d/h,b=v(r,2),c=v(r,3),f=v(r,5);
   for(let x=0;x<=Math.min(6-v(n,2),b);x++)for(let y=0;y<=c;y++)for(let z=0;z<=f;z++){
    const u=b-x,v=c-y,w=f-z,t=2**x*3**y*5**z;
    if(u<Math.max(0,v-w)||u>2*(v+w))continue;
    for(const mask of cs[h]??[])if(!(mask&A)&&(!(mask&ghost)||d%5===0)&&filter(d,h,t,r/t)){
 const at=bs.map((z,k)=>mask&z?k:-1).filter(k=>k>=0);
 const hp=h*2**x;if(hp===6&&d!==6&&t%3!==0)continue; const settled=[4,6,8,16,32,64].includes(d);
 const sz=hp%3===0?0:hp;
 if(!settled && sz && sz<2**sparse.hp)continue;
 if(!settled && sz && sparse.exhaust && at.some(i=>even(gp[i])))continue;
 if(sparse.exhaust&&[32,64].includes(d)&&d>sparse.exhaust&&at.some(i=>even(gp[i])))continue;
 if(d===sparse.exhaust && at.some(i=>!even(gp[i])))continue;
 if(d===64&&sparse.y64&&sparse.exhaust===64&&at.some(i=>!even(gp[i])))continue;
 if(!settled&&sz&&sparse.onlyContained&&at.some(i=>even(gp[i]))&&at.some(i=>!even(gp[i]))&&sz<2**sparse.cross)continue;
 if(!settled&&sz&&sparse.onlyContained&&!(at.some(i=>even(gp[i]))&&at.some(i=>!even(gp[i])))&&sz<2**sparse.contained)continue;
 const cnt=new Map();for(const i of at)cnt.set(fiber[i],(cnt.get(fiber[i])||0)+1);
 const footprint=[...cnt].map(([hip,k])=>[hip,k*8/2**x]); 
 if((hp===12&&d!==12||hp===24&&d!==24||sparse.y64&&hp===48&&d!==48)&&t%3!==0)continue;
 opts.push({mask,at,t,l:r/t,d,footprint,hp,pt:8/2**x,odd:t/2**x});
}
   }
  }
  rows.push({d,opts});
 }
 const unit=[2,4,8,836*32*96,omit||1,...extra,...lines.map(m=>4*m),...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=r=>unit/BigInt(r), w=j=>15n*wt(4)+2175n*wt(836*2**j)-15n*wt(4*2**j),slack0=(sparse.hp===4?(wt(4)+wt(8)+w(5)/6n+w(2)/24n):sparse.hp===5?(wt(4)+wt(8)+wt(16)+w(5)/6n+w(1)/48n):(wt(4)+wt(8)+wt(16)+wt(32)+w(5)/6n+w(0)/96n))-(omit?wt(omit):0n)-lines.reduce((s,m)=>s+wt(4*m),0n)-extra.reduce((s,m)=>s+wt(m),0n)-unit;
 for(const r of rows)r.w=wt(r.d);
 const lanes=Array.from({length:n},()=>[]);
 const intersect=(a,b)=>gcd(a.t,b.t)===1&&gcd(a.l,b.l)===1;
 const lowEdges=[[0,2],[0,3],[1,2],[1,3]];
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


 const is3arm=o=>o.d!==6&&o.hp===6;
 const armOk=(o,arm)=>!arm||(is3arm(o)?o.mask===arm:(o.hp===12&&o.d!==12||o.hp===24&&o.d!==24||sparse.y64&&o.hp===48&&o.d!==48)?(o.mask&arm)!==0n:true);
 const fit=Z=>{
  // Z's last row is new, and older rows already passed this condition.
  const a=Z.at(-1);
  const cmp=(x,y)=>gcd(x.odd,y.odd)===1&&gcd(x.l,y.l)===1;
  function clique(C,slack){
   if(C.reduce((sum,v)=>sum+v.pt,0)<=slack)return true;
   for(let j=0;j<C.length;j++)if(C[j].pt>slack||!clique(C.slice(j+1).filter(x=>cmp(x,C[j])),slack-C[j].pt))return false;
   return true;
  }
  return clique(Z.slice(0,-1).filter(x=>cmp(x,a)),8-a.pt);
 };
 const orig=bs.map((z,i)=>z&A?i:-1).filter(i=>i>=0), maps=orig.flatMap(i=>orig.filter(j=>even(gp[i])===even(gp[j])).map(j=>bs.map((_,k)=>bs[M[M[i][k]][j]])));
 const mapMask=(o,m)=>o.at.reduce((s,i)=>s|m[i],0n);
 let nodes=0;
 const remaining=Array(24).fill(24), anchor=o=>o.odd===1&&o.l===1;
 function footprints(o,arm) {
  return o.footprint.every(([f,k])=>{
     const debit=arm&&o.odd%3!==0?8*bs.filter((b,i)=>(b&arm)!==0n&&fiber[i]===f).length:0;
     return k+debit<=remaining[f];
  });
 }
 function dfs(rr,s,path,sym,arm=0n) {
  if(++nodes>cap)throw Error(JSON.stringify({cap,nodes,path}));
  const left=[];
  for(const r of rr)if(r.opts.length)left.push(r);else{if(forced.has(r.d))return;s-=r.w;}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const score=r=>(r.opts.length+1)*r.d*(r.w>s||forced.has(r.d)?1:1e6);
  const r=left.reduce((a,b)=>score(a)<=score(b)?a:b),rest=left.filter(x=>x!==r);
  if(r.w<=s&&!forced.has(r.d))dfs(rest,s-r.w,path,sym,arm);
  for(const o of r.opts)if(armOk(o,arm)&&footprints(o,arm)&&sym.every(m=>mapMask(o,m)>=o.mask)){
   if(anchor(o))for(const [f,k] of o.footprint)remaining[f]-=k;
   for(const z of o.at)lanes[z].push(o);
   const nextArm=arm||(is3arm(o)?o.mask:0n);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(o=>armOk(o,nextArm)&&footprints(o,nextArm)&&o.at.every(p=>{const Z=[...lanes[p],o];return fit(Z)&&local(Z);}))})),s,[...path,[r.d,o.t,o.l,o.at]],sym.filter(m=>mapMask(o,m)===o.mask),nextArm);
   for(const z of o.at)lanes[z].pop();
   if(anchor(o))for(const [f,k] of o.footprint)remaining[f]+=k;
  }
 }
 dfs(rows,slack0,[],maps.filter(m=>!ghost||bs.reduce((s,b,i)=>s|(b&ghost?m[i]:0n),0n)===ghost));return nodes;
}

for(const shape of [[8,8,8],[4,8,8],[4,4,8],[4,4,4]]){
 const [a,b,c]=shape,ex=a===8?8:b===8?16:c===8?32:64;
 const n=check(B[0],anchors[0],108,950,false,[6,8,12,16,18,24,32,36,48,54,64,72,96],55000,[6,12,18,24,36,48,54],
   (d,h)=>!h||(d!==8||h===a)&&(d!==16||h===b)&&(d!==32||h===c)&&(d!==64||h===8),
   [],false,{hp:6,exhaust:ex,onlyContained:false,cross:5,contained:6,y64:true});
 console.log([shape,n]);
}
}