// Exact necessary S4 original-action relaxation for the order-192 Hall quotient.
// Full infinite reciprocal tails; no dependencies.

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

function check(M,A,omit,N=600,raw=false,must=[],cap=120000,lines=[],filter=()=>true,extra=[],noHall=false,sparse={}) {
 const {n,cs,bs}=catalog(M);
 const rows=[], forced=new Set(must);
 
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
    for(const mask of cs[h]??[])if(!(mask&A)&&filter(d,h,t,r/t)){
 const at=bs.map((z,k)=>mask&z?k:-1).filter(k=>k>=0);
 const hp=h*2**x, settled=[4,6,8,16,32,64].includes(d);
 const sz=hp%3===0?0:hp;
 if(!settled && sz && sz<2**sparse.hp)continue;
 if(!settled && sz && sparse.exhaust && at.some(i=>even(gp[i])))continue;
 if(sparse.exhaust&&[32,64].includes(d)&&d>sparse.exhaust&&at.some(i=>even(gp[i])))continue;
 if(d===sparse.exhaust && at.some(i=>!even(gp[i])))continue;
 if(d===64&&sparse.y64&&(sparse.exhaust===64||sparse.pin64)&&at.some(i=>!even(gp[i])))continue;
 if(!settled&&sz&&sparse.onlyContained&&at.some(i=>even(gp[i]))&&at.some(i=>!even(gp[i]))&&sz<2**sparse.cross)continue;
 if(!settled&&sz&&sparse.onlyContained&&!(at.some(i=>even(gp[i]))&&at.some(i=>!even(gp[i])))&&sz<2**sparse.contained)continue;
 opts.push({mask,at,t,l:r/t});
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


 const fit=Z=>!noHall||!(Z.some(z=>z.t===2&&z.l===1)&&Z.some(z=>z.t===4));
 const orig=bs.map((z,i)=>z&A?i:-1).filter(i=>i>=0), maps=orig.flatMap(i=>orig.filter(j=>even(gp[i])===even(gp[j])).map(j=>bs.map((_,k)=>bs[M[M[i][k]][j]])));
 const mapMask=(o,m)=>o.at.reduce((s,i)=>s|m[i],0n);
 let nodes=0;
 function dfs(rr,s,path,sym) {
  if(++nodes>cap)throw Error(JSON.stringify({cap,nodes,path}));
  const left=[];
  for(const r of rr)if(r.opts.length)left.push(r);else{if(forced.has(r.d))return;s-=r.w;}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const score=r=>(r.opts.length+1)*r.d*(r.w>s||forced.has(r.d)?1:1e6);
  const r=left.reduce((a,b)=>score(a)<=score(b)?a:b),rest=left.filter(x=>x!==r);
  if(r.w<=s&&!forced.has(r.d))dfs(rest,s-r.w,path,sym);
  for(const o of r.opts)if(sym.every(m=>mapMask(o,m)>=o.mask)){
   for(const z of o.at)lanes[z].push(o);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(o=>o.at.every(p=>{const Z=[...lanes[p],o];return fit(Z)&&local(Z);}))})),s,[...path,[r.d,o.t,o.l,o.at]],sym.filter(m=>mapMask(o,m)===o.mask));
   for(const z of o.at)lanes[z].pop();
  }
 }
 dfs(rows,slack0,[],maps);return nodes;
}

for(const y64 of [false,true]){
 const n=check(B[0],anchors[0],32,850,false,y64?[6,8,16,64]:[6,8,16],150000,[],
  (d,h)=>!h||(![8,16].includes(d)||h===4)&&(d!==64||h===8),y64?[]:[64],false,
  {hp:y64?5:4,exhaust:0,onlyContained:true,cross:y64?5:4,contained:5,y64,pin64:y64});
 if(n!==(y64?69279:14987))throw Error("Unexpected no-32 count: "+n);
 console.log({omitted:32,h8:4,h16:4,y64,nodes:n});
}
for(const y64 of [false,true])for(const [h8,h16,h32] of [[8,8,8],[4,8,8],[4,4,8],[4,4,4]]){
 const ex=h8===8?8:h16===8?16:h32===8?32:y64?64:0;
 const n=check(B[0],anchors[0],12,750,false,[6,8,16,18,24,32,...y64?[64]:[]],50000,[],
  (d,h)=>!h||(d!==8||h===h8)&&(d!==16||h===h16)&&(d!==32||h===h32)&&(d!==64||h===8),
  y64?[]:[64],false,{hp:y64?6:5,exhaust:ex,onlyContained:ex===0,cross:5,contained:6,y64});
 if(n!==17)throw Error("Unexpected no-12 count: "+n);
 console.log({omitted:12,h8,h16,h32,y64,nodes:n});
}

for(const y64 of [false,true])for(const [h8,h16,h32] of [[8,8,8],[4,8,8],[4,4,8],[4,4,4]]){
 const ex=h8===8?8:h16===8?16:h32===8?32:y64?64:0;
 const n=check(B[0],anchors[0],18,950,false,[6,8,12,16,32,...y64?[64]:[]],18000,[],
  (d,h)=>!h||(d!==8||h===h8)&&(d!==16||h===h16)&&(d!==32||h===h32)&&(d!==64||h===8),
  y64?[]:[64],false,{hp:y64?6:5,exhaust:ex,onlyContained:ex===0,cross:5,contained:6,y64});
 if(n!==(y64?1109:155))throw Error("Unexpected no-18 count: "+n);
 console.log({omitted:18,h8,h16,h32,y64,nodes:n});
}
