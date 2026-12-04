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
function check(M,A,omit,N=450) {
 const {n,cs,bs}=catalog(M);
 const rows=[];
 
 for(let d=4;d<=N;d+=2){
  if(d===4||d===omit)continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||u>5+2*(j+w)||!(u>=1&&j>=1&&u<=3+2*(j+w)||u>=3&&u<=5+2*(j+w))||(u===1&&j===0&&w>0))continue;
  const opts=[];
  for(const h of Object.keys(cs).map(Number).filter(h=>h%2===0)){
   if(d%h)continue;
   const r=d/h,b=v(r,2),c=v(r,3),f=v(r,5);
   for(let x=0;x<=Math.min(5-v(n,2),b);x++)for(let y=0;y<=c;y++)for(let z=0;z<=f;z++){
    const u=b-x,v=c-y,w=f-z,t=2**x*3**y*5**z;
    if(u<Math.max(0,v-w)||u>2*(v+w))continue;
    for(const mask of cs[h]??[])if(!(mask&A))opts.push({mask,at:bs.map((z,k)=>mask&z?k:-1).filter(k=>k>=0),t,l:r/t});
   }
  }
  rows.push({d,opts});
 }
 const unit=[2,8,4,836*32,5016*2,836*12,16,836*96,384,...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=r=>unit/BigInt(r),slack0=wt(4)+15n*wt(24)+2175n*wt(836*96)-15n*wt(384)+2895n*wt(836*12)-wt(omit)-unit;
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
    const anchor=terms.find(z=>z.l===1&&(z.t===2||z.t===3));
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
      ok=p===2?shape(1,[[0]]):(shape(2,[[0],[1]])||shape(4,[[0],[1],[2],[3],...lowEdges]));
    }
   }
   lc.set(k,ok);return ok;
 }

 const orig=bs.map((z,i)=>z&A?i:-1).filter(i=>i>=0), maps=orig.flatMap(i=>orig.map(j=>bs.map((_,k)=>bs[M[M[i][k]][j]])));
 const mapMask=(o,m)=>o.at.reduce((s,i)=>s|m[i],0n);
 let nodes=0;
 function dfs(rr,s,path,sym) {
  ++nodes;
  const left=[];
  for(const r of rr)if(r.opts.length)left.push(r);else{if(r.d===6||r.d===8)return;s-=r.w;}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const score=r=>(r.opts.length+1)*r.d*(r.w>s||r.d===6||r.d===8?1:1e6);
  const r=left.reduce((a,b)=>score(a)<=score(b)?a:b),rest=left.filter(x=>x!==r);
  if(r.w<=s&&r.d!==6&&r.d!==8)dfs(rest,s-r.w,path,sym);
  for(const o of r.opts)if(sym.every(m=>mapMask(o,m)>=o.mask)){
   for(const z of o.at)lanes[z].push(o);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(o=>o.at.every(p=>local([...lanes[p],o])))})),s,[...path,[r.d,o.t,o.l,o.at]],sym.filter(m=>mapMask(o,m)===o.mask));
   for(const z of o.at)lanes[z].pop();
  }
 }
 dfs(rows,slack0,[],maps);return nodes;
}

for(const j of [0,1]){
const M=B[j], A=anchors[j], {cs}=catalog(M), opts=(h,b)=>[...cs[h]??[]].filter(x=>!(x&b));
for(const a of opts(4,A))for(const b of [...opts(4,A|a),...opts(8,A|a)])if(opts(6,A|a|b).length)throw Error("anchor 6 is not forced by geometry");
for(const a of opts(6,A))for(const h of [4,8])for(const b of opts(h,A|a))if(opts(4,A|a|b).length)throw Error("residual index-4 coset survives");
for(const omit of [8,16])console.log(j===0?"S4":"A4",omit,check(M,A,omit));
}
