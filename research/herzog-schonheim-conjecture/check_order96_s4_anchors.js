
function twoGroups(n){
 const C=(bases)=>Array.from({length:n},(_,a0)=>Array.from({length:n},(_,b0)=>{
  let a=a0,b=b0,c=0,k=1;for(const m of bases){c+=k*((a%m+b%m)%m);a=Math.floor(a/m);b=Math.floor(b/m);k*=m;}return c;
 }));
 const d=(q)=>Array.from({length:8},(_,a)=>Array.from({length:8},(_,b)=>{
  const j=a>>2,k=b>>2;return (j^k)*4+((a%4+(j?-1:1)*(b%4)+2*q*j*k+8)%4);
 }));
 return (n===4?[C([4]),C([2,2])]:[C([8]),C([4,2]),C([2,2,2]),d(0),d(1)]).map(M=>{
   for(let i=0;i<n;i++){
     if(M[0][i]!==i||M[i][0]!==i||new Set(M[i]).size!==n||!M[i].includes(0))throw Error("invalid group identity or inverse");
     for(let j=0;j<n;j++)for(let k=0;k<n;k++)if(M[M[i][j]][k]!==M[i][M[j][k]])throw Error("nonassociative multiplication");
   }
   return catalog(M).cs;
 });
}
// Mandatory indices for the remaining S4 action, Erdős #274. Node.js, no dependencies.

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
function check(M,A,omit,N=450,cap=2e6,forceH=0,must=[]) {
 const {n,cs,bs}=catalog(M);
 const pp=n===24?4:8, types=twoGroups(pp);
 const rows=[];
 
 for(let d=4;d<=N;d+=2){
  if(d===4||d===omit||(forceH===8&&d!==8&&v(d,2)===3&&v(d,5)>0&&v(d,3)===0))continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||u>5+2*(j+w)||!(u>=1&&j>=1&&u<=3+2*(j+w)||u>=3&&u<=5+2*(j+w))||(u===1&&j===0&&w>0))continue;
  const opts=[];
  for(const h of Object.keys(cs).map(Number).filter(h=>h%2===0)){
   if(d%h||(d===8&&forceH&&h!==forceH))continue;
   const r=d/h,b=v(r,2),c=v(r,3),f=v(r,5);
   for(let x=0;x<=Math.min(5-v(n,2),b);x++)for(let y=0;y<=c;y++)for(let z=0;z<=f;z++){
    const u=b-x,v=c-y,w=f-z,t=2**x*3**y*5**z;
    if(u<Math.max(0,v-w)||u>2*(v+w))continue;
    for(const mask of cs[h]??[])if(!(mask&A))opts.push({mask,at:bs.map((z,k)=>mask&z?k:-1).filter(k=>k>=0),t,l:r/t});
   }
  }
  rows.push({d,opts});
 }
 const unit=[32,2,8,4,836*32,5016*2,836*12,16,836*96,384,...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=r=>unit/BigInt(r),slack0=wt(4)+15n*wt(24)+2175n*wt(836*96)-15n*wt(384)+2895n*wt(836*12)-(omit?wt(omit):0n)-unit-(forceH===8?wt(32):0n);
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


 const pCache=new Map();
 function localP(terms){
   if(!local(terms))return false;
   if(terms.length<2||!terms.some(z=>z.t%2===0))return true;
   const k=terms.map(z=>z.t+"."+z.l).sort().join(",");
   if(pCache.has(k))return pCache.get(k);
   const all=(1n<<BigInt(pp))-1n;
   const Z=terms.map(z=>{const p=2**v(z.t,2);return {p,t:z.t/p,l:z.l};}).sort((a,b)=>a.p-b.p||a.t*a.l-b.t*b.l);
   const ok=types.some(cs=>{
     const lanes=Array.from({length:pp},()=>[]);
     const first=Z.findIndex(z=>z.p>1);
     for(const L of lanes)L.push(...Z.slice(0,first));
     if(!local(lanes[0]))return false;
     function go(i){
       if(i===Z.length)return true;
       const z=Z[i];
       for(const m of cs[z.p]){
         if(i===first&&!(m&1n))continue; // translate first occupying coset to contain identity
         const at=lanes.map((_,p)=>p).filter(p=>m&(1n<<BigInt(p)));
         for(const p of at)lanes[p].push(z);
         const yes=at.every(p=>local(lanes[p]))&&go(i+1);
         for(const p of at)lanes[p].pop();
         if(yes)return true;
       }
       return false;
     }
     return go(first);
   });
   pCache.set(k,ok);return ok;
 }
 const orig=bs.map((z,i)=>z&A?i:-1).filter(i=>i>=0), maps=orig.flatMap(i=>orig.map(j=>bs.map((_,k)=>bs[M[M[i][k]][j]])));
 const mapMask=(o,m)=>o.at.reduce((s,i)=>s|m[i],0n);
 let nodes=0; const forced=d=>[6,8,16,...must].includes(d);
 function dfs(rr,s,path,sym) {
  if(++nodes>cap)throw Error(JSON.stringify({capped:true,nodes,path}));
  const left=[];
  for(const r of rr)if(r.opts.length)left.push(r);else{if(forced(r.d))return;s-=r.w;}
  if(s<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path}));
  const score=r=>(r.opts.length+1)*r.d*(r.w>s||forced(r.d)?1:1e6);
  const r=left.reduce((a,b)=>score(a)<=score(b)?a:b),rest=left.filter(x=>x!==r);
  if(r.w<=s&&!forced(r.d))dfs(rest,s-r.w,path,sym);
  for(const o of r.opts)if(sym.every(m=>mapMask(o,m)>=o.mask)){
   for(const z of o.at)lanes[z].push(o);
   dfs(rest.map(r=>({...r,opts:r.opts.filter(o=>o.at.every(p=>localP([...lanes[p],o])))})),s,[...path,[r.d,o.t,o.l,o.at]],sym.filter(m=>mapMask(o,m)===o.mask));
   for(const z of o.at)lanes[z].pop();
  }
 }
 dfs(rows,slack0,[],maps);return nodes;
}


const {cs}=catalog(B[0]), A=anchors[0], opts=(h,m)=>[...cs[h]].filter(c=>!(c&m));
let n=0;
for(const E of opts(6,A))for(const F of opts(8,A|E)){
 if(opts(4,A|E|F).length)throw Error("surviving index 4 projection");
 for(const G of opts(8,A|E|F)){
  if(opts(8,A|E|F|G).length)throw Error("surviving index 8 projection");
  n++;
 }
}
if(n!==72)throw Error("unexpected anchor catalog size");
console.log("anchor placements",n);
for(const h of [8,4])for(const d of (h===8?[12,18,24,36]:[12,18,24]))console.log(h,d,check(B[0],A,d,450,10000,h));

for(const E of opts(6,A))for(const F of opts(8,A|E)){
 const all=opts(8,A|E|F);
 for(const G of all)for(const J of all)for(const C of all){
   if(!(C&G&J))throw Error("a final index-8 projection avoids the common 16/32 fiber");
 }
}
for(const [h,d] of [[8,32],[4,32],[8,48],[4,36]]) {
  const must=h===8?[12,18,24,36]:[12,18,24];
  console.log(h,d,check(B[0],A,d,950,55000,h,must));
}
