// Exact order-48 action check for Erdős #274. Run with Node.js, no dependencies.

const perm = a=>a.length?a.flatMap((x,i)=>perm(a.filter((_,j)=>i!==j)).map(b=>[x,...b])):[[]];
const gp=perm([0,1,2,3]), ix=new Map(gp.map((p,i)=>[p.join(),i]));
const mul=gp.map(p=>gp.map(q=>ix.get(q.map(x=>p[x]).join())));
function cocycles(mul){
  const n=mul.length, variables=(n-1)**2;
  const mon=Array.from({length:variables},(_,j)=>1n<<BigInt(j));
  const u=(x,y)=>x&&y?mon[(x-1)*(n-1)+y-1]:0n;
  const rows=Array(variables).fill(0n);
  for(let x=1;x<n;x++)for(let y=1;y<n;y++)for(let z=1;z<n;z++){
    let r=u(x,y)^u(mul[x][y],z)^u(y,z)^u(x,mul[y][z]);
    while(r){
      const pivot=r&-r, j=pivot.toString(2).length-1;
      if(rows[j])r^=rows[j];else {rows[j]=r;break}
    }
  }
  const span=Array(variables).fill(0n), qs=[];
  function extend(v){
    while(v){
      const b=v&-v,i=b.toString(2).length-1;
      if(span[i])v^=span[i];else{span[i]=v;return true;}
    }
    return false;
  }
  for(let z=1;z<n;z++){
    let v=0n;
    for(let x=1;x<n;x++)for(let y=1;y<n;y++)
      if(((x===z?1:0)^(y===z?1:0)^(mul[x][y]===z?1:0)))v^=u(x,y);
    extend(v);
  }
  function parity(x){let k=0;while(x){k^=1;x&=x-1n;}return k;}
  for(let j=0;j<variables;j++)if(!rows[j]){
    let v=mon[j];
    for(let i=variables-1;i>=0;i--)if(rows[i]&&parity(rows[i]&v))v^=mon[i];
    if(extend(v))qs.push(v);
  }
  const representatives=[0n];for(const x of qs)representatives.push(...representatives.map(y=>y^x));
  return representatives.map(c=>Array.from({length:2*n},(_,i)=>Array.from({length:2*n},(_,j)=>2*mul[i>>1][j>>1]+((i^j^Number(!!(c&u(i>>1,j>>1))))&1))));
}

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

function a4Extensions(){
 const groups=[];
 for(const kind of ["C4","V4"]){
  const add=kind==="C4"?(x,y)=>(x+y)%4:(x,y)=>x^y;
  const autos=kind==="C4"?[[0,1,2,3]]:[[0,1,2,3],[0,2,3,1],[0,3,1,2]];
  for(let a=0;a<4;a++)for(let b=0;b<4;b++)for(let c=0;c<4;c++)if(add(c,c)===0){
    const p=(x,y)=>{
      const u=x>>3,v=x>>2&1,r=y>>3,s=y>>2&1;
      let z=add(x&3,y&3);if(u&r)z=add(z,a);if(v&s)z=add(z,b);if(v&r)z=add(z,c);
      return ((u^r)<<3)|((v^s)<<2)|z;
    };
    const M=Array.from({length:16},(_,i)=>Array.from({length:16},(_,j)=>p(i,j)));
    for(const alpha of autos)for(let t=0;t<4;t++){
      const f=Array.from({length:16},(_,x)=>p(p(alpha[x&3],x>>3?4:0),x>>2&1?12+t:0));
      if(f.some((z,i)=>f[f[z]]!==i)||M.some((r,i)=>r.some((z,j)=>f[z]!==p(f[i],f[j]))))continue;
      const G=Array.from({length:48},(_,i)=>Array.from({length:48},(_,j)=>{
        let z=j%16;for(let k=0;k<(i>>4);k++)z=f[z];
        return 16*(((i>>4)+(j>>4))%3)+p(i%16,z);
      }));
      groups.push({kind,a,b,c,t,alpha,G});
    }
  }
 }
 return groups;
}


const gcd=(x,y)=>y?gcd(y,x%y):x;
const v=(x,p)=>x%p===0?1+v(x/p,p):0;
const lcm=(x,y)=>x/gcd(x,y)*y;
function checkBranch(M,A,omit,N=500){
 const {cs}=catalog(M), all=[4,6,8,12,16,18,24,36,48];
 const A2=[...all.slice(1)].sort((a,b)=>a-b);
 const nlist=[];
 for(let d=5;d<=N;d++){
   if(omit===1&&v(d,2)===4&&v(d,3)===0&&v(d,5)>0)continue;
   if(omit===2&&v(d,5)===0&&v(d,3)>0&&[3+2*v(d,3),4+2*v(d,3)].includes(v(d,2)))continue;
   const u=v(d,2),j=v(d,3),w=v(d,5);
   if(2**u*3**j*5**w!==d||u===1&&j===1&&w>0)continue;
   if((u>=1&&j>=1&&u<=4+2*(j-1+w))||d===8||(u>=4&&u<=4+2*(j+w)))nlist.push(d);
 }
 const unit=[4,8,12,16,24,5016,20064,64,176,...nlist].map(BigInt).reduce(lcm,1n);
 const excess=unit/4n+3015n*(unit/5016n)+unit/8n+2175n*(unit/20064n)
                  -unit/24n-(omit===1?unit/64n:omit===2?3n*(unit/176n):0n)-unit;
 const validR=r=>{
   const u=v(r,2),j=v(r,3),w=v(r,5);
   for(let x=0;x<=j;x++)for(let y=0;y<=w;y++)
     if(Math.max(0,j-x-w+y)<=u&&u<=2*(j-x+w-y))return true;
   return false;
 };
 const fact = new Map();
 const fs = r => {
   if(fact.has(r)) return fact.get(r);
   const u=v(r,2),j=v(r,3),w=v(r,5),z=[];
   for(let x=0;x<=j;x++)for(let y=0;y<=w;y++)
     if(Math.max(0,j-x-w+y)<=u&&u<=2*(j-x+w-y)){
       const t=3**x*5**y; z.push([t,r/t]);
     }
   fact.set(r,z);return z;
 };
 const pair = (r,s) => fs(r).some(([t,l])=>fs(s).some(([u,m])=>gcd(t,u)>1||gcd(l,m)>1));
 const points=x=>Array.from({length:48},(_,i)=>i).filter(i=>(x>>BigInt(i))&1n);
 const domains=nlist.map(d=>({d,weight:unit/BigInt(d),options:[6,8,12,16,24,48].filter(h=>(d!==48||h===48)&&d%h===0&&validR(d/h)&&(h!==8||d===8)).flatMap(h=>
  [...cs[h]??[]].filter(x=>!(x&A)).map(x=>({r:d/h,x,points:points(x),w:unit/BigInt(d/h)})))}));
 const placed=Array.from({length:48},()=>[]), caches=new Map();
 const gp=points(A);
 const maps=gp.flatMap(i=>gp.map(j=>Array.from({length:48},(_,x)=>1n<<BigInt(M[M[i][x]][j]))));
 const transform=(ls,map)=>ls.reduce((z,x)=>z|map[x],0n);
 const simplified=(options,maps)=>options.filter(o=>maps.every(m=>transform(o.points,m)>=o.x));
 function possible(list){
  const L=list.slice().sort((a,b)=>a-b), kk=L.join();
  if(caches.has(kk))return caches.get(kk);
  let good=true;
  if(L.reduce((s,x)=>s+unit/BigInt(x),0n)>unit)good=false;
  for(let i=0;i<L.length&&good;i++)for(let j=i+1;j<L.length;j++)if(!pair(L[i],L[j])){good=false;break}
  if(good&&L[0]===3&&L.length>1){
    const R=L.slice(1).map(x=>x/3), arms=[[],[]];
    function fit(i){
      if(i===R.length)return true;
      for(const side of arms){
        side.push(R[i]); const ok=possible(side)&&fit(i+1); side.pop();if(ok)return true;
        if(!arms[0].length&&!arms[1].length)break;
      }
      return false;
    }
    good=fit(0);
  }
  caches.set(kk,good);return good;
 }
 const result={nodes:0};
 function dfs(rows,slack,path,sym){
  ++result.nodes;
  const left=[];
  for(const row of rows){if(!row.options.length){if(A2.includes(row.d))return; slack-=row.weight;}else left.push(row);}
  if(slack<0n)return;
  if(!left.length)throw Error(JSON.stringify({open:true,path,slack:Number(slack)/Number(unit)}));
  const forced=left.filter(x=>A2.includes(x.d)||x.weight>slack), cand=forced.length?forced:left;
  const row=cand.reduce((a,b)=>(a.options.length+1)*a.d<(b.options.length+1)*b.d?a:b);
  const rest=left.filter(x=>x!==row);
  if(!forced.length)dfs(rest,slack-row.weight,path,sym);
  for(const opt of simplified(row.options,sym)){
    for(const i of opt.points)placed[i].push(opt.r);
    dfs(rest.map(y=>({...y,options:y.options.filter(z=>z.points.every(i=>possible([...placed[i],z.r])))})),slack,[...path,[row.d,opt.r,opt.x.toString()]],sym.filter(m=>transform(opt.points,m)===opt.x));
    for(const i of opt.points)placed[i].pop();
  }
 }
 dfs(domains,excess,[],maps);return result;
}
const markedS4=cocycles(mul).map(M=>[M,gp.reduce((s,p,i)=>s|(p[0]===0?3n<<BigInt(2*i):0n),0n)]);
const markedA4=a4Extensions().map(({G})=>[G,15n|(15n<<16n)|(15n<<32n)]);

if(markedS4.length!==4||markedA4.length!==32)throw Error("template count");
for(const [name,list] of [["S4",markedS4],["A4",markedA4]])
 for(const omit of [1,2]){
   let nodes=0;
   for(const [M,A] of list)nodes+=checkBranch(M,A,omit).nodes;
   console.log(name,omit,list.length,nodes);
 }
