// Erdős #274: experimental seven-coordinate necessary relaxation with singleton 192.
// Standalone Node.js; exact integer weights with full tail.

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

function check(M,A,omit,N=600,raw=false,must=[],cap=120000,lines=[],filter=()=>true,extra=[],noHall=false) {
 const {n,cs,bs}=catalog(M);
 const rows=[], forced=new Set(must);
 
 for(let d=4;d<=N;d+=2){
  if(d===4||d===omit||extra.includes(d)||lines.some(m=>v(d,5)>0&&d/5**v(d,5)===m)||!filter(d,0,0,0))continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||u>7+2*(j+w)||!raw&&!(u>=1&&j>=1&&u<=5+2*(j+w)||u>=3&&u<=7+2*(j+w))||(u===1&&j===0&&w>0))continue;
  const opts=[];
  for(const h of Object.keys(cs).map(Number).filter(h=>h%2===0)){
   if(d%h)continue;
   const r=d/h,b=v(r,2),c=v(r,3),f=v(r,5);
   for(let x=0;x<=Math.min(7-v(n,2),b);x++)for(let y=0;y<=c;y++)for(let z=0;z<=f;z++){
    const u=b-x,v=c-y,w=f-z,t=2**x*3**y*5**z;
    if(u<Math.max(0,v-w)||u>2*(v+w))continue;
    for(const mask of cs[h]??[])if(!(mask&A)&&filter(d,h,t,r/t,mask))opts.push({d,mask,at:bs.map((z,k)=>mask&z?k:-1).filter(k=>k>=0),t,l:r/t});
   }
  }
  rows.push({d,opts});
 }
 const unit=[2,4,8,836*64*24*12,omit||1,...extra,...lines.map(m=>4*m),...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=r=>unit/BigInt(r), w=j=>15n*wt(4)+2175n*wt(836*2**j)-15n*wt(4*2**j),slack0=(raw?w(6)/2n-wt(2)-wt(8):wt(4)+w(6)/6n+w(4)/12n)-(omit?wt(omit):0n)-lines.reduce((s,m)=>s+wt(4*m),0n)-extra.reduce((s,m)=>s+wt(m),0n)-unit-(filter(18,0,0,0)?0n:wt(12));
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


 

 // Necessary seven-point exterior relaxation. The two tracks share p=0.
 const shapes={4:[[0,1,4],[0,2,5]],6:[[1,2],[1,3],[2,3],[4,5],[4,6],[5,6]],12:Array.from({length:7},(_,i)=>[i])};
 const exCache=new Map();
 const fit=(Z,p)=>{
 if(!noHall||p!==1||!Z.some(z=>z.d===192))return true;
 const rows=Z.filter(z=>![8,16,32,128,192].includes(z.d)).sort((a,b)=>a.t*a.l-b.t*b.l||a.t-b.t||a.at.length-b.at.length);
 const key=rows.map(z=>[z.t,z.l,z.at.length].join(".")).join(",");
 if(exCache.has(key))return exCache.get(key);
 const opts=rows.map(z=>[4,6,12].filter(j=>z.t%(8*j)===0&&(z.t/(8*j))%2===1&&(z.at.length===1||z.t/(8*j)%3===0))
  .flatMap(j=>shapes[j].map(m=>({m,t:z.t/(8*j),l:z.l})))).sort((a,b)=>a.length-b.length);
 const points=Array.from({length:7},()=>[]);
 function walk(i){
   if(i===opts.length)return true;
   for(const o of opts[i]){
    for(const x of o.m)points[x].push(o);
    const yes=o.m.every(x=>local(points[x]))&&walk(i+1);
    for(const x of o.m)points[x].pop();
    if(yes)return true;
   }
   return false;
 }
 const ok=walk(0);exCache.set(key,ok);return ok;
 };
 const orig=bs.map((z,i)=>z&A?i:-1).filter(i=>i>=0), maps=orig.flatMap(i=>orig.map(j=>bs.map((_,k)=>bs[M[M[i][k]][j]])));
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
   dfs(rest.map(r=>({...r,opts:r.opts.filter(o=>o.at.every(p=>{const Z=[...lanes[p],o];return fit(Z,p)&&local(Z);}))})),s,[...path,[r.d,o.t,o.l,o.at]],sym.filter(m=>mapMask(o,m)===o.mask));
   for(const z of o.at)lanes[z].pop();
  }
 }
 dfs(rows,slack0,[],maps);return nodes;
}



const fixedExterior = (d,h,t,l,mask) => {
 if (!h) return true; // no additional infinite-ray filter
 if (d === 6) return mask === 12n;
 if ([8,16,32].includes(d)) return mask === 2n;
 if ((mask & 2n) !== 0n) {
    if (t % 8) return false;
    if (v(t,2) === 4 && t % 3) return false;
 }
 return true;
};

function f(d,h,t,l,m) {
 if(!fixedExterior(d,h,t,l,m))return false;
 if(!h)return true;
 if((m&2n)&&[48,96].includes(d))return false;
 if((m&2n)&&d!==128&&![8,16,32].includes(d)){
   const fs=[4,6,12].filter(j=>t%(8*j)===0 && (t/(8*j))%2===1);
   if(!fs.some(j=>h===4||t/(8*j)%3===0))return false;
 }
 return true;
}

const k=[6,8,12,16,18,24,32,36,48,72,96,128,144,192];
const ff=(d,h,t,l,m)=>f(d,h,t,l,m)&&(!h||d!==192||m===2n);

for(const d of (process.argv.length>2?process.argv.slice(2).map(Number):[216,288])){
 try{console.log(d,check(B[3],anchors[3],d,600,false,[...k,...(d===216?[]:[216])],1250,[6,8,12,16,24,32,48,64],ff,[64],true));}
 catch(e){console.log(d,e.message);}
}
