// Node.js, no dependencies. Geometry-free order-64 Hall relaxation.

const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b,v=(n,p)=>n%p?0:1+v(n/p,p);
function check(has64,omit=0,N=550,must=[],families=[],cap=160000) {
 const rows=[],skip=new Set([4,6,8,16,32,64,...omit?[omit]:[]]),baseOmit=new Set([has64?64:32,...families]),forced=new Set(must);
 const nx=has64?1:2;
 for(let d=4;d<=N;d+=2){
  if(skip.has(d))continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||w>0&&baseOmit.has(d/5**w))continue;
  const pool6=u>=1&&j>=1&&u<=4+2*(j+w);
  const poolX=u>=(has64?6:5)&&u<=6+2*(j+w);
  if(!pool6&&!poolX)continue;
  const opts=[];
  for(let h=2;h<=64;h*=2){
   if(d%h)continue;const size=64/h, r=d/h, i=v(r,2),k=v(r,3),b=v(r,5);
   const positions=[[size,0],...size<=nx?[[0,size]]:[],...(size>1&&size/2<=nx)?[[size/2,size/2]]:[]];
   for(const [e,x] of positions){
    if(e>32||x>nx)continue;
    for(let q=e?1:0;q<=k;q++)for(let z=0;z<=b;z++){
     const j=k-q,w=b-z;
     if(i<Math.max(0,j-w)||i>2*(j+w))continue;
     const t=3**q*5**z,l=r/t;
     opts.push({e,x,t,l});
    }
   }
  }
  rows.push({d,opts});
 }
 const unit=[4,8,16,32,64,128,256,836*32*96,omit||1,...families.map(x=>4*x),...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=n=>unit/BigInt(n);
 // w(D4)=15/4+(2175/836-15/4)/16; w(D1)=2655/836; w(D0)=2175/836.
 const w=j=>15n*wt(4)+2175n*wt(836*2**j)-15n*wt(4*2**j);
 const slack0=wt(4)+wt(8)+wt(16)+wt(32)+w(5)/6n+(has64?wt(64)+w(0)/96n-wt(256):w(1)/48n-wt(128)-wt(64))-(omit?wt(omit):0n)-families.reduce((s,d)=>s+wt(4*d),0n)-unit;
 for(const row of rows)row.w=wt(row.d);
 const E=Array.from({length:32},()=>[[],[]]),X=Array.from({length:nx},()=>[]);
 let nodes=0;
 const term=(t,l)=>({t,l,w:wt(t*l)}), id=z=>z.t+"."+z.l;
 const key=A=>A.map(id).sort().join("/");
 const cache=new Map();
 function good(A,z){
   const terms=[...A,z], k=key(terms);
   if(cache.has(k))return cache.get(k);
   let ok=terms.reduce((a,b)=>a+b.w,0n)<=unit&&A.every(y=>gcd(z.t,y.t)>1||gcd(z.l,y.l)>1);
   if(ok&&terms.length>2){
    const anchor=terms.find(x=>x.t===3&&x.l===1);
    if(anchor){
      const rest=terms.filter(x=>x!==anchor);
      if(rest.some(x=>x.t%3))ok=false;else{
       const arms=[[],[]];
       function fit(i){
        if(i===rest.length)return true;
        const x=term(rest[i].t/3,rest[i].l);
        for(const arm of arms)if(good(arm,x)){
         arm.push(x);const ok=fit(i+1);arm.pop();if(ok)return true;
         if(!arms[0].length&&!arms[1].length)break;
        }
        return false;
       }
       ok=fit(0);
      }
    }
   }
   cache.set(k,ok);return ok;
 }
 const normalized=(o,e)=>term(e?o.t/3:o.t,o.l);
 function eligible(o){
   if(o.e){
    const z=normalized(o,true);
    if(E.filter(p=>p.some(A=>good(A,z))).length<o.e)return false;
   }
   if(o.x){
    const z=normalized(o,false);
    if(X.filter(A=>good(A,z)).length<o.x)return false;
   }
   return true;
 }
 function assignments(o,go) {
   const z=o.e?normalized(o,true):null, y=o.x?normalized(o,false):null;
   const ec=new Map(),xc=new Map();
   for(const p of E){const k=p.map(key).sort().join("|");if(!ec.has(k))ec.set(k,[]);ec.get(k).push(p);}
   for(const p of X){const k=key(p);if(!xc.has(k))xc.set(k,[]);xc.get(k).push(p);}
   const groups=[...ec.values(),...xc.values()];
   const sizes=groups.map((G,i)=>{const m=i>=ec.size;return m?(o.x&&good(G[0],y)?G.length:0):(o.e&&G[0].some(A=>good(A,z))?G.length:0);});
   function step(g,e,x){
     if(g===groups.length){if(!e&&!x)go();return;}
     const b=g>=ec.size,G=groups[g], need=b?x:e;
     const max=sizes[g];
     for(let used=Math.min(max,need);used>=0;used--){
       if(!used){step(g+1,e,x);continue;}
       if(b){
         for(let i=0;i<used;i++)G[i].push(y);
         step(g+1,e,x-used);
         for(let i=0;i<used;i++)G[i].pop();
       }else{
         const order=p=>key(p[0])<=key(p[1])?p:[p[1],p[0]];
         const pts=G.slice(0,used).map(order), pair=pts[0];
         let lo=0,hi=used;
         if(!good(pair[0],z))hi=0;
         if(!good(pair[1],z)||key(pair[0])===key(pair[1]))lo=used;
         for(let k=lo;k<=hi;k++){
           for(let i=0;i<used;i++)pts[i][i<k?0:1].push(z);
           step(g+1,e-used,x);
           for(let i=0;i<used;i++)pts[i][i<k?0:1].pop();
         }
       }
     }
   }
   step(0,o.e,o.x);
 }
 function dfs(rr,s,path){
   if(++nodes>cap)throw Error(JSON.stringify({nodes,cap,path}));
   const left=[];
   for(const row of rr){const opts=row.opts.filter(eligible);if(opts.length)left.push({...row,opts});else{if(forced.has(row.d))return;s-=row.w;}}
   if(s<0n)return;
   if(!left.length)throw Error(JSON.stringify({open:true,path,slack:Number(s)/Number(unit)}));
   const score=r=>(r.opts.length+1)*r.d*((r.w>s||forced.has(r.d))?1:1e6);
   const r=left.reduce((a,b)=>score(a)<=score(b)?a:b),rest=left.filter(q=>q!==r);
   if(r.w<=s&&!forced.has(r.d))dfs(rest,s-r.w,path);
   for(const o of r.opts)assignments(o,()=>dfs(rest,s,[...path,[r.d,o]]));
 }
 dfs(rows,slack0,[]);return nodes;
}


for(const has64 of [false,true]){
 try{console.log(has64,check(has64,12,850,[18],[6],150000));}
 catch(e){console.log(has64,e.message);}
}
