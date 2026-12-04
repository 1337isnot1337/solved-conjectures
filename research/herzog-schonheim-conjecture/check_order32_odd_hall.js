
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b,v=(n,p)=>n%p?0:1+v(n/p,p);
function check(has32,case48,N=450) {
 const rows=[],skip=new Set([4,6,8,16,32]),baseOmit=new Set([6,12,16,...has32?[32]:[]]),forced=new Set([12,18,24]);
 if(case48===false)skip.add(48); if(case48===true){baseOmit.add(24);forced.add(48);}
 const nx=has32?1:2;
 for(let d=4;d<=N;d+=2){
  if(skip.has(d))continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||w>0&&baseOmit.has(d/5**w))continue;
  const K=Math.ceil((u-5)/2)-w, K6=Math.ceil((u-5)/2)+1-w;
  const pool6=u>=1&&j>=Math.max(1,K6);
  const poolX=u>=(has32?5:4)&&j>=Math.max(0,K);
  if(!pool6&&!poolX)continue;
  const opts=[];
  for(let h=2;h<=32;h*=2){
   if(d%h)continue;const size=32/h, r=d/h, i=v(r,2),k=v(r,3),b=v(r,5);
   const positions=[[size,0],...size<=nx?[[0,size]]:[],...(size>1&&size/2<=nx)?[[size/2,size/2]]:[]];
   for(const [e,x] of positions){
    if(e>16||x>nx)continue;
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
 const unit=[4,8,16,32,48,836,5016*2,836*24,836*48,64,128,32*836*6,...rows.map(r=>r.d)].map(BigInt).reduce(lcm,1n);
 const wt=n=>unit/BigInt(n);
 // w(D4)=15/4+(2175/836-15/4)/16; w(D1)=2655/836; w(D0)=2175/836.
 const mass6=15n*wt(24)+2175n*wt(836*96)-15n*wt(384);
 const slack0=wt(4)+wt(8)+(case48===false?-wt(48):case48===true?-wt(96):0n)+mass6+(has32?wt(16)+2175n*wt(48*836)-wt(128):2655n*wt(24*836)-wt(64)-wt(32))-wt(24)-wt(48)-unit;
 for(const row of rows)row.w=wt(row.d);
 const E=Array.from({length:16},()=>[[],[]]),X=Array.from({length:nx},()=>[]);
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
   ++nodes;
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

for(const [has32,case48] of [[false,null],[true,false],[true,true]])console.log(has32,case48,check(has32,case48));
