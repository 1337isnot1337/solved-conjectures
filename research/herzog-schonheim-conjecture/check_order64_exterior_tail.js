// Necessary grouped-point relaxation for the order-64, index-64-present case.
// Retains the infinite global and exterior tails. In the exterior bound,
// even crossing rows 96q are charged at the heavier singleton row 192(q/2).
// The sole exterior point is required to have all t divisible by three.
// See a5-sixth-factor-of-two-order64-exterior-anchors.md.
// Only the specific asserted closure is certified by the command below.


const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b,v=(n,p)=>n%p?0:1+v(n/p,p);
function check(has64,omit=0,N=550,must=[],families=[],cap=160000,noHigh=false,pureX=false,xAnchor=0,non=false,x9=0,block96=false,block576=false) {
 const rows=[],skip=new Set([4,6,8,16,32,64,...omit?[omit]:[]]),baseOmit=new Set([has64?64:32,...families]),forced=new Set(must);
 const nx=has64?1:2;
 for(let d=4;d<=N;d+=2){
  if(skip.has(d)||noHigh&&v(d,2)===1&&v(d,3)>=2&&v(d,5)===0&&d===2*3**v(d,3))continue;
  const u=v(d,2),j=v(d,3),w=v(d,5);
  if(2**u*3**j*5**w!==d||w>0&&baseOmit.has(d/5**w))continue;
  const pool6=u>=1&&j>=1&&u<=4+2*(j+w);
  const poolX=u>=(has64?6:5)&&u<=6+2*(j+w);
  if(!pool6&&(!poolX||pureX))continue;
  const opts=[];
  for(let h=2;h<=64;h*=2){
   if(d%h)continue;const size=64/h, r=d/h, i=v(r,2),k=v(r,3),b=v(r,5);
   const positions=[[size,0],...size<=nx?[[0,size]]:[],...(size>1&&size/2<=nx)?[[size/2,size/2]]:[]];
   for(const [e,x] of positions){
    if(e>32||x>nx)continue;
    for(let q=e?1:0;q<=k;q++)for(let z=0;z<=b;z++){
     const j=k-q,w=b-z;
     if(x&&pureX&&!q)continue;
     if(x&&e&&non&&q<2)continue;
     if(i<Math.max(0,j-w)||i>2*(j+w))continue;
     const t=3**q*5**z,l=r/t;
     if(block576&&d===576&&x&&!e)continue;
     if(block96&&d===96&&x)continue;
     if(d===x9&&(!x||t!==9||l!==1))continue;
     if(d===xAnchor&&(!x||t!==3||l!==1))continue;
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
 const slack0=wt(4)+wt(8)+wt(16)+wt(32)+w(5)/6n+(has64?wt(64)+(pureX?0n:w(0)/96n-wt(256)):w(1)/48n-wt(128)-wt(64))-(omit?wt(omit):0n)-families.reduce((s,d)=>s+wt(4*d),0n)-(noHigh?wt(12):0n)-unit;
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
 const inD0=n=>v(n,2)<=2*(v(n,3)+v(n,5))&&n===2**v(n,2)*3**v(n,3)*5**v(n,5);
 let xtail=w(0)/3n+15n*wt(non?72:24);
 for(let d=192;d<=N;d+=192)if(inD0(d/192))xtail-=wt(d/64);
 for(let d=non?288:96;d<=N;d+=non?576:192)if(inD0(d/(non?288:96)))xtail-=wt(d/32);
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
   if(pureX&&nx===1){
     let possible=xtail+X[0].reduce((sum,z)=>sum+z.w,0n);
     for(const row of left){
       let best=0n;
       for(const o of row.opts)if(o.x){const w=wt(o.t*o.l);if(w>best)best=w;}
       possible+=best;
     }
     if(possible<unit)return;
   }
   if(!left.length)throw Error(JSON.stringify({open:true,path,slack:Number(s)/Number(unit)}));
   const score=r=>(r.opts.length+1)*r.d*((r.w>s||forced.has(r.d))?1:1e6);
   const r=left.reduce((a,b)=>score(a)<=score(b)?a:b),rest=left.filter(q=>q!==r);
   if(r.w<=s&&!forced.has(r.d))dfs(rest,s-r.w,path);
   for(const o of r.opts)assignments(o,()=>dfs(rest,s,[...path,[r.d,o]]));
 }
 dfs(rows,slack0,[]);return nodes;
}


const normal=check(true,48,650,[12,18,24,96],[6,12],50000,false,true,96);
const nonnormal=check(true,48,650,[12,18,24,192,576],[6,12],12000,false,true,192,true,576);
const singleton576=check(true,48,730,[12,18,24,192,576],[6,12],17000,false,true,192,false,576,true);
const crossing288=check(true,48,900,[12,18,24,192,288],[6,12],60000,false,true,192,false,288,true,true);
if(normal!==634 || nonnormal!==6501 || singleton576!==6501 || crossing288!==19456) throw Error("Unexpected search count: "+normal+"/"+nonnormal);
console.log({absent48:true,index96Crosses:normal,nonnormalIndex576Exterior:nonnormal,only192AndExterior576:singleton576,only192AndCrossing288:crossing288});

const absent36=[
  check(true,36,850,[12,18,24,48,96],[6,12,24],35000,false,true,96),
  check(true,36,850,[12,18,24,48,192,576],[6,12,24],35000,false,true,192,false,576,true),
  check(true,36,850,[12,18,24,48,192,288],[6,12,24],35000,false,true,192,false,288,true,true),
];
if(absent36.some(n=>n!==25)) throw Error("Unexpected missing-36 count: "+absent36);
console.log({absent36});
