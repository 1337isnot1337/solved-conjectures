// Erdős dot 2, #145: fixed-width .17875 mixed-pole cubic and annular shear.
const Q=1000000000n,H=178750000n,V=Q-H,N=36,offset=100n,eta=50000n,ks=[[4,0],[2,1],[1,2],[0,3]];
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,cmp=(a,b)=>a<b?-1:a>b?1:0;
function one(p,P,[i0,j0]){
 const b=Q-2n*p,B=Q-2n*P,T=p*b+offset*V,scores=[];
 const C=[],W=[];
 for(let i=0n;i<N;i++)for(let j=0n;j<N;j++){
  if(i<i0||j<j0) C.push([i*p+j*b,i*P+j*B]);
  W.push(i*T+j*V*V);
 }
 C.sort((a,b)=>cmp(a[0],b[0]));W.sort(cmp);let xl=0n,xr=0n,ys=0n,high=-Q*Q,used=0;
 for(let n=1;n<=N;n++){
   xl+=C[n-1][0];xr+=C[n-1][1];ys+=W[n-1];
   const G=ys+BigInt(n*(n-1)/2)*((H-eta)*V-T)-V*max(xl,xr);
   if(n>=3&&G>high){high=G;used=n;}
 }
 return [high,used];
}
let least=new Map(),boxes=0,exceptions=0;
for(let p=251290000n;p<329900000n;p+=20000n){
 const P=min(p+20000n,329900000n);
 for(const k of ks){const a=one(p,P,k);if(a[0]<=0n){if(k[0]===2&&k[1]===1&&p>=252500000n&&P<=285000000n){exceptions++;continue;}throw Error("mask "+[p,P,k,a[0]]);}
 if(!least.has(k.join(","))||a[0]<least.get(k.join(","))[0])least.set(k.join(","),[a[0],String(p),a[1]]);}
 boxes++;
}
console.log({boxes,exceptions,least:[...least].map(([k,a])=>[k,Number(a[0])/Number(Q*V),a[1],a[2]])});

{
 const q=Q,h=H,v=V,A=251290000n,B=329900000n,L=178650000n,
    I=350000000n,R=411000000n,z0=h-eta,zt=205150000n,mu=50000n,lambda=2000000n;
 const t=p=>p*(q-2n*p)+offset*v, maxT=q*q/8n+offset*v;
 const split=286000000n,cubic=232500000n,pHi=285000000n;
 const checks=[
  t(L),t(R),(h-eta)*v-maxT,v*v-5n*maxT,
  7n*t(L)-v*v,7n*t(A)-v*v,v+q-4n*A,
  (28n*(h-eta)+v-3n*q-7n*A)*v-7n*t(A),
  15n*(h-eta)-4n*(q-B),v*v-6n*t(I),
  21n*(h-eta)-9n*q+15n*I,q-h-2n*I,2n*z0-I,
  q-h-2n*A,6n*260000000n-q-2n*h,q-h-3n*260000000n,
  4n*z0-q+2n*L,q-h-4n*201000000n,q-h-3n*cubic,
  8n*201000000n-q-3n*h,5n*201000000n-q,3n*z0-q+2n*cubic,
  4n*I-h-q,2n*(q-h)-3n*R,h-10000n-L,R-(q-h)/2n-10000n,
  z0-2n*lambda,171n*z0-9n*q-63n*B-171n*lambda,
  v-4n*zt-9n*mu,5n*zt-v,5n*z0-v,
  171n*z0-9n*q-63n*split-32n*(5n*z0-v+5n*mu),
  171n*z0-23n*q-14n*B-32n*(5n*z0-v+5n*mu),
  171n-5n*32n,7n*split-2n*q,
  15n*zt+v-3n*q-3n*split,15n*zt+v-5n*q+4n*split,
  171n*z0-9n*q-63n*pHi-32n*(5n*z0-v+5n*mu),
 ];
 let simple=0n,doubled=0n;
 for(let j=0n;j<9n;j++){const r=(j+1n)/2n+1n,k=18n-j;
   simple+=max(0n,k-j-3n*r-1n);doubled+=max(0n,k-j-3n);}
 if(simple!==32n||doubled!==64n)throw Error("mixed pole endpoint permutations");
 const cost=10n*q+8n*pHi;
 for(const z of [z0,zt])for(const a of [0n,5n*z-v,z]){
   if(a<0n||a>z)throw Error("annular polygon vertex");
   let loss=0n;
   for(let j=0n;j<6n;j++){const r=(j+1n)/2n+1n,k=12n-j;
     loss+=max(0n,(k-j-3n*r-1n)*a+r*(5n*mu-max(0n,a-(5n*z-v))));}
   checks.push(78n*z-cost-loss);
 }
 for(const [i,c] of checks.entries())if(c<=0n)throw Error("fixed width "+i+" gap "+c);
 console.log({outerChecks:checks.length,simple:String(simple),double:String(doubled/2n),
              annularMargins:checks.slice(-6).map(String)});
}
