// Erdős dot 2, #145: fixed-width .18025 shear and inverse graphs.
const Q=1000000000n,H=180250000n,V=Q-H,N=36,offset=100n,eta=50000n,ks=[[4,0],[2,1],[1,2],[0,3]];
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
let least=new Map(),boxes=0;
for(let p=256900000n;p<324280000n;p+=20000n){
 const P=min(p+20000n,324280000n);
 for(const k of ks){const a=one(p,P,k);if(a[0]<=0n)throw Error("mask "+[p,P,k,a[0]]);
 if(!least.has(k.join(","))||a[0]<least.get(k.join(","))[0])least.set(k.join(","),[a[0],String(p),a[1]]);}
 boxes++;
}
console.log({boxes,least:[...least].map(([k,a])=>[k,Number(a[0])/Number(Q*V),a[1],a[2]])});

{
 const q=Q,h=H,v=V,A=256900000n,B=324280000n,L=180150000n,
    I=350000000n,R=410000000n,z0=h-eta,zt=204800000n,mu=50000n,lambda=2000000n;
 const t=p=>p*(q-2n*p)+offset*v, maxT=q*q/8n+offset*v;
 const split=286000000n,cubic=230000000n;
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
  v-4n*zt-9n*mu,5n*zt-v,5n*z0-v+5n*mu,
  171n*z0-9n*q-63n*split-32n*(5n*z0-v+5n*mu),
  171n*z0-23n*q-14n*B-32n*(5n*z0-v+5n*mu),
  171n-5n*32n,7n*split-2n*q,
  15n*zt+v-3n*q-3n*split,15n*zt+v-5n*q+4n*split
 ];
 for(const [i,c] of checks.entries())if(c<=0n)throw Error("fixed width "+i);
 let pole=0;for(let j=0;j<9;j++)pole+=Math.max(0,18-j-(j+3*(Math.floor((j+1)/2)+1)+1));
 if(pole!==32)throw Error("pole cost");
 if(9+7*2!==23||63-7*7!==14||6+1>8)throw Error("shear cost");
 console.log({outerChecks:checks.length,poleLoss:pole,shearCost:"23+14p"});
}
