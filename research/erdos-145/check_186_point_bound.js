// Erdős dot 2, #145: fixed-width .186 draft; not independent proof review.
const Q=1000000000n,H=186000000n,V=Q-H,N=36,offset=100n,eta=50000n,ks=[[4,0],[2,1],[1,2],[0,3]];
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
for(let p=280000000n;p<302750000n;p+=20000n){
 const P=min(p+20000n,302750000n);
 for(const k of ks){const a=one(p,P,k);if(a[0]<=0n)throw Error("mask "+[p,P,k,a[0]]);
 if(!least.has(k.join(","))||a[0]<least.get(k.join(","))[0])least.set(k.join(","),[a[0],String(p),a[1]]);}
 boxes++;
}
console.log({boxes,least:[...least].map(([k,a])=>[k,Number(a[0])/Number(Q*V),a[1],a[2]])});

{
 const q=1000000000n,h=186000000n,v=q-h,z=203350000n,
       zl=185950000n,mu=50000n,e=100n,p=302750000n,d=286000000n;
 const checks=[
 36n*zl-4n*q-8n*p-36n*6000000n,
 171n*zl-9n*q-63n*p-32n*(5n*zl-v+5n*mu),
 171n-5n*32n,15n*z+v-3n*q-3n*d,15n*z+v-5n*q+4n*d,
 v-4n*z-9n*mu,5n*z-v,15n*(h-mu)-4n*(q-p),
 3n*(h-mu)-q+2n*280000000n
 ];
 const p0=280000000n,t=p0*(q-2n*p0)+e*v;
 checks.push((27n*h-2n*q-7n*p0-28n*mu)*v-7n*t);
 for(const [i,x] of checks.entries())if(x<=0n)throw Error("join "+i);
 let L=0;
 for(let j=0;j<9;j++) L+=Math.max(0,18-j-(j+3*(Math.floor((j+1)/2)+1)+1));
 if(L!==32)throw Error("pole rank");
 console.log({h:".186",poleLoss:L,strictChecks:checks.length});
}

{
 const q=1000000000n,h=186000000n,v=q-h,e=100n,eta=50000n;
 const L=185900000n,A=280000000n,I=350000000n,R=407100000n;
 const t=p=>p*(q-2n*p)+e*v;
 const maxT=q*q/8n+e*v;
 const checks=[
  t(L),t(R),(h-eta)*v-maxT,v*v-5n*maxT,
  7n*t(L)-v*v,7n*t(A)-v*v,v+q-4n*A,
  v*v-6n*t(I),21n*(h-eta)-9n*q+15n*I,
  q-h-2n*I,2n*(h-eta)-I,q-h-2n*A,
  6n*260000000n-q-2n*h,q-h-3n*260000000n,
  4n*(h-eta)-q+2n*L,
  q-h-4n*201000000n,q-h-3n*222000000n,
  8n*201000000n-q-3n*h,5n*201000000n-q,
  3n*(h-eta)-q+2n*222000000n,
  4n*I-h-q,6n*370000000n-h-2n*q,
  2n*(h-eta)-370000000n,3n*(h-eta)-R,
  h-10000n-L,R-(q-h)/2n-10000n,h-eta-2n*6000000n
 ];
 for(const [i,c] of checks.entries())if(c<=0n)throw Error("outer "+i);
 console.log({outerChecks:checks.length});
}
