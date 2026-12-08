// Exact endpoint tests for raw quadratic/cubic shears on first-block components.
const Q=10000000n*3000n*7n*8n;
const eta=Q/10000000n,kappa=Q/1000000n;
const min=(...xs)=>xs.reduce((a,b)=>a<b?a:b);
const bands=[
 {tag:"narrow",h:160590n,pn:98n,pd:75n,p0:208400n,rows:[[6n,364n,214n],[5n,405n,250n],[4n,447n,286n],[0n,465n,302n]]},
 {tag:"fourth power",h:160200n,pn:4n,pd:3n,p0:207000n,rows:[[6n,390n,237n],[5n,429n,271n],[4n,468n,305n],[0n,484n,319n]]},
];
let count=0,low=1;
for(const band of bands){
 const h=band.h*Q/1000000n,v=Q-h,p=band.pn*h/band.pd+kappa,p0=band.p0*Q/1000000n;
 const T=p=>p*(Q-2n*p)+eta*v;
 const L0=(3n*Q+9n*p0-52n*h+55n*eta)*v+24n*T(p0);
 if(!(L0<0n&&5n*T(p0)<v*v&&v*v<6n*T(p0)))throw Error("lower p elimination");
 for(const [d,E,G] of band.rows)for(const [j,K] of [[8n,E],[7n,G]]){
  const r=(v+K*Q/1000n)/j;
  const rlo=(8375n*Q/10000n+K*Q/1000n)/j;
  if(4n*r>=8375n*Q/10000n)throw Error("strip error");
  let M,den;
  if(d){
   if(!(6n*r<Q&&3n*(187499n*Q/1000000n+rlo)>Q))throw Error("simultaneous exponent signs");
   M=(3n*d*h-Q-3n*p+9n*r)*v-3n*d*T(p);den=3n*d*Q*v;
  }else{
   M=min(12n*(h*v-T(p))-2n*(p-r)*v,12n*(h*v-T(p))-((Q-5n*r)*v),12n*(h*v-T(p0))-2n*(Q-2n*p0-3n*r)*v);
   den=12n*Q*v;
  }
  if(M<=0n)throw Error("block budget");
  low=Math.min(low,Number(M)/Number(den));count++;
 }
}

const h=157890n*Q/1000000n,v=Q-h,p=4n*h/3n+kappa,T=p*(Q-2n*p)+eta*v;
const pmax=4n*(160200n*Q/1000000n)/3n+kappa;
if(!(9n*pmax<2n*Q))throw Error("nonzero cubic shear");
for(const [j,K] of [[8n,365n],[7n,215n]]){
 const r=(v+K*Q/1000n)/j,rlo=(8375n*Q/10000n+K*Q/1000n)/j;
 if(!(6n*r<Q&&3n*(187499n*Q/1000000n+rlo)>Q))throw Error("linear-D shear signs");
 const M=(21n*h-Q-3n*p+9n*r)*v-21n*T;
 if(M<=0n)throw Error("linear-D block budget");
 low=Math.min(low,Number(M)/Number(21n*Q*v));count++;
}
const mu=Q/20000n,R=97000n*Q/1000000n,E=215000n*Q/1000000n;
if(!(7n*R-2n*E-6n*mu>0n&&8375n*Q/10000n-E-6n*(186n*Q/1000n-R)-6n*mu>0n
 && 2n*(h-mu)-p-R>0n && h-mu+80n*Q/1000n>E && E-96n*Q/1000n-80n*Q/1000n<40n*Q/1000n))throw Error("five-root low product");
const cf=(k,s)=>{if(k<0)return 0n;let a=1n;for(let i=1;i<s;i++)a=a*BigInt(k+i)/BigInt(i);return k%2?-a:a;};
const det=a=>a.length===0?1n:a[0].reduce((s,x,j)=>s+(j%2?-x:x)*det(a.slice(1).map(row=>row.filter((_,i)=>i!==j))),0n);
const jet=(u,k)=>[...Array.from({length:4},(_,j)=>u?BigInt(j===k):cf(k-j,2)),...Array.from({length:2},(_,j)=>u?2n*cf(k-j,2):cf(k-j,4))];
for(const [r,expect] of [[4,-400n],[5,160n]]){
 const rows=[...Array.from({length:r},(_,i)=>jet(true,i)),...Array.from({length:6-r},(_,i)=>jet(false,7+i))];
 if(det(rows)!==expect)throw Error("linear-D jets");
}
console.log({exactEndpoints:count,minMargin:low,linearDJetDeterminants:[-400,160]});
