// Erdős dot 2, #145. Candidate improvement of the point-bound cutoff
// to h=.187, supporting the large-gap tail. Unreviewed; no subpower
// gap bound or stronger uniform moment theorem is claimed here.
// The direct eight-column band now ends at p=.2845; the conic band
// starts at p=.299. For the join, the clipped Taylor mask checks below
// force cap (A,B,D)=(3,1,0), as in elliptic-strip-residual.md. For a
// quadratic component the transversality threshold can be .0052.
// Below that slope cutoff use the separated-node scale recovery and
// pole cancellation of upper-fourth-pole-cancellation.md, retaining
// its W4/W5 argument but increasing the independent relation support.
//
// General pole loss calculation: on scale alpha=|a|, W=O(M alpha^5),
// U~M alpha, so the n-th correction term is O(alpha^(3n+1)) and has
// pole order at most 2n-1. Multiplying by (w-r)^j cancels all terms
// with 2n-1<=j, which are analytic with fixed-radius coefficient bounds.
// The tail on the small disk has size alpha^(j+3n0+1) for
// n0=floor((j+1)/2)+1. This gives column losses (k-b_j)_+,
// b_j=j+3(floor((j+1)/2)+1)+1, for any fixed chosen j.
// Use 10 pure columns and 9 linear-q columns, orders k>=10 distinct.
// The maximal loss for k=10..18 is 32, with decreasing k paired with
// increasing b_j (positive-part convex rearrangement); higher degrees
// add at most their surplus. The determinant loss is thus at most
// alpha^(-32), giving exponent 171z-9-63p-32(5z-v+5mu)>0.
// The two raw terminal supports at z=.2031 are the old seven columns
// for p<=.286, and {1,d,q,d^2,dq,q^2,d^2q} for p>=.286. The latter
// cannot equal an irreducible cubic of top pure d^3, and is independent.
// Its cost is 5-4p. Both raw determinants gain 15z+v.
// The terminal z satisfies 4z+5mu<v, needed for the pole scale.
// For graphs, in this p range use the ordinary same-class degree-three
// margin 3(h-eta)>1-2p and the old rational denominator reductions.

const Q=1000000000n,H=187000000n,V=Q-H,N=36,eta=100n,ks=[[4,0],[2,1],[1,2],[0,3]];
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,cmp=(a,b)=>a<b?-1:a>b?1:0;
function one(p,P,[i0,j0]){
 const b=Q-2n*p,B=Q-2n*P,T=p*b+eta*V,scores=[];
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
for(let p=284500000n;p<299000000n;p+=20000n){
 const P=min(p+20000n,299000000n);
 for(const k of ks){const a=one(p,P,k);if(a[0]<=0n)throw Error("mask "+[p,P,k,a[0]]);
 if(!least.has(k.join(","))||a[0]<least.get(k.join(","))[0])least.set(k.join(","),[a[0],String(p),a[1]]);}
 boxes++;
}
console.log({boxes,least:[...least].map(([k,a])=>[k,Number(a[0])/Number(Q*V),a[1],a[2]])});

{
 const q=1000000000n,h=187000000n,v=q-h,z=203100000n,
       zl=186950000n,mu=50000n,e=100n,p=299000000n,d=286000000n;
 const checks=[
 28n*zl-3n*q-7n*p-27n*5200000n,
 171n*zl-9n*q-63n*p-32n*(5n*zl-v+5n*mu),
 171n-5n*32n,15n*z+v-3n*q-3n*d,15n*z+v-5n*q+4n*d,
 v-4n*z-5n*mu,5n*z-v,15n*(h-e)-4n*(q-p),
 3n*(h-e)-q+2n*284500000n
 ];
 const p0=284500000n,t=p0*(q-2n*p0)+e*v;
 checks.push((27n*h-2n*q-7n*p0-28n*e)*v-7n*t);
 for(const [i,x] of checks.entries())if(x<=0n)throw Error("join "+i);
 let L=0;
 for(let j=0;j<9;j++) L+=Math.max(0,18-j-(j+3*(Math.floor((j+1)/2)+1)+1));
 if(L!==32)throw Error("pole rank");
 console.log({h:".187",poleLoss:L,strictChecks:checks.length});
}
