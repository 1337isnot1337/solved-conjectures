// Erdős dot 2, #145. Use degree seven when the slowest of four roots
// is well separated and a<=.0925, at total E>.498742.
// In the weak radius-r5 jets, q7=v+E-7r5' and q8 are both positive;
// q7>a. Since E is large and s<=.15368, also a>.037, so all four
// roots approach zero by a power. As usual D1 is comparable to M
// from W7,W8 and U0..3=o(M). If w-a>.0001, the unique slowest root
// makes |U3|~M*X^(-a), whereas the U0..2 terms and W7 are smaller.
// At a tentative radius-r7 fit, cancellation C7=0 forces
// 4 D1 eps3=W7+8U0-7U1+6U2-5U3, i.e. |eps3|~X^(-a).
// But fitted c3!=0 and |b*alpha-c3|<<X^(j-3(p-r7)) imply
// |eps3|<<X^(-tau), with tau=3(p-r7)-j>.09259 below,
// because |b*alpha| is bounded below by 1+o(1). Contradiction.
// Thus use r7=.149-1.04(h-.157562) on these eligible centers:
// all cubic fits have degree seven, and quartics have degree nine.
// Count the qualifying derivative/root neighborhoods once per original
// component with this radius. Then E<=9(r7+.00002)-v<=.498742.
// This removes the confirmed hard thin sectors with three fast roots
// and one very slow root, regardless of the primitive denominator.
// The eligibility argument already applies on E>=.464, not just above
// the r7 energy cap: a>=E-3r5>.002 gives U_i=o(M), q8>0 and q7>a.
// It only needs w-a>.0001, now a separate condition unless E>=.493.
// Thus with E>=.464 and a<=.0925 and w-a>.0001 the survivors have
// both s<=.149 and E<=.498742. This is a radius restriction below the
// energy cap too. The other four-root contour cases remain.
;(()=>{
const Q=1000000000n,H0=157562000n;
const ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
const T=p=>p*(Q-2n*p);
function verify(R,S,kDegree,H1){
 let n=0,lo=Q,tau=Q,types=[0,0,0];
 for(let h=H0;h<H1;h+=10000n){
  const H=min(H1,h+10000n),rlo=R-S*(H-H0)/100n-1n,rhi=R-S*(h-H0)/100n+1n;
  const Plo=Q-ceil(5010n*H,1000n)-1000n,Phi=ceil(4010n*H,3000n)+1000n;
  for(let p=Plo;p<Phi;p+=20000n){
   const P=min(p+20000n,Phi),g0=h-ceil(T(P),Q-H)-100n,g1=H-T(p)/(Q-h)-100n;
   const a0=p-rhi,a1=P-rlo,j0=7n*g0-2000000n,j1=7n*g1-2000000n,k0=kDegree*g0-50000n,k1=kDegree*g1-50000n;
   tau=min(tau,3n*p-3n*rhi-j1);
   const common={
    horizontal:a0, roundJ:j0-a1,roundK:k0-a1,positiveB:6n*p-Q,
    c3sign:Q-2n*P-3n*rhi-j1,tail4:k0-4n*P+5n*rlo,strip4:k0-4n*P-H+Q,
    strip3:Q-H-4n*rhi,den3:j0-Q+2n*p+4n*rlo
   };
   for(const [key,v] of Object.entries(common))if(v<=0n)throw Error(key+" "+[h,H,p,P,v]);
   else lo=min(v,lo);
   if(k0>=3n*a1&&k0>Q-2n*p-4n*rlo)types[0]++;
   else if(j0>=2n*a1&&2n*j0>3n*a1+Q-2n*p-4n*rlo)types[1]++;
   else if(j1<2n*a0&&k1<4n*a0&&2n*j0+k0>Q+3n*P-9n*rlo)types[2]++;
   else throw Error("shear "+[h,H,p,P,2n*j0+k0-Q-3n*P+9n*rlo]);
   n++;
  }
 }
 return {n,types,lo:String(lo),tau:String(tau)};
}


console.log({conditionalDegreeSeven:verify(149000000n,104n,9n,157732000n)});
})();


// At E>.498742 and a<=.0925 the separation w-a is automatic:
if(498742000n-2n*153680000n-2n*92500000n<=100000n)throw Error("slow separation");
if(9n*149020000n-842438000n!==498742000n)throw Error("r7 E cap");
