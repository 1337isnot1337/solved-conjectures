// Erdős dot 2, #145. Retuned four-root budgets in the shortened 4.005 sliver.
// For degree >=5 with either x^7 or x^4Z, set a=p-r and g=h-t.
// Choose j=4ag/(a-g)-.000005, so a*j/(4a+j)<g with uniform slack.
// The expression is increasing in g and decreasing in a, justifying
// the outward bounds below. This directly certifies the unequal box
// weight inequality (the test 'weight' checks only a>g).
// For ordinary degree >=6 use j=6g-.000005. The respective quartic
// budgets are 9g-.00001 and 9g-.000005. The smaller fixed slack still
// absorbs logarithms and the previously permitted small determinant
// epsilon. Only finite analogues of earlier fit conditions are used.
// Windows use slope -.8 (in h): r5=.15368-.8(h-.157562),
// r6=.15130-.8(h-.157562). The weakened r+.00002 jet radii give E caps
// .540862 and .519442 respectively, both maximized at the left endpoint.
// These improved caps do not claim completeness of the contour union.
;(()=>{
const Q=1000000000n,H0=157562000n;
const ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
const T=p=>p*(Q-2n*p);
function verify(R,S,kDegree,H1){
 let n=0,lo=Q,types=[0,0,0];
 for(let h=H0;h<H1;h+=1500n){
  const H=min(H1,h+1500n),rlo=R-S*(H-H0)/100n-1n,rhi=R-S*(h-H0)/100n+1n;
  const Plo=Q-ceil(5010n*H,1000n)-1000n,Phi=ceil(4010n*H,3000n)+1000n;
  for(let p=Plo;p<Phi;p+=3000n){
   const P=min(p+3000n,Phi),g0=h-ceil(T(P),Q-H)-100n,g1=H-T(p)/(Q-h)-100n;
   const a0=p-rhi,a1=P-rlo,j0=4n*a1*g0/(a1-g0)-5000n,j1=ceil(4n*a0*g1,a0-g1)-5000n,k0=kDegree*g0-10000n,k1=kDegree*g1-10000n;
   const common={
    horizontal:a0, roundJ:j0-a1,roundK:k0-a1,positiveB:6n*p-Q,
    c3sign:Q-2n*P-3n*rhi-j1,tail4:k0-4n*P+5n*rlo,strip4:k0-4n*P-H+Q,
    strip3:Q-H-4n*rhi,weight:a0-g1,degreeWeight:3n*a0-j1,den3:j0-Q+2n*p+4n*rlo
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
 return {n,types,lo:String(lo)};
}

console.log(verify(153680000n,80n,9n,157732000n));
})();

;(()=>{
const Q=1000000000n,H0=157562000n;
const ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
const T=p=>p*(Q-2n*p);
function verify(R,S,kDegree,H1){
 let n=0,lo=Q,types=[0,0,0];
 for(let h=H0;h<H1;h+=1500n){
  const H=min(H1,h+1500n),rlo=R-S*(H-H0)/100n-1n,rhi=R-S*(h-H0)/100n+1n;
  const Plo=Q-ceil(5010n*H,1000n)-1000n,Phi=ceil(4010n*H,3000n)+1000n;
  for(let p=Plo;p<Phi;p+=3000n){
   const P=min(p+3000n,Phi),g0=h-ceil(T(P),Q-H)-100n,g1=H-T(p)/(Q-h)-100n;
   const a0=p-rhi,a1=P-rlo,j0=6n*g0-5000n,j1=6n*g1-5000n,k0=kDegree*g0-5000n,k1=kDegree*g1-5000n;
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
 return {n,types,lo:String(lo)};
}


console.log({conditionalDegreeSix:verify(151300000n,80n,9n,157732000n)});
})();


const h0=157562000n,Q=1000000000n;
if(9n*153700000n-(Q-h0)!==540862000n||9n*151320000n-(Q-h0)!==519442000n)throw Error("E caps");
