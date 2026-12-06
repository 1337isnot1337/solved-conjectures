// Erdős dot 2, #145. Low-root count and a degree-six noncancellation test
// for the new B4!=0, genuinely linear D cap in the 4.005 draft.
// Scope .157562<=h<=.1578. Does not settle 4.005 or the all-orders problem.
//
// In the normalized horizontal coordinate w, write f=(1+w)^(-2),
// U=B+2Df, W=A+Bf+Df^2. Subscripts are normalized Taylor coefficients.
// Cubic shear of integer ordinate Z=bq-P3 has degree >=5: if its pure
// seventh term c3*(b B4+D1*c3) vanishes, c3 is nonzero and the mixed
// x^4 Z coefficient is D1*c3 !=0, after clearing the denominator.
// Quartic target still has degree nine. The degree-five/square budget
// (j=5(h-t)-.00005, k=9(h-t)-.00005) works at
// r5=.15430-1.04(h-.157562). Count slope neighborhoods and all relative
// derivative sublevels through order nine on original components,
// hence on survivors s<=r5 and |W_i|/M << X^(-q_i),
// q_i=v+E-i*(r5+.00002). This allows the stronger data after one point
// at a time; it does not assume global cancellation of these jets.
//
// Three or fewer near roots: for the nontrivial triple regime w>=.04
// and E>.25, all three roots approach zero by a fixed power and q7>0.
// The exact identity
// W7=-8U0+7U1-6U2+5U3-4B4+16D1
// shows that a cubic shear dropping below degree seven is impossible.
// Indeed its normalized cubic coefficient is -4+o(1) and nonzero,
// so C7=0 implies B4=4D1+o(M). We have U0..U2=o(M) and W7=o(M)
// by the three roots and q7>0. The identity gives U3=o(M).
// This would give four near roots: a subsequential limit of (1+w)^2 U/M
// is a nonzero bounded-degree polynomial with a zero of order >=4.
// Rouché on an arbitrarily small fixed circle around zero forces four
// roots in the selected disk. Nonzeroness of the limit is uniform,
// since the coefficient map from (B,D) to the slope numerator is
// injective (clear the reciprocal-square factor). Thus use the degree
// seven budget at r7=.149-1.04(h-.157562) with eligible centers, then
// its relative derivative and slope neighborhood deletions. The companion
// triple checks use r5 for E<=.25 and r7 for the eligible high range.
// If u<=.08 use the one-pole bound (other two exponents sum <=.16);
// if u>=.08 and w<=.04 use the pair bound. At most two roots and
// s<=.096 are small-product root-free, otherwise use the same one/pair
// bounds. Neither generic r5 nor r7 reaches the stage-width exponent.
//
// Conditional degree six in the remaining four- and five-root sectors:
// put j=6(h-t)-.00005 and r6=.1514-1.04(h-.157562). If C7 vanishes,
// c3/b=-B4/D1 in raw coordinates, nonzero, so b>>X^(5p-1).
// Use normalized shifts eps2=(c2/b)_normalized-3,
// eps3=(c3/b)_normalized+4, where the normalized cubic target is -4.
// Then D1 eps3=4D1-B4 and |eps2| << X^(-tau),
// tau=3p-2r6-j. The exact sixth pure coefficient, in normalized coordinates
// after the shear and divided by b^2 in the original clearing convention, is
//   C6=W6-7U0+6U1-5U2 + eps3 U3 + D0 eps3^2 - B4 eps2.
// This uses f4=5,f5=-6,f6=7 and equality C7=0. All displayed coefficients
// are normalized; the corresponding nonzero condition is unchanged
// by the scaling. The W7 identity above gives
//   4D1 eps3=W7+8U0-7U1+6U2-5U3.
// For five near roots under C7=0, the small U0..U4 and B4≈4D1 force
// D0≈(2/5)D1 and |D1| comparable to M. Let a,b be the two slowest
// exponents, w the next, and u the next after w (s>=u>=w>=a>=b).
// Then U3/M=O(X^(-(a+b))); if u-w has power slack, the unique
// outer triple product gives |U2|~M X^(-(w+a+b)).
// Provided q6,tau,2*min(q7,a+b) each exceed w+a+b by fixed room,
// the -5U2 term strictly dominates. This forces degree >=6 after
// the cubic shear (if C7 did not vanish, that was immediate).
// In five roots max(|W7|,|W8|) is comparable to M (their limiting
// map on D0,D1 is (40,-16),(-25,0)). Thus E<=8(r5+.00002)-v.
// In E>=.344 the comparisons q6,tau,2q7 > 3E/5 hold uniformly.
// Hence u-w and (a+b)-w greater than .0001 suffice in that band.
// Count these eligible observations using the r6 budget, then delete
// eligible relative sublevels; their surviving E cap drops below .369.
//
// For four near roots use s>=u>=w>=a and Bstar=w+a. If q8>0, C7
// cancellation gives D0=(4/5)D1+o(M) from the exact further identity
// W8=9U0-8U1+7U2-6U3+5B4+25D0-40D1; again |D1|~M.
// Set e=min(q7,Bstar), c=min(q8,a,e). Then
// eps3=-5U3/(4D1)+O(X^(-e)) and |5D0-4D1| << M X^(-c).
// Therefore eps3*U3+D0*eps3^2 has saving min(2a+c,a+e,2e);
// this removes the apparent leading square of the slowest root.
// If u-w has power slack, Bstar>0, and q6,tau and that last saving
// each exceed Bstar with fixed room, the dominant outer pair in U2
// gives C6!=0. No universal four-root conclusion is claimed here.
//
// The exceptional 4/5-root sectors where these tests fail remain open
// at this width. This is not an independent review of the 4.003 draft.
"use strict";
;(()=>{
const Q=1000000000n,H0=157562000n;
const ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
const T=p=>p*(Q-2n*p);
function verify(R,S,kDegree,H1){
 let n=0,lo=Q,types=[0,0,0];
 for(let h=H0;h<H1;h+=10000n){
  const H=min(H1,h+10000n),rlo=R-S*(H-H0)/100n-1n,rhi=R-S*(h-H0)/100n+1n;
  const Plo=Q-ceil(5010n*H,1000n)-1000n,Phi=ceil(4010n*H,3000n)+1000n;
  for(let p=Plo;p<Phi;p+=20000n){
   const P=min(p+20000n,Phi),g0=h-ceil(T(P),Q-H)-100n,g1=H-T(p)/(Q-h)-100n;
   const a0=p-rhi,a1=P-rlo,j0=5n*g0-50000n,j1=5n*g1-50000n,k0=kDegree*g0-50000n,k1=kDegree*g1-50000n;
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


console.log({genericDegreeFive:verify(154300000n,104n,9n,157800000n)});
})();
;(()=>{
const Q=1000000000n,H0=157562000n;
const ceil=(a,b)=>(a+b-1n)/b,min=(a,b)=>a<b?a:b;
const T=p=>p*(Q-2n*p);
function verify(R,S,kDegree,H1){
 let n=0,lo=Q,types=[0,0,0];
 for(let h=H0;h<H1;h+=10000n){
  const H=min(H1,h+10000n),rlo=R-S*(H-H0)/100n-1n,rhi=R-S*(h-H0)/100n+1n;
  const Plo=Q-ceil(5010n*H,1000n)-1000n,Phi=ceil(4010n*H,3000n)+1000n;
  for(let p=Plo;p<Phi;p+=20000n){
   const P=min(p+20000n,Phi),g0=h-ceil(T(P),Q-H)-100n,g1=H-T(p)/(Q-h)-100n;
   const a0=p-rhi,a1=P-rlo,j0=6n*g0-50000n,j1=6n*g1-50000n,k0=kDegree*g0-50000n,k1=kDegree*g1-50000n;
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


console.log({conditionalDegreeSix:verify(151400000n,104n,9n,157800000n)});
})();

;(()=>{
const f=n=>n<0?0n:BigInt((n%2?-1:1)*(n+1)),g=n=>n<0?0n:BigInt((n%2?-1:1)*(n+1)*(n+2)*(n+3)/6);
const dot=(a,F,k)=>a.reduce((r,x,i)=>r+x*F(k-i),0n);
let checks=0;
for(let i=0;i<7;i++){
 const t=Array.from({length:7},(_,j)=>+(i===j)?1n:0n),B=t.slice(0,5),D=t.slice(5);
 const U=Array.from({length:5},(_,j)=>B[j]+2n*dot(D,f,j));
 const W6=dot(B,f,6)+dot(D,g,6),W7=dot(B,f,7)+dot(D,g,7),W8=dot(B,f,8)+dot(D,g,8);
 if(W6!==7n*U[0]-6n*U[1]+5n*U[2]-4n*B[3]+3n*B[4]+16n*D[0]-24n*D[1])throw Error("W6");
 if(W7!==-8n*U[0]+7n*U[1]-6n*U[2]+5n*U[3]-4n*B[4]+16n*D[1])throw Error("W7");
 if(W8!==9n*U[0]-8n*U[1]+7n*U[2]-6n*U[3]+5n*B[4]+25n*D[0]-40n*D[1])throw Error("W8");
 checks+=3;
}
const Q=1000000000n,h0=157562000n,h1=157800000n,r5p=154320000n,r6p=151420000n;
const vmax=Q-h0,vmin=Q-h1;
const Emax=8n*r5p-vmax; // 8r5'-v decreases with h
const E6max=8n*r6p-vmax;
const pmin=Q-(5010n*h1+999n)/1000n-1000n;
const tmin=pmin*(Q-2n*pmin)/vmax+100n;
const jmax=6n*(h1-tmin)-50000n,tau=3n*pmin-2n*(r6p-20000n)-jmax;
const lowE=344000000n;
if(!(Emax<393000000n&&E6max<369000000n&&5n*tau>3n*Emax&&
    5n*(vmin+lowE-6n*r5p)>3n*lowE&&
    10n*(vmin+lowE-7n*r5p)>3n*lowE&&
    vmin+250000000n>7n*r5p))throw Error("eligibility margins");
console.log({jetIdentities:checks,fiveRootE5:Number(Emax)/Number(Q),fiveRootE6:Number(E6max)/Number(Q),tau:Number(tau)/Number(Q)});
})();
