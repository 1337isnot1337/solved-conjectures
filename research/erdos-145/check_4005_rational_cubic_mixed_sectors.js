// Erdős dot 2, #145. Rational-shear and mixed-support four-root sectors
// of the 4.005 draft. Seven boxes are certified, not the whole branch.
//
// Let (s,u,w,a) be the four near-root exponents. Use the stronger generic
// radius .15385-1.04(h-.157562) from the unequal-box check; delete its
// root windows and relative derivatives through order nine. With
// U0..U3 small, W7,W8,W9 on (D0,D1,U4) have limiting coefficient rows
// (40,-16,-4),(-25,0,5),(0,25,-6), determinant -100. Consequently
// E<=9r'-v after the deletion. The qualified degree-six raw count uses
// r6=.15140-1.04(h-.157562), and analogously leaves E<.521.
// Thus in the boxes here, a stage centered at a remaining point admits
// an integer cubic shear with C7=C6=0: any degree >=6 alternative,
// including the quartic target, was already eligible for that count.
//
// Under C7=C6=0 take the primitive common denominator b0 of the
// two leading coefficient ratios c3/b and c2/b. Dividing the existing
// shear by the gcd for these two coefficients cannot worsen their
// absolute approximation errors. Round the low two model coefficients
// of b0*f independently to integers. Put ell=log_X b0.
// The dominant U2 test of the preceding cancellation note works
// even if eps2 is not small enough for outright noncancellation:
// if q6>B_*=w+a, u-w has power slack and the two eps3 terms have
// savings >B_*, exact C6=0 instead forces |eps2|>>X^(-B_*).
// Hence ell <= j+2p+2r6-1+B_* + O(1/log X), from the existing quadratic
// approximation inequality. This improves the generic j-c4 cap.
// There is a separate bound ell<=j+2p+3r6-1+a when w-a has a power
// gap and q7>a: the exact C7 identity makes eps3 dominated by U3.
// Both caps are used: type 2 when U2 controls the quadratic coefficient,
// and type 3 when U3 controls the cubic coefficient.
//
// In the integer cubic coordinate Z=b0 q-P3, its regular model on
// the circle of exponent t has scale at most
// max(p-t, j+2(r6-t), j+3(r6-t), ell+(1-2p)-4t, 0).
// The correction on the formal parameter circle adds the option
// ell+(1-2p)-d(t), so J is the maximum of those five terms and
// that option. The analytic projection remains valid with linear D
// by the cancellation-free expression for the small quadratic root
// used in check_4005_linear_five_roots.js.
//
// Mixed basis. The sheared polynomial has pure x degree <=5 and
// nonzero mixed x^4 Z coefficient -b0*B4. Give Z relative weight
// lambda in (2,3), making x^4 Z its leading monomial (x Z^2 loses).
// Therefore the following support is independent modulo the component:
// pure x^i of i up to A N+O(1), and x^i Z^j for i=0,1,2,3, j>=1
// through (1-A)N/4+O(1). ALL principal columns must be from the
// vertical family, so their fractions satisfy sum x_i<=C=1-A.
// The determinant margin, normalized by 2/N^2, is
// z-R-(p-R)A^2-J0*C^2/4 + 2 sum_i(R-r_i)x_i
// + sum_i [(r_i-R)+(J0-J_i)/4+beta_i/(2g_i)]x_i^2
// + sum_{i<j}[2(min(r_i,r_j)-R)+(J0-max(J_i,J_j))/2]x_ix_j.
// Here the Taylor degrees cost the usual maximum high-index loss;
// the j-index is repeated FOUR times, so assign the largest benefits
// J0-J_i to the smallest available indices in that family.
// The retained pole spaces have g_i=1 in these strictly separated boxes.
// Write x_i=C*y_i to use the unit simplex for exact testing.
// For fixed fractions the coefficient of a max-affine R is
// A^2-(1-sum x_i)^2<=0, and that of J0 is (sum x_i)^2/4-C^2/4<=0.
// This validates corner testing when each contour mode is fixed.
// Depending on the box, we retain all four roots with K=8, or the
// nearest three with K=7. Check that the active radius form stays
// active at every vertex (hence throughout that rational box). No stage-width pole occurs.
// The checks use outward uniform h,p,r,j bounds across the width band.
// This does not settle the balanced/nonsymmetric complement or 4.005.
"use strict";
function det(A){if(!A.length)return 1n;return A[0].reduce((d,a,i)=>d+(i%2?-a:a)*det(A.slice(1).map(row=>row.filter((_,j)=>i!==j))),0n);}

function onSimplex(F,L,A){
 if(L.length===1){
   const a=A[0][0],b=L[0];
   return F>0n && 2n*(F+b)+a>0n && (a<=0n || b>=0n || -b>=a || 2n*F*a>b*b);
 }
 if(L.length===2){
   const [l,m]=L,[a,b]=A[0],c=A[1][1];
   let ok=true;
   const check=(x,y,d)=>{
    if(d<0n){x=-x;y=-y;d=-d;}
    if(d>0n&&x>=0n&&y>=0n&&x+y<=d)
      if(2n*(F*d*d+(l*x+m*y)*d)+a*x*x+2n*b*x*y+c*y*y<=0n)ok=false;
   };
   check(0n,0n,1n);check(1n,0n,1n);check(0n,1n,1n);
   check(-l,0n,a);check(0n,-m,c);
   const d=a-2n*b+c,x=-l+m-b+c;
   check(x,d-x,d);check(-c*l+b*m,-a*m+b*l,a*c-b*b);
   return ok;
 }

 let pass=true;
 const check=(n,d)=>{
   if(d<0n){d=-d;n=n.map(x=>-x)}
   if(d===0n||n.some(x=>x<0n)||n.reduce((a,b)=>a+b,0n)>d)return;

   let val=2n*F*d*d;
   for(let i=0;i<A.length;i++){
    val+=2n*L[i]*n[i]*d;
    for(let j=0;j<A.length;j++)val+=A[i][j]*n[i]*n[j];
   }
   if(val<=0n)pass=false;
 };
 check(new Array(A.length).fill(0n),1n);
 for(let mask=1;mask<(1<<A.length);mask++){
  const I=Array.from({length:A.length},(_,i)=>i).filter(i=>mask>>i&1);
  for(const cap of [false,true]){
   let M=I.map(i=>[...I.map(j=>A[i][j]),...(cap?[1n]:[])]);
   let b=I.map(i=>-L[i]);
   if(cap){M.push([...I.map(()=>1n),0n]);b.push(1n)}
   const d=det(M),n=new Array(A.length).fill(0n);
   if(!d)continue; // A stationary flat on a face reaches some boundary face.
   I.forEach((i,k)=>n[i]=det(M.map((row,j)=>row.map((x,l)=>l===k?b[j]:x))));
   check(n,d);
  }
 }
 return pass;
}


const Q=1000000000n,D=100000n, I=x=>BigInt(x)*D;
const p=I(210930000),b=I(581159000),v=I(842200000),r=I(153870000),r6=I(151400000);
const j=I(79932000),z=I(157561000),e=I(2000),slack=I(100000);
const min=(...x)=>x.reduce((a,b)=>a<b?a:b),max=(...x)=>x.reduce((a,b)=>a>b?a:b);
function verify(T,ks,A,blend,kind,cut,K,active){
 const S=T.map(I),[s,u,w,a]=S,E=s+u+w+a,B=w+a;
 const q6=v+E-6n*r,q7=v+E-7n*r,q8=v+E-8n*r,ee=min(q7,B),c=min(q8,a,ee);
 if(!(s>u+e && u>w+e && w>a+e && E>I(521000000)))return false;
 if(kind===2){if(!(u>w+slack&&q8>slack&&q6>B+slack&&min(2n*a+c,a+ee,2n*ee)>B+slack))return false;}
 else if(!(w>a+slack&&q7>a+slack))return false;
 // Conservative primitive denominator bound from the dominant U2 case.
 const ell=kind===2?j+2n*p+2n*r6-Q*D+B:j+2n*p+3n*r6-Q*D+a;
 const C0=t=>max(p-t,j+2n*(r6-t),j+3n*(r6-t),ell+b-4n*t,0n);
 const J=(t,d)=>max(C0(t),ell+b-d);
 const W=(K,t)=>min(v+E-K*(r-t),(K+1n)*t);
 const kk=BigInt(cut),K0=BigInt(K),out=cut===3?a:0n;
 const C=[(S[cut]??0n)+e,K===2*cut?0n:(K0*r-v-E+2n*out)/(K0-2n*kk)+e,2n*out/(K0+1n-2n*kk)+e];
 if(C[active]!==max(...C))return false;
 const R=((10n-BigInt(blend))*C[active]+BigInt(blend)*S[cut-1])/10n,J0=J(R,kk*R+out);
 if(!(R<S[cut-1]&&R<r&&(K!==2*cut||v+E-K0*r>2n*out)))return false;
 const SS=S.slice(0,cut);
 const beta=SS.map((t,i)=>W(BigInt(ks[i]),t)-2n*(BigInt(i)*t+S.slice(i).reduce((a,b)=>a+b,0n))-I(800));
 if(beta.some(x=>x<=0n))return false;
 const Jv=SS.map((t,i)=>J(t,BigInt(i)*t+S.slice(i).reduce((a,b)=>a+b,0n)));
 const H=100n-BigInt(A),V=BigInt(A);
 const F=40000n*(z-R)-4n*(p-R)*V*V-J0*H*H,L=SS.map(t=>800n*(R-t)*H);
 const M=SS.map((t,i)=>SS.map((w,j)=>H*H*(8n*(min(t,w)-R)+2n*(J0-max(Jv[i],Jv[j]))+(i===j?4n*beta[i]:0n))));
 return onSimplex(F,L,M);
}
function centerOrders(T){
 const E=T.reduce((a,b)=>a+b);
 return T.map(t=>[6,7,8,9].reduce((i,j)=>Math.min(842200000+E-j*(153870000-t),(j+1)*t)>Math.min(842200000+E-i*(153870000-t),(i+1)*t)?j:i));
}
let count=0;
for(const [kind,T] of [
 [2,[143000000,137000000,133000000,127000000]],
 [2,[142000000,138000000,132000000,127000000]],
 [2,[150000000,135000000,131000000,125000000]],
 [2,[138000000,136000000,135000000,133000000]],
 [3,[147000000,146000000,144000000,101000000]],
 [3,[150000000,146000000,144000000,98000000]],
 [3,[152000000,145000000,137000000,105000000]],
]){
 let accepted=false;
 for(let radius of [1000000,500000,200000,100000,50000,20000]){
  const ks=centerOrders(T);let ok=false;
  search:for(const cut of [4,3])for(const K of cut===4?[8,9]:[6,7,8,9])for(const active of [0,1,2])
  for(const A of [35,36,37,38,39,40,41])for(const blend of [0,3,5,7,8,9]){
   if(Array.from({length:16},(_,i)=>T.map((t,j)=>t+((i>>j&1)?radius:-radius))).every(x=>verify(x,ks,A,blend,kind,cut,K,active))){
    console.log({kind,T,radius,ks,A,blend,cut,K,active});ok=true;break search;
   }
  }
  if(ok){count++;accepted=true;break;}
 }
 if(!accepted)throw Error("no sector "+T);
}
console.log({count});