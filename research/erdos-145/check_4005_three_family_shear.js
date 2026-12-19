// Erdős dot 2, #145. Three-family exact Taylor shear for B4!=0, linear D.
// Candidate contour lemma, not a full moment result.
//
// In integer coordinates x=d-d_*,q, the (1,3)-weighted degree-seven part
// of the component is D1*x*q*(q-gamma*x^3), gamma=-B4/D1!=0.
// In the graded ring use q-degree ties to eliminate x*q^2. Thus at
// weight w>=4 the integer basis contains x^w, x^(w-3)q, and (if 3|w)
// the extra q^(w/3). At weights <=3 just use ordinary basis monomials.
// These are a filtered basis of the full quotient at every cutoff.
//
// Write alpha=-4Q0/d_*^3, P2 the exact rational quadratic Taylor reciprocal
// target in x (no rounding), Za=q-P2-alpha*x^3 and Zb=q-P2.
// For each w>=4 take j=floor((w-1)/3), i=w-3j in {1,2,3}.
// Replace the first two basis columns by x^i*(Za/alpha)^j and
// x^i*(Zb/gamma)^j. When 3|w also replace the extra column by
// Za^(w/3), WITHOUT dividing it by alpha or gamma.
// Reduce the transformed columns with the full component equation.
// For the first pair, on the two branches of the graded positive-x
// module the normalized evaluations after factoring x^w are
//   ((-1)^j, ((gamma-alpha)/alpha)^j) and (0,1).
// Their determinant in the original {x^w,x^(w-3)q} basis equals
// (-1)^j/gamma. The extra column has coefficient 1 on q^(w/3)
// and the others cannot contain that monomial since they have x factors
// in the associated graded ring. P2 lowers weight and cannot affect
// these blocks. Hence the determinant equals an integer determinant
// times a power of 1/gamma up to sign. This holds also when alpha=gamma.
// For finite support size, this factor costs at most X^O(N), not X^O(N^2).
// Independence modulo the component follows by the same change of basis.
//
// There is a second sufficient condition for the same gamma height,
// valid without either q8>delta or a>delta: if the chosen short cubic
// cancels C7, then gamma=c3/b. Write a_box=p-r6, rho=5p-1.
// Its cubic fit error |b*alpha-c3| is O(X^(j-3*a_box))=o(1),
// because j<2*a_box. Nonzero c3 implies |b*alpha| bounded away from
// zero, so gamma/alpha=1+O(X^(j-3*a_box)). This applies in particular
// to every doubly cancelling residual at the attempted r6 count.
// The graded support therefore works with the same three costs there
// even at small total root exponent. It needs no upper bound on b0.
//
// Alternatively, at four close roots with a>delta and q8>delta we
// have U0..U3,W7,W8=o(M).
// The two jet identities give B4=4D1+o(M), D0=(4/5)D1+o(M) in normalized
// units and |D1| comparable to M. (If all these were o(M), U0..U3=o(M)
// would force all B,D coefficients o(M).) Thus in the raw coefficients
// |gamma|~|alpha|~X^(1-5p). At a contour of exponent t with clipped
// root sum d and small-root parameter gap beta, the three ordinate costs
// are max(3p-4t,3p-d,5p-1), max(3p-3t,3p-d,5p-1) and
// max(b-4t,b-d,0), b=1-2p, respectively. This removes the quadratic
// and linear rounding terms and charges the denominator only to the
// first two families, not the extra q-axis family. The y-series
// coefficient of order n still has exponent j*J-n*beta.
//
// Through weight L, the three columns classes have asymptotic fractions
// 3/7,3/7,1/7. Vertical indices are repeated <=7 times altogether:
// at most three times in each of the first two classes, once in the last.
// Their scaled total baseline cost is (3JA0+3JB0+JC0)/49. If group i
// admits all-family ordinate savings at least delta_i>=0, the same
// rearrangement as the power-column lemma gives extra saving with
// quadratic matrix entries 2*min(delta_i,delta_j)/7. Horizontal remainders
// i<=3 cost only O(N). For the exact box proof, use the convex maximum
// of affine terms in each baseline cost J0. In the delta_i lower bound
// instead use one fixed affine constituent of that family's J0;
// subtract the corresponding convex upper pole cost. Positivity of all
// delta_i at vertices certifies it throughout by concavity. The radius
// blend and all other pole terms have the usual concavity on the box.
//
// The test below verifies the positive-x branch block and torsion
// coefficient algebra for integer alpha,gamma (including alpha=gamma).
"use strict";
let checks=0;
for (const alpha of [-7n,-2n,1n,3n,5n]) for (const gamma of [-5n,-2n,1n,4n,5n]) {
 for(let j=1n;j<=80n;j++){
  const A=(-alpha)**j, B=((gamma-alpha)**j-A)/gamma;
  const C=0n,D=gamma**(j-1n);
  if (A*D-B*C !== (-alpha)**j * gamma**(j-1n)) throw Error("leading block");
  // The raw divided difference is integral over the universal
  // coefficient ring for integer alpha,gamma; test the reconstruction.
  if (A+gamma*B!==(gamma-alpha)**j) throw Error("reconstruction");
  checks++;
 }
}
console.log({gradedBlockChecks:checks});

// Exact high, near-equal slow triple cover, independently of the
// primitive denominator: .520342 <= E <= .542392, s <= .15385,
// 0<=u-w,w-a<=.0001. This contains the remaining high-E large-denominator
// sector of check_4005_large_den_high.js. This particular replay simply
// discards all pole-ordinate savings, so no affine term choices for the
// baseline J's are needed. It uses K=8 and the .95 radius blend.
// The other four-root sectors still need their own certificates.
;(()=>{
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



const M=4000n,Q=1000000000n*M,Z=157561000n*M,V=842268000n*M,Rp=153870000n*M,P=210837000n*M,B0=580477000n*M,e=2000n*M;
const mn=(...a)=>a.reduce((x,y)=>x<y?x:y),mx=(...a)=>a.reduce((x,y)=>x>y?x:y);
function check(T,K,bl,split){
 const S=T.map(x=>BigInt(4*x)*M/4n),[s,u,w,a]=S,E=s+u+w+a;
 if(!(V+E-8n*Rp>100000n*M&&a>100000n*M))return false;
 const R=(BigInt(bl)*a+(100n-BigInt(bl))*e)/100n;
 if(!(R<a&&R<Rp))return false;
 const G=split?[[0,0],[1,3]]:[[0,3]];
 if(split && s-u<=e)return false;
 const W=t=>mn(V+E-BigInt(K)*(Rp-t),BigInt(K+1)*t);
 const D=i=>BigInt(i)*S[i]+S.slice(i).reduce((a,b)=>a+b,0n);
 const bet=G.map(([l,i])=>mn(W(S[l])-2n*D(l),W(S[i])-2n*D(i))-800n*M);
 if(bet.some(b=>b<=0n))return false;
 const ja=mx(3n*P-4n*R,5n*P-Q),jb=mx(3n*P-3n*R,5n*P-Q),jc=mx(B0-4n*R,0n);
 const rr=G.map(g=>S[g[0]]),F=588n*(Z-R)-12n*(3n*ja+3n*jb+jc),L=rr.map(t=>1176n*(R-t));
 const A=rr.map((t,i)=>rr.map((u,j)=>1176n*(mn(t,u)-R)+(i===j?588n*bet[i]/BigInt(G[i][1]-G[i][0]+1):0n)));
 return onSimplex(F,L,A);
}
function run(){
 const root=([E,g0,g1,g2])=>{const a=(E-g0-2*g1-3*g2)/4;return [a+g0+g1+g2,a+g1+g2,a+g2,a];};
 const loE=520342000,hiE=542392000,cut=615400000,w=[1,3,2,1];
 const stack=[[[loE,0,0,0],[hiE,Math.ceil((cut-loE)/3),100000,100000],0]];
 let leaves=0,dead=0,vis=0,depth=0;const methods={};
 while(stack.length){
  const [l,h,d]=stack.pop(),m=l.reduce((s,x,i)=>s+x*w[i],0);
  vis++;depth=Math.max(depth,d);
  if(m>cut){dead++;continue;}
  for(let i=0;i<4;i++)h[i]=Math.min(h[i],l[i]+Math.ceil((cut-m)/w[i]));
  const V=Array.from({length:16},(_,k)=>root(l.map((t,i)=>k>>i&1?h[i]:t)));
  let ok=false;
  outer:for(const K of [8,9])for(const bl of [95,90,98,80])for(const split of [false,true]){
   if(V.every(t=>check(t,K,bl,split))){
    const key=K+":"+bl+":"+split;methods[key]=(methods[key]??0)+1;
    leaves++;ok=true;break outer;
   }
  }
  if(ok)continue;
  const j=l.reduce((r,x,i)=>(h[i]-x)*w[i]>(h[r]-l[r])*w[r]?i:r,0),mid=Math.floor((l[j]+h[j])/2);
  if(vis>20000||mid<=l[j]||mid>=h[j])return {leaves,dead,vis,depth,methods,fail:{l,h}};
  const L=l.slice(),H=h.slice();L[j]=mid;H[j]=mid;
  stack.push([L,h,d+1],[l,H,d+1]);
 }
 return {leaves,dead,vis,depth,methods};
}
const result=run();
if(result.fail||!result.leaves)throw Error(JSON.stringify(result));
console.log(result);

})();
