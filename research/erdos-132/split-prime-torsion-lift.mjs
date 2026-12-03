/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

The Erdős–Pach distance conjecture (Erdős–Fishburn Conjecture 4)
asks for every n>=5 distinct planar sites to determine a
positive subdiameter distance occurring on at most n pairs.
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
https://github.com/1337isnot1337/solved-conjectures/issues/1138

THEOREM (nonintegral directions and a split denominator prime).
Normalize the runner-up distance to 1. Let K be an imaginary
quadratic field, and let p split into distinct principal prime
ideals (pi) and (conj(pi)) in O_K, so |pi|^2=p. Suppose, after
translation, that the sites lie in O_K[1/p]. Suppose there is
a spanning tree T on the sites, each of whose edges has integral
squared length. Define L to be the largest sum of edge lengths
on a path of T. If
                        p > L^4/4,
then the conclusion of Erdős #132 holds for this set. The
unit directions here need not be algebraic integers or roots
of unity. In particular for rational planar points with
normalized coordinates in Z[i,1/p] and connected runner-up
graph, this holds for p>(n-1)^4/4 with p=1 mod 4; one may
instead use any available narrower tree bound. No finite
bound on the exponents of the prime denominators is required.

PROOF.
1. Put t0=pi/conj(pi), a point of the unit circle. An oriented
tree displacement z has an integral norm z*conj(z), so if
its valuations at pi and conj(pi) are a,b then a+b>=0.
Choose any integer k with -b<=k<=a. Dividing z by t0^k
now has nonnegative valuations at both primes and is integral
at all other primes already. Thus z=c*t0^k with c in O_K
and |c|=|z|. Fix this monomial as the formal edge displacement
in the same orientation; reverse orientation by negating it.
Root T at an arbitrary site and translate it to 0. Assign
each site the Laurent polynomial obtained by summing its
edge monomials along the root path. The resulting differences
F(X) of two site polynomials evaluate at t0 to their true
displacements and are sums along tree paths. In particular
the sum of the absolute values of their coefficients is <=L.

2. Let F^*(X) be coefficient conjugation followed by X -> 1/X.
On the unit circle, F(X)F^*(X)=|F(X)|^2. The coefficient at
any NONZERO exponent k in that norm polynomial has magnitude
at most L^2/4. In fact with a_j=|[X^j]F| it is bounded by
sum_j a_j*a_(j+k). Partition the integers into the two parity
classes of floor(j/|k|); every pair j,j+k crosses the cut and
appears at most once. The sum is bounded by the product of
the two total masses, at most L^2/4. This gives a factor four
over a crude use of the squared sum of absolute coefficients.

Consider the difference H of two norm polynomials that have
the same value at t0, or the difference between a norm
polynomial taking value 1 there and the constant 1. Then
H is self-conjugate under * and each of its nonconstant
coefficients is bounded by L^2/2 in magnitude. If nonzero
and not constant, it has a nonzero smallest exponent k<0.
Divide H(t0)=0 by t0^k; every remaining term after the
lowest coefficient is divisible by the prime ideal (pi)
in the localization at (pi), since v_pi(t0)=1. Therefore
the nonzero lowest coefficient is itself divisible by (pi).
Its absolute value is then at least sqrt(p): its integer norm
is nonzero and divisible by p. This contradicts p>L^4/4.
A nonzero constant cannot vanish either. It follows that
every original distance equality is a formal identity, and
every original unit pair stays unit on the entire circle.

3. Choose a root of unity t arbitrarily close to t0. In a
small neighborhood of t0 the sites stay distinct, every
strict ordering between different original distance labels
persists, and all original equalities persist by step 2.
Thus these configurations have the identical multiplicities
and still have runner-up distance 1. All specialized sites
are algebraic integers in K(t), a subfield of a CM
cyclotomic compositum (indeed K(t) itself is CM). In
particular their normalized unit differences are integral.
Apply the theorem of research commit
aa1579246230fa814f3b2d8385206b86b087ec37 to the specialized
points. It supplies a rare subdiameter label, which transfers
back to the original finite configuration. This proves
the theorem. The argument doesn't approximate ties: its
purpose is to prove they are exact on the lifted family.

LIMIT. For p=5 and t0=(2+i)/(2-i), |1+t0|=|2-2*t0|,
but the corresponding two norm polynomials are not
identical. Thus one cannot drop the coefficient hypothesis
from the lifting argument. The numerical prime bound is
only a sufficient condition. Multiple denominator primes
are also not covered: coefficients after specializing other
variables can cancel modulo (pi). No claim of a solution
to unrestricted #132.
*/
import assert from "node:assert/strict";
const add=([a,b],[c,d])=>[a+c,b+d];
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c];
const bar=([a,b])=>[a,-b];
const norm=([a,b])=>a*a+b*b;
const zero=[0n,0n];
const plusTerm=(F,k,c)=>F.set(k,add(F.get(k)??zero,c));
function N(F){
  const out=new Map();
  for(const [j,a] of F)for(const [k,b] of F)plusTerm(out,j-k,mul(a,bar(b)));
  return out;
}
const key=F=>[...F].filter(([,c])=>norm(c)).sort((a,b)=>a[0]-b[0]).map(([k,c])=>[k,...c.map(String)]).join(";");
const pow=(z,k)=>{let y=[1n,0n];while(k-->0)y=mul(y,z);return y;};
function evalNorm(F,pi,r){
  // Returns evaluation of the norm on a common denominator |pi|^(4r).
  let w=zero;
  for(const [j,c] of F){
    assert(Math.abs(j)<=2*r);
    w=add(w,mul(c,mul(pow(pi,j+2*r),pow(bar(pi),2*r-j))));
  }
  assert(w[1]===0n);return w[0];
}
const pi=[256n,1n],p=norm(pi);
assert(p===65537n);
for(let d=2n;d*d<=p;d++)assert(p%d!==0n);
// Four independent p-denominator directions and one Gaussian unit;
// six vertices on a unit walk. Repeat with signs and different powers.
let walks=0,checks=0,equalities=0;
for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let d=0;d<4;d++){
  const I=[[1n,0n],[0n,1n],[-1n,0n],[0n,-1n]],steps=[[a,I[0]],[b,I[d]],[0,I[(d+1)%4]],[-a,I[(d+2)%4]],[a+b,I[(d+3)%4]]];
  const vals=new Map();
  for(let i=0;i<5;i++)for(let j=i+1;j<=5;j++){
    const F=new Map();
    for(let k=i;k<j;k++)plusTerm(F,...steps[k]);
    const A=N(F),x=evalNorm(A,pi,6).toString(),y=key(A);
    // Some generated walks repeat a vertex; this test concerns
    // formal equality preservation, including closed subwalks.
    if(vals.has(x)){equalities++;assert(vals.get(x)===y);}
    else vals.set(x,y);
    checks++;
  }
  walks++;
}
assert(equalsSmall());
function equalsSmall(){
  const f=N(new Map([[0,[1n,0n]],[1,[1n,0n]]]));
  const g=N(new Map([[0,[2n,0n]],[1,[-2n,0n]]]));
  return evalNorm(f,[2n,1n],1)===evalNorm(g,[2n,1n],1)&&key(f)!==key(g);
}
console.log({walks,checks,equalities,smallPrimeTieObstruction:true});
