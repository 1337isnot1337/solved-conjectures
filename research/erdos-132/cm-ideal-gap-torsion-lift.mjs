/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture: every n>=5 distinct planar
points determine a positive subdiameter distance on at most n
unordered pairs (Erdős–Fishburn, Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
Tracking https://github.com/1337isnot1337/solved-conjectures/issues/1138

IDEAL-LIFT THEOREM. Normalize the runner-up distance to 1.
Let the translated points lie in a CM field K. Let a be a
nonzero integral ideal of O_K with a and its conjugate coprime.
Let T be a spanning tree on the points. For each oriented
tree displacement z assume there is an integer k_z such that
(z)*(conj(a)/a)^k_z is an integral ideal. Use the same k_z
on reversing the displacement. Let S be the set of chosen
integer exponents and let D_S be the least positive gap
between elements of S-S. If S is a singleton the theorem
holds without a bound. For each embedding sigma:K -> C let
L_sigma be the weighted diameter of T computed with edge
lengths |sigma(z)|. If
         N_K(a)^D_S > product_sigma ( L_sigma^2/2 ),
then this configuration satisfies Erdős #132.
This extends research commit 95cede50eedef5a0a5923085e5c38c80c4132092:
the prime ideals need not be principal; arbitrarily small
primes can work when the exponent-difference set is sparse;
and aligned prime factors can contribute their ideal norms
multiplicatively with no prime hierarchy.

1. Principalize a power: let h>=1 satisfy a^h=(alpha), using
finiteness of the ideal class group. Choose t with
t^h=alpha/conj(alpha). The numerator ratio has absolute
value 1 under every complex embedding of K, since K is CM.
Consequently every embedding of E=K(t) sends t to a point
of absolute value 1. Conjugation on E preserves K and
sends t to t^-1, so every embedding of E commutes with it
(on both generators). Its fixed field is totally real and
E is a totally imaginary quadratic extension of it. Thus
E is CM. The fractional ideal of t is (a/conj(a)) O_E:
raisers to the hth power agree by construction, and the
fractional ideal group is free on prime ideals. The coprime
condition persists in the extension. Hence every
c_z=z*t^(-k_z) is integral, with |sigma(c_z)|=|sigma(z)|
in every embedding sigma of E (using its restriction on z).

2. Put z=t^k_z*c_z formally equal to X^k_z*c_z on the tree
and sum along paths from one root. All site differences are
Laurent polynomials F(X) with exponents in S and coefficients
in O_E. Let F^* apply conjugation to coefficients and invert
X. The squared-length polynomial is F*F^*. For each embedding
sigma of E, the total absolute mass of the sigma-images
of path coefficients is bounded by L_sigma. Hence for any
nonzero exponent j the sigma-image of the corresponding
coefficient of F*F^* has absolute value <=L_sigma^2/4.
Indeed, join the integer index k to k+j. This is bipartite
by parity of floor(k/|j|), and its sum of products of masses
is at most the product of the two color-class masses.

3. Consider a difference H of two squared-length polynomials
that agree at t, or one equalling 1 at t minus the constant 1.
It is self-conjugate under *. If H is not identically zero,
it is nonconstant and its lowest exponent m is negative.
Every exponent of H belongs to S-S (also contains 0).
For every prime P of E dividing a O_E, the valuation
of t is v_P(a O_E)>0, since the conjugate ideal is coprime.
Dividing H(t)=0 by t^m therefore forces the leading
coefficient b_m to have v_P(b_m)>=D_S*v_P(a O_E); this
holds simultaneously for all P, including ramified ones.
Thus (b_m) is divisible by (a O_E)^D_S. Its absolute norm
is at least N_K(a)^(D_S*[E:K]). On the other hand all
its conjugates have magnitude <=L_sigma^2/2 by part 2
(with sigma restricted to K). So its absolute norm is at
most [product_(sigma:K->C) (L_sigma^2/2)]^[E:K], a contradiction.
If S has one element, H is a constant and the identity
follows without a norm comparison.

4. Specialize X at a root of unity sufficiently close to t
in the chosen original complex embedding. The points stay
distinct, all equalities (including the unit label) hold
identically, and the strict ordering of unequal lengths
persists by continuity. The specialized points are integral
in a CM field, the compositum of E and the cyclotomic field.
It is CM by the same conjugation argument on generators.
Thus the theorem of commit
aa1579246230fa814f3b2d8385206b86b087ec37 gives a rare
subdiameter label in the specialization, and hence in the
original configuration. Approximation is used only after
proving all ties are formal identities.

IMAGINARY QUADRATIC CONSEQUENCES. For an arbitrary split
rational p, take a to be either prime above p, and assume
coordinates in O_K[1/p] with a spanning tree of integral
squared lengths. The two valuations on each edge obey
a_z+b_z>=0, so any integer -b_z<=k_z<=a_z makes the required
ideal integral. The bound is p^D_S > L^4/4, with L the usual
weighted tree diameter; p need not be principal. The
checker below uses Q(sqrt(-5)) where the primes above 3
and 7 are not principal: no element has integer norm 3
or 7 (integral ring Z[sqrt(-5)]). Put b=sqrt(-5).
The unit direction t_3=(2+b)/3 has ideal p_3/bar(p_3)
after selecting the appropriate one of the conjugate primes:
2+b has norm 9, is not divisible by 3, and therefore has
ideal p_3^2. Likewise t_7=(2+3b)/7 has ideal p_7/bar(p_7).
For exponents from {0,7,23} the gap is 7, although their gcd
is 1. The individual prime 3 works for a unit walk of at
most six steps since 3^7>6^4/4. Multiplying t_3*t_7 gives
a generator for the ratio of an ideal of norm 21 and its
conjugate. Exponents from {0,3,8} have gap 2, and 21^2>6^4/4,
although neither prime alone passes at gap 2 and L=6.

SCOPE. In a counterexample, no such ideal-balanced tree
and gap certificate can exist. The result does not assert
every configuration admits one. In particular the
valuation vectors of general tree displacements need not
line up along a single ideal ratio and small dense exponent
sets can cause genuine nonformal ties. The full conjecture
remains open.
*/
import assert from "node:assert/strict";
const add=([a,b],[c,d])=>[a+c,b+d];
const mul=([a,b],[c,d])=>[a*c-5n*b*d,a*d+b*c];
const bar=([a,b])=>[a,-b];
const norm=([a,b])=>a*a+5n*b*b;
const zero=[0n,0n], one=[1n,0n];
function pw(x,k){let y=one;while(k-->0)y=mul(y,x);return y;}
const gcd=(a,b)=>b?gcd(b,a%b):a;
function gap(S){
  const I=[...new Set(S.flatMap(a=>S.map(b=>a-b)))].sort((a,b)=>a-b);
  return Math.min(...I.slice(1).map((k,i)=>k-I[i]));
}
function normPoly(steps){
  const c=new Map();
  for(const [a,v] of steps)for(const [b,w] of steps){
    const k=a-b;c.set(k,add(c.get(k)??zero,mul(v,bar(w))));
  }
  return c;
}
const key=c=>[...c.entries()].filter(([,v])=>norm(v)).sort(([a],[b])=>a-b)
  .map(([k,[a,b]])=>[k,a.toString(),b.toString()]).join(";");
for(const p of [3,7])for(let x=-3;x<=3;x++)for(let y=-2;y<=2;y++)assert(x*x+5*y*y!==p);
let walks=0,comparisons=0,matched=0;
for(const [num,den,S,dS] of [[[2n,1n],3n,[0,7,23],7],[[-11n,8n],21n,[0,3,8],2]]){
  assert(norm(num)===den*den&&gap(S)===dS&&gcd(S[1],S[2])===1);
  assert(4n*den**BigInt(dS)>6n**4n);
  const M=Math.max(...S)-Math.min(...S);
  const power=Array.from({length:2*M+1},(_,j)=>{
    const k=j-M;
    return mul(pw(k<0?bar(num):num,Math.abs(k)),[den**BigInt(M-Math.abs(k)),0n]);
  });
  for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let mask=0;mask<64;mask++){
    const steps=Array.from({length:6},(_,j)=>[S[(a*j+b+Math.floor(j/3))%3],[(mask>>j)&1?1n:-1n,0n]]);
    const seen=new Map();
    for(let i=0;i<6;i++)for(let j=i+1;j<=6;j++){
      const polynomial=normPoly(steps.slice(i,j));
      const value=[...polynomial].reduce((r,[k,v])=>add(r,mul(v,power[k+M])),zero);
      assert(value[1]===0n);
      const a=value[0].toString(),b=key(polynomial);
      if(seen.has(a)){matched++;assert(seen.get(a)===b);} else seen.set(a,b);
      comparisons++;
    }
    walks++;
  }
}
console.log({walks,comparisons,matched,nonprincipalPrimes:[3,7]});
