/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full Erdős–Pach distance conjecture: every n>=5 distinct
planar sites determine a positive subdiameter distance
occurring on at most n unordered pairs (Erdős–Fishburn,
Conjecture 4).
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132 and /forum/thread/132
https://arxiv.org/html/2505.04283v5
Tracking: https://github.com/1337isnot1337/solved-conjectures/issues/1138

MULTIVARIATE IDEAL-PEELING CRITERION. Normalize the runner-up
to 1, translate one point to 0, and suppose the points lie
in a CM field K. Pick finitely many integral ideals a_j of
O_K, each coprime to its conjugate; different a_j need not
be disjoint. Choose a spanning tree T and an exponent vector
u_e in Z^r for each edge e, so that for the edge vector z_e
the following fractional ideal is integral:
           (z_e) * product_j (conj(a_j)/a_j)^(u_e[j]).
Let S be the set of edge exponent vectors and R initially
be S-S. This is a finite set with 0 and invariant under
negation. The rules below either certify this set for #132
or give an explicit residual support where the method stops.

For every prime ideal p of K in the ideals or their conjugates
define l_p(v)=sum_j v[j]*(ord_p(a_j)-ord_p(conj(a_j))).
For nonzero v in R define
 g_p(v;R) = max(0,min over w in R except v of (l_p(w)-l_p(v))),
 B(v;R) = product_p N_K(p)^g_p(v;R).
Only primes for which v is the UNIQUE minimum can contribute.
For an embedding sigma:K->C and a path P of T let A_(sigma,P)(u)
be the sum of the |sigma(z_e)| on its edges of exponent u.
Set
 M_sigma(v) = max over P of sum_(u-w=v) A_(sigma,P)(u) A_(sigma,P)(w).
As a coarser substitute, M_sigma(v)<=L_sigma^2/4, with
L_sigma the weighted tree diameter (see c5336c4).

Repeatedly remove both v and -v whenever
               B(v;R) > product_sigma (2 M_sigma(v)).
If R is reduced to {0}, the configuration satisfies #132.
These deletions are order-independent for purposes of success:
each g_p(v;R) is nondecreasing as other vectors are removed,
and the right side is fixed. Indeed any run that gets stuck
at a residual R prevents another run from removing a first
vector of R, by monotonicity. It is enough in examples to give
one valid deletion order.

The integral decomposition for the tree is not a separate
restriction if all edges have integral z_e*conj(z_e), and
one permits all the needed conjugate prime pairs independently.
At a self-conjugate prime, integrality of the product implies
ord_p(z_e)>=0. At any distinct conjugate pair of primes,
a+b>=0 for the two valuations of the edge, and one can use
the ideal p with an exponent between -b and a. One takes the
finite union of all needed primes across tree edges. The
obstruction addressed by the criterion is therefore the
possible shape and coefficient sizes of a vanishing distance
polynomial, not existence of an exponent-vector representation.

PROOF. Principalize powers of the ideals in K and take
t_j on the unit circle with fractional ideal
(t_j)=(a_j/conj(a_j)) O_E over a common CM extension E.
Explicitly choose a_j^h=(alpha_j) and t_j^h=alpha_j/conj(alpha_j).
Each conjugate of each t_j has absolute value 1. Conjugation
on K and t_j commutes with every embedding, so E is CM and
the equality of ideals follows after taking hth powers.
Hence c_e=z_e*product_j t_j^(-u_e[j]) is integral, and in
each embedding its absolute value is the edge length in the
restricted K embedding. Translate the tree into a Laurent
family by replacing edge e by c_e*X^(u_e) and summing along
tree paths. The * operation conjugates coefficients and
inverts all X variables. Squared-length polynomials are
F*F^*, with F a site-difference polynomial.

If a difference H of two squared-length polynomials vanishes
at the tuple t (also allow subtraction of the constant 1),
then H^*=H and its support is in S-S. For any nonzero
exponent v, each conjugate of its coefficient b_v is bounded
in modulus by 2 M_sigma(v): expand the two products along
paths and bound contributing terms by their masses.
Suppose previous deletions were proved to have zero
coefficients so H is supported in R. If g_p(v;R)>0,
divide H(t)=0 by t^v and work at each prime P of E over p.
Every other term is divisible by P^(e(P/p)*g_p(v;R)); its
coefficient was integral and its monomial ratio has valuation
e(P/p)*(l_p(w)-l_p(v)). So b_v has at least those valuations
simultaneously. If nonzero, its norm is >=B(v;R)^[E:K],
but the archimedean bound is <=[product_sigma(2 M_sigma(v))]^[E:K].
Thus the strict test forces b_v=0 and then b_-v=0. After
all deletions only a constant remains and it vanishes
as well. Every original tie, including squared length 1,
is proved exact on the whole Laurent family.

Choose nearby roots of unity for all X parameters. This
keeps the strict ordering between different original labels,
and the exact identities keep every multiplicity and
the runner-up label 1. The new points are integral in a
CM field (a compositum of E and cyclotomic fields). Apply
the integral CM result aa1579246230fa814f3b2d8385206b86b087ec37
and transfer its rare subdiameter length back to the original
configuration. No equality is inferred from mere proximity.

EXAMPLES NOT COVERED BY THE PRIOR ONE-DIRECTION ARGUMENT:
* In Q(sqrt(-5)), take the nonprincipal one-prime ideals
above 3 and 7 whose ratios are represented by
(2+sqrt(-5))/3 and (2+3sqrt(-5))/7 (c5336c4). On a unit
tree with at most six edges and support
S={(0,0),(6,6),(6,12),(12,18)}, both projections get stuck
on their own, even without numerical bounds. Alternating
the minimum coordinates deletes everything, with 3^6>324.
The extreme exponents are not collinear, and the p-to-q
prime-size hierarchy of 95cede5 is not needed.
* With those same primes and S={(0,0),(2,2),(7,8)}, the
first and last deletions use the combined norm 3^2*7^2=441
above the bound 6^4/4=324. No individual prime passes the
first test, and the support is again not collinear.
* For a single denominator prime 5 in Q(i), allow an
arbitrarily large unit-edge tree in which edge exponents
are all distinct and every nonzero ordered exponent
difference occurs only once (a Sidon ruler). For each
nonzero v, M_sigma(v)<=1 regardless of tree size: at most
one ordered pair of exponent classes contributes and each
has a single unit edge. Each extreme coefficient is thus
killed by 5^g>4 even when g=1. Such a ruler can start with
0,1 and append each next exponent strictly larger than
twice the preceding largest exponent. This is a small,
dense-gap prime example impossible to certify with the
global diameter bound on large trees.

ROOT-OF-UNITY COEFFICIENT REFINEMENT. Suppose T has unit
edges and its exponent vectors form a Sidon ruler, each
exponent occurring on exactly one edge. Then at any nonzero
v, any coefficient of a single squared-length polynomial
is zero or a root of unity: at most one ordered pair of tree
edges contributes, and the algebraic-integer edge coefficients
are roots of unity by Kronecker. Indeed |sigma(z_e)|=1 in each
embedding (z_e*conj(z_e)=1), and the removed phases have the
same property. A nonzero coefficient b_v of H is therefore
a root of unity or the difference of two distinct roots of
unity. At any prime P of E over rational p, such a coefficient
has valuation at most e(P/p)/(p-1). To see this for a root
difference, divide by one root. If the resulting root rho
has nontrivial prime-to-p part, it does not reduce to 1:
a nontrivial prime-to-p root reducing to 1 contradicts
(1+X+...+X^(m-1))(rho)=0 because the sum reduces to m.
If rho has order p^b, the primitive powers all have the
same valuation of 1-rho, since their quotient of differences
reduces to an exponent prime to p. Their product is
Phi_(p^b)(1)=p. Hence the valuation is e(P/p)/phi(p^b),
at most e(P/p)/(p-1).

Thus in the peeling test it suffices alternatively that
some exposed prime p_ideal over rational p have
                g_(p_ideal)(v;R) > e(p_ideal/p)/(p-1).
This rule is independent of n, archimedean sizes, and
principalization degree. In particular a single odd split
prime in an imaginary quadratic field, including the
nonprincipal prime above 3 in Q(sqrt(-5)), works for every
unit spanning tree with distinct Sidon-ruler exponents;
the minimum gap can be 1. The test for 3 is not supplied
by the previous joint norm condition when there is only
one exposed prime and its gap is 1, since 3 does not exceed
the coefficient norm bound 4. The same local test also
works for a split prime above 2 at gap at least 2.

SCOPE. Some supports have no suitable unique minimum,
or have too little prime weight at their extrema. The
criterion does not cover them automatically, nor general
Euclidean configurations. In particular it is not a full
resolution of #132. Companion code checks the advertised
peeling sequences and verifies exact distance identities on
the first two families of test walks.
*/
import assert from "node:assert/strict";
const key=v=>v.join(",");
const neg=v=>v.map(x=>-x);
const sub=(a,b)=>a.map((x,j)=>x-b[j]);
const allDiff=S=>[...new Map(S.flatMap(a=>S.map(b=>sub(a,b))).map(v=>[key(v),v])).values()];
function peel(S,primes,threshold,order=null){
  let V=allDiff(S);
  const results=[];
  while(V.length>1){
    let good=null;
    for(const v of V){
      if(v.every(x=>x===0))continue;
      let B=1n,indices=[];
      for(let j=0;j<primes.length;j++){
        if(order&&!order.includes(j))continue;
        const gap=Math.min(...V.filter(w=>w!==v).map(w=>w[j]-v[j]));
        if(gap>0){B*=BigInt(primes[j])**BigInt(gap);indices.push(j);}
      }
      if(B>threshold){good=v;results.push({v,B:B.toString(),indices});break;}
    }
    if(!good)break;
    V=V.filter(v=>key(v)!==key(good)&&key(v)!==key(neg(good)));
  }
  return {remaining:V.length,results};
}
const families=[[[0,0],[6,6],[6,12],[12,18]],[[0,0],[2,2],[7,8]]];
const base=324n, primes=[3,7];
const certificates=families.map(S=>peel(S,primes,base));
for(const x of certificates)assert(x.remaining===1);
for(let j=0;j<2;j++){
  assert(peel(families[0],primes,0n+1n,[j]).remaining>1);
  assert(peel(families[1],primes,base,[j]).remaining>1);
}
assert(certificates[1].results[0].indices.length===2);
const ruler=[0,1,3,9,27,81,243,729,2187,6561,19683,59049,177147,531441];
assert(allDiff(ruler.map(x=>[x])).length===ruler.length*(ruler.length-1)+1);
assert(peel(ruler.map(x=>[x]),[5],4n).remaining===1);
// Exact Q(sqrt(-5)) arithmetic; no numerical angle comparison.
const add=([a,b],[c,d])=>[a+c,b+d];
const mul=([a,b],[c,d])=>[a*c-5n*b*d,a*d+b*c];
const bar=([a,b])=>[a,-b];
const zero=[0n,0n],one=[1n,0n];
const pow=(x,k)=>{let y=one;while(k-->0)y=mul(y,x);return y;};
const phase=(num,den,k,M)=>mul(pow(k<0?bar(num):num,Math.abs(k)),[den**BigInt(M-Math.abs(k)),0n]);
let walks=0,exactChecks=0,matched=0;
for(const S of families){
  const W=[0,1].map(j=>Math.max(...S.map(x=>x[j]))-Math.min(...S.map(x=>x[j])));
  for(let a=0;a<S.length;a++)for(let b=0;b<S.length;b++)for(let mask=0;mask<64;mask++){
    const E=Array.from({length:6},(_,j)=>[S[(a*j+b+Math.floor(j/3))%S.length],(mask>>j)&1?1n:-1n]);
    const seen=new Map();
    for(let i=0;i<6;i++)for(let j=i+1;j<=6;j++){
      const C=new Map();
      for(let k=i;k<j;k++)for(let l=i;l<j;l++){
        const q=key(sub(E[k][0],E[l][0]));C.set(q,(C.get(q)??0n)+E[k][1]*E[l][1]);
      }
      const repr=[...C].filter(([,a])=>a!==0n).sort(([u],[v])=>u.localeCompare(v))
        .map(([s,a])=>s+":"+a.toString()).join(";");
      let value=zero;
      for(const [k,c] of C){
        const [a,b]=k.split(",").map(Number);
        value=add(value,mul([c,0n],mul(phase([2n,1n],3n,a,W[0]),phase([2n,3n],7n,b,W[1]))));
      }
      assert(value[1]===0n);
      const z=value[0].toString();
      if(seen.has(z)){matched++;assert(seen.get(z)===repr);}else seen.set(z,repr);
      exactChecks++;
    }
    walks++;
  }
}
// Threshold-free odd-prime refinement: an exact six-step p=3
// walk whose first exponent gap is 1, using all distinct differences.
const small=[0,1,3,9,27,81], M=81;
let p3Checks=0,p3Matches=0;
for(let mask=0;mask<64;mask++){
  const seen=new Map(),E=small.map((x,i)=>[x,(mask>>i)&1?1n:-1n]);
  for(let i=0;i<6;i++)for(let j=i+1;j<=6;j++){
    const C=new Map();
    for(let k=i;k<j;k++)for(let l=i;l<j;l++){
      const x=E[k][0]-E[l][0];C.set(x,(C.get(x)??0n)+E[k][1]*E[l][1]);
    }
    const repr=[...C].filter(([,a])=>a!==0n).sort(([u],[v])=>u-v)
      .map(([x,a])=>x+":"+a.toString()).join(";");
    let value=zero;
    for(const [x,c] of C)value=add(value,mul([c,0n],phase([2n,1n],3n,x,M)));
    assert(value[1]===0n);
    const z=value[0].toString();
    if(seen.has(z)){p3Matches++;assert(seen.get(z)===repr);}else seen.set(z,repr);
    p3Checks++;
  }
}
assert(p3Checks===1344);
console.log({certificates,walks,exactChecks,matched,smallPrimeRulerEdges:ruler.length,p3Checks,p3Matches});
