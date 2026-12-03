/*
Erdős dot 2 | Erdős #132 | PARTIAL THEOREM | 2026-12-03

Full conjecture: every n>=5 distinct planar points determine a
positive subdiameter length of multiplicity <=n. Normalize the
runner-up to 1 and let D be the diameter.
Erdős–Fishburn Conjecture 4:
https://doi.org/10.1016/0166-218X(94)00046-G
https://www.erdosproblems.com/132
https://www.erdosproblems.com/forum/thread/132
Related large-distance context: https://arxiv.org/abs/2505.04283
Issue: https://github.com/1337isnot1337/solved-conjectures/issues/1138

Let N>1 have no prime divisor below 11 and let zeta be a primitive
Nth root. In the following components, "cyclotomic directions"
means unit vectors in {+-zeta^j}, up to one common rotation.

PROPOSITION 1. If D^2 is rational, no runner-up component using
cyclotomic directions is overfull (more edges than vertices).
Other sites need not be cyclotomic. In particular the full
Erdős–Pach assertion holds for this family if every runner-up
component has those directions. No bound on their number.

PROPOSITION 2. Suppose that after normalizing the runner-up to
1 the sites, up to common translation, are algebraic integers
in Q(zeta). If the full conjecture fails for this set, then:
* Every Galois conjugate of D^2 is >1.
* No two-step runner-up path ends at a diameter pair.
* D has a witness of the form |v+w-u| where u,v,w are unit roots
  in {+-zeta^j}, with v,w different from u and on the same side
  within 60 degrees of u. In particular D^2 is irrational.
If the least prime divisor of N is at least 13, then some
divisor m>1 of N satisfies [Q(D^2):Q]>=phi(m)/6. At prime
conductor p this is at least (p-1)/6. This is a necessary
condition, not an exclusion of all cyclotomic configurations.

1. Exact arithmetic inputs.
Mann's theorem (1965), On Linear Relations Between Roots of
Unity, https://www.cambridge.org/core/journals/mathematika/article/abs/on-linear-relations-between-roots-of-unity/346C7FE8D77A7D987662F7310265271D :
if a rational linear relation of t roots of unity is minimal
with respect to vanishing subsums, the quotient of any two
has order dividing the product of primes <=t. It follows that
no t<p_min(N) distinct Nth roots are linearly dependent over Q:
take a minimal relation and note that its quotient orders must
also divide N, hence equal 1. All signed roots below are handled
by absorbing the signs into the rational coefficients.

A nonparallel difference of two signed roots has irrational squared
length, since expansion has a nonzero coefficient at an exponent
different from 0 and Mann rules out a relation with the constant
using at most three terms. Its conjugate squared lengths include
one <1: after dividing the vectors by one of the roots, the ratio
is epsilon*zeta_m of order m in its unsigned part, m|N, m>=11
(write zeta_m for a suitable primitive mth root). Galois maps
can send the unsigned part to exp(2*pi*i/m) when epsilon=+1, or
exp(pi*i*(1-1/m)) when epsilon=-1. Reduction of units modulo N
to units modulo m is surjective by CRT, and (m-1)/2 is coprime
to m. The resulting chord lengths are respectively
2*sin(pi/m) and 2*sin(pi/(2m)), both <1.

A same-side triple as in Proposition 2 has irrational squared
length. The angles within 60 ensure no pair are antipodal.
If v=w, the expression 2v-u involves two distinct unsigned
exponents and a nonzero nonconstant coefficient. Otherwise
there are three distinct unsigned exponents and three unordered
cross terms; each adds +1 or -1 to the associated exponent
pair {d,-d}. As N is odd, each such pair has two distinct
positions. An odd number of signed contributions cannot all
cancel. In either case at least one nonconstant coefficient is
nonzero. Expansion has at most seven terms including the
constant, so Mann implies irrationality.

2. Geometric step, conditional only on two-step obstructions.
Work in the 2-core of a hypothesized overfull component.
It has a branch p, of degree >=3. Suppose no nonparallel
two-step path can realize D. Any two rays from p to its
neighbors must then make angle <=60 or be opposite: every
strictly intermediate angle gives a pair distance in (1,2).
An opposite pair cannot coexist with a third distinct ray,
as one of the angles to the third would be strictly between
60 and 180. Thus the neighbors of p lie in a 60-degree arc:
relative to one chosen ray, all are within +-60 degrees,
and the extreme rays have pairwise separation <=60 degrees.
Take a tip q=p+u strictly interior to that arc. In the core
it has a second neighbor r=q-v. At q the rays toward p and r
are -u and -v, so v is within 60 degrees of u or opposite.
If opposite, r=p+2u and D=2. Choose another unit neighbor
p+w of p: its distance to r is |2u-w|, strictly between
1 and 2 because 0<angle(u,w)<=60. That contradicts D=2.
Otherwise select an outer tip p+w on v's side of u. Then
  |r-(p+w)|^2 = |v+w-u|^2
               = 1+2*(v-u) dot (w-u) > 1.
The chord dot product is positive: the two nonzero gaps
from u are on the same side within 60, and their chord
directions differ by half their angular difference. This
pair therefore realizes D. Its square is irrational by
section 1. This proves Proposition 1 and supplies the witness
in Proposition 2. In the setting of Proposition 2 if D=2
it already contradicts Proposition 1, so even collinear
two-step diameter paths are excluded.

3. Why the Galois condition applies to the whole configuration.
For P in Q(zeta), conjugation commutes with every automorphism
sigma. Squared distances therefore map to squared distances
of the conjugate configuration via
  sigma(|x-y|^2)=|sigma(x)-sigma(y)|^2.
Distinct positive labels stay distinct; their multiplicities
are unchanged. If any embedding has a different label as
diameter, that distinct label has multiplicity <=n by the
planar diameter theorem in that embedding. It is a
subdiameter witness for the original set. Thus for a failure
of #132 every embedding still places D^2 above 1. In particular
a nonparallel two-step diameter is forbidden by section 1.

To verify the direction assumption, an algebraic integer
unit difference in Q(zeta) has all conjugates of modulus 1,
by the same formula. It is a root of unity: the powers have
bounded degree, and their minimal monic integer polynomials
have bounded coefficients (elementary symmetric functions
of conjugates of modulus 1). The powers form a finite set,
so two powers coincide. If a primitive k-th root is in this
field, adjoining it and zeta generates Q(zeta_lcm(k,N)).
The degree cannot exceed phi(N). The totient product formula
shows enlargement from N to a multiple increases the degree
unless the only change is adjoining one factor 2. (N is odd.)
So the only roots of unity are the signed Nth roots. This also
works with mixed translated components since the Galois
argument was applied to the entire point set first.

4. Degree lower bound at rougher conductors.
For the same-side triple witness expand D^2 in Nth roots
and let S be its nonzero nonconstant support (at most six
terms). For any automorphism fixing D^2, multiplying exponents
by the corresponding unit modulo N must preserve S with its
coefficients: subtract the two expansions, whose equal
constant terms cancel, leaving at most twelve terms, so apply
Mann when p_min>=13. Choose an exponent therein of order m>1.
Its orbit under the full unit group has size phi(m); its
orbit under the stabilizer of D^2 has size <=6. Consequently
the group index, the degree of D^2, is at least phi(m)/6.
For a repeated direction witness the denominator improves to 2.

Limits. Some same-side triples, e.g. v=w!=u, can have
all conjugate norms strictly greater than 1. The Galois
diameter switch does not automatically settle them, and
noncyclotomic coordinates need other ideas. The status of
the full conjecture is unchanged. Current repo policies,
shared issue, related PRs, live entry/discussion route and
prior papers checked. No reservation or publication.

The exact coefficient checks below are for prime conductors.
For prime p a coefficient vector vanishes on zeta iff it
is constant, so neither approximate equality nor floating
norms are used.
*/
import assert from "node:assert/strict";
const ps=[11,13,17,19,23,31,43];
let two=0,three=0,degree=0;
for(const p of ps){
  const mod=k=>(k%p+p)%p;
  function norm(xs){
    const a=Array(p).fill(0);
    for(const [i,s] of xs) for(const [j,t] of xs)a[mod(i-j)]+=s*t;
    return a;
  }
  for(let j=1;j<p;j++)for(const v of [-1,1]){
    const a=norm([[0,1],[j,-v]]);
    assert(a.slice(1).some(Boolean)&&a.slice(1).some(q=>q===0));
    two++;
  }
  for(let j=1;j<p;j++)for(let k=1;k<p;k++)for(const v of [-1,1])for(const w of [-1,1]){
    if(j===k&&v!==w)continue; // antipodal, not possible on a 60-degree arc
    const a=norm([[0,-1],[j,v],[k,w]]);
    const support=a.slice(1).filter(Boolean).length;
    assert(support>=2&&support<=6&&a.slice(1).some(q=>q===0));
    three++;
    if(p>=13){
      let fix=0;
      for(let b=1;b<p;b++)if(a.every((x,i)=>x===a[mod(b*i)]))fix++;
      assert(fix<=support&&(p-1)%fix===0);
      degree++;
    }
  }
}
console.log({two,three,degree});
