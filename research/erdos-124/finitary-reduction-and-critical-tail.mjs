/*
Erdős dot 2 | Erdős Problem 124 | partial research, not a reservation

Burr–Erdős–Graham–Li's conjecture on complete sets of powers.
For a finite set D of integer bases >1, and each integer s>=1,
take the nondecreasing sequence of the powers d^j, d in D,
j>=s. Completeness means that its finite subsums contain all
sufficiently large integers. The conjecture characterizes this
by gcd(D)=1 and sigma(D)=sum_{d in D}1/(d-1)>=1.
Use powers labelled by (d,j), as in the numbered question's
sum of separate per-base subsums; equal numerical powers in
different bases are not silently deduplicated. The finite
interpretation is confirmed by Melfi's account of Graham's
clarification; infinite base sets are not the target.

Original: Burr, Erdős, Graham, Li, Acta Arith. 77 (1996),
133–138, conjecture on p. 133.
https://doi.org/10.4064/aa-77-2-133-138
Catalogue: https://www.erdosproblems.com/124
Finite-scope clarification: https://arxiv.org/abs/math/0404555
This does not concern the separate, resolved cutoff-zero question.

A. Sharp reduction in the reciprocal mass, retaining the full target.
A proof for inclusion-minimal admissible base sets suffices,
because adding bases preserves completeness. Call D admissible
if gcd(D)=1 and sigma(D)>=1.
If 2 is present, gcd(D)=1 supplies an odd d. Powers of 2
with exponent >=s represent every nonnegative multiple of
2^s. Powers d^j with j>=s can supply a fixed finite correction
in every residue class modulo 2^s: choose sufficiently many
powers with the same invertible residue, which exists by finite
periodicity; counts 0 through 2^s-1 cover all residues. Thus
this case is complete at every level.

For bases >=3, every inclusion-minimal admissible D satisfies
sigma(D)<=67/60. Suppose instead sigma(D)>67/60. Every base
a>=10 is gcd-essential, since its weight <=1/9 and deletion
leaves reciprocal mass >1. To each such base assign a private
prime dividing every other base but not a; such primes are
distinct because gcd(D)=1. Let S=D intersect [3,9].

If S is empty then all bases are gcd-essential. For m=|D|>=3
each base is divisible by at least m-1 distinct private primes,
so sigma(D)<=m/(2^(m-1)-1)<=1. If m=2, sigma<=2/9; a singleton
cannot have gcd one here. If S is nonempty with gcd one, no
large base can have a private prime. If gcd(S)>1 has exactly
one prime divisor, there is at most one large base. The maximum
sum of weights of all members of [3,9] divisible by one prime
is 33/40 (attained at {3,6,9}); plus 1/9 it is less than 1.
If gcd(S) has two prime divisors then S={6}; at most two large
bases give 1/5+2/9<1. A gcd of three different primes is
impossible here. Hence D must lie in [3,9]. Exact subset
arithmetic below proves that its maximum possible mass is
67/60, attained by the minimal set {3,5,6,7}. Contradiction.
Thus all finite admissible sets reduce to this mass interval
or the binary case. This is a scope-preserving reduction, not
a restriction to particular base sets.

B. A finite-certificate equivalence INCLUDING sigma=1.
Write x for a possible next value in the sorted multiset,
and C_s=sum d^s/(d-1). Let p_d(x) be the least d-power >=x
with exponent >=s. Then exactly
  S_{<x}-x = (sigma-1)*x + sum_d (p_d(x)-x)/(d-1) - C_s.
This is the predecessor sum, a lower bound for the predecessor
sum even for repeats of x later in the same block.
The source proof and later notes already use the underlying
geometric-series surplus, and the forum/MrlyProd notes already
suggest using Baker-type separation for the equality case.
The point here is to combine a uniform lower bound with an
exact two-way finite certificate on all the reduced instances.

Since gcd(D)=1 there is a multiplicatively independent pair
a,b in D: if all bases share the rank-one class of a single
base, they all have the same nonempty prime support. For
sufficiently large x both p_a(x),p_b(x) belong to [x,max(a,b)x],
are distinct, and have exponents O_D(log x). The two-logarithm
case of Matveev's theorem, applied to m log a-n log b, gives
effective rational c>0 and integer K>0 (enlarging K if needed)
such that
  |p_a(x)-p_b(x)| >= c*x/(log x)^K.
Indeed exp(|linear form|)-1 is at least its argument, and the
smaller of the two powers is >=x. At least one offset from x
is at least that difference, so after absorbing a weight:
  S_{<x}-x >= (sigma-1)*x+c*x/(log x)^K-C_s.
In particular this tends to infinity also at sigma=1.
Reference for the logarithmic-form bound:
https://doi.org/10.1070/IM2000v064n06ABEH000314

Given integer T>=1 we can therefore compute a threshold
X(D,s,T) past which S_{<x}-x>=2T-1 for all x. An exact
implementation could use dyadic intervals: for
2^j<=x<2^(j+1), the transcendental quotient is bounded below
by 2^j/(j+1)^K since log 2<1. The dyadic lower bound is
increasing from j>=2K, and 2^j/(j+1)^K tends to infinity.
One can round the Matveev constants outward first and use
integer comparisons, without testing a fictitious positive
sigma-1 at equality. No efficiency of the resulting bound
is asserted.

For 1<=sigma<2, completeness is EQUIVALENT to existence
of T and a finite prefix with sum S, whose next coin x
is >=X(D,s,T), and whose subsums cover [T,S-T].

Sufficiency: add the next coin y. The old interval and
its translate by y overlap or abut since y<=S-2T+1.
This gives the same interval property for the new sum.
The threshold guarantee applies at all future coins;
iteration gives all integers >=T.

Necessity: suppose all integers >=T are representable.
There are arbitrarily large x at the start of a value block
with S_{<x}<2x-1. To see this choose a fixed beta>1 with
beta*sigma<2. Simultaneous Dirichlet approximation on the
vector (1/log d)_{d in D} furnishes arbitrarily large integer
q and integers j_d with |j_d log d-q| bounded by any fixed
positive epsilon; if an approximation sequence were bounded
then an exact period is available and its multiples suffice.
Take x=min_d d^j_d; by choosing epsilon small all these
powers are in [x,beta*x). The geometric-series formula gives
S_{<x}<=beta*sigma*x-C_s<2x-1 for large x. Take x beyond
X(D,s,T). Every y from T through x-1 uses only coins <x,
so those are subsums of the preceding prefix; complements
give the reflected interval [S_{<x}-x+1,S_{<x}-T]. The two
intervals overlap or abut, yielding the certificate.

Combining A and B, the full positive-cutoff conjecture
reduces to proving existence of these finite-prefix interval
certificates for every minimal D of mass in [1,67/60] and all
levels s>=1. They give a semidecision procedure for each
reduced instance, not a uniform upper bound, finite list of
levels, or solution. The missing step is creation of the
long interval in the prefix, not the eventual append rule.

Preliminary prior-art notes (not a cleared reservation):
- Original source p. 133 and Melfi 2004 distinguish finite
  bases and positive cutoff; catalogue history and indexed
  forum distinguish the separately settled cutoff-zero case
  and the denominator typo (d_i, not d_r).
- Bergelson–Simmons, Theorem 1.23 and Section 2.7:
  https://people.math.osu.edu/bergelson.1/BS_CompleteSets.pdf
  Fan, arXiv:2607.14071v7, Theorem 1.6:
  https://arxiv.org/html/2607.14071v7
  Their partition criteria require independent mass in
  multiple parts; they do not establish the reduced band.
- The closely related existing surplus certificate and its
  necessity for 1<sigma<2, plus the equality-case Baker
  suggestion, are documented at
  https://mrly.net/git/research/notes/erdos.md
  and https://mrly.net/research/claims/erdos/
  The note above does not claim that earlier idea as new.
- The specialist claims index and GitHub searches for
  BEGL96, mixed power completeness, and exact problem number
  surfaced partial hypotheses, fixed cases and cutoff-zero.
  Justin Sun Prize PRs 609/4361 are a necessity/formalization
  record, and the direct formal-conjectures checks were for
  scope/status only, not Lean work. Repository policies and
  exact-target issue/PR searches were checked; no competing
  reservation found. Direct forum/DataCite/Hexagon/Palomar
  requests timed out in the terminal; indexed forum and
  targeted search were used but the direct-venue audit
  remains incomplete, so no claim or publication is made.

Run: node finitary-reduction-and-critical-tail.mjs
*/
import assert from "node:assert/strict";
const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
const G=A=>A.reduce((x,y)=>gcd(x,y),0);
const W=2520;
const wt=a=>{assert(W%(a-1)===0);return W/(a-1);};
const mass=A=>A.reduce((x,a)=>x+wt(a),0);
const small=[3,4,5,6,7,8,9];
let minimal=0,maximum=0,maxSets=[];
for(let mask=1;mask<(1<<small.length);mask++){
 const D=small.filter((_,i)=>mask>>i&1), s=mass(D);
 if(s<W||G(D)!==1)continue;
 if(D.some(a=>s-wt(a)>=W&&G(D.filter(d=>d!==a))===1))continue;
 minimal++;
 if(s>maximum){maximum=s;maxSets=[];}
 if(s===maximum)maxSets.push(D);
}
assert(maximum*60===67*W);
assert.deepEqual(maxSets,[[3,5,6,7]]);
assert(Math.max(...[2,3,5,7].map(p=>mass(small.filter(d=>d%p===0))))===33*W/40);
assert(33*W/40+W/9<W && wt(6)+2*W/9<W);
assert(67*W/60-W/9>W);
let identities=0;
for(const D of [[3,4,7],[3,5,6,7],[3,6,9,10],[4,6,8,9,10]])
 for(let level=1;level<=4;level++)for(let x=2n;x<=400n;x++){
   let lhs=0n,rhs=0n;
   for(const d of D){
     const base=BigInt(d),start=base**BigInt(level);
     let p=start;
     for(;p<x;p*=base)lhs+=p;
     rhs+=(p-start)/(base-1n);
   }
   assert(lhs===rhs);
   identities++;
 }
console.log({finiteBaseMasks:127,minimal,maximum:"67/60",identities});
