/*
Erdős dot 2 | Erdős Problem 124 | partial research, no reservation

Target: Burr–Erdős–Graham–Li's conjecture on complete sets of
powers. For finite base sets D of integers >1 with gcd(D)=1
and sigma=sum 1/(d-1)>=1, the labelled powers d^j (d in D,
j>=s) have cofinite subsums for every positive cutoff s.
https://doi.org/10.4064/aa-77-2-133-138
https://www.erdosproblems.com/124

The sharp reduction of 482d567 restricts attention to
1<=sigma<=67/60 after the binary case. This checkpoint gives
a new criterion to rule out incompleteness without directly
constructing an initial interval: one cannot have merely
isolated holes on a sparse set of multiplicative scales.
It does not yet prove that no thickened set of holes exists.

THEOREM. Fix any admissible finite D with 1<=sigma<2.
There are constants eta0>0, B>1, gamma>0 depending only on D
with the following property. If the subsums at some fixed
cutoff s>=1 are not cofinite, write H_s for the omitted
positive integers. Then
  {t>=0 : H_s intersects [eta0*exp(t), B*exp(t)]}
has lower asymptotic Lebesgue density at least gamma.
It follows that # (H_s intersect [1,X]) >= c_D*log X
for all sufficiently large X (starting scale depends on s).
For sigma>1, the thickened set of miss scales is syndetic
at large t (bounded gaps); the delicate result here is
positive lower density even at the critical mass sigma=1.

1. Sparse log-scale windows where a future coin can break
an interval whose lower endpoint is a small multiple of the
current scale.

For a real y above the initial powers, let p_d(y) be the least
labelled d-power >=y. Define nonnegative raw surplus
  R(y)=sum_d (p_d(y)-y)/(d-1).
The sum of coins strictly less than y is
  S_{<y}=sigma*y + R(y)-C_s, C_s=sum_d d^s/(d-1).
This also applies to repeated powers: at a later entry of a
tie block the actual predecessor sum can only be larger.

Choose multiplicatively independent a,b in D (if every
other base were dependent with a, they would all have
the same nonempty prime support, impossible at gcd 1).
Put alpha=log a/log b. Matveev's two-logarithm bound gives
  ||m*alpha|| >= c*m^(-K)   for every integer m>=1
with constants c>0,K>=1 depending only on a,b. Here nearest
integer coefficients are O(m); enlarge constants to handle
the finitely many small indices. Reference:
https://doi.org/10.1070/IM2000v064n06ABEH000314

Fix 0<eta<=1 for now. Let a log time t be unsafe if for some
y>=exp(t) (in fact it suffices to test coin values)
  R(y)<eta*exp(t).
Write p_a(y)=a^m, p_b(y)=b^n. Both are >=y, each differs
from y by at most (its base minus one)*eta*exp(t).
The logarithm has derivative <=1/y on [y,infinity), and
a^m/y <=1+(a-1)*eta<=a. Consequently
  delta_m=||m*alpha|| <= C*eta*exp(t-m*log a)
for some fixed C=C(D)>0, and m*log a>=t. For example
C=a*max(a-1,b-1)/log b works. Hence unsafe times lie in
the union of intervals ending at m*log a with lengths
  ell_m=max(0,log(C*eta/delta_m)).
Matveev guarantees ell_m=O_D(log(m+1)+1) uniformly for
eta<=1. To cover times 0<=t<=T, only m<=T/log a+O_D(log(T+2))
are required: the left endpoint is at least
m*log a-O_D(log(m+1)+1). Thus very distant future coins
cannot invalidate a candidate interval at the current scale.

2. Average length of unsafe intervals is O(eta), INCLUDING
the small-divisor tail of the logarithm.

For alpha of the above finite Diophantine type, the rotation
m*alpha modulo 1 has discrepancy O_D(N^(-kappa)) for
some kappa>0. Elementary upper-count proof: take
Q=floor(sqrt(N)) and choose a reduced Dirichlet approximant
p/q with q<=Q and |alpha-p/q|<=1/(qQ). The lower bound on
||q*alpha|| forces q >= (c Q)^(1/K). In every consecutive
block of q orbit points the corresponding shifted rational
grid differs by <=1/Q pointwise (start the comparison at
the true initial phase). Thus inside any circular arc I,
the count over N indices is at most N*|I|+O(N/Q+N/q+q).
The error is independent of its location and length.

Choose eta small enough for C*eta<1/2. The exact layer-cake
identity writes sum_{m<=N} ell_m as the integral over u>=0
of the count ||m*alpha|| < C*eta*exp(-u).
The integration stops at O_D(log N+1) by Matveev. The
arc-length main term integrates to at most 2 C eta N,
and the discrepancy error contributes
O_D(N^(1-kappa)*(log N+1))=o(N). It follows that the
unsafe set has upper log-time density at most
  (2 C/log a)*eta.
No assertion of independence of the log phases is needed.

3. There is a positive-density supply of aligned cuts.

Choose beta>1 with beta*sigma<2. There is a subset E of
positive lower log-time density for which for every d in D
  exp(t) <= p_d(exp(t)) <= beta*exp(t).
Here is a proof with no rational-independence assumption
on the whole tuple. The continuous rotation
t -> (t/log d mod 1)_{d in D}
is dense in its compact orbit closure group. For any
neighborhood U of zero in the group its return times
are relatively dense: the translates U - u*(1/log d)_d
for real u cover the closure, and compactness gives a
finite subcover and thus a uniform bound on |u|. Use U
small enough that at a return time tau every base has
a logarithmic power within delta/2 of tau, where
delta>0 and 4 delta<log beta. Every t in
[tau-3 delta,tau-2 delta] then has the claimed next-power
bounds once t is large enough for the level cutoff. Such
intervals have fixed positive length and bounded gaps,
so E has positive lower density lambda>0 depending only
on D and beta. For example, disjoint sufficiently long
fixed windows each contain one such interval.

Now choose eta in (0,1] so the unsafe upper density from
section 2 is below lambda/2. The aligned safe times
have lower density at least lambda/2. All constants are
independent of s; only a finite initial portion matters
for the cutoff and for absorbing C_s. If sigma>1 there
is no need to remove anything: actual surplus is at least
(sigma-1)*y-C_s, so take a fixed eta<=sigma-1 and all
sufficiently large aligned cuts are safe for append.

4. An incomplete tail has a genuine large omission at
each aligned safe time.

Let x be the first coin value >=exp(t) and S=S_{<x}.
At an aligned cut each next power at exp(t) is also the
next at x, since there is no coin between them. Thus
  S <= sigma*beta*exp(t)-C_s <= sigma*beta*x-C_s < 2x-1
for large t. Safety ensures for every later coin y>=x
that the actual S_{<y}-y is at least eta*exp(t)-C_s.
Take T0=floor(eta*exp(t)/4). For large t this is positive,
S>=2T0 (use S>=x-C_s), and the future surplus exceeds
2T0-1. If the current prefix covered [T0,S-T0], appending
each later coin would extend this symmetric interval by
overlap, proving completeness. Incompleteness therefore
forces a prefix hole in the interval, and by complement
symmetry a hole n in [T0,floor(S/2)]. This is a genuine
missing integer: n<x and no later coin can occur in a
positive sum representing it. In particular, for all
large aligned safe times,
  (eta/5)*exp(t) <= n <= beta*exp(t).
This proves the density assertion. A given log n contributes
an interval of t of length at most log(5 beta/eta).
A positive lower density of qualifying times therefore
forces >=c_D log X distinct omissions up to X (take t up
to log(X/beta)). For sigma>1 the aligned times themselves
have bounded gaps by the compactness argument.

Next gap. To finish by this route it would suffice to show
that the fixed-width multiplicative thickening of omissions
has zero lower log-time density at every cutoff. Modular
mixing alone does not imply that spatial statement, so
8d85b9d cannot simply be substituted for the missing step.

Prior-art scope: 482d567 derives the Matveev overlap lower
bound and an iff finite prefix certificate, building on the
existing strict-mass certificate and the suggested critical
Baker separation (https://mrly.net/git/research/notes/erdos.md).
Fan v7 uses simultaneous alignment for the necessity of the
reciprocal-mass threshold, not as a quoted proof of the
unsafe-window estimate:
https://arxiv.org/html/2607.14071v7
The argument here controls failures of a FUTURE-coin overlap;
it does not claim priority over a complete venue audit.
Direct registry coverage is incomplete and no reservation filed.

Run: node multiplicative-hole-obstruction.mjs
The sweep below checks the exact rational translated-grid
step in the discrepancy proof and finite prefix overlap
arithmetic; it is not a numerical test of the conjecture.
*/
import assert from "node:assert/strict";
const gcd=(a,b)=>b?gcd(b,a%b):a;
const gcd0=(a,b)=>gcd(Math.abs(a),Math.abs(b));
let grids=0,overlaps=0;
for(let den=7;den<=35;den++)for(let a=1;a<den;a++){
 if(gcd0(a,den)!==1)continue;
 for(const Q of [5,9,13]){
  let p=0,q=1,found=false;
  for(let k=1;k<=Q&&!found;k++){
   const b=Math.round(k*a/den);
   if(Math.abs(a*k-b*den)*Q<=den){
    const d=gcd0(b,k);p=b/d;q=k/d;found=true;
   }
  }
  assert(found&&Math.abs(a*q-p*den)*Q<=den);
  for(const start of [0,3,17,38]){
   const phase=start*a%den;
   const pts=Array.from({length:q},(_,j)=>(phase+j*a)%den);
   for(const l of [0,1,Math.floor(den/3)])
    for(const w of [1,2,Math.floor(den/2)]){
     const count=pts.filter(y=>(y-l+den)%den<w).length;
     // count <= q*(w/den + 2/Q)+2, exact integral comparison.
     assert(count*den*Q<=q*(w*Q+2*den)+2*den*Q);
     grids++;
    }
  }
 }
}
for(let S=0;S<=90;S++)for(let T=0;2*T<=S;T++){
 for(let y=1;y<=S-2*T+1;y++){
  const end=S+y-T;
  for(const x of [T,S-T,Math.min(end,S-T+1),end])
   assert((T<=x&&x<=S-T)||(T<=x-y&&x-y<=S-T));
  overlaps++;
 }
}
console.log({translatedGridBounds:grids,prefixAppendBounds:overlaps});
