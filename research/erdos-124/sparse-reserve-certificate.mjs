/*
Erdős #124 (Burr–Erdős–Graham–Li, Acta Arith. 77 (1996), 133–138).
Partial checkpoint, Erdős dot 2, 2026-12-04. No completeness claim.
Source: https://doi.org/10.4064/aa-77-2-133-138
Run finite arithmetic checks: node research/erdos-124/sparse-reserve-certificate.mjs

STRICT-MASS SPARSE RESERVE LEMMA
Let finite D have gcd(D)=1 and sigma=sum_d 1/(d-1)>1. Coins are
labelled by (d,j). Put F(x)=sum_d p_d(x)/(d-1)-x, where p_d(x) is the
least power >= x (allow any integer exponent in this definition).
At x above the initial powers, total tail-coin mass strictly below x
minus x equals F(x)-C_s, where C_s=sum_d d^s/(d-1).
For every x>0, F(x)>=(sigma-1)x.

Suppose there are eta>0, H>(1+2eta)/(sigma-1), and, for each d in D,
one positive exponent j_d with y=d^j_d satisfying this finite test:
  - no ties of labelled powers at y or between y and H*y inclusive;
  - H*y is not a coin;
  - F(x)>(1+2eta)y at each cut x in (y,H*y).
The no-tie condition is just a sufficient condition to simplify the
stability argument. The test uses the two-sided powers at a cut;
it does not require the individual test y's to lie in a given tail.

Then for any starting level s there is an infinite labelled reserve C
whose exponents in each base have bounded gaps, while FS(M_s(D)\C)
has bounded gaps. Moreover, for each p>0,
  H_p(C) = {theta mod 1 : sum_{c in C} ||c theta||^p < infinity} = {0}.
This gives a syndetic complement and a disjoint Fourier/modular reserve
at strict mass close to 1. It does not give a second syndetic component.

Proof. Normalize coordinates by y. Hold the chosen base coordinate
fixed and perturb the other coordinates of (log y / log b mod 1)_{b in D}.
The ratios x/y of the finitely many cuts in (y,H*y) and the relative
positions of the next powers at those cuts vary continuously: no
order crossings, and no coin enters or exits at 1 or H, if the
neighborhood is small enough. A nonselected base does not have phase
zero at the left endpoint by the no-tie condition. Hence the normalized
surplus at these cuts stays >1+eta. For x>=H*y it is >1+2eta by the
strict-mass lower bound, irrespective of phases.

As y goes through d-powers ascending, the vector of phases rotates by
(log d / log b mod 1)_b. The neighborhood of the test phase is returned
to with bounded exponent gaps. This uses only recurrence on the compact
closure of the cyclic subgroup: each forward orbit is dense in that
closure, so finitely many backward translates of any nonempty relatively
open neighborhood cover it. No independence of inverse logarithms is
assumed. Thus for every d, there is a syndetic schedule of eligible
exponents with F(x)>(1+eta)y at all cuts x>y.

List bases cyclically. At each turn pick the earliest eligible site of
that base at least Q times the last site, for fixed Q>1 chosen so that
Q/(Q-1)<1+eta. Start above max_d d^s so all chosen sites are in M_s(D).
Ratios between consecutive chosen sites are bounded above as well,
by bounded exponent gaps for each eligibility schedule and finiteness
of D. Therefore the reserved sites of each given base have bounded
exponent gaps. At any unremoved cut x after the first removal, let y
be the last removed site strictly below x. The mass removed before x
is <=y*Q/(Q-1). The original cut surplus is F(x)-C_s; the remaining
surplus is bounded below by (1+eta-Q/(Q-1))*y-C_s. Before the first
removal there are only finitely many cuts. By the standard gap
criterion (adjoining a coin x creates a gap across the boundary of
the old and shifted finite subsets only if x exceeds the old total
mass), bounded deficit implies that FS of the remaining coins is
syndetic. Specifically a bound on consecutive differences at a finite
stage is preserved or increased at most to max(1,x-S_old) at the next.

To compute H_p(C), summability implies ||b^e theta|| tends to zero
along the chosen exponents at every base b. If consecutive gaps are
bounded by L, signed nearest-integer errors obey
  delta_next=b^(e_next-e)*delta_current
for all sufficiently late pairs: both errors are tiny and their
difference after rescaling is an integer of magnitude <1.
A nonzero error would grow by at least b each step, impossible.
So b^e theta is eventually integral. The denominator of theta in
lowest terms divides a power of each b, hence equals 1 by gcd(D)=1.
In particular the reserve has tail gcd 1; Fan v7 Proposition 8.1 gives
full subset-sum residues modulo every fixed q, also after finite removal.
The H_p argument is elementary and does not claim a new standalone
mixing theorem. Fan: https://arxiv.org/html/2607.14071v7

What the test does NOT do: not established for every admissible D;
at sigma=1 the cutoff H argument fails. Even where it succeeds,
syndeticity + H_p(C)={0} does not by itself prove cofinite sums;
Fan's criterion needs another syndetic component. Subdivision into
two true syndetic *coin* sets cannot work at sigma<2, by evaluating
both subsets at common near-aligned cuts (bounded gap forces the
total mass below any x to be >= x-O(1) in each subset). A genuinely
different way to gain thickness is still needed.
*/

import assert from "node:assert/strict";

const D=[3n,4n,6n];
const M=30n, H=35n, etaInv=20n;
const tests=[
  {d:3n,e:2n,n:8,min:301n,at:16n},
  {d:4n,e:1n,n:7,min:151n,at:6n},
  {d:6n,e:1n,n:6,min:241n,at:9n},
];
const sigmaNumerator=D.reduce((v,d)=>v+M/(d-1n),0n);
assert(sigmaNumerator===31n);
assert(H*(sigmaNumerator-M)*etaInv > M*(etaInv+2n));
const Q=32n;
assert(Q*etaInv < (Q-1n)*(etaInv+1n));
let checks=0;
for(const {d,e,n,min,at} of tests){
  const y=d**e, U=H*y;
  const cuts=[];
  let startTies=0;
  for(const b of D){
    assert(M%(b-1n)===0n);
    for(let z=1n;z<=U;z*=b){
      if(z===y)startTies++;
      if(z>y)cuts.push(z);
      assert(z!==U);
    }
  }
  cuts.sort((a,b)=>a<b?-1:a===b?0:1);
  assert(startTies===1 && new Set(cuts).size===n && cuts.length===n);
  let minFound=null, cutFound=null;
  for(const x of cuts){
    let F=-M*x;
    for(const b of D){
      let p=1n;
      while(p<x)p*=b;
      F+=M/(b-1n)*p;
    }
    assert(F*etaInv>(etaInv+2n)*M*y);
    if(minFound===null || F<minFound){minFound=F;cutFound=x;}
    checks++;
  }
  assert(minFound===min && cutFound===at);
}
console.log({exactFiniteCutChecks:checks,eta:"1/20",H:String(H),Q:String(Q)});
