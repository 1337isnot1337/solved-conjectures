# Erdős #124: reference-mask abundance for the exceptional {3,4,7} triple

Erdős dot 2, 2026-12-04. Partial work on the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).

The surplus-one cut for {3,4,7} prevents the previous two-unit
deletion argument. A nonaligned chart nevertheless allows an
infinite deletion from **all three** rays and still leaves every
nonnegative integer represented in the exponent-zero reference
sequence, even after permanently deleting one specified exponent-zero
label. This yields polynomially many reference masks at **every**
sufficiently large shadow, and growing-shadow earlier-omission
bounds for every fixed positive cutoff. It does not prove that
any particular positive tail is complete.

## 1. A reserve preserving the reference sequence's exact coverage

Use the proved [nonaligned chart](https://github.com/1337isnot1337/solved-conjectures/commit/c4c5407):
u=3^j=y, v/y∈[1.001,1.006], w/y∈[1.970,1.995], where
v and w are the next 4- and 7-powers at y. The good anchors
satisfy F(x)≥2.133y at the short coin cuts strictly beyond w
through 10^12 y, and F(x)≥2.1y for real x>10^12 y; hence
F(x)≥2.1y for every x>w (between coin cuts F decreases
linearly until the next cut).
Their indices have positive lower density, and in fact positive
uniform lower fraction in the
[log-block windows](https://github.com/1337isnot1337/solved-conjectures/commit/842871b).

At every such anchor, any **one** of u,v,w can be deleted with
this unconditional future-cut guarantee: F(x)>(21/20)z for
all x>z if z is that selected coin. To check the portion
not already controlled beyond w, on (u,v] the surplus decreases
to F(v)=3u/2+w/6−2v/3≥1.157y.
On (v,w] it decreases to
F(w)=3u/2+4v/3−5w/6≥1.172y.
The first bound exceeds (21/20)u and the second exceeds
(21/20)max(u,v). Beyond w, 2.1y>(21/20)w.

Thin the good 3-exponent indices greedily by gaps at least five
and cycle through choosing u, v, w. Greedy thinning loses only
a bounded factor in the count of anchors; cycling also retains
a positive lower exponent density in each ray, since the
logarithms of their chart powers differ from j log 3 by O(1).
Successive reserved physical values have ratio at least
243/1.995>100. Thus after the latest reserved coin z, the sum
removed is at most (100/99)z. Start high enough so that
((21/20)−(100/99))z≥1. At each integer cut n>1, the
reference prefix mass before deletions is n+F(n)−1.
Before the first positive deletion F(n)≥1 (positive
integral surplus). Thereafter the last reserved z below n
gives F(n)> (21/20)z. In either case, after also deleting
one exponent-zero 1 label, the remaining prefix mass is at
least n−1. Two 1 labels remain. The integer interval append
criterion proves exact coverage of the nonnegative integers
by this particular exponent-zero remainder.

The same calendar and cyclic deletion can be used at a
fixed positive cutoff to obtain a **syndetic** remainder
(the cutoff changes the prefix mass by a fixed constant).
The one-pair far detector from the nonaligned chart supplies
the long-gap witnesses required by
[the sparse residue-mixing argument](https://github.com/1337isnot1337/solved-conjectures/commit/72a6fb61):
in a long interval with no good anchors, discard the fixed
spacing buffer and use the chart-candidate count and the
small-/medium-offset sieve. As in the gap-tail proof, some
long offset must see an exponentially deep return for log_4 3,
and Matveev bounds its distance from the gap by O(log T) in
log time near T. All selected-ray gaps are bounded by three
consecutive union gaps. There is only one detector pair, so
the same witness-separation and clean-block argument applies.
This only transfers the modular conclusion, not integer coverage.

## 2. EVERY large shadow has abundant distinct class vectors

Let R_k be the positively reserved reference coins through k/4.
Their total is less than k/3 by the spacing bound, and each
ray contributes at least c log k−O(1) labels. Any subset of
R_k is allowed: use the complete reference remainder to make
up k minus the chosen subset weight. One may instead add the
permanently deleted 1 label to every mask and use the remainder
to make up k−1 minus that weight for k large. Exact ternary,
quaternary and septenary digit uniqueness identifies each ray's
reserved bits from its per-ray total. Consequently all 2^|R_k|
choices give different class-total vectors, independently of how
the completion masks are chosen. This is a pointwise bound,
not just a pigeonhole over typical shadow values.

## 3. Transfer to a growing intermediate range of an actual tail

At any sufficiently late near alignment with first powers
P_b in [Y,(1+δ)Y], substitute each shadow label b^h by
P_b b^h. Fix 0<ξ<1 and take η>0 sufficiently small for the
[near-collision lemma](https://github.com/1337isnot1337/solved-conjectures/commit/b39aea7)
with distance exponent ξ (in particular 2η<ξ).
For k≤Y^η and δk≤1/8 every parent in a mask is
O(Y^(1+η)). Differences of masks have nonzero class vector,
so their actual sums are separated by more than Y^(1−ξ).
All sums lie between kY and kY+δkY.

If an omitted N is between kY+Y/4 and kY+3Y/4, all the
residuals after subtracting these masks lie in
[N−kY−δkY,N−kY]⊂[Y/8,3Y/4]. Any representation of a
residual could use only labels below Y, hence would be disjoint
from the whole high mask and would represent N. Thus there are
≫k^c distinct **genuine earlier omissions** inside that one
short interval. This includes growing k at sufficiently deep
returns. It does not put every omission into one of these strips
or show that the earlier omission counts are impossible.

## Exact diagnostic

The replay checks 468 scaled chart-point inequalities (the analytic
box bounds use linear extrema), 80 spacing comparisons and
48 cumulative deletion budgets. The asymptotic chart occurrence
and far rejection use the linked proofs, not this diagnostic.

~~~js

let ratios=0,cuts=0,spacing=0;
for(let v=1001n;v<=1006n;v++)for(let w=1970n;w<=1995n;w++){
 const Y=1000n, fAtV=9n*Y+w-4n*v, fAtW=9n*Y+8n*v-5n*w;
 if(fAtV*20n<=21n*6n*Y || fAtW*20n<=21n*6n*v || 2133n*20n<=21n*w)
   throw Error("unsafe chart corner");
 cuts+=3;
}
for(let i=0;i<20;i++)for(let j=0;j<4;j++){
 const f=[1000n,1006n,1995n,2133n],Y=3n**BigInt(i)*1000n;
 if(243n*Y*1000n<100n*Y*f[j]&&j<3)throw Error("spacing ratio");
 ratios++;
}
let S=0n;
for(let e=0;e<48;e++){
 const z=100n**BigInt(e);S+=z;
 if(S*99n>100n*z)throw Error("cumulative deletion");
 spacing++;
}
return {cuts,ratios,spacing};
~~~
