# Macroscopic upper cuts suffice when the BEC core has a degree gap

**Scope:** Exact-product packing after a sparse exceptional prepack, using only upper discrepancy on macroscopic cuts and no local neighborhood, high-target-fraction, or tentative-fixing hypothesis. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Degree-gap transfer

Let a≤b, (a+1)(b+1)≤n+1, and fix η>0. Assume that for every fixed q>0 the target has degree-centered upper discrepancy ρ_q=o(1) on sets W,T of sizes at least qn:

~~~math
e_{\rm ord}(W,T)\le (|W|/n)d_F(T)+\rho_q(b/n)|W||T|.
~~~

Let E=o(n) in order and suppose every target in the remaining core C has internal degree at most (1−η)b. Assume a legal prepack of E, with at most σab distinct static forbidden entries in every remaining row and column, for sufficiently small fixed σ depending on η. Then the graphs pack preserving the exceptional prepack. There is no lower bound on the number of high target vertices, and no neighborhood density condition. In particular if all remaining targets have degree at most (1−η)b **in the original target**, that is more than enough.

Write h=n−|E|. For any residual bijection, the raw conflict multiplicity from the residual graphs is at most (1−η)ab in each row and column, since the target residual has the degree gap. Adding the distinct prepack vetoes leaves minimum candidate degree at least h−(1−η+σ)ab≥(η/2)h for large n.

For any fixed-size-fraction target set T in C, the total of its edges into E is o(b|T|): pad E to a set of order ⌈q n⌉ for an arbitrarily small fixed q, use nonnegativity, and apply the original upper-cut bound to that set and T. For each fixed lower size fraction of T this gives a bound (q+o(1))b|T|, then send q to zero. Hence d_F(T)≤(1−η+o(1))b|T|, although individual full target degrees may lack this gap.

For any macroscopic residual cut S,T and any residual bijection, write the raw count as a weighted sum of f=A_F 1_T. Use the source **residual** neighbors to form the weights, zero-extend them via the bijection to all original target positions, and note all weights are at most a and their total is at most a|S|. Replacing them by weights a on the top |S| coordinates can only increase the sum. The original upper estimate and the degree bound on T then bound raw multiplicity by (1−η+o(1))|S||T|. Overcounting by including adjacencies from f into E is harmless because weights there are zero before this replacement. The static board removes at most σab min(|S|,|T|) distinct entries in the cut. For both cut sizes at least a sufficiently small fixed multiple of n, this is at most a small fixed multiple of |S||T| when σ is chosen accordingly.

In [Kim–Liu Lemma 9.7](https://arxiv.org/html/2612.10346v1) take the rotation parameter to be η/8. It tests cut sides greater than ηh/16, so the preceding macroscopic estimates suffice. Its source degree requirement holds since a≤√n and h∼n. Thus the lemma directly packs the residual along the static board. No random fixing or repeat credits are needed.

## Automatic prepack under an order/degree certificate

Suppose additionally a≫log n, |E|=o(n/log b), each core target has at most σb neighbors in E, and |E|+aΔ(F[E])≤n. Then the [random-order prepacking proof](bec-random-order-exception-certificate.md) provides the requisite static board: in the dense-product case ab≥n/2 its expected reciprocal cost is O(|E| log b/b)=o(a), and for ab<n/2 all greedy pools are at least n/2−|E|. The conditional occupancy union bound still works with a≫log n. Each weighted row sum controls distinct static vetoes, and the core-side cap controls the columns. In particular this applies to an arbitrary exceptional graph with |E|≤n−ab and the other stated conditions.

For example at balanced equality take even a=b, n=b²+2b and E of size 2b. Put any even-degree regular graph of degree near 3b/4 on E and give each exceptional vertex enough bulk neighbors to attain b, distributing the demands across distinct bulk endpoints (the total is below n−|E|). Give the bulk a regular spectral circulant of degree near b/4. Then the target has cap b but only O(b) vertices of degree at least b/2. Its macroscopic centered upper error tends to zero by the spectral core and the O(b²) perturbation from exceptional incidences. The core gap, random-order certificate, and core-side cap hold. Taking an a-regular source attains the exact product n+1; the theorem works against arbitrary capped H and any stated exceptional regular graph.

## How a low mean produces a small high-degree closure

If d_avg≤(1−2η)b, let I be the targets of degree greater than (1−η)b. Taking T=V in the original upper-cut hypothesis and padding I to a fixed-size-fraction set W shows |I|=O_η(ρ_q n) for that fixed q: first it must be smaller than qn, since otherwise a qn subset violates the bound. Uniform padding then preserves expected excess (1−p)Σ_(v∈I)(d(v)−d_avg)≥(1−p)ηb|I|, with p≤q+o(1). Close I at threshold σb to get E. At every stage with size at least 2|I|, its induced oriented density is at least σb/vertex by counting the edges present upon additions. Choose a fixed q sufficiently small relative to σ. The cut bound prevents its reaching size qn, and the [independent centered-padding identity](bec-random-padding-exception-budget.md), with m=⌈qn⌉ and p≤q+o(1), bounds any such dense stage by O_σ(ρ_q n). Thus the closure is small, and at exit has the required internal core gap and core-side cap. One still needs a legal prepack; the automatic certificate above is one option. For example if the normalized error at the required fixed scales is o(1/a) and a≫log n, then |E|=o(n/a)=o(b) in the dense-product regime, so the certificate is automatic. This is a quantitative sufficient regime, not a claim that the original asymptotic upper bound always supplies such a rate.

**Audit and attribution.** Pointwise counts are in the residual target; the macroscopic raw cut estimate uses the original degree-centered bound. The padded attachment estimate is uniform over macroscopic target sets. The two estimates have different roles and require no assumption that all original target degrees are low. Completion uses Kim–Liu's rotation, and the random-order requirement applies only when using it to construct the prepack. No unrestricted or priority claim is made.
