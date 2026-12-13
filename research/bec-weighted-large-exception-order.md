# Weighted random orders for large exact-BEC exceptions

**Scope:** Structured exact-product BEC theorem with an exceptional set occupying a large fixed fraction of the vertices, provided its total attachment weight is small. The raw greedy pool may be one in the final slot. No discrepancy, exceptional coloring or block condition is used. Direct written self-audit; no independent mathematical review, formal verification, priority claim, or unrestricted resolution.

## Theorem

Let H,F have order n and degree caps a≤b with a≫log n and (a+1)(b+1)≤n+1. Let E have order t, and let C be its complement of order h≥cn for fixed c>0. Write d=Δ(F[E]). Fix ε>0 and suppose

~~~math
t+ad\le n,\qquad
a\,\Delta(F[C])\le(1-\varepsilon)h .
~~~

Require each core target to have at most σb neighbors in E for sufficiently small fixed σ, and suppose the total attachment satisfies

~~~math
e_F(E,C)=o(bn/\log b).
~~~

Then H and F pack. The residual degree cap used for F[C] may be padded to a sufficiently large constant if necessary: one can replace it by max of that cap and the degree threshold of the [robust list theorem](bec-asymptotic-list-packing-robustness.md), at the stated slack ε/2 for large n, since a≤√n and h≥cn.

There is also a fixed-fraction variant: if the first inequality has margin n−t−ad≥κn for fixed κ>0, then one only needs e_F(E,C)≤αbn for a sufficiently small fixed α depending on κ,c,ε. This margin is not assumed in the little-o theorem above.

## Weight the reciprocal pool cost, not the number of bookings

Fix an order of E. For slot i with target v_i write w_i=d_F(v_i,C), and d_i for the number of its target neighbors in earlier slots. Set L_i=n−i+1−ad_i, a positive lower bound for its legal pool. Uniformly book from each legal pool. For a fixed source row x let Y_i indicate that slot i uses one of its source neighbors. Its conditional hit probability is bounded by p_i=min(1,a/L_i). Because 0≤w_i/b≤1, convexity gives e^(w_i/b)−1≤(e−1)w_i/b. Thus

~~~math
\mathbb E\exp\left(\sum_i (w_i/b)Y_i\right)
\le \exp\left(\frac{e-1}{b}\sum_i w_i p_i\right).
~~~

In particular if Σ_i w_i p_i=o(ab), the chance of weighted row cost above σab is at most exp(−σa+o(a)). The union bound gives all the static row budgets simultaneously. The corresponding fixed-constant bound Σ_i w_i p_i≤σab/[2(e−1)] suffices as well.

Take a uniform order of E. If ad≤h/2, all pools have L_i≥h/2, and the weighted sum is at most (2a/h)e_F(E,C), which meets the required threshold whenever the attachment assumption holds. Otherwise d>h/(2a)≥cb/2, since ab≤n. At a target v the rank among its d_F(v,E) neighbors in E gives a uniform earlier-neighbor count from zero through that degree. From L_i≥1+a(d−d_i), the [random-order estimate](bec-random-order-exception-certificate.md) gives expected p_i=O_c(log b/b), uniformly in v. Linearity with the fixed weight d_F(v,C) yields expected weighted cost O_c(e_F(E,C) log b/b)=o(n). If ab is not comparable to n, this case cannot occur: ad≤ab and ad>h/2 imply ab>cn/2, so o(n)=o(ab). Choose an order of no greater weighted cost. For the margin variant every L_i≥κn, so use p_i≤a/(κn) directly.

## Complete the exact-product packing

The resulting legal exceptional booking gives at most σab distinct static vetoes per source row, and the core-side assumption gives the same column cap. This is at most σh/c, which is below the forbidden-board constant of the list theorem for sufficiently small σ. The residual degree caps have fixed product slack, so robust list packing on the core finishes, with no cut condition. The auxiliary σ in the occupancy bound and the core attachment requirement may be chosen to be the same sufficiently small constant.

## Equality example with half the targets booked and a last-slot pool of one

Take even a=b divisible by four, n=b²+2b, t=b²/2+2b, h=b²/2 and d=b/2. Form *any* d-regular graph on the t exceptional targets. Select r=⌊b^(1/3)⌋ of these targets and give each b−d neighbors in C, using all distinct core endpoints across the r demands; this is possible since r(b−d)=o(h). Other exceptional targets get no bulk neighbors. Before the attachments, put any graph of maximum degree at most ⌊(1−ε)b/2⌋−1 on C, for instance a union of cliques near that order. Adding at most one attachment per core vertex then leaves the asserted residual cap (in fact those attachments are removed with E). The exceptional degree cap b is attained, the core attachment degree is at most one, and the total attachment is O(b^(4/3)), well below bn/log b. The core product has the stated slack. With a b-regular source the original product equals n+1.

Every insertion order has raw lower bound one at its last slot because d_i=d there and t+ad=n. Counting all exceptional bookings as equally expensive would not give a vanishing weight budget: t is asymptotic to n/2. The weighted argument only charges actual core incidences. The proof handles any d-regular exceptional graph in the example, with no concentration assumption on its internal cuts.

**Audit and attribution.** Fix the insertion order after averaging its deterministic weighted costs, and only then sample legal bookings. The target weights are fixed data; their dependence on a vertex's rank is not presumed independent. The completion uses the adapted [Kim–Liu](https://arxiv.org/html/2612.10346v1) list argument, with strict slack in the residual graph product. The criterion supplies no conclusion if the product condition for the exception fails or the core has no fixed slack. No unrestricted exact result is claimed.
