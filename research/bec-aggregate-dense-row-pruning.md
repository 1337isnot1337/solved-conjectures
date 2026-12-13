# Aggregate dense row pruning for booked BEC cliques

**Status:** Exact-threshold structural partial; direct written self-audit, no independent review, Lean certification, unrestricted resolution or priority claim.

Use the [weighted dense-interface theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7674db8d36ed72f658a3dc52c66f8b482bcc72e2/research/bec-weighted-dense-booked-interfaces.md) with all its hypotheses except replace the dense pruning charge in the capacity condition by

~~~math
F_A^{\rm agg}=\left\lceil2048\sum_{e\ni A}\delta_e M_e\right\rceil .
~~~
Only dense interfaces are summed. The graphs still pack against every red graph of maximum degree at most s. The required charge is never larger and the improvement before rounding can be a factor equal to the dense quotient degree.

## Proof

Choose the same whole-pool layout: a dense interface e from A to D sees fewer than $\delta_e s^2$ red edges between full prospective pools $P_A,P_D$, and the sparse column bounds are simultaneous. No change in the layout event or its conditional law is needed. For each red row x in $P_A$, let $d_R(x,P_D)$ count its red neighbors in $P_D$. Use a single nonnegative load for the row:

~~~math
T_A(x)=s^{-2}\sum_{e=AD\ {\rm dense}} M_e d_R(x,P_D).
~~~
Summing over all x in $P_A$ shows $\sum_x T_A(x)\le\sum_{e\ni A}\delta_e M_e$. Prune the rows with $T_A(x)>1/2048$. Their number is at most $F_A^{\rm agg}$. Pruning can be done independently in each A against the full prospective pools. Consequently it is compatible with the old marked exclusions regardless of their overlap, and all bounds remain valid after choosing exact filler subsets.

For each surviving x, the total contribution of dense conflicts involving x to the canonical event-probability sum is at most $9T_A(x)\le9/2048$: for an interface e there are at most $M_e d_R(x,P_D)$ events, each with two fixed endpoints in *different* independent filler permutations. Each filler set has at least $s/3$ slots, giving the denominator bound. The column load uses only the full-pool edge counts and the blue weighted degree, and stays at most $9/4096$. The sparse red and blue loads are unchanged. This gives exactly the former endpoint allowances, so the same conditional filler lemma supplies collision-free fillers with the required light-row bounds. The marked, core and buffer steps are unchanged.

## Strict gain at exact equality

Take the [growing-sparse-star family](https://github.com/1337isnot1337/solved-conjectures/blob/9d186ea56737748c56affdd5c81887c275673f6a/research/bec-growing-unmarked-booked-degree.md#equality-with-growing-unmarked-degree), using its buffer of order $s^2$ and the tighter sparse caps of the mixed theorem (one edge per pair already fits for large s). From the buffer carve out a center clique and $q=\lfloor s^{1/5}\rfloor$ leaf cliques, all of order $s-t+1$ with $t=\lfloor s/(2^{22}q^2)\rfloor$. They have no marks or light/core attachments. For each leaf, use a disjoint set of t center slots and t leaf slots to add a complete bipartite interface. Delete old buffer edges incident to these new booked slots. Since $qt=o(s)$, the center sets fit, and the new bookings consume only $O(s^{6/5})$ slots, preserving the width and strict load margins of the buffer and the cap on the total number booked. Each clique has more than $s/3$ unmarked slots and degree at most s, attaining s at all new interface slots. With red maximum degree s the product is still $Ls+1$.

Set $\delta_e=256q/s$ on each new dense interface. The reciprocal sum at the center is $s/256$ and the weighted degree at any new slot is at most $\delta_e t\le 1/(16384q)$. The center pruning charge before rounding is $2^{19}q^2t^2/s\le t/8$; the new leaves have no higher charge. These cliques have t spare positions for the capacity test. Every dense interface has $t^2$ edges, asymptotically more than s, so no such interface can be put in the sparse family.

For the previous weighted theorem, let $u_e=1/\delta_e$ for any allowable choice. The center requires $\sum_e u_e\le s/256$. Convexity of $u^{-1/2}$ gives $\sum_e\sqrt{\delta_e}\ge q\sqrt{256q/s}$. Hence the previous center charge is at least $2^{19}q^3t^2/s$, whose ratio to t tends to infinity (asymptotic to $q/8$). The previous theorem cannot certify this prescribed layout with any eligible thresholds. This is a separation of sufficient conditions, not a nonpacking instance or a statement about alternative decompositions.

## Scope and audit

Checked the dense row count against the full pools, the denominator and lack of orientation duplication for a fixed row and distinct neighbor clique, the unchanged column bound, and both capacity inequalities in the exact-equality example. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) prove fixed-slack packing and an exact result when one actual degree is bounded; the degrees here can both grow. The supplied smooth core, buffer and weighted interface hypotheses are still restrictions. Kun's written large-order exact argument remains unverified; no priority claim.
