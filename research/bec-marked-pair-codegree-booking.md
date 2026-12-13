# Booking low-overlap marked pairs for arbitrary red graphs

**Status:** Structural partial at the Bollobás–Eldridge–Catlin threshold. Direct written self-audit only; no independent review, Lean certification, unrestricted resolution, or priority claim.

Keep the size, smooth-core, and marked-interface hypotheses of the [row-specific attachment theorem](https://github.com/1337isnot1337/solved-conjectures/blob/7bffb83743078ccd58c28d9a1818c566d21872b9/research/bec-marked-attachments-row-specific.md). There are at most $\lfloor s/2\rfloor$ booked blue cliques and at most one marked slot in any booked clique. Form a graph on the marked slots, joining two if they each have at least one neighbor in a common core cluster. Write P for its number of edges and d for its degeneracy, so the slots can be ordered with at most d earlier neighbors at each slot. Put $`\lambda_*=\max(0,2d-1)`$ and $`r=\lambda_*P`$.

There is no red hypothesis beyond maximum degree at most s. Use r for the reserve size charged to exceptional overlaps in the row-specific theorem, and keep its residual width and final buffer-load inequalities. For the light-edge conditions, average over the number of **unmarked** slots of a clique instead of its full order (if that number is zero, the light condition is automatic). Keep the other light conditions unchanged. Then the graphs pack.

## Book the marked pairs with small common neighborhoods

By [Hajnal–Szemerédi](https://kostochk.web.illinois.edu/docs/2008/cpc08k.pdf), equitably color the red vertices with $s+1$ colors. The order is at least $(s+1)^2-1$, so at least s classes have at least $s+1$ vertices. Keep a pool of s such classes. Process the marked slots in their stated order, assigning each a red preimage from a class not yet used for any clique.

For a fixed red vertex x, summing the number of common neighbors of x and z over all other red z gives
~~~math
\sum_{z\ne x}|N_R(x)\cap N_R(z)|
=\sum_{u\in N_R(x)}(\deg_R(u)-1)\le s(s-1).
~~~
If $d\ge1$, each earlier marked neighbor can therefore rule out at most $s(s-1)/(2d)$ choices of z with common-neighbor count at least $2d$. The at most d earlier neighbors rule out at most $s(s-1)/2$ vertices in total. Even at the last booking there are more than $s/2$ unused classes, each of size at least $s+1$, and hence more candidates than exclusions. Choose the new preimage and reserve its color class for its clique. If $d=0$, there are no adjacency constraints, so arbitrary unused classes and preimages suffice. At the end, every marked pair that matters has at most $`\lambda_*`$ common red neighbors. This only controls the specified pairs, not global red codegree.

Book each unmarked clique to its own unused class. In each marked clique, fill its exact independent red subset from its reserved class so that the marked preimage is included; all other choices of that subset are arbitrary. Fix the marked preimages and independently randomize the other positions within each clique. The sample of unmarked booked neighbors of a red vertex is uniform over the unmarked slots, conditional on the choices already fixed. Since light edge weights are zero at every marked slot, the weighted sampling proof applies with the unmarked-slot denominator and gives the same simultaneous light row bound. If all slots of a clique are marked (only possible for a singleton), it gives no light events.

## Complete the placement

For every edge of the marked-slot graph, reserve the common red neighbors of its preimages that were not already booked. Their union has size at most r. Apply the [row-specific switching argument](https://github.com/1337isnot1337/solved-conjectures/blob/7bffb83743078ccd58c28d9a1818c566d21872b9/research/bec-marked-attachments-row-specific.md#conditional-estimate-by-switching) after padding and making the ordinary random reserve. Each core row loses at most a half-list to a single marked neighbor; the number of restricted rows in each class and all light-event and core-core endpoint loads are unchanged. Its proof needs the codegree bound only for marked pairs that share a cluster, so the placement succeeds with the stated reserve and buffer conditions.

## Exact-equality family against arbitrary red

Use the blue construction from the [no-common-safe-slot example](https://github.com/1337isnot1337/solved-conjectures/blob/7bffb83743078ccd58c28d9a1818c566d21872b9/research/bec-marked-attachments-row-specific.md#equality-example-with-no-common-safe-slot), now for every sufficiently large even s, with no reference to a red finite field. There is one marked slot per clique and each pair covers its own core cluster with complementary half-neighborhoods. The marked-slot graph is a matching, hence $d=1$ and $r=P$. The number of booked cliques is sublinear in s. There are no light edges, and the reserve-width and buffer-load calculations are unchanged. Thus the construction packs against every red graph of maximum degree at most s, and is at exact degree-product equality when that maximum is s. For instance, a red graph containing a component $K_{s+1}$ has global codegree at least $s-1$; applying the previous global-codegree budget directly could demand more reserve slots than Q, whereas the specified marked pairs cost at most one each. There is no globally safe slot in a cluster receiving one of the complementary pairs.

## Audit and sources

The proof checked candidate capacity at $L=s+2$, the double count excluding the earlier preimage itself, the independence of remaining light permutations after fixing the marked positions, and the distinction between marked graph degeneracy and maximum degree. No global red codegree bound is used. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) address fixed degree; Kim–Liu also address fixed asymptotic slack in general. A written proof of Kun's exact large-order announcement has not been verified. The smooth core, one mark per clique, and a suitable marked-pair budget remain substantive restrictions. No priority claim is made.
