# Unmarked edges between prebooked cliques in BEC packing

**Status:** Exact-threshold structural partial. Self-audited written proof; no independent review, Lean certification, unrestricted resolution, or priority claim.

Use the hypotheses of the [connected-clique theorem](https://github.com/1337isnot1337/solved-conjectures/blob/558ec97df74669c80e05017ad1d1864a65cd15d4/research/bec-connected-booked-clique-region.md), except now allow inter-clique edges between two unmarked slots. Let K be a fixed positive integer, put $\delta=1/(4096K)$, and assume:

- Each booked clique A has $u_A\ge s/3$ unmarked slots.
- Each unmarked slot sees at most K unmarked neighbors outside its own booked clique, and each inter-clique interface has at most $s/1024$ edges with two unmarked endpoints.
- The blue quotient of these interfaces has maximum degree strictly below $\delta s/4$.
- The average light edge count into any core cluster from a booked clique, per unmarked slot of that clique, is at most $1/4096$ instead of $1/2048$.

Then the packing exists for arbitrary red of maximum degree at most s. The earlier marked and buffer budgets are unchanged.

## Lay out the filler pools

Take s independent red pools of size $s+1$ from the large equitable color classes. On the pools, mark a pair heavy if its red edge count is at least $\delta s^2$. The maximum degree of the heavy graph is at most $(s+1)s/(\delta s^2)\le2/\delta$ by counting incident red edges of one pool. Pad the quotient of blue unmarked interfaces to s vertices by isolated placeholders. The [Sauer–Spencer bound](https://doi.org/10.1016/0095-8956(78)90006-0) places the red pools onto the quotient so that no heavy pair meets a blue unmarked interface: the product of the two auxiliary maximum degrees is strictly below $s/2$.

Keep the chosen filler pools for the actual booked cliques and use the unused classes for marked booking. The count of available classes and every exclusion from the connected-clique proof are unchanged. Choose the marked preimages and each clique's exact subset of fillers, but leave the unmarked bijections unfixed. Marked-to-marked and marked-to-unmarked edges already cannot collide. Subsetting the filler pools preserves the upper bound $\delta s^2$ on each relevant red edge count.

## Pack the unmarked interfaces

Start with independent uniform bijections on the filler subsets. For every red edge and compatible blue inter-clique edge with two unmarked endpoints, forbid the orientation mapping the red endpoints to the blue endpoints in the paired cliques. For a red row the total bad-event probability is at most $9/1024$: sum over its at most s red neighbors, each of which contributes at most $s/1024$ compatible blue edges, with denominator at least $(s/3)^2$. For a blue column the total is at most $9K\delta=9/4096$, by summing over its at most K unmarked external neighbors and using the relevant nonheavy red pair counts. Thus both totals are at most $1/64$.

Use the canonical lopsided graph joining events sharing any row or column, with weights twice their probabilities. The incident weight per endpoint is at most $1/32$; a bad event has four endpoints. The asymmetric local lemma applies. Let G be the positive-probability event of avoiding all these collisions.

## Preserve the light row bound after conditioning

Under the distribution conditioned on G, any canonical event A specifying $\ell$ legal assignments has probability at most $\exp(\ell/8)$ times its unconditional probability. To see this, split the bad events into those that share an endpoint with A and those that do not. The canonical lopsided property bounds the conditional probability of A under avoidance of the latter by its unconditional probability. For these product permutations the property also follows by forcing A one assignment at a time by swapping images. This sends the uniform law to the uniform law conditioned on A: once previous assignments are fixed, the legal outputs have the same number of preimages. A swap removes only assignments meeting an endpoint of A, so it cannot destroy any canonical event disjoint from A. Thus avoidance of all endpoint-disjoint events is no more probable after forcing A.

The standard conditional avoidance estimate in the [asymmetric local lemma](https://doi.org/10.37236/981) bounds the probability of also avoiding the incident events, conditional on the other avoidances, below by the product of one minus their weights. There are at most $2\ell$ endpoints of A, so the sum of incident weights is at most $\ell/16$. Every weight is below $1/2$, whence that product is at least $\exp(-\ell/8)$. Dividing gives the claimed inflation bound.

Fix an unbooked red vertex and a core cluster. In booked clique A let $d_A$ denote the number of neighbors of this red vertex in the chosen filler subset. For any set of unmarked slots S, summing the inflated canonical probabilities of its distinct possible preimage assignments shows that the probability all its preimages are among the tested red neighbors is at most
~~~math
\exp(|S|/8)\prod_A(d_A/u_A)^{|S\cap A|}.
~~~
The unconditioned probability has the displayed product as an upper bound by sampling without replacement. The canonical events summed here are disjoint. Expand the same weighted product as in the light-booking argument, now using this bound on each joint inclusion. If X counts incident light edges into the cluster, the chord bound on weights in $[0,k_E]$ gives
~~~math
\mathbb E[\exp(X/k_E)\mid G]\le
\exp\bigl(e^{1/8}(e-1)s/(4096k_E)\bigr).
~~~
Here $\sum_A d_A\le s$, and a clique's total light weight is at most $u_A/4096$. Since $w\ge3s/4$, Markov gives $\Pr(X\ge w/256\mid G)\le\exp(-s/(512k_E))\le s^{-8}$. The union bound over at most $L^2s$ tests fixes an unmarked placement that packs all the booked interfaces and has all the light row bounds. The light column, row-specific marked constraints, and final buffer arguments now apply unchanged.

## Equality and scope

In the [connected exact-equality example](https://github.com/1337isnot1337/solved-conjectures/blob/558ec97df74669c80e05017ad1d1864a65cd15d4/research/bec-connected-booked-clique-region.md#exact-equality-with-a-connected-booked-region), add between each successive pair of booked cliques a matching of $\lfloor s/2048\rfloor$ unmarked slots on each side. The unmarked quotient is a cycle, the unmarked external degree is at most two, and each previously unmarked slot gains at most two edges, so the blue maximum remains s. The marked counts, reserve tests, and zero light-to-core loads stay unchanged. At red maximum degree s the degree product is $Ls+1$. The prescribed booking now has edges with neither endpoint marked, excluded by the preceding connected-clique theorem.

The audit checked the strict auxiliary packing inequality, all orientations for the canonical loads, and the conditional inclusion moment; conditioning on collision avoidance is not treated as independence. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) cover fixed actual degree; Kim–Liu also cover fixed asymptotic slack. Kun's large-order exact announcement remains without a verified written proof in this search. The smooth core and quantitative interface restrictions remain. No priority claim is made.
