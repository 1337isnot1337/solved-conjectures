# Certifying robustness of a private repair is coNP-complete

**Status:** completed complexity result for the witness-loss version of one Bermond–Thomassen suppression certificate. Direct written self-audit; no independent review, formalization, priority claim, or resolution of the conjecture.

Take the [private length-two repair problem](LENGTH-TWO-REPAIR-FLOW.md) for a prescribed suppression set $`S`$ and retained set $`U`$. Every repair uses its own interior witness in $`S`$, and each repaired tail must use distinct missing heads. Robustness with budget $`b`$ means that after every deletion of at most $`b`$ witnesses, one can still choose a full set of repairs. The witness deletion changes only the available repair routes; deficits are calculated in the fixed $`D[U]`$.

**Theorem.** Deciding robustness is coNP-complete, even when the input is strongly connected and oriented, the degree floor is odd, there is exactly one deficient tail, and a full private repair exists before any losses. In the construction the eligible witnesses of each permissible head are exactly two equal-sized groups. With a fixed deficit for the one tail, the same robustness question can instead be decided in polynomial time by a vertex-cover enumeration.

## One-tail matching form

Let $`H`$ be the permissible heads at the deficient tail, $`\ell`$ its demand, and $`W`$ its useful witness set. Take the simple bipartite graph joining a head to every one of its witnesses. A full repair exists after losses exactly when the remaining matching number is at least $`\ell`$. Thus a loss list and a matching-number calculation certify nonrobustness in polynomial time. This is the one-sided, unit-cost form of vertex matching interdiction. The general interdiction framework and earlier hardness results are due to [Zenklusen](https://doi.org/10.1016/j.dam.2010.06.006); our scope here is the two-group structure and its realization inside an oriented suppression instance, not a general priority claim for interdiction hardness.

## Two groups encode the edges of a clique

Use [CLIQUE](https://doi.org/10.1007/978-1-4684-2001-2_9) on a simple undirected graph $`G`$ with $`m`$ edges, asking for a clique of size $`k\ge2`$. It suffices to consider $`k\le |V(G)|`$ and $`m\ge q=\binom{k}{2}`$ because other instances are immediate no instances. Put $`M=m+1`$ and make a group $`W_v`$ of $`M`$ witnesses for each $`v\in V(G)`$. For each edge $`e=vw`$ there is one head $`h_e`$, adjacent to all witnesses in $`W_v\cup W_w`$ and no others. Set $`\ell=m-q+1`$ and $`b=kM`$. Before any losses all $`m`$ heads can be matched: choose an endpoint group for each edge and use distinct witnesses within each group, whose size exceeds $`m`$.

For $`Z\subseteq W`$ let $`A(Z)=\{v: W_v\subseteq Z\}`$. A head loses all witnesses outside $`Z`$ exactly when its two endpoints lie in $`A(Z)`$. Thus the number of lost heads is $`e_G(A(Z))`$ and the [one-tail cut formula](LENGTH-TWO-REPAIR-FLOW.md) gives deficit
```math
L(Z)=\max\{0,e_G(A(Z))-q+1\}.
```
A robustness failure occurs precisely if some $`Z`$ has $`L(Z)\gt\max(0,|Z|-b)`$. If $`|A(Z)|\ge k+1`$ then $`|Z|-b\ge M\gt m\ge L(Z)`$, so this does not fail. If $`|A(Z)|\le k`$, a failure requires $`e_G(A(Z))\ge q`$, forcing a clique on exactly $`k`$ vertices. Conversely losing all groups of a clique costs exactly $`b`$ and destroys $`q`$ heads, leaving at most $`m-q=\ell-1`$ repairable heads. Partial losses of other groups cannot circumvent the cut argument.

In fact the construction gives the following exact minimum loss budget that can destroy feasibility, over nontrivial instances:
```math
\min_{A\subseteq V(G):\, e_G(A)\ge q}
\bigl(M|A|-e_G(A)+q\bigr).
```
For a fixed positive-deficit cut $`Z`$ the smallest failing integer budget is $`|Z|-L(Z)+1`$, since $`L(Z)\le |Z|`$ by initial feasibility. Its deficit depends only on $`A(Z)`$, so the least costly cut for that $`A`$ consists of exactly its whole groups. Substitution gives the displayed expression.

## Strong oriented realization at an odd floor

Choose $`d=2m+1`$. The retained set comprises a regular cyclic tournament on $`2d+1`$ vertices and one extra tail $`u`$. Within the tournament designate the $`m`$ heads, $`d-\ell`$ fillers, and one additional anchor $`a`$; there is room since $`m+d-\ell+1\le2d+1`$. The tail sends arcs in $`U`$ only to all fillers, so it has deficit $`\ell`$. Send $`a\to u`$, with $`a`$ distinct from its fillers. The cyclic tournament is strongly connected by its step-one cycle and has internal degree $`d`$.

The suppressed set consists of all witness groups and a padding regular cyclic tournament on $`2d+1`$ vertices. Send $`u`$ to every witness. A witness in $`W_v`$ sends arcs to the heads for edges incident to $`v`$ and to $`d-\deg_G(v)`$ padding vertices. Every padding vertex also sends an arc to one retained filler $`f`$. No other arcs are needed. All degrees are at least $`d`$: $`u`$ gains at least $`M\gt\ell`$ original out-neighbors, each witness has degree exactly $`d`$, and the core and padding have internal degree $`d`$. There are no opposite arcs. The core reaches the tail via the anchor, and through it reaches every witness and the padding. Every witness reaches padding, which returns to the core via $`f`$. Thus the graph is strong.

The only length-two paths from the sole deficient tail through $`S`$ use its witness neighbors. Such a witness's retained out-neighbors are precisely its designated heads. The padding is not directly reachable from the tail and is irrelevant to length-two repairs. Even longer routes through it could exit only at $`f`$, which is already a retained out-neighbor of $`u`$. Adversarial deletion of padding vertices cannot remove any length-two route. This realizes exactly the bipartite instance with no additional choices and proves coNP-completeness. At odd $`d`$ the core itself meets the tournament case of the original degree threshold; the claim concerns the robustness certificate, not computing a cycle packing.

## Fixed one-tail demand

By König's theorem on bipartite matchings, after losses there is no matching of size $`\ell`$ exactly when the surviving incidence graph has a vertex cover with at most $`\ell-1`$ vertices. Enumerate every cover candidate of that size, using heads and witnesses. For a fixed candidate $`K`$, every witness outside $`K`$ that is adjacent to a head outside $`K`$ must be deleted, and deleting exactly those witnesses suffices to make $`K`$ a cover. Deleting a witness inside $`K`$ is unnecessary for this test. Compute this forced deletion count and compare it to $`b`$. This is polynomial for fixed $`\ell`$, with an exponent depending on $`\ell`$, not a uniform polynomial-time algorithm.

The bounded-demand conclusion extends to many tails when the **total** demand $`L=\sum_u\ell_u`$ is fixed. Use the layered repair network from the companion flow result. A witness loss can be represented by deleting only its final arc to the sink, since a witness has no other outgoing arc in that network. If $`L=0`$ robustness is automatic. Otherwise enumerate subsets $`F`$ of network arcs whose total capacity is at most $`L-1`$. For each, temporarily remove $`F`$ and ignore every final arc to the sink when computing reachability from the source. Every reachable witness whose final arc is not in $`F`$ must be lost; if there are at most $`b`$ such witnesses, losing them leaves a cut of capacity at most $`L-1`$, so full repair fails.

Conversely, if a loss set prevents full repair, choose the arcs of a minimum cut in the surviving network as $`F`$. They have total capacity at most $`L-1`$. Any witness reachable by the preceding test whose final arc is not in $`F`$ must belong to the loss set, since otherwise it gives a route to the sink after removing $`F`$. The enumeration therefore finds a failure. Because positive capacities are integral, at most $`L-1`$ arcs are enumerated at once. This is polynomial for fixed total demand; there is no fixed-parameter running-time claim.

## Arbitrarily many unit deficits

There is a separate polynomial-time case when every deficient tail needs only one repair. Collapse all permissible head choices for a fixed tail and witness to one edge in a bipartite graph with tails $`A`$ and witnesses $`S`$. Because each tail needs just one route and the witnesses must be private, every matching saturating $`A`$ selects permissible repairs by choosing any recorded head for each matched edge. After arbitrary loss of at most $`b`$ witnesses, this holds exactly when every nonempty $`X\subseteq A`$ has $`|N(X)|-|X|\ge b`$. This is Hall's condition after deleting as many vertices from $`N(X)`$ as the budget and its size permit.

Compute the least nonempty surplus by one ordinary min-cut per tail $`v`$: give source-to-tail and witness-to-sink edges capacity one, each allowed tail-to-witness arc capacity $`M_0>|A|+|S|`$, and add a second arc of capacity $`M_0`$ from the source to $`v`$. The cut with all tails and witnesses on the source side has capacity at most $`|S|`$, so a minimum cut cannot cut a large edge. Its source-side tail set $`X`$ contains $`v`$, and the least costly source-side witness set for that $`X`$ is $`N(X)`$. Subtract $`|A|`$ from the minimum cut value and minimize over $`v`$. With no deficits the instance is automatically robust. This is the usual one-sided [bipartite matching surplus](https://doi.org/10.1016/j.disopt.2019.100551), specialized to private repairs; unlike nonunit demand, it does not require separate head resources for the same tail.

Audit checked the direction of the robustness inequality, strictness by integer budgets, the initial matching, the harmlessness of deleting partial groups in the projected cut, degree and orientation in the realization, and protected status of heads in the one-sided problem. No claim is made that the general Bermond–Thomassen conjecture is resolved.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/256af9bbb51e7389a44e57948b574877fc684a85/research/bermond-thomassen-private-repair-robustness-hardness.md), blob `1127e5031f73d8d264ccf67c28757e6476d78358`.
