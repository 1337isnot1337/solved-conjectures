# Weighted quotient avoidance and multi-pivot cycle budgets

**Status:** completed refinement of a restricted Bermond–Thomassen transfer. Not a full resolution. Direct written self-audit; no independent review, Lean formalization, or priority claim.

Use the notation of the [weighted-transversal substitution theorem](WEIGHTED-TRANSVERSAL-SUBSTITUTION.md). In a substitution $`D=T[H_1,\dots,H_t]`$, let $`n_i=|H_i|`$, let $`g_i=\sum_{i\to j}n_j`$, and let $`b=\nu_n(T)`$. Assume now the min–max property for **all** nonnegative integer quota vectors, not merely the original size vector. For example, [Millani–Steiner–Wiederrecht, Theorem 4.12](https://arxiv.org/abs/1903.02872) supplies this property for strongly planar $`T`$. Both $`\nu_n(T)`$ and $`\nu_n(T-i)`$ use the original capacities on vertices still present. Removing a vertex of zero capacity yields the same maximum packing.

## Minimum use of one pivot and its exact degree credit

**Lemma.** Among all maximum capacitated quotient packs, the smallest number of cycles through $`i`$ is exactly
```math
r_i^{\min}=b-\nu_n(T-i).
```
At least this number is necessary since otherwise more than $`\nu_n(T-i)`$ cycles avoid $`i`$. To attain it, write $`\beta=\tau_n(T-i)=\nu_n(T-i)`$. Every feedback vertex set of $`T`$ containing $`i`$ has quota cost at least $`\beta+c_i`$ when the quota at $`i`$ is changed to $`c_i`$. Every set avoiding $`i`$ retains its original cost, at least $`b`$. Set $`c_i=b-\beta`$, which is nonnegative and at most $`n_i`$ by the necessary bound applied to an original optimal pack. Every feedback set now costs at least $`b`$; the weighted equality gives a pack of at least $`b`$ under the smaller quota, and therefore exactly $`b`$. This proves the lemma. Different pivots may require different maximum packs.

Suppose $`b<k`$, $`D`$ has minimum out-degree at least $`2k-1`$, and $`i`$ is a sink outside a minimum feedback set for the original sizes. Then $`g_i\le b`$. Reserve a maximum quotient pack realizing $`r_i^{\min}`$. The remaining induced module $`H_i`$ is nonempty by $`n_i\ge2k-g_i>b`$, and its minimum out-degree is at least
```math
2(k-b)-1+\bigl(b-g_i+\nu_n(T-i)\bigr).
```
The credit term is nonnegative and strengthens the earlier pivot bound. It need not be positive for a single directed-cycle quotient. It can be large for a quotient with alternate cycles avoiding the pivot, even when $`g_i=b`$.

In particular, there is an unconditional degree consequence for arbitrary child modules if this credit pays the relevant residual threshold. Let $`f(q)`$ be any proven sufficient universal minimum out-degree for $`q`$ disjoint directed cycles. If
```math
b-g_i+\nu_n(T-i)\ \ge\ f(k-b)-\bigl(2(k-b)-1\bigr),
```
the residual module packs the remaining $`k-b`$ cycles and $`D`$ packs $`k`$. For example, [Bang-Jensen–Wang–Wang, Theorem 1.2](https://arxiv.org/abs/2610.11517v1) supply $`f(q)\le 2q+\lceil64\sqrt2\,q^{3/4}\sqrt{\log q}\rceil`$ for $`q\ge10^{12}`$, so that additive cost plus one suffices as credit. For a hereditary class already known to meet the exact threshold no additional credit is needed.

### An oriented example in which the credit pays for arbitrary children

Take a bidirected-star quotient or, for an oriented example with long cycles, a directed flower with a shared hub and at least two directed petals. Give its hub $`b`$ vertices and give all other modules at least $`b`$ vertices. Then the maximum quotient pack size and the minimum weighted feedback cost both equal $`b`$: every cycle uses the hub, and one petal can supply all $`b`$ copies. Let $`i`$ be the predecessor of the hub on one petal, so $`g_i=b`$. An entire different petal remains available after deleting $`i`$, so $`\nu_n(T-i)=b`$; reserve all $`b`$ cycles on that other petal and avoid $`H_i`$. Thus the full credit is $`b`$. For any original substitution at minimum out-degree $`2k-1`$, this proves the exact conclusion if $`b\ge k`$, or if $`b<k`$ but pays the additive bound for residual $`q=k-b`$. No assumption on internal modules beyond the original degree threshold is used in this example.

## Multiple pivots at once

Choose a planned number $`\ell`$ of crossing cycles and internal targets $`q_i\ge0`$ with $`\ell+\sum_i q_i\ge k`$. Suppose child $`i`$ with $`q_i>0`$ packs $`q_i`$ cycles whenever the residual minimum out-degree is at least $`d_i`$, in the sense of a known universal bound or a hereditary input class. Write $`\delta_i=\delta^+(H_i)`$. Assign the crossing quota
```math
c_i=
\begin{cases}
n_i,&q_i=0,\\
\min(n_i,\delta_i-d_i),&q_i>0.
\end{cases}
```
For this certificate require $`c_i\ge0`$, and $`d_i\ge1`$ whenever $`q_i>0`$. If every quotient feedback vertex set has cost at least $`\ell`$ under $`c`$, the weighted equality gives $`\ell`$ quotient cycles satisfying those quotas. Lift them disjointly in the original modules. Every active module loses at most $`c_i`$ vertices and retains minimum out-degree at least $`d_i`$; it cannot be empty since $`c_i\le\delta_i-d_i<n_i`$. Obtain the internal cycles and combine them with the lifted cycles. This test controls all selected modules simultaneously through one weighted feedback inequality, and does not stack separately optimal pivot packs.

In particular, an input of smallest $`k`$ and then smallest order failing Bermond–Thomassen cannot decompose across a nontrivial quotient with weighted equality at its actual sizes: apply the basic one-pivot argument; the residual nonempty proper module has smaller order and a packing target at most $`k`$. A quota-wide property is needed for the sharper credits above, not for this minimal-counterexample exclusion.

The min–max theorem, deletion witness, and asymptotic theorem are cited above. The new scope recorded here is simultaneous quota budgeting and exact minimum pivot use inside a maximum quotient pack. The unrestricted conjecture and priority remain unresolved. This is a sufficient transfer, not an unconditional rounding of fractional packs.

A supplementary direct enumeration checked the pivot-avoidance identity on 9,900 pivot choices from 1,024 capacitated directed cacti, including 3,118 pivots that some maximum packing avoids completely. This is not a substitute for the written proof.

## A nonplanar supply of weighted-exact quotients

If every strongly connected component of a quotient becomes acyclic after deleting at most one vertex, the quotient has the weighted min–max equality for all nonnegative integer capacities. Treat components independently, since every directed cycle is wholly within one component and both objectives add. In a component with a single feedback vertex $`h`$, split $`h`$ into a source for its outgoing arcs and a sink for its incoming arcs. A directed cycle is then precisely a source-to-sink path. Give each other vertex its assigned capacity via vertex splitting; give the source a separate gate of capacity $`w(h)`$, and give transit arcs capacities greater than the sum of all vertex weights. Integral max-flow packs the paths, including repeated use under the quotas. Min-cut may cut the hub gate, corresponding to deleting $`h`$, or cut a set of other vertex gates meeting every such path, corresponding to a feedback set avoiding $`h`$. No positive min-cut needs a transit arc, because cutting the hub is cheaper. Thus the two integer values agree. The vertex split for hitting cycles through a special vertex is standard; see for instance [the feedback vertex set reduction](https://doi.org/10.1007/s00236-025-00490-2) and [Search-Space Reduction via Essential Vertices](https://doi.org/10.1137/23M1589347).

The weighted property is also preserved by substituting any acyclic digraphs into a weighted-exact quotient. For an arbitrary nonnegative integer vertex weighting on the substitution, sum it within each child. Every directed cycle crosses modules and can be shortened to one vertex in each child of a simple quotient cycle. Capacitated crossing packs lift by distributing occurrences inside each child according to individual vertex capacities. This gives equality of its packing value with the quotient packing value at the summed weights. A vertex deletion set hits all cycles if and only if the set of children it deletes completely hits all quotient cycles: any quotient cycle with at least one surviving vertex per child lifts, while all cycles crossing children project to closed walks in the surviving quotient and the surviving induced children are acyclic. Thus deleting only part of a child cannot pay for any quotient cycle hit, and the minimum weighted feedback cost also equals the quotient cost at the summed weights. This includes compressing an acyclic feedback module to one vertex; for feedback-set computations through modular decomposition see [Steiner–Wiederrecht](https://arxiv.org/abs/1905.13203).

Consequently substitutions using these quotients may be used in the exact packing transfer and recursive hereditary construction even with nonplanar quotients. For example, start with a transitive tournament on arbitrarily many vertices and add a single new vertex with both an incoming and an outgoing arc to each old vertex. The underlying graph is complete, possibly nonplanar, but deleting the new vertex leaves it acyclic. The weighted conclusion here is not an assertion that weighted exactness survives substitution of arbitrary cyclic children.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8f5fb63f6531490af0c8c37b78db99ee7ffe68d7/research/bermond-thomassen-weighted-quotient-avoidance.md), blob `48f9c40fa71d9af4f55f35ab6f1155f0ce150b69`.
