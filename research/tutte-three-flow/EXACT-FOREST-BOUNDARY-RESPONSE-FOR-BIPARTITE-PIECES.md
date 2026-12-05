# Exact forest boundary responses for highly connected bipartite pieces

Let $`H`$ be a connected simple bipartite graph with $`p\ge2`$ labelled ports. Every vertex has degree five counting its ports. A prescription directs each port and its total outward divergence must vanish modulo three. Internal edges must be directed so every vertex has outdegree one or four. A cyclic bond is a cut of internal edges whose two shores induce connected subgraphs containing cycles. Multiple ports may have the same owner and opposite directions.

Put

```math
 L=4p+16,\qquad n_0=pL,\qquad C=15n_0+4p,\qquad N=45(n_0+p+L).
```

**If $`|V(H)|\ge N`$ and $`H`$ has no cyclic bond of width at most $`C`$, its entire boundary response is determined by an induced forest on at most $`n_0`$ vertices.** The forest is chosen once for all prescriptions. A modulo-three balanced prescription extends precisely when it extends at the vertices of that forest, with the edges from the forest into the rest temporarily free. Thus a large piece with a failure invisible on this forest has an actual bounded-width cyclic bond. The criterion applies to signed interfaces of the [three full-rank triangle configurations](FINITE-INTERFACES-IN-ALL-THREE-TRIANGLE-PATTERNS.md).

## Integer quotas and forest cuts

Write $`A,B`$ for the bipartition. Call an edge selected when it points from $`A`$ to $`B`$, an $`A`$ port selected when pointing out and a $`B`$ port selected when pointing in. At $`v`$ let $`s_v,t_v`$ be its selected and unselected port counts and $`p_v=s_v+t_v`$. Its number of selected incidences must be $`1+3x_v`$ for $`x_v\in\{0,1\}`$. The internal quota and its scaled deviation from one fifth of the internal degree are

```math
 q_v=1+3x_v-s_v,\qquad w_v=5q_v-(5-p_v)=15x_v+p_v-5s_v.
```

Equal internal quota sums on the two sides are equivalent to equal sums of $`w_v`$ by equality of internal degree sums. The quota sums agree modulo three for any modes: twice their difference plus the outward port sum is congruent to $`2(|A|-|B|)-(\sum_Ap_v-\sum_B p_v)=-3(|A|-|B|)`$, by the quintic degree sum.

For fixed modes with equal sums and $`0\le q_v\le5-p_v`$, let $`e_+(X),e_-(X)`$ count internal edges from $`A\cap X`$ to $`B\setminus X`$ and from $`B\cap X`$ to $`A\setminus X`$, respectively. Set

```math
 g_A(X)=\sum_{A\cap X}q_v-\sum_{B\cap X}q_v-e_+(X).
```

A subgraph of internal degrees $`q_v`$ exists exactly when every deficit $`g_A(X)\le0`$, by integral maximum flow with source arcs to $`A`$, unit internal arcs from $`A`$ to $`B`$ and arcs from $`B`$ to the sink. Interchanging the classes gives $`g_B(X)=g_A(V(H)\setminus X)`$. A failure has a bond witness: take a connected violating component by additivity. If its complement is disconnected, take a violating component there in the opposite convention. Its complement is connected since every other complementary component meets the original connected set. Degree counting gives

```math
 5g_A(X)=\sum_{A\cap X}w_v-\sum_{B\cap X}w_v-4e_+(X)-e_-(X).
```

If $`H[X]`$ is a tree, substitute $`|X|-1`$ for its internal edge count. This yields

```math
 g_A(X)=-1+\sum_{A\cap X}\bigl(t_v-3(1-x_v)\bigr)
             +\sum_{B\cap X}\bigl(s_v-3x_v\bigr).
```

The formula for $`g_B`$ interchanges the classes with the same $`s_v,t_v`$. Deleting a leaf without ports from a tree cannot decrease either deficit.

## Constructing the forest and balancing the quotas

Every cycle has length greater than $`n_0+L`$. Indeed, a cycle of length $`j\le n_0+L`$ has width at most $`3j\le C`$. If the induced complement were a forest, its width would be at least $`3(|V(H)|-j)-p`$ by the degree sum and the forest edge bound, contradicting $`|V(H)|\ge N`$. Any cut with cycles on both sides contains a cyclic bond of no greater width: retain a cyclic component on one side, then a cyclic component on the complementary side, adding the other components back to their connected neighbor. This would contradict the hypothesis.

Start with all distinct port owners. While two existing components are at internal graph distance at most $`L`$, join a closest pair by a shortest path. Each join adds at most $`L-1`$ vertices and reduces the number of components. The final set has at most $`n_0`$ vertices. Its induced graph $`K`$ is a forest by the girth bound; throughout, take the induced subgraph on the accumulated vertices. Distinct final components have distance greater than $`L`$. A path with distinct endpoints in the same component and interior disjoint from $`K`$, using an edge outside $`K`$, forms a cycle together with the path in that component; its length exceeds $`L`$ too.

Take a locally feasible orientation on $`K`$ including a choice of its free boundary directions. Copy its modes there and put $`x_v=0`$ initially everywhere else. Local feasibility gives valid individual quotas. The initial sum of $`|w_v|`$ is at most $`15n_0+4p=C`$, since $`|p_v-5s_v|\le4p_v`$. The difference of the two class sums of $`w_v`$ is divisible by fifteen. In the deficient class turn on enough additional modes to balance the sums, at most $`C/15\le n_0+p`$. Use vertices outside $`K`$ pairwise at internal distance at least four. Each bipartition class has size at least $`(|V(H)|-p/5)/2`$ by the degree sum, and each chosen vertex excludes at most $`1+5\cdot4=21`$ vertices of its own class within distance less than four. The size bound ensures the greedy choices exist even after excluding all of $`K`$. These new vertices have no ports so their quota four is admissible.

The balancing increments increase the sum of absolute values by at most its initial size. Since the final class sums are equal, the total positive part of the signed list $`(w_v:v\in A),(-w_v:v\in B)`$ is at most $`C`$, and the opposite signed list obeys the same bound. The scaled deficit identity therefore bounds the internal width of any violating bond by $`C-5`$. Since no such cyclic bond exists, the connected shore on at least one side is a tree. In its corresponding convention it has positive deficit.

## Why a tree cannot obstruct the extension

A tree without ports has negative deficit by the tree identity. Otherwise prune all leaves without ports until all remaining leaves are port owners. Positivity persists. If the remaining tree lies in $`K`$, the chosen local orientation makes its deficit nonpositive: every selected internal edge counted on one side is counted on the other or crosses to an available exterior incidence. This argument also applies to the reversed convention and allows edges leaving $`K`$ to use their local directions alone.

If the pruned tree extends outside $`K`$, some path between two of its leaves has an excursion with distinct endpoints in $`K`$ and interior outside it. The construction shows that the excursion has length greater than $`L`$. Among $`L`$ consecutive internal vertices there are $`L/2`$ vertices of either bipartition class. At most $`L/4`$ of the $`L`$ vertices were given new switches, by their pairwise separation. In each convention at least $`L/4`$ vertices thus contribute minus three in the tree deficit formula. The total of all positive port terms there is at most $`p`$, and every other term except the port terms is nonpositive. As $`3L/4>p`$, this contradicts positivity. Thus integral maximum flow realizes the modes, gives the full orientation and proves equality of supports. In particular the forest test can be run for each boundary tuple by working from leaves to roots, retaining the two possible signs of each parent edge.

## At most half as many constrained vertices as ports

In the forest test, a vertex with at most three constrained incidences can be removed. Here a constrained incidence is a labelled port or an edge to a vertex still present. The other incidences are free: for any prescribed signs on the constrained incidences, fix all but two free signs arbitrarily. The two remaining nonzero elements of the ternary field, chosen independently, can realize any required sum. Remove the vertex and make its formerly constrained internal edges free at the retained neighbors. Reversing the elimination order recovers an orientation for every assignment accepted by the reduced test. Any labelled ports deleted in this step remain in the overall balance test.

Every surviving vertex has at least four constrained incidences. If there are $`v>0`$ survivors in $`c`$ forest components, their incidences number at most $`p+2(v-c)`$. Consequently $`v\le\lfloor(p-2c)/2\rfloor`$. If every owner has at most two labelled ports, every leaf or isolated vertex can be removed until the forest is empty. In this case **every balanced signed prescription extends**, including opposite signs on ports with the same owner.

## Smaller cutoffs for monochromatic owners

Suppose vertices with ports own at most three each and the prescription is monochromatic at each owner. Then the threshold can be reduced to $`|V(H)|\ge3p`$ and the absence of cyclic bonds of width at most $`6p-5`$. Under these hypotheses **every balanced prescription of this kind extends**, including arbitrary signs on distinct owners.

Choose mode one at owners of selected ports and zero elsewhere. Its $`w_v`$ is $`15-4p_v`$ at an owner of selected ports and $`p_v`$ at an owner of unselected ports; both are nonnegative. Reversing all prescribed signs interchanges these two choices. Summed over both choices at a given owner these weights give $`15-3p_v\le12p_v`$. Thus, in one of the two choices, the total over all owners is at most $`6p`$. Use that choice and reverse the final orientation if needed. Balance the two class sums by at most $`2p/5`$ switches at vertices without ports in the deficient class. Each class has at least $`(|V(H)|-p/5)/2-p\ge2p/5`$ vertices without ports. The common final class sum is at most $`6p`$ and all weights are nonnegative, so any violating bond has width at most $`6p-5`$.

Every parenthesized term in either tree deficit formula is nonpositive: an owner of selected ports has mode one and at most three such ports, while an owner of unselected ports has mode zero and at most three. Other vertices have no ports. Thus a violating bond must be cyclic, proving the stated cutoff.

## Consequence for the nine-port reduction

In the [finite-interface decomposition](FINITE-INTERFACES-IN-ALL-THREE-TRIANGLE-PATTERNS.md), each exceptional piece has at most 68 ports. A remaining plane begins with width $`10-5j_W-3k_W+2(s_W+a_W)\le10+2\cdot29=68`$, and assigning its columns only decreases the width. The zero group has width at most eighteen, the point groups have width at most $`5+2\cdot9=23`$, and the unmarked exceptions have width at most ten. Apply the result to connected components, retaining their actual labelled boundary incidences separately; their widths sum to the piece width. A closed component of a quintic bipartite graph has a perfect matching and orients immediately. A single-port component has empty ternary support by the divergence sum.

For each remaining component of width $`p`$ there are now three possibilities: a graph on fewer than $`N`$ vertices whose boundary response can be tested directly, a forest on at most $`p(4p+16)`$ vertices giving its exact response after the balance test, or a cyclic bond of internal width at most $`15p(4p+16)+4p`$. Such an internal bond lifts to a cut with cycles on both sides in the physical graph by placing the remaining exterior vertices on either side; the width increases by at most $`p`$. This supplies an exact bounded response in the first two cases. The reduction does not bound how successive cyclic splittings in the third case change the interface sizes.
