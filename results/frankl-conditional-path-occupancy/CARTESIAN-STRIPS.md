# Frankl's conjecture: Cartesian strips with arbitrary bipartite cross-sections

**Scope.** A structural sufficient condition in the graph formulation of Frankl's union-closed sets conjecture. The [Lean theorem for repeated interfaces](FORMALIZATION.md) includes the Cartesian case by taking the diagonal relation. No independent mathematical review or priority claim. The unrestricted conjecture remains open.

The [interface theorem](LAYER-INTERFACES.md) extends this result to non-Cartesian repeating interfaces and gives an effective margin.

## Theorem

Fix any finite bipartite graph $`H`$ with an edge, and $`z>0`$. There are a label $`x\in V(H)`$, an integer $`m\ge1`$, and a constant $`\eta>0`$, all depending only on $`H,z`$, with the following property. Suppose a finite simple graph $`G`$ contains an induced copy of $`P_n\square H`$; the outside may attach arbitrarily to columns $`1`$ and $`n`$, with no other attachments. Weight each maximal independent set by $`z`$ to the power of its number of selected strip vertices, times any nonnegative weight on the outside trace and two end-column subsets. Assume positive total weight. For $`k-3\ge m`$ and $`n-1-k\ge m`$, the occupancy of $`(k,x)`$ is at most $`1/2-\eta`$, even in every feasible fixed outside and end-column trace. In fact, for every fixed edge $`xy`$ of $`H`$ one of its labels can be chosen in this way.

Taking two adjacent deep columns supplies the fixed edge $`(k,x)(k+1,x)`$, with both vertices rare. For $`z=1`$ and bipartite $`G`$ this gives the Frankl witnesses in the two bipartition classes, or the corresponding abundant elements for the two neighborhood-generated union-closed families. The assertion is not restricted to balanced or vertex-transitive $`H`$, or to bounded maximum degree or width of the ambient host. The weighted limit itself exists uniformly for every finite cross-section $`H`$, even if it is not bipartite.

## The transfer matrix

Put $`V=V(H)`$. A maximal independent set of $`G`$ is an independent dominating set. Represent a column by an independent subset of $`H`$. Consecutive subsets $`A,B`$ must be disjoint for independence on matching edges. The subset of the middle column not yet dominated from itself and its predecessor is
```math
U(A,B)=V\setminus\bigl(A\cup B\cup N_H(B)\bigr).
```
Thus three consecutive sets $`A,B,C`$ are locally valid precisely when $`A\cap B=B\cap C=\varnothing`$ and $`U(A,B)\subseteq C`$. This last condition is symmetric in $`A,C`$: it says $`A\cup C`$ covers $`V\setminus(B\cup N_H(B))`$.

Let $`\mathcal Q`$ consist of disjoint independent ordered pairs $`(A,B)`$ for which both $`U(A,B)`$ and $`U(B,A)`$ are independent. This is necessary for any pair of internal columns: their respective debts must fit in the next and previous independent column sets. Put a directed arrow $`(A,B)\to(B,C)`$ between states if $`U(A,B)\subseteq C`$, and give it weight $`z^{|C|}`$. Let $`T`$ have these weights, with zero for all other entries.

### Five-step bridge between every two states

Here $`H`$ need not be bipartite. Given $`(A,B),(Y,Z)\in\mathcal Q`$, choose:
- $`C`$ maximal independent in $`H-B`$ containing $`U(A,B)`$;
- $`X`$ maximal independent in $`H-Y`$ containing $`U(Z,Y)`$;
- $`W`$ maximal independent in $`H-(C\cup X)`$.

All choices exist because the initial required subsets in the first two graphs are independent; any independent set in a finite graph extends to a maximal one. The seven-column word
```math
A,\ B,\ C,\ W,\ X,\ Y,\ Z
```
has disjoint consecutive sets. The middle column $`B`$ is dominated by $`A,B,C`$, and $`Y`$ by $`X,Y,Z`$, by the two debt containments. Since $`C`$ is maximal independent in $`H-B`$, column $`C`$ is already dominated by $`B,C`$. Similarly $`X`$ is already dominated by $`X,Y`$. The definition of $`W`$ ensures domination of $`W`$'s full column by $`C,W,X`$. Therefore every pair other than the initial and final pair has its two debts covered by the corresponding independent neighbors in the word, so it belongs to $`\mathcal Q`$. The word gives five arrows from the chosen initial to the chosen final state. $`\mathcal Q`$ is nonempty, for example taking two complementary independent classes for a bipartite cross-section, or a maximal independent $`B`$ and a maximal independent $`A`$ of $`H-B`$ in general. Thus $`T^5`$ is entrywise positive.

## Uniform conditioned limit

Fix a feasible outside trace and the selections in columns $`1,2,3,n-2,n-1,n`$. Then $`s=(A_2,A_3)`$ and $`t=(A_{n-2},A_{n-1})`$ belong to $`\mathcal Q`$. Every exterior requirement and every independence or domination condition not represented by the internal walk is determined by those fixed data: in particular column 2 sees only columns 1, 2, 3, column $`n-1`$ only columns $`n-2,n-1,n`$, and the exterior sees only the ends. All remaining requirements are exactly the local middle-column requirements in the walk from $`s`$ to $`t`$; those middle columns are $`3,\ldots,n-2`$. Therefore the walk count has no missing endpoint constraints. The product of transition weights counts the selections in columns $`4,\ldots,n-1`$; the other column weights are constant on the fiber.

Let $`E_x`$ be diagonal with value 1 at states whose second column contains $`x`$ and 0 elsewhere. For $`a=k-3`$ and $`b=n-1-k`$, the exact occupancy is
```math
\frac{(T^a E_x T^b)_{s,t}}{(T^{a+b})_{s,t}}.
```
Let $`\lambda>0`$ be the Perron root, and let $`u,v`$ be positive right and left Perron vectors normalized by $`vu=1`$. Since $`T^5>0`$, Perron–Frobenius gives $`\lambda^{-d}T^d\to uv`$. Each denominator is positive for all sufficiently large $`a+b`$, and the ratio converges to $`p_x=vE_xu`$ as both $`a,b\to\infty`$. The convergence is uniform over the finite set of state pairs. Averaging over the extra boundary columns leaves the same error bound. Any fixed weighting on exterior and end-column traces only changes mixture weights, so it too preserves the error bound. This also proves the claimed weighted occupancy limit in general $`H`$.

## Rarity from one empty-column state

For bipartite $`H`$ with sides $`L,R`$, state $`(L,\varnothing)`$ is in $`\mathcal Q`$. Indeed $`U(L,\varnothing)=R`$ and $`U(\varnothing,L)\subseteq R`$, both independent. Thus the distribution on states with probabilities $`\pi_j=v_j u_j`$ has an empty second column with some positive probability $`\delta`$. For an edge $`xy`$, no independent second column contains both. The occupancy limits therefore satisfy
```math
p_x+p_y\le 1-\delta.
```
Choose the endpoint label with limit at most $`(1-\delta)/2`$. By uniform convergence there is $`m`$ for which its error is at most $`\delta/4`$ whenever both margins are at least $`m`$. Take $`\eta=\delta/4`$. The adjacent witnesses lie in consecutive columns along that same label; no equality of occupancy across different labels is needed.

## Exact scope and sources

- [Bruhn, Charbit, Schaudt and Telle, The graph formulation of the union-closed sets conjecture](https://arxiv.org/html/1212.4175) proves the equivalence and gives known cases. Their degree-two existence criterion is separate. For example use $`H=K_{r,s}`$ with $`r,s\ge3`$ and attach each end vertex by one edge to its own $`K_{4,4}`$, aligning bipartitions. The graph then has minimum degree greater than three. It also contains a $`K_{3,3}`$ and has an induced 6-cycle in two neighboring strip columns: pick the same two left labels in both columns and a different right label in each. Therefore the known subcubic, series-parallel, and chordal bipartite results do not imply this example directly.
- [Nived J M, A Study On The Graph Formulation Of Union Closed Sets Conjecture](https://dmtcs.episciences.org/en/articles/14730/download) gives a graph decomposition theorem with 2-layered separators, rather than the arbitrary end conditions here.
- [Euler, Oleksik and Skupień, Counting maximal distance-independent sets in grid graphs](https://pldml.icm.edu.pl/articles/30146434.pdf) and [Maximal independent sets in grid graphs](https://doi.org/10.1111/itor.12291) develop transfer methods for grid enumeration. The use of transfer matrices is not a novelty claim. The proved scope here is the explicit five-transition bridge for arbitrary cross-sections, the resulting uniform arbitrary-host conditional limit, and its rare-edge consequence for all bipartite cross-sections.
- Searches of the graph formulation, Cartesian products, ladders, and grid enumeration found no matching conditional theorem in the checked sources; this is not a priority guarantee.
