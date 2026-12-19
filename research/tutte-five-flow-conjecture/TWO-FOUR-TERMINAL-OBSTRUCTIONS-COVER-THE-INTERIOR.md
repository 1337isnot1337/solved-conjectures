# Two four-terminal obstructions cover the interior of a smallest counterexample

Let $`G`$ be a smallest simple bridgeless cubic counterexample to the five-flow conjecture, let $`n=|V(G)|`$, and fix any edge $`uv`$. Remove $`u,v`$ to give the interior $`H`$. Label the two spokes at $`u`$ by 1, 2 and the two at $`v`$ by 3, 4. Take currents directed from the removed vertices towards the interior. Test the two tuples over $`\mathbb F_5`$
```math
         b^{(1)}=(1,2,-1,-2),\qquad b^{(2)}=(1,2,-2,-1).              \tag{FT1}
```
Both extend through the same exterior current on $`uv`$. For each tuple choose any inclusion-minimal set $`S_j`$ of interior edges on which simultaneous nonvanishing is impossible subject to this boundary. All other internal edges may carry zero. Such sets exist because a nowhere-zero interior would extend to $`G`$. Contract the connected components of the untested edges to form $`K_j`$, retaining each tested edge with its physical label. Then
```math
 S_1\cup S_2=E(H),\qquad
 \max_j |E(K_j)|\ge (3n-10)/4,\qquad
 \max_j |V(K_j)|\ge (3n+2)/8 .                                     \tag{FT2}
```
Each graph has four distinct vertices of nonzero prescribed divergence. It is simple, two-vertex-connected and has girth at least five. Every induced subgraph on $`k\ge2`$ vertices has at most $`2k-3`$ edges. If $`p`$ is the cyclic edge connectivity of $`G`$, every cyclic cut of either $`K_j`$ has width at least $`p-2`$.

A uniform upper bound $`b`$ on the edge counts of these four-terminal obstructions would give $`n\le (4b+10)/3`$ at every original cyclic connectivity. Checking the remaining finite orders would decide the conjecture under that bound. The size bound and the possibility of substantial contraction remain open.

## Why two boundary tests suffice

Let $`F(b)`$ count the nowhere-zero currents on an interior graph with four distinct designated vertices, for nonzero boundary entries of total zero. This graph can also be $`H-e`$ for an interior edge $`e`$. The exterior edge accepts exactly the tuples with $`b_1+b_2\ne0`$. Let $`P_1`$ be the partition $`13|24`$ and $`P_2`$ the partition $`14|23`$. Write $`I_j(b)=1`$ if both pairs of $`P_j`$ sum to zero, and zero otherwise.

Apply inclusion–exclusion to edges forced to zero. Each remaining spanning subgraph contributes five to the power of its cycle rank if every component has boundary sum zero, and zero otherwise, before its inclusion–exclusion sign. A component with one or three marked vertices has nonzero sum. If all four marks lie in one component, the contribution is independent of $`b`$. If they split into two pairs, the zero-sum test is exactly the indicator of that partition. The partition $`12|34`$ is excluded by the exterior condition. Thus for integers $`C_0,C_1,C_2`$ independent of $`b`$,
```math
             F(b)=C_0+C_1 I_1(b)+C_2 I_2(b).                        \tag{FT3}
```
The tuples in (FT1) realize the two singleton indicator combinations. The tuples $`(1,1,1,2)`$ and $`(1,1,-1,-1)`$ realize neither and both, respectively. The sum of the counts at neither and both equals the sum at the two singleton combinations. By nonnegativity, positivity at **any** admissible tuple implies positivity at one of (FT1). [Full four-port response of the original interior](GRAPHIC-PATH-FACE.md). [Physical single-edge deletion witnesses](FULL-FOUR-PORT-RESPONSE.md).

For every $`e\in E(H)`$, cubic minimality gives a flow on $`G`$ whose only zero is $`e`$. Indeed $`G-e`$ is bridgeless and suppressing the degree-two ends gives a smaller simple bridgeless cubic graph, by the known girth bound. Its lift supplies some positive count on $`H-e`$ at an exterior-admissible tuple. Apply (FT3) on $`H-e`$ and put zero back on $`e`$. For one of (FT1) this gives the prescribed boundary with the only zero on $`e`$. Every minimal blocked set for that tuple contains $`e`$. There are $`(3n-10)/2`$ interior edges, proving the covering equality and the edge bound in (FT2).

## The four distinct demands and the cuts of each core

The four port owners in $`H`$ are distinct by the girth of $`G`$. The interior is connected since separate components would each need at least three spokes. One side of a bridge would have at most two spokes, giving a cut of width at most three in $`G`$. Every such cut isolates a single vertex, by cubic degree and cyclic connectivity at least six. The opposite shore contains $`u,v`$. A singleton on the interior side would have two spokes, which is impossible. Thus $`H`$ is bridgeless. Every zero-sum demand is feasible with zeros allowed, by routing on a spanning tree.

Assignments on $`K_j`$ with the aggregated divergences are exactly the restrictions of shore currents extending the fixed boundary. Minimality gives a current whose only zero on the quotient is any one specified edge. The spanning-tree lifting proof and single-zero witnesses give the simplicity, two-vertex-connectivity, girth and induced-edge bound. In particular $`|V(K_j)|\ge(|E(K_j)|+3)/2`$, yielding (FT2). Bridgelessness follows directly because each tested edge originally has an alternative path in $`H`$, which still connects its endpoints after the contractions. [Contraction, sparsity and lifting](PRESERVING-THE-MINIMUM-CYCLIC-CUTS-OF-NEAR-FIVE-CORES.md#a-contraction-test-for-a-finite-set-of-cores).

If at most three nonzero divergences remained, there would be a nowhere-zero solution. Indeed with $`s=n-2`$ one has $`2(|E(K_j)|-|V(K_j)|)\le s-4`$. For zero demands use the quotient itself. For two opposite demands add their joining edge. For three add a vertex and three spokes. Each closure has a cubic expansion on at most $`s<n`$ vertices, or is already a flowable cycle, and hence admits a nowhere-zero five-flow. Scale the added edge in the two-demand case. For three, every nonzero balanced triple on the three specified vertices has the same number of realizations by the component test. The cubic expansion argument including parallel edges is given in the linked contraction proof. Hence all four marks survive on distinct vertices of $`K_j`$.

For any cyclic cut of $`K_j`$, pull back a side containing at most two marked vertices through its connected contracted components. A simple cycle in the quotient lifts to a cycle by joining its two incidences inside each component on that cycle. Both shores in $`G`$ therefore contain cycles. Its crossing edges consist of the tested cut edges and at most two spokes, proving the $`p-2`$ bound.

With just one exterior vertex, every balanced nonzero triple on its three spokes has identical component tests. Every single-edge deletion in that interior therefore realizes every normalized triple. Each minimal blocked set would be the entire interior, so the three-spoke construction cannot contract any edges.

## Closing the four terminals gives two edges of forced equal magnitude

For $`K_j`$ add two edges joining the pairs of $`P_j`$. This closure is bridgeless and has cubic expansion of order at most $`s=n-2`$, since adding two edges increases twice edges minus vertices by four. Consequently it admits a nowhere-zero five-flow. In **every** such flow the currents on the two added edges have the same magnitude in $`\mathbb F_5`$, where the two nonzero magnitude classes are $`\{\pm1\}`$ and $`\{\pm2\}`$.

Indeed the currents on the four marks after removal of the added edges consist of opposite pairs. If the two added edges have different magnitudes, the induced four-tuple has exactly the one zero-sum pair partition $`P_j`$. All tuples with this one partition have the same realization count by inclusion–exclusion on the quotient. In particular (FT1) for this $`j`$ would be realized, contradicting the choice of $`K_j`$.

In every nowhere-zero $`\mathbb F_2^2`$-flow on the closure, the two added edges must likewise have the same value. Otherwise their two distinct nonzero values give a basis of $`\mathbb F_2^2`$. Orient Euler circuits in the even subgraphs specified by the two coordinates and add their signed currents modulo five with weights one and two. Every edge then carries one of $`\pm1,\pm2,\pm1\pm2`$, all nonzero modulo five. The added edges have different magnitudes, a contradiction. This also applies to flows descending from a cubic expansion.
