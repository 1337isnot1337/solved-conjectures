# All private punctures of a cubic five-flow bisection

Let $`G`$ be a finite connected loopless cubic multigraph. A private flow at $`e`$ is a modulo-five circulation whose only zero is $`e`$. Fix a bisection, written as signs $`\sigma_v=\pm1`$ with sum zero. If this bisection fails the five-flow cut test by one token, a single directed graph on at most $`2|A|+2`$ vertices answers the following question for **every** subset of a prescribed set $`A`$ of physical edges. Does allowing just those edges to vanish give an actual modular flow with this bisection? Shortest paths minimize the cost of the vanishing edges. At one allowed zero, the whole answer is the physical edge set between two canonical disjoint shores. In a graph without a five-flow these edges form induced paths, and deleting any proper subset of them leaves the graph connected.

## Counting zero edges with a signed current

Read all edge values in fixed reference directions. Represent the nonzero residues modulo five by the unique odd integers in $`\{-3,-1,1,3\}`$. Allow a zero residue to be represented by $`-5`$ or $`5`$. Every modular circulation has such a lift with divergence $`5\sigma_v`$ at every vertex for some bisection. At an unpunctured vertex the outward sum is an odd multiple of five of absolute value at most nine. At a vertex incident with one zero edge the two other representatives cancel. A vertex cannot have just two zero edges. Orient the zero subgraph so the in- and outdegrees differ by at most one at every vertex: pair odd-degree vertices in each component, add the corresponding artificial edges, orient an Euler tour and remove the artificial edges. Give each zero edge current five in this orientation. This handles both the degree-one and degree-three vertices of the zero subgraph. Conversely every such lift reduces to an actual modular circulation with exactly its magnitude-five edges zero. When there is exactly one zero it can be signed either way. [The unpunctured bisection and the three-copy Hall test](CHOOSING-THE-REMAINING-FIVE-FLOW-SIGNS.md). [Balanced valuations and the circular flow number](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v28i1p49).

Assign nonnegative integer costs $`a_e`$ to vanishing edges, and write $`m(\sigma)`$ for the least total cost among these lifts with the specified bisection, or infinity if there is no lift. For an oriented shore put $`D(X)=5\sum_{v\in X}\sigma_v-3|\delta X|`$. Then

```math
 m(\sigma)=\sup_{X_1\supseteq\cdots\supseteq X_j}
 \left[\frac12\sum_{i=1}^{j}D(X_i)
       -\sum_{e\in E(G)}(c_e-a_e)_+\right],
 \qquad c_e=|\{i:e\in\delta X_i\}|.                        \tag{ZP1}
```

The list may be empty and may repeat shores. Minimizing over all bisections gives the actual minimum weighted number of zeros over all modulo-five circulations. Four-flow resistance uses an analogous minimum number of zeros for the four-flow problem. [Flow resistance to resistance ratios in cubic graphs](https://doi.org/10.1016/j.dam.2023.09.026).

In the half-scaled current $`y_e/2`$, the free interval is $`[-3/2,3/2]`$ with an extra unit of capacity costing $`a_e`$ in each direction. Translating by $`3/2`$ in the reference orientation makes the free interval $`[0,3]`$ and the translated vertex demands are integers by cubic parity. The extra units are ordinary unit-capacity arcs, one in each direction. Integral min-cost flow therefore gives an odd optimal current $`y_e`$, and an optimum may discard any cancellation between free and paid arcs. A vertex price difference $`p`$ contributes $`3|p|/2+(|p|-a_e)_+`$ to the support function after deducting the costs. For a feasible optimal integral flow, shortest-path potentials in its residual network give optimal integer vertex prices because the costs are integral and there is no negative directed cycle. Translate the minimum price to zero and take the successive positive superlevel sets as $`X_i`$. Their signed sums add to the priced demand, and $`c_e=|p|`$. Conversely every nested list gives these integer prices. If the full capacity-five box is infeasible, repeating a shore with $`5\sigma(X)>5|\delta X|`$ sends the displayed expression to infinity. These arguments prove (ZP1), including disconnected positive-level sets.

## One missing token, arbitrarily many allowed zero edges

Suppose $`\max_X D(X)=2`$. This holds whenever the specified bisection has no unpunctured lift but arises by signing the single zero of a private flow. Indeed relaxing one capacity from three to five bounds every deficit by two, and $`D(X)`$ is even by cubic parity. With a designated set $`A'`$ of allowed zero edges, feasibility at this bisection is exactly

```math
           D(X)\le 2|A'\cap\delta X| \quad\text{for all }X.           \tag{ZP2}
```

These are the signed transshipment cut inequalities. Integrality after the same parity translation gives an actual modular flow. In particular $`A'`$ must hit every maximizing cut and this condition suffices.

Make the translated ordinary-capacity network above, without its extra arcs. Attach a supersource to vertices of positive translated supply and a supersink to vertices of negative supply with the corresponding capacities. One unit of supply remains unsent by a maximum flow, since its maximum cut deficit is $`\max D/2=1`$. Let $`R_0`$ be its directed residual network, including the source and sink arcs. For a prescribed candidate family $`A`$, retain its physical endpoints, the supersource and supersink. Put a zero-cost directed arc for every ordered pair of these vertices joined by a directed path in $`R_0`$. Each allowed edge of $`A'`$ adds a labeled arc in each direction costing $`a_e`$. Then

```math
 \min\{\text{cost of zeros}:\text{zero set}\subseteq A',
              \ \text{bisection }\sigma\}
       =\mathrm{dist}(s,t) .                                    \tag{ZP3}
```

A path of finite length expands to a residual walk. Erase closed subwalks and augment one unit. In the other direction, a feasible integral solution with its zero edges paid differs from the original maximum flow by one augmenting path and directed cycles in the residual network with the permitted arcs added. The cycles have nonnegative cost. This proves the formula and exact reachability simultaneously for every subset, without an ordering or a bound on its size. The graph has at most $`2|A|+2`$ vertices and quadratically many arcs. Every inclusion-minimal accepted set is realized as the **exact** zero set, since an unused permission could be removed. A solution can be recovered on the original network. The graph of reachabilities is an auxiliary directed graph. [Single-unit reachability for a fixed integer circulation section](TERMINAL-REACHABILITY-AT-ZERO-FIVE-FLOW-SLACK.md).

## All compatible private edges in the physical graph

Let $`L`$ be the intersection of all shores maximizing $`D`$, and let $`R`$ be the complement of their union. Both extreme shores are attained, since $`D`$ is supermodular. They are nonempty because the empty and full shores have deficit zero. In the supersource formulation $`L`$ is the physical part reachable from the source in the residual network, and $`R`$ is the physical part from which the sink is reachable. Then the exact set of edges admitting a private flow at this bisection is

```math
                         E_* = E(L,R).                                 \tag{ZP4}
```

Indeed a single added residual arc gives an augmenting path exactly when it goes from a source-reachable endpoint to a sink-reaching endpoint. Equivalently it must cross every maximum cut. Every boundary vertex inside a maximum shore has positive sign and at most two boundary incidences. At a vertex with $`c\ge1`$ such incidences, removal changes its deficit by $`-5\sigma_v-9+6c`$, which would be positive for a negative vertex or for $`c=3`$. Addition gives the reversed signs and the same degree bound on the other side. Thus every eligible edge points from a positive vertex in $`L`$ to a negative vertex in $`R`$. [Picard and Queyranne on residual reachability and the lattice of minimum cuts](https://doi.org/10.1007/BFb0120902).

Put $`b=|E_*|`$ and suppose $`b>0`$. At every eligible $`e`$ pick an actual private flow obtained by (ZP4). On any one fixed maximum shore, the cut bound is tight after relaxing $`e`$. Thus every other boundary edge carries current three outward, and $`e`$ carries five outward before reduction. Orient the eligible edges from $`L`$ to $`R`$. The matrix of the chosen physical modular flows restricted to those edges is exactly $`3(\mathbf 1\mathbf 1^{\mathsf T}-I_b)`$ over $`\mathbb F_5`$. Its rank is $`b`$ unless $`b\equiv1\pmod5`$, when its only left nullvectors are constant. In particular,

```math
 b\le |E(G)|-|V(G)|+2=|V(G)|/2+2.                                  \tag{ZP5}
```

Deleting any proper subset of $`E_*`$ leaves $`G`$ connected. Otherwise a nonempty cut supported in that subset gives a nonconstant left nullvector by the signed cut equation. Deleting the entire set also leaves $`G`$ connected unless it is a bond and $`b\equiv1\pmod5`$. Indeed if there were more than two components after deletion there would be a nonempty proper subcut.

Suppose finally that $`G`$ has **no unrestricted five-flow**. In any maximum shore's whole boundary graph, an eligible edge belongs to no cycle. Otherwise its private witness has only values $`\pm3`$ on the other edges of this cycle when read in cyclic order. Adding a constant cycle circulation modulo five outside $`\{0,3,-3\}`$ fills its zero. More generally a cycle with an eligible edge, all of whose edges except at most one are eligible, also fills that private zero: the one other edge excludes at most one further nonzero residue. Together with the degree bound this proves that each nonempty component on $`E_*`$ is an induced path in the physical graph, including the exclusion of parallel chords. Every edge of a smallest cubic counterexample has a private witness. Its two signs at zero give two bisections to which these conclusions apply. An absolute bound on the number or size of such bisection classes in that graph remains open.

## How a long minimal repair crosses the original graph

In the one-token section suppose there is one eligible edge $`e_0=uv`$, with $`u\in L`$, $`v\in R`$. Let $`A`$ be **any** inclusion-minimal set of permitted zeros giving a flow at this bisection, and put $`k=|A|`$. There are $`k`$ strictly nested physical shores, each defining a bond of deficit two containing every eligible edge. Each of the $`k`$ bonds meets $`A`$ in its own distinct single edge.

Take a simple augmenting path in the old residual network with all labels in $`A`$ available. In its traversal order the paid-capacity arcs use all the labels $`e_1,\ldots,e_k`$ exactly once by minimality and simplicity, regardless of their costs. After adding just the first $`j`$ labels, $`0\le j<k`$, let $`X_j`$ be the physical part reachable from the source. This is an original maximizing shore since the sink remains unreachable and no old residual arc leaves the reachable set. Both ends of earlier labels are reachable. The next label leaves the set, and neither end of any later label is reachable: otherwise its path suffix, using this label if necessary, would bypass $`e_{j+1}`$. Hence $`\delta X_j\cap A=\{e_{j+1}\}`$.

Take the component of $`G[X_j]`$ containing $`u`$, then fill all complementary components except the one containing $`v`$. The first operation retains deficit two. Indeed the other components do not split $`e_0`$, so they have nonpositive deficit. Deficits add over components, and two is the global maximum. For the second operation apply the same reasoning with reversed signs on the complement. Both operations preserve inclusion as $`j`$ increases and only discard cut edges. Each resulting maximum cut must hit $`A`$ by (ZP2), so its one label survives. Both shores are now connected, and distinct labels make consecutive inclusions strict.

In a smallest cubic counterexample, let $`K_W`$ bound the number of original shore orders at width at most $`W`$. At least $`k-K_W`$ of these nested bonds have width greater than $`W`$, for **every** $`W`$. If all deficient bonds for this bisection have width at most $`W`$, then $`k\le K_W`$. More strongly, there are at most $`B_W`$ such bonds since they all separate $`u,v`$. Their union, of at most $`WB_W`$ physical edges, suffices for the full permitted-zero relation on arbitrarily many candidates. To see sufficiency, if a cut violates (ZP2), its modified deficit is positive and adds over its connected components. Take a positive component, then a positive reversed component of its complement and use the complement of the latter. This gives a bond still violating (ZP2). Since the unmodified deficit is at most two, this bond has deficit two and avoids all permitted edges. Thus hitting the listed bonds is equivalent to acceptance. [Explicit bounds on shore orders and separating bonds](CONTRACTION-MINORS-FOR-ALL-SMALL-TERMINAL-BONDS.md).

One way to certify the required width does not require agreement of edge orientations. Suppose a matching $`M`$ of size $`t`$ is inclusion-minimal with a circular $`r`$-flow on its contraction for some $`r<5`$, in the sense that every one-edge restoration has circular value at least five. Let $`\eta=5/r-1`$. Orient the ordinary edges by that flow, scale it by $`5/r`$, and subtract its central assignment, $`5/2`$ on ordinary arcs and the balancing multiple of five on each marked edge. After multiplying by $`-2`$, this is a signed current with divergence $`5\tau`$ on the unmatched vertices and zero on the others. Its absolute edge bounds are $`3-2\eta`$ on ordinary edges and $`2-8\eta`$ on the marks by (UM3). Complete the unmatched signs by choosing any opposite signs at each matched pair, adding a current of magnitude five on each matching edge. Write the resulting bisection as $`\sigma^0`$. If $`\sigma`$ differs by at most $`h`$ exchanges of a positive with a negative vertex, then for every physical shore,

```math
 D_{\sigma}(X)\le-2\eta|\delta X|
                 +(4-6\eta)|M\cap\delta X|+10h .                       \tag{ZP6}
```

The last term bounds the change in the signed demand of a shore. Thus in a one-token section with a private puncture as above, one can take $`W=\lfloor((4-6\eta)t+10h-2)/(2\eta)\rfloor`$, increasing it to three if necessary. This gives a physical bound independent of the number of candidate punctures and the number of simultaneous steps. The strict witness, its margin and its distance in vertex signs are hypotheses of this last bound. The nested-bond conclusion uses none of them. [Central assignments and the uniform bound UM3](THE-UNMATCHED-VERTICES-BOUND-A-MINIMAL-MATCHING-CONTRACTION.md).

The [standalone verifier](verify_private_bisection_paths.py) enumerates physical modular circulations and the sign choices of all zero edges, then compares their costs to the residual shortest paths. On the cube take the origin and its three neighbors as the positive shore. Its six crossing edges form a cycle and are all private at this bisection. Give the five unpunctured crossing edges outward current three and the selected crossing edge five. The three interior spokes on each side then have magnitudes $`3,1,1`$, yielding the lift. This attains equality in (ZP5) in a graph with an unrestricted five-flow.


A chain gives arbitrarily large minimal permission sets in this same one-token setting on simple bridgeless cubic graphs. Replace one cube crossing by a chain of $`m\ge1`$ copies of $`K_4-01`$, taking vertices $`0,1`$ as the input and output ports. Orient the $`m+1`$ joining edges from the positive cap toward the negative cap. In each cell the signs on $`0,1,2,3`$ are $`-,+,+,-`$. With through-current three or five, respectively, the ordinary currents on $`02,03,12,13,23`$, read from lower to higher vertex, can be $`(-3,1,-1,3,1)`$ or $`(-3,3,-3,3,-1)`$. The corresponding divergences including the ports are $`(-5,5,5,-5)`$ in both cases.

An unstretched cube crossing still works as a private puncture by using through-current three. If only joining edges may vanish, their currents must all equal one another since each cell has signed sum zero. The four positive cube vertices require twenty units across their six incidences, and the five unstretched crossings can carry at most fifteen. Thus **every one** of the $`m+1`$ joining edges must vanish, and through-current five realizes exactly those zeros. The positive cap together with each successive prefix of cells exhibits the nested width-six bonds directly. Each cell is bridgeless and the chain replaces a nonbridge, so every joining edge belongs to a cycle. Two joining edges isolate a cyclic cell. This realizes unbounded depth at fixed physical width when the smallest-counterexample hypothesis is dropped.
