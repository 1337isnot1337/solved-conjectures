# Independent vertex signs in every realized quintic trace

Consider a connected fragment on $`h`$ vertices with a simple internal graph. Each vertex has five incidences counting its labeled ports, of which there are $`p`$ in total. Fix any boundary trace that extends to a nowhere-zero ternary flow. In the unit-current orientation at every vertex its integer divergence is either $`+3`$ or $`-3`$. There is a single set of at least

```math
              \max\{0,\lceil(h-6p+24)/33\rceil\}                 \tag{VS1}
```

physical vertices on which **every joint choice of these divergence signs extends with the original boundary trace**. The set is allowed to depend on the trace. In particular every nonzero entry of the unsigned boundary-count tensor has at least $`2^q`$ distinct internal sign patterns, where $`q`$ is the displayed lower bound. Fixing compatible traces on edge-disjoint pieces with disjoint interiors allows all these choices in the different pieces simultaneously.

For a simple four-edge-connected quintic graph on $`n`$ vertices that has no three-flow but whose contraction at $`e=uv`$ has one, the orientations of the actual puncture $`G-e`$ have at least $`\max\{0,\lceil(n-6)/33\rceil\}`$ independently prescribable **ordinary** vertex signs. In every one of these orientations the [directed path and two-site repair tests](EXCHANGING-THE-TWO-DEFECTS-THROUGH-A-DIRECTED-IMMERSION.md) must still fail. Thus a single critical edge has exponentially many different ordinary sign patterns available even before searching for a repair.

## Simultaneously free edge directions

Over $`\mathbb F_3`$ take a system $`Ax=b`$ with a nonempty solution set on $`\{1,-1\}^m`$. If its rank is $`r`$, choose independent equations $`L_i(x)=0`$ and write its exact indicator on this cube as

```math
                P(x)=\prod_{i=1}^r(1-L_i(x)^2)
                    =\sum_{S}c_S\prod_{j\in S}x_j .               \tag{VS2}
```

The second expression reduces by $`x_j^2=1`$. Squarefree monomials are a basis of functions on the sign cube, as one sees by evaluating separately at $`x_j=1,-1`$. Choose a nonzero coefficient of maximum degree, with index set $`B`$, and write $`C=E\setminus B`$. After fixing arbitrary signs on $`C`$ the coefficient of the full monomial on $`B`$ is still $`c_B\ne0`$. Consequently all assignments on $`C`$ extend. In fact the signed number of extensions is independent of the assignment:

```math
            \sum_{x_B:\,Ax=b}\prod_{j\in B}x_j=2^{|B|}c_B\ne0
                         \quad\text{in }\mathbb F_3 .              \tag{VS3}
```

This follows by summing the squarefree expansion against the displayed monomial. In particular $`|C|\ge m-2r`$. For every edge set $`J`$, row reduction in the restricted columns makes at most $`\mathop{\mathrm{rank}}A_J`$ of the affine equations depend on coordinates in $`J`$. Formula (VS2) in that equation basis bounds the degree on these variables by twice this rank. The indicator and its reduced coefficients are unchanged. Hence $`|B\cap J|\le2\mathop{\mathrm{rank}}A_J`$ simultaneously for every $`J`$. When $`A`$ is an incidence matrix, Nash-Williams' theorem therefore partitions $`B`$ into two forests of that graph. [Nash-Williams, *Decomposition of Finite Graphs Into Forests*](https://doi.org/10.1112/jlms/s1-39.1.12).

We also use the **physical** incidence matrix $`D`$. Its columns specify the actual oriented endpoints, and its equations $`Dx=\beta`$ are assumed valid on every solution counted by $`P`$. It can differ from $`A`$ when the equations describing the same sign solutions were obtained by contraction. The vector-valued function $`(Dx-\beta)P(x)`$ is identically zero. For each $`f\in C`$ its coefficient on $`B\cup\{f\}`$ gives

```math
           c_B D_f+\sum_{b\in B} c_{B-b+f}D_b=0.                   \tag{VS4}
```

Terms of degree above $`|B|`$ in $`P`$ are zero; multiplying a monomial by an already present sign lowers its degree. In the physical graph (VS4) supplies a path between the ends of $`f`$ using only edges $`b\in B`$ with $`c_{B-b+f}\ne0`$. Otherwise summing the equation over the connected component of one end in that edge set would give $`\pm c_B=0`$. Any edge of this path can switch places with $`f`$, producing another maximum-degree monomial and a new set of independently prescribable edges.

## Turning free edges into free vertex signs

Apply the indicator to the internal edge signs, with the contributions of the fixed ports in the affine right side. The physical rank is $`h-1`$ and there are $`(5h-p)/2`$ variables. Consequently any such $`C`$ has at least $`(h-p)/2+2`$ edges. At any vertex there are at most three free edges. Indeed if there were at least four, at most one unknown incidence would remain after fixing them. The signed sum of at least two free incidences can take any ternary value. Choose that sum, accounting for the fixed ports, to require zero on the one remaining unknown incidence, or to violate the equation if there is none.

Over all maximum-degree monomials $`B`$, maximize the number $`q`$ of edge-disjoint pairs of free edges incident at distinct centers. Let $`K`$ be the set of centers. Each pair can force its center's sign either way: orient both edges outward for $`+3`$, or inward for $`-3`$. At a quintic vertex an outgoing count of at least two rules out the negative sign, and two incoming edges rule out the positive sign. Edge-disjointness permits all these prescriptions at once, even if a leaf of one pair is another center.

The edges of $`C`$ with neither endpoint in $`K`$ form a matching $`M`$. Otherwise two incident edges there could be added to the packing. Write $`s=|M|`$ and $`Z=V\setminus V(M)`$. There are at most $`3q`$ free edges outside $`M`$, since each has an endpoint in $`K`$. For $`f=xy\in M`$ take a simple path of exchangeable edges supplied by (VS4). Internal simplicity of the physical graph implies this path has an internal vertex. None of its internal vertices can be an end of another $`g\in M`$. Indeed, exchange an incident path edge $`b`$ for $`f`$, making $`b`$ free. The old packing survives, since it did not use $`f`$, and $`b,g`$ give a new pair centered at the internal vertex. This contradicts the choice of $`q`$.

Thus each of the $`2s`$ matched vertices has a constrained edge into $`Z`$, and each of the $`|C|-s`$ other free edges uses an additional incidence in $`Z`$. Its total internal degree is at most $`5(h-2s)`$, giving

```math
         s+|C|\le5(h-2s),\qquad
         3q\ge |C|-s\ge(12|C|-5h)/11 .                            \tag{VS5}
```

The lower bound on $`|C|`$ proves (VS1). The counting argument uses internal simplicity to rule out a parallel one-edge exchange path.

The same inequality bounds the actual order of a fragment from a single realized trace. If that trace admits at most $`L`$ distinct internal divergence sign patterns, then

```math
                       h\le 6p-24+33\log_2 L .
```

In particular every realized four-port trace on a nonempty simple quintic fragment admits at least two internal sign patterns. A five-port trace fixes all its internal signs only on the one-vertex fragment. Indeed the order bound for $`L=1`$ gives $`h\le6`$, and the internal edge count $`(5h-5)/2`$ forces odd order and rules out order three by simplicity. At order five the internal graph must be $`K_5`$ with one port per vertex. A balanced five-port trace has four equal directions and one opposite. The sum of the five integer divergences is consequently $`\pm3`$ and the two internal signs have multiplicities three and two. No such pattern is fixed by every permutation of the four equal-direction port owners.

## Every edge of a critical quintic graph

For $`H=G-e`$ form (VS2) on $`Q=G/e`$. Its solution set equals the zero-boundary solution set on the physical graph $`H`$. In fact, any nonzero discrepancy at $`u`$ after unfolding a solution on $`Q`$ would be cancelled at both endpoints by one nonzero value on $`e`$, contrary to the hypothesis on $`G`$. Use incidence rank $`n-2`$ on $`Q`$ and $`m=5n/2-1`$ ordinary edges. Hence $`|C|\ge n/2+3`$. The two forests on $`Q`$ each lift to a forest on $`H`$ with no $`u`$–$`v`$ path. The free graph $`C`$ has no such path either: prescribe a coherent direction along it, extend to a puncture orientation, and reverse the path to restore the edge with nonzero current. Meanwhile the recovery graph $`H[B]`$ is connected and bridgeless. A physical cut with no constrained edge cannot balance all prescriptions, and one with exactly one constrained edge has at least two free crossings because $`H`$ is three-edge-connected. Those free signs could be chosen with sum zero, forcing the constrained current to vanish.

Exclude $`u,v`$ as star centers by adjoining them to $`K`$. They have at most two free incidences each: three independently prescribable signs cannot all point out at a vertex with two incoming and two outgoing edges. Thus $`|C|-s\le3q+4`$. Both physical degree-four vertices are in $`Z`$, giving $`s+|C|\le5(n-2s)-2`$. Together these inequalities give $`33q\ge12|C|-5n-42\ge n-6`$. Fixing any $`j`$ further ordinary edges to values of an actual puncture orientation still gives $`33q\ge n-6-12j`$ by the same proof: delete these variables, retain their physical contributions on the right sides, and lose at most $`j`$ in the edge lower bound. All pivots in (VS4) continue to use only unpinned edges.

For a physical edge $`b\in B`$ directly joining the free components of $`u`$ and $`v`$, there is a further restriction on all other puncture choices. With the signed weights in (VS3), the normalized first moment of $`x_b`$ on the fiber over $`x_C`$ is

```math
                \sum_{f\in C}(c_{B-b+f}/c_B)x_f .                \tag{VS6}
```

Indeed the numerator takes the coefficient on $`B-b`$ after substitution. Its constant term vanishes here since the homogeneous indicator is invariant under simultaneous sign reversal and its maximum degree is even. Orient any simple physical $`u`$–$`v`$ path made up of $`b`$ and free edges. Whenever its free edges point along the path, every completion must orient $`b`$ against the path, since a fully directed path would restore $`e`$. The linear form in (VS6) therefore takes this same fixed, nonzero value for every choice of signs off the path. Its coefficients vanish on those edges. Intersecting over all such paths leaves only the free bridges separating $`u`$ from the first endpoint of $`b`$, or its other endpoint from $`v`$. At least one such bridge has nonzero coefficient and can be exchanged for $`b`$ by (VS4). In particular no edge of $`H`$ can join the bridgeless free blocks containing the two puncture endpoints.

The programmable sites need not contain a proposed repair pair. These results control whole families of genuine puncture orientations and every nonempty fixed-trace tensor entry, while leaving open whether one of their directed immersions restores the puncture.

The [standalone verifier](verify_independent_vertex_signs.py) compares independent orientation enumeration with all top coefficients on $`K_6`$, its six balanced four-port sections, the ten balanced five-port traces on $`K_5`$, and the cubic $`K_4`$ puncture. The last graph tests (VS4) and (VS6) with different physical and contracted incidence matrices. Altogether these controls check 2,255 top monomials, 47,650 signed fibers and 9,125 physical exchange paths.
