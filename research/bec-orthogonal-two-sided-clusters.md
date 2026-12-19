# BEC partial via orthogonal row and column permutations

**Status:** Structural partial of Bollobás–Eldridge–Catlin. Direct written audit only. No independent review, Lean certification, or priority claim.

## Theorem

Let $L,s\ge 2$. Suppose red is partitioned into $s$ pieces of size $L$, and blue into $L$ pieces of size $s$. Write $a,r$ for the maximum internal and external red degrees relative to its partition, and $b,d$ for the analogous blue bounds. If
```math
ad+rb+rd\le Ls/64,
```
then the graphs pack, with exactly one vertex of each red piece landing in each blue piece. Neither the interface shapes nor the two quotients are restricted. The bounds are on degrees, not on the number of interfaces, and the piece sizes are prescribed.

In particular, take $L=s+2$, actual maximum degrees at most $s$, and $r,d\le s/160$. Then the criterion holds: the left side is at most $(2/160+1/160^2)s^2$, which is less than $s^2/64$. The degree-product gate is met with equality when both actual maxima are $s$, since $(s+1)^2=Ls+1$. This covers simultaneous linear external degrees on both sides with arbitrary interfaces, without a reserve, a frugality hypothesis, or a preliminary red coloring.

## Packing as two independent placements

Make an $s$-row, $L$-column grid. The red vertices of piece $i$ fill row $i$ in uniformly random order. The blue vertices of piece $j$ fill column $j$ in uniformly random order. All row and column permutations are independent. Map the red vertex in each cell to the blue vertex in that same cell.

A collision specifies a red edge, a blue edge, and their endpoint matching. Its four prescriptions put both endpoints of each edge in the prescribed shared cells. The row indices are those of the red pieces and the column indices those of the blue pieces. Omit incompatible specifications. In particular, an edge internal to a red piece cannot collide with an edge internal to a blue piece: the two endpoints would demand the same cell.

A compatible event prescribes two red and two blue assignments. On either side they have probability equal to the reciprocal of the square of the piece size if they are in distinct pieces, and the reciprocal of the product of the piece size and one less if they are in the same piece. A compatible event repeats at most one piece across its two sides. Its probability is therefore at most $2/(L^2s^2)$, even when one piece size is two.

## The four types of endpoint load

An assignment has two endpoints in its own permutation: a vertex and a cell. Treat a red cell endpoint and a blue cell endpoint as distinct. For collision counts involving a fixed endpoint, orient the collision so that the matched pair using the endpoint is first. This does not duplicate any event, since distinct vertices and distinct cells are used on each side.

For a fixed red vertex, split its neighbor choice into at most $a$ internal and at most $r$ external choices. After an internal choice only an external blue edge can be used; there are at most $Ls d$ oriented choices. After an external choice there are at most $Ls(b+d)$ blue choices. Thus the number of events is at most $Ls(ad+rb+rd)$.

For a fixed red cell in row $i$ and column $j$, there are $L$ choices of the red vertex in piece $i$. Split its neighbor choice as before. The first blue endpoint is in piece $j$, so there are at most $sd$ oriented external blue edges and at most $sb$ internal ones. Multiplication gives the same upper bound. Requiring the second pair to match its cell can only reduce these counts.

For a fixed blue vertex, split its neighbor choice into at most $b$ internal and at most $d$ external choices. The oriented red edge choices are at most $Ls r$ in the first case and $Ls(a+r)$ in the second. For a fixed blue cell, choose one of $s$ blue vertices in its column and apply the same split. The first red endpoint lies in the prescribed row piece, giving at most $Lr$ external and $La$ internal red choices. Both counts give the same upper bound as above.

## Local lemma

Join events sharing an endpoint in any one permutation. This is a lopsided dependency graph. Here is the direct product-space argument in the style of [Lu–Székely, Theorem 1](https://people.math.sc.edu/lu/papers/randinj.pdf). To condition on the prescriptions of an event, force the pairs in each factor one at a time: swap the image at the prescribed source with the current preimage of the prescribed target, that is, swap the images of those two sources. This never touches a previously forced pair. Each forcing step sends the uniform distribution with the previous pairs fixed to the uniform distribution with the new pair fixed, by the constant number of preimages (one for each still-free source before the step). A nonneighbor event already true cannot be destroyed: its prescribed sources and targets in each factor are disjoint from all the forced sources and targets there. A step could touch one of its sources only as the preimage of a forced target, which cannot occur while that event is true. Thus the coupled probability of avoiding a set of nonneighbors, conditional on the given event, is at most the unconditional probability of avoiding them. Equivalently, the required negative-dependency inequality holds whenever the avoidance probability is positive.

Put $x_E=2\Pr(E)$. Each fixed endpoint contributes at most $4(ad+rb+rd)/(Ls)$ to the sum of the $x_E$. An event has eight endpoints, so the sum of its neighbors' weights is at most $32(ad+rb+rd)/(Ls)\le1/2$. Consequently the product of $1-x_{E'}$ over its neighbors is at least $1/2$, by the elementary product lower bound by one minus the sum. The asymmetric lopsided local lemma applies, and a placement avoids every collision.

## Audit and relation to earlier work

The degree count includes collisions with both edges external; omitting that case would drop the $rd$ term incorrectly. The repeated-factor correction is needed only for an internal edge, and both sides cannot need it at once. Unlike the [previous strong-frugality proof](https://github.com/1337isnot1337/solved-conjectures/blob/c51626896fada511c5d01845b87a21a9b4fe9284/research/bec-strong-frugal-red-pieces.md), the two placements are selected jointly, so the logarithmic loss from a worst-case frugality parameter is absent. The tradeoff is that the red pieces must all have exactly $L$ vertices. The theorem does not show that a general BEC instance has partitions of the requisite sizes and external degrees.

The bounded check of primary sources included [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1), [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1), [Bollobás–Eldridge](https://doi.org/10.1016/0095-8956(78)90030-8), and the [earlier search and Kun announcement qualification](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044). This is an exact-threshold structured result with both actual degrees potentially unbounded; a bounded actual degree or an asymptotic bound with degree-product slack is a different hypothesis. The argument uses the classical canonical-permutation local lemma, and no priority is asserted.

## Extension: unequal pieces and capacitated diagrams

Let the red and blue partitions of $n$ vertices have minimum sizes $p,q\ge2$ and maximum sizes $A,B$, respectively. Use the same internal and external degree bounds $a,r,b,d$ as above. Take a nonnegative integer matrix with the red piece sizes as row sums and blue piece sizes as column sums. Suppose every entry is at most $M\ge1$, and every entry greater than one joins pieces of which at least one induces an independent graph. The following condition suffices:
```math
64M^2\max\{n,AB\}(ad+rb+rd)\le p^2q^2.
```
The packing takes exactly the prescribed number of vertices from each red piece to each blue piece.

Replace each matrix entry by that many distinct labelled cells shared by its row and column. Each row and each column has the correct number of cells for its own permutation. As before, identify the red and blue vertices in each cell. A collision between edges both internal would need two cells in the same entry and both pieces to contain an edge; the hypothesis excludes this. Other collisions prescribe at most two positions per permutation, with at most one repeated factor, and have probability at most $2/(p^2q^2)$.

Every fixed red or blue vertex belongs to at most $n(ad+rb+rd)$ compatible choices of oriented edge pairs, by the same degree counts as in the simple diagram. Each pair specifies the two matrix entries but may admit up to $M^2$ labelled cell choices. For a fixed red cell, choose at most $A$ red vertices in its row and count the blue oriented edges starting in the prescribed column, now with at most $B$ starting vertices. This gives at most $AB(ad+rb+rd)$ edge-pair choices, with at most $M$ choices for the second labelled cell. The blue-cell count is symmetric. Thus each permutation endpoint has collision weight at most $`4M^2\max\{n,AB\}(ad+rb+rd)/(p^2q^2)`$ for $x_E=2\Pr(E)$. The coupling and eight-endpoint local-lemma check are identical. In particular no control of the number or shape of interfaces between pieces is needed.

For a simple diagram, the usual [Gale–Ryser criterion](https://doi.org/10.4153/CJM-1957-044-3) determines whether the sizes can occur as the row and column sums of a zero–one matrix. A convenient sufficient condition is $AB\le n$: if the $k$ largest red sizes are summed, their sum is at most $kA$ and at most $n$. For $k\le B$, each blue size $t$ contributes $\min(k,t)\ge kt/B$, so the total on the blue side is at least $kn/B\ge kA$. For $k\ge B$ it is exactly $n$. This verifies every Gale–Ryser inequality, without divisibility or a prescribed number of pieces.

For example let $s\ge20$ and $n=s(s+2)$. On **both** sides let all piece sizes lie between $0.9s$ and $s$ and the actual maximum degrees be at most $s$. Either side may use unequal sizes and a different number of pieces. If $r,d\le s/256$, then $AB\le s^2\le n$, so $M=1$ is available. Also $p^2q^2\ge 0.9^4s^4$, and the condition follows from
```math
64(1.1)\left(\frac{2}{256}+\frac{1}{256^2}\right)<0.9^4.
```
This includes the exact BEC threshold when both maximum degrees are attained. The previous rectangular statement required red pieces of size $s+2$ and blue pieces of size $s$, and did not yield this case.

**Audit boundary.** The fixed-cell count includes only one free labelled-cell choice; using the common $M^2$ bound maintains one condition for all four endpoint types. The independence requirement on multiply occupied entries cannot simply be ignored in this argument: otherwise collisions with both edges internal add an $ab$ term. The diagram criterion is a sufficient certificate for the specified packing, not a way to infer the required low-external-degree graph partitions from the BEC hypothesis.
