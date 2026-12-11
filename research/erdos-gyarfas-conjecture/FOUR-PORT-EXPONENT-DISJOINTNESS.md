# Erdős–Gyárfás conjecture: exponent disjointness across the unmarked bridge

**Status:** partial constraint, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). This is a path-spectrum consequence of the [four-port bridge structure](UNMARKED-BRIDGE-PORTS.md) inside the spanning tie, not an exclusion of that bridge.

Use the two shores $`X,Y`$ of a nonsingleton bridge of the unmarked graph. On both shores label the bridge endpoint 0 and the endpoints of the three markers 1,2,3. The four ports of $`X`$ have the same color, whereas in $`Y`$ port 0 has the opposite color from the others. The original $`F`$ has no simple cycle of length in $`\mathcal D=\{4,8,\ldots\}`$.

For every port pair $`ij`$, let $`A_{ij}`$ be the set of integers $`a\ge2`$ for which $`X`$ contains a simple $`i`$–$`j`$ path of length $`2^a-2`$. Define $`B_{ij}`$ from $`Y`$ using length $`2^b-2`$ if both labels are nonzero, and $`2^b-1`$ if one label is 0. Then:

- $`A_{ij}`$ is nonempty for every pair.
- $`B_{0k}`$ is nonempty **exactly when** $`0,k`$ are nonadjacent in $`Y`$.
- $`B_{ij}`$ is nonempty for nonzero $`i,j`$ whenever 0 is nonadjacent in $`Y`$ to the remaining nonzero port $`k`$. In particular at least one such marker pair has nonempty $`B_{ij}`$.
- For every pair $`ij`$, $`A_{ij}\cap B_{ij}=\varnothing`$. This is a simultaneous same-exponent obstruction even in the pairs where both sets must be nonempty.

## Forced paths in individual shores

Each auxiliary graph obtained from one shore by adding at most one vertex and doubling at a lone possible degree-two vertex is strictly smaller than the original order $`2h-1`$: each shore has order at most $`h-3-3=h-6`$, since the other has at least three vertices and $`U`$ has order $`h-3`$. Thus the one-defect construction of [Ducoffe–Dumitru](https://arxiv.org/html/2609.28594v1) forces a simple dyadic cycle already in each stated auxiliary graph.

For $`X`$, connect the chosen pair $`ij`$ with a fresh two-edge path and join the other pair by a new edge. All ports have degree at least three after repair; only the fresh vertex has degree two. Any cycle using just the added edge is odd because all four ports have the same color. Any cycle using both repairs is odd too: the old arcs have even lengths, and the two repairs contribute three. An unmodified cycle is impossible. Thus the dyadic cycle uses just the two-edge path, and lifting gives length $`2^a-2`$ for $`ij`$.

On $`Y`$, if $`0,k`$ are nonadjacent, add the missing edge across $`0,k`$ and the edge across the other, same-color pair. Use of just the latter edge gives an odd cycle. Use of both is also odd: exactly one of the original connecting arcs is an opposite-color path and two added edges contribute zero parity. Hence the required dyadic cycle uses only the edge across $`0,k`$, giving length $`2^b-1`$. If they are adjacent in $`Y`$, a path of that length (at least three) would close into a forbidden dyadic cycle using their existing edge; hence $`B_{0k}`$ is empty.

For $`i,j`$ both nonzero, let $`k`$ be the other nonzero port. If $`0,k`$ are nonadjacent, identify them and add a fresh two-edge path joining $`i,j`$. Opposite colors mean the identification has no common-neighbor loss and the merged vertex has degree four; only the fresh vertex has degree two. Using just the active identification gives an odd path in the old graph. Using both is odd because the original disjoint arcs have one odd and one even length, and the fresh path adds two. Therefore the dyadic cycle uses just the fresh path, yielding the asserted length $`2^b-2`$. The existence of at least one nonneighbor follows since port 0 has degree two in this shore and there are three other ports.

## Exact obstruction and its limit

A simple path for pair $`ij`$ on each side lifts to a simple cycle by joining the endpoints through their original connectors. These add four edges for a marker-marker pair (two length-two paths) and three for a bridge-marker pair (one bridge and one length-two path). For the exact lengths defining $`A_{ij}`$ and $`B_{ij}`$, the resulting cycle has length $`2^a+2^b`$ in both cases. This is a power of two exactly when $`a=b`$. The required nonempty sets therefore cannot share an exponent; the repair proofs do not control the exponent of a witness, and distinct exponents give no contradiction. The outstanding step is to force an exponent collision or a different dyadic composition.

Credit: the comparison framework is Ducoffe–Dumitru's, and the repair/lifting tests build on the preceding repository notes. Searches for exponent-disjointness and four-port cut spectra did not verify an identical statement. No priority claim.
