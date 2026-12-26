# A synchronized residual cut on both eleven-port shores

On a cyclic eleven-edge cut of a smallest cubic five-flow counterexample with no cyclic cut of size at most nine, choose any common closure by four terminal pairs and a triple that avoids pairing the two ports of a leaf on either shore. Choose any nowhere-zero five-flow on each closure. After independently scaling these flows, their failure to glue forces a directed residual cut of **capacity at most seven**, or **at most six** if the exceptional entries on the triple occupy different positions. The cut splits both ordinary shores. Some block of the common closure contains a positive-discrepancy port with both owners inside and a negative-discrepancy port with both owners outside. The capacities come from the two actual flows. [Existence of the smaller bridgeless closures](UNCROSSING-THE-TWELVE-EDGE-HALL-CUTS.md#closing-both-shores-gives-incompatible-supports-of-at-least-45-types-each). [Limitation of separate cap tests](DISJOINT-SUPPORTS-PASS-EVERY-SMALL-ELEVEN-PORT-CAP.md).

## The integral adjustment problem

Each shore has at most one leaf, so at most two physical pairs must be avoided. There are 17,325 choices of closure, and each forbidden pair rules out 1,260. Subdivide the original cut edges with middle vertices $`m_i`$. Orient both halves from shore $`A`$ towards shore $`B`$, and fix arbitrary orientations on the other edges. Remove both caps and retain their flows on the two shores and half-edges. On each side the four pairs have opposite currents, and the triple is a permutation of $`(t,t,-2t)`$ in these common directions. Normalize $`t=1`$ separately and then choose a further scalar from $`\{1,2\}`$ on each side.

Use the representatives $`1,2,3,4`$ for all currents. Each pair sums to five, and the triple sums to five for either scalar, so both terminal sums are 25. Let $`a_i,b_i`$ be the respective values on the incoming and outgoing half-edges of $`m_i`$. Put $`d_i=a_i-b_i`$ and $`D_+=\sum_i\max(d_i,0)`$. Every cap block has discrepancy sum zero.

At each physical edge carrying $`f`$ put a residual arc of capacity $`4-f`$ along the orientation and one of capacity $`f-1`$ against it. An integral adjustment through these arcs changes $`f`$ by forward minus backward current, keeping the result between one and four. Prescribe residual divergence (outflow minus inflow) zero at ordinary vertices and $`d_i`$ at $`m_i`$. This cancels the initial divergence $`b_i-a_i`$ at the middle vertex and preserves the original integer divergence, a multiple of five, at each ordinary vertex. A feasible adjustment gives a nowhere-zero flow modulo five after suppressing the middle vertices. Conversely every gluing with these same ordinary integer divergences gives such an adjustment by taking edgewise differences.

For terminal indices $`S`$ define $`\lambda_A(S)`$ as the minimum outgoing residual capacity on the $`A`$ side over all ordinary vertex sets together with precisely the middle vertices indexed by $`S`$. Define $`\lambda_B(S)`$ using the same global orientations. A gluing with the prescribed divergences exists exactly when

```math
       d(S)\le \lambda_A(S)+\lambda_B(S)\qquad\text{for every }S,
       \qquad d(S)=\sum_{i\in S}d_i .
```

Indeed, add a source with arcs of capacity $`d_i`$ into the positive middle vertices and arcs of capacity $`-d_i`$ from the negative ones to a sink. For an ordinary residual cut with middle set $`S`$ and outgoing capacity $`C`$, the resulting source–sink cut has capacity $`D_+-d(S)+C`$. At fixed $`S`$ the two ordinary vertex sets can be minimized independently. Integer max flow decides feasibility in polynomial time. On failure, vertices reachable from the source in a maximum flow's residual graph give a cut with $`C<d(S)`$.

## The sharp discrepancy bound for four pairs and a triple

In the order $`(1,1),(1,2),(2,1),(2,2)`$ of the two chosen scalars, write the four candidate values of $`D_+`$ as a vector. Each pair contributes the absolute difference on its first port, since the other port has the opposite discrepancy. If that port initially carries $`x,y`$ after triple normalization, the contribution at scales $`i,j`$ is $`|[ix]_5-[jy]_5|`$, where brackets select the positive representative. The sixteen choices $`1\le x,y\le4`$ give eight distinct vectors:

```math
 \begin{gathered}
 (0,1,1,0),\quad(0,2,2,0),\quad(2,0,1,1),\quad(2,1,0,1),
 \\ (1,3,0,2),\quad(1,0,3,2),\quad(1,1,1,3),\quad(3,2,2,1).
 \end{gathered}
```

The triple contributes half the sum of the three absolute differences. Its vector is $`(0,2,2,0)`$ for coincident exceptional positions and $`(2,1,1,1)`$ for distinct positions. The following exhaustive calculation includes repeated pair vectors and returns the largest possible minimum over the four scalings. It uses only the standard Python library.

```python
from itertools import combinations_with_replacement, product

scales = list(product((1, 2), repeat=2))
pairs = {tuple(abs((i*x) % 5 - (j*y) % 5) for i, j in scales)
         for x, y in product(range(1, 5), repeat=2)}
for triple, expected in [((0, 2, 2, 0), 8), ((2, 1, 1, 1), 7)]:
    worst = max(
        min(sum(column) for column in zip(triple, *four))
        for four in combinations_with_replacement(sorted(pairs), 4)
    )
    assert worst == expected
```

For coincident positions, normalized first-port pairs $`(3,2),(3,2),(4,1),(4,1)`$ give the vector $`(8,8,8,8)`$. For distinct positions, $`(3,3),(3,2),(3,2),(4,1)`$ give $`(7,7,7,8)`$. These witness sharpness for arbitrary traces accepted by this cap. Select scales minimizing $`D_+`$. On failure the cut has integer capacity at most $`d(S)-1\le D_+-1`$, proving the claimed bounds of seven and six.

## The two ordinary cuts separate the same ports

Fix the ordinary vertices on the inside of any violated cut. Optimize the deficit $`d(S)-C`$ over the middle vertices. If both owners of a port are inside, placing its middle inside gives contribution $`d_i`$ whereas placing it outside gives $`d_i-3`$. If both owners are outside, the two contributions are $`-3`$ and zero, respectively. If only the $`A`$ owner is inside, either placement gives $`a_i-4`$. If only the $`B`$ owner is inside, either gives $`1-b_i`$. These computations use only the two incident half-edges. Align the middles with their owners whenever both owners agree. For a port with owners on opposite sides choose the middle inside exactly when $`d_i<0`$. The new deficit is still positive, and the new cut still has capacity at most $`D_+-1`$.

Since $`C\ge0`$, some cap block now contributes positively to $`d(S)`$. It contains a positive-discrepancy port inside and, by its zero total, a negative-discrepancy port outside. Neither can have owners on opposite sides by the choice just made. Both ordinary owners of the first port are inside, and both ordinary owners of the second are outside. This gives the synchronized split even if a shore has a leaf. The bound concerns directed residual capacity for the chosen flows. An ordinary edge can cross at zero residual cost, so the number of physical crossing edges remains uncontrolled.
