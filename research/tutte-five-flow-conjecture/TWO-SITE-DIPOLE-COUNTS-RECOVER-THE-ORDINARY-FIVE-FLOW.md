# Recovering the ordinary five-flow count from two prescribed sources

Fix any vertex $`u`$ of a connected loopless cubic graph $`G`$. A sum over second vertices recovers the exact number $`F`$ of nowhere-zero five-flows. It uses only physical nonzero edge assignments conserving away from the two named vertices. Two positive semidefinite matrices record the corresponding identities simultaneously for all pairs.

In a hypothetical smallest counterexample, every three-edge path supports a dipole with **all three outward currents equal to one at its first vertex and all three equal to minus one at its last**. The same exterior assignment works for all six ways of matching their arms. Two bonds separate the entire closed neighborhoods of these vertices and meet only at the middle edge. Both widths are one modulo five. Every tree shore of the first bond has at least nine vertices, so either it is a cyclic bond or its width is at least eleven.

## Two characters of the repeated current

All currents are in $`\mathbb F_5`$. At an ordinary cubic vertex the outward triple is a permutation of $`(a,a,-2a)`$ for a unique nonzero $`a`$. At a reciprocal vertex $`R`$ use $`(a,a,2a)`$. At a coherent vertex $`C`$ use $`(a,a,a)`$. For distinct $`u,v`$, write $`N_{IJ}(u,v)`$ for the count with types $`I,J`$ there and ordinary vertices everywhere else. Take all nonzero choices of $`a`$ and count each edge assignment once. The two terminal divergences must be nonzero and opposite.

For an ordinary flow $`f`$ let $`a_u(f)`$ be its repeated current at $`u`$. Use the character $`\chi(2)=i`$ of the four nonzero residues. Then $`N_{RC}=N_{CR}`$, and for every distinct pair

```math
 X_{uv}=3N_{RC}-N_{RR}
   =\sum_f \mathrm{Re}\,\chi(a_u(f)/a_v(f)),
```

```math
 Y_{uv}=N_{RC}-N_{RR}+6N_{CC}
   =\sum_f \chi^2(a_u(f)/a_v(f)).
\tag{1}
```

Give both matrices diagonal $`F`$. The first is a real Gram matrix on the two real coordinates of each phase, summed over ordinary flows. The second is a Gram matrix on the real sign $`\chi^2`$. Both are positive semidefinite. In each ordinary flow the number of repeated values $`2`$ equals the number $`-2`$. Indeed, with signed representatives $`\pm1,\pm2`$ the integer divergence is respectively $`5,-5`$ there and zero at the other vertices. Doubling the flow gives the same equality for the repeated values $`1,-1`$. Hence the complex phases sum to zero, and $`X\mathbf1=0`$. At **every** chosen vertex,

```math
 F=\sum_{v\ne u}\bigl(N_{RR}(u,v)-3N_{RC}(u,v)\bigr).
 \tag{2}
```

Thus for any fixed $`u`$, an ordinary five-flow exists exactly when some $`v`$ satisfies $`N_{RR}(u,v)>3N_{RC}(u,v)`$. When $`F=0`$, the stronger pointwise equalities are $`N_{RR}=3N_{RC}=9N_{CC}`$ at every pair.

On a physical edge $`uv`$ this simplifies further. Two adjacent ordinary vertices cannot have the same repeated value: the possible outgoing values $`a,-2a`$ at one end are disjoint from their negatives at the other. Thus the contribution to $`2X+Y`$ is minus one from every ordinary row. Also $`N_{RC}=0`$ there: with coherent outgoing value $`a`$, the opposite divergence forces the reciprocal star to be $`(3a,3a,a)`$, which cannot take the required edge value $`-a`$. Consequently **every individual edge** satisfies

```math
 F=3N_{RR}(u,v)-6N_{CC}(u,v).
 \tag{4}
```

In particular each edge of any five-flowable cubic graph supports at least $`F/3`$ otherwise ordinary rows with its two ends reciprocal. By the [edge repair bijection](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md#moving-nearby-defects-back-to-ordinary-vertices), at least a third of all ordinary flows give that particular edge the same role at its two ends.

## Exact six-port interpolation

Open the two stars, leaving six labeled outward currents as seen at the removed vertices. A former edge between them becomes an isolated wire imposing opposite terminal values. The exterior extension count on conserved words is a linear combination of the indicators that all blocks of a partition sum to zero. To see this, expand the internal nonzero restrictions by inclusion–exclusion and sum all unrestricted currents by conservation on each component. Singletons vanish. The remaining partitions have sizes $`6,4+2,3+3,2+2+2`$, with respectively $`1,15,10,15`$ possibilities.

Write $`P(x,y)`$ for the extension count averaged independently over permutations of each triple. Set $`o_j=P((1,1,-2),(j,j,-2j))`$. Normalize the divergence at the first star to one and negate the second star so it also has sum one. The four possible unordered triples are

| Type | Triple | Number of opposite pairs |
| --- | --- | --- |
| $`A`$ | $`(1,1,4)`$ | 2 |
| $`B`$ | $`(1,2,3)`$ | 1 |
| $`C`$ | $`(2,2,2)`$ | 0 |
| $`R`$ | $`(3,4,4)`$ | 0 |

Put $`p_{ij}=P(i,-j)`$ for these rows. Testing each of the 41 partition indicators gives $`o_2=o_3`$, $`p_{RC}=p_{CR}`$, and

```math
 p_{RC}-p_{RR} =o_1-o_4,
```

```math
 p_{RC}-3p_{RR}+2p_{CC}=3(o_1-o_2-o_3+o_4).
\tag{3}
```

For reproducibility, each partition test for triples $`x,y`$ counts the pairs of their six permutations for which every block sum is zero, and divides by 36. This includes repeated entries with their permutation multiplicities. The number of ordinary flows with relative repeated value $`j`$ is $`36o_j`$, using scalar multiplication and the three locations of each exceptional arm. Likewise $`N_{RR}=36p_{RR}`$, $`N_{RC}=12p_{RC}`$ and $`N_{CC}=4p_{CC}`$. Equations (3) now give (1).

More generally, if $`F=0`$, the whole two-site averaged density is affine in the number of opposite pairs at either star with the other fixed. For an explicit check, the coefficients expressing $`p_{Rj}-p_{Cj}`$ and $`p_{Aj}-2p_{Bj}+p_{Cj}`$ as linear forms on $`(o_1,o_2,o_4)`$ are

| $`j`$ | $`p_{Rj}-p_{Cj}`$ | $`p_{Aj}-2p_{Bj}+p_{Cj}`$ |
| --- | --- | --- |
| $`A`$ | $`(-1,1,0)`$ | $`(1,-2,1)`$ |
| $`B`$ | $`(1,-1,0)`$ | $`(-1,2,-1)`$ |
| $`C`$ | $`(0,3,-3)`$ | $`(3,-6,3)`$ |
| $`R`$ | $`(-1,0,1)`$ | $`(0,0,0)`$ |

Interchanging the two vertices gives the other coordinate. In particular, if $`F=N_{RR}(u,v)=0`$, **every** physical nonzero dipole between these vertices has an opposite pair of currents at one of its terminals. The nonnegative average is zero on all four combinations of $`C,R`$, so every ordered term there vanishes.


## Two separating bonds in one coherent dipole

Suppose $`F=0`$ and there is a coherent dipole with sources $`s,t`$. Scale its three outward currents at $`s`$ to one. The three at $`t`$ are minus one. Read each directed edge value as its representative $`z\in\{1,2,3,4\}`$ in that direction. Assign capacity $`4-z`$ to increasing the current in that direction, so the opposite capacity is $`z-1`$. An integral routing from $`s`$ to $`t`$ changes each residue within its nonzero interval. Two routed units would make the source divergence $`3+2=0`$ modulo five and restore an ordinary flow. Hence some separating cut has outward capacity at most one. Its outward residues are all $`-1`$ except for at most one $`-2`$.

At double scale the source divergence is one. Routing a single unit from $`s`$ to $`t`$ to *decrease* its outward currents would restore an ordinary flow. The decreasing capacities are $`[2z]_5-1`$, where the brackets give the representative in $`\{1,2,3,4\}`$. Thus a second source cut has zero such capacity. All its outward residues in the original dipole are $`-2`$. In either case we may take a bond. Discard all components of the source side other than the one containing $`s`$, then absorb all components of the other side except the one containing $`t`$. No outward arc is added. Each bond contains the whole closed neighborhood of $`s`$ on its source side and that of $`t`$ on its other side, by the terminal currents and the capacity bounds. Their boundaries intersect in at most one edge, since their other magnitudes differ.

Now in a simple cubic graph take an induced path $`s,u,v,t`$ whose middle edge $`e=uv`$ has a private five-flow, meaning a circulation whose only zero is $`e`$. Let $`H_e`$ suppress the degree-two sites after deleting $`e`$. Under $`F=0`$ the [six-port path count](AN-EXACT-DOUBLE-ENDPOINT-ROOT-AT-EVERY-MINIMUM-FIVE-FLOW-OBSTRUCTION.md#prescribing-the-two-reciprocal-sites) gives $`4N_{RR}(s,t)=F_{H_e}(5)`$. Equations (1) therefore give exactly

```math
 \frac{F_{H_e}(5)}{144}
```

exterior assignments with the *specified* three unit currents at $`s`$ and three minus-unit currents at $`t`$. This number is positive for every three-edge path of a smallest counterexample. Matching the two triples of ends by any bijection preserves those currents. In each such dipole both separating bonds cross $`e`$ from $`u`$ to $`v`$, so it is their unique common edge and carries $`-2`$. Summing outward currents on either source shore gives three modulo five, hence both widths are one modulo five.

Suppose a shore of the first bond is a tree. By interchanging the source and sink and negating the row, take this to be the source shore. Its three branches at $`s`$ are nonempty. A branch on $`k`$ sites has $`k+1`$ external cut edges, and their total outward current is one because the branch receives one from $`s`$. Thus $`k\equiv3\pmod5`$ on the two branches missing the exceptional boundary edge, and $`k\equiv2\pmod5`$ on the branch meeting it. The tree has at least $`1+3+3+2=9`$ sites and width at least eleven. This adds a forest-size constraint to the [two-bond conclusion from matching twists](UNTWISTING-A-MATCHING-EDGE-AT-THE-HALF-TURN.md). It still permits large cuts.

The [standalone verifier](verify_two_site_dipole_correlations.py) checks the two tables on every partition, then compares (1) and (2) to independent spanning-tree enumeration on the tetrahedron, triangular prism, Petersen graph and two subdivided tetrahedra joined by a bridge. The last graph has zero ordinary count and exercises both cut constraints on 36 normalized coherent rows.
