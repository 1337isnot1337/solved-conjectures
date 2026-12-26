# Two paired connectors and two direct wires restore a five-flow

A smallest cubic counterexample cannot have two connected cyclic banks joined by two paired connectors and two direct wires. Each connector consists of adjacent cubic sites, with one contact from each bank at each site. The six contacts of either bank then form a minimum cyclic cut. The theorem also applies to any two six-port banks that have positive flow counts on all cubic forest closures of their ports.

This excludes the remaining distance-four geometry for rows with the same prescribed set of defects. Combined with the reduction by majority cuts and the four-parallel restoration, it gives magnitude distance at least five between distinct attainable magnitude assignments for a fixed defect set in a smallest counterexample. [Majority-cut structure](HOW-MANY-SITES-CAN-EXCEPTIONAL-MAJORITY-CUTS-REQUIRE.md). [Four-parallel restoration](TWO-BANKS-AND-FOUR-PARALLEL-CONNECTORS-RESTORE-A-FIVE-FLOW.md).

## Positive counts on smaller graphs

Each bank is a cyclic shore of width six in a graph of cyclic edge connectivity at least six. Every site has at least two neighbors inside its bank. A site of internal degree at most one lies on no bank cycle, and moving it to the other shore decreases the width. Hence an internal bridge would have a cycle on each side. The two subsets it separates have native boundaries summing to eight, though each contains a cycle and has a cyclic complement and so requires at least six. This proves internal bridgelessness.

Glue to a bank any forest on its six labelled ports whose components have at least two ports and whose internal vertices are cubic. A two-port component may be a wire. The resulting cubic graph is connected and bridgeless. Each old edge retains a cycle, while each new edge has a return through the connected bank because deleting it separates terminals of its component. Each forest has at most four internal vertices. The old graph had four connector vertices in addition to the other cyclic bank, so every resulting closure is smaller. Minimality gives positive five-flow counts on each forest, independently for both banks.

Normalize the outward current on the first direct wire to one on each bank, negating the second bank's row for installation. Each bank has 205 possible projective words, and its response $`A(w)`$ counts full interior flows with that boundary. Such a response lies in the span of the 41 zero-sum partition indicators on six ports with no singleton blocks. Indeed inclusion-exclusion over zero internal edges reduces the count to systems of conservation equations with unrestricted internal currents. On each surviving connected component the only condition on the ports is that their sum vanish, and all such demands have equally many fillings. A zero-port component supplies a scalar. The 175 forest closure counts satisfy

```math
                 C_F(A)=\sum_{w\text{ filled by }F} A(w)>0.
```

This projective count omits the common factor of four. There are 105 connected trees, 45 choices of a wire and a four-port tree, ten choices of two three-port stars, and 15 matchings.

## A failure would give cross-intersecting supports

Write the word in the order

```math
 w=(1,d,y,t-y,z,-1-d-t-z)
```

over $`\mathbb F_5`$, with all six entries nonzero. Two rows install together precisely when they have the same $`d,t`$ and differ in both their $`y`$ and $`z`$ coordinates. Indeed the direct currents must agree under the normalization. The total at each paired connector must agree as well. Its middle edge then has nonzero current exactly when its first endpoint currents differ. This criterion uses the given physical wiring.

Fix $`d,t`$. The allowed $`y,z`$ form a Cartesian grid with three or four letters on each axis. If restoration fails, every occupied cell of the first bank agrees in some coordinate with every occupied cell of the other bank. All such pairs of supports lie in the following rectangles of possible supports.

* One support is empty.
* Both supports lie in the same row or the same column.
* One support is a singleton and the other lies in its row and column together.
* In a two-by-two subgrid one support lies on one diagonal and the other on the opposite diagonal.

Two cells of the first bank differing in both coordinates leave the second bank only the opposite two corners. If it uses both, the first bank is confined to the original diagonal. If the first bank has no such two cells, it occupies a single line, and any two of its cells force the second bank to that line.

In the ordinary sector $`d=-1,t=0`$ the word is $`(1,-1,y,-y,z,-z)`$. Its total weight is positive by the matching closure. For each bank separately the weights with signed ratio $`2`$ and $`-2`$ coincide for each of the three ratios $`y,z,z/y`$. Closing the unused pair reduces the assertion to the four-port partition indicators. Their values on two through pairs distinguish the two unit ratios and give equal values on the other two ratios. The verifier checks the three linear identities on every original six-port partition column.

Under these three constraints every nonnegative ordinary vector is a sum of minimal positive dependencies of a three-by-sixteen matrix. A minimal positive dependence has support at most four, and its coefficients are given by signed minors. To see exhaustiveness, intersect the nonnegative kernel with the hyperplane of unit total weight. At any vertex its positive columns satisfy just one linear dependence up to scale, since an independent dependence with sum of coefficients zero would allow a two-sided perturbation. Every feasible point is a convex combination of vertices. There are 24 such supports. Applying them to the grid rectangles leaves the following four envelopes for the two positive ordinary supports, up to exchanging the banks, reversing the two ends of a connector, and permuting the connectors. Here $`m`$ takes the values one or two.

| First bank | Second bank |
| --- | --- |
| $`\{(1,1)\}`$ | $`y=1`$ or $`z=1`$ |
| $`y=-1`$ | $`y=-1`$ |
| $`\{(m,-m),(-m,m)\}`$ | $`\{(m,m),(-m,-m)\}`$ |

The last line gives two envelopes. Each symmetry is a simultaneous relabelling of the original installation.

## Exact exclusion of the four envelopes

The [integer verifier](verify_two_paired_two_direct.py) and [compressed certificate](two_paired_two_direct_certificates.json.xz) use the positive forest closures of each bank and enforce the grid condition successively in further sectors. The tree of alternatives has 30 internal nodes and 1,694 leaves. At each internal node the verifier reconstructs all rectangles in that sector, including both empty-side cases. At a leaf it verifies an identity of one bank of the form

```math
        \sum_F u_F C_F(A)+\sum_i v_i A(i)=\sum_{j\in Z} h_j A(j).
```

Here the $`u_F,v_i`$ are nonnegative integers, at least one $`u_F`$ is positive, and all entries indexed by $`Z`$ have already been excluded from that bank. The integers $`h_j`$ may have either sign. The left side is positive whereas the right side vanishes. Across all leaves there are 185 identities, each checked on all 41 literal partition columns. The replay also checks the ordinary dependencies, the four symmetry envelopes, and exhaustiveness at every grid split. This proves a compatible pair of physical rows exists and restores the full original wiring.
