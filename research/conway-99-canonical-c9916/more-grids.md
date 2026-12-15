# Four grids at every point under full square coverage

**Theorem.** If every square in an $`\mathop{\mathrm{srg}}(99,14,1,2)`$ lies in a triangular prism, every point lies on at least four induced three-by-three rook grids. Thus there are at least 44 such grids. In particular, a graph with at most 43 grids must have an uncovered square. No automorphism assumption is involved.

This is a partial result. Read the [zero-grid calculation](README.md), [one-grid calculation](one-grid.md) and [sources](SOURCES.md) first. Here we exclude two and three grids through a point, allowing any number of other grids. The [four-grid case and counting argument](uncovered.md) then exclude full coverage altogether. One exceptional case requires looking at the other two points of a particular triangle. The proof uses integer certificates and the two counting arguments below. There has been no independent review or Lean verification.

## Coverage of root diagrams

As before, a clean pair of axes at the root is a grid through it. Each other pair carries an arc directed from the axis whose sign the two internal flips preserve. A moving axis for a chosen triangle means the head of one of its outgoing arcs. Throughout, a permutation of the seven axes is only a change of labels.

The [diagram generator](catalog.py) begins with the clean pairs. For each two- or three-element subset of the 21 pairs it either enumerates the whole orbit under the 5,040 permutations or detects that the subset was already covered. For one representative it tries both directions independently on every remaining pair. It rejects in- or outdegree one, and uses the [necessary cycle test](one-grid.md#adding-a-clean-cell). If two axes have the same set of clean neighbors outside the pair, their interchange preserves the clean graph. These interchanges generate the symmetric group on each class of such twins, so we can sort their outdegrees. Canonical codes are then computed by sorting on the ordered pair of outdegree and indegree and minimizing over ties.

For the additional calculation with a six-outgoing axis and at least four clean pairs, fix this axis last. Every other axis has indegree at least two, having already received one arc. Thus there are at least twelve arcs, leaving at most nine clean pairs. We use every clean support on the first six axes with four through nine pairs up to relabeling and all its remaining orientations. The counts after the same necessary tests are 189, 117, 52, 19, 3 and 1 respectively.

At each diagram we use the same circulation, moment, three-cycle and signed wing equations as before. The extra clean cells have zero defect columns and each contributes four rows in total. No argument for those equations used uniqueness of the clean cell. The verifier pairs the stored diagrams bijectively with the regenerated canonical codes.

A tree may first disprove individual choices of the outgoing transfer permutation at any axis. If there are still choices at every axis, take their product. Inverting an individual permutation just exchanges the root-axis signs. Diagram automorphisms relabel the axes in these permutations and transport the resulting permutations to their new axes. The verifier enumerates the product and skips a tuple only when its image under those operations has been represented already. The six-cycle exclusion is [checked separately](faces.py). Two outgoing arcs need no choice, since they must interchange. The diagrams are allowed to have no nontrivial automorphisms.

## Requiring agreement of different triangles

In the [one-grid projection](one-grid.md#projections-and-signed-equations), a row records an owning cell and a circulation $w$. A lift of this row to a particular triangle also records a projected word at a far site, or the applicable near data. Matrices for two lifts therefore have a common initial block of equations. Two further tests use this fact.

**Separate lifts with equal counts.** Each triangle can split the row counts among its lifts, but the totals at every original row must agree. To check an integer certificate, give the original row its score from the initial block. In each triangle add the largest score on any of the lifts from its extra equations. If no lift exists for one of the triangles, the row cannot occur. If every remaining total score is nonpositive, but the combined right hand side has positive score, no simultaneous counts are possible. The checker bounds each block as in the [single-system rule](README.md#reading-a-certificate). At most eight blocks contribute and $`8\cdot4\cdot10^{17}\lt 2^{63}-1`$. Scores on right hand sides are accumulated as Python integers.

**Paired lifts.** Alternatively take the Cartesian product of the two sets of lifts at each original row. Use the equations of both triangles. Write $u,v$ for any one of the [signed moving-cell vectors](one-grid.md#projections-and-signed-equations) at each of the two different axes, and $`X=Au,\ Y=Av`$. Impose in addition

```math
\sum_x(u(x)Y(x)-X(x)v(x))=0,\qquad
\sum_x(X(x)+u(x))Y(x)=0.
```

Indeed $A$ is symmetric and $`u^t(A^2+A)v=u^t(12I+2J)v=0`$. The signed vectors have zero sum and disjoint supports, since a cell has at most one tail. The equations can be summed just over the 84 exterior points. Off this set $X$ can be nonzero only at the two signed parents of its tail, with opposite values of magnitude two. On the head axis each signed parent sees one site of each tail sign. The corresponding two possible nonzero positions of $Y$ are disjoint from those of $X$. Thus the equations apply directly to the paired lifts.

## Four alternating columns

Suppose there are four arcs $`a\to c,\ a\to d,\ b\to c,\ b\to d`$ on four distinct axes and

```math
v_{ac}=-v_{ad}=-v_{bc}=v_{bd}.
```

Assume at least one of the two remaining pairs on those axes is clean. This test can be applied whenever the equalities hold on every admissible row, since the columns are zero on the root and parents.

Put $`v=v_{ac}`$. The vector is ternary of norm squared 28 and sum zero, so it has fourteen positive positions. Eight are in $`C_{ad},C_{bc}`$. In any other cell involving any of the four axes it vanishes, apart from the negative cells $`C_{ac},C_{bd}`$. Indeed we can evaluate two opposite columns both meeting its axis. Both are nonnegative there. Hence the six other positives have both parents among the six signed parents on the three remaining axes.

Each such positive site meets two sites of $`C_{ac}`$ and two of $`C_{bd}`$ by the contact equation. These 24 incidences among eight sites give at least $`8\binom32=24`$ common-neighbor incidences for pairs of the six positives by convexity. Their twelve parent incidences among six parents add at least six. Each also meets one of the four sites of the assumed clean pair, adding at least two more. The three witness sets are disjoint. This exceeds $`2\binom62=30`$, which is impossible.

This argument permits other dirty cells on the three remaining axes and elsewhere. Compare Zhang's [four-dirty-cell cycle](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99-involution/partner-regular-kg/GridDefectVectors.md), which treats a root having just four dirty cells.

## The exceptional triangle

One leaf remains in the three-grid calculation. In the encoding of [the checker](more_grids.py) it is diagram `2931409920340` and transfer `103254`. Its six-outgoing axis gives a triangle $T$. The other axes form the three clean pairs

```math
(0,1),\quad (2,3),\quad (4,5).
```

All four arcs between each two pairs point the same way, cyclically from the first pair to the second, the second to the third, and the third to the first. The transfer on the six axes interchanges the two axes of each pair.

The three wings of $T$ have matching mate pairs under the inter-wing matchings. At the first point this follows from the six outgoing cells and the transfer on mate pairs. It follows at each of the other two points as well. Indeed on the axes the composition around the three wings changes only by conjugation or inversion when changing the starting wing or direction. It has no fixed axis, so no corresponding cell can be clean, and the mates at the other wings give the two flips preserving the sign on $T$. Thus all three points have six outgoing arcs at $T$. The [previous calculations](one-grid.md), the two-grid calculation, the three-grid calculation up to this leaf and the additional six-outgoing calculation force the exceptional type at all three points. This uses just the local exclusions, without assuming the impossibility of this exceptional triangle.

Identify the three pairs across the wings by the matchings. This is unambiguous because the composition around the wings preserves each two-axis block. At each wing the clean pairs are these same blocks, as they are precisely the two-cycles of the transfer. Each root now has one of two cyclic orders on the three blocks, specified by its arcs. Choose two roots $p,q$ with the same cyclic order. Call the third $r$.

Every far site meets two axes of each wing. Each block occurs exactly twice among the six choices by the [cycle sums](one-grid.md#moving-axes-of-a-line) applied to $T$. Say a wing is doubled at a site if both its contacts are in the same block. Each wing is doubled at exactly twelve far sites, four per block by the same-wing pair counts.

Suppose two of the contacts are matched between wings $p,q$, in block $B$. At either of those roots, the other axis seen in its wing is in a different block because $B$ occurs just twice. That other block must precede $B$ in the cyclic order. In fact if the root's cell goes from the selected axis of $B$ to the other axis, the column on the arc from $T$ to that selected axis is zero there by the opposite-role rule. But the matched contact in the other wing makes this column positive by the word formula. Thus at $p,q$ the two other axes are in the same predecessor block. This forces a double at $r$.

The twelve matching edges between the wings of $p,q$ each have a far common neighbor. It cannot be in the third wing since the transfer has no fixed axis. The other wings cannot supply one, by uniqueness of their matchings. These far neighbors are distinct by the [at-most-one matching edge rule](README.md#coupling-a-source-axis-to-its-three-wings). They account for all twelve doubles at $r$. In each case neither $p$ nor $q$ is doubled.

Now take any double at $p$, in block $D$. It cannot be a double at $r$, and hence cannot be a double at $q$ either, since two doubles force the third. The other wings both use one axis from each of the two remaining blocks. Let $B$ be the successor of $D$ at $p$. For an axis $b$ of $B$, the three arcs entering it come from $T$ and the two axes of $D$. Their columns sum to zero. At our far site the latter two vanish since its cell at $p$ is the clean pair $D$. Thus the column for $`T\to b`$ vanishes too. The word formula at $p$ says the two wings $q,r$ use different axes of $B$ under identification from $p$. Since the transfer swaps these axes, the two contacts align between $q,r$. Aligned contacts must be matched, by the two common neighbors already used by the nonmatched pair. Hence at $q$ the other block used alongside $B$ must precede $B$. That other block is not $D$, contradicting the same cyclic order at $p,q$.

This excludes the last three-grid case. Counting point-grid incidences gives at least $`4\cdot99/9=44`$ grids.

## Reproduction

Run `python3 faces.py`, `python3 one.py` and `python3 more_grids.py` in this directory with NumPy installed and assertions enabled. The [additional checker](more_grids.py) reads the [two-grid](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-canonical-c9916/grids-2.json.gz), [six-outgoing](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-canonical-c9916/high.json.gz) and [three-grid](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/conway-99-canonical-c9916/grids-3.json.gz) certificates. The last column marks the single case settled above by comparing all three points.

| Diagrams | Total | Basic | Signed inequalities | Words | Signed words | Equal counts | Paired lifts | Alternating | Exceptional |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Two grids | 1,117 | 4,165 | 75 | 257 | 289 | 1 | 0 | 0 | 0 |
| Six outgoing, four or more grids | 381 | 2,021 | 24 | 51 | 8 | 0 | 0 | 1 | 0 |
| Three grids | 1,718 | 5,299 | 51 | 391 | 206 | 0 | 9 | 8 | 1 |

The numerical columns after the diagram total count leaves. Discovery used floating-point linear programming. Replaying the certificates uses integer arithmetic only.
