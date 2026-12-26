# Three extra weights below half the binary range

Let the binary weights be $`1,2,\ldots,2^{m-1}`$, write $`N=2^m`$, and append three positive real weights whose sum $`S`$ is less than $`N/2`$. Assume the subset sums are distinct. The flippable-pair maximum in this family is $`F_{m+4}`$ for every $`m\ge2`$. For $`m=1`$ the maximum in this range is four.

For $`m\ge2`$ the same maximum holds on the larger range $`2S-w\le N`$, where $`w`$ is the smallest extra weight.

## The residue formula

The reduction here applies to any nonempty list of extra weights with total $`S<N/2`$. Every subset of extras indexes a grid of length $`N`$ with offset between zero and $`S`$. Its residue is the offset modulo one. All residues are distinct because any integer difference between offsets is at most $`S<N-1`$ and would force a tie. The case $`N=2`$ also satisfies $`S<N-1`$.

Consider two disjoint extra subsets in increasing offset order. A crossing adjacency uses binary indices $`x+d,x`$ for one of the two nonnegative integer shifts specified by the offset difference. Its gap is less than one. For any permitted common extra translate, a grid with offset $`h`$ supplies an intervening point in the infinite unit grid if and only if some integer $`z`$ puts $`x+h+z`$ in the open gap. In the finite grid this blocker exists for $`-z\le x\le N-1-z`$. Complementation gives a corresponding blocker at shift $`d-z`$ in the complementary extra translate. As in the [two-extra proof](../../searles-two-extra/PROOF.md), blockers with $`0\le z\le d`$ eliminate all candidates. Otherwise, if there is a blocker, its pair contains a negative $`z`$. This forces both $`x`$ and $`N-1-d-x`$ to be at most $`v=-z-1`$.

For such a negative $`z`$, the lower endpoint of the gap at $`x=0`$ exceeds $`d-1`$, since the earlier grid has offset at least zero and the later grid offset differs from it by less than one from $`d`$. The translated offset $`h`$ is at most $`S`$, hence $`z>d-1-S`$ and $`v<S-d`$. The required inequality $`N-1\le d+2v`$ is impossible: if $`d\ge1`$, its right side is below $`2S-d<N-1`$, and for $`d=0`$ it is an even integer below $`N`$. Thus a crossing pair can survive only if no translate has a blocker even in the infinite grids. A pair in the same grid would be an old binary pair. Restricting to the base binary order and its copy by a single extra weight already rules one out, by the one-extra formula and $`S<N/2`$.

It follows that the exact score comes from the circular ordering of the extra subset-sum residues. For each consecutive directed pair of masks around that circle, cancel its common extra coordinates to get a directed disjoint pair $`(A,B)`$. If $`h_A,h_B`$ are their offsets, the signed binary index difference on this arc is $`d=\lfloor h_B-h_A\rfloor`$. Adding the same extra subset to both masks preserves their difference. Thus an orbit survives precisely when its directed pair appears for all $`2^{q-|A\cup B|}`$ allowed common extra translates in the circle, where $`q`$ is the number of extra weights. Each surviving orbit contributes $`C_m(|d|)`$, the number of disjoint binary index pairs at that shift. The grid criterion guarantees the remaining common binary translates.

### Extending the range

Suppose $`m\ge2`$, there are $`q\ge2`$ extras, and $`2S-w\le N`$. Since $`qw\le S`$, this implies $`S\le 2N/3<N-1`$ and $`w<N/2`$. Thus the grids still overlap, the residues are distinct, and the one-extra restriction at $`w`$ excludes old binary pairs.

For a crossing candidate, keep the midpoint of the gap in the blocker calculation. With binary indices $`x+d,x`$ and extra offsets $`h_0,h_1`$ including a common extra translate, the lower endpoint at $`x=0`$ is greater than $`(h_0+h_1+d-1)/2`$, since the gap is shorter than one. A blocker at a negative index $`z`$ in a grid of offset at most $`S`$ therefore gives
```math
d+2(-z-1)<2S-h_0-h_1-1.
```
The pair uses at least one extra weight, so $`h_0+h_1\ge w`$. The right side is at most $`N-1`$. This contradicts the condition for the two reflected blockers to leave any finite-grid adjacency. The residue formula is consequently exact throughout the extended range.

## Finite certificate for three extra weights

Split the three weights into integer parts and fractions. The residue order and the signed shifts contributed by the fractions are constant on open chambers in the unit cube. The walls are the planes on which a signed sum of fractions, with coefficients in $`\{-1,0,1\}`$, is integral. Walls of the unit cube use the same coefficients. Every chamber has a point on the mesh with denominator 48. Its closure is a full-dimensional bounded polytope, so take the average of any four affinely independent vertices. The average is in the chamber interior. At a vertex the three active rows have determinant of absolute value at most four. If a row contains a zero, Hadamard's bound gives at most $`\sqrt{18}<5`$. If no row contains a zero, subtract the first row from the other rows to see that the determinant is a multiple of four, and Hadamard gives at most $`\sqrt{27}<6`$. The vertex denominators therefore divide 12 and the average has denominator dividing 48.

The [checker](residue_flips.py) enumerates this mesh and finds 96 directed orbit patterns with fractional shifts. Of these, 72 have four surviving directed pairs and 24 have five. For each pattern with five, its eight possible parities of the integer parts give at most three odd shifts. For a directed pair the change in shift parity is the parity of the integer-part sum on $`A\cup B`$, since subtraction and addition agree modulo two. This justifies the eight checks per pattern.

An arbitrary binary shift contributes at most $`F_{m+1}`$. An even shift contributes at most $`F_m`$ by $`C_m(2d)=C_{m-1}(d)`$. With at most four terms the count is bounded by $`4F_{m+1}\le F_{m+4}`$. With five terms it is bounded by $`3F_{m+1}+2F_m=F_{m+4}`$. For $`m=1`$ the integer parts are all zero and the additional constraint on fractions is that their sum is below one. Its wall is already in the mesh arrangement. The same certificate gives the sharper maximum of four, attained at extras $`(14,16,17)/48`$.

For $`m\ge3`$, choose extras $`1/4`$, $`1/2`$, and $`(\lfloor4N/3\rfloor+1/2)/4`$. Their sum is below $`N/2`$. The first two extend the binary block by two places. The third realizes the maximizing alternating Stern shift in the one-extra formula for this enlarged block. For $`m=2`$, the extras $`(2,4,5)/8`$ attain eight.

```sh
PYTHONDONTWRITEBYTECODE=1 python3 residue_flips.py
```

## Search beyond the range

The residue formula agreed with the finite-grid checker on 3,942 tie-free sampled orders. A separate search over unrestricted three-extra weights checked 29,257 samples across binary lengths 3, 5, 8, 12 and 16. Repeated exact one-coordinate sweeps from six starting orders at each of lengths 4, 6 and 8 checked a further 91,416 intervals. These searches reached the Fibonacci value and found no higher score. The theorem above only uses the residue certificate and its hypotheses.
