# Approximating the mean with line counts

[Back to the question](README.md) · [Exact counts](counting.md) · [Lean verification](verification.md)

Suppose we can count walks subject to lower bounds on the numbers of marks on a few specified lines. How many lines at a time do we need to approximate the expected maximum?

Write $`n=NK`$, $`z=(\log n)^{1/8}`$. At spacings $`N\le z^2`$ we can approximate $`F(N,K)`$ to additive error $`e^{-z}`$ for all sufficiently large $`n`$ using only joint counts of order at most $`6401n/z^{10}`$. At larger spacings we can group by marked set and get the exact answer. [Lean checks these bounds](../../lean/Conjectures/Asides/Xkcd2529Queries.lean), including the geometry below. The analysis of running time at the end is separate.

## Few lines can contain many marks

Let $`R_h`$ count the lines containing more than $`h`$ marks. For $`h\ge1`$ the [incidence estimate](../../lean/Conjectures/Asides/Xkcd2529Incidence.lean) gives

```math
R_h\le\frac{4K}{h}+\frac{32K^2}{h^3}.
```

This is a form of the Szemerédi–Trotter bound, using [Székely’s crossing method](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/crossing-numbers-and-hard-erdos-problems-in-discrete-geometry/974E3476F873F697873149A883F852B6). For a fixed walk, [shear the grid](../../lean/Conjectures/Asides/Xkcd2529Shear.lean) by $`(x,y)\mapsto(x+(2n+1)y,y)`$ so all possible sites have distinct first coordinates. Draw straight edges between successive marks along each of the $`R_h`$ lines. There are at least $`hR_h`$ [edges](../../lean/Conjectures/Asides/Xkcd2529Rich.lean), and at most $`R_h^2`$ [ordered crossing pairs](../../lean/Conjectures/Asides/Xkcd2529Crossings.lean). An edge contains no other mark in its interior.

**Why at most three edges per point without crossings?** Direct each edge to the right. At each endpoint set aside the incoming edge of least slope, if there is one. Pair every other incoming edge with the one of next smaller slope. The first is the lower side of a wedge opening to the left. Choose the rightmost mark in the closed wedge strictly before its tip. Both left endpoints are candidates.

No edge can run strictly between the two sides after that mark. Otherwise it must stop before the tip, end at the tip, or run through it. The first would supply a later mark, the second an intermediate slope, and the third an edge containing an interior mark. [The ordering argument](../../lean/Conjectures/Asides/Xkcd2529Wedge.lean) uses only inequalities between linear functions.

Record the chosen mark and one bit telling whether the mark lies on the lower side. Two wedges with the same record would overlap vertically just to the right of that mark. If their lower sides differed, one would be strictly inside the other wedge. Thus the lower edge is determined. There are [at most two such records and one set-aside edge per mark](../../lean/Conjectures/Asides/Xkcd2529Planar.lean).

**Sample vertices.** Keep each mark with probability $`p`$ independently, retaining edges with both ends present. Each crossing needs four distinct marks. Removing one edge per surviving crossing pair leaves a drawing without crossings. Writing $`e`$ for the original edge count and [averaging over subsets](../../lean/Conjectures/Asides/Xkcd2529Sample.lean) gives

```math
p^2 e\le 3pK+\tfrac12p^4 R_h^2.
```

If $`e\lt4K`$ the first term of the incidence bound suffices. Otherwise [choose the sampling probability](../../lean/Conjectures/Asides/Xkcd2529Random.lean) $`p=4K/e`$ to obtain $`e^3\le32K^2R_h^2`$. The result follows from $`e\ge hR_h`$.

## Replace a test by a polynomial

The mean is the sum of $`\Pr(M\gt h)`$ for $`0\le h\lt K`$. For $`h\ge1`$, this is the probability that $`R_h`$ is positive. Each moment $`\mathbb E[R_h^j]`$ is a sum over ordered $`j`$-tuples of lines of the probabilities that all the listed lines exceed the threshold. Repetition is allowed. The lines come from the [finite diamond](counting.md), so each term is a joint count divided by $`c_n`$.

Use the idea of [approximate inclusion–exclusion](https://research.ibm.com/publications/approximate-inclusion-exclusion). Put $`B=2+4K/h+32K^2/h^3`$. For the Chebyshev polynomial $`T_d`$ of the first kind let

```math
P_d(x)=1-\frac{T_d((B+1-2x)/(B-1))}{T_d((B+1)/(B-1))}.
```

This vanishes at zero. For $`1\le x\le B`$, the numerator of the fraction has absolute value at most one. The [recurrence proof](../../lean/Conjectures/Asides/Xkcd2529Chebyshev.lean) uses

```math
T_d(y)^2+T_{d+1}(y)^2-2y T_d(y)T_{d+1}(y)=1-y^2.
```

Let $`g=(\sqrt B+1)/(\sqrt B-1)`$. Twice the denominator is $`g^d+g^{-d}`$, and $`\log g\ge 2/\sqrt B`$. Thus with $`t=h+1`$ it suffices to take

```math
d_h=\left\lceil \frac{\sqrt B}{2}(z+2\log t+\log 8)\right\rceil .
```

The [error at any count](../../lean/Conjectures/Asides/Xkcd2529Detector.lean) is at most $`e^{-z}/(4t^2)`$. The sum of these errors over the thresholds is at most $`e^{-z}/2`$ by $`1/t^2\le2(1/t-1/(t+1))`$. The [moment recurrence](../../lean/Conjectures/Asides/Xkcd2529Moments.lean) computes $`\mathbb E[P_{d_h}(R_h)]`$ using only moments up to order $`d_h`$. No independence of the alignment events is used.

## Discard the easy thresholds

Let $`m=\lfloor\log n/(4N\log3)\rfloor`$. For $`N\le z^2`$ and large $`n`$ we have $`2\le m\le K`$. Approximate the mean by

```math
m+\sum_{h=m}^{K-1}\mathbb E[P_{d_h}(R_h)] .
```

Replacing the first $`m`$ probabilities by one costs at most $`m\Pr(M\le m-1)`$. In the [detour bound](limits.md), $`c_{2(Nm+2)}\le108\sqrt n`$, since [after the first step there are at most three choices](../../lean/Conjectures/Asides/Xkcd2529Branches.lean). The number of available groups is of order at least $`n/\log n`$. This puts the [discard error](../../lean/Conjectures/Asides/Xkcd2529Early.lean) below $`e^{-z}/2`$. There is also a [finite test](../../lean/Conjectures/Asides/Xkcd2529Incidence.lean) for any proposed cutoff and degree bounds.

For the order estimate put $`r=\sqrt{h/m}`$. We have $`m\ge z^6/16`$ and $`K/m\le16n/z^8`$. Consequently

```math
B r^2\le6K/m+32(K/m)^2/m\le (400n/z^{11})^2,\qquad
z+2\log(h+1)+\log8\le32zr .
```

The factors $`r`$ cancel in [the degree bound](../../lean/Conjectures/Asides/Xkcd2529Degree.lean). Rounding up gives $`d_h z^{10}\le6401n`$. The finite set of candidate lines has size at most $`n^8`$ for $`n\ge3`$, so one moment has at most $`\exp(51208n/z^2)`$ [summands](../../lean/Conjectures/Asides/Xkcd2529Economy.lean).

## Running time in bit operations

The following algorithmic argument is outside the Lean verification. It adapts [Zbarsky’s periodic cuts](https://arxiv.org/abs/1903.04054). The [small example calculator](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/split.py) uses a different algorithm.

Count walks with specified marked or unmarked sites and $`d`$ line thresholds. Label each grid site unused or with a time in $`0,\ldots,n`$. Each used site needs one predecessor and one successor with consecutive times, except for the missing predecessor at the origin and the missing successor at time $`n`$. Record the direction and departure time on each used edge. Require the origin to be used and to be the only site at time zero. Following predecessors and then the unique successors shows this describes exactly one path. Positive multiples of $`N`$ are marked.

Let $`s=\lceil\sqrt n\rceil`$. Group horizontal edges by their left coordinate modulo $`s`$. Choose the first residue with at most $`n/s`$ used edges. Guess that residue and all its used edges with their labels, fixing the rest in it unused. This takes $`n^{O(\sqrt n)}`$ choices. The remaining strips have width at most $`s`$. Scan each strip one row at a time, retaining labels on at most $`s+1`$ unfixed boundary edges. Check the local rule as each site is processed. Maintain one counter per residue and one per line, capping line counts at their thresholds. Add counts of identical states and verify the first-residue rule at the end. There is no multiplicity from choosing a cut. The cost is $`n^{O(\sqrt n+d)}`$ bit operations, since even counts of partial labellings have polynomial bit length.

For exact grouping, branch on the mark status of each site in turn. Use the zero-line version of the count to reject impossible prefixes. There are at most $`(|V|+1)`$ surviving prefixes per realizable set, where $`V`$ is the diamond. For $`N\ge z^2`$ the [number of sets](../../lean/Conjectures/Asides/Xkcd2529Queries.lean) is at most $`\exp(4n\log\log n/z^2)`$. At smaller spacings apply the joint counts to the moment table. The resulting time bound in both regimes is

```math
\exp\left(O\left(\frac{n\log\log n}{(\log n)^{1/4}}\right)\right).
```

For integer implementation one can use the largest $`m`$ with $`3^{4Nm}\le n`$ and round the degree upwards using bit lengths to bound the logarithms. Using the bit length of $`n`$ in the comparison with $`N^4`$ changes the spacing cutoff by a constant factor. The estimates just given tolerate this factor by enlarging their numerical constants. The polynomial recurrence uses rational arithmetic with polynomial bit lengths after clearing denominators. For bounded sizes use exact counts.
