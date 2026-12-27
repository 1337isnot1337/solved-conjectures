# Two directions of growth for Bulinski's diagonal patterns

Let $`d`$ denote lower rectangular density in $`\mathbb N^2`$, where zero is a natural number. Thus $`d(S)`$ is the liminf of the proportion of $`S`$ in $`[0,n)\times[0,m)`$ as both lengths tend independently to infinity. Write $`[n]=[0,n)\cap\mathbb N`$. Take $`0\in B\subseteq\mathbb N^2`$ and integers $`0\lt r\lt k`$. Put

```math
 q=r/k,\qquad \beta=d(kB),\qquad
 F(p)=p^{1-q}\big(p+\beta(1-p)\big)^q\quad (0\lt p\le1).
```

**Diagonal patterns.** Fix an integer $`b\ge2`$. In [Bulinski's Definition 1.14](https://arxiv.org/pdf/1604.01462#page=6), use the $`b`$ diagonal cells of a $`b`$ by $`b`$ square. For the resulting set $`A`$ we have

```math
 d(A)=1/b,\qquad
 d(A+rB)\ \ge\ F(1/b)=\frac{(1+(b-1)\beta)^q}{b}.             \tag{1}
```

This proves [Question 1.6](https://arxiv.org/pdf/1604.01462#page=4) for these sets and all $`B`$ as above, since $`F(p)\ge p^{1-q}\beta^q`$. In particular it treats the original [Example 1.13](https://arxiv.org/pdf/1604.01462#page=5). For that example $`b=2`$, and with $`k=2,r=1,\beta=1`$ the lower bound here is $`1/\sqrt2`$. The paper obtains $`1/\sqrt3`$ there from the lower tableau density.

We prove a more general sufficient condition on the pattern. One occupied rectangle can supply growth into two disjoint regions, one to its right and the other above it. We use different subsets of the increments in these two directions.

## 1. A strip estimate

Consider a filled lattice rectangle of width $`w`$ and height $`h`$, with a strip of width $`g`$ on its right at the same height. Use the filled rectangle as starts. For $`w,h\to\infty`$ and $`g=O(w)`$, the number of points reached by $`r`$ additions from $`B`$ in the rectangle and its strip together is at least

```math
 wh(1+\beta g/w)^q-o(wh).                                   \tag{2}
```

Translations of the starting rectangle do not matter. Fix $`0\lt\varepsilon\lt1/k`$, put $`H=\lfloor\varepsilon h\rfloor`$ and use horizontal increments

```math
 L=\{x\le g:(x,y)\in B\text{ for some }0\le y\le H\}.
```

For $`K=kL\cap[g+1]`$ we have $`|K|-1\ge\beta g-o(w)`$. Indeed the first coordinate of every point of $`kB\cap([g+1]\times[H+1])`$ belongs to $`K`$ by nonnegativity. If $`g`$ tends to infinity, divide the rectangular lower bound on this count by $`H+1`$. Bounded $`g`$ contributes only $`O(1)`$ error.

For any nonempty $`X\subseteq[w]`$,

```math
 |(X+kL)\cap[w+g]|\ \ge\ |X+K|
 \ \ge\ |X|+|K|-1\ \ge\ |X|\left(1+\frac{|K|-1}{w}\right).
```

The second inequality follows by traversing the ordered copies of $`X`$ and $`K`$ in turn, keeping one summand fixed at a time. By [truncated Plünnecke, Theorem 2.1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=10),

```math
 |([w]+rL)\cap[w+g]|\ \ge\ w\left(1+\frac{|K|-1}{w}\right)^q.
```

To implement this truncation exclude $`([w]+kL)\setminus[w+g]`$ at the first layer. Nonnegativity and $`0\in L`$ give exactly the intersections with $`[w+g]`$ through layer $`k`$. For every horizontal output column counted here, choose its representation and lift the increments to $`B`$. The total vertical displacement is between zero and $`rH`$. Thus the column contributes at least $`h-rH`$ points, since the original column was full. Let $`\varepsilon`$ decrease to zero to get (2). Interchanging the coordinates gives its vertical version.

## 2. Regions of the pattern

Take any $`P\subseteq [b]^2`$ containing the origin. Define

```math
 \alpha=\min_{1\le i,j\le b}\frac{|P\cap([i]\times[j])|}{ij}.
```

Form $`A`$ as in Definition 1.14. Explicitly, take $`u_0=0`$ and positive integers $`u_j`$ with $`u_j\gt b u_{j-1}`$ and $`u_{j-1}/u_j\to0`$. Put

```math
 A=\bigcup_{j\ge1}\left((u_jP+[u_j]^2)\setminus[b u_{j-1}]^2\right).
```

We use regions of the board that consist of a core rectangle of $`w`$ columns and $`h`$ rows together with $`g`$ columns on its right at the same height and $`t`$ rows above it at the same width. Either extension can be empty.

**Pattern criterion.** Suppose the board is tiled by such regions with cores tiling $`P`$, and every region satisfies

```math
 \frac{w}{w+g}\ge\alpha,\qquad \frac{h}{h+t}\ge\alpha.        \tag{3}
```

Then $`d(A)=\alpha`$ and $`d(A+rB)\ge F(\alpha)`$. Fractional tilings are allowed. This means a finite family with nonnegative weights such that the weighted sum of region indicators equals one on the board and the weighted sum of core indicators equals the indicator of $`P`$.

For the diagonal pattern, an $`i`$ by $`j`$ prefix contains $`\min(i,j)`$ occupied cells, so $`\alpha=1/b`$. For each diagonal cell take the cell as core and continue its row to the right edge and its column to the top edge. Each board cell belongs to the region indexed by its smaller coordinate. Condition (3) holds, proving (1) once the criterion is established.

## 3. Proof of the criterion

The case $`\alpha=1`$ is immediate since the board is full. For $`0\lt c\lt1`$ set

```math
 C(c)=\frac{F(c)-c}{1-c}\in[0,1].
```

For $`w/(w+g)\ge c`$, concavity of $`z\mapsto(1+\beta z)^q`$ gives

```math
 w\big((1+\beta g/w)^q-1\big)\ \ge\ g C(c).                 \tag{4}
```

Indeed the slope from zero decreases, so use its value at $`z=(1-c)/c`$. Apply (2) and (4) in both directions to a region with filled core whose two ratios are at least $`c`$. The right and upper strips are disjoint, and the core is present since $`0\in B`$. Thus for core sides tending to infinity the count reached in this region is at least

```math
 wh+C(c)(gh+tw)-o(wh).                                     \tag{5}
```

Here and below the dimensions refer to lattice points after scaling the pattern.

Consider test boxes $`[n]\times[m]`$ with $`n,m\to\infty`$. Treat $`n\ge m`$, with the transposed argument for the other ordering. Choose $`j`$ with $`u_j\le n\lt u_{j+1}`$. Write $`u=u_j`$, $`s=bu_{j-1}`$, $`N=\min(n,bu)`$ and $`M=\min(m,bu)`$. All points of the test box outside $`[N]\times[M]`$ are in the next pattern's origin block, hence in $`A`$. In $`[N]\times[M]`$ discard the first $`s`$ columns at cost $`o(NM)`$, since $`s=o(u)`$ and $`N\ge u`$. On what remains the starts are exactly the scaled pattern, with no earlier square removed.

Clip the scaled tiling to $`[s,N)\times[0,M)`$. Clipping the right and top edges leaves the ratios unchanged or larger for every surviving region. Indeed any nonempty part still has a core, and if an edge cuts into the core it removes the entire extension in that direction. Removing the first $`s`$ columns can affect only a core starting at zero, of clipped width at least $`u`$ before this removal. The horizontal ratio then falls by at most $`s/u`$. Fix $`0\lt c\lt\alpha`$. All surviving ratios are at least $`c`$ for large $`j`$.

The total weighted core area in the clipped tiling is at least $`\alpha NM-o(NM)`$. Before discarding columns the scaled pattern satisfies the prefix bound by bilinear interpolation of counts and area between board vertices. The deleted columns cost at most $`sM`$. This also shows $`d(A)\ge\alpha`$. For the reverse inequality take prefixes scaled from a minimizing board vertex. The previous square has negligible relative area.

Sum (5) with the tiling weights. Regions with a bounded core side can be ignored at cost $`o(NM)`$ because (3) with $`c`$ controls the lengths of both extensions. More explicitly, along any subsequence one may pass to a further one on which each of the finitely many regions is absent, has a bounded core side, or has both core sides tending to infinity. In the bounded case its area divided by $`NM`$ tends to zero since $`N,M\to\infty`$. The weighted count cannot exceed the actual count, as the surviving tiling has total weight one at every retained point. Since $`C(c)\le1`$, the output fraction on $`[N]\times[M]`$ is at least

```math
 \alpha+(1-\alpha)C(c)-o(1).
```

The part outside this box is full. Letting $`c`$ increase to $`\alpha`$ proves the claim.

This criterion allows starting densities tending to zero as the pattern varies. It does not cover every pattern. For example, if only the origin is occupied on a board of side at least two, no allowed region with core contained in the pattern reaches the opposite corner. The general question remains open.

[Sources and scope](README.md) · [Issue 1411](https://github.com/1337isnot1337/solved-conjectures/issues/1411)
