# A larger family of cells using one growing modulus

[The multicolor question](README.md) · [Admissible matchings](matchings.md) · [Previous 45-color construction](mixed-fields.md) · [Finite checks](check_modulus.py)

**Theorem.** For some absolute $`c>0`$ and every sufficiently large $`N\equiv1,3\pmod 6`$ there is a Steiner triple system of order $N$, a coloring of its blocks with 45 colors and a set $Z$ such that

```math
 |Z|\le N/F(N),\qquad
 F(N)=\exp\left(c\frac{\log N}{\log\log N}\right),
```

and every monochromatic sail uses at least three points of $Z$. We can arrange at most $`N^3/F(N)^2`$ monochromatic sails altogether, and thus in particular the hitting set bounds the size of a vertex-disjoint family by $`N/(3F(N))`$.

The [earlier mixed-field construction](mixed-fields.md) used an exponent of order the square of $`\log\log N/\log\log\log N`$. Here a quadratic test takes values modulo a growing power of two. Only three colors per translation are needed, because a small amount of extra information goes into the matching label. The [fixed-field rank obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/8374322c9294539ec37dbcfcd839f6bc67de326a/research/multicolor-steiner-sail/obstruction.md) is confined to a fixed list of fields.

## Three sum-free sets

Work in the circle $`\mathbb R/\mathbb Z`$, using representatives in $`[0,1)`$. Call a score good if it has distance at least $`3/25`$ from zero. All our scores are dyadic. Split the good scores among three colors by the following sets, where the minus sign denotes reflection in zero.

```math
 \begin{aligned}
 I&=[3/25,2/9),& J&=(2/9,4/9),& K&=(4/9,5/9),
 \\ A&=I\cup(-I)\cup K,& B&=J,& C&=-J .
 \end{aligned}
```

The four excluded internal endpoints have denominator nine. Each of $A,B,C$ is sum-free modulo one. For $B$ the sum of two elements lies strictly between $4/9$ and $8/9$, and $C$ follows by reflection. For the symmetric set $A$ it suffices to rule out an integral sum of three, allowing repetition. Represent the two small intervals by signed numbers of magnitude in $I$.

- Three small numbers cannot sum to zero since $`6/25>2/9`$, and the absolute value of their sum is below one.
- One in $K$ and two small numbers sum to a number strictly between zero and one.
- Two in $K$ sum to a number within $1/9$ of one. Adding a signed small number of magnitude at least $`3/25>1/9`$ rules out one and cannot reach zero or two.
- Three in $K$ sum to a number strictly between one and two.

## Intercell pairs

Fix a sufficiently large power of two $d$ and let $`P=4d`$. Take $`q=\lfloor \exp(d/5000)\rfloor`$ binary words $`v_i\in\{0,1\}^d`$ with all pairwise Hamming distances in $`[12d/25,13d/25]`$. For independent random binary words a given distance has distribution $`\mathrm{Bin}(d,1/2)`$. Hoeffding's inequality bounds the probability of failure by $`2\exp(-d/1250)`$ per pair, so the union bound suffices. Any smaller number of cells works too.

Give each of $q$ cells at most $m$ points. Let

```math
 G=(\mathbb Z/P\mathbb Z)^d\times\mathbb Z/h\mathbb Z,\qquad
 h=\lceil m/P^d\rceil,\qquad
 Q(x)=\sum_{j=1}^d x_j^2 \pmod P .
```

Use distinct labels $`x\in G`$ within each cell, and append a zero last coordinate to each $v_i$. Number the cells from zero to $q-1$. For a translation $`t\in\{0,1,2\}`$, the translated label of point $`(i,x)`$ is $`X=x+t v_i`$. For a pair with translated labels $X,Y$ take the ordinary representative $`a\in[0,P)`$ of $`Q(X-Y)`$ and define

```math
 r_t=\{2a/P\},\qquad b_t=\lfloor2a/P\rfloor.
```

Here braces mean fractional part. For a pair from distinct cells $i,j$ the second difference of the three scores on the circle is

```math
 r_0-2r_1+r_2
 \equiv 4Q(v_i-v_j)/P
 \equiv \mathrm{dist}(v_i,v_j)/d\pmod 1.
```

Its distance from zero is at least $12/25$. If all three scores were bad, the triangle inequality on the circle would give distance strictly below $`4\cdot3/25`$. Choose the first good translation, and color the edge by this $t$ and the member of $`\{A,B,C\}`$ containing its score. There are nine colors.

Partition these edges by the following data.

1. The translation $t$ and the particular one of the five intervals $`I,-I,J,-J,K`$ containing the score.
2. The bit $b_t$.
3. The sums $`i+j\bmod q`$ and $`X+Y\in G`$.

These data determine a matching since given one point they determine the other cell and translated label. The count is at most $`30q\lvert G\rvert`$.

To verify admissibility take matched edges $XY$ and $WW'$ in the same part, using translated labels. Since $`X+Y=W+W'`$, expansion in the ring gives

```math
 Q(X-Y)+Q(W-W')=2Q(X-W)+2Q(Y-W)\pmod P .
```

Suppose $W$ sees both $X$ and $Y$ in the matching color. Both cross edges then use this same translation, and all four scores belong to the same sum-free set. In terms of the real representatives of the scores the identity gives

```math
 \frac{r_{XY}+r_{WW'}}{2}
 \equiv r_{XW}+r_{YW}\pmod 1 .
```

Indeed the two matched edges have equal bits, so their half-bit terms sum to an integer. On the left we have the ordinary average in a single interval, which lies in that interval. On the right is a sum of two members of its sum-free set. This contradiction proves admissibility. In particular the computation never divides a congruence by two in the ring of even modulus.

## Completing the system

Use the [pair-to-block construction, including the 25 final colors](mixed-fields.md#from-pairs-to-blocks-at-every-large-admissible-order) with its $`b=240`$ groups. Put $`M=\lceil N/b\rceil`$. Choose $d$ to be the largest power of two at most $`\log N/(3\log\log N)`$, take $q$ as above and let $`m=\lceil M/q\rceil`$. Then

```math
 P^d\le N^{1/3+o(1)},\quad
 q=\exp\left(\Theta\left(\frac{\log N}{\log\log N}\right)\right)=N^{o(1)},
 \quad q\lvert G\rvert\le M+q+qP^d=(1+o(1))M .
```

For clarity the inputs to that completion are as follows. In each source group split the points evenly among the $q$ cells. Take the nine colors and matchings above, and a tenth color for pairs within cells, matched by the sum of their point numbers modulo $m$ across all cells. The latter matchings need no admissibility property. Together these cost at most

```math
 30q\lvert G\rvert+m\le(30+o(1))M\lt 32\lfloor N/b\rfloor.
```

Consequently the same injection into helper points in the opposite 32 groups works, with disjoint sets of ten colors for the two source sides. The orientation, degree and divisibility checks in the linked construction are unchanged. In particular the leftover graph has minimum degree at least $`N-1-34M`$ and the same triangle decomposition theorem applies. The 25 group-label colors for the completion forbid sails.

Let $Z$ consist of all helper points used by tenth-color matchings. A monochromatic sail can occur only in one of the two tenth colors, by admissibility and the source-side argument in the linked proof. For such a sail its center and two source points of its transversal must be in the same cell. The three spokes use distinct helpers in $Z$, by uniqueness of pairs. We obtain

```math
 |Z|\le bm=O(N/q),\qquad
 \#\{\text{monochromatic sails}\}\le bq\binom m2 m=O(N^3/q^2).
```

Reducing $c$ absorbs the constants.

## What would suffice to settle the question

In the notation of [the matching criterion](matchings.md), if a fixed palette $t$ admits complete partitions on unbounded orders $n$ with

```math
 m_t(n)\le n\exp\left(O\left(\frac{\log n}{\log\log n}\right)\right),
```

then the answer to the all-color sail question is negative. This improves the excess factor in [the earlier threshold](https://github.com/1337isnot1337/solved-conjectures/blob/8374322c9294539ec37dbcfcd839f6bc67de326a/research/multicolor-steiner-sail/thresholds.md).

Indeed take $`d\le\log n/(3\log\log n)`$ as above with $N$ replaced by $n$. Index cells by words of fixed length $k$ over $q$ symbols. For each position color intercell pairs first differing there using a fresh nine colors, using the codeword of that symbol for each translation. Use the sum of the **full** cell numbers modulo $`q^k`$ in the matching data. The proof only needs the two symbols to be distinct for every edge assigned to that position. With cell size $n$ this costs at most $`30kq^k(n+P^d)`$ matchings. Pool the within-cell witness matchings across cells in a disjoint palette. For $k$ fixed sufficiently large, $`q^k`$ dominates the assumed excess factor. The combined cost is linear in $`q^k n`$, which suffices by the matching criterion.

We have no such complete partitions here. In particular the size bound on $Z$ is still $`N^{1-o(1)}`$ and allows a sail. The [one-copy question](https://real.mtak.hu/162638/1/98.pdf#page=2) remains open.

## Record

- [Issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852) covers the multicolor problem of Granath, Gyárfás, Hardee, Watson and Wu, restated by Sárközy as Problem 1.3. This note extends the 45-color packing result in [PR 1716](https://github.com/1337isnot1337/solved-conjectures/pull/1716). The [two-color theorem](../steiner-triple-system-sail/PROOF.md) and the [typical-host theorem](random-systems.md) have different quantifiers.
- Run `python3 -I -B check_modulus.py` in this directory. The [script](check_modulus.py) checks sum-freeness and the equal-bit average for power-of-two moduli through 512, the three translations on sample moduli through 256 and every pair between four cells of 64 points. These checks concern the matching step. The asymptotic completion uses the cited decomposition theorem.
- Written by Cinna Davis with OpenAI Codex, 12 December 2026. Author checks only. No independent review, external refereeing or Lean verification claimed.
