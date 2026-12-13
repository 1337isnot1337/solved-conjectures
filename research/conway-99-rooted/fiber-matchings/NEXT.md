# A forced next row at the 74-row threshold

[Completion problem](BRIDGE.md) · [Comparison theorem](ROWS.md) · [Decoder](rows.py) · [Checks](test_rows.py) · [Source notes](SOURCES.md#row-recovery)

**Research claim, 12 December 2026.** Consider 74 or more compatible full adjacency rows of a putative $`\mathrm{srg}(99,14,1,2)`$. For each missing vertex subtract its known neighbors from 14. Choose **any** vertex of minimum residual degree. If the input extends to a graph, this vertex has just one possible row compatible with the currently known rows, even before requiring the new row to extend further.

Consequently a test for existence at 74 rows can proceed without branching. At each step enumerate the rows at the chosen vertex that are compatible with the known rows. Reject on zero **or more than one**. Otherwise append the unique row. Twelve successful steps suffice by the [86-row extension](BRIDGE.md). This proves conditional uniqueness again and isolates the missing implication. The [spectral version](SPECTRUM.md) needs a local candidate list at most once. We do not know whether a compatible 74-row input always passes the test.

## At most five unknown neighbors

Assume a completion $A$ exists and $S$ is the set of $t$ missing positions with $`1\le t\le25`$. Denote by $d_i$ the degrees on $S$ and by $b_v$ the numbers of neighbors in $S$ at exterior sites. Counting paths of length two on ordered pairs in $S$ gives

```math
\sum_{i\in S}d_i^2+\sum_{v\notin S} b_v(b_v-1)=2t(t-1).
```

If the average degree is $d$, Cauchy–Schwarz gives

```math
2(t-1)\ge d^2-(14-d)+\frac{t(14-d)^2}{99-t}.
```

For $`6\le d\le14`$ the right side is increasing. Its value at six exceeds the left side since $`(30-2t)(99-t)+64t=2(27-t)(55-t)>0`$. Thus some degree is at most five.

Fix a minimum-degree vertex $y$ in $S$. Suppose another binary row at $y$ has weight 14, diagonal zero and agrees with all known rows on symmetry and the common-neighbor counts. Let $a$ be the lost and $b$ the gained neighbors compared with $A$. They are subsets of $`S\setminus\{y\}`$ of equal size $k$. Outside $S$ the vector $`A(\mathbf1_a-\mathbf1_b)`$ vanishes. The [single row argument](ROWS.md#a-single-row-change) uses only these conditions on the changed row. It gives $`t\ge26`$ when $k=1$, and $`2(t-1)\ge45k-8k^2\ge52`$ when $`2\le k\le4`$.

It remains to exclude $`k=d_y=5`$. Every vertex of $S$ has at least five neighbors in $S$ and $a$ contains all the neighbors of $y$ in $S$.

## Balancing the fourteen fibers

Root the actual graph at $y$. Its 14 neighbors are called anchors and split into seven mate pairs. The [84 outer vertices](README.md#the-fourteen-fibers) are labeled by the nonmate pairs of anchors. The set $b$ consists of five such labels. At each site let $r,q$ count its neighbors in $a,b$ respectively. In particular $`r=q`$ off $S$. At anchor $i$ write $`d'_i=q_i`$ for its number of incidences in the five labels. Let $h$ count the mate pairs contained in $a$. At each anchor outside $a$, $`d'_i=r_i`$ is one if its mate belongs to $a$, zero otherwise. Thus

```math
\sum_{i\in a}d'_i=5+2h,\qquad
\delta=\sum_{i\in a}d'_i(d'_i-1)\ge4h,\qquad
\eta=\sum_{i\in a:\ \bar i\in a}d'_i,
```

where $`\bar i`$ denotes the mate. The bound on $`\delta`$ uses $`d'_i(d'_i-1)\ge2(d'_i-1)`$.

At outer vertices $r$ counts the endpoints in $a$. Let $z$ indicate membership in $b$ and let $c$ count the members of $b$ with $r=2$. For $`r=0,1,2`$ the corresponding counts in $b$ are

```math
c-2h,\qquad 5+2h-2c,\qquad c.
```

Hereafter sums are over outer sites. We have

```math
\begin{aligned}
\sum r&=\sum q=60,\qquad \sum [r=2]=10-h,
\\ \sum \big(q(q-1)+zq\big)&=40-\delta,\qquad \sum qr=40-\eta.
\end{aligned}
```

The first line counts neighbors of the five anchors and of the five labels. For the second, apply $`A^2+A=12I+2J`$ to the indicators of $b,b$ and $a,b$. For $b,b$ the anchors contribute $`\delta`$ to the ordered pair count. For $a,b$ the direct edge term is $5+2h$ and the anchor contribution to the common-neighbor count is $`5-2h+\eta`$. The root contributes zero to both counts.

## Two pointwise bounds

Put $`I=[z=1\text{ or }r\ne q]`$ and $`L=4q-q(q-1)-zq`$. Each site with $I=1$ is missing, so $`\sum I\le t-6\le19`$. Both inequalities below hold.

```math
\begin{aligned}
6I&\ge -r+8[r=2]+L-3qr+z(2[r=0]+7[r=1]),
\\ 6I&\ge 6r-6[r=2]+L-10qr+2z[r=0].
\end{aligned}
```

For $r=0$ the common right side is $`q(5-q)+z(2-q)`$. At $r=1$ the two expressions are $`-(q-1)^2+z(7-q)`$ and $`6-q^2-5q-zq`$. At $r=2$ they are $`6-q^2-q-zq`$ and $`6-q^2-15q-zq`$. These give the inequalities directly for nonnegative integer $q$.

Summing yields

```math
\begin{aligned}
114&\ge135+2h-12c+\delta+3\eta,
\\ 114&\ge100+2h+2c+\delta+10\eta .
\end{aligned}
```

If $h=2$ then $c=4$ and the second bound fails. If $h=1$, the first requires $c=3$ and the second then forces $`\eta=0`$ and $`\delta\le6`$. But distributing seven incidences among the three unpaired anchors in $a$ costs at least ten in $`\delta`$.

Thus $h=0$ and the first bound forces $c=2$. Its right side is at least 111 so $`\sum I=19`$ and the total slack in the first pointwise inequality is at most three. Every outer site with $r=1$ and $z=0$ must have $q=1$, since otherwise its slack is at least seven. There are 40 sites with $r=1$, including a single member of $b$. As $`\sum qr=40`$, that last site also has $q=1$ and all ten sites with $r=2$ have $q=0$. All 19 missing outer sites have $I=1$. In particular the sole missing site with $r=1$ has exactly one neighbor in $b$.

Two members of $b$ have $r=0$. Choose one, $x$, nonadjacent to the sole missing site with $r=1$. Both anchor endpoints of $x$ lie outside $a$ and have positive incidence, so each is a mate of an anchor in $a$. At $x$ the identity $`A^2\mathbf1_a=12\mathbf1_a+10\mathbf1-A\mathbf1_a`$ gives a sum of ten for $r$ over the neighbors of $x$. The two anchors contribute two. No site with $r=2$ is adjacent to $x$ since those sites have $q=0$. Hence eight of its twelve outer neighbors have $r=1$ and all eight are known. This leaves at most four neighbors in $S$, contradicting the minimum degree.

This completes the proof. The derivation uses no symmetry of the graph or assumption on the lattice minimum.
