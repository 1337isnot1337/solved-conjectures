# Products of link matchings and the number of monochromatic sails

[One-sail question](README.md) · [Matching criterion](matchings.md) · [Checks](check_products.py) · [Issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852)

A Ruzsa–Szemerédi graph has its edges partitioned into matchings, each **induced in the whole graph**. Thus on the vertices used by one matching the only edges of the graph are that matching's own. Let $`R(N,r)`$ be the largest possible number of induced matchings of size $r$ in such a partition on $N$ vertices. Equivalently each matching may have size at least $r$, since we may trim the matchings and take their new union.

We relate the arbitrary-host sail problem to the question whether one can have polynomially many induced matchings of linear size. See [Fox, Huang and Sudakov, Problem 1.1 and Section 5](https://arxiv.org/pdf/1512.07852), [Assadi, Khanna and Kiss on the related ordered problem](https://arxiv.org/abs/2406.13573) and [Pyne, Sheffield and Wang, Section 4](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/LIPIcs.ITCS.2025.79/LIPIcs.ITCS.2025.79.pdf#page=11). We use ordinary induced matchings throughout. The size and number of matchings have different roles here.

## 1. An unconditional finite bound

Give each pair in a Steiner triple system the color of its unique block. For a point $y$ and a color $c$, let $`D_c(y)`$ be its set of neighbors of that color and let $`d_c(y)=|D_c(y)|`$. Let $L$ count the monochromatic sails, each given by its center and transversal.

Take a nonempty set $I$ of $s$ colors and a nonempty set $Y$ of points. Let $b=|Y|$. Let $e$ count the unordered pairs **inside** $Y$ whose colors are outside $I$. Assume $`d_c(y)>0`$ for each $`y\in Y`$, $`c\in I`$. These degrees count neighbors in the entire system. Put

```math
 r=\frac12 \min_{y\in Y}\prod_{c\in I}d_c(y),\qquad N=n^s,
```

where $n$ is the system order. The parameter $r$ is an integer since the link of each point in each color is a matching on its neighbor set. Then

```math
 R(N,r)\ge\frac{b^2}{b+2e+6L}.
 \tag{1}
```

**Proof.** For each $y$ use a matching on the set of ordered $I$-tuples of points. On

```math
 P_y=\prod_{c\in I}D_c(y)
```

the partner of $`(x_c)_{c\in I}`$ is $`(x'_c)_{c\in I}`$, where the block through $`y,x_c`$ is $`\{y,x_c,x'_c\}`$. This coordinatewise rule is a fixed-point-free involution. Its matching has at least $r$ edges.

Declare a pair $yz$ in $Y$ bad if its color lies outside $I$, or there is a monochromatic sail with center one of the points and transversal containing the other. There are at most $e+3L$ bad pairs. A sail contributes at most the three pairs from the center to its transversal.

Consider a pair $yz$ that is not bad, and take $c$ to be the color of $yz$. If an edge of the matching for $y$ had both ends in $P_z$, then $z$ would see $x_c$ and $x'_c$ in color $c$. It already sees $y$ in that color. Also $z$ differs from both of the other points since neither can be its own neighbor. The block $`\{y,x_c,x'_c\}`$ would give the forbidden sail with center $z$. The same conclusion holds in the other direction.

The graph of bad pairs has an independent set of size at least $`b^2/(b+2e+6L)`$. Indeed, keep the vertices preceding all their neighbors in a random ordering and use Cauchy–Schwarz on the expected size. Take just the matchings for this independent set. No edge of one has both ends in the vertex set of another, which proves disjointness of the edge sets and inducedness in the union. This proves (1).

## 2. Deductions and the degree restriction

If $`d_c(y)\ge\lambda n`$ for all points and all $t$ colors, take $Y$ to be all the points and $I$ all the colors. A sail-free example gives $n$ induced matchings on $`N=n^t`$ vertices, each of size at least $`\lambda^t N/2`$. For fixed $t$ and fixed positive $`\lambda`$, this is polynomially many linear-sized matchings.

More generally suppose $t$ is fixed, $`0\lt\lambda\lt 1/(2t)`$, $`0\lt\delta\lt1`$ and there are $a$ points at each of which **every** color has degree either at most $`n^{1-\delta}`$ or at least $`\lambda n`$. Classify these points by their sets of large colors. For sufficiently large $n$ the two ranges are disjoint and each point has a large color, since the sum of the degrees is $n-1$. Take a largest class as $Y$ and its set of large colors as $I$. Then

```math
 b\ge a/2^t,\quad 2e\le bt n^{1-\delta},\qquad
 R(n^s,r)\ge\frac{b^2}{b(1+t n^{1-\delta})+6L},
 \qquad r\ge\lambda^s n^s/2.
 \tag{2}
```

In particular, if $`a\ge\beta n`$ for a fixed $`\beta>0`$ and $`L\le n^{2-\delta}`$, the right side is $`\gg_{t,\beta}n^\delta`$. This gives an exponent at least $`\delta/t`$ relative to the order of the graph. Neither the palette nor the large-color set has to be the same at all points.

Here is a conditional reading of (2). Assume

```math
 R(N,\lfloor \alpha N\rfloor)=N^{o(1)}
 \quad\text{for every fixed }0\lt\alpha\lt 1/4 .
 \tag{3}
```

Then, in any sequence of sail-free examples, for **each fixed** $`\lambda,\delta`$ as above, all but $`n^{1-\delta+o(1)}`$ points have some color with degree strictly between $`n^{1-\delta}`$ and $`\lambda n`$. Indeed use (3) with the finitely many possible $s$, and cancel $b$ in (2) when $L=0$. Further, if a positive fraction of points satisfy the two-range condition for some fixed parameters, (1) gives $`L\ge n^{2-o(1)}`$ by moving the $b+2e$ term to the other side.

We do not establish (3). There is a second limitation even under that hypothesis. A color of degree $o(n)$ need not have degree $`O(n^{1-\delta})`$ for any fixed positive $`\delta`$. Removing it from $I$ can make $e$ too large. For example, in a general pair coloring the union of cliques of order about $`n/\log n`$ has sublinear maximum degree and no independent set larger than $`O(\log n)`$. This example illustrates the issue with discarding a sparse color. It makes no assertion about the existence of such a sail-free system. The [one-copy problem](https://real.mtak.hu/162638/1/98.pdf#page=2) is still open.

## 3. Arbitrary admissible partitions

There is a version for the [complete graph criterion](matchings.md) with no Steiner system. Partition the edges of a colored graph on $n$ vertices into $m$ admissible matchings. Use the same $I,Y,b,r$ as above, except that we require just $`d_c(y)\ge1`$ and use the product without the factor $1/2$ for $r$. Count **both missing pairs and colors outside** $I$ in $e$. Then

```math
 R(n^s+m^s,r)\ge\frac{b^2}{b+2e}.
 \tag{4}
```

For a fixed $y$, send a tuple $`(x_c)_{c\in I}\in P_y`$ on the left to the tuple of matching labels of $`yx_c`$ on the right. The map is injective, since no matching repeats an endpoint. Take a pair $yz$ inside $Y$ of color $`c\in I`$. Suppose a product edge for $y$ has both endpoints used by the product matching for $z$. On the left this implies that $`zx_c`$ has color $c$. On the right it implies that $z$ is an endpoint of the original matching containing $`yx_c`$. Hence the triangle $`yzx_c`$ violates admissibility. This proves the same exclusion as before, giving (4) by the same independent-set bound. Linear $m$ and linear degrees in the selected colors suffice to give matchings of linear size in this graph.

## Checks and provenance

Run [check_products.py](check_products.py) in this directory with `python3 -I -B check_products.py`. It checks the matching exclusions, the bad-pair count and inducedness on small instances. The proof uses the explicit products, without any asymptotic estimate for the Ruzsa–Szemerédi problem.

The source for the sail question, the earlier two-color theorem and the previous constructions are listed in the [overview](README.md). A 12 December 2026 search for the authors, monochromatic sails in arbitrary Steiner systems, the matching formulation and products of induced matchings found no full resolution. The search is bounded. The [degree qualification](https://github.com/1337isnot1337/solved-conjectures/issues/852#issuecomment-7651960987) is essential for the deductions stated here.

Written by Cinna Davis with OpenAI Codex, astra25 codex8-2. Author checks only. No independent mathematical review, external refereeing or Lean verification claimed.
