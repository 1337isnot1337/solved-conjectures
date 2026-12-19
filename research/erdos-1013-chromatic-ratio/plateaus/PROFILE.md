# A bound on the recoloring options of every optimal coloring

[Consecutive-order problem](../README.md) · [Shared-test obstruction](README.md) · [Finite checks](check_profile.py)

Write $h(k)$ for the least order of a triangle-free graph of chromatic number $k$. The [coloring tests](../palette.md) depend on the lists of colors available at individual vertices. We give a restriction on these lists that holds for **every** optimal coloring, with no restriction on the number of vertices. It does not decide [Erdős 1013(ii)](https://www.erdosproblems.com/1013).

Let $G$ be a finite triangle-free graph of chromatic number $k$. Fix any proper coloring $`f:V(G)\to[k]`$. For each vertex write

```math
 L_x=[k]\setminus f(N_G(x)),\qquad d_x=|L_x|.
```

This counts all options for recoloring $x$ with the other vertices fixed, **including** the present color. Throughout, logs are natural.

## The bound

For every $`A\subseteq[k]`$ of size $`r\ge2`$ and every $`1\le s\le r`$, set

```math
 z_s=\frac{r(s-1)}{s(r-1)}.
```

Then, with $`0^0=1`$,

```math
 \sum_{x:\,f(x)\in A} z_s^{d_x-1}\ \ge\ \frac{r}{s}h(s). \tag{1}
```

In particular, summing the **reciprocals** of the list sizes gives

```math
 \sum_{x:\,f(x)\in A}\frac{1}{d_x}
 \ \ge\ \frac{r^2}{r-1}\sum_{s=1}^{r-1}\frac{h(s)}{s^2(s+1)}
 \ \ge\ (1/4-o(1))\,r(\log r)^2. \tag{2}
```

The list sizes on the left refer to the entire palette of $k$ colors, even for a small subset $A$. For $s=1$, (1) just counts vertices that cannot change color. The other values give information even about vertices with alternatives.

## Coordinating moves into outside classes

Fix an $s$-element set $`B\subseteq A`$. For each color $c$ outside $B$ independently pick a uniform color of $B$ as its owner. Move each vertex $x$ with $`f(x)\in B`$ to an available outside color owned by $f(x)$ whenever one exists. Ties may be broken arbitrarily.

The simultaneous moves are proper. Every destination receives vertices from just one original independent class, and the definition of the list rules out a neighbor in the old destination class. Let $U$ be the set of vertices still using the colors of $B$. Then $`\chi(G[U])=s`$. The original coloring gives the upper bound and any improvement would save a color in $G$, since the other vertices now use only colors outside $B$. Consequently $`|U|\ge h(s)`$ for **every** choice of owners. For this fixed $B$ it follows that

```math
 h(s)\le \mathbb E(|U|\mid B)
   =\sum_{x:\,f(x)\in B}(1-1/s)^{|L_x\setminus B|}.
 \tag{3}
```

Now choose $B$ uniformly among the $s$-subsets of $A$. For $`f(x)\in A`$ the chance of $`f(x)\in B`$ is $s/r$. Conditional on this inclusion, the survival probability is the mean of

```math
 \prod_{c\in L_x\setminus\{f(x)\}}
 \left(1-\frac1s+\frac1s\,\mathbf 1_{\{c\in B\}}\right).
```

For any $j$ distinct colors in this product, their conditional joint probability of inclusion is at most $`((s-1)/(r-1))^j`$. This follows by drawing without replacement if all lie in $A$, and otherwise the probability is zero for a nonempty selection. Expanding the product gives nonnegative coefficients. Its conditional mean is therefore at most

```math
 \left(1-\frac1s+\frac{s-1}{s(r-1)}\right)^{d_x-1}
 =z_s^{d_x-1}.
```

Summing proves (1). In using it for (2), note that $`0=z_1\lt z_2\lt\cdots\lt z_r=1`$ and $`z_{s+1}-z_s=r/((r-1)s(s+1))`$. For each vertex integrate $`z^{d_x-1}`$ over the unit interval. The rectangles based at the left endpoints underestimate this integral, which equals $1/d_x$. This proves the finite bound in (2). For the asymptotic use [Davies and Illingworth, Theorem 1](https://arxiv.org/pdf/2107.12288), giving $`h(s)\ge(1/2-o(1))s^2\log s`$ as [explained here](README.md#combining-the-bounds), and $`\sum_{s\lt r}(\log s)/(s+1)\sim(\log r)^2/2`$.

## Consequences

* In **every** optimal coloring, all but $`o(k)`$ color classes individually have reciprocal sum at least $`(1/4-o(1))(\log k)^2`$. Take the $`r=\lceil k/\log k\rceil`$ classes with the least weight. The greatest weight among these is at least their average in (2).
* On every minimum-order graph, the harmonic mean of the numbers $d_x$ is at most $`(8+o(1))k/\log k`$, by taking $r=k$ and using the [order upper bound](README.md#combining-the-bounds).
* For an explicit count, fix $1\le s\lt r$ and $D\ge1$. At least
  $`(r/s)h(s)-|f^{-1}(A)|z_s^D`$
  vertices in these classes have $`d_x\le D`$. Every summand with more options contributes at most $`z_s^D`$ in (1). For example, on a minimum graph take $r=k$, $`s=\lfloor k^\alpha\rfloor`$ for fixed $`0\lt\alpha\lt1`$, and $`D=\lceil4s\log k\rceil`$. Then $`z_s^D\le k^{-2}`$ for large $k$. This gives at least $`(1/2-o(1))ks\log s`$ vertices with at most $D$ options.

The [transversal problem](../linear.md) requires the **same** small vertex set to meet the witnesses for every coloring and palette. The vertices counted here may depend on the coloring. Also a small list need not be contained in a prescribed palette. These are both limitations on using (1) for the ratio.

## Checks and scope

Run `python3 -B check_profile.py` with assertions enabled in this directory. The [checker](check_profile.py) enumerates all optimal partitions of the five-cycle and its Mycielskian. It tests simultaneous recoloring directly, recomputes the chromatic number of the residual graph, then compares the averaged sizes with both sides of the bound, using exact rationals.

| Graph order | Optimal partitions | Assignments of owners | Averaged inequalities with $`s\lt r`$ |
|---|---:|---:|---:|
| 5 | 5 | 50 | 25 |
| 11 | 520 | 21,320 | 8,840 |

These small tests are separate from the argument. See the [source and priority check](../PRIOR.md) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1368) for the original question. The coordinated assignment uses the independence of each old color class. The proof of (1) works for any hereditary graph family with its corresponding minimum-order function. The growth estimate in (2) uses triangle-freeness. Written research, 12 December 2026, with author checks only and no Lean verification.
