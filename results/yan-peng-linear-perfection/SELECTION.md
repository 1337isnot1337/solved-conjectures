# Selecting stars and crossing the integer threshold

[Sampling](ROUNDING.md) · [Spanning lemma](NEAR.md) · [Exact reduction](EXACT.md)

We continue with [the sampled units](ROUNDING.md). All deterministic estimates below concern outcomes in $`\mathcal G`$. For a variable defined on this event use $`\mathbb E_{\mathcal G}`$ for the integral over the event, **without dividing** by its probability. Our goal is to select at least $`t`$ colors, with the number of prescribed edges and the number of excess colors both $`o(t)`$.

For each entry take its number of ordered completions to missing tuples of entries from distinct units, divided by $`t^{r-2}`$. The sum of these numbers over entries is $`Y`$. Delete a whole unit if any of its entries exceeds a large constant $`C`$. Write $`N`$ for the number deleted, so

```math
N\le Y/C,\qquad \mathbb E_{\mathcal G}N\le K_5 R/C.
\qquad (1)
```

Start with one color per surviving unit. We may change which entry represents a unit. Let $`g`$ be the number of additional colors obtained below, so the final count is $`n+Z-N+g`$. Throughout, whenever two entries of a unit are used, either the first method's pair condition holds or the entries are used together on a designated edge.

## 1. Cells with a pair of positive fixed completion probability

For $`D_+\ge D/2`$, take the first two entries in every surviving cell counted by $`X_+`$. We have $`g\ge X_+-N`$ and $`g=o(t)`$. There are no designated edges. If $`\delta`$ was chosen small enough that $`\alpha/(2M^2\delta)\ge4`$, then

```math
\mathbb E_{\mathcal G}(g-N)\ge 4D-2K_5R/C-o(R).
\qquad (2)
```

## 2. Many very weak pairs

For $`D_->D/2`$ write $`X=X_-`$. Consider the ordered edges counted by $`X`$, with their first two slots called the source pair. In counting incidences keep the ordering and the sampled slot labels. All counts of edges in the next estimates are divided by $`t^{r-2}`$.

Here are elementary bounds with constants depending only on $`r`$. Each unit has at most $`r`$ slots, and the total number of slots is at most $`2rt`$ for large $`t`$.

* Each unit occurs in at most $`K_7`$ normalized edges. Fixing the source leaves $`r-2`$ free slots. Fixing a nonsource slot leaves $`O_r(t)`$ choices for the source pair and $`r-3`$ free slots.
* For a set of $`h`$ units the number of normalized edges with **at least two nonsource slots** in that set is at most $`K_7 h^2/t`$. For $`r=3`$ this is zero. Otherwise choose the source pair and the two slots, leaving $`r-4`$ free slots. The two slots may belong to the same unit.
* By the sampling event each unit occurs as source in at most $`K_6\nu`$ normalized edges.

Fix a small constant $`\zeta>0`$. Mark every unit with an entry exceeding $`\lambda`$ in the normalized missing count above, and also every unit occurring in more than $`\zeta`$ normalized edges counted by $`X`$. Here $`0\lt\lambda<C`$ is the leaf constant requested by [the spanning lemma](NEAR.md) for the second method. The number $`h`$ marked satisfies

```math
h\le Y/\lambda+rX/\zeta=o(t).
\qquad (3)
```

Discard edges using deleted units, having a marked source or having two or more marked nonsource slots. The normalized number remaining is at least

```math
X-K_7 N-K_6\nu h-K_7 h^2/t .
\qquad (4)
```

Every remaining edge has at most one marked slot. For each marked unit keep a single representative maximizing the number of these edges using it, and discard any edges using its other entries. At least a $`1/r`$ fraction of the count survives, since these choices act on disjoint families of edges.

Greedily select an edge, then remove all edges meeting it in **any unmarked unit**. Each selection removes normalized count at most $`r\zeta`$, including itself because it has an unmarked source. This gives at least (4) divided by $`r^2\zeta`$ selected edges, with a negative lower bound harmless. They form disjoint stars. In an edge with a marked representative use that color as center, and in a disjoint edge without one use any center. All leaves come from unmarked units. Use all entries of each selected edge, with one representative for each remaining unit. No color repeats within an edge because it is a host edge. Shared units between edges use just their common center. Each edge adds at least one color beyond the initial one per unit since its two source entries are distinct and its source belongs to no other selected edge.

We may stop after $`\lceil X/(r^2\zeta)\rceil`$ selections, preserving the lower bound. Hence the number selected and $`g`$ are $`o(t)`$. Since $`\mathbb E_{\mathcal G} h=O_{r,\lambda,\zeta}(R)`$ by (3) and the sampling bounds, the uniform $`o(t)`$ bound in (3) gives $`\mathbb E_{\mathcal G} h^2/t=o(R)`$. Consequently

```math
\mathbb E_{\mathcal G}(g-N)
\ge
\frac{c_0D}{2r^2\zeta}
-\left(1+\frac{K_7}{r^2\zeta}\right)\frac{K_5 R}{C}
-\frac{K_6\nu}{r^2\zeta}
  \left(\frac{K_5}{\lambda}+\frac{K_8}{\zeta}\right)R
-o(R)
\qquad (5)
```

where $`K_8`$ depends only on $`r`$, using the upper bound on $`r\mathbb E X`$.

## 3. Order of choices

The parameters controlling losses can be chosen as follows.

1. Take $`\delta`$ as in Section 1 and choose the separation $`\beta`$ from the cell construction, decreasing the construction radius if necessary so $`\beta<\eta/10`$. Here $`\eta=a^2/4`$ is from the clock estimate. Fix $`\zeta`$ so that $`c_0/(2r^2\zeta)\ge4`$.
2. Make $`C`$ large so the coefficients of $`R/C`$ in (2), (5) cost less than $`\eta/20`$ after division by $`C`$.
3. For the second method the pair bound needed outside designated edges is $`\kappa=c_1\beta/2`$. Fix the corresponding $`\lambda`$ from the spanning lemma for this $`C`$ and the edge-density lower bound $`c`$ of the pattern. Decrease $`\lambda`$ below $`C`$ if necessary.
4. Only now choose $`0\lt\nu<\delta`$ so small that the coefficient involving $`\nu`$ in (5) costs less than $`\eta/20`$. For the first method use the spanning lemma with $`\kappa=c_1\min(\nu,\beta)/2`$. Its leaf bound is immaterial since it has no stars.

This separation into two methods avoids assuming any quantitative dependence of the spanning lemma on its parameters. Both give

```math
\mathbb E_{\mathcal G}(g-N)\ge4D-\eta R/10-o(R).
\qquad (6)
```

## 4. The integer step

The integral over $`\mathcal G`$ of the number of selected colors minus $`t-1`$ is at least

```math
l+2s-Q+\eta s+4D-\eta R/10-o(R).
```

Indeed $`|l|=O(R)`$, so the loss in integrating the constant over this event is $`o(R)`$. When $`l\ge0`$ this is positive by $`Q\le s`$ and $`R>0`$. When $`l<0`$ use (2) and (3) of [the sampling proof](ROUNDING.md) to bound $`l+2s-Q+D`$ below by $`-\beta Q-o(R)`$. Now $`R=s+D`$ and $`\beta<\eta/10`$, so once again the integral is positive. Therefore some good outcome selects at least $`t`$ colors, even if the surplus in the integral tends to zero.

Discard excess colors from single units outside all designated edges and outside any doubled cells. This is possible since only $`o(t)`$ colors need discarding and only $`o(t)`$ are protected. We verify the hypotheses of [the spanning lemma](NEAR.md) for the induced host on the remaining $`t`$ colors.

* All but $`o(t)`$ first cell entries remain, since only $`o(t)`$ units were deleted or changed. Hence the completion bounds of the sampling event lose $`o(t^{r-2})`$ per pair. Outside a designated edge, pairs have $`h\ge\beta`$ in the second method and $`h\ge\min(\beta,\nu)`$ in the first.
* In the second method missing tuples not exempted by the designated edges use distinct units. In the first method a missing tuple can contain the two entries of a doubled cell. Such tuples contribute at most $`O_r(g t^{r-2})=o(t^{r-1})`$ in total and at most $`O_r(t^{r-2})`$ completions at any color, by fixing a pair containing that color or one of the $`g`$ other pairs. For this method increase the spanning lemma's degree constant from $`C`$ to $`C+O_r(1)`$ as needed. There are no leaves in this application.
* For the tuples using distinct units, (1) and the deletion rule give the vertex bounds, and the leaf bound follows from the marking rule. Their number is at most $`Y t^{r-2}=o(t^{r-1})`$.

The spanning lemma now embeds the pattern in the original host. $`\square`$
