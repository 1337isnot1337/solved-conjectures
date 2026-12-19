# When one shadow per selected vertex suffices

[Issue 1368](https://github.com/1337isnot1337/solved-conjectures/issues/1368) · [Construction](construction.md) · [Lower bound](lower.md) · [Sources and checks](audit.md)

**Partial progress on [Erdős 1013(ii)](https://www.erdosproblems.com/1013), 12 December 2026.** Write $`h(k)`$ for the least order of a triangle-free graph with chromatic number $`k`$. The conjecture is that $`h(k+1)/h(k)\to1`$. We prove a criterion using one extra vertex for each selected neighborhood, and bound from both sides the auxiliary order needed for the underlying coloring property. The criterion still needs a hypothesis on the optimal colorings of a base graph.

## Colors present on almost every test

A **test** is an independent set in a finite simple graph $`D`$. We consider an indexed family of $`Q`$ tests. A color misses a test when it does not occur on that test. Repetitions count with their indices.

Fix $`0\lt\delta\lt1/2`$. For sufficiently large $`k`$ take integers

```math
 k^\delta\le r\le k^{1-\delta},\qquad
 4096/\delta\le C\le\sqrt{\log k},\qquad
 2Cr\le Q\le k^3.
```

Logs are natural. Consider the following requirement on $`D`$ and its tests.

> In every proper coloring from $`[k]`$, there are $`r`$ distinct colors each missing fewer than $`Cr`$ tests. The missed tests can differ from color to color.

**Theorem.** The least possible number $`m`$ of vertices in a triangle-free graph with this property satisfies

```math
 kr\, k^{\delta/(1024C)}\lt m\le kr\, k^{642/C}.
 \tag{1}
```

Thus the logarithm of the factor above $`kr`$ is of order $`(\log k)/C`$, up to constants depending on $`\delta`$. The permitted number of misses can stay linear in $`r`$ with the upper exponent as small as desired by taking $`C`$ sufficiently large. The uniform range also includes $`C=\lfloor\sqrt{\log k}\rfloor`$. The [upper bound](construction.md) uses several disjoint graphs. Independent random maps assign each test an index within each graph. The [lower bound](lower.md) uses some tests as color classes, then assigns sets of tests to be missed by each remaining label.

## Application to minimum orders

Let $`G`$ be triangle-free with chromatic number $`k`$. Select a list of $`Q`$ vertices $`v_i`$, possibly with repetitions. The upper bound construction works also for $`1\le Q\lt 2Cr`$. For a proper coloring $`f:V(G)\to[k]`$ let

```math
 L_i=[k]\setminus f(N_G(v_i)),\qquad
 w_f(B)=\#\{i:L_i\subseteq B\}.
```

Each list $`L_i`$ contains the original color of $`v_i`$. Suppose that for every such $`f`$ and every $`r`$-subset $`A\subset[k]`$ there is a nonempty $`B\subseteq A`$ with

```math
 w_f(B)\gt (Cr-1)|B|.
 \tag{2}
```

Then

```math
 h(k+1)\le |V(G)|+Q+kr\,k^{642/C}.
 \tag{3}
```

Indeed take $`G,D`$ disjoint and use the $`Q`$ tests $`I_i`$ from the theorem. Add independent vertices $`x_i`$ with neighborhoods $`N_G(v_i)\cup I_i`$. This creates no triangle. In a coloring from $`[k]`$ restrict to $`f`$ on $`G`$ and take the $`r`$ colors in the theorem as $`A`$. For each $`i`$ counted by $`w_f(B)`$, the color of $`x_i`$ has to belong to $`B`$ and miss test $`i`$. This contradicts (2). Delete vertices one at a time if needed to reach chromatic number exactly $`k+1`$.

For a fixed coloring and palette, (2) is equivalent to saying that in **every** choice $`a_i\in L_i`$ at least one color of $`A`$ is used at least $`Cr`$ times. In fact, give each label of $`A`$ capacity $`Cr-1`$. Lists meeting the complement can use an outside label for free. For the other lists use Hall's marriage theorem with $`Cr-1`$ copies of each label. A failing subfamily has a union $`B`$ as in (2), and such a $`B`$ prevents a feasible choice. This equivalence is about the loads. The graph construction uses it in just the sufficient direction.

The [earlier construction](../cycles.md) pays about $`r`$ shadows per selected vertex and requires just one witness in each palette. Here, for example, $`Cr^2`$ witnesses per palette suffice with **one** shadow per selected vertex. Uneven loads can also work by (2). We have not shown that either selection criterion implies the other at the same total cost.

## Consequence of a long plateau

Suppose $`h(k+1)\ge (1+\eta)h(k)`$ along a sequence for fixed $`0\lt\eta\lt1`$. Fix an admissible constant $`C`$. By the [known order estimates](../PRIOR.md), $`h(k)=\Theta(k^2\log k)`$, and the last term in (3) is $`o(h(k))`$. On **every** minimum graph, for every list of at most $`\eta h(k)/2`$ vertices, there must then be one optimal coloring and one palette $`A`$ of size $`r`$ with

```math
 w_f(B)\le (Cr-1)|B|\quad\text{for every }B\subseteq A.
```

For a list of distinct vertices, even the full set of selected witnesses for $`A`$ must induce chromatic number $`o(r)`$. It has fewer than $`Cr^2`$ vertices, while $`h(\lceil\epsilon r\rceil)\gg_\epsilon r^2\log r`$ for every fixed $`\epsilon>0`$. The remaining question is whether such an escape is possible for every small selection. Neither (1) nor (3) decides the consecutive-ratio limit.
