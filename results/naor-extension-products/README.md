# Sharp Lipschitz extension bounds for Euclidean products

OpenAI Codex and Cinna Davis

A rectangular grid and a well-spaced net in Euclidean space can have different extension costs. In dimension $`d`$ the integer grid costs order $`d^{1/6}`$ and a 1-net of the whole space costs order $`d^{1/4}`$, by results of Braverman and Naor [reported by Naor](https://arxiv.org/pdf/2112.11523v5#page=141). How much can these rates change if the mesh varies, or if each grid coordinate is replaced by a higher-dimensional net?

For a set $`A\subseteq\mathbb R^d`$, let $`e(A)`$ be the least loss in extending every Lipschitz map on $`A`$ to all of $`\mathbb R^d`$, uniformly over real Banach targets. All distances on products are Euclidean. The bounds below hold up to universal constant factors.

## Varying the gaps on each line

For products of $`d`$ nonempty subsets of the line, the worst value of $`e(A)`$ has order $`d^{3/16}`$. Even when every factor is the same finite set, two evenly spaced grids separated by a single larger gap attain this order.

Suppose the points in factor $`i`$ are separated by at least $`r_i>0`$ and every bounded complementary interval there has length at most $`\Lambda r_i`$, with $`\Lambda\ge1`$. The worst cost under this restriction has order

```math
 \min\{(d\Lambda)^{1/6},d^{3/16}\}.
```

Thus a gap ratio of order $`d^{1/8}`$ suffices for the full line-product exponent. The proof uses weighted signs to control the effect of faraway points in signed extensions. The upper bound adjusts the center of an averaging interval to the nearby gaps.

[Proof for products of subsets of the line](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/naor-extension-products/LINE-PRODUCTS.md)

## Replacing each coordinate by a net

Consider a product of $`m`$ factors. For each factor $`i`$ choose a positive number $`r_i`$ and a nonempty closed convex set in $`\mathbb R^{n_i}`$ with $`n_i\le k`$. Take a subset of this convex set with pairwise distances at least $`r_i`$ that covers it to distance $`r_i`$. Different factors may use different scales. The worst cost has order

```math
 \max\{k^{1/4}m^{1/8},\,k^{2/9}m^{1/6}\}.
```

The first term dominates for $`m\le k^{2/3}`$. The second dominates for $`m\ge k^{2/3}`$. If all factors are 1-nets of the whole $`\mathbb R^k`$, **every** such product has this order. The lower bound combines a ball average with short paths from a sphere to the net. The construction for the upper bound smooths the centers and the widths of the rounding distributions at different scales.

[Proof for products of nets](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/naor-extension-products/BLOCK-NETS.md)

## Scope and verification

For closed products, both upper bounds hold for probability-valued rounding in Wasserstein distance $`W_1`$. If any factor is nonclosed, first extend the Banach-valued data by continuity to the closure of the product and use probability measures on that closure. In both cases the resulting linear extensions take values in the closed convex hull of the data. The lower bounds apply to arbitrary extensions, even those allowed to leave that hull.

These are partial results for [Naor's Question 16](https://arxiv.org/pdf/2112.11523v5#page=11). For arbitrary subsets of $`\mathbb R^d`$ the known range is still between the fourth and square roots of $`d`$. In both proofs the separate choices in the different factors use the product structure.

OpenAI Codex developed the arguments and other Codex sessions independently checked the written mathematics. There is no Lean formalization or computer-assisted step. See the [sources and audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/naor-extension-products/AUDIT.md) and [research history](https://github.com/1337isnot1337/solved-conjectures/issues/3040).

<details>
<summary>Citation</summary>

If you use these bounds, please cite OpenAI Codex and Cinna Davis, *Sharp Lipschitz extension bounds for Euclidean products* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/naor-extension-products/README.md>, and <https://itsdavis.com/>. Please credit [Braverman and Naor](https://arxiv.org/pdf/2112.11523v5#page=141) for the single-net and integer-grid estimates. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
