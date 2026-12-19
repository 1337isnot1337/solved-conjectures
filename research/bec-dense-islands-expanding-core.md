# Exact BEC packing with dense islands and an expanding core

**Status:** Packing theorem at the exact Bollobás–Eldridge–Catlin degree product for a mixed deterministic host class. Combines equitable independent sets with the [expanding-block placement theorem](https://github.com/1337isnot1337/solved-conjectures/blob/e58a4e8208f7fb592d83c91c057f540d56b82a26/research/bec-packing-expanding-blocks-sparse-interfaces.md). Direct written self-audit only; no independent review, Lean, priority claim or unrestricted resolution.

Use the two-hit host conditions without local clustering and the same local parameter $`\gamma_0=1/[2(\lceil4\log(2n_0)\rceil+1)]`$ on a core of order $`n_0`$. Let $`c_*>0`$ be a sufficiently small constant for the existing sparse-placement theorem in its positive-margin form, which accepts raw product up to $`(1+c_*\gamma_0^3)n_0`$ and at most $`n_0\gamma_0^6`$ forbidden entries per row and column.

## A capped source and arbitrary internal island graphs

Let H and F have n vertices with degree caps $`a\le b`$, $`a\ge(\log n)^{10}`$, $`ab\ge n/2`$, and $`(a+1)(b+1)\le n+1`$. Partition F into a core $`F_0`$ and at most a islands of size at most $`b+1`$. Put $`s=n-n_0`$ for the total island order. Suppose $`s\le c_* \gamma_0^3 n_0/2`$ and $`F_0`$ satisfies the two-hit host conditions at parameters $`(n_0,a,b)`$. Island internal graphs are arbitrary. Allow arbitrary core-to-island edges under maximum between-part degree t and $`at\le n_0\gamma_0^6`$.

If there are also edges between islands, suppose the islands admit an order in which each island receiving an edge from earlier ones has size at least $`2at`$. (No such requirement is needed when there are no between-island edges.) Then H and F pack.

Proof. Use the equitable coloring theorem of [Hajnal–Szemerédi](https://www.renyi.hu/~miki/SimSzemSurvey.pdf). It supplies at least a independent classes of size at least $`b+1`$: if the mean class size is below $`b+1`$, then $`n=(a+1)(b+1)-1`$, and there is just one shorter class. Assign each island a subset of a different large color class of the right size. There are no source edges inside an island's assigned subset. Process the islands in the prescribed order. The placement board relative to all earlier islands has at most at missing entries in any row or column, by the cap a and outer degree t. For an island receiving no such edges the board is complete. Otherwise its allowed degree is at least half its order on both sides, so Hall gives a bijection. Indeed a source set of size at most half the order has enough targets from the minimum degree; a larger source set meets every target neighborhood.

In the core the induced source has cap a, and $`ab\le n=(1+s/n_0)n_0\le (1+c_*\gamma_0^3)n_0`$. It also satisfies $`ab\ge n_0/2`$. The core's static board forbidding conflicts with the already packed islands has at most at missing entries per row and column: a source row has at most a neighbors assigned earlier, each with at most t edges into the core; the inverse counting for a target column uses at most t earlier target neighbors, each with source cap a. Apply the sparse-placement theorem on the core. Every edge between different parts was tested when the later part was packed.

For example at $`n=ab+a+b`$ with balanced growing a,b, one may plant a single island of order $`b+1`$ that is a clique minus a perfect matching (take b odd), attach its vertices by a matching to distinct core vertices below cap b, and take the core from the earlier binomial host construction with enough degree headroom. The band $`ab/n_0=1+O(1/a)`$ lies in the licensed margin. The island vertices attain b after attachment, so any a-regular source gives actual degree-product equality when its parity permits (for instance take a even and b odd of comparable size). Every small subset of the island has all its common-neighbor contributions confined to the island and its matching endpoints. This is only $`O(b)=o(\gamma_0^2n)`$, so the whole target fails the global two-hit condition, although its core satisfies it. The issue is therefore not vacuous even for connected targets.

## More large islands with equitable frugality of the source

Here is an optional larger-island transfer. Assume exact order $`n=(a+1)(b+1)-1`$ and a proper equitable $`(a+1)`$-coloring of H in which every neighborhood meets any color at most f times, with $`f\le\log n`$. This is an additional joint coloring hypothesis, not a consequence asserted here from either coloring theorem alone. Reserve any number r of islands each of order $`b+1`$, with $`r\le(1-\lambda)a`$ for some fixed positive $`\lambda`$. Let $`n_0=(a+1-r)(b+1)-1`$ and set

~~~math
a_0=\left\lceil a-r+f+10f\sqrt{a\log n}\right\rceil .
~~~

Assume $`a_0\le b`$, $`a_0\ge(\log n_0)^{10}`$ and $`a_0b\ge n_0/2`$. Require the core host conditions at $`(n_0,a_0,b)`$. If cross edges are present, retain $`at\le n_0\gamma_0^6`$. For between-island packing it suffices that $`t(\min(a,rf)+f)\le b+1`$; if there are no between-island edges this condition is unnecessary.

Choose r of the a large color classes uniformly. For each source x, with $`w_0`$ neighbors in the short class, its expected residual degree is $`(1-r/a)d_H(x)+(r/a)w_0\le a-r+f`$. The sampled weights are between zero and f. Exposing the random sample without replacement gives a conditional-range bound f by the usual transposition coupling, so the displayed deviation holds simultaneously for all vertices by Hoeffding and a union bound. For any island, a row has at most $`\min(a,rf)`$ source neighbors in earlier chosen classes, giving at most $`t\min(a,rf)`$ forbidden entries. A column has at most t earlier target neighbors, each with at most f source neighbors in the current class, giving at most tf forbidden entries. Hall still holds when these two missing degree caps sum to at most the island order: sets of size no greater than the row's guaranteed degree have enough neighbors, and larger sets exceed every column's number of forbidden sources.

Finally $`a_0=a-r+O(f\sqrt{a\log n})`$. Since $`a-r\ge\lambda a`$ and $`a\ge(\log n)^{10}`$,

~~~math
\frac{a_0 b}{n_0}\le 1+O_\lambda\!\big(f\sqrt{\log n/a}\big)
=1+o(\gamma_0^3).
~~~

The core theorem with the positive margin and static board now completes the packing. This transfer does not say that every source has the stipulated equitable frugal coloring. The [Molloy–Reed frugal-coloring theorem](https://doi.org/10.1137/1.9781611973068.12) and equitable coloring are separate inputs unless a simultaneous result is supplied.

## An unconditional source family for the many-island transfer

The simultaneous coloring hypothesis is realizable for arbitrary repeated source modules. Let B be any graph on $`b+1`$ vertices with maximum degree a, and take $`a+1`$ disjoint copies of B, deleting one vertex from one copy. On B use a $`(a+1)`$-coloring with frugality $`O(\log a/\log\log a)`$ from [Molloy–Reed](https://doi.org/10.1137/1.9781611973068.12). Cyclically permute color labels across the copies, so every color appears exactly $`b+1`$ times before the deletion. Afterwards the coloring is equitable with one class of size b, and local frugality is unchanged. Its bound is at most $`\log n`$ for large a. The remaining full copies preserve actual maximum degree a, and the source order is $`n=(a+1)(b+1)-1`$.

Consequently one may take a fixed positive fraction of full dense islands with this source class and a suitable expanding core. For example with $`a=b`$ growing, take $`r=\lfloor a/2\rfloor`$. Then $`a_0\sim a/2`$ and $`n_0\sim ab/2`$. The binomial host construction for the core has the needed strict expansion bounds with the small positive raw product margin. Taking its actual maximum degree b, or using full clique islands, gives exact global equality. This construction makes no assertion of simultaneous equitable frugality for a single arbitrary source graph.

## Audit and attribution

The equitable coloring input is classical Hajnal–Szemerédi. The core argument uses the stated sparse-placement result and Kim–Liu's earlier rotation. The audit checked the single deficient color at equality, Hall with asymmetric missing degrees, the absolute versus relative increase in the core product, and the distinction between a frugal coloring and an equitable frugal coloring. The theorem does not cover arbitrary hosts containing dense islands or resolve unrestricted BEC.
