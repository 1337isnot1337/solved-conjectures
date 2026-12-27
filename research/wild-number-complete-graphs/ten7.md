# Seven collisions with one exception when there are seven ordinary vertices

For the [ten-deletion theorem](ten.md), let $`O,E`$ partition the vertices of a one-factorization of $`K_{16}`$, with $`|O|=7`$ and $`|E|=9`$. Assume every ordinary deletion fails to win. Use the same local tests and initial bounds as in [the eight-ordinary case](one7.md). A six-set with at most two exceptions has weight at least two. A seven-set with at most two exceptions has weight at least seven, and $`W(O)\ge 8`$.

**Conclusion.** Every seven-set with exactly one exception has weight at least eight. Every ordinary six-set has weight at least three.

## Choice of base

A base $`B`$ has weight seven, six ordinary vertices and one exception $`p`$. Call a six-set tight if it has weight two and one exception. The ten extensions of any six-set of weight two have total weight 72 by the [extension identity](one7.md#three-cases).

0. If an ordinary six-set of weight two exists, the lower bounds on its extensions sum to $`8+9\cdot 7=71`$. At least eight exceptional extensions are bases. Among all bases with $`W(B-p)=2`$ maximize the number of tight subsets.
1. Otherwise every ordinary six-set has weight at least three. If a base containing a tight subset exists, maximize the number of tight subsets over all bases.
2. In the remaining case every deletion of every base has weight at least three. The seven deletion weights sum to $`3W(B)=21`$, so all are three.

The last case allows tight six-sets elsewhere. In fact, once bases have been excluded a tight six-set would have two ordinary extensions of weight eight and eight exceptional extensions of weight seven, since those lower bounds already sum to 72.

## Changes to the search

Use [the base and star enumeration](one7.md#bases-and-stars) with just **one ordinary and eight exceptional exterior centres**. The total increment remains 77. A pair of ordinary centres is impossible. Use the nine-set lower bounds 26 for a mixed pair and 24 for two exceptional centres. In both stages 1 and 2 require weight at least three only for ordinary six-sets, and keep the comparison with the maximum number of tight subsets whenever a replacement is another base.

At each tight deletion $`B-i`$ retain the charge $`W(B-i+x)-7`$ for an exterior centre $`x`$, with budget two. At the ordinary deletion $`B-p`$ in stage 0 instead charge
```math
 W(B-p+x)-7-\mathbf 1_{x\in O}.
```
These charges are nonnegative, with total one. The omitted extension by $`p`$ itself has charge zero. Thus the charge at this position is at most one on each star and on every partial selection. In the three-bit field for this position add two to detect an excess by the high bit. Other positions use the existing offset of one. Neither addition can carry into another field.

The [covering argument](one7.md#covering-the-remaining-spokes) uses the new role counts and the remaining charge allowance at any weight-two deletion, including $`B-p`$ when available. The [local split calculation](one7.md#split-calculation) is unchanged.

## Replay

The default compilation of [one7.cpp](one7.cpp) uses eight ordinary vertices. For seven ordinary vertices use the compile-time parameter below. Run from the repository root with C++20 and assertions enabled. As before, two optional indices after the stage restrict the run to a half-open range of representative indices, starting at zero.

```sh
set -e
dir=research/wild-number-complete-graphs
work=$(mktemp -d)
c++ -std=c++20 -O3 -march=native -DORDINARY_COUNT=7 "$dir/one7.cpp" -o "$work/ten7"
for stage in 0 1 2
do
    "$work/ten7" "$stage"
done
```

| Stage | Presentations | Representatives | Low stars | Ordinary stars of increment nine | Exceptional stars of increment nine | Survivors |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 66,221 | 18,951 | 15,922,298 | 32,744,655 | 41,593,158 | 0 |
| 1 | 333,312 | 43,711 | 40,929,900 | 51,578,806 | 156,744,356 | 0 |
| 2 | 1,848 | 394 | 277,240 | 84,628 | 735,824 | 0 |

[WildNineOneSeven.lean](WildNineOneSeven.lean) proves the common base selection and covering argument. [WildTenOneSeven.lean](WildTenOneSeven.lean) proves the charge totals and the seven-set bound conditional on `TenOneSevenTest`. That hypothesis covers the external finite search, including the symmetry reduction and local tests. All 63,056 representatives were excluded, covering the three choices of base.
