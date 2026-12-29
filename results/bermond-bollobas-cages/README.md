# Fixed-degree Moore bounds for girth and diameter

[All girths and diameters](all-girths/PROOF.md) · [Exponential bounds on a progression](PROOF.md) · [Sources for BB3](all-girths/REVIEW.md) · [Sources for BB2](SOURCES.md)

**At any fixed degree of at least three, the gap from the Moore bound tends to infinity.** This gives negative answers to [Eze and Jajcay's BB2 and BB3](https://ejgta.org/index.php/ejgta/article/download/2325/pdf_352#page=4). Even a carefully chosen infinite sequence of girths cannot keep the excess bounded.

Put $`z=d-1`$, $`T_h=1+z+\cdots+z^{h-1}`$ and $`M_h=1+dT_h`$. For fixed $`d\ge3`$, the following gaps all tend to infinity with $`h`$.

| Graph of order $`n`$ | Gap |
| --- | --- |
| Minimum degree $`d`$ or more and girth at least $`2h+1`$ | $`n-M_h`$ |
| Minimum degree $`d`$ or more and girth at least $`2h`$ | $`n-2T_h`$ |
| Maximum degree at most $`d`$ and diameter at most $`h`$ | $`M_h-n`$ |
| Bipartite, maximum degree at most $`d`$ and diameter at most $`h`$ | $`2T_h-n`$ |

The [proof for all girths](all-girths/PROOF.md) controls the multiplicity of individual adjacency eigenvalues by studying a second integer matrix that records errors in short walk counts. Its two main lemmas concern [commuting matrices on trees](all-girths/TREES.md) and [atoms of spectral laws](all-girths/POLYNOMIALS.md).

**Even girth under additional hypotheses.** Write $`M`$ for the Moore bound at degree $`d`$ and even girth $`g`$. [Du Preez, Lemma 3.3](https://arxiv.org/pdf/2407.10556#page=5) gives $`n\ge(q/g)M`$ when the longest isometric cycle has length $`q>3g-3`$. [Filipovski, Theorem 2](https://arxiv.org/pdf/2612.29653#page=2), submitted on 17 December, gives $`n\ge(h_{\rm odd}/g)M`$ for a nonbipartite graph with shortest odd cycle of length $`h_{\rm odd}`$. This implies excess at least $`M/g`$. The fixed-degree statement above also includes bipartite graphs with short isometric cycles.

There is also a quantitative result. When $`h`$ is a sufficiently large multiple of 257, the even-girth and bipartite diameter gaps are at least $`z^{h/2048}`$. The [original BB2 proof](PROOF.md) uses a fixed cyclotomic factor and gives this stronger rate on its progression.

**Verification.** Written arguments and reproducible finite checks for [BB3](all-girths/check.py) and [BB2](check.py). The progression proof had a second Codex check. The all-girth proof is self-checked. Neither has external refereeing.

## Lean verification

The [progression theorem](../../lean/Conjectures/CageMassResult.lean) verifies the exponential bound for every fixed degree at least three when h is a sufficiently large multiple of 257. It applies to minimum degree and girth at least 2h, and to maximum degree and diameter at most h in bipartite graphs. The [consequence for BB2](../../lean/Conjectures/CageMassEnd.lean) shows that for every fixed additive constant there are arbitrarily large girths $`2h`$, with $`257\mid h`$, for which the excess exceeds that constant.

The Lean proof tests the [spectral mass](../../lean/Conjectures/CageMassCount.lean) near the 256 selected path roots. A [finite polynomial estimate](../../lean/Conjectures/CageLogResult.lean) bounds the logarithm in place of the integral in the written proof. [Paired multiplicities](../../lean/Conjectures/CagePrimeResult.lean) control the exact roots. The bounds for arbitrary girths and diameters, including BB3, still rely on the written proof.

If you use this result, please credit the authors and cite [Cinna Davis’s project](https://itsdavis.com/) and the [all-girth proof](all-girths/PROOF.md) or [progression proof](PROOF.md) you used. Please credit [Eze and Jajcay](https://doi.org/10.5614/ejgta.2026.14.1.9) for the questions. For author context see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
