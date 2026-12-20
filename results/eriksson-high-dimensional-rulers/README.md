# The sharp limit for high-dimensional sparse rulers

How many points must a box contain so that their differences include **every** integer displacement across the box?

For a box $`\{0,\ldots,N\}^d`$ let the minimum be $`F_d(N)`$ and set $`c_d=\lim_{N\to\infty}F_d(N)/N^{d/2}`$. The answer to [Lluis Eriksson's Conjecture 4.3](https://airr.science/papers/ARR-2026-4XQ0BJWKA39NQRY9/versions/v1/) is

```math
\lim_{d\to\infty}\frac{c_d}{2^{d/2}}=\sqrt 2,\qquad
0\le\sqrt 2-\frac{c_d}{2^{d/2}}\le\sqrt 2\,e^{-d/7682400}.
```

The same leading factor holds even when the points can lie anywhere in real space. The lower bound counts triangles in a graph with one chosen pair for each difference. Conditioning on a few bits of information makes the three vertices nearly independent for a suitable test in each coordinate. A negative Fourier coefficient then forces the number of triangles to be exponentially small as a fraction of all triples.

The first increase is already strict. In the plane $`c_2^2>4.88`$, while $`2c_1^2\le4.875`$ by [Eriksson's one-dimensional upper bound](https://airr.science/papers/ARR-2026-10K61V251K9NX9NG/). The planar proof follows a single complex zero through a half-turn. It answers the separate question at the start of Section 5 of the same paper on high-dimensional rulers.

[High-dimensional proof](PROOF.md) · [Strict planar inequality](PLANAR.md) · [Supplementary lower bound on the gap](gap.md) · [Source and verification record](REVIEW.md) · [Finite checks](verify.py)

The main proof is discrete. The supplementary bound in the opposite direction uses the continuous transfer in Eriksson's preprint. The exact constant at dimension one in [Erdős problem 170](https://www.erdosproblems.com/170) remains outside this result.

**Verification.** Written proof with finite cross-checks. No independent review or external refereeing.

**Lean status:** partial. [`ErikssonHighDimensionalRulers.lean`](../../lean/Conjectures/ErikssonHighDimensionalRulers.lean) proves the main lower bound with no hypotheses, and Conjecture 4.3 with the explicit rate from the existence of the limits, an explicit hypothesis. It uses only the standard axioms. See the [formalization scope](FORMALIZATION.md).

If you use this result, please credit the authors and cite [Cinna Davis's project](https://itsdavis.com/) and the [specific proof](PROOF.md). Please cite Eriksson's paper for the question and prior results. Where author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
