# A common complement above density one thirtieth

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

**Corollary.** Let $`B`$ be a set with a spectral partner in a cyclic group of order $`N`$. Put $`m=|B|`$. If $`N/m\lt30`$, one tiling complement works for every spectral partner of $`B`$.

Use the prime reductions in section 5 of the [density proof](https://github.com/1337isnot1337/solved-conjectures/blob/c48ba57be33dc59ce500891b562a7714f17cbb9c/research/fuglede-line/dense-cyclic.md). Each reduction either supplies a common complement or passes to a smaller reciprocal density from which the common complement lifts. Thus it suffices to handle the reduced fractions $`a/b\lt30`$ with

```math
p^{v_p(a)+1}\le a/b\qquad(p\mid a).
```

The [previous corollary](https://github.com/1337isnot1337/solved-conjectures/blob/3d2dc3a5166643cdf8c15f7d005d22b0b804d045/research/fuglede-line/index-density.md) covers $`a/b\lt360/13`$. In the remaining interval the only integer possibilities are $`28,29`$, excluded at $`7,29`$ respectively.

Suppose $`b>1`$. The inequalities give $`a\mid 2^3 3^2 5=360`$. If five is missing, $`a\mid72`$ and $`a/b\ge360/13`$ require $`a=72`$ and $`b=2`$, incompatible with coprimality. If two or three is missing, $`a\le45`$, too small even for $`b=2`$. Thus all three primes occur, so $`b\ge7`$ and $`a\ge 7\cdot360/13>180`$. This forces $`a=360`$ and $`b=13`$. The [four-point argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fuglede-line/triangle.md) excludes this fraction.

At $`N/m=30`$ the prime reductions allow the index to remain unchanged, and the four-point theorem does not apply. This is a limitation of the proof. No failure of tiling at that index is asserted.
