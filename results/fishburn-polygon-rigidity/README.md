# Fishburn's regular-polygon threshold

**Prior work.** [jeanfelixM](https://github.com/jeanfelixM) proved the same eventual threshold and extremizers in a [manuscript](https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md) made public on 2 December 2026. Cite that manuscript for the result. This page records a later proof dated 11 December 2026. It is unranked and is not counted as a new resolution. [Details](sources.md#earlier-proof)

[Tracking issue 1502](https://github.com/1337isnot1337/solved-conjectures/issues/1502) · [Statement and proof](proof.md) · [Sources](sources.md) · [Review](review.md) · [Finite checker](verify.py)

How many distinct distances can a convex polygon have before its vertices cease to be forced into a regular polygon? For $`n\ge7`$ let $`f(n)`$ be the largest slack above $`\lfloor n/2\rfloor`$ for which containment is guaranteed. [Fishburn](https://doi.org/10.1016/0925-7721(94)00020-V) conjectured that this slack is unbounded.

**Written result.** For all sufficiently large $`n`$, with $`N=\lceil n/2\rceil`$,

```math
 f(n)=\lfloor 3N/2\rfloor-\lfloor n/2\rfloor-2 .
```

Thus $`f(n)=n/4+O(1)`$. The proof also classifies the first examples outside regular containment in this range. The finite initial range is unspecified. The proof first shows that a planar set determining only linearly many distances and containing $`n^{1-1/4096}`$ points in convex position must lie on boundedly many concentric circles, with a possible point at their center.

**Verification.** Self-reviewed written argument. No independent review or external refereeing, and the written proof has no Lean verification. The [source note](sources.md) details the limitation on access to the original paper. The checker verifies the interwoven examples for 4 through 64 vertices per ring, including the two possible single-vertex deletion types.

**Outside Lean verification.** [Zikang Zhong](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000132-v1.json) ([@acrobat-bit](https://github.com/acrobat-bit)) contributed an AI-assisted [Lean 4 project](https://github.com/user-attachments/files/36256715/Fishburn-Lean-review.zip) in [issue #1774](https://github.com/1337isnot1337/solved-conjectures/issues/1774). Its theorem `Fishburn.verified_effective` proves the threshold above, its sharpness and this classification of the extremizers for every $`n\ge10^{900}`$, with the inner-to-outer radius ratio given explicitly. It uses its own argument with $`3\times5`$ distance tables and lemmas adapted from [Dwij Mehta’s erdos-132 project](https://github.com/dwijm12/erdos-132/tree/83ad87b6d1ca47cb606b9518ca75f7042833d17f/part-2/lean). It does not formalize the written proof or the inverse theorem on this page. On 13 December 2026 a repository agent rebuilt the archive (SHA-256 `753a94fe1075662a999a78bc9314da9c06ba057e810146653f85adc74b856035`) with its pinned Lean 4.36.0 and Mathlib `fc4f59e5`. The build succeeded, and `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for `verified_effective` and the project's four other main theorems. The statement uses Mathlib's convex hull and distance, and its expanded conjuncts match the definitions on this page. The project is not part of this repository's Lean package, so the catalogue's verification mark is unchanged.

The 19 December Palomar entry links [Zhong’s repository](https://github.com/acrobat-bit/fishburn-lean/tree/ab3507bcc6282aec14df37f4e120f82d81a2edcc). Its [challenge statements](https://github.com/acrobat-bit/fishburn-lean/blob/ab3507bcc6282aec14df37f4e120f82d81a2edcc/Challenge.lean#L82-L114) include the explicit cutoff and the consequence for every fixed allowance. The 13 December build above applies to the earlier archive.

If you use this result, please cite [Cinna Davis](https://itsdavis.com/) and [this repository](https://github.com/1337isnot1337/solved-conjectures), linking the [proof](proof.md) and crediting the original sources. Where author context helps, link [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).
