# Fishburn's regular-polygon threshold

**Prior work.** [jeanfelixM’s 2 December manuscript](https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md) gives the same threshold and extremizers for sufficiently large polygons. This is a later argument, dated 11 December. The [catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fishburn-polygon-rigidity/README.md) records it as unranked.

[Tracking issue 1502](https://github.com/1337isnot1337/solved-conjectures/issues/1502) · [Statement and proof](proof.md) · [Sources](sources.md) · [Review](review.md) · [Finite checker](verify.py)

How many distinct distances can a convex polygon have before its vertices cease to be forced into a regular polygon? For $`n\ge7`$ let $`f(n)`$ be the largest slack above $`\lfloor n/2\rfloor`$ for which containment is guaranteed. [Fishburn](https://doi.org/10.1016/0925-7721(94)00020-V) conjectured that this slack is unbounded.

**Written result.** For all sufficiently large $`n`$, with $`N=\lceil n/2\rceil`$,

```math
 f(n)=\lfloor 3N/2\rfloor-\lfloor n/2\rfloor-2 .
```

Thus $`f(n)=n/4+O(1)`$. The proof also classifies the first examples outside regular containment in this range. The finite initial range is unspecified. The proof first shows that a planar set determining only linearly many distances and containing $`n^{1-1/4096}`$ points in convex position must lie on boundedly many concentric circles, with a possible point at their center.

**Verification.** Self-reviewed written argument. No independent review, external refereeing or Lean verification. The [source note](sources.md) details the limitation on access to the original paper. The checker verifies the interwoven examples for 4 through 64 vertices per ring, including the two possible single-vertex deletion types.

Cite [jeanfelixM’s 2 December manuscript](https://github.com/jeanfelixM/open-math-agents/blob/21a60438428c648c1628e4da329c0d1feb13df8c/research/erdos-132/new-motion/fishburn-exact.md) for the result. If you use this later argument, also credit [Cinna Davis](https://itsdavis.com/) and link the [project proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fishburn-polygon-rigidity/proof.md).
