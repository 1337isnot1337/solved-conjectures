# Walker's covering problem: the sharp constant on the line and bounds for convex bodies

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Each point $`x`$ of a compact set $`E\subset\mathbb R`$ is the centre of a given interval $`I_x`$. We may keep only intervals that are pairwise disjoint. How much of $`|E|`$ can their total length always reach?

**Theorem 1.** One can always find disjoint intervals with $`\sum_j|I_{x_j}|\ge c|E|`$ exactly when

```math
c\le\frac{11-\sqrt{61}}5=0.63795\ldots
```

Now let $`K\subset\mathbb R^n`$ be a bounded open convex symmetric set, let $`x+\delta_xK`$ replace $`I_x`$, and let $`c(K)`$ be the best constant.

**Theorem 2.** For $`n\ge2`$ let $`\Delta(K)`$ be the largest density of a packing by translates of $`K`$. Then

```math
\frac{\Delta(K)}{2e\,(2+(n+1)\log n)}\le c(K)\le\Delta(K).
```

This is [Problem 7.53](https://arxiv.org/pdf/1809.07200v2#page=177) in *Research Problems in Function Theory* by Hayman and Lingham, due to P. L. Walker. It says that $`c=\tfrac12`$ is possible on the line and $`c>\tfrac23`$ is not. In $`\mathbb R^n`$ it gives $`2^{-n}\le c(K)<1`$ and asks about the asymptotic behaviour for cubes and balls. The 2018 edition reports no progress.

For cubes $`\Delta=1`$, so the best constant decays only like a power of $`n`$. For balls it has the same exponential rate as the density of the densest sphere packing.

## The proof

* **Theorem 1.** The number is the reciprocal of the constant that [Melas](https://doi.org/10.4007/annals.2003.157.647) found in 2003 for the centred Hardy–Littlewood maximal function. Let $`W(t)`$ be the largest total length of disjoint given intervals to the left of $`t`$. The increase of $`W`$ across each interval is at least its length. So the measure $`dW`$ has maximal function at least 1 on $`E`$, and Melas's theorem bounds $`|E|`$ by its total mass.
* **Theorem 2.** The upper bound uses bodies of equal size. For the lower bound, split the sizes into about $`n\log n`$ classes in which different sizes differ by a factor of at least $`n`$. In one class a choice from the largest size down loses only a constant factor.

## What stays open

The exact value of $`c(K)`$ for $`n\ge2`$ is not determined. For cubes the right power of $`n`$ lies between $`n^{-1/4}`$ and $`1/(n\log n)`$.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/walker-centred-covering/PROOF.md) is complete, given Melas's theorem. There is no Lean formalization. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/walker-centred-covering/REVIEW.md) describes the independent readings and the search for earlier answers. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3389) stays open for the second question.
