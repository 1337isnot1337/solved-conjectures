# A strictly convex and smooth normed space tiled by disjoint balls

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**There is an infinite-dimensional, nonseparable normed space that is both strictly convex and Gâteaux smooth and is tiled by pairwise disjoint closed balls of radius 1. This answers [Problem 6.5](https://arxiv.org/pdf/2505.04267v1.pdf#page=24) of De Bernardi, Russo and Somaglia as printed. The space is not complete, and the same question for Banach spaces stays open.**

The problem asks: "Does there exist a rotund and/or smooth normed space $`X`$ that admits a tiling by balls?" A tiling is a cover by closed balls whose interiors do not overlap. Rotund means strictly convex, so the unit sphere contains no segment. The source considers only infinite-dimensional spaces, because the real line is a trivial example.

Klee, Maluta and Zanco had written [in 1991](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0291/LOG_0017.pdf#page=23) that no normed space with a tiling by bounded smooth convex bodies was known. The new space is one.

Several theorems pointed towards a negative answer. A separable normed space has no tiling by strictly convex bodies. Locally uniformly rotund and Fréchet smooth Banach spaces have no tiling by balls. The known infinite-dimensional examples of ball tilings come from $`c_0`$, from $`\ell_1(\Gamma)`$ and from renormings of Hilbert spaces, and none of their unit balls is strictly convex.

Strict convexity and Gâteaux smoothness cannot be strengthened much here. De Bernardi and Veselý [proved](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/9DC9A48FE5047D546E3455666D237B0B/S0008414X00007689a.pdf/tilings-of-normed-spaces.pdf) that a locally uniformly rotund normed space has no disjoint tiling by balls and that a disjoint tiling of a normed space never consists of Fréchet smooth bodies. Neither statement needs completeness.

## Results

1. Every normed space $`Y`$ embeds isometrically in a normed space $`X`$ that is tiled by pairwise disjoint closed unit balls. If $`Y`$ is strictly convex, $`X`$ can be taken strictly convex. If $`Y`$ is smooth, $`X`$ can be taken smooth. If $`Y`$ is both, so is $`X`$.
2. Starting from $`Y=\{0\}`$ gives a strictly convex and smooth example whose density is the continuum $`\mathfrak c`$. By a theorem of Klee, no normed space of smaller density has a disjoint tiling by convex sets.

## How the proof works

A family of closed unit balls is a disjoint tiling exactly when its centres have mutual distances greater than 2 and every point is within 1 of a centre. The space and the centres are built together in countably many steps.

- **Cover every remaining point at once.** For each point $`x`$ not yet covered, add a new direction $`e_x`$ of length 1 and the centre $`x+e_x`$. This is Klee's idea from $`\ell_1(\Gamma)`$. The new ball touches the old space only at $`x`$.
- **Keep the norm round.** Start from the Euclidean combination of the old norm with the new coordinates, which is strictly convex and smooth but leaves the new centres too close together. For each pair of centres add a smooth convex penalty that pushes that pair beyond distance 2.
- **Only finitely many penalties act at a time.** Each penalty vanishes on the old space, and any finite set of coordinates meets only finitely many of them. So the new unit ball is locally cut out by a finite sum of smooth convex functions, and the old norm is unchanged.

[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rotund-smooth-ball-tilings/PROOF.md) contains the full proof. Sources and the prior-art search are in [SOURCES.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rotund-smooth-ball-tilings/SOURCES.md), and the independent readings are recorded in [REVIEW.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rotund-smooth-ball-tilings/REVIEW.md).

## Scope

Vectors in the constructed space have finite support in the new directions, so the space is never complete. The proof says nothing about its completion. In talks from 2025, Russo asks the question for strictly convex or smooth Banach spaces. That version remains open here, as do the other problems in Section 6 of the source.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3757) with Claude Opus 5.6.

**Lean status:** full. Both results and Klee's density bound are [formalized in Lean](FORMALIZATION.md). The written proof is self-contained apart from the Hahn–Banach theorem and standard facts of convex analysis. A small [numerical check](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rotund-smooth-ball-tilings/check.py) of the recursion in dimension 17 is included as a sanity test and is not part of the proof. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3384).
