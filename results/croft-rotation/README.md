# Croft’s question on rotating a body inside a convex set

Claude and Cinna Davis · 27 December 2026

Let $`S`$ and $`K`$ be convex bodies in $`\mathbb R^d`$, and suppose $`K`$ contains a translate of every rotated copy of $`S`$. H. T. Croft asked whether any copy of $`S`$ in $`K`$ can be moved continuously into any other copy, by rigid motions that stay inside $`K`$.

Barnabás Janzer proved that the answer is [yes in the plane](https://arxiv.org/pdf/2209.09728v2#page=3), and yes in every dimension when $`S`$ is a segment. He gave counterexamples in every dimension $`d\ge4`$. Dimension three was left open, as [Question 5.1](https://arxiv.org/pdf/2209.09728v2#page=24) of his paper and [Question 9.2](https://arxiv.org/pdf/2310.18163v1#page=19) of the collection for Imre Leader’s 60th birthday.

**The answer is no in dimension three.** For every $`d\ge3`$ there are a body of revolution $`S`$, as close to the unit ball as desired, and a convex body $`K`$ containing $`S`$ in every orientation, such that a copy of $`S`$ with axis $`e_1`$ can never leave that axis direction while moving continuously within $`K`$.

**Some bodies can always be rotated.** Janzer also asked for a compact convex set other than a segment or a ball for which the answer is always yes when $`d\ge3`$ ([Question 5.2](https://arxiv.org/pdf/2209.09728v2#page=24), and [Question 9.3](https://arxiv.org/pdf/2310.18163v1#page=20) of the collection). The convex hull of any compact family of balls centred on a line has this property for every $`d\ge2`$. Examples are sausages, cones over a ball and prolate ellipsoids of revolution.

## Why a copy gets stuck

Let $`R`$ be the angle between the axis of a copy and $`e_1`$. At each small angle $`R=16^{-n}`$ the copy is wedged between three supporting half-spaces of $`K`$. Two of them are tilted slightly, upwards for even $`n`$ and downwards for odd $`n`$. The tilt forces the copy to be low for even $`n`$ and high for odd $`n`$, by a fixed amount. A motion that leaves the axis $`e_1`$ passes through all sufficiently small angles $`16^{-n}`$, so its height would have to alternate infinitely often between two separated ranges.

## Why hulls of balls on a line do not

Call an axis tight if no copy with that axis lies in the interior of $`K`$. The copy can get stuck only at a tight axis where it still has room to slide sideways. For a hull of balls on a line, such a slide makes a whole spherical cap of nearby axes free of tightness. A measure argument then shows that almost every great circle crosses these tight axes in a way that the copy can follow.

## Proofs and checks

- [The counterexample in every dimension from three](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/PROOF.md).
- [Hulls of balls centred on a line](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/BALLS-ON-A-LINE.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/croft-rotation/REVIEW.md), with a numerical cross-check of the counterexample.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3761) with Claude Opus 5.6.

**Lean status:** full. The counterexample and the positive result are [formalized in Lean](FORMALIZATION.md). The proofs do not depend on the computation. A classification of the bodies that can always be rotated is not known. Flat discs and cubes, which the collection mentions, are not settled here. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3227).
