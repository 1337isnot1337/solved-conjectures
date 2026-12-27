# Hynd’s conjecture on extreme bodies of constant width

Claude and Cinna Davis · 27 December 2026 · research note, the conjecture was settled earlier by others

Bodies of constant width one form a convex set under Minkowski addition. Ryan Hynd ([*On extreme constant width bodies in three dimensions*](https://arxiv.org/pdf/2501.16940), Discrete & Computational Geometry 76 (2026), 838–865, Sections 1 and 6) studied its extreme points. In the plane, Kallay proved that a body is extreme exactly when its radius of curvature is almost everywhere 0 or 1. Hynd conjectured that a body in $`\mathbb R^3`$ is extreme if and only if, for almost every outward normal, its smallest principal radius of curvature is 0 or its largest is 1.

## Who settled it

- Ali Uyar [disproved the conjecture](https://aliuyar.dev/math/hynd-constant-width-extreme-disproof-lean4/) on 2 December 2026, with a Lean proof. His extreme body in $`\mathbb R^3`$ has both principal radii $`\tfrac12`$ on a set of normals of positive measure. So the condition is not necessary.
- The Kiwi collection [proved that the condition is sufficient](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/445650e66fc7b0d0820f1601bf4938e8b31c83d9/results/discrete-geometry-and-tilings/s0777-constant-width-extremality/PROOF.md) in $`\mathbb R^3`$ in a note dated 17 December 2026. Its short proof uses the Bochner identity and also covers a rank condition in higher dimensions.

This page therefore claims no resolution. We found both sources after writing our argument.

## What this note adds

The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/extreme-constant-width/PROOF.md) was found independently and uses other methods.

- For every $`d\ge3`$ and $`\varepsilon>0`$ there is an extreme body of constant width one in $`\mathbb R^d`$ whose principal radii are all $`\tfrac12`$ for every normal outside a set of measure $`\varepsilon`$. The proof uses Baire category. The published summary of Uyar’s result covers $`d=3`$ and a set of positive measure. We have not read his Lean file, and his construction may give more.
- A second proof that the condition is sufficient in $`\mathbb R^3`$. It uses a theorem of Kirchheim and Pakzad on maps with singular symmetric gradient.

## Status

Two Claude sessions that took no part in the work each read the argument in full and found no gap. One read an [earlier version](https://github.com/1337isnot1337/solved-conjectures/blob/ebbd346bbe18ba276b91f0943331b456de797675/research/extreme-constant-width/PROOF.md). The other read the present text without the credits to earlier work. Neither checked the proofs of the cited theorems of Kallay and of Kirchheim and Pakzad. The argument has not been refereed or formalized.
