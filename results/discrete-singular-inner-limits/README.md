# Discrete singular inner functions can be limits of continuous ones

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

A singular measure $`\mu\ge0`$ on the unit circle gives the singular inner function

```math
S_\mu(z)=\exp\int\frac{z+t}{z-t}\,d\mu(t)
```

in the unit disc. It is called discrete if $`\mu`$ is a sum of point masses, and continuous if $`\mu`$ has no point masses. K. Stephenson asked whether every discrete $`S_\mu`$ has a positive distance, in the supremum norm, from the set of all continuous ones. This is [Problem 8.19](https://arxiv.org/pdf/1809.07200v2#page=195) in *Research Problems in Function Theory* by Hayman and Lingham. The 2018 edition reports no progress.

**Theorem.** The answer is no in general.

* For every discrete measure $`\mu_0`$ and every $`\eta\gt0`$ there is a discrete measure $`\mu\ge\mu_0`$ with $`\|\mu-\mu_0\|\le\eta`$ such that $`S_\mu`$ is a uniform limit of continuous singular inner functions.
* If $`\mu`$ has a point mass that is an isolated point of the closed support of $`\mu`$, then $`\|S_\mu-S_\nu\|_\infty=2`$ for every continuous $`S_\nu`$. This is the largest possible distance.

So the distance is 2 for a finite sum of point masses, but a change of the measure by an arbitrarily small discrete measure can make it 0. We do not describe all discrete measures with distance 0.

Stephenson had shown that the question has the answer no if the words discrete and continuous are interchanged.

## The proof

* **Two close functions.** In the upper half-plane there are two explicit Blaschke products $`J`$ and $`B`$ such that $`e^{i\zeta}J`$ and $`B`$ are close to each other on the real line.
* **Removing the zeros.** Take out of the half-plane all zeros of $`J`$ and $`B`$, and near each zero of $`B`$ also a sequence of points that converges to it. On the universal covering, which is a disc, both functions become singular inner functions. An isolated puncture gives point masses, and a puncture that is a limit of others gives none. So the first function is discrete and the second one is continuous.
* **One point.** The factor $`e^{i\zeta}`$ gives one point mass of prescribed size and position, and all other masses are small in total.
* **All points.** This is repeated for the point masses of the error, and again for those of the new error. An infinite product in which each stage is corrected infinitely often gives one measure $`\mu`$ that is approximated to every accuracy.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/discrete-singular-inner-limits/PROOF.md) is complete and uses no computation. There is no Lean formalization. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/discrete-singular-inner-limits/REVIEW.md) describes the independent readings, a numerical check and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3470).
