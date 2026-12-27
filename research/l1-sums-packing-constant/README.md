# Packing and covering constants of sums with ℓ₁

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

**The simultaneous packing and covering constant is $`2/\sqrt3`$ for $`\ell_1\oplus_2\mathbb R`$ and for $`\ell_1\oplus_2\ell_2`$, and it is 1 for $`\ell_1\oplus_p\ell_1`$ with any $`p\in[1,\infty]`$. The lattice versions of the constant have the same values. This answers [Problems 7.1 and 7.2](https://arxiv.org/pdf/2602.12934v2.pdf#page=37) of De Bernardi, Russo, Sezgek and Somaglia.**

For a normed space $`X`$, the constant $`\gamma(X)`$ is the infimum of the $`r`$ for which some set $`D\subseteq X`$ has all distances at least 2 and comes within $`r`$ of every point of $`X`$. In other words, unit balls centred at $`D`$ do not overlap, and balls of radius $`r`$ cover the space. For $`\gamma^*(X)`$ the set $`D`$ must be a subgroup. The space $`Y\oplus_pZ`$ consists of all pairs $`(y,z)`$, and its norm is the $`p`$-norm of the two numbers $`|y|`$ and $`|z|`$.

## What was known

- $`\gamma(\ell_1)=\gamma^*(\ell_1)=1`$, the best possible value.
- The source paper shows $`\gamma\gt1`$ for $`\ell_1\oplus_2\mathbb R`$ and $`\ell_1\oplus_2\ell_2`$. This made $`\ell_1\oplus_2\mathbb R`$ a counterexample to a question of Swanepoel, but the exact value stayed open.
- For all three spaces $`\gamma^*\le\sqrt2`$. For $`\ell_1\oplus_2\ell_1`$ nothing more was known. The authors asked whether $`\gamma^*(\ell_1\oplus_p\ell_1)`$ is largest at $`p=2`$.

## The theorems

1. If $`Y`$ is any nonzero normed space and $`H`$ any nonzero Hilbert space, then $`\gamma(Y\oplus_2H)\ge2/\sqrt3`$.
2. If $`Y=\ell_1(\kappa)`$ and the density of $`H`$ is at most $`\kappa`$, then $`\gamma=\gamma^*=2/\sqrt3`$ for $`Y\oplus_2H`$.
3. If two copies of $`\ell_1(\kappa)`$ are combined with any norm on the plane that depends only on the absolute values of the coordinates, then $`\gamma=\gamma^*=1`$. In particular, $`\gamma^*(\ell_1\oplus_p\ell_1)`$ does not depend on $`p`$.

The value $`2/\sqrt3`$ is also the constant of the Euclidean plane, where the hexagonal lattice is optimal.

## How the proof works

**Lower bound.** Let $`R\lt2/\sqrt3`$, and suppose that every point is closer than $`R`$ to $`D`$. Take a point of $`D`$ and move by $`R`$ in a direction of $`H`$. The point of $`D`$ that covers the new position lies almost in the same direction from the first one. Then there is a position at distance exactly $`R`$ from both of these points, and they are seen from it at an angle of more than 120 degrees. A third point of $`D`$ that covers this position would be closer than 2 to one of the first two.

**Upper bound for $`\ell_1\oplus_2H`$.** Go through a dense sequence of points $`Q`$. If $`Q`$ is still too far from the current subgroup, add a new generator $`P`$ at distance $`2/\sqrt3`$ from $`Q`$. Moving along an unused coordinate of $`\ell_1`$ increases all distances in $`\ell_1`$ by the full amount. This is enough unless an old point lies nearly straight above or below $`Q`$. Then the step also needs a part in $`H`$. The proof keeps track of three properties of the subgroup which ensure that at most two old points matter at once, and that one step works for both.

**Upper bound for $`\ell_1\oplus_p\ell_1`$.** Here both parts have unused coordinates. The step is described by a unit vector in a quadrant of the plane. If no unit vector worked, one of them would fail for an old point on each side, and then these two old points would be closer than 2 to each other.

## Files

- [PROOF.md](PROOF.md): the complete proof.
- [SOURCES.md](SOURCES.md): the source of the question and the search for earlier answers.
- [check.py](check.py): exact checks of the identities in the proof, and random tests of the constructions. The proof does not depend on it.

## Status

This is a draft. An independent proof review and a separate novelty review are not finished. There is no Lean formalization.
