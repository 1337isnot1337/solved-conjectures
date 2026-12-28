# Lean formalization of the bounds for discriminants and capacity

Farzan Ahmed Hossain contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3791) with Claude Opus 5.6. It proves the three theorems of the [written proof](PROOF.md) by Claude and Cinna Davis and the consequences listed below. All declarations are in the namespace `DiscriminantsAndCapacity`.

## Definitions

* `discriminant E n` is $`\Delta_n(E)`$, the supremum of $`\prod_{i\ne j}|w_i-w_j|`$ over all $`n`$-tuples of points of $`E`$. For a nonempty compact set the supremum is attained (`exists_pairProduct_eq`). Repeated points give product zero. For $`E=\varnothing`$ and $`n\ge2`$ the real supremum of the empty set is zero.
* `diameter E n` is $`d_n(E)=\Delta_n(E)^{1/(n(n-1))}`$.
* `capacity E` is the infimum of $`d_n(E)`$ over $`n\ge2`$. For compact sets $`d_{n+1}(E)\le d_n(E)`$ for $`n\ge2`$, and $`d_n(E)`$ tends to this number (`diameter_succ_le`, `tendsto_diameter`), so it is the transfinite diameter.
* `logCapacity E` is the capacity defined by the energy. It is the supremum of the numbers

```math
\exp\iint\log|z-w|\,d\mu(z)\,d\mu(w)
```

over the probability measures $`\mu`$ on $`E`$ with finite logarithmic energy, and $`0`$ if there are none. Finite energy means that the diagonal is a null set of $`\mu\times\mu`$ and the logarithm is integrable. Since `Real.log 0 = 0` in Lean, integrability alone would allow atoms. The theorem `logCapacity_eq` proves that the two capacities agree for every compact set (Fekete and Szegő).

## Main theorems

* `theorem_one`: $`n^n\kappa^{n(n-1)}\le\Delta_n(E)`$ for every compact set $`E`$ with capacity $`\kappa`$ and every $`n\ge2`$.
* `theorem_two`: $`\Delta_n(E)\le16^n\,n^n\kappa^{n(n-1)}`$ for every connected compact set $`E`$ and every $`n\ge2`$. Connected sets are nonempty here.
* `theorem_three`: let $`Q`$ be a complex polynomial in $`n`$ variables of total degree at most $`k`$, with homogeneous part $`Q_k`$ of degree $`k`$, and let $`E`$ be compact with $`\kappa\gt0`$. Then $`|Q|`$ has a maximum on $`E^n`$, and this maximum is at least $`\kappa^k|Q_k(c)|`$ for every point $`c`$ whose coordinates all have modulus $`1`$.

**Lean excerpt**

```lean
theorem theorem_one {E : Set ℂ} (hE : IsCompact E) {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ n * capacity E ^ (n * (n - 1)) ≤ discriminant E n

theorem theorem_two {E : Set ℂ} (hE : IsCompact E) (hEc : IsConnected E) {n : ℕ} (hn : 2 ≤ n) :
    discriminant E n ≤ 16 ^ n * (n : ℝ) ^ n * capacity E ^ (n * (n - 1))
```

## Further statements

* `discriminant_closedBall` and `capacity_closedBall`: for a closed disc of radius $`r\ge0`$ and $`n\ge1`$ we have $`\Delta_n=n^nr^{n(n-1)}`$ and $`\kappa=r`$, so Theorem 1 is sharp.
* `exists_connected_large`: for every $`n\ge2`$ there is a connected compact set with $`\kappa=1`$ and $`\Delta_n\ge4^{n-1}n^n`$. The proof uses Pommerenke’s examples. It scales the star of all $`z`$ with $`z^n\in[0,4]`$ to capacity $`1`$.
* `constant_ge_four`: if Theorem 2 holds with a real number $`c`$ in place of $`16`$, then $`c\ge4`$.
* `le_diameter_pow` and `diameter_pow_le`: for $`\kappa=1`$ we have $`d_n(E)^{n-1}\ge n`$ for compact sets and $`d_n(E)^{n-1}\le16n`$ for connected compact sets.
* `maxDiameter_bounds`: $`4^{1/n}n^{1/(n-1)}\le D_n\le(16n)^{1/(n-1)}`$ for $`n\ge2`$. In Lean $`D_n`$ is the supremum of $`d_n(E)`$ over the connected compact sets with $`\kappa=1`$.
* `printed_lower_false` and `printed_upper`: the first inequality as printed in Problem 7.1, $`d_n(E)\ge n^{2/(n-1)}`$, is false for the closed unit disc and every $`n\ge2`$. The second one, $`d_n(E)^{(n-1)/2}\le Kn`$, holds with $`K=4`$ for connected compact sets with $`\kappa=1`$.
* `capacity_le_approximant`, `approximant_le` and `approximant_sub_capacity_le`: with Pommerenke's approximants $`\kappa_n(E)`$ of Section 4, $`\kappa\le\kappa_n(E)`$ for compact sets and $`16^{-1/(n-1)}\kappa_n(E)\le\kappa`$ for connected ones. For every connected compact set there is a constant $`C`$, which depends on the set, with $`|\kappa_n(E)-\kappa|\le C/n`$ for all $`n\ge2`$.

## Differences from the written proof

* Theorem 3 is proved with Lagrange interpolation at Fekete points and with the powers $`Q^N`$. Lemniscates and subharmonic functions are not used.
* In Theorem 2 the set $`E`$ is enclosed in a lemniscate $`|p|\lt R^m`$, where the zeros of $`p`$ lie in $`E`$. The exterior map of this lemniscate is constructed directly from a root of $`p`$, so the Riemann mapping theorem is not needed.
* Grunsky's inequality is replaced by the area inequality for a single Faber polynomial. Hadamard's inequality uses only this case.

## Not covered

Lean bounds the optimal constant between $`4`$ and $`16`$. The strict improvement on $`16`$ implicit in Section 3 of the written proof is outside the formalization.

The written proof quotes some results of other authors as background: Pommerenke's bound with the logarithm, his 1965 error terms, and the work on the exact value of $`D_n`$ for small $`n`$ and on the extremal sets. These are not formalized, and neither is the existence of a set that attains $`D_n`$. None of them is used in the proofs. The remarks that the second printed inequality also follows from Pommerenke's bound and that Theorem 3 also follows from Siciak's formula are not formalized either.

## Lean source

The main file is [DiscriminantsAndCapacity.lean](../../lean/Conjectures/DiscriminantsAndCapacity.lean). It imports the following files, directly or through one another:

* [Basic](../../lean/Conjectures/DiscriminantsAndCapacity/Basic.lean): definitions and Chebyshev's inequality for the capacity
* [LowerBound](../../lean/Conjectures/DiscriminantsAndCapacity/LowerBound.lean): Theorems 1 and 3
* [Determinant](../../lean/Conjectures/DiscriminantsAndCapacity/Determinant.lean): the inequalities of Hadamard and the weighted Cauchy–Binet bound. The Cauchy–Binet formula is reused from [WangYangFussNarayanaMatrix](../../lean/Conjectures/WangYangFussNarayanaMatrix.lean)
* [ExteriorMap](../../lean/Conjectures/DiscriminantsAndCapacity/ExteriorMap.lean), [Faber](../../lean/Conjectures/DiscriminantsAndCapacity/Faber.lean), [Parseval](../../lean/Conjectures/DiscriminantsAndCapacity/Parseval.lean) and [Area](../../lean/Conjectures/DiscriminantsAndCapacity/Area.lean): the exterior map, Faber polynomials and the area inequality
* [Constant](../../lean/Conjectures/DiscriminantsAndCapacity/Constant.lean) and [UpperBound](../../lean/Conjectures/DiscriminantsAndCapacity/UpperBound.lean): the constant 16 and Theorem 2
* [Consequences](../../lean/Conjectures/DiscriminantsAndCapacity/Consequences.lean): the further statements
* [Energy](../../lean/Conjectures/DiscriminantsAndCapacity/Energy.lean): the capacity defined by the energy
