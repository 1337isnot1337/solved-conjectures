# Lean formalization: squares of totally real quintics of even discriminant

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof in [#4013](https://github.com/1337isnot1337/solved-conjectures/pull/4013) with Claude Opus 5.6. OpenAI Codex and Cinna Davis wrote the [original argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/quintic-squares/PROOF.md).

The main theorem is proved in Lean without any assumed theorem. The Lean source is [`Conjectures/QuinticSquares.lean`](../../lean/Conjectures/QuinticSquares.lean), with supporting modules in [`Conjectures/QuinticSquares/`](../../lean/Conjectures/QuinticSquares/). All names below are in the namespace `QuinticSquares`.

## Main theorem

`exists_symmetric_matrix`: let $`f`$ be a monic irreducible integral polynomial of degree five whose complex roots are all real. If two divides the discriminant of $`f`$, then some symmetric integer matrix of order ten has characteristic polynomial $`f^2`$.

**Lean excerpt**

```lean
theorem exists_symmetric_matrix {f : ℤ[X]} (hf : f.Monic) (hirr : Irreducible f)
    (hdeg : f.natDegree = 5) (hreal : ∀ z : ℂ, aeval z f = 0 → z.im = 0)
    (hdisc : (2 : ℤ) ∣ f.discr) :
    ∃ A : Matrix (Fin 10) (Fin 10) ℤ, A.IsSymm ∧ A.charpoly = f ^ 2
```

The polynomial, its discriminant `Polynomial.discr`, irreducibility over the integers, and `Matrix.charpoly` are Mathlib's. The hypothesis is on the discriminant of the polynomial, as in the written theorem.

## Published ingredients

**Elkies' theorem.** `elkies` treats every even rank $`2m`$. A positive definite unimodular lattice of rank $`2m`$ has an orthonormal basis, or it has a characteristic vector whose squared length is less than $`2m`$ and congruent to $`2m`$ modulo eight. `dichotomy_ten` is the case of rank ten, where that squared length is two. The proof is by theta series, through Poisson summation and the vanishing of a modular form of level one. Odd ranks are not covered. Here a lattice is a finite free abelian group with an integer-valued form satisfying `IsUnimodularLattice`, and `IsCharacteristic` is the congruence in the written proof.

**The class field step.** The written proof takes a prime ideal from Chebotarev's theorem and the narrow Hilbert class field. Lean uses a product of prime ideals instead and does not prove either of those theorems. `goodGroup_eq_top` says the following for a totally real field of odd degree. Every fractional ideal is the product of a principal ideal with totally positive generator, an integral ideal whose prime factors are odd and have $`-1`$ as a square in the residue field, and the square of a fractional ideal. The proof compares the series of two quadratic characters near $`s=1`$. `exists_oddNorm` deduces a totally positive generator $`a`$ of $`D^{-1}\mathfrak a`$, where $`\mathfrak a`$ is integral and odd and $`-1`$ is a square modulo $`\mathfrak a`$.

## The lattice and its modification

* The lattice is $`O\oplus D^{-1}`$ with the form below, where $`ac=1+b^2`$ (`OddNorm`, `exists_lattice`). It plays the part of the ideal $`I`$ of $`O[i]`$ in the written proof.

```math
\mathop{\mathrm{Tr}}\bigl(a x x'+b(x y'+y x')+c y y'\bigr)
```

* `two_dvd_discr_iff` says that a monic integral polynomial of positive degree has even discriminant exactly when its reduction modulo two is not square-free.
* `exists_simple_isotropic` is the lemma of Section 2. Its conclusion is a nonzero invariant subspace, with no proper nonzero invariant subspace, on which the form vanishes.
* `exists_stable_orthonormal` is the argument of Section 3. It uses a generator of a cyclic isotropic submodule in place of the map $`s`$, so the auxiliary form $`F`$ of Section 2 is not needed and is not formalized.

## The written checks

* `exists_symmetric_matrix_family` applies the theorem to $`X(X^2-4a^2)(X^2-16a^2)-2`$ for every integer $`a\ge1`$. Irreducibility, even discriminant and real roots are `family_irreducible`, `family_even_discr` and `family_real`.
* `cosPoly` is $`g=X^5+X^4-4X^3-3X^2+3X+1`$. The numbers $`2\cos(2\pi k/11)`$ with $`1\le k\le5`$ are roots (`cosPoly_root`) and are distinct (`cosPoly_roots_injOn`), $`g`$ is irreducible (`cosPoly_irreducible`) and its discriminant is odd (`cosPoly_odd_discr`). Every number field of degree five containing a root of $`g`$ has odd discriminant (`odd_discr_field`).
* `cosPolyTwo` is $`2^5g(X/2)`$ (`cosPolyTwo_eval`). Its discriminant is $`2^{20}`$ times that of $`g`$ (`cosPolyTwo_discr`), and `exists_symmetric_matrix_cosPolyTwo` applies the theorem to it. By `odd_discr_field_two` the field it generates has odd discriminant.
* `exists_symmetric_matrix_pow` gives every even power: $`f^{2k}`$ is the characteristic polynomial of a symmetric integer matrix of order $`10k`$.
* `eq_bot_of_isotropic` is the remark on odd discriminants. For a nondegenerate form and a self-adjoint map with square-free characteristic polynomial, a totally isotropic invariant subspace is zero.

## Not covered

Quintics of odd discriminant remain open and nothing is claimed about them. The Lean proof does not contain the prime ideal in a prescribed narrow class or the ramification argument for $`K(i)`$ over $`K`$, because its version of the class field step does not use them.
