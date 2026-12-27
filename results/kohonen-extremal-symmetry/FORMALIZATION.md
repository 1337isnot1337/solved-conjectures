# Lean formalization of the finite upper bound

The [Lean source](../../lean/Conjectures/KohonenExtremalSymmetry.lean) formalizes the main theorem of the [landing page](README.md): the finite upper bound for nearly symmetric admissible bases, the symmetric case, and the consequence for extremizers. The last of these assumes the ordinary lower construction as an explicit hypothesis. The module uses no `sorry`, custom axiom or `native_decide`. Its main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

A basis is a `Finset ℕ` $`A`$ containing $`0`$, with $`K=\#A`$ and maximum $`m`$ (`A.max'`). The sumset is the pointwise `A + A`. The covering condition $`[0,N]\cap\mathbb Z\subseteq A+A`$ is written `∀ j ≤ N, j ∈ A + A`. The definition `discrepancy A m` is exactly

```math
 d=\frac1K\max_{0\le j\le m}\left|\#(A\cap[0,j])-\#(A\cap[m-j,m])\right| ,
```

computed as a `Finset.sup` over `range (m+1)` of `Int.natAbs` and then divided by `A.card`. The definition `basisRange A` is the greatest $`N`$ with $`[0,N]\subseteq A+A`$ (lemma `basisRange_spec`). `IsExtremal A` means that $`0\in A`$ and no basis of the same size containing $`0`$ has a larger range.

## Main statements

**Lean excerpt**

```lean
theorem finite_upper_bound (A : Finset ℕ) (h0 : 0 ∈ A) (hK : 100000 ≤ A.card) (N : ℕ)
    (hcov : ∀ j ≤ N, j ∈ A + A) (hadm : A.max' ⟨0, h0⟩ ≤ N)
    (hd : discrepancy A (A.max' ⟨0, h0⟩) ≤ 1/10^6) :
    (N:ℝ) < 402995/1000000 * (A.card:ℝ)^2
```

In words: if $`K\ge100000`$, $`A+A`$ covers $`[0,N]`$ with $`N\ge m`$ and $`d\le10^{-6}`$, then $`N\lt0.402995K^2`$. Applied to $`N`$ equal to the range, this is the README's finite upper bound for admissible bases. The statement holds for every covered $`N\ge m`$, not only the greatest one. The more general `upper_bound_of_le` lets $`m`$ be any upper bound for $`A`$ and does not require $`0\in A`$ or $`m\in A`$.

`symmetric_upper_bound` gives the same conclusion for symmetric bases, `∀ a ∈ A, A.max' _ - a ∈ A`. Its proof shows that the discrepancy is then zero (`discrepancy_eq_zero_of_symm`).

**Lean excerpt**

```lean
theorem extremizer_discrepancy (A : Finset ℕ) (hA : IsExtremal A) (hK : 100000 ≤ A.card)
    (hlow : ∃ B : Finset ℕ, B.card = A.card ∧ 0 ∈ B ∧
      402995/1000000 * (A.card:ℝ)^2 ≤ basisRange B) :
    1/10^6 < discrepancy A (A.max' ⟨0, hA.1⟩)
```

`IsExtremal.admissible` proves the README's replacement argument: every extremizer is admissible. If its largest element exceeded the range $`N`$, replacing it by $`N+1`$ would increase the range. `extremizer_not_symmetric` then concludes that the extremizer is not symmetric.

## What the proof covers

The repository's argument is formalized in full, not assumed:

* **Finite comparison** (`claim`). For every even continuous $`g`$ with $`g(0)=0`$, $`0\le g\le2`$ and Lipschitz constant 9 on $`[-1,1]`$, the symmetrized convolution sum is at least $`8K^2b_0\int_{-1}^0g-36b_0K^2/m-16K-72DK`$. The empirical measures are finite sums over $`A`$. The comparison of distribution functions is an exact discrete Abel summation against the end discrepancy (`abel`). The diagonal count uses at least two ordered representations except for diagonal sums (`T1_bound`). The left-endpoint Riemann sum error is at most $`9/(2m)`$ (`riemann`).
* **Sign argument** (`sign_argument`). This lemma covers the frequencies 3 and 9, the double angle at 6, the difference kernels $`H_t`$ for $`6\le t\le13.5`$, and their nonnegativity through the sinc comparison, proved from concavity of sine. It then uses the intermediate value theorem on $`[6,13.5]`$ and the final three-frequency contradiction with $`G`$.
* **Elementary bounds.** Cosine and sine are enclosed by Taylor polynomials with the remainder bound from `Complex.exp_bound'`, evaluated in exact rationals by kernel `decide`. The six pointwise comparisons are `num_sin94`, `num_R45`, `num_R3`, `num_R9`, `num_F6` and `num_F135`. Positivity of $`F`$ on $`[6,13.5]`$ (`num_F_pos`) uses 60 subintervals. The bound $`G\gt-0.41`$ on $`[-1/2,1/2]`$ (`num_G`) uses 100 subintervals and evenness. On each subinterval a first-order trigonometric expansion with explicit remainder replaces the source's second-derivative interpolation. The source and the formalization prove the same inequalities by slightly different finite certificates.

## Upper-tail theorem for restricted bases

[@Nickrobbins95](https://prove2.me/submissions/b85119d8-92c9-40f3-9301-b7fb91e1d0be) formalized the [upper-tail theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kohonen-extremal-symmetry/restricted.md) using finite sums. If K ≥ 100,000 nonnegative integers have pair sums covering every integer from zero through N ≥ 0.403 K², more than 0.000004 K of the integers exceed 0.500001 N. A restricted basis has every element at most N/2, so it cannot attain this range.

Prove2Me accepted the [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/live/kohonen-extremal-symmetry.lean) and its [three supporting lemmas](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/SUPPORT.md#restricted-two-stamp-bases) on 27 December 2026 under Lean 4.33.1. The [proof record](https://github.com/1337isnot1337/solved-conjectures/blob/main/integrations/mission-proofs/GOALS-20261227.md) gives the exact submissions and Mathlib revision. This is separate from the shared package check.

## What is not covered

* The ordinary lower construction, with limit $`\ge35999939169432/89293673918089`$, is a separate written result. It enters `extremizer_discrepancy` only as the hypothesis `hlow`. The unconditional statement that every sufficiently long extremizer is asymmetric therefore depends on that external result and its unstated size threshold.

## Build

```sh
cd lean && lake build Conjectures.KohonenExtremalSymmetry
```

This passes under the package's default `-j1 -M4500` options. The kernel `decide` certificates are split into chunks of 20 grid points so that they fit the memory limit.
