# Lean formalization of the packing constants of sums with ℓ₁

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3689) with Claude Opus 5.6.

All three theorems of the written proof are proved in Lean 4 with Mathlib. No published theorem is assumed. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

For a normed space $`X`$, a set $`D\subseteq X`$ is 2-separated if any two different points of $`D`$ have distance at least 2, and it is $`r`$-dense if every point of $`X`$ has distance at most $`r`$ from some point of $`D`$.

- `gamma X` is the infimum of all $`r\gt0`$ for which some 2-separated set is $`r`$-dense.
- `gammaStar X` is the same infimum over additive subgroups $`D`$ of $`X`$.
- Both constants are extended nonnegative reals (`ℝ≥0∞`). If no radius were possible, the value would be infinity. The theorems below show finite values.
- `L1 ι` is Mathlib's space `lp (fun _ : ι => ℝ) 1`, the real space $`\ell_1`$ on an index type `ι`. For an infinite type `ι` of cardinality $`\kappa`$ this is $`\ell_1(\kappa)`$.
- `WithLp 2 (Y × H)` is Mathlib's product with the norm $`(\lVert y\rVert^2+\lVert z\rVert^2)^{1/2}`$, that is $`Y\oplus_2H`$.
- `AbsoluteNorm` is the type of norms $`N`$ on $`\mathbb R^2`$ with $`N(s,t)=N(\lvert s\rvert,\lvert t\rvert)`$. It extends Mathlib's `Seminorm ℝ (ℝ × ℝ)`.
- `AbsSum N Y Z` is $`Y\times Z`$ with the norm $`N(\lVert y\rVert,\lVert z\rVert)`$.

## Theorems

All names are in the namespace `L1SumsPackingConstant`.

| Written result | Lean theorem | Statement |
| --- | --- | --- |
| Theorem 1 | `two_div_sqrt_three_le_gamma` | $`\gamma(Y\oplus_2H)\ge2/\sqrt3`$ for a nonzero real normed space $`Y`$ and a nonzero real inner product space $`H`$ |
| Theorem 2 | `gamma_l1_hilbert` | $`\gamma=\gamma^*=2/\sqrt3`$ for $`\ell_1(\iota)\oplus_2H`$, if $`\iota`$ is infinite and the nonzero real inner product space $`H`$ has a dense subset of cardinality at most that of $`\iota`$ |
| Theorem 3 | `gamma_absSum` | $`\gamma=\gamma^*=1`$ for $`\ell_1(\iota)\times\ell_1(\iota)`$ with the norm $`N(\lVert y\rVert,\lVert z\rVert)`$, for every infinite $`\iota`$ and every absolute norm $`N`$ |
| Cases of the source problems | `gamma_l1_real`, `gamma_l1_l2` | $`\gamma=\gamma^*=2/\sqrt3`$ for $`\ell_1\oplus_2\mathbb R`$ and $`\ell_1\oplus_2\ell_2`$ |
| Independence of $`p`$ | `gamma_l1_lp_l1` | $`\gamma=\gamma^*=1`$ for $`\ell_1(\iota)\oplus_p\ell_1(\iota)`$, for every infinite $`\iota`$ and every $`p\in[1,\infty]`$ |
| Remark 1 of Section 5 | `gamma_plane` | $`\gamma=\gamma^*=2/\sqrt3`$ for the Euclidean plane |

The space $`H`$ need not be complete in Theorems 1 and 2, so they contain the written statements on Hilbert spaces. The general inequalities $`1\le\gamma(X)`$ for a nonzero real normed space and $`\gamma(X)\le\gamma^*(X)`$ are `one_le_gamma` and `gamma_le_gammaStar`. The theorem `gamma_l1_separable` is Theorem 2 for a separable $`H`$.

**Lean excerpt**

```lean
theorem two_div_sqrt_three_le_gamma :
    ENNReal.ofReal (2 / √3) ≤ gamma (WithLp 2 (Y × H))

theorem gamma_l1_hilbert [Infinite ι] [Nontrivial H]
    (hH : ∃ S : Set H, Dense S ∧ lift.{u} #S ≤ lift.{v} #ι) :
    gamma (WithLp 2 (L1 ι × H)) = ENNReal.ofReal (2 / √3) ∧
      gammaStar (WithLp 2 (L1 ι × H)) = ENNReal.ofReal (2 / √3)

theorem gamma_absSum [Infinite ι] :
    gamma (AbsSum N (L1 ι) (L1 ι)) = 1 ∧ gammaStar (AbsSum N (L1 ι) (L1 ι)) = 1
```

The variables `Y`, `H`, `ι` and `N` are declared before these statements in the source.

## How the Lean proof follows the written proof

- The recursion over $`\kappa`$ uses a well-order of `ι` in which every initial segment has smaller cardinality than `ι`. The theorem `exists_good_subgroup` states it once, for both upper bounds.
- `step_one` is Step 1 of Lemma 5, stated for a family of points of $`\mathbb R\times H`$. `step_good` is Lemma 5 in the form that the recursion needs: it states that the new generator $`P`$ has distance at most $`R`$ from $`Q`$ and uses no new coordinate except $`\beta`$. The explicit form of $`P`$ is in the proof. The property (G3) is stated for the three elements 0, $`x`$ and $`y`$, which is equivalent for a subgroup.
- In Lemma 6 (`AbsoluteNorm.exists_unit_vector`) the unit vectors of the quadrant are parametrized by the segment from $`(1,0)`$ to $`(0,1)`$ and not by the polar angle.
- The monotonicity of an absolute norm, which the written proof cites as well known, is proved in `AbsoluteNorm.val_mono`.

## Scope

Remark 1 of Section 5, the value for the Euclidean plane, is `gamma_plane`. The comments in Remarks 2 and 3 are not formalized. The Lean proof does not use the script `check.py`.

## Source

- [Main file with the cases of the source problems](../../lean/Conjectures/L1SumsPackingConstant.lean)
- [Definitions and Theorem 1](../../lean/Conjectures/L1SumsPackingConstant/Basic.lean)
- [The space of summable families and the recursion](../../lean/Conjectures/L1SumsPackingConstant/Recursion.lean)
- [Step 1 of Lemma 5](../../lean/Conjectures/L1SumsPackingConstant/HilbertStep.lean)
- [Lemma 5 and Theorem 2](../../lean/Conjectures/L1SumsPackingConstant/HilbertSum.lean)
- [Absolute norms and Lemma 6](../../lean/Conjectures/L1SumsPackingConstant/Quadrant.lean)
- [Theorem 3 and the sums for all exponents](../../lean/Conjectures/L1SumsPackingConstant/TwoCopies.lean)
