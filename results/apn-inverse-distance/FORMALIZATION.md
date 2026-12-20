# Lean formalization of the APN distance bound

The target is the [written proof](PROOF.md) of the inverse-function part of [Mihaila and Thornburgh, Open Problem 8.5](https://arxiv.org/pdf/2509.02280v3#page=27). The final statement is `APNInverseDistance.apn_inverse_distance`. It is stated for every field $`F`$ of characteristic two with $`2^n`$ elements, $`n \ge 3`$ odd. Lean's inversion `fun x => x⁻¹` is the map $`I`$, with $`I(0)=0`$. Distance is Mathlib's `hammingDist`. A map $`G`$ is APN when each equation $`G(z+a)+G(z)=b`$ with $`a \ne 0`$ has at most two solutions. The quantity `ell F n` is $`\ell = \lceil (Q-5-M)/6 \rceil`$, where $`Q`$ is the order of $`F`$ and $`M`$ is the largest absolute value of a Kloosterman sum $`K(v)=\sum_{z \ne 0} \chi(vz+z^{-1})`$ over $`v \ne 0`$. The character $`\chi`$ comes from the absolute trace $`y + y^2 + \dots + y^{2^{n-1}}`$. For every APN map $`G \ne I`$, with $`d = d(I,G)`$, the theorem proves the four claims below.

```math
d \ge \ell + 1,\qquad d \ge \ell + 2,\qquad 2\ell \le d + \sqrt{2Q + (6\sqrt Q + 20)\,d},\qquad d \ge Q/3 - 9\,Q^{3/4}.
```

**Lean excerpt**

```lean
theorem apn_inverse_distance (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hn3 : 3 ≤ n)
    (hW : WeilBound F n) (hK : KloostermanBound F n) {G : F → F} (hG : IsAPN G)
    (hne : G ≠ fun x => x⁻¹) :
    ell F n + 1 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) ∧
    ell F n + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) ∧
    2 * (ell F n : ℝ) ≤ (hammingDist G (fun x : F => x⁻¹) : ℝ) +
      Real.sqrt (2 * Fintype.card F + (6 * Real.sqrt (Fintype.card F) + 20) *
        (hammingDist G (fun x : F => x⁻¹) : ℝ)) ∧
    (Fintype.card F : ℝ) / 3 - 9 * (Fintype.card F : ℝ) ^ ((3 : ℝ) / 4) ≤
      (hammingDist G (fun x : F => x⁻¹) : ℝ)
```

The theorem `APNInverseDistance.dist_ne_ell_add_one` states that the Theorem 1.3 bound is never attained: $`d \ne \ell + 1`$. The theorem `APNInverseDistance.ell_add_two_le_dist` gives $`d \ge \ell + 2`$ alone.

## Hypotheses

Mathlib does not contain Weil's bound, so two of its special cases enter as explicit hypotheses. No other assumption is made.

- `WeilBound F n` covers a rational function $`f(z) = c_0 + \sum_{p \in P} c_p/(z-p)`$ with a nonempty set $`P`$ of distinct finite simple poles and nonzero residues. It states $`\lvert \sum_{z \notin P} \chi(f(z)) \rvert \le 2(\lvert P \rvert - 1)\sqrt Q + 1`$, which is the case of Weil's bound used in the written proof. It enters `two_ell_le`, the case $`n \ge 11`$ of $`d \ge \ell + 2`$, and the asymptotic bound.
- `KloostermanBound F n` is the weak Weil bound $`\lvert K(v) \rvert \le 2\sqrt Q + 1`$ for $`v \ne 0`$. It enters only the case $`n \ge 11`$ of $`d \ge \ell + 2`$ and the asymptotic bound.

**Lean excerpt**

```lean
def WeilBound (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Prop :=
  ∀ (P : Finset F) (c : F → F) (c₀ : F), P.Nonempty → (∀ p ∈ P, c p ≠ 0) →
    |((∑ z ∈ univ \ P, chi n (c₀ + ∑ p ∈ P, c p / (z - p)) : ℤ) : ℝ)| ≤
      2 * ((P.card : ℝ) - 1) * Real.sqrt (Fintype.card F) + 1

def KloostermanBound (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) : Prop :=
  ∀ v : F, v ≠ 0 → |(kloosterman n v : ℝ)| ≤ 2 * Real.sqrt (Fintype.card F) + 1
```

The bound $`d \ge \ell + 1`$ (`ell_add_one_le_dist`) uses neither hypothesis. Mihaila–Thornburgh Theorem 6.3, the lower bound $`\ell \le \lvert \mathcal T(x,g) \rvert`$ for every $`g \ne x^{-1}`$, is proved in the module (`ell_le_card_T`) by a Möbius substitution. It is not assumed. The small dimensions $`n \in \{3,5,7,9\}`$ of $`d \ge \ell + 2`$ (`ell_add_two_le_dist_of_small`) also use neither hypothesis.

## Structure

- [`Basic.lean`](../../lean/Conjectures/APNInverseDistance/Basic.lean) covers the trace and character, and the derivative of the inverse with the criterion `Good`. It also defines the triples $`\mathcal T(x,g)`$ and their union $`E(x,g)`$ with $`\lvert E \rvert = 3 \lvert \mathcal T \rvert`$. It contains the partial fractions and the pairwise correlation bound $`6\sqrt Q + 19`$, derived from `WeilBound`.
- [`Counting.lean`](../../lean/Conjectures/APNInverseDistance/Counting.lean) proves that each triple meets a changed input, the equality structure at $`d = \ell + 1`$, and the Cauchy–Schwarz inequality `main_inequality`.
- [`Thm63.lean`](../../lean/Conjectures/APNInverseDistance/Thm63.lean) defines `kloosterman`, `Mmax` and `ell`, and proves Theorem 6.3.
- [`Large.lean`](../../lean/Conjectures/APNInverseDistance/Large.lean) proves `ell_add_one_le_dist`, `two_ell_le`, `ell_add_two_le_dist_of_large` (for $`n \ge 11`$) and `dist_ge_asymptotic`.
- [`SmallCase.lean`](../../lean/Conjectures/APNInverseDistance/SmallCase.lean) reduces $`d \ge \ell + 2`$ in a fixed dimension to a gap statement or to the forced-pair obstruction of the written proof.
- [`Model.lean`](../../lean/Conjectures/APNInverseDistance/Model.lean) defines a concrete model of $`\mathbb F_{2^n}`$ on the naturals below $`2^n`$, using packed exponential and logarithm tables for a primitive polynomial. Boolean checks of the tables imply an isomorphism onto any field `F` of order $`2^n`$ (`exists_model`). The model has a root of the polynomial, obtained from the splitting of $`X^Q - X`$. Counts, characters and Kloosterman sums transfer along it.
- [`Certificate.lean`](../../lean/Conjectures/APNInverseDistance/Certificate.lean) defines the Boolean checkers `certCheck` and `gapCheck` and proves them sound.
- [`Dim3.lean`](../../lean/Conjectures/APNInverseDistance/Dim3.lean), [`Dim5.lean`](../../lean/Conjectures/APNInverseDistance/Dim5.lean), [`Dim7.lean`](../../lean/Conjectures/APNInverseDistance/Dim7.lean) and [`Dim9.lean`](../../lean/Conjectures/APNInverseDistance/Dim9.lean) hold the certificates. They use the moduli `0xb`, `0x25`, `0x83` and `0x211`. Dimensions 3 and 7 use the gap argument: every normalized row has at least $`m`$ triples, while one Kloosterman sum forces $`\ell \lt m`$. Dimensions 5 and 9 use the forced-pair obstruction with $`\ell = 3`$ and $`\ell = 77`$. Each check is a `decide +kernel` evaluation. Dimension 9 is split into eighteen declarations so that each one stays within the package memory limit.
- [`APNInverseDistance.lean`](../../lean/Conjectures/APNInverseDistance.lean) assembles the main theorem.

## Coverage

The module covers every explicit statement of the written proof for all odd $`n \ge 3`$. Those statements are Theorem 1.3, the improvement $`d \ge \ell + 2`$ (so Theorem 1.3 is never attained), the explicit inequality, and the bound $`Q/3 - 9Q^{3/4}`$. The last makes the $`O(Q^{3/4})`$ term explicit with constant 9, and its proof derives it from the explicit inequality via the Kloosterman bound. With this constant the right side is positive only when $`Q^{1/4} \gt 27`$, that is, for odd $`n \ge 21`$. For smaller $`n`$ the bound is vacuous. It is a faithful explicit form of the asymptotic claim, not a useful bound in small dimensions. The module does not prove Weil's bound. Both character-sum hypotheses are classical consequences of Weil's theorem, but here they remain explicit assumptions, and a complete unconditional proof would need them discharged. The module does not address the optimal distance or the other bounds in Open Problem 8.5.

## Verification

All files compile under the pinned toolchain with `lake env lean -DwarningAsError=true`. `lake build Conjectures.APNInverseDistance` succeeds. The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The source has no `sorry`, `native_decide`, `implemented_by` or custom axiom. The module is imported by `lean/Conjectures.lean`, and its main theorems are registered in the axiom audit of `scripts/verify_lean.sh`.

[Lean source](../../lean/Conjectures/APNInverseDistance.lean)
