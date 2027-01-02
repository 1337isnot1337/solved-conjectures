import Conjectures.Erdos295UnitFractionLength.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The statements of Theorems 1–3 and the sieve estimate (3)

These are the asymptotic results of `short-intervals.md`, stated as propositions. They are
**not** proved in this module; see `FORMALIZATION.md`. Proved here:

* `short_of_excess_le`: `k(N) - (e-1)N ≤ C` with `C < (5-e)/2` forces `k(N) ≤ h(N) + 1`.
* `excess_count_of_theorem1`: Theorem 1 implies the same bound for the starts with
  `k(N) - (e-1)N ≤ C`, for each fixed `C < (5-e)/2` (the README consequence).
* `core_sub_core_eq`, `logDen_core_sub_core`: the core difference in Theorem 2 is the
  negative of the tail difference, so the bound can be stated for either.
-/

namespace Erdos295UnitFractionLength

open Finset Real

/-- `θ₀ = (4 - √7)/3`. -/
noncomputable def theta0 : ℝ := (4 - Real.sqrt 7) / 3

/-- The starts `1 ≤ N ≤ X` with `k(N) ≤ h(N) + 1`. -/
noncomputable def shortStarts (X : ℕ) : Finset ℕ := {N ∈ Icc 1 X | k N ≤ h N + 1}

/-- **Theorem 1.** For every `θ > θ₀`, `#{N ≤ X : k(N) ≤ h(N) + 1} ≪_θ X^θ`. -/
def Theorem1 : Prop :=
  ∀ θ : ℝ, theta0 < θ → ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X → ((shortStarts X).card : ℝ) ≤ C * (X : ℝ) ^ θ

/-- The starts `1 ≤ N ≤ X` with `k(N) - (e-1)N ≤ C`. -/
noncomputable def excessStarts (C : ℝ) (X : ℕ) : Finset ℕ :=
  {N ∈ Icc 1 X | (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C}

/-- If `k(N) - (e-1)N ≤ C` with `C < (5-e)/2`, then `k(N) ≤ h(N) + 1`, because
`h(N) ≥ (e-1)(N - 1/2)`. -/
theorem short_of_excess_le {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : C < (5 - Real.exp 1) / 2)
    (hk : (k N : ℝ) - (Real.exp 1 - 1) * N ≤ C) : k N ≤ h N + 1 := by
  have hh := h_lower hN
  have hlt : (k N : ℝ) < h N + 2 := by nlinarith
  have : k N < h N + 2 := by exact_mod_cast hlt
  omega

/-- **Consequence of Theorem 1** (README): for each fixed `C < (5-e)/2` and `θ > θ₀`,
`#{N ≤ X : k(N) - (e-1)N ≤ C} ≪ X^θ`. -/
theorem excess_count_of_theorem1 (h1 : Theorem1) {θ : ℝ} (hθ : theta0 < θ) {C : ℝ}
    (hC : C < (5 - Real.exp 1) / 2) :
    ∃ K : ℝ, ∀ X : ℕ, 1 ≤ X → ((excessStarts C X).card : ℝ) ≤ K * (X : ℝ) ^ θ := by
  obtain ⟨K, hK⟩ := h1 θ hθ
  refine ⟨K, fun X hX => le_trans ?_ (hK X hX)⟩
  have hsub : excessStarts C X ⊆ shortStarts X := by
    intro N hN
    simp only [excessStarts, shortStarts, mem_filter, mem_Icc] at hN ⊢
    exact ⟨hN.1, short_of_excess_le hN.1.1 hC hN.2⟩
  exact_mod_cast card_le_card hsub

/-- The logarithm `H(u)` of the positive reduced denominator of a rational number
(`H(0) = 0`). -/
noncomputable def logDen (u : ℚ) : ℝ := Real.log u.den

/-- `F(d) = d log(eX/d)` (so `F(0) = 0`). -/
noncomputable def F (X d : ℝ) : ℝ := d * Real.log (Real.exp 1 * X / d)

/-- The core `B = D ∩ [N, N²]`: the denominators at most `N²`. -/
def core (N : ℕ) (D : Finset ℕ) : Finset ℕ := {b ∈ D | b ≤ N ^ 2}

/-- The tail: the denominators above `N²`. -/
def tail (N : ℕ) (D : Finset ℕ) : Finset ℕ := {b ∈ D | N ^ 2 < b}

lemma recip_core_add_tail (N : ℕ) (D : Finset ℕ) :
    recip (core N D) + recip (tail N D) = recip D := by
  unfold recip core tail
  rw [← sum_filter_add_sum_filter_not D (fun b => b ≤ N ^ 2)]
  congr 1
  apply sum_congr _ (fun _ _ => rfl)
  ext b; simp [not_le]

/-- For two representing sets the core difference is the negative of the tail difference. -/
theorem core_sub_core_eq {N N' : ℕ} {D D' : Finset ℕ} (hD : IsRep N D) (hD' : IsRep N' D') :
    recip (core N D) - recip (core N' D') = recip (tail N' D') - recip (tail N D) := by
  have h1 := recip_core_add_tail N D
  have h2 := recip_core_add_tail N' D'
  rw [hD.2] at h1; rw [hD'.2] at h2
  linarith

lemma logDen_neg (u : ℚ) : logDen (-u) = logDen u := by
  simp [logDen]

/-- The bound in Theorem 2 may equivalently be stated for the tails. -/
theorem logDen_core_sub_core {N N' : ℕ} {D D' : Finset ℕ} (hD : IsRep N D)
    (hD' : IsRep N' D') :
    logDen (recip (core N D) - recip (core N' D')) =
      logDen (recip (tail N D) - recip (tail N' D')) := by
  rw [core_sub_core_eq hD hD', ← logDen_neg, neg_sub]

/-- The hypotheses on a representing set in Theorems 2 and 3: length at most
`(e-1)N + A log X`. -/
def ShortRep (A X : ℝ) (N : ℕ) (D : Finset ℕ) : Prop :=
  IsRep N D ∧ (D.card : ℝ) ≤ (Real.exp 1 - 1) * N + A * Real.log X

/-- **Theorem 2 (separation of the edited cores)** for fixed `A` and `θ`: there are `c, δ > 0`
such that for all sufficiently large `X`, all starts `X ≤ N < N' = N + d < 2X` with
`X^θ ≤ d ≤ δX`, and all representing sets `D, D'` at `N, N'` of lengths at most
`(e-1)N + A log X`, `(e-1)N' + A log X`, the cores satisfy `H(s(B) - s(B')) ≥ c F(d)`. -/
def Theorem2For (A θ : ℝ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ N d : ℕ, X ≤ N →
    ((N + d : ℕ) : ℝ) < 2 * X → X ^ θ ≤ d → (d : ℝ) ≤ δ * X →
    ∀ D D' : Finset ℕ, ShortRep A X N D → ShortRep A X (N + d) D' →
      c * F X d ≤ logDen (recip (core N D) - recip (core (N + d) D'))

/-- Theorem 2 for every `A > 0` and `θ₀ < θ < 1/2`. -/
def Theorem2 : Prop := ∀ A : ℝ, 0 < A → ∀ θ : ℝ, theta0 < θ → θ < 1 / 2 → Theorem2For A θ

open Classical in
/-- The starts `N ∈ [X, 2X)`. -/
noncomputable def dyadic (X : ℝ) : Finset ℕ :=
  {N ∈ range ⌈2 * X⌉₊ | X ≤ N}

/-- `D` has no denominator `y` with `X^θ ≤ log y ≤ K √X (log X)^{3/2}` (display (2)). -/
def AvoidsIntermediate (X θ K : ℝ) (D : Finset ℕ) : Prop :=
  ∀ y ∈ D, ¬ (X ^ θ ≤ Real.log y ∧ Real.log y ≤ K * Real.sqrt X * Real.log X ^ (3 / 2 : ℝ))

open Classical in
/-- **Theorem 3 (an intermediate denominator)** for fixed `A, θ, τ`: there are `a, K > 0` such
that, outside `O(X^τ)` starts `N ∈ [X, 2X)`, every representing set of length at most
`(e-1)N + A log X` has more than `a log X` terms above `N²` or a denominator `y` with (2). -/
def Theorem3For (A θ τ : ℝ) : Prop :=
  ∃ a K C X₀ : ℝ, 0 < a ∧ 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    (({N ∈ dyadic X | ∃ D, ShortRep A X N D ∧
      ((tail N D).card : ℝ) ≤ a * Real.log X ∧ AvoidsIntermediate X θ K D}).card : ℝ) ≤
      C * X ^ τ

/-- Theorem 3 for every `A > 0` and `θ₀ < θ < τ < 1/2`. -/
def Theorem3 : Prop :=
  ∀ A : ℝ, 0 < A → ∀ θ τ : ℝ, theta0 < θ → θ < τ → τ < 1 / 2 → Theorem3For A θ τ

open Classical in
/-- The final assertion of Theorem 3: for `b > 0` small enough, (2) is forced outside
`O(X^τ)` starts for all representing sets of length at most `(e-1)N + b log X`. -/
def Theorem3Length (θ τ : ℝ) : Prop :=
  ∃ b K C X₀ : ℝ, 0 < b ∧ 0 < K ∧ ∀ X : ℝ, X₀ ≤ X →
    (({N ∈ dyadic X | ∃ D, ShortRep b X N D ∧ AvoidsIntermediate X θ K D}).card : ℝ) ≤
      C * X ^ τ

open Classical in
/-- The sieve estimate (3): with `L = ⌊X^θ⌋`, a positive proportion of the integers of every
interval `(x, x + L]` with `x ≍ X` has a prime factor greater than `X^β`. The constant may
depend on the comparison constant `κ` in `X/κ ≤ x ≤ κX`. -/
def LargePrimeProportion (θ β : ℝ) : Prop :=
  ∀ κ : ℝ, 1 ≤ κ → ∃ c X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X → ∀ x : ℕ, X / κ ≤ x → (x : ℝ) ≤ κ * X →
    c * ⌊X ^ θ⌋₊ ≤
      (({n ∈ Ioc x (x + ⌊X ^ θ⌋₊) | ∃ p : ℕ, p.Prime ∧ X ^ β < p ∧ p ∣ n}).card : ℝ)

/-- Display (3) for every `θ₀ < θ < 1/2`, with some `β > 1 - θ`. -/
def SieveEstimate : Prop :=
  ∀ θ : ℝ, theta0 < θ → θ < 1 / 2 → ∃ β : ℝ, 1 - θ < β ∧ LargePrimeProportion θ β

end Erdos295UnitFractionLength
