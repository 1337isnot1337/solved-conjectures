import Conjectures.MinimalSpanningForests.Constants
import Conjectures.UniquenessThresholdSpanningTrees.Graph
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The constants

`bb R` is the number of elements of the ball of radius `R`, and `eps R` is the number `ε` of the
written proof, with other numerical constants. The condition `Big R` says that `R` is large. It holds
for all but finitely many `R`, by `eventually_big`.
-/

open scoped ENNReal
open MinimalSpanningForests (tsum_geom)

namespace UniquenessThresholdSpanningTrees

noncomputable section

/-- The number of elements of the ball of radius `R` in `A`. -/
def bb (R : ℕ) : ℕ := (Ball R).card

/-- The radius `R` is large. -/
def Big (R : ℕ) : Prop := 1 ≤ R ∧ 10 ^ 100 * bb R ^ 40 ≤ 2 ^ (bb R / 10000)

lemma bb_pos (R : ℕ) : 0 < bb R := card_Ball_pos R

/-- Exponential growth. -/
lemma bb_growth (R : ℕ) : (5 / 4 : ℝ) ^ R ≤ bb R := by
  induction R with
  | zero => rw [pow_zero]; exact_mod_cast bb_pos 0
  | succ R ih =>
    have h : (5 : ℝ) * bb R ≤ 4 * bb (R + 1) := by exact_mod_cast card_Ball_growth R
    rw [pow_succ]; linarith

lemma tendsto_bb : Filter.Tendsto bb Filter.atTop Filter.atTop := by
  have h := Filter.tendsto_atTop_mono bb_growth
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5 / 4))
  exact tendsto_natCast_atTop_iff.1 h

/-- **Every sufficiently large `R` is large in the sense of `Big`.** -/
theorem eventually_big : ∀ᶠ R in Filter.atTop, Big R := by
  have h1 : Filter.Tendsto (fun u : ℕ ↦ (u : ℝ) ^ 40 / 2 ^ u) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt 40 (by norm_num)
  have h2 : ∀ᶠ u : ℕ in Filter.atTop, (u : ℝ) ^ 40 / 2 ^ u < 1 / (10 ^ 100 * 20000 ^ 40) :=
    h1.eventually_lt_const (by positivity)
  have h3 : Filter.Tendsto (fun R ↦ bb R / 10000) Filter.atTop Filter.atTop :=
    (Nat.tendsto_div_const_atTop (by norm_num)).comp tendsto_bb
  filter_upwards [h3.eventually h2, h3.eventually_ge_atTop 1, Filter.eventually_ge_atTop 1]
    with R h4 h5 h6
  refine ⟨h6, ?_⟩
  have h7 : bb R ≤ 20000 * (bb R / 10000) := by omega
  have h7' : (bb R : ℝ) ≤ 20000 * ((bb R / 10000 : ℕ) : ℝ) := by exact_mod_cast h7
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at h4
  have h8 : (10 : ℝ) ^ 100 * (bb R : ℝ) ^ 40 ≤ 2 ^ (bb R / 10000) := by
    calc (10 : ℝ) ^ 100 * (bb R : ℝ) ^ 40
        ≤ 10 ^ 100 * (20000 * ((bb R / 10000 : ℕ) : ℝ)) ^ 40 := by gcongr
      _ = ((bb R / 10000 : ℕ) : ℝ) ^ 40 * (10 ^ 100 * 20000 ^ 40) := by rw [mul_pow]; ring
      _ ≤ _ := h4.le
  exact_mod_cast h8

/-- The number `ε`. -/
def epsR (R : ℕ) : ℝ := 12 * bb R / 2 ^ (bb R / 10000)

/-- The number `ε`, as an extended nonnegative real number. -/
def eps (R : ℕ) : ℝ≥0∞ := ENNReal.ofReal (epsR R)

/-- The probability that an edge is closed. -/
def qc (p : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 - p)

/-- The number `θ = (1 - p)^{κN - 2}`. -/
def th (R : ℕ) (p : ℝ) : ℝ≥0∞ := qc p ^ (bb R / 72 - 2)

/-- An upper bound for the square root of `θ`. -/
def sth (R : ℕ) : ℝ≥0∞ := ENNReal.ofReal (1 / 2 ^ (bb R / 10000))

/-- The bound `e d` for the growth of the number of connected sets. -/
def grow (R : ℕ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp 1 * ((bb R + 1 : ℕ) : ℝ))

lemma Big.large {R : ℕ} (h : Big R) : 10000 ≤ bb R := by
  by_contra hcon
  have h1 : bb R / 10000 = 0 := by omega
  have h2 := h.2
  rw [h1, pow_zero] at h2
  have h3 := Nat.pow_pos (n := 40) (bb_pos R)
  have h4 : 10 ^ 100 * 1 ≤ 10 ^ 100 * bb R ^ 40 := Nat.mul_le_mul_left _ h3
  have h5 := h4.trans h2
  norm_num at h5

lemma epsR_nonneg (R : ℕ) : 0 ≤ epsR R := by unfold epsR; positivity

/-- `ε N^39 ≤ 10⁻⁹⁸`. -/
lemma Big.small {R : ℕ} (h : Big R) {k : ℕ} (hk : k ≤ 39) :
    epsR R * (bb R : ℝ) ^ k ≤ 1 / 10 ^ 98 := by
  have h1 : (10 : ℝ) ^ 100 * (bb R : ℝ) ^ 40 ≤ 2 ^ (bb R / 10000) := by exact_mod_cast h.2
  have h2 : (1 : ℝ) ≤ bb R := by exact_mod_cast bb_pos R
  calc epsR R * (bb R : ℝ) ^ k ≤ epsR R * (bb R : ℝ) ^ 39 := by
        have := epsR_nonneg R; gcongr
    _ ≤ _ := by
      rw [epsR, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc (12 * (bb R : ℝ)) * bb R ^ 39 * 10 ^ 98 ≤ 10 ^ 100 * (bb R : ℝ) ^ 40 := by
            have : (0 : ℝ) ≤ (bb R : ℝ) ^ 40 := by positivity
            nlinarith
        _ ≤ 1 * 2 ^ (bb R / 10000) := by rw [one_mul]; exact h1

lemma Big.epsR_le {R : ℕ} (h : Big R) : epsR R ≤ 1 / 10 ^ 98 := by
  have := h.small (k := 0) (by norm_num)
  simpa using this

lemma qc_le_half {p : ℝ} (h : 1 / 2 ≤ p) : qc p ≤ ENNReal.ofReal (1 / 2) :=
  ENNReal.ofReal_le_ofReal (by linarith)

lemma qc_le_one {p : ℝ} (h : 0 ≤ p) : qc p ≤ 1 := by
  rw [qc, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

lemma sth_le_one (R : ℕ) : sth R ≤ 1 := by
  rw [sth, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_one (by positivity)]
  exact one_le_pow₀ (by norm_num)

lemma th_le {R : ℕ} (hR : Big R) {p : ℝ} (h : 1 / 2 ≤ p) : th R p ≤ sth R ^ 2 := by
  have h0 := hR.large
  refine (pow_le_pow_left' (qc_le_half h) _).trans ?_
  rw [sth, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div, one_div, inv_pow, inv_pow, ← pow_mul]
  gcongr
  · norm_num
  · omega

/-- `q^{κN} = θ q²`. -/
lemma qc_pow {R : ℕ} (hR : Big R) (p : ℝ) : qc p ^ (bb R / 72) = th R p * qc p ^ 2 := by
  have h0 := hR.large
  rw [th, ← pow_add]; congr 1; omega

lemma th_le_one {R : ℕ} {p : ℝ} (h : 0 ≤ p) : th R p ≤ 1 := pow_le_one' (qc_le_one h) _

lemma grow_mul {R : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    grow R * ENNReal.ofReal x ≤ ENNReal.ofReal (6 * bb R * x) := by
  rw [grow, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  push_cast
  have h1 := Real.exp_one_lt_d9
  have h3 : (1 : ℝ) ≤ bb R := by exact_mod_cast bb_pos R
  calc Real.exp 1 * (bb R + 1) * x ≤ 3 * (2 * bb R) * x := by gcongr <;> linarith
    _ = _ := by ring

lemma grow_sth {R : ℕ} : grow R * sth R ≤ ENNReal.ofReal (epsR R / 2) := by
  refine (grow_mul (by positivity)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  rw [epsR]; ring

lemma half_eq : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

/-- The sum `∑ (e d √θ)ⁿ` is at most `ε`. -/
lemma tsum_grow_sth {R : ℕ} (h : Big R) : ∑' n : ℕ, (grow R * sth R) ^ (n + 1) ≤ eps R := by
  have h1 := h.epsR_le
  have h2 : grow R * sth R ≤ 2⁻¹ := by
    refine grow_sth.trans ?_
    rw [half_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    linarith
  refine (tsum_geom h2).trans ?_
  calc 2 * (grow R * sth R) ≤ 2 * ENNReal.ofReal (epsR R / 2) := by gcongr; exact grow_sth
    _ = eps R := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), eps]; congr 1; ring

lemma eps_le_one {R : ℕ} (h : Big R) : eps R ≤ 1 := by
  rw [eps, ← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (h.epsR_le.trans (by norm_num))

lemma sth_mul_le {R : ℕ} (h : Big R) : sth R * (1 + eps R) ≤ eps R := by
  calc sth R * (1 + eps R) ≤ sth R * 2 := by
        gcongr
        rw [← one_add_one_eq_two]
        gcongr
        exact eps_le_one h
    _ ≤ eps R := by
      rw [sth, eps, epsR, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : (1 : ℝ) ≤ bb R := by exact_mod_cast bb_pos R
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma grow_eps {R : ℕ} (h : Big R) : grow R * eps R ≤ 2⁻¹ := by
  refine (grow_mul (epsR_nonneg R)).trans ?_
  rw [half_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have := h.small (k := 1) (by norm_num)
  rw [pow_one] at this
  norm_num at this
  linarith

end

end UniquenessThresholdSpanningTrees
