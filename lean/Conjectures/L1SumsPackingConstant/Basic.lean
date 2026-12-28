import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Packing and covering constants: definitions and the lower bound

This module defines the simultaneous packing and covering constant `gamma X` and its subgroup
version `gammaStar X`, and proves the lower bound `2 / √3` for `Y ⊕₂ H` when `H` is a nonzero real
inner product space (Theorem 1 of the written proof).

The constants are infima in `ℝ≥0∞`, so an empty family of radii would give `∞` and not the
junk value `0`.
-/

open scoped ENNReal

namespace L1SumsPackingConstant

/-- `D` is 2-separated: different points of `D` have distance at least 2. -/
def TwoSeparated {X : Type*} [NormedAddCommGroup X] (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → 2 ≤ ‖x - y‖

/-- `D` is `r`-dense: every point has distance at most `r` from some point of `D`. -/
def RDense {X : Type*} [NormedAddCommGroup X] (D : Set X) (r : ℝ) : Prop :=
  ∀ x : X, ∃ d ∈ D, ‖x - d‖ ≤ r

/-- The infimum of all `r > 0` for which some 2-separated set is `r`-dense. -/
noncomputable def gamma (X : Type*) [NormedAddCommGroup X] : ℝ≥0∞ :=
  sInf {s | ∃ r : ℝ, 0 < r ∧ s = ENNReal.ofReal r ∧
    ∃ D : Set X, TwoSeparated D ∧ RDense D r}

/-- The infimum of all `r > 0` for which some 2-separated additive subgroup is `r`-dense. -/
noncomputable def gammaStar (X : Type*) [NormedAddCommGroup X] : ℝ≥0∞ :=
  sInf {s | ∃ r : ℝ, 0 < r ∧ s = ENNReal.ofReal r ∧
    ∃ D : AddSubgroup X, TwoSeparated (D : Set X) ∧ RDense (D : Set X) r}

section general

variable {X : Type*} [NormedAddCommGroup X]

theorem gamma_le_gammaStar : gamma X ≤ gammaStar X := by
  refine sInf_le_sInf ?_
  rintro s ⟨r, hr, hs, D, h⟩
  exact ⟨r, hr, hs, D, h⟩

/-- A lower bound for `gamma` follows if no smaller radius is possible. -/
theorem le_gamma {c : ℝ}
    (h : ∀ r : ℝ, r < c → ∀ D : Set X, TwoSeparated D → RDense D r → False) :
    ENNReal.ofReal c ≤ gamma X := by
  refine le_sInf ?_
  rintro s ⟨r, -, rfl, D, hD, hr⟩
  refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => h r hlt D hD hr)

/-- An upper bound for `gammaStar` follows from one 2-separated subgroup that is `r`-dense for
every `r > c`. -/
theorem gammaStar_le {c : ℝ} (hc : 0 < c) (D : AddSubgroup X) (hD : TwoSeparated (D : Set X))
    (h : ∀ ε : ℝ, 0 < ε → RDense (D : Set X) (c + ε)) :
    gammaStar X ≤ ENNReal.ofReal c := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  refine sInf_le ⟨c + ε, by positivity, ?_, D, hD, h ε hε'⟩
  rw [ENNReal.ofReal_add hc.le hε'.le, ENNReal.ofReal_coe_nnreal]

/-- For a subgroup, 2-separation only concerns the norms of the nonzero elements. -/
theorem twoSeparated_subgroup {D : AddSubgroup X} (h : ∀ x ∈ D, x ≠ 0 → 2 ≤ ‖x‖) :
    TwoSeparated (D : Set X) := fun _ hx _ hy hxy =>
  h _ (D.sub_mem hx hy) (sub_ne_zero.2 hxy)

/-- In a nonzero real normed space, `gamma` is at least 1. -/
theorem one_le_gamma [NormedSpace ℝ X] [Nontrivial X] : 1 ≤ gamma X := by
  rw [← ENNReal.ofReal_one]
  refine le_gamma fun r hr D hD hrD => ?_
  obtain ⟨d, hd, -⟩ := hrD 0
  obtain ⟨u, hu⟩ := exists_norm_eq X (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨e, he, hed⟩ := hrD (d + u)
  by_cases h : e = d
  · subst h
    rw [add_sub_cancel_left] at hed
    linarith
  · have h1 := hD e he d hd h
    have h2 : ‖e - d‖ ≤ ‖u‖ + ‖d + u - e‖ := by
      have : e - d = u - (d + u - e) := by abel
      rw [this]; exact norm_sub_le _ _
    linarith

end general

section lower

/-- The scalar contradiction at the end of the lower bound. -/
theorem lower_scalar {R A B m n x : ℝ} (hR : 1 < R ^ 2) (hR' : 3 * R ^ 2 < 4)
    (hAB : A ^ 2 + B ^ 2 ≤ 4 * (R ^ 2 - 1)) (hx : x = m ^ 2 + n ^ 2) (hxR : x < R ^ 2)
    (h : 4 - R ^ 2 - x ≤ A * m + B * n) : False := by
  have h0 : 0 < 4 - R ^ 2 - x := by linarith
  have h1 : (4 - R ^ 2 - x) ^ 2 ≤ (A * m + B * n) ^ 2 := by gcongr
  have h2 : (A * m + B * n) ^ 2 ≤ (A ^ 2 + B ^ 2) * x := by
    rw [hx]; nlinarith [sq_nonneg (A * n - B * m)]
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have h3 : (A ^ 2 + B ^ 2) * x ≤ 4 * (R ^ 2 - 1) * x := by gcongr
  have h4 : 4 * (R ^ 2 - 1) * x ≤ 4 * (R ^ 2 - 1) * R ^ 2 := by
    have : 0 ≤ 4 * (R ^ 2 - 1) := by linarith
    gcongr
  have h5 : (4 - 2 * R ^ 2) ^ 2 ≤ (4 - R ^ 2 - x) ^ 2 := by
    have : 0 ≤ 4 - 2 * R ^ 2 := by linarith
    have : 4 - 2 * R ^ 2 ≤ 4 - R ^ 2 - x := by linarith
    gcongr
  nlinarith

/-- The two separation inequalities for the third point contradict the density at `Q`. Here `m`
and `n` are the norms of the two components of the step from `Q`, and `i` is the inner product of
the second component with the unit vector. -/
theorem lower_separation {R l c e g t m n i f₀ f₁ : ℝ} (hR1 : 1 < R) (hR : 3 * R ^ 2 < 4)
    (hc : e + g = t) (he : e ^ 2 = R ^ 2 - c ^ 2) (hg : g ^ 2 = R ^ 2 - (l + c) ^ 2)
    (h4 : 4 ≤ l ^ 2 + t ^ 2) (hi : |i| ≤ n)
    (h0 : 4 ≤ f₀ + (e ^ 2 + 2 * e * i + n ^ 2))
    (h1 : 4 ≤ f₁ + ((-g) ^ 2 + 2 * (-g) * i + n ^ 2))
    (hf₀ : f₀ ≤ (c + m) ^ 2) (hf₁ : f₁ ≤ (l + c + m) ^ 2)
    (hq : m ^ 2 + n ^ 2 < R ^ 2) : False := by
  have hAB : (l + 2 * c) ^ 2 + (e - g) ^ 2 ≤ 4 * (R ^ 2 - 1) := by
    subst hc; linarith
  have h2 : (e - g) * i ≤ |e - g| * n := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; gcongr
  have hfin : 4 - R ^ 2 - (m ^ 2 + n ^ 2) ≤ (l + 2 * c) * m + |e - g| * n := by
    linarith
  exact lower_scalar (by nlinarith) hR (by rwa [sq_abs]) rfl hq hfin

variable {Y H : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H]

/-- No 2-separated set containing 0 has all distances less than `R` if `1 < R < 2 / √3`. -/
theorem lower_aux {R : ℝ} (hR1 : 1 < R) (hR : 3 * R ^ 2 < 4) (D : Set (WithLp 2 (Y × H)))
    (hD : TwoSeparated D) (h0 : 0 ∈ D) (hd : ∀ x, ∃ d ∈ D, ‖x - d‖ < R) : False := by
  have hR0 : 0 < R := by linarith
  have key : ∀ x : WithLp 2 (Y × H), ‖x‖ < R → ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 < R ^ 2 := by
    intro x hx
    rw [← WithLp.prod_norm_sq_eq_of_L2]; gcongr
  have key2 : ∀ x : WithLp 2 (Y × H), 2 ≤ ‖x‖ → 4 ≤ ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := by
    intro x hx
    rw [← WithLp.prod_norm_sq_eq_of_L2]; nlinarith
  obtain ⟨σ, hσ⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨P₁, hP₁, hP₁R⟩ := hd (WithLp.toLp 2 (0, R • σ))
  have hP₁' := key _ hP₁R
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd, zero_sub, norm_neg] at hP₁'
  have hRσ : ‖R • σ‖ = R := by rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg hR0.le]
  have hP0 : P₁ ≠ 0 := by
    rintro rfl
    simp only [WithLp.zero_fst, WithLp.zero_snd, norm_zero, sub_zero, hRσ] at hP₁'
    linarith
  have hP4 := key2 _ (by simpa using hD P₁ hP₁ 0 h0 hP0)
  set l := ‖P₁.fst‖ with hl
  set t := ‖P₁.snd‖ with ht
  have hl0 : 0 ≤ l := norm_nonneg _
  have ht0 : 0 ≤ t := norm_nonneg _
  have hlR : l < R := by
    nlinarith [sq_nonneg ‖R • σ - P₁.snd‖]
  have htR : t < R + √(R ^ 2 - l ^ 2) := by
    have h1 : ‖R • σ - P₁.snd‖ < √(R ^ 2 - l ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have h2 : ‖P₁.snd‖ ≤ ‖R • σ‖ + ‖R • σ - P₁.snd‖ := by
      have : P₁.snd = R • σ - (R • σ - P₁.snd) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    linarith
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hP4; nlinarith
  -- the intermediate value step
  let φ : ℝ → ℝ := fun c => √(R ^ 2 - c ^ 2) + √(R ^ 2 - (l + c) ^ 2)
  have hφ : ContinuousOn φ (Set.Icc 0 (R - l)) := by fun_prop
  have hφ0 : t ≤ φ 0 := by
    have : √(R ^ 2) = R := Real.sqrt_sq hR0.le
    simp only [φ, add_zero]
    norm_num [this]
    exact htR.le
  have hφ1 : φ (R - l) ≤ t := by
    simp only [φ, add_sub_cancel, sub_self, Real.sqrt_zero, add_zero]
    refine Real.sqrt_le_iff.2 ⟨ht0, ?_⟩
    nlinarith [sq_nonneg (R - l)]
  obtain ⟨c, ⟨hc0, hcR⟩, hc⟩ :=
    intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ R - l) hφ ⟨hφ1, hφ0⟩
  simp only [φ] at hc
  set e := √(R ^ 2 - c ^ 2) with he
  set g := √(R ^ 2 - (l + c) ^ 2) with hg
  have he2 : e ^ 2 = R ^ 2 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hg2 : g ^ 2 = R ^ 2 - (l + c) ^ 2 := Real.sq_sqrt (by nlinarith)
  -- the vector `y`
  obtain ⟨y, hy, hy1⟩ : ∃ y : Y, ‖y‖ = c ∧ ‖y - P₁.fst‖ = l + c := by
    rcases hl0.lt_or_eq with h | h
    · refine ⟨-(c / l) • P₁.fst, ?_, ?_⟩
      · rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), ← hl]
        field_simp
      · have : -(c / l) • P₁.fst - P₁.fst = -((c / l + 1) • P₁.fst) := by module
        rw [this, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity), ← hl]
        field_simp
        ring
    · obtain ⟨y, hy⟩ := exists_norm_eq Y hc0
      have : P₁.fst = 0 := norm_eq_zero.1 (hl ▸ h.symm)
      exact ⟨y, hy, by rw [this, sub_zero, hy, ← h, zero_add]⟩
  let τ : H := t⁻¹ • P₁.snd
  have hτ : ‖τ‖ = 1 := by
    rw [norm_smul, ← ht, norm_inv, Real.norm_of_nonneg ht0, inv_mul_cancel₀ htpos.ne']
  have hτP : P₁.snd = t • τ := by rw [smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]
  obtain ⟨P₂, hP₂, hP₂R⟩ := hd (WithLp.toLp 2 (y, e • τ))
  have hq := key _ hP₂R
  simp only [WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd] at hq
  have hP₂0 : P₂ ≠ 0 := by
    rintro rfl
    simp only [WithLp.zero_fst, WithLp.zero_snd, sub_zero, norm_smul, hτ, hy, mul_one,
      Real.norm_eq_abs, sq_abs] at hq
    linarith
  have hP₂1 : P₂ ≠ P₁ := by
    rintro rfl
    have : e • τ - P₂.snd = (-g) • τ := by rw [hτP, ← sub_smul]; congr 1; linarith
    rw [this, hy1, norm_smul, hτ, mul_one, Real.norm_eq_abs, sq_abs] at hq
    nlinarith
  have h40 := key2 _ (by simpa using hD P₂ hP₂ 0 h0 hP₂0)
  have h41 := key2 _ (hD P₂ hP₂ P₁ hP₁ hP₂1)
  simp only [WithLp.sub_fst, WithLp.sub_snd] at h41
  set u := y - P₂.fst with hu
  set v := P₂.snd - e • τ with hv
  have hv' : ‖e • τ - P₂.snd‖ = ‖v‖ := norm_sub_rev _ _
  rw [hv'] at hq
  have b0 : ‖P₂.fst‖ ≤ c + ‖u‖ := by
    have : P₂.fst = y - u := by simp [hu]
    rw [this, ← hy]; exact norm_sub_le _ _
  have b1 : ‖P₂.fst - P₁.fst‖ ≤ l + c + ‖u‖ := by
    have : P₂.fst - P₁.fst = (y - P₁.fst) - u := by simp [hu]
    rw [this, ← hy1]; exact norm_sub_le _ _
  have hττ : ∀ x : ℝ, ‖x • τ + v‖ ^ 2 = x ^ 2 + 2 * x * inner ℝ τ v + ‖v‖ ^ 2 := by
    intro x
    rw [norm_add_sq_real, norm_smul, hτ, inner_smul_left, mul_one, Real.norm_eq_abs, sq_abs]
    simp only [conj_trivial]; ring
  have s0 : P₂.snd = e • τ + v := by simp [hv]
  have s1 : P₂.snd - P₁.snd = (-g) • τ + v := by
    rw [hτP, hv]
    have : t = e + g := hc.symm
    rw [this]; module
  rw [s0, hττ] at h40
  rw [s1, hττ] at h41
  have hin : |inner ℝ τ v| ≤ ‖v‖ := by simpa [hτ] using abs_real_inner_le_norm τ v
  have b0' : ‖P₂.fst‖ ^ 2 ≤ (c + ‖u‖) ^ 2 := by gcongr
  have b1' : ‖P₂.fst - P₁.fst‖ ^ 2 ≤ (l + c + ‖u‖) ^ 2 := by gcongr
  exact lower_separation hR1 hR hc he2 hg2 hP4 hin h40 h41 b0' b1' hq

/-- **Theorem 1.** If `Y` is a nonzero real normed space and `H` a nonzero real inner product
space, complete or not, then `γ(Y ⊕₂ H) ≥ 2 / √3`. -/
theorem two_div_sqrt_three_le_gamma :
    ENNReal.ofReal (2 / √3) ≤ gamma (WithLp 2 (Y × H)) := by
  refine le_gamma fun r hr D hD hrD => ?_
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have hR2 : (2 / √3) ^ 2 = 4 / 3 := by rw [div_pow, h3]; norm_num
  have h1 : 1 < 2 / √3 := by
    rw [one_lt_div h3']; nlinarith
  obtain ⟨R, hR, hR'⟩ := exists_between (max_lt hr h1)
  obtain ⟨hrR, h1R⟩ := max_lt_iff.1 hR
  obtain ⟨d₀, hd₀, -⟩ := hrD 0
  refine lower_aux h1R (by nlinarith) {x | x + d₀ ∈ D} ?_ (by simpa using hd₀) ?_
  · intro x hx y hy hxy
    have := hD _ hx _ hy (by simpa using hxy)
    rwa [add_sub_add_right_eq_sub] at this
  · intro x
    obtain ⟨d, hd, hxd⟩ := hrD (x + d₀)
    refine ⟨d - d₀, by simpa using hd, ?_⟩
    have : x - (d - d₀) = x + d₀ - d := by abel
    rw [this]; exact hxd.trans_lt hrR

end lower

end L1SumsPackingConstant
