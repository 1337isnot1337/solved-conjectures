import Conjectures.BugeaudCantorSelfNormal.Shmerkin

/-!
# Neighbourhoods of translates of a self-similar set

For a homogeneous self-similar law `σ` and a finite set of translations `w i` with disjoint
intervals of length `R`, the `σ`-mass of the closed `R ^ N`-neighbourhood of any translate of the
attractor for the maps `x ↦ R x + w i` decays exponentially in `N`, uniformly in the translate.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

/-- The uniform weights. -/
lemma weights_uniform {M : ℕ} (hM : 0 < M) : Weights fun _ : Fin M => (M : ℝ)⁻¹ :=
  ⟨fun _ => by positivity, by simp; field_simp⟩

lemma codeLaw_uniform {M : ℕ} (hM : 0 < M) {N : ℕ} (v : Fin N → Fin M) :
    codeLaw (fun _ : Fin M => (M : ℝ)⁻¹) {ω | pre N ω = v} = ENNReal.ofReal ((M : ℝ)⁻¹ ^ N) := by
  rw [codeLaw_pre (weights_uniform hM)]; simp

lemma code_neg {m : ℕ} (r : ℝ) (u : Fin m → ℝ) (ω : Code m) :
    code r (fun i => -u i) ω = -code r u ω := by
  simp [code, tsum_neg]

lemma psum_neg {m n : ℕ} (r : ℝ) (u : Fin m → ℝ) (v : Fin n → Fin m) :
    psum r (fun i => -u i) v = -psum r u v := by
  simp [psum]

/-- Power bound for the uniform law of a separated system. -/
lemma uniform_upper {M : ℕ} (hM : 2 ≤ M) {R a : ℝ} (hR0 : 0 < R) (hR1 : R < 1) {t : Fin M → ℝ}
    (hs : ∀ n, ∀ v w : Fin n → Fin M, v ≠ w → R ^ n ≤ |psum R t v - psum R t w|)
    (hc : ∀ ω, code R t ω ∈ Icc a (a + 1)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ c h : ℝ, 0 < h → ssLaw (fun _ : Fin M => (M : ℝ)⁻¹) R t (Icc c (c + h))
      ≤ ENNReal.ofReal (C * h ^ (Real.log M / -Real.log R)) := by
  classical
  have hM0 : 0 < M := by omega
  have hP := isProbabilityMeasure_ssLaw (weights_uniform hM0) R t
  have hM1 : (1 : ℝ) < M := by exact_mod_cast hM
  have hlM := Real.log_pos hM1
  have hlR := Real.log_neg hR0 hR1
  have key : ∀ N : ℕ, ∀ c h : ℝ, h ≤ R ^ N →
      ssLaw (fun _ : Fin M => (M : ℝ)⁻¹) R t (Icc c (c + h)) ≤ ENNReal.ofReal (3 * (M : ℝ)⁻¹ ^ N) := by
    intro N c h hh
    have hRN : 0 < R ^ N := by positivity
    set T : Finset (Fin N → Fin M) := Finset.univ.filter fun v =>
      psum R t v ∈ Icc (c - R ^ N * (a + 1)) (c + h - R ^ N * a) with hT
    have h1 : {ω | code R t ω ∈ Icc c (c + h)} ⊆ ⋃ v ∈ T, {ω | pre N ω = v} := by
      intro ω hω
      refine mem_iUnion₂.2 ⟨pre N ω, ?_, rfl⟩
      rw [hT, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have h2 := code_split hR0 hR1 t ω N
      have h3 := hc (shift N ω)
      simp only [mem_ofPred_eq, h2] at hω
      have h4 := mul_le_mul_of_nonneg_left h3.1 hRN.le
      have h5 := mul_le_mul_of_nonneg_left h3.2 hRN.le
      exact ⟨by linarith [hω.1], by linarith [hω.2]⟩
    have hcard : T.card ≤ 3 := by
      set f : (Fin N → Fin M) → ℕ := fun v =>
        ⌊(psum R t v - (c - R ^ N * (a + 1))) / R ^ N⌋₊ with hf
      have h6 : ∀ v ∈ T, 0 ≤ (psum R t v - (c - R ^ N * (a + 1))) / R ^ N ∧
          (psum R t v - (c - R ^ N * (a + 1))) / R ^ N ≤ 2 := by
        intro v hv
        have := (Finset.mem_filter.1 hv).2
        refine ⟨div_nonneg (by linarith [this.1]) hRN.le, ?_⟩
        rw [div_le_iff₀ hRN]; linarith [this.2]
      have h7 : T.card ≤ (Finset.range 3).card := by
        refine Finset.card_le_card_of_injOn f (fun v hv => ?_) fun v hv v' hv' hvv => ?_
        · have h8 : f v ≤ 2 := Nat.floor_le_of_le (by exact_mod_cast (h6 v hv).2)
          simp only [Finset.coe_range, mem_Iio]; omega
        · by_contra hne
          have h9 := hs N v v' hne
          have h10 := Nat.floor_le (h6 v hv).1
          have h11 := Nat.lt_floor_add_one ((psum R t v - (c - R ^ N * (a + 1))) / R ^ N)
          have h12 := Nat.floor_le (h6 v' hv').1
          have h13 := Nat.lt_floor_add_one ((psum R t v' - (c - R ^ N * (a + 1))) / R ^ N)
          change (f v : ℝ) ≤ _ at h10
          change _ < (f v : ℝ) + 1 at h11
          change (f v' : ℝ) ≤ _ at h12
          change _ < (f v' : ℝ) + 1 at h13
          rw [hvv] at h10 h11
          rw [le_div_iff₀ hRN] at h10 h12
          rw [div_lt_iff₀ hRN] at h11 h13
          exact absurd h9 (not_le.2 (abs_lt.2 ⟨by linarith, by linarith⟩))
      simpa using h7
    rw [ssLaw_apply _ _ _ measurableSet_Icc]
    refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [codeLaw_uniform hM0, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    gcongr
    exact_mod_cast hcard
  have hexp : Real.log (M : ℝ)⁻¹ / Real.log R = Real.log M / -Real.log R := by
    rw [Real.log_inv, neg_div, div_neg]
  have hpos : 0 < Real.log M / -Real.log R := div_pos hlM (by linarith)
  refine ⟨3 * M, by linarith, fun c h hh => ?_⟩
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total h 1 with h1 | h1
  · have h2 := power_of_geometric
      (G := fun x => (ssLaw (fun _ : Fin M => (M : ℝ)⁻¹) R t).real (Icc c (c + x)))
      (κ := (M : ℝ)⁻¹) (A := 3) (e := 1) hR0 hR1 (by positivity) one_pos (by norm_num)
      (fun n x _ hx => ENNReal.toReal_le_of_le_ofReal (by positivity)
        (key n c x (by simpa using hx))) hh h1 (by rw [hexp]; exact hpos.le)
    rwa [hexp, inv_inv, div_one] at h2
  · refine measureReal_le_one.trans ?_
    have := Real.one_le_rpow h1 hpos.le
    nlinarith

/-- **Uniform estimate for neighbourhoods of translates.** -/
theorem hit_bound (hSh : ShmerkinConvolution) {m : ℕ} {p u : Fin m → ℝ} {r : ℝ} (hp : Weights p)
    (hu : Function.Injective u) (hr1 : r < 1) (hsep : ExpSep r u) {C₁ α : ℝ}
    (hC₁ : 1 ≤ C₁)
    (hb₁ : ∀ c h : ℝ, 0 < h → ssLaw p r u (Icc c (c + h)) ≤ ENNReal.ofReal (C₁ * h ^ α))
    {M : ℕ} (hM : 2 ≤ M) {R : ℝ} (hR0 : 0 < R) (hRr : R < r)
    (hirr : Irrational (Real.log R / Real.log r)) {w : Fin M → ℝ}
    (hw : ∀ i, 0 ≤ w i ∧ R + w i ≤ 1) (hws : ∀ i j, i ≠ j → R ≤ |w i - w j|) {ρ : ℝ} (hρ : 0 < ρ)
    (hρα : ρ ≤ α) (hρd : Real.log M / -Real.log R + ρ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x₀ : ℝ),
      ssLaw p r u {x | ∃ v : Fin N → Fin M,
        x ∈ Icc (x₀ + psum R w v) (x₀ + psum R w v + R ^ N)}
        ≤ ENNReal.ofReal (C * (R ^ (ρ / 2)) ^ N) := by
  have hR1 : R < 1 := hRr.trans hr1
  have hM0 : 0 < M := by omega
  have hM0' : (0 : ℝ) < M := by exact_mod_cast hM0
  have hlM : 0 < Real.log M := Real.log_pos (by exact_mod_cast hM)
  have hlR := Real.log_neg hR0 hR1
  have hP := isProbabilityMeasure_ssLaw hp r u
  set q : Fin M → ℝ := fun _ => (M : ℝ)⁻¹ with hq
  have hP2 := isProbabilityMeasure_ssLaw (weights_uniform hM0) R fun i => -w i
  have hQ := (weights_uniform hM0).isProbabilityMeasure_code
  set d := Real.log M / -Real.log R with hd
  have hd0 : 0 < d := div_pos hlM (by linarith)
  have hsw := fun n => (psum_separated hR0 hw hws n).2
  have hsw' : ∀ n, ∀ v v' : Fin n → Fin M, v ≠ v' →
      R ^ n ≤ |psum R (fun i => -w i) v - psum R (fun i => -w i) v'| := by
    intro n v v' h
    rw [psum_neg, psum_neg, ← abs_neg]
    convert hsw n v v' h using 2; ring
  have hinj : Function.Injective fun i => -w i := by
    intro i j hij
    by_contra h
    have := hws i j h
    rw [neg_inj.1 hij, sub_self, abs_zero] at this
    linarith
  obtain ⟨C₂, hC₂, hb₂⟩ := uniform_upper (a := -1) hM hR0 hR1 hsw' fun ω => by
    have := code_mem hR0 hR1 w hw ω
    rw [code_neg]; exact ⟨by linarith [this.2], by linarith [this.1]⟩
  obtain ⟨C, hC, hb⟩ := conv_power_bound hSh (s := d + ρ / 2) hp (weights_uniform hM0) hu hinj hR0
    hRr hr1 hirr hsep hsw' hC₁ hC₂ hb₁ hb₂ (by linarith) (by linarith) (by linarith)
  refine ⟨C * 2 ^ (d + ρ / 2), by positivity, fun N x₀ => ?_⟩
  set A := {x | ∃ v : Fin N → Fin M, x ∈ Icc (x₀ + psum R w v) (x₀ + psum R w v + R ^ N)} with hA
  have hRN : 0 < R ^ N := by positivity
  have hAm : MeasurableSet A := by
    have : A = ⋃ v : Fin N → Fin M, Icc (x₀ + psum R w v) (x₀ + psum R w v + R ^ N) := by
      ext; simp [hA]
    rw [this]; exact MeasurableSet.iUnion fun _ => measurableSet_Icc
  set J := Icc (x₀ - R ^ N) (x₀ - R ^ N + 2 * R ^ N) with hJ
  have h1 : ENNReal.ofReal ((M : ℝ)⁻¹ ^ N) * ssLaw p r u A
      ≤ (ssLaw p r u ∗ ssLaw q R fun i => -w i) J := by
    rw [Measure.conv, Measure.map_apply (by fun_prop) measurableSet_Icc,
      Measure.prod_apply (measurableSet_Icc.preimage (by fun_prop)), ← setLIntegral_const]
    refine (setLIntegral_mono' hAm fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    obtain ⟨v, hv⟩ := hx
    rw [← codeLaw_uniform hM0 v, ssLaw_apply _ _ _
      ((measurableSet_Icc.preimage (by fun_prop)).preimage measurable_prodMk_left)]
    refine measure_mono fun ω hω => ?_
    have h2 := code_split hR0 hR1 w ω N
    rw [show pre N ω = v from hω] at h2
    have h3 := code_mem hR0 hR1 w hw (shift N ω)
    have h4 := mul_nonneg hRN.le h3.1
    have h5 := mul_le_mul_of_nonneg_left h3.2 hRN.le
    simp only [mem_ofPred_eq, mem_preimage, mem_Icc, code_neg, h2]
    constructor <;> linarith [hv.1, hv.2]
  have h2 := h1.trans (hb (x₀ - R ^ N) (2 * R ^ N) (by positivity))
  have hMR : (R ^ N) ^ d = (M : ℝ)⁻¹ ^ N := by
    have : R ^ d = (M : ℝ)⁻¹ := by
      rw [Real.rpow_def_of_pos hR0, hd, show Real.log R * (Real.log M / -Real.log R) = -Real.log M by
        field_simp [hlR.ne], Real.exp_neg, Real.exp_log hM0']
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, mul_comm, Real.rpow_mul hR0.le, this,
      Real.rpow_natCast]
  have hRρ : (R ^ N) ^ (ρ / 2) = (R ^ (ρ / 2)) ^ N := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0.le, mul_comm, Real.rpow_mul hR0.le,
      Real.rpow_natCast]
  rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity), Real.mul_rpow (by norm_num) hRN.le,
    Real.rpow_add hRN d, hMR, hRρ] at h2
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : 0 < (M : ℝ)⁻¹ ^ N := by positivity
  refine le_of_mul_le_mul_left (h2.trans (le_of_eq ?_)) h3
  ring

end BugeaudCantorSelfNormal
