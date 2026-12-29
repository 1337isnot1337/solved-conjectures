import Conjectures.ErdosContinuumLemniscateArea.Core
import Conjectures.DiscriminantsAndCapacity.Consequences
import Mathlib.Topology.Separation.Connected

/-!
# The quadratic lower bound for the area

Every monic polynomial whose zeros lie in a connected compact set of capacity at most `1 - c` has
`|{|P| ≤ 1}| ≥ C c ^ 2` with an absolute constant `C > 0`.
-/

open MeasureTheory Set Metric Filter Topology
open DiscriminantsAndCapacity (capacity diameter discriminant exists_diameter_lt exists_zeros
  discriminant_pos_of_infinite capacity_smul diameter_nonneg)

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- A connected compact set of capacity less than one lies in an open monic lemniscate whose
centres belong to the set. -/
lemma exists_encloses {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (hcap : capacity K < 1) : ∃ m, ∃ x : Fin m → ℂ, Encloses K x := by
  by_cases hnt : K.Nontrivial
  · obtain ⟨N, hN, hd⟩ := exists_diameter_lt K hcap
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    obtain ⟨x, hx, hxK⟩ := exists_zeros hK m (by omega)
      (discriminant_pos_of_infinite hK (IsPreconnected.infinite_of_nontrivial hKc.isPreconnected hnt) _)
      hKc.nonempty
    refine ⟨m, x, hK, hKc.isPreconnected, by omega, hx, fun z hz => ?_⟩
    rw [norm_prodFun_one]
    exact (hxK z hz).trans_lt (pow_lt_one₀ (diameter_nonneg _ _) hd (by omega))
  · obtain ⟨a, ha⟩ := hKc.nonempty
    refine ⟨1, fun _ => a, hK, hKc.isPreconnected, one_pos, fun _ => ha, fun z hz => ?_⟩
    rw [not_nontrivial_iff.1 hnt hz ha, norm_prodFun_one]
    simp

/-- The absolute constant of the lower bound is the square of this number. -/
def lowRoot : ℝ := min (1 / (8 * coreConst)) (1 / (2 * 256 ^ 2))

lemma lowRoot_pos : 0 < lowRoot := by
  have := coreConst_pos
  exact lt_min (by positivity) (by norm_num)

/-- **The quadratic lower bound.** -/
theorem area_lower_bound {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K) {c : ℝ} (hc : 0 < c)
    (hc1 : c < 1) (hcap : capacity K ≤ 1 - c) {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ}
    (hz : ∀ i, z i ∈ K) :
    ENNReal.ofReal (lowRoot ^ 2 * c ^ 2) ≤ volume {w | ‖∏ i, (w - z i)‖ ≤ 1} := by
  set S := {w : ℂ | ‖∏ i, (w - z i)‖ ≤ 1} with hS
  by_contra hcon
  push Not at hcon
  set R := 1 - c / 2 with hR
  have hR0 : 1 / 2 < R := by linarith
  have hRp : 0 < R := by linarith
  have hRC : (R : ℂ) ≠ 0 := by exact_mod_cast hRp.ne'
  -- the scaled set
  set K₁ := (fun w : ℂ => ((R⁻¹ : ℝ) : ℂ) * w) '' K with hK₁
  have hcont : Continuous fun w : ℂ => ((R⁻¹ : ℝ) : ℂ) * w := continuous_const.mul continuous_id
  have hcap₁ : capacity K₁ < 1 := by
    rw [hK₁, capacity_smul K (by positivity), inv_mul_lt_one₀ hRp]; linarith
  obtain ⟨m, x, hx⟩ := exists_encloses (hK.image hcont) (hKc.image _ hcont.continuousOn) hcap₁
  set δ := -Real.log R with hδ
  have hδc : c / 2 ≤ δ := by
    have := Real.log_le_sub_one_of_pos hRp; linarith
  have hlead : (lead n δ : ℂ) = (R : ℂ) ^ n := by
    rw [lead, hδ, mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log hRp]; push_cast; rfl
  set y : Fin n → ℂ := fun i => ((R⁻¹ : ℝ) : ℂ) * z i with hy
  have hval : ∀ w, prodFun (lead n δ) y w = ∏ i, ((R : ℂ) * w - z i) := by
    intro w
    rw [prodFun, hlead, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hy]; push_cast; field_simp
  have hS₁ : {w | ‖prodFun (lead n δ) y w‖ ≤ 1} = (R • ·) ⁻¹' S := by
    ext w; simp only [mem_ofPred_eq, hval, mem_preimage, hS, Complex.real_smul]
  set a := √(2 * lowRoot * c) with ha
  have hl := lowRoot_pos
  have ha0 : 0 < a := Real.sqrt_pos.2 (by positivity)
  have ha2 : a ^ 2 = 2 * lowRoot * c := Real.sq_sqrt (by positivity)
  have hvol : volume {w | ‖prodFun (lead n δ) y w‖ ≤ 1} ≤ ENNReal.ofReal (a ^ 4) := by
    rw [hS₁, Measure.addHaar_preimage_smul volume hRp.ne', Complex.finrank_real_complex]
    refine (mul_le_mul_right hcon.le _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : |(R ^ 2)⁻¹| ≤ 4 := by
      rw [abs_of_pos (by positivity), inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
    calc _ ≤ 4 * (lowRoot ^ 2 * c ^ 2) := by gcongr
      _ = a ^ 4 := by rw [show a ^ 4 = (a ^ 2) ^ 2 by ring, ha2]; ring
  have ha1 : a ≤ 1 / 256 := by
    have h1 : lowRoot ≤ 1 / (2 * 256 ^ 2) := min_le_right _ _
    refine (Real.sqrt_le_left (by norm_num)).2 ?_
    nlinarith
  have hcore := hx.core hn (fun j => mem_image_of_mem _ (hz j)) (by linarith) ha0 ha1 hvol
  rw [ha2] at hcore
  have hC := coreConst_pos
  have h2 : coreConst * lowRoot ≤ 1 / 8 := by
    have h3 : lowRoot ≤ 1 / (8 * coreConst) := min_le_left _ _
    calc _ ≤ coreConst * (1 / (8 * coreConst)) := by gcongr
      _ = 1 / 8 := by field_simp
  nlinarith

end

end ErdosContinuumLemniscateArea
