import Conjectures.TutteGrowth.Seq.Box
import Conjectures.TutteGrowth.Seq.Fixed
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The derivative in the weight

The logarithmic derivative of `Z` in the common weight `z` is a sum over the vertices of a function
of the ratios.  Along the curve `z = zf t` its limit is the derivative of `phi`.
-/

set_option linter.unusedSectionVars false

namespace TutteGrowth

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {E F : Finset (Sym2 V)} {P X : Finset V}
  {v u x : V} {w c z t : ℝ} {k d : ℕ}

theorem mono_pw : mono (pw z P) X = if Disjoint X P then z ^ X.card else 0 := by
  split_ifs with h
  · rw [mono, Finset.prod_congr rfl fun x hx => by
      rw [pw, ite_eq_right (Finset.disjoint_left.1 h hx)], Finset.prod_const]
  · obtain ⟨x, hx, hP⟩ := Finset.not_disjoint_iff.1 h
    exact Finset.prod_eq_zero hx (by rw [pw, ite_eq_left hP])

theorem hasDerivAt_fac (hz : z ≠ 0) : HasDerivAt (fun z => fac c (pw z P) X)
    (c * (X.card * mono (pw z P) X / z)) z := by
  have h : HasDerivAt (fun z => mono (pw z P) X) (X.card * mono (pw z P) X / z) z := by
    simp only [mono_pw]
    split_ifs with h
    · refine (hasDerivAt_pow X.card z).congr_deriv ?_
      rcases Nat.eq_zero_or_pos X.card with h | h
      · simp [h]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h
        rw [hm, Nat.add_sub_cancel, pow_succ]
        field_simp
    · simpa using hasDerivAt_const z (0 : ℝ)
  exact (h.const_mul c).const_add 1

/-- A sum over the vertices is a sum over the classes. -/
theorem sum_cls (r : Setoid V) (g : Finset V → ℝ) :
    ∑ v, g (cls r v) = ∑ X ∈ classes r, X.card * g X := by
  have hc : univ.image (cls r) = classes r := by ext X; simp [classes]
  rw [Finset.sum_comp g (cls r), hc]
  refine Finset.sum_congr rfl fun X hX => ?_
  rw [← hc] at hX
  obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 hX
  rw [nsmul_eq_mul]
  congr 3
  ext x
  rw [Finset.mem_filter, mem_cls, cls_eq_iff]
  exact ⟨fun h => r.symm' h.2, fun h => ⟨Finset.mem_univ _, r.symm' h⟩⟩

theorem hasDerivAt_full (hz : z ≠ 0) (r : Setoid V) : HasDerivAt (fun z => full c (pw z P) r)
    (c / z * ∑ v, mono (pw z P) (cls r v) * rest c (pw z P) r v) z := by
  classical
  have h := HasDerivAt.fun_finsetProd (u := classes r) (f := fun X z => fac c (pw z P) X)
    (x := z) fun X _ => hasDerivAt_fac (c := c) (P := P) (X := X) hz
  refine h.congr_deriv ?_
  have h₂ : ∑ v, mono (pw z P) (cls r v) * rest c (pw z P) r v = ∑ X ∈ classes r, X.card *
      (mono (pw z P) X * ∏ Y ∈ (classes r).erase X, fac c (pw z P) Y) := by
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) (sum_cls r fun X =>
      mono (pw z P) X * ∏ Y ∈ (classes r).erase X, fac c (pw z P) Y)
    simp only [rest]
    congr!
  rw [h₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [smul_eq_mul]
  ring

theorem hasDerivAt_Z (hz : z ≠ 0) : HasDerivAt (fun z => Z w c ⊥ E (pw z P))
    (c / z * ∑ v, W₁ w c ⊥ E (pw z P) v) z := by
  have h : HasDerivAt (fun z => ∑ F ∈ E.powerset, w ^ F.card * full c (pw z P) (join ⊥ F))
      (∑ F ∈ E.powerset, w ^ F.card * (c / z * ∑ v, mono (pw z P) (cls (join ⊥ F) v) *
        rest c (pw z P) (join ⊥ F) v)) z :=
    HasDerivAt.fun_sum fun F _ => (hasDerivAt_full hz _).const_mul _
  refine h.congr_deriv ?_
  simp only [W₁, cs]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

/-- The contribution of a vertex to the logarithmic derivative. -/
noncomputable def gg (c z ρ : ℝ) : ℝ := c * ρ / (z * (1 + c * ρ))

theorem hasDerivAt_log_Z (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (hz : 0 < z) (hz1 : z ≤ 1)
    (hP : Pinned E P) : HasDerivAt (fun z => Real.log (Z w c ⊥ E (pw z P)))
      (∑ v, gg c z (rho w c E (pw z P) v)) z := by
  have hb := box_pw hz.le hz1 hP
  have hp := hb.Z_pos hw hc hc0
  refine ((hasDerivAt_Z hz.ne').log hp.ne').congr_deriv ?_
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h₀ := (hb.hull hw hc hc0 v).1
  have h₁ := Z_eq_rho h₀
  rw [h₁] at hp
  have h₂ : 0 < 1 + c * rho w c E (pw z P) v := pos_of_mul_pos_right hp h₀.le
  have h₃ : W₁ w c ⊥ E (pw z P) v = W₀ w c ⊥ E (pw z P) v * rho w c E (pw z P) v := by
    rw [rho]; field_simp
  rw [h₁, h₃, gg]
  field_simp

theorem continuous_Z : Continuous fun z => Z w c ⊥ E (pw z P) := by
  refine continuous_finsetSum _ fun F _ => continuous_const.mul
    (continuous_finsetProd _ fun X _ => continuous_const.add (continuous_const.mul ?_))
  simp only [mono_pw]
  split_ifs
  · exact continuous_pow _
  · exact continuous_const

/-- The logarithmic derivative is bounded uniformly in the graph. -/
theorem abs_gg_le (hw : 0 < w) (hc : -1 - w < c) (hc0 : c ≠ 0) (hz : 0 < z) (hz1 : z < 1)
    (hP : Pinned E P) (v : V) : |gg c z (rho w c E (pw z P) v)| ≤ max c (1 / (1 - z)) := by
  have hb := box_pw hz.le hz1.le hP
  obtain ⟨h₀, h₁⟩ := hb.rho_mem hw hc hc0 v
  have h1z : 0 < 1 - z := by linarith
  by_cases hv : v ∈ P
  · have hζ : pw z P v = 0 := by rw [pw, ite_eq_left hv]
    rw [hζ] at h₁
    rw [le_antisymm h₁ h₀, gg]
    simp only [mul_zero, zero_div, abs_zero]
    exact le_max_of_le_right (by positivity)
  have hζ : pw z P v = z := by rw [pw, ite_eq_right hv]
  rw [hζ] at h₁
  rcases lt_or_gt_of_ne hc0 with hc0 | hc0
  · obtain ⟨h₂, h₃⟩ := hb.one_add_ge hw hc hc0 (hζ.symm ▸ hz : 0 < pw z P v)
    rw [hζ] at h₂ h₃
    refine le_max_of_le_right ?_
    have h₄ : 0 < 1 + c * rho w c E (pw z P) v := h1z.trans_le h₃
    have h₅ : c * rho w c E (pw z P) v ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0.le h₀
    rw [gg, abs_div, abs_of_nonpos h₅, abs_of_pos (mul_pos hz h₄),
      div_le_div_iff₀ (mul_pos hz h₄) h1z]
    nlinarith
  · refine le_max_of_le_left ?_
    have h₅ : 0 ≤ c * rho w c E (pw z P) v := mul_nonneg hc0.le h₀
    rw [gg, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hz.le h₅, mul_le_mul_of_nonneg_left h₁ hc0.le,
      mul_nonneg hc0.le (mul_nonneg hz.le h₅)]

/-! ### The limit function -/

/-- The function `J = A + c t B`. -/
def fJ (w c t : ℝ) : ℝ := fA w c t + c * t * fB w c t

/-- The limit of the logarithm of `Z` per vertex. -/
noncomputable def phi (w c : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  k * Real.log (fA w c t) - (k - 1) / 2 * Real.log (fJ w c t)

theorem fQ_pos (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1) (hk : 1 ≤ k) (h0 : 0 ≤ t) (h1 : t < 1)
    (hz : zf w c k t < 1) : 0 < fQ w c k t := by
  rcases h0.eq_or_lt with rfl | h0
  · simp only [fQ, fA, fB]
    nlinarith
  · by_contra h
    push Not at h
    obtain ⟨u, hu, C, hC, he⟩ := exists_fQ hw hc hk h0.le h1 le_rfl
    rw [zf_one hc] at he
    have := fQ_sign hw hc hc1 h0 hu.1 hu.2 h
    nlinarith [mul_pos_of_neg_of_neg this (neg_neg_of_pos hC)]

theorem fJ_eq : fJ w c t = fQ w c k t + (k - 1) * (w * (1 + w + c)) * t := by
  simp only [fJ, fQ, fA, fB]; ring

theorem fJ_pos (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1) (hk : 1 ≤ k) (h0 : 0 ≤ t) (h1 : t < 1)
    (hz : zf w c k t < 1) : 0 < fJ w c t := by
  rw [fJ_eq (k := k)]
  have h₁ := fQ_pos hw hc hc1 hk h0 h1 hz
  have h₂ : (0 : ℝ) ≤ k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h₃ : 0 ≤ w * (1 + w + c) := mul_nonneg hw.le (by linarith)
  have := mul_nonneg (mul_nonneg h₂ h₃) h0
  linarith

theorem hasDerivAt_fJ : HasDerivAt (fJ w c) (2 * c * fB w c t) t := by
  have h := (hasDerivAt_fA (w := w) (c := c) (t := t)).add
    (((hasDerivAt_id' t).const_mul c).mul (hasDerivAt_fB (w := w) (c := c)))
  refine h.congr_deriv ?_
  simp only [fB]
  ring

/-- The derivative of `phi` along the curve of fixed points. -/
theorem hasDerivAt_phi (hw : 0 < w) (hc : -1 - w < c) (hc1 : c ≤ 1) (hk : 1 ≤ k) (h0 : 0 < t)
    (h1 : t < 1) (hz : zf w c k t < 1) : HasDerivAt (phi w c k)
      (gg c (zf w c k t) (zf w c k t * ff w c t ^ (k + 1)) *
        (fQ w c k t * fA w c t ^ (k - 1) / fB w c t ^ (k + 1))) t := by
  have hA := fA_pos hw hc h0.le h1.le
  have hB := fB_pos (w := w) hc h0.le h1.le
  have hJ := fJ_pos hw hc hc1 hk h0.le h1 hz
  have h := ((hasDerivAt_fA (w := w) (c := c) (t := t)).log hA.ne').const_mul (k : ℝ) |>.sub
    (((hasDerivAt_fJ (w := w) (c := c) (t := t)).log hJ.ne').const_mul (((k : ℝ) - 1) / 2))
  refine h.congr_deriv ?_
  have hzf : zf w c k t * ff w c t ^ (k + 1) = t * ff w c t := by
    rw [pow_succ, ← mul_assoc, zf_mul hw hc h0.le h1.le]
  have h₁ : 1 + c * (t * ff w c t) = fJ w c t / fA w c t := by
    rw [ff, fJ]; field_simp
  have h₂ : fQ w c k t = k * fJ w c t - (k - 1) * (fA w c t * fB w c t) := by
    simp only [fJ, fQ, fA, fB]; ring
  rw [hzf, gg, h₁, h₂, zf, ff]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, div_pow]
  field_simp
  push_cast
  ring

end TutteGrowth
