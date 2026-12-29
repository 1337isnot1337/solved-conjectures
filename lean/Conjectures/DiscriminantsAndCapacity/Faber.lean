import Mathlib.Analysis.Complex.RemovableSingularity
import Conjectures.DiscriminantsAndCapacity.ExteriorMap

/-!
# Faber polynomials

For an analytic function `f` on `|ζ| > 1` with `f ζ / ζ → 1` at infinity there are monic
polynomials `F_k` of degree `k` with `F_k (f ζ) = ζ ^ k + ζ⁻¹ B_k (ζ⁻¹)`, where `B_k` is analytic in
the unit disc.
-/

open Finset Filter Topology Bornology

namespace DiscriminantsAndCapacity

noncomputable section

lemma inv_mem_ball {ζ : ℂ} (h : ζ ∈ exterior) : ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_inv]
  exact inv_lt_one_of_one_lt₀ h

lemma inv_mem_exterior {u : ℂ} (hu : u ≠ 0) (h : u ∈ Metric.ball (0 : ℂ) 1) : u⁻¹ ∈ exterior := by
  rw [mem_ball_zero_iff] at h
  change 1 < ‖u⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.2 hu)).2 h

/-- `f ζ / ζ = h (ζ⁻¹)` with `h` analytic in the unit disc and `h 0 = 1`. -/
lemma exists_inverted {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f exterior)
    (hlim : Tendsto (fun ζ => f ζ / ζ) (cobounded ℂ) (𝓝 1)) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (Metric.ball 0 1) ∧ h 0 = 1 ∧
      ∀ ζ ∈ exterior, f ζ = ζ * h ζ⁻¹ := by
  classical
  set g : ℂ → ℂ := fun u => f u⁻¹ / u⁻¹ with hg
  refine ⟨Function.update g 0 1, ?_, by simp, fun ζ hζ => ?_⟩
  · have hnhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 0 := Metric.ball_mem_nhds _ one_pos
    rw [← Complex.differentiableOn_compl_singleton_and_continuousAt_iff hnhds]
    constructor
    · have h1 : DifferentiableOn ℂ g (Metric.ball 0 1 \ {0}) := by
        refine DifferentiableOn.div (hf.comp (differentiableOn_inv.mono ?_) ?_)
          (differentiableOn_inv.mono ?_) ?_
        · exact fun u hu => hu.2
        · exact fun u hu => inv_mem_exterior hu.2 hu.1
        · exact fun u hu => hu.2
        · exact fun u hu => inv_ne_zero hu.2
      exact h1.congr fun u hu => Function.update_of_ne hu.2 _ _
    · rw [continuousAt_update_same]
      exact hlim.comp tendsto_inv₀_nhdsNE_zero
  · have h0 := ne_zero_of_mem_exterior hζ
    rw [Function.update_of_ne (inv_ne_zero h0), hg]
    simp only [inv_inv]
    field_simp

/-- Taylor's formula with an analytic remainder. -/
lemma exists_taylor {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) (N : ℕ) :
    ∃ (c : ℕ → ℂ) (B : ℂ → ℂ), DifferentiableOn ℂ B (Metric.ball 0 1) ∧
      ∀ u, h u = ∑ j ∈ range N, c j * u ^ j + u ^ N * B u := by
  induction N with
  | zero => exact ⟨fun _ => 0, h, hh, fun u => by simp⟩
  | succ N ih =>
    obtain ⟨c, B, hB, hc⟩ := ih
    refine ⟨Function.update c N (B 0), dslope B 0,
      (Complex.differentiableOn_dslope (Metric.ball_mem_nhds _ one_pos)).2 hB, fun u => ?_⟩
    have h1 : B u = B 0 + u * dslope B 0 u := by
      have := sub_smul_dslope B 0 u
      simp only [sub_zero, smul_eq_mul] at this
      rw [this]; ring
    rw [hc u, Finset.sum_range_succ, Function.update_self, h1]
    have h2 : ∑ j ∈ range N, Function.update c N (B 0) j * u ^ j = ∑ j ∈ range N, c j * u ^ j :=
      Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.mem_range.1 hj).ne]
    rw [h2]
    ring

/-- The Faber polynomials of `f`. -/
theorem exists_faber {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f exterior)
    (hlim : Tendsto (fun ζ => f ζ / ζ) (cobounded ℂ) (𝓝 1)) (k : ℕ) :
    ∃ (F : Polynomial ℂ) (B : ℂ → ℂ), F.Monic ∧ F.natDegree = k ∧
      DifferentiableOn ℂ B (Metric.ball 0 1) ∧
      ∀ ζ ∈ exterior, F.eval (f ζ) = ζ ^ k + ζ⁻¹ * B ζ⁻¹ := by
  obtain ⟨h, hh, h0, hfh⟩ := exists_inverted hf hlim
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    choose! F B hFm hFd hB hFB using ih
    obtain ⟨c, D, hD, hc⟩ := exists_taylor (hh.pow k) (k + 1)
    have hc0 : c 0 = 1 := by
      have := hc 0
      simp only [Pi.pow_apply, h0, one_pow, Finset.sum_range_succ', pow_zero, mul_one, ne_eq,
        Nat.succ_ne_zero, not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero, zero_add,
        zero_mul, add_zero] at this
      exact this.symm
    -- subtract multiples of the earlier polynomials
    set P : Polynomial ℂ := ∑ j ∈ range k, Polynomial.C (c (k - j)) * F j with hP
    have hPdeg : P.degree < k := by
      refine Polynomial.mem_degreeLT.1 (Submodule.sum_mem _ fun j hj => Polynomial.mem_degreeLT.2 ?_)
      have hj' := Finset.mem_range.1 hj
      rw [← Polynomial.smul_eq_C_mul]
      refine (Polynomial.degree_smul_le _ _).trans_lt ?_
      rw [Polynomial.degree_eq_natDegree (hFm j hj').ne_zero, hFd j hj']
      exact_mod_cast hj'
    refine ⟨Polynomial.X ^ k - P, fun u => D u - ∑ j ∈ range k, c (k - j) * B j u, ?_, ?_, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub hPdeg
    · exact Polynomial.natDegree_eq_of_degree_eq_some
        ((Polynomial.degree_sub_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow])).trans
          (Polynomial.degree_X_pow k))
    · exact hD.sub (DifferentiableOn.fun_sum fun j hj =>
        (hB j (Finset.mem_range.1 hj)).const_mul _)
    · intro ζ hζ
      have hζ0 := ne_zero_of_mem_exterior hζ
      have h1 : f ζ ^ k = ζ ^ k + ∑ j ∈ range k, c (k - j) * ζ ^ j + ζ⁻¹ * D ζ⁻¹ := by
        have h2 := hc ζ⁻¹
        rw [Pi.pow_apply] at h2
        rw [hfh ζ hζ, mul_pow, h2, Finset.sum_range_succ', hc0, mul_add, mul_add, Finset.mul_sum,
          ← Finset.sum_range_reflect]
        have h3 : ∑ j ∈ range k, ζ ^ k * (c (k - 1 - j + 1) * ζ⁻¹ ^ (k - 1 - j + 1)) =
            ∑ j ∈ range k, c (k - j) * ζ ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' := Finset.mem_range.1 hj
          rw [show k - 1 - j + 1 = k - j by omega]
          have : ζ ^ k = ζ ^ j * ζ ^ (k - j) := by rw [← pow_add]; congr 1; omega
          rw [this, inv_pow]
          field_simp
        rw [h3, pow_zero, mul_one, mul_one, pow_succ, inv_pow]
        field_simp
        ring
      rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, hP,
        Polynomial.eval_finsetSum, h1]
      have h4 : ∑ j ∈ range k, (Polynomial.C (c (k - j)) * F j).eval (f ζ) =
          ∑ j ∈ range k, c (k - j) * ζ ^ j + ζ⁻¹ * ∑ j ∈ range k, c (k - j) * B j ζ⁻¹ := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, hFB j (Finset.mem_range.1 hj) ζ hζ]
        ring
      rw [h4]
      ring

end

end DiscriminantsAndCapacity
