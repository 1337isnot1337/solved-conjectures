import Conjectures.YanPengSparsePerfection
import Conjectures.YanPengSecondExtract

/-! Using sparse embedding under the shifted threshold. Taking the
smaller of both constants ensures both required bounds on the pattern. -/

namespace YanPengSparsePerfection

open Finset

def ShiftedCriterion (r t : ℕ) (F : Finset (Finset (Fin t))) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Finset (Finset V)) (x : V → ℝ),
    IsUniform r G → x ∈ simplex V → t ≤ (univ.filter fun i => 0 < x i).card →
    (∀ i, 0 < x i → dval r (t-2) ≤ link r G i x) → Embeds F G

theorem shifted_criterion (r : ℕ) (hr : 3 ≤ r) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 4*r ≤ t → ∀ F : Finset (Finset (Fin t)),
      IsUniform r F → (F.card:ℝ) ≤ c*(t:ℝ)^((r:ℝ)/(r-1)) → ShiftedCriterion r t F := by
  obtain ⟨A,hA,extract⟩ := extraction_shifted hr
  obtain ⟨c,hc,δ,hδ,embed⟩ := embed_main hr hA
  refine ⟨min c δ,lt_min hc hδ,?_⟩
  intro t ht F hF cap V _ _ G x hG hx hs links
  obtain ⟨T,large,missing⟩ := extract t (by omega) G x hG hx hs links
  apply embed t ht G T F hF large missing
  · have le := cap.trans (mul_le_mul_of_nonneg_right (min_le_left c δ) (by positivity))
    have h := pow_le_pow_left₀ (Nat.cast_nonneg F.card) le (r-1)
    rw [mul_pow,rpow_pow_aux (by omega) (by positivity)] at h
    exact h
  · have tr : (1:ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have rr : (3:ℝ) ≤ r := by exact_mod_cast hr
    have bound : (t:ℝ)^((r:ℝ)/(r-1)) ≤ (t:ℝ)^2 := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le tr
      rw [div_le_iff₀ (by linarith)]
      norm_num
      linarith
    exact cap.trans (mul_le_mul (min_le_right _ _) bound (by positivity) hδ.le)

end YanPengSparsePerfection
