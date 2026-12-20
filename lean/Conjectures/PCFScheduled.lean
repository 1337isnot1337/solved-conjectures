import Conjectures.PCFSchedule

/-! Simultaneous schedule deviations for one specified set. -/

namespace PCF
open Finset Real
noncomputable section

variable {V C : Type} [Fintype V] [DecidableEq V] {R : ℕ} [NeZero R]

theorem scheduled_tail (f : V → Option C) (S : Finset V) (n : ℕ) (hs : S.card ≤ 2*n)
    {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    prob (fun σ : V → Fin R => ¬ Scheduled f σ S n δ) ≤
      2*R*exp (-((δ/(2*R))^2/16)*n) := by
  let cost := δ / (2*(R:ℝ))
  have hR : (1:ℝ) ≤ R := by exact_mod_cast (NeZero.pos R)
  have hc : 0 < cost := by unfold cost; positivity
  have hc' : cost ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  let E (i : ℕ) (σ : V → Fin R) :=
    δ*n/R < |((slot f σ i S).card:ℝ) - (holes f S).card / (R:ℝ)|
  refine (prob_mono ?_).trans ((prob_exists (range R) E).trans ?_)
  · intro σ h
    by_contra! hn
    exact h fun i hi => le_of_not_gt (hn i (mem_range.mpr hi))
  have term (i : ℕ) (hi : i ∈ range R) : prob (E i) ≤ 2*exp (-(cost^2/16)*n) := by
    let F (σ : V → Fin R) := ((slot f σ i S).card:ℝ)
    have hf : avg F = (holes f S).card / (R:ℝ) := slot_avg f i (mem_range.mp hi) S
    have he : cost*((2*n:ℕ):ℝ) = δ*n/R := by
      unfold cost
      push_cast
      ring
    have hu := prob_upper F S (slot_changes f i S) hc hc' (2*n) hs
    have hl := prob_lower F S (slot_changes f i S) hc hc' (2*n) hs
    refine (prob_mono ?_).trans ((prob_or _ _).trans ((add_le_add hu hl).trans ?_))
    · intro σ h
      change δ*n/R < |F σ - _| at h
      rw [hf,he]
      rcases lt_abs.mp h with h|h
      · left
        linarith
      · right
        linarith
    · rw [← two_mul]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
      push_cast
      linarith only [mul_nonneg (sq_nonneg cost) (Nat.cast_nonneg (α:=ℝ) n)]
  refine (sum_le_sum term).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  unfold cost
  exact le_of_eq (by ring)

end
end PCF
