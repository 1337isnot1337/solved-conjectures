import Conjectures.PCFCouplePrefix

/-! Deterministic comparison for the accumulated conditional
probabilities. The prefix immediately before the latest vertex
is precisely the set obtained by removing that vertex. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V W : Type} [Fintype W] [Nonempty W] [DecidableEq V]
  {r : V → ℕ} {x y : V} {S : Finset V} {t : ℝ}

theorem prefix_growth (inj : Function.Injective r) (w : V → ℝ) (S : Finset V)
    {b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ S, w x ≤ c*(b + ∑ y ∈ priorSet r S x, w y)) :
    b + ∑ y ∈ S, w y ≤ b*(1+c)^S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases e : S.Nonempty
    · obtain ⟨x,hx,le⟩ := exists_max_image S r e
      have eq : priorSet r S x = S.erase x := by
        ext y
        rw [priorSet,mem_filter,mem_erase]
        exact ⟨fun a => ⟨fun p => (ne_of_lt a.2) (congrArg r p),a.1⟩,
          fun a => ⟨a.2,lt_of_le_of_ne (le _ a.2) (fun p => a.1 (inj p))⟩⟩
      have pre (y : V) (hy : y ∈ S.erase x) :
          priorSet r (S.erase x) y = priorSet r S y := by
        ext z
        rw [priorSet,priorSet,mem_filter,mem_filter,mem_erase]
        refine ⟨fun a => ⟨a.1.2,a.2⟩, fun a => ⟨⟨?_,a.1⟩,a.2⟩⟩
        intro ez
        exact (not_lt.mpr (le y (mem_of_mem_erase hy))) (ez ▸ a.2)
      have step := ih _ (erase_ssubset hx) (fun y hy => by
        rw [pre y hy]; exact h y (mem_of_mem_erase hy))
      have last := h x hx
      rw [eq] at last
      rw [← card_erase_add_one hx,pow_succ,← mul_assoc,← add_sum_erase _ w hx]
      linarith only [last,mul_le_mul_of_nonneg_right step (show 0 ≤ 1+c by positivity)]
    simp [not_nonempty_iff_eq_empty.mp e]

end
end PCF
