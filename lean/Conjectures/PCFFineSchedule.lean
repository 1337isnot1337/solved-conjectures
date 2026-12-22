import Conjectures.PCFFineCost

namespace PCF.Fine
open Finset Real
noncomputable section

section
variable {Ω ι : Type} [Fintype Ω]

theorem fail_and {P E : Ω → Prop} {a b : ℝ} (ha : prob (fun ω => ¬ P ω) ≤ a)
    (hb : prob (fun ω => ¬ E ω) ≤ b) :
    prob (fun ω => ¬ (P ω ∧ E ω)) ≤ a+b := by
  exact (prob_mono fun _ h => not_and_or.mp h).trans
    ((prob_or _ _).trans (add_le_add ha hb))

theorem fail_all (U : Finset ι) (P : ι → Ω → Prop) {b : ℝ}
    (h : ∀ i ∈ U, prob (fun ω => ¬ P i ω) ≤ b) :
    prob (fun ω => ¬ (∀ i ∈ U, P i ω)) ≤ U.card*b := by
  refine (prob_mono ?_).trans ((prob_exists U (fun i ω => ¬ P i ω)).trans ?_)
  · intro ω hn
    by_contra! hh
    exact hn hh
  · rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum h

theorem prob_fst {Γ : Type} [Fintype Γ] [Nonempty Γ] (E : Ω → Prop) :
    prob (fun z : Ω × Γ => E z.1) = prob E := by
  rw [prob_bind]
  unfold prob
  congr 1
  funext s
  classical
  by_cases h : E s <;> simp [h,avg_const]

end

variable {V C W : Type} [Fintype V] [DecidableEq V] [Fintype W] [Nonempty W]
  {A : V → Finset C} {Q s n R : ℕ} [NeZero R] {α ε : ℝ} {draw : V → W → Option C}

theorem schedule_fail (hq : 0 < Q) (he : 0 < ε) (he' : ε ≤ 1)
    (hs : s ≤ n) (U : Finset V) (hu : U.card ≤ 2*n) (F : (V → W) → V → Option C) :
    prob (fun z : (V → W) × (V → Fin R) => ¬ Scheduled (F z.1) z.2 U n (ε^2)) ≤
      price α ε R Q s := by
  rw [prob_bind]
  refine le_trans (avg_mono ?_) (avg_const (S:=V → W) _).le
  intro u
  exact (scheduled_tail (F u) U n hu (by positivity : 0 < ε^2)
    (pow_le_one₀ he.le he')).trans (price_schedule hq hs)

theorem proposer_fail [DecidableEq C] (h : FirstLaw A Q α draw) (ha : 0 < α) (hb : α ≤ 1)
    (N : V → Finset V) (U : Finset V) (hu : U.card ≤ n) (hs : s ≤ n)
    (t : ℝ) (ht : 2*α*n ≤ t) :
    prob (fun z : (V → W) × (V → Fin R) =>
      ¬ ((proposers (keep N (proposals draw z.1)) U).card:ℝ) ≤ t) ≤ price α ε R Q s := by
  rw [prob_fst (fun u : V → W => ¬ ((proposers (keep N (proposals draw u)) U).card:ℝ) ≤ t)]
  refine (prob_mono ?_).trans ((h.proposer_tail ha hb U n hu).trans (price_attempt h.pos hs))
  intro ω hn
  have hh : ((proposers (keep N (proposals draw ω)) U).card:ℝ) ≤
      ((proposers (proposals draw ω) U).card:ℝ) :=
    Nat.cast_le.mpr (card_le_card (proposers_keep _ _ _))
  exact ht.trans_lt ((lt_of_not_ge hn).trans_le hh)

end
end PCF.Fine
