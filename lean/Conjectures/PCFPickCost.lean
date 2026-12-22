import Conjectures.PCFPickCard

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D] {A S : Finset D}

def skips (A S : Finset D) (w : Equiv.Perm D) :=
  A.filter fun y => ∀ z ∈ S, rankAt w y < rankAt w z

theorem skip_prob (hs : S.Nonempty) (y : D) :
    prob (fun w => ∀ z ∈ S, rankAt w y < rankAt w z) ≤ (S.card:ℝ)⁻¹ := by
  have h (w) (h : ∀ z ∈ S, rankAt w y < rankAt w z) : pick (insert y S) w = some y := by
    refine pick_some.mpr ⟨mem_insert_self _ _,fun z hz => ?_⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact le_rfl
    exact (h z hz).le
  refine (prob_mono h).trans ?_
  rw [pick_prob (mem_insert_self y S)]
  rw [← one_div, ← one_div (S.card:ℝ)]
  exact one_div_le_one_div_of_le (by exact_mod_cast card_pos.mpr hs : 0 < (S.card:ℝ))
    (by exact_mod_cast card_le_card (subset_insert y S) : (S.card:ℝ) ≤ (insert y S).card)


theorem skips_avg (A : Finset D) (hs : S.Nonempty) :
    avg (fun w => ((skips A S w).card:ℝ)) ≤ (A.card:ℝ) / S.card := by
  unfold skips
  rw [avg_filter]
  refine (sum_le_sum (fun i _ => skip_prob hs i)).trans_eq ?_
  simp [div_eq_mul_inv]

theorem pick_late (sub : S ⊆ A) (hs : S.Nonempty) (J : ℕ) :
    (J:ℝ) * prob (fun w => ∃ x, pick S w = some x ∧ x ∉ early A J w) ≤
      (A.card:ℝ) / S.card := by
  refine (prob_markov (fun w => ((skips A S w).card:ℝ)) (fun w => Nat.cast_nonneg _) _ ?_).trans (skips_avg A hs)
  rintro w ⟨x,hx,late⟩
  have g : J ≤ (earlier A w x).card :=
    le_of_not_gt fun e => late (mem_filter.mpr ⟨sub (pick_mem hx),e⟩)
  have sub' : earlier A w x ⊆ skips A S w := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_filter.mp hz).1,
      fun y hy => lt_of_lt_of_le (mem_filter.mp hz).2 ((pick_some.mp hx).2 y hy)⟩
  exact_mod_cast g.trans (card_le_card sub')

end
end PCF
