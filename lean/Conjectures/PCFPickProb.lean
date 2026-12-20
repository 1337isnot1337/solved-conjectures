import Conjectures.PCFPickSwap

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {D : Type} [Fintype D] [DecidableEq D] {S T : Finset D} {x : D}

theorem pick_prob (hx : x ∈ S) :
    prob (fun w => pick S w = some x) = (S.card:ℝ)⁻¹ := by
  have h (w : Equiv.Perm D) : (∑ y ∈ S, @ite ℝ (pick S w = some y) (Classical.propDecidable _) 1 0) = 1 := by
    obtain ⟨z,hz,e⟩ := pick_exists ⟨x,hx⟩ w
    simp [e,hz]
  have eq : (∑ y ∈ S, prob (fun w => pick S w = some y)) = 1 := by
    unfold prob
    rw [← avg_sum]
    exact (congrArg avg (funext h)).trans (avg_const 1)
  rw [sum_congr rfl (fun y hy => pick_equal hy hx),sum_const,nsmul_eq_mul] at eq
  exact (inv_eq_of_mul_eq_one_right eq).symm

theorem pick_sub_prob (sub : T ⊆ S) :
    prob (fun w => ∃ x ∈ T, pick S w = some x) ≤ (T.card:ℝ) / S.card := by
  refine (prob_exists T (fun x w => pick S w = some x)).trans_eq ?_
  rw [sum_congr rfl (fun x hx => pick_prob (sub hx))]
  simp [div_eq_mul_inv]

theorem pick_mismatch (S T : Finset D) (hs : S.Nonempty) :
    prob (fun w => pick S w ≠ pick T w) ≤
      (((S \ T).card:ℝ) + (T \ S).card) / S.card := by
  · have h (w) (hne : pick S w ≠ pick T w) :
        ∃ x ∈ (S \ T) ∪ (T \ S), pick (S ∪ T) w = some x := by
      obtain ⟨x,hx,e⟩ := pick_exists (hs.mono (subset_union_left (s₂:=T))) w
      refine ⟨x,?_,e⟩
      simp only [mem_union,mem_sdiff]
      rcases mem_union.mp hx with hx|hx
      · exact Or.inl ⟨hx,fun hy => hne ((pick_subset subset_union_left e hx).trans
          (pick_subset subset_union_right e hy).symm)⟩
      · exact Or.inr ⟨hx,fun hy => hne ((pick_subset subset_union_left e hy).trans
          (pick_subset subset_union_right e hx).symm)⟩
    have sub : (S \ T) ∪ (T \ S) ⊆ S ∪ T :=
      union_subset_union sdiff_subset sdiff_subset
    refine (prob_mono h).trans ((pick_sub_prob sub).trans ?_)
    refine div_le_div₀ (by positivity) ?_ ?_ ?_
    · exact_mod_cast card_union_le (S \ T) (T \ S)
    · exact_mod_cast card_pos.mpr hs
    · exact_mod_cast card_le_card (show S ⊆ S ∪ T from subset_union_left)

end
end PCF
