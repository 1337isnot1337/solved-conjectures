import Conjectures.UlamOddGreedyStep
import Conjectures.UlamOddGreedyCost

namespace Ulam.Odd.Align
open Finset Function Real Greedy
open scoped Classical
noncomputable section

/-- Assemble the successful rows, stopping at the height threshold. -/
theorem greedy {d n K : ℕ} {C t z N E : ℝ} {Q R : System (Fin n)}
    {Y W T U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}
    {F : Fin n → System (Fin n)} {f : Fin n → Fin n}
    (s : Scale d K n C t z N) (a : Rows d n C t N Q Y F T)
    (r : Spread d n C t z N E R U l) (sub : W ⊆ Y)
    (good : ∀ y ∈ W, Good T (F y) R l U (quota d n C t z (F y).card) N f) :
    ∃ P g, Placement Q R l P g f ∧
      min (height n t) (∑ y ∈ W, quota d n C t z (F y).card) ≤ P.card := by
  let k (y) := quota d n C t z (F y).card
  suffices ∃ P g, Within Q R l T W P g f ∧
      min (height n t) (∑ y ∈ W, k y) ≤ P.card by
    obtain ⟨P,g,p,c⟩ := this
    exact ⟨P,g,p.toPlacement,c⟩
  induction W using Finset.induction_on with
  | empty =>
    exact ⟨∅,id,⟨⟨by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩,by simp,by simp⟩,
      by simp⟩
  | @insert y W fresh ih =>
    have hY := sub (mem_insert_self y W)
    have h := good y (mem_insert_self y W)
    obtain ⟨P,g,p,b⟩ := ih ((subset_insert _ _).trans sub)
      (fun _ e => good _ (mem_insert_of_mem e))
    rcases le_or_gt (height n t) P.card with g'|g'
    · exact ⟨P,_,p.update fresh y,(min_le_left _ _).trans g'⟩
    rcases fresh_or_large h (quota_le s (a.row _ hY)).1 (forbid_cost s a r hY p g') with
      ⟨w,m⟩|⟨w,allow,m⟩
    · refine ⟨_,_,one (g := fun _ => w) (w := w) a r hY rfl
        (mem_insert_self _ _) f,?_⟩
      rw [single_card]
      exact (min_le_left _ _).trans m
    obtain ⟨A,g'',c,hc⟩ := append_row a r hY fresh p allow
    refine ⟨A,g'',c,?_⟩
    rw [hc,sum_insert fresh]
    change k y ≤ _ at m
    omega

end
end Ulam.Odd.Align
