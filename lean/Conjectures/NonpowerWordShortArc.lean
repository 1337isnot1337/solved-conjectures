import Conjectures.NonpowerWordAdditive

/-! A split can create a small cycle only when one endpoint lies in a
short forward arc of the other. This uses a deterministic path bound and
does not require independence of the original word's cycle lengths. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {N : ℕ} {W : Perm (Fin (N+1))} {x y : Fin (N+1)}

theorem cycle_arc (hs : W.SameCycle x y) : y ∈ arc W x (cycleLength W x) := by
  let T := univ.filter (W.SameCycle x)
  have ht : ClosedBlock W T := fun z hz =>
    mem_filter.mpr ⟨mem_univ _,sameCycle_apply_right.mpr (mem_filter.mp hz).2⟩
  have hx : x ∈ T := mem_filter.mpr ⟨mem_univ _,SameCycle.refl _ _⟩
  obtain ⟨d,hd,he,hsu,hc⟩ := orbit_block ht hx
  have hle : d ≤ cycleLength W x := he.symm.le.trans (card_le_card hsu)
  have hi : x ∈ arc W x d := mem_arc.mpr ⟨0,hd,by simp⟩
  obtain ⟨k,hk⟩ := hs.exists_nat_pow_eq
  have hm : y ∈ arc W x d := hk ▸ closed_pow hc hi k
  obtain ⟨i,hi',e⟩ := mem_arc.mp hm
  exact mem_arc.mpr ⟨i,hi'.trans_le hle,e⟩

theorem split_short_path (h : ¬ (W * swap x y).SameCycle x y) :
    y ∈ arc W x (cycleLength (W * swap x y) y + 1) := by
  let Q := W * swap x y
  have hs : Q.SameCycle y (W x) := by
    have hq : Q y = W x := by simp [Q]
    rw [← hq,sameCycle_apply_right]
  have hr : Q.SameCycle (W x) = Q.SameCycle y :=
    funext fun _ => propext ⟨hs.trans,hs.symm.trans⟩
  have eq : cycleLength Q (W x) = cycleLength Q y := by
    unfold cycleLength
    apply congrArg Finset.card
    ext z
    simp only [mem_filter,hr]
  have ha := cycle_arc hs.symm
  rw [eq] at ha
  obtain ⟨i,hi,hy⟩ := mem_arc.mp ha
  have path (k : ℕ) : (∃ j ≤ k, (W ^ j) x = y) ∨ (Q ^ k) (W x) = (W ^ (k+1)) x := by
    induction k with
    | zero => exact Or.inr (by simp)
    | succ k ih =>
      rcases ih with ⟨j,hj,hj'⟩|e
      · exact Or.inl ⟨j,by omega,hj'⟩
      by_cases hh : (Q ^ k) (W x) = y
      · exact Or.inl ⟨k+1,le_rfl,e.symm.trans hh⟩
      have hn : (Q ^ k) (W x) ≠ x := by
        intro hx
        apply h
        have hm : Q.SameCycle y ((Q ^ k) (W x)) := sameCycle_pow_right.mpr hs
        rw [hx] at hm
        exact hm.symm
      right
      rw [pow_succ' Q, mul_apply, show Q ((Q ^ k) (W x)) = W ((Q ^ k) (W x)) by
        exact congrArg W (swap_apply_of_ne_of_ne hn hh), e, ← mul_apply, ← pow_succ']
  apply mem_arc.mpr
  change ∃ j < cycleLength Q y + 1, _
  rcases path i with ⟨j,hj,hj'⟩|e
  · exact ⟨j, by omega,hj'⟩
  · exact ⟨i+1, by omega,e.symm.trans hy⟩

end
end FerayNonpower
