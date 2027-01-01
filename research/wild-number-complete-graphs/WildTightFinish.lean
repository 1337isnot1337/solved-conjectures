import WildTightTriple
import WildTightTen

/-!
# Ten points for four pairwise tight colours

This discharges the geometric hypothesis of the square count in
WildTightTen, for an arbitrary one-factorization on 34 points.
-/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C}

private theorem support (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d)
    (one : (pivot F a b c).card = 1) :
    ∃ H, H.card = 10 ∧ Stable F {a,b,c,d} H := by
  have ten : (region F a b c).card = 10 := by rw [region_size nv ab ac bc,one]
  have extra : ∀ x ∈ region F a b c, F.mate d x ∈ region F a b c := by
    have le := at_most_one nv ab ad bd ac bc cd.flip
    rcases (show (pivot F a b d).card = 0 ∨ (pivot F a b d).card = 1 by omega) with e|e
    · rw [six_agree nv ab ac bc ad bd cd one e]
      exact region_stable ad cd d (by simp)
    · rw [ten_agree nv ab ac bc ad bd cd one e]
      exact region_stable ad bd d (by simp)
  refine ⟨_,ten,?_⟩
  intro i hi
  by_cases k : i ∈ ({a,b,c} : Finset C)
  · exact region_stable ac bc i k
  have id : i = d := by
    simp only [mem_insert,mem_singleton] at hi k
    grind
  rw [id]
  exact extra

theorem ten_rule (F : Factorization V C) (nv : Fintype.card V = 34) : TenRule F := by
  intro K size cl
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp size
  have h₁ : Good F a b := ⟨ab,cl _ (by simp) _ (by simp) ab⟩
  have h₂ : Good F a c := ⟨ac,cl _ (by simp) _ (by simp) ac⟩
  have h₃ : Good F b c := ⟨bc,cl _ (by simp) _ (by simp) bc⟩
  have h₄ : Good F a d := ⟨ad,cl _ (by simp) _ (by simp) ad⟩
  have h₅ : Good F b d := ⟨bd,cl _ (by simp) _ (by simp) bd⟩
  have h₆ : Good F c d := ⟨cd,cl _ (by simp) _ (by simp) cd⟩
  have le := at_most_one nv h₁ h₂ h₃ h₄ h₅ h₆
  by_cases one : (pivot F a b c).card = 1
  · exact support nv h₁ h₂ h₃ h₄ h₅ h₆ one
  have st : ∀ x ∈ hole F a b, F.mate c x ∈ hole F a b := by
    rw [six_region nv h₁ h₂ h₃ (by omega)]
    exact region_stable h₂ h₃ c (by simp)
  have other := positive nv h₁ h₄ h₅ h₂ h₃ h₆.flip st
  rw [pair_comm c d]
  exact support nv h₁ h₄ h₅ h₂ h₃ h₆.flip other

/-- At most 363 tight pairs, hence at most 3531 alternating squares. -/
theorem square_bound (F : Factorization V C) (nv : Fintype.card V = 34) :
    (edges (tight F) univ).card ≤ 363 ∧ allSquares F ≤ 3531 :=
  squares_of_ten nv (ten_rule F nv)

end WildFour.Factorization.Rooted.Design.Tight
