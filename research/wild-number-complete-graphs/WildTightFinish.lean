import WildTightTriple
import WildTightTen

/-!
# Ten points for at least four pairwise tight colours

This discharges the geometric hypothesis of the square count in
WildTightTen, for an arbitrary one-factorization on 34 points.
-/

namespace WildFour.Factorization.Rooted.Design.Tight
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C}

variable {K : Finset C}

private theorem support (nv : Fintype.card V = 34) (cl : Clique (tight F) K)
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (one : (pivot F a b c).card = 1) :
    ∃ H, H.card = 10 ∧ Stable F K H := by
  have ten : (region F a b c).card = 10 := by rw [region_size nv ab ac bc,one]
  refine ⟨_,ten,?_⟩
  intro d hd
  by_cases k : d ∈ ({a,b,c} : Finset C)
  · exact region_stable ac bc d k
  have edge (x) (hx : x ∈ K) (m : x ∈ ({a,b,c} : Finset C)) : Good F x d := by
    have ne : x ≠ d := fun e => k (e ▸ m)
    exact ⟨ne,cl x hx d hd ne⟩
  have ad := edge a ha (by simp)
  have bd := edge b hb (by simp)
  have cd := edge c hc (by simp)
  have le := at_most_one nv ab ad bd ac bc cd.flip
  rcases (show (pivot F a b d).card = 0 ∨ (pivot F a b d).card = 1 by omega) with e|e
  · rw [six_agree nv ab ac bc ad bd cd one e]
    exact region_stable ad cd d (by simp)
  · rw [ten_agree nv ab ac bc ad bd cd one e]
    exact region_stable ad bd d (by simp)

/-- The same ten-set works for the entire clique. -/
theorem ten_clique (nv : Fintype.card V = 34) (size : 4 ≤ K.card)
    (cl : Clique (tight F) K) : ∃ H, H.card = 10 ∧ Stable F K H := by
  obtain ⟨U,sub,four⟩ := exists_subset_card_eq size
  obtain ⟨a,b,c,d,ab,ac,ad,bc,bd,cd,rfl⟩ := card_eq_four.mp four
  have ha := sub (show a ∈ _ by simp)
  have hb := sub (show b ∈ _ by simp)
  have hc := sub (show c ∈ _ by simp)
  have hd := sub (show d ∈ _ by simp)
  have h₁ : Good F a b := ⟨ab,cl _ ha _ hb ab⟩
  have h₂ : Good F a c := ⟨ac,cl _ ha _ hc ac⟩
  have h₃ : Good F b c := ⟨bc,cl _ hb _ hc bc⟩
  have h₄ : Good F a d := ⟨ad,cl _ ha _ hd ad⟩
  have h₅ : Good F b d := ⟨bd,cl _ hb _ hd bd⟩
  have h₆ : Good F c d := ⟨cd,cl _ hc _ hd cd⟩
  have le := at_most_one nv h₁ h₂ h₃ h₄ h₅ h₆
  by_cases one : (pivot F a b c).card = 1
  · exact support nv cl ha hb hc h₁ h₂ h₃ one
  have st : ∀ x ∈ hole F a b, F.mate c x ∈ hole F a b := by
    rw [six_region nv h₁ h₂ h₃ (by omega)]
    exact region_stable h₂ h₃ c (by simp)
  have other := positive nv h₁ h₄ h₅ h₂ h₃ h₆.flip st
  exact support nv cl ha hb hd h₁ h₄ h₅ other

theorem ten_rule (F : Factorization V C) (nv : Fintype.card V = 34) : TenRule F :=
  fun _ size => ten_clique nv size.ge

/-- At most 363 tight pairs, hence at most 3531 alternating squares. -/
theorem square_bound (F : Factorization V C) (nv : Fintype.card V = 34) :
    (edges (tight F) univ).card ≤ 363 ∧ allSquares F ≤ 3531 :=
  squares_of_ten nv (ten_rule F nv)

end WildFour.Factorization.Rooted.Design.Tight
