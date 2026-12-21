import Conjectures.EightCyclePlaneDefs

/-! Discarding j coordinates of an additive basis gives the required
height group. The discarded coordinates distinguish the members of a fiber. -/

namespace EightCycle.Plane
open Finset Filter
open scoped Classical
noncomputable section

def smallFibers {F T : Type} [Fintype F] (π : F → T) (h : ℕ) : Prop :=
  ∀ z, (univ.filter fun x => π x = z).card ≤ h

private theorem small_of_rem {X Y Z : Type} [Fintype X] [Fintype Z] (φ : X → Y)
    (rem : X → Z) {h : ℕ} (card : Fintype.card Z = h)
    (inj : ∀ x y, φ x = φ y → rem x = rem y → x = y) : smallFibers φ h := by
  intro z
  refine le_trans ?_ ((card_univ.trans card).le)
  refine card_le_card_of_injOn rem (fun _ _ => mem_univ _) ?_
  intro x hx y hy he
  exact inj x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he

theorem field (k j : ℕ) (hk : 0 < k) (hj : j ≤ k) :
    ∃ (F T : Type) (_ : Field F) (_ : AddCommGroup T) (_ : Fintype F) (_ : Fintype T)
      (π : F →+ T), (2:F) ≠ 0 ∧ Fintype.card F = 3^k ∧
      Fintype.card T * 3^j = 3^k ∧ smallFibers π (3^j) := by
  let F := GaloisField 3 k
  let T := Fin (k-j) → ZMod 3
  let : Fintype F := Fintype.ofFinite _
  let e := (Module.finBasisOfFinrankEq (ZMod 3) F
    (GaloisField.finrank 3 hk.ne')).equivFun
  let π : F →+ T :=
    { toFun := fun x i => e x ⟨i.val,by omega⟩
      map_zero' := by funext i; simp [T]
      map_add' := by intro x y; funext i; simp [T] }
  refine ⟨F,T,inferInstance,inferInstance,inferInstance,inferInstance,π,?_,?_,?_,?_⟩
  · have h : (3:F) = 0 := by exact_mod_cast (CharP.cast_eq_zero F 3)
    intro two
    simp [show (3:F) = 2+1 by ring,two] at h
  · rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 k hk.ne'
  · unfold T
    rw [Fintype.card_fun,ZMod.card,Fintype.card_fin,← pow_add,Nat.sub_add_cancel hj]
  let rem := fun (x : F) (i : Fin j) => e x ⟨i.val+(k-j),by omega⟩
  refine small_of_rem π rem (by rw [Fintype.card_fun,ZMod.card,Fintype.card_fin]) ?_
  · intro x y eq he
    apply e.injective
    funext i
    by_cases h : i.val < k-j
    · exact congrFun eq ⟨i.val,h⟩
    have t := congrFun he ⟨i.val-(k-j),by omega⟩
    unfold rem at t
    rwa [show (⟨i.val-(k-j)+(k-j),by omega⟩ : Fin k) = i from Fin.ext (by simp; omega)] at t

end
end EightCycle.Plane
