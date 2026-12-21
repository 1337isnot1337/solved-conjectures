import Conjectures.EightCycleAxis

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}

variable [DecidableEq I] [Fintype I] [Fintype F] [Zero F] {i : I} {x y : I → F} {A P : Finset (I → F)}


def costAxes (A : Finset (I → F)) := (∑ i : I, (shadow i A).card) * Fintype.card F

def factor (I : Type*) [Fintype I] (B : ℕ) := 2 * (Fintype.card I * B)

def value (B : ℕ) (A : Finset (I → F)) : ℤ :=
  (factor I B * A.card : ℕ) - (costAxes A : ℤ)

theorem improve {X : Finset (I → F)} (h : value B P ≤ value B X) :
    factor I B * P.card + costAxes X ≤ factor I B * X.card + costAxes P := by
  unfold value at h
  zify
  push_cast at *
  linarith only [h]

theorem half (hb : 0 < B) (hi : 0 < Fintype.card I)
    (hs : Fintype.card (I → F) ≤ B * A.card)
    (hm : value B A ≤ value B P) : A.card ≤ 2 * P.card := by
  have h1 : costAxes A ≤ Fintype.card I * (B * A.card) :=
    (shadow_sum A).trans (Nat.mul_le_mul_left _ hs)
  have h2 := improve hm
  unfold factor at h2
  apply le_of_mul_le_mul_left _ (Nat.mul_pos hi hb)
  nlinarith only [h1,h2,Nat.zero_le (costAxes P)]

def moves (P : Finset (I → F)) (x : I → F) (i : I) :=
  (univ : Finset F).filter fun a => update x i a ∈ P

theorem line_size (P : Finset (I → F)) (x : I → F) (i : I) :
    (P.filter fun y => eraseAt i y = eraseAt i x).card ≤ (moves P x i).card := by
  refine card_le_card_of_injOn (fun y => y i) ?_ ?_
  · intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_univ _,(restore_other he.symm).symm ▸ hy⟩
  · intro y hy z hz he
    have h := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    change y i = z i at he
    rw [← restore y i,← restore z i,h,he]

theorem many_moves (hm : ∀ X ⊆ P, value B X ≤ value B P) (hx : x ∈ P) (i : I) :
    Fintype.card F ≤ factor I B * (moves P x i).card := by
  let L := P.filter fun y => eraseAt i y = eraseAt i x
  have hL : L ⊆ P := filter_subset _ _
  have h₁ : costAxes (P \ L) + Fintype.card F ≤ costAxes P := by
    have t := lose_shadow (i:=i) (P:=P \ L) sdiff_subset hx (by
      intro y hy he
      exact (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,he⟩))
    simpa only [costAxes,add_mul,one_mul] using Nat.mul_le_mul_right (Fintype.card F) t
  have h₂ := improve (hm (P \ L) sdiff_subset)
  have h₃ := congrArg (factor I B * ·) (card_sdiff_add_card_eq_card hL)
  have h₄ := Nat.mul_le_mul_left (factor I B) (show L.card ≤ _ from line_size P x i)
  rw [mul_add] at h₃
  omega

theorem prune (hb : 0 < B) (hi : 0 < Fintype.card I)
    (hs : Fintype.card (I → F) ≤ B * A.card) :
    ∃ P ⊆ A, A.card ≤ 2*P.card ∧ ∀ x ∈ P, ∀ i,
      Fintype.card F ≤ factor I B * (moves P x i).card := by
  obtain ⟨P,hp,hm⟩ := A.powerset.exists_max_image (value B) ⟨A,mem_powerset.mpr Subset.rfl⟩
  have h := mem_powerset.mp hp
  exact ⟨P,h,half hb hi hs (hm _ (mem_powerset.mpr Subset.rfl)),
    fun _ hx => many_moves (fun X hx => hm X (mem_powerset.mpr (hx.trans h))) hx⟩

end
end EightCycle.Copies
