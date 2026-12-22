import Conjectures.EightCycleCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable [Fintype α]

abbrev Orderings (α : Type*) [Fintype α] := α ≃ Fin (Fintype.card α)

def first (S : Finset α) (x : α) :=
  (univ : Finset (Orderings α)).filter fun o => ∀ y ∈ S, o x ≤ o y

def ballots (α : Type*) [Fintype α] := Fintype.card (Orderings α)

theorem ballots_pos (α : Type*) [Fintype α] : 0 < ballots α :=
  Fintype.card_pos_iff.mpr ⟨Fintype.equivFin α⟩

theorem first_weight (hx : x ∈ S) :
    ballots α ≤ S.card * (first S x).card := by
  classical
  have he (o : Orderings α) : ∃ y ∈ S, ∀ z ∈ S, o y ≤ o z :=
    S.exists_min_image o ⟨x,hx⟩
  choose y hy hmin using he
  let f (o : Orderings α) := (y o,(Equiv.swap x (y o)).trans o)
  have hv (o) : f o ∈ S ×ˢ first S x := by
    refine mem_product.mpr ⟨hy o,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    intro z hz
    change o (Equiv.swap x (y o) x) ≤ o (Equiv.swap x (y o) z)
    rw [Equiv.swap_apply_left]
    apply hmin
    by_cases h : z=x
    · rw [h,Equiv.swap_apply_left];exact hy _
    by_cases h' : z=y o
    · rw [h',Equiv.swap_apply_right];exact hx
    rw [Equiv.swap_apply_of_ne_of_ne h h']
    exact hz
  have hi : Function.Injective f := by
    intro o p hop
    obtain ⟨hl,hr⟩ := Prod.mk.inj hop
    change y o = y p at hl
    change (Equiv.swap x (y o)).trans o = (Equiv.swap x (y p)).trans p at hr
    rw [hl] at hr
    apply Equiv.ext
    intro a
    obtain ⟨b,rfl⟩ := (Equiv.swap x (y p)).surjective a
    exact DFunLike.congr_fun hr b
  have ht := card_le_card_of_injOn f (s:=univ) (fun o _ => hv o) hi.injOn
  unfold ballots
  rwa [card_univ,card_product] at ht

theorem first_mono (x : α) (h : S ⊆ T) : first T x ⊆ first S x := by
  intro o ho
  exact mem_filter.mpr ⟨mem_univ _,fun y hy => (mem_filter.mp ho).2 _ (h hy)⟩

theorem first_unique {o : Orderings α} (hx : o ∈ first S x) (hy : o ∈ first T y)
    (hu : y ∈ S) (hv : x ∈ T) : x = y :=
  o.injective (le_antisymm ((mem_filter.mp hx).2 _ hu) ((mem_filter.mp hy).2 _ hv))

end
end EightCycle
