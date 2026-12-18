import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

namespace Costello
open Finset
noncomputable section

variable {h q : ℕ}

abbrev Word (h m : ℕ) := Fin h → Fin (m+1)

def lin {m : ℕ} (α : Fin h → ZMod q) (w : Word h m) : ZMod q :=
  ∑ i, (w i).val * α i

def cube (α : Fin h → ZMod q) (m : ℕ) : Finset (ZMod q) := univ.image (lin (m:=m) α)

theorem cube_nonempty (α : Fin h → ZMod q) (m : ℕ) : (cube α m).Nonempty :=
  ⟨lin α (0:Word h m),mem_image.mpr ⟨_,mem_univ _,rfl⟩⟩

theorem cube_card (α : Fin h → ZMod q) (m : ℕ) : (cube α m).card ≤ (m+1)^h :=
  card_image_le.trans (by rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin])

theorem cube_mono (α : Fin h → ZMod q) {m n : ℕ} (hm : m ≤ n) :
    cube α m ⊆ cube α n := by
  intro u hu
  obtain ⟨w,_,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨fun i => ⟨(w i).val,by have := (w i).isLt;omega⟩,mem_univ _,rfl⟩

theorem cube_add (α : Fin h → ZMod q) {m : ℕ} {u : ZMod q} (hu : u ∈ cube α m)
    (j : Fin h) : u + α j ∈ cube α (m+1) := by
  obtain ⟨w,_,rfl⟩ := mem_image.mp hu
  let y : Word h (m+1) := fun i =>
    ⟨(w i).val + if i = j then 1 else 0,by have := (w i).isLt;split <;> omega⟩
  refine mem_image.mpr ⟨y,mem_univ _,?_⟩
  simp [lin,y,add_mul,ite_mul,sum_add_distrib]

def pairs (s : Finset (ZMod q)) (t : ZMod q) :=
  univ.filter fun v : s × s => v.1.val - v.2.val = t

theorem pairs_le (s : Finset (ZMod q)) (t : ZMod q) : (pairs s t).card ≤ s.card := by
  refine card_le_card_of_injOn (fun x : s × s => x.2.val) (fun x _ => x.2.property) ?_
  intro x hx y hy he
  have hh := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  change x.2.val = y.2.val at he
  rw [he] at hh
  exact Prod.ext (Subtype.ext (sub_left_inj.mp hh)) (Subtype.ext he)

theorem overlap (α : Fin h → ZMod q) (m : ℕ) (j : Fin h) :
    2*(cube α m).card ≤ (cube α (m+1)).card + (pairs (cube α m) (α j)).card := by
  let s := cube α m
  let t := s.image (fun x => x + α j)
  have ht : t.card = s.card := card_image_of_injective _ (add_left_injective _)
  have hu : s ∪ t ⊆ cube α (m+1) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact cube_mono α (Nat.le_succ _) h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact cube_add α hy _
  have hi (x : ↥(s ∩ t)) : x.val-α j ∈ s := by
    obtain ⟨y,hy,he⟩ := mem_image.mp (mem_inter.mp x.property).2
    rw [← he,add_sub_cancel_right]
    exact hy
  let f : ↥(s ∩ t) → (s × s) := fun x =>
    (⟨x.val,(mem_inter.mp x.property).1⟩,⟨x.val-α j,hi x⟩)
  have hle : (s ∩ t).card ≤ (pairs s (α j)).card := by
    have h : (univ : Finset ↥(s ∩ t)).card ≤ (pairs s (α j)).card := by
      apply card_le_card_of_injOn f
      · intro x _
        exact mem_filter.mpr ⟨mem_univ _,sub_sub_cancel _ _⟩
      · intro x _ y _ e
        exact Subtype.ext (congrArg (fun u : s × s => u.1.val) e)
    rwa [card_univ,Fintype.card_coe] at h
  exact le_trans (by rw [card_union_add_card_inter,ht,two_mul])
    (Nat.add_le_add (card_le_card hu) hle)

end
end Costello
