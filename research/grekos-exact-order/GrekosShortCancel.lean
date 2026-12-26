import GrekosShortDefs

/-!
# Cancelling the marks present in a representation

The marks in a row are distinct. Remove one copy of each matched mark
from the multiset representing that row. The remaining terms avoid the
marks at all absent positions, in any enumeration of those positions.
-/

namespace GrekosScalar
open Finset

variable {H : Type*} [AddCommGroup H] [DecidableEq H] {m n : ℕ} {A : Set H}

theorem cancel_present (x : Fin m → Fin n → H) (a : Fin m → Fin n)
    (inj : Function.Injective fun i => x i (a i)) (s : H)
    (r : Multiset H) (sz : r.card = m) (inside : ∀ y ∈ r, y ∈ A)
    (sum : r.sum = s + total x a) (I : Finset (Fin m)) (eq : absent x a r.toFinset = I)
    (e : Fin I.card ≃ I) :
    ∃ q : Multiset H, q.card = I.card ∧ (∀ y ∈ q, y ∈ A) ∧
      q.sum = s + total (fun i => x (e i)) (fun i => a (e i)) ∧
      ∀ i : Fin I.card, x (e i) (a (e i)) ∉ q.toFinset := by
  let f (i : Fin m) := x i (a i)
  let matched := (univ \ I).image f
  have pattern (i : Fin m) : i ∈ I ↔ f i ∉ r.toFinset := by
    rw [← eq, absent, mem_filter]
    exact and_iff_right (mem_univ _)
  have sub : matched ⊆ r.toFinset := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    exact not_not.mp (mt (pattern i).mpr (mem_sdiff.mp hi).2)
  have le : matched.val ≤ r := (val_le_iff.mpr sub).trans (Multiset.dedup_le r)
  have rem : r - matched.val ≤ r := Multiset.sub_le_self _ _
  refine ⟨r - matched.val, ?_, fun y hy => inside y (Multiset.mem_of_le rem hy), ?_, ?_⟩
  · have size : matched.card + I.card = m := by
      unfold matched
      rw [card_image_of_injective _ inj, card_sdiff_add_card_eq_card (subset_univ _),
        card_univ, Fintype.card_fin]
    rw [Multiset.card_sub le, sz, ← card_def]
    omega
  · have split : matched.val.sum + total (fun i => x (e i)) (fun i => a (e i)) = total x a := by
      have projected : total (fun i => x (e i)) (fun i => a (e i)) = ∑ i ∈ I, f i :=
        (e.sum_comp (fun i : I => f i)).trans (sum_coe_sort I f)
      unfold matched
      rw [projected, sum_val, sum_image inj.injOn]
      exact sum_sdiff (f := f) (subset_univ I)
    apply add_right_cancel (b := matched.val.sum)
    rw [← Multiset.sum_add, Multiset.sub_add_cancel le, sum, ← split]
    ac_rfl
  · intro i hy
    apply (pattern _).mp (e i).property
    exact Multiset.mem_toFinset.mpr (Multiset.mem_of_le rem (Multiset.mem_toFinset.mp hy))

end GrekosScalar
