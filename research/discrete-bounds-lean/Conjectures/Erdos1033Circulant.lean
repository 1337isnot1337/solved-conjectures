import Conjectures.Erdos1033ScalarOpt

/-!
# The internal graph on the remainder class

Each vertex is joined to d vertices on either side in cyclic order.
-/
namespace Erdos1033
open scoped Classical
open Finset

noncomputable section

variable {w d : ℕ}

def arc (d : ℕ) (z : Fin w) : Prop := 0 < z.val ∧ z.val ≤ d

def circlePair (d : ℕ) (u v : Fin w) : Prop := arc d (v-u) ∨ arc d (u-v)

lemma circlePair_symm {u v : Fin w} : circlePair d u v → circlePair d v u := Or.symm

lemma circlePair_irrefl (u : Fin w) : ¬ circlePair d u u := by
  let _ : NeZero w := ⟨(Nat.zero_lt_of_lt u.isLt).ne'⟩
  simp [circlePair, arc]

lemma arc_count (h : d < w) :
    (∑ z : Fin w, if arc d z then 1 else 0 : ℕ) = d := by
  have eq : {z ∈ range w | 0 < z ∧ z ≤ d} = Ioc 0 d := by
    ext z
    simp only [mem_filter, mem_range, mem_Ioc]
    omega
  trans ∑ z : Fin w, if 0 < z.val ∧ z.val ≤ d then 1 else 0
  · apply sum_congr rfl
    intro z _
    by_cases hz : arc d z
    · rw [ite_eq_left hz, ite_eq_left (show 0 < z.val ∧ z.val ≤ d from hz)]
    · rw [ite_eq_right hz, ite_eq_right (show ¬ (0 < z.val ∧ z.val ≤ d) from hz)]
  rw [Fin.sum_univ_eq_sum_range (fun z ↦ if 0 < z ∧ z ≤ d then 1 else 0 : ℕ → ℕ), sum_boole,
      eq, Nat.card_Ioc]
  simp

lemma arc_disjoint (h : 2*d < w) (u v : Fin w) (hv : arc d (v-u)) : ¬ arc d (u-v) := by
  let _ : NeZero w := ⟨(Nat.zero_lt_of_lt u.isLt).ne'⟩
  have he : u-v = -(v-u) := (neg_sub v u).symm
  have ht : w - (v-u).val < w := Nat.sub_lt (Nat.zero_lt_of_lt u.isLt) hv.1
  rw [he, arc, Fin.val_neg', Nat.mod_eq_of_lt ht]
  have := hv.2
  omega

theorem circle_degree (h : 2*d < w) (u : Fin w) :
    (∑ v : Fin w, if circlePair d u v then 1 else 0 : ℕ) = 2*d := by
  let _ : NeZero w := ⟨(Nat.zero_lt_of_lt u.isLt).ne'⟩
  have split (v : Fin w) : (if circlePair d u v then 1 else 0 : ℕ) =
      (if arc d (v-u) then 1 else 0) + (if arc d (u-v) then 1 else 0) := by
    by_cases hv : arc d (v-u)
    · simp [circlePair, hv, arc_disjoint h u v hv]
    · simp [circlePair, hv]
  have shift (e : Fin w ≃ Fin w) :
      (∑ v : Fin w, if arc d (e v) then 1 else 0 : ℕ) = d := by
    exact (Fintype.sum_equiv e _ (fun z ↦ if arc d z then 1 else 0) (fun _ ↦ rfl)).trans
      (arc_count (by omega))
  simp_rw [split]
  rw [sum_add_distrib, two_mul]
  exact congrArg₂ (· + ·) (shift (Equiv.subRight u)) (shift (Equiv.subLeft u))

end
end Erdos1033
