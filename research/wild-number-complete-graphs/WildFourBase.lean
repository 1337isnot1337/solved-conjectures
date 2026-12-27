import WildFourMass

/-!
# Deleting a vertex from a seven-set

A seven-set with six doubles and no triple has at least three deletions
giving two-double cores under the six-set colour bound.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

/-- Adjoining a vertex adds both endpoints iff its mate lies in the old set. -/
theorem insert_count {T : Finset V} {x : V} (hx : x ∉ T) (c : C) :
    (F.ends (insert x T) c).card =
      (F.ends T c).card + if F.mate c x ∈ T then 2 else 0 := by
  have mem (y : V) : y ∈ F.ends (insert x T) c ↔ y ∈ F.ends T c ∨
      ((y = x ∨ y = F.mate c x) ∧ F.mate c x ∈ T) := by
    by_cases hy : y = x
    · subst y
      simp [ends, F.ne, hx]
    by_cases hm : y = F.mate c x
    · subst y
      simp [ends, F.ne, F.invol, hx]
    have ne : F.mate c y ≠ x := fun e => hm ((F.invol c y).symm.trans (congrArg (F.mate c) e))
    simp [ends, hy, hm, ne]
  by_cases h : F.mate c x ∈ T
  · have eq : F.ends (insert x T) c = insert x (insert (F.mate c x) (F.ends T c)) := by
      ext y
      simp only [mem, mem_insert, h, and_true]
      tauto
    rw [eq, card_insert_of_notMem (by simp [ends, hx, (F.ne c x).symm]),
      card_insert_of_notMem (by simp [ends, F.invol, hx]), ite_eq_left h]
  · have eq : F.ends (insert x T) c = F.ends T c := by
      ext y
      simp [mem, h]
    rw [eq, ite_eq_right h, Nat.add_zero]

private theorem erase_count {U : Finset V} {x : V} (hx : x ∈ U) (c : C) :
    (F.ends U c).card =
      (F.ends (U.erase x) c).card + if F.mate c x ∈ U then 2 else 0 := by
  simpa only [insert_erase hx, mem_erase, F.ne c x, ne_eq, not_false_eq_true, true_and]
    using F.insert_count (notMem_erase x U) c

variable [Fintype C]

/-- Each double survives on deleting precisely the three uncovered vertices. -/
theorem deletion_sum {U : Finset V} (h7 : U.card = 7) (h : F.NoTriple U) :
    ∑ y ∈ U, (F.doubles (U.erase y)).card = 3 * (F.doubles U).card := by
  have step (y : V) (hy : y ∈ U) : F.doubles (U.erase y) =
      (F.doubles U).filter (fun c => F.mate c y ∉ U) := by
    ext c
    simp only [doubles, mem_filter, mem_univ, true_and]
    have ht := h c
    have he := F.erase_count hy c
    by_cases hm : F.mate c y ∈ U <;> simp [hm] at he ⊢ <;> omega
  have count (c : C) (hc : c ∈ F.doubles U) :
      (U.filter fun y => F.mate c y ∉ U).card = 3 := by
    have hd := (mem_filter.mp hc).2
    have he := card_filter_add_card_filter_not (s := U) (fun y => F.mate c y ∈ U)
    unfold ends at hd
    omega
  calc
    _ = ∑ y ∈ U, ∑ c ∈ F.doubles U, if F.mate c y ∉ U then 1 else 0 := by
      refine sum_congr rfl fun y hy => ?_
      rw [step y hy, sum_boole, Nat.cast_id]
    _ = ∑ _ ∈ F.doubles U, (3 : ℕ) := by
      rw [sum_comm]
      refine sum_congr rfl fun c hc => ?_
      rw [sum_boole, Nat.cast_id, count c hc]
    _ = _ := by simp [Nat.mul_comm]

/-- With six doubles the deletion counts sum to 18. Each is at least two,
so at least three deletions attain two. -/
theorem three_cores (hc : Fintype.card C = 15) {U : Finset V}
    (h7 : U.card = 7) (h : F.NoTriple U) (hd : (F.doubles U).card = 6)
    (hsix : ∀ T : Finset V, T ⊆ U → T.card = 6 → 2 ≤ (F.missing T).card) :
    ∃ S ⊆ U, 3 ≤ S.card ∧ ∀ x ∈ S, F.Core (U.erase x) := by
  have six (x : V) (hx : x ∈ U) : (U.erase x).card = 6 := by
    rw [card_erase_of_mem hx, h7]
  have clean (x : V) (hx : x ∈ U) : F.NoTriple (U.erase x) := by
    intro c
    have ht := h c
    have he := F.erase_count hx c
    split at he <;> omega
  let good (x : V) := (F.doubles (U.erase x)).card = 2
  have lower (x : V) (hx : x ∈ U) :
      3 ≤ (F.doubles (U.erase x)).card + if good x then 1 else 0 := by
    have he := F.relation (clean x hx)
    rw [six x hx, hc] at he
    have bound := hsix _ (erase_subset _ _) (six x hx)
    unfold good
    split <;> omega
  refine ⟨U.filter good, filter_subset _ _, ?_, ?_⟩
  · have hn := sum_le_sum lower
    rw [sum_add_distrib, F.deletion_sum h7 h, hd, ← card_filter, sum_const, h7] at hn
    norm_num at hn
    exact Nat.le_of_add_le_add_left (show 18 + 3 ≤ 18 + (U.filter good).card from hn)
  · intro x hx
    obtain ⟨hu, hg⟩ := mem_filter.mp hx
    exact ⟨six x hu, clean x hu, hg⟩

/-- Every triple-free six-double seven-set avoiding p gives a base under
the six-set colour bound. -/
theorem six_base (hc : Fintype.card C = 15) {p : V} {U : Finset V} (hp : p ∉ U)
    (h7 : U.card = 7) (h : F.NoTriple U) (hd : (F.doubles U).card = 6)
    (hsix : ∀ T : Finset V, T ⊆ U → T.card = 6 → 2 ≤ (F.missing T).card) :
    F.Base p U 6 := by
  obtain ⟨S, sub, hn, core⟩ := F.three_cores hc h7 h hd hsix
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  exact ⟨hp, h7, h, hd, x, sub hx, core x hx⟩

end WildFour.Factorization
