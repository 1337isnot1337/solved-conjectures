import StarFirstDefs

/-!
# Greedy orders with a prescribed first coordinate

If the suffix terms are too small and the last degree dominates all
degrees after the first, a test must start at the prescribed coordinate
and end before the last position. Its prefix can still be read one
coordinate at a time when extra coordinates are already known.
-/

namespace Stars
open Finset

variable {r n : ℕ} {d : ℕ → ℕ} {R : Finset (Fin r → Fin n)}

private theorem first_order (R : Finset (Fin r → Fin n)) (x : Fin r) :
    ∃ l : List (Fin r), l.Nodup ∧ l.toFinset = univ ∧ l[0]? = some x ∧
      ∀ k, 1 ≤ k → ∀ z, l[k]? = some z → ∀ y ∈ l.drop k,
        peak R (l.take k).toFinset z ≤ peak R (l.take k).toFinset y := by
  obtain ⟨l, nd, enum, greedy⟩ := greedy_order R {x} (univ.erase x)
  have fresh : x ∉ l := by rw [← List.mem_toFinset, enum]; exact notMem_erase _ _
  refine ⟨x :: l, List.nodup_cons.mpr ⟨fresh, nd⟩, ?_, rfl, ?_⟩
  · rw [List.toFinset_cons, enum, insert_erase (mem_univ _)]
  intro k hk z atZ y hy
  cases k with
  | zero => omega
  | succ k =>
    rw [List.take_succ_cons, List.toFinset_cons]
    simpa only [singleton_union] using greedy k z atZ y hy

/-- The first unread coordinate in this prefix has cost at most b,
as conditioning on already known coordinates only reduces support. -/
private theorem first_prefix_access {l : List (Fin r)} {x : Fin r} {j b : ℕ}
    (start : l[0]? = some x) (len : j ≤ l.length)
    (steps : ∀ k, 1 ≤ k → k < j → ∀ z, l[k]? = some z → peak R (l.take k).toFinset z ≤ b) :
    FirstAccess R x (l.take j).toFinset b := by
  intro S hx missing
  by_contra stuck
  apply missing
  suffices ∀ k ≤ j, (l.take k).toFinset ⊆ S from this j le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    have atK : k < l.length := hk.trans len
    have prior := ih (Nat.le_of_succ_le hk)
    rw [List.take_succ_eq_append_getElem atK, List.toFinset_append]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq]
    apply union_subset prior
    apply singleton_subset_iff.mpr
    have here := List.getElem?_eq_getElem atK
    by_cases zero : k = 0
    · subst k
      rwa [Option.some.inj (here.symm.trans start)]
    have mem : l[k] ∈ (l.take j).toFinset := by
      apply List.mem_toFinset.mpr
      apply List.mem_of_getElem? (i := k)
      rw [List.getElem?_take_of_lt hk, here]
    by_contra unknown
    exact stuck ⟨l[k], mem_sdiff.mpr ⟨mem, unknown⟩,
      (peak_mono R prior _).trans (steps k (by omega) hk _ here)⟩

/-- A relation larger than every suffix bound assigns a proper prefix
of length at least two to each choice of first coordinate. -/
theorem first_assignments (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (last : ∀ k ∈ Ico 2 r, d k ≤ d (r-1))
    (obs : Obstructing R d) (large : suffixMaximum r n d < R.card) :
    FirstAssignments R d := by
  intro x
  obtain ⟨l, nd, enum, head, greedy⟩ := first_order R x
  obtain ⟨i, j, lo, ij, hi, split, bound, steps⟩ :=
    greedy_test_bound R r n d (Fintype.card_fin r) (Fintype.card_fin n).le obs l nd enum greedy
  have first : i = 1 := by
    by_contra later
    apply large.not_ge
    refine bound.trans (greedy_interval_le_suffix_from pos ?_ lo ij hi split)
    intro k hk
    obtain ⟨ik, kr⟩ := mem_Ico.mp hk
    exact last k (mem_Ico.mpr ⟨by omega, kr⟩)
  subst i
  have proper : j < r := by
    rcases hi.eq_or_lt with rfl | lt
    · rw [Nat.sub_sub_self ij.le] at bound
      exact (large.not_ge (bound.trans (le_sup
        (f := fun k => n^k * (min n (blockProduct d k j))^(j-k))
        (mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, ij⟩, split⟩)))).elim
    exact lt
  have len : j ≤ l.length := by
    rw [← List.toFinset_card_of_nodup nd, enum, card_univ, Fintype.card_fin]
    exact hi
  have card : (l.take j).toFinset.card = j := by
    rw [List.toFinset_card_of_nodup (nd.sublist (List.take_sublist _ _)),
      List.length_take_of_le len]
  refine ⟨(l.take j).toFinset, ?_, ?_⟩
  · apply List.mem_toFinset.mpr
    apply List.mem_of_getElem? (i := 0)
    rw [List.getElem?_take_of_lt (by omega : 0 < j), head]
  rw [card]
  exact ⟨ij, proper, first_prefix_access head len steps⟩

end Stars
