import HookDropMarks

/-! # The hook lists, in either orientation -/

namespace HookAudit.Drops
open Finset Gaps Sporadic Formula Cells

variable {a : Shape}

theorem numbers_range (n : ℕ) : numbers n = List.range' 1 n := by
  rw [numbers,List.range_eq_range',← List.range'_succ_left]

private theorem single_count (k i : ℕ) :
    [i].count k = if k = i then 1 else 0 := by
  rw [List.count_singleton]
  simp only [beq_iff_eq]
  split_ifs <;> omega

private theorem numbers_count (n k : ℕ) :
    (numbers n).count k = if 0 < k ∧ k ≤ n then 1 else 0 := by
  induction n with
  | zero => simp [numbers]; omega
  | succ n ih =>
    have e : numbers (n+1) = numbers n ++ [n+1] := by simp [numbers,List.range_succ]
    rw [e,List.count_append,ih,single_count]
    split_ifs <;> omega

private theorem read_count (k : ℕ) : (hooks a).count k = tally {k} a := by
  have f : (fun x : ℕ => x == k) = (fun x : ℕ => decide (x = k)) := by
    funext x
    by_cases h : x = k <;> simp [h]
  simp only [List.count_eq_length_filter,tally,mem_singleton,f]

def hookList (u v : ℕ) := numbers u ++ numbers v ++ [u+v+1]

def arm (u : ℕ) := numbers (u-2) ++ [u]

def pairList (u v : ℕ) := arm u ++ arm v ++ ([1] ++ [u+v-1])

theorem hook_swap (u v : ℕ) : (hookList u v).Perm (hookList v u) := by
  rw [hookList,hookList,Nat.add_comm v u]
  exact List.Perm.append_right _ List.perm_append_comm

theorem pair_swap (u v : ℕ) : (pairList u v).Perm (pairList v u) := by
  rw [pairList,pairList,Nat.add_comm v u]
  exact List.Perm.append_right _ List.perm_append_comm

theorem hook_list (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (wide : 2 ≤ width a 0) (tall : 2 ≤ a.length) (eq : a.sum+1 = width a 0+a.length) :
    (hooks a).Perm (hookList (width a 0-1) (a.length-1)) := by
  obtain ⟨P,H,r,d,l,t⟩ := boundary shape pos wide tall eq
  apply List.perm_iff_count.mpr
  intro k
  rw [read_count,hook_count r rfl k (t _),hookList,
    show width a 0-1 = H.card by omega,show a.length-1 = P.card by omega,
    show H.card+P.card+1 = a.sum by omega]
  simp only [List.count_append,numbers_count,single_count]

theorem pair_list (shape : a.Pairwise (· ≥ ·)) (pos : ∀ i ∈ a, 0 < i)
    (wide : 2 ≤ width a 0) (tall : 2 ≤ a.length) (eq : a.sum = width a 0+a.length) :
    (hooks a).Perm (pairList (width a 0) a.length) := by
  obtain ⟨P,H,r,d,l,t⟩ := boundary shape pos wide tall
    (show a.sum-1+1 = width a 0+a.length by omega)
  apply List.perm_iff_count.mpr
  intro k
  rw [read_count,pair_count r (by omega) k (t _),pairList,
    show width a 0+a.length-1 = a.sum-1 by omega]
  simp only [arm,List.count_append,numbers_count,single_count]
  rw [show width a 0-2 = H.card-1 by omega,show a.length-2 = P.card-1 by omega,← d,← l]

end HookAudit.Drops
