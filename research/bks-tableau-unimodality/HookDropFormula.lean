import HookDropLists
import HookDropWindow
import HookPrefix

/-! # Cancelling the common factors in Stanley's identity -/

namespace HookAudit.Drops
open Sporadic Formula Cells Rows Forms

variable {a : Shape} {u v : ℕ}

private theorem quotient (shape : a.Pairwise (· ≥ ·))
    {H C R : List ℕ} {f : Seq}
    (h : (hooks a).Perm ([1] ++ H ++ C)) (s : (numbers a.sum).Perm (C ++ R))
    (d : factors H f = start) :
    diff 1 (shifted a (shift a)) = factors R f := by
  have full := (normalized (decreasing shape)).2
  have pos : ∀ i ∈ H ++ C, 0 < i := by
    intro i hi
    apply hooks_pos a i
    rw [h.mem_iff,List.append_assoc]
    exact List.mem_append_right _ hi
  rw [List.append_assoc] at h
  rw [factors_perm h,factors_perm s,factors_append [1],factors,factors,factors_append C R] at full
  apply unique pos
  rw [full,interchange (H ++ C),factors_append,d]

private theorem split_numbers (u v : ℕ) :
    numbers (u+v) = numbers u ++ List.range' (u+1) v := by
  rw [numbers_range,numbers_range,Nat.add_comm u 1,List.range'_append_1]

private theorem add_number (u : ℕ) : numbers (u+1) = numbers u ++ [u+1] := by
  simp [numbers,List.range_succ]

theorem hook_formula (shape : a.Pairwise (· ≥ ·)) (hv : 1 ≤ v)
    (e : a.sum = u+v+1) (p : (hooks a).Perm (hookList u v)) :
    diff 1 (shifted a (shift a)) = hookDiff u v := by
  apply quotient shape (C := numbers u ++ [u+v+1]) (H := List.range' 2 (v-1))
  · have vlist : numbers v = [1] ++ List.range' 2 (v-1) := by
      rw [numbers_range,← Nat.sub_add_cancel hv,List.range',Nat.add_sub_cancel]
      rfl
    apply p.trans
    rw [hookList,vlist,List.perm_iff_count]
    intro k
    simp only [List.count_append]
    omega
  · rw [e,add_number,split_numbers,List.perm_iff_count]
    intro k
    simp only [List.count_append]
    omega
  have d := denominator (by decide : 2 = 1 ∨ 2 = 2) (v-1)
  rwa [show 2-1+(v-1) = v by omega] at d

theorem pair_formula (shape : a.Pairwise (· ≥ ·)) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (e : a.sum = u+v) (p : (hooks a).Perm (pairList u v)) :
    diff 1 (shifted a (shift a)) = pairDiff u v := by
  let H := [v] ++ numbers (v-2)
  let C := arm u ++ [u+v-1]
  let R := List.range' (u+1) (v-2) ++ ([u-1] ++ [u+v])
  have h : (hooks a).Perm ([1] ++ H ++ C) := by
    apply p.trans
    rw [pairList,List.perm_iff_count]
    intro k
    simp only [H,C,arm,List.count_append]
    omega
  have s : (numbers a.sum).Perm (C ++ R) := by
    have base : numbers u = numbers (u-2) ++ [u-1] ++ [u] := by
      have t (j : ℕ) (lo : 1 ≤ j) : numbers j = numbers (j-1) ++ [j] := by
        simpa [Nat.sub_add_cancel lo] using add_number (j-1)
      rw [t u (by omega),t (u-1) (by omega),show u-1-1 = u-2 by omega]
    have all : numbers (u+v) = numbers u ++ List.range' (u+1) (v-2) ++ [u+v-1] ++ [u+v] := by
      have s := split_numbers u (v-2)
      have t := add_number (u+(v-2)+1)
      rw [add_number (u+(v-2)),s,show u+(v-2)+1 = u+v-1 by omega,
        show u+v-1+1 = u+v by omega] at t
      exact t
    rw [e,all,base,List.perm_iff_count]
    intro k
    simp only [C,R,arm,List.count_append]
    omega
  have d : factors H (extend v (parts 1 (v-2))) = start := by
    rw [show H = [v] ++ numbers (v-2) by rfl,factors_append,factors,factors,
      reduce (by omega),numbers_range]
    simpa using denominator (Or.inl rfl) (v-2)
  rw [quotient shape h s d,show R = List.range' (u+1) (v-2) ++ ([u-1] ++ [u+v]) by rfl,factors_append]
  rfl

end HookAudit.Drops
