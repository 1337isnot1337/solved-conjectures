import HookOrigin

/-!
# Reading the first differences from the quotient

After multiplying both sides by the same denominator, factors of
degree greater than the cutoff have no effect. Use the exact case
(modulus zero) of the cancellation lemma from HookAudit.
-/

namespace HookAudit.Forms
open Formula Sporadic Rows Cells

theorem interchange (l r : List ℕ) (f : Seq) :
    factors l (factors r f) = factors r (factors l f) := by
  rw [← factors_append,← factors_append]
  exact factors_perm List.perm_append_comm _

theorem cut {k n : ℕ} (h : k ≤ n) :
    (numbers n).filter (· ≤ k) = numbers k := by
  induction n, h using Nat.le_induction with
  | base =>
    apply List.filter_eq_self.mpr
    intro x m
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp m
    exact decide_eq_true (List.mem_range.mp hi)
  | succ n hn ih =>
    have e : numbers (n+1) = numbers n ++ [n+1] := by simp [numbers,List.range_succ]
    rw [e,List.filter_append,ih]
    simp [show ¬ n+1 ≤ k by omega]

theorem through_cutoff {v : List ℕ} {k n : ℕ} {f : Seq}
    (hw : ∀ i, v.get i ≠ 0) (low : k ≤ n)
    (formula : factors v f = factors (numbers n) start)
    {ys} (s : System v.get (numbers k) ys) :
    ∀ j ≤ k, f j = hilbert v.get (Ideal.ofList ys) j := by
  have h : Agree 0 k (factors v f) (factors v (hilbert v.get (Ideal.ofList ys))) := by
    rw [formula,(series hw s).2,interchange v,denominator v hw]
    have t := truncate (m := 0) (K := k) (numbers n) start
    rwa [cut low] at t
  have pos : ∀ i ∈ v, 0 < i := by
    intro i hi
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hi
    exact Nat.pos_of_ne_zero (hw j)
  exact fun j hj => Int.modEq_zero_iff.mp (cancel_all pos h j hj)

theorem at_zero {l : List ℕ} (pos : ∀ i ∈ l, 0 < i) (f : Seq) :
    factors l f 0 = f 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons i l ih =>
    rw [factors,ih (fun j m => pos j (List.mem_cons_of_mem _ m)),diff,
      ite_eq_right (not_le.mpr (pos i List.mem_cons_self)),sub_zero]

theorem first {a : Shape} (shape : a.Pairwise (· ≥ ·)) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
      distribution (diagram a) (shift a) = 1 := by
  obtain ⟨before,eq⟩ := normalized (decreasing shape)
  rw [original shape]
  have h := congrFun eq 0
  rw [at_zero (hooks_pos a),at_zero (numbers_pos a.sum)] at h
  exact ⟨before,by simpa [shifted,start] using h⟩

end HookAudit.Forms
