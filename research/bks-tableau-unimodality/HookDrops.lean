import HookAdvanceRefined
import HookDropFormula
import HookDropSign

/-! # Every coefficient decrease through degree n−2 -/

namespace HookAudit
open Cells Sporadic Formula Rows Gaps Drops

variable {a : Shape} {k : ℕ}

/-- The two shapes with two cells outside their longest line,
including transposes, with the parity and degree of the decrease. -/
def drops (a : Shape) (k : ℕ) : Prop :=
  (a.sum%2 = 0 ∧ k = a.sum-3 ∧ a.sum = width a 0+a.length ∧
    (width a 0 = 2 ∨ a.length = 2)) ∨
  (a.sum%2 = 1 ∧ k = a.sum-2 ∧ a.sum+1 = width a 0+a.length ∧
    (width a 0 = 3 ∨ a.length = 3))

private theorem hook_case (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (h : a.sum+1 = width a 0+a.length ∧ 3 ≤ width a 0 ∧ 3 ≤ a.length)
    (lo : a.sum-3 ≤ k) (hi : k ≤ a.sum-2) :
    Sign (diff 1 (shifted a (shift a)) k) (drops a k) := by
  let u := max (width a 0-1) (a.length-1)
  let v := min (width a 0-1) (a.length-1)
  have p : (hooks a).Perm (hookList u v) := by
    have t := hook_list shape pos (by omega) (by omega) h.1
    unfold u v
    rcases le_total (width a 0-1) (a.length-1) with l|l
    · rw [max_eq_right l,min_eq_left l]
      exact t.trans (hook_swap _ _)
    rw [max_eq_left l,min_eq_right l]
    exact t
  have e : a.sum = u+v+1 := by unfold u v; omega
  have q : drops a k ↔ (u+v+1)%2 = 1 ∧ k = u+v-1 ∧ v = 2 := by
    unfold drops u v
    omega
  rw [hook_formula shape (by unfold v; omega) e p,q]
  exact hook_sign (by unfold v; omega) (by unfold u v; omega) (by omega) (by omega)

private theorem pair_case (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (wide : 2 ≤ width a 0) (tall : 2 ≤ a.length) (h : a.sum = width a 0+a.length)
    (lo : a.sum-3 ≤ k) (hi : k ≤ a.sum-2) :
    Sign (diff 1 (shifted a (shift a)) k) (drops a k) := by
  let u := max (width a 0) a.length
  let v := min (width a 0) a.length
  have p : (hooks a).Perm (pairList u v) := by
    have t := pair_list shape pos wide tall h
    unfold u v
    rcases le_total (width a 0) a.length with l|l
    · rw [max_eq_right l,min_eq_left l]
      exact t.trans (pair_swap _ _)
    rw [max_eq_left l,min_eq_right l]
    exact t
  have e : a.sum = u+v := by unfold u v; omega
  have q : drops a k ↔ (u+v)%2 = 0 ∧ k = u+v-3 ∧ v = 2 := by
    unfold drops u v
    omega
  rw [pair_formula shape (by unfold u; omega) (by unfold v; omega) e p,q]
  exact pair_sign (by unfold v; omega) (by unfold u v; omega) (by omega) (by omega)

private theorem classify (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (u : Unequal a) (seven : 7 ≤ a.sum) (l : 1 ≤ k) (hi : k ≤ a.sum-2) :
    Sign (distribution (diagram a) (shift a + k) -
      distribution (diagram a) (shift a + (k-1))) (drops a k) := by
  by_cases lo : a.sum-3 ≤ k
  · have wide : 2 ≤ width a 0 := by obtain ⟨i,h,r⟩ := u; omega
    have tall : 2 ≤ a.length := by
      obtain ⟨i,h,r⟩ := u
      have := ((cell_iff shape i 0).mpr h).trans_le (height_le _ _)
      have : i ≠ 0 := by rintro rfl; exact lt_irrefl _ r
      omega
    have e : distribution (diagram a) (shift a + k) -
        distribution (diagram a) (shift a + (k-1)) = diff 1 (shifted a (shift a)) k := by
      rw [original shape,diff,ite_eq_left l,add_comm (shift a),add_comm (shift a)]
      rfl
    by_cases hook : a.sum+1 = width a 0+a.length ∧ 3 ≤ width a 0 ∧ 3 ≤ a.length
    · rw [e]
      exact hook_case shape pos hook lo hi
    by_cases pair : a.sum = width a 0+a.length
    · rw [e]
      exact pair_case shape pos wide tall pair lo hi
    have cop : coprimeEnds a := by
      refine ⟨fun h => ?_,fun p => (pair p).elim⟩
      rcases (show width a 0-1 = 1 ∨ a.length-1 = 1 by omega) with t|t <;> simp [t]
    have cmp := (early_refined shape pos u seven cop).2.2 k l hi
    exact ⟨fun h => by unfold drops at h; omega,fun _ => sub_nonneg.mpr cmp⟩
  have cmp := (early_sharp shape pos u seven).2.2 k l (by unfold cutoff; split <;> omega)
  exact ⟨fun h => by unfold drops at h; omega,fun _ => sub_nonneg.mpr cmp⟩

theorem early_drops (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (u : Unequal a) (seven : 7 ≤ a.sum) (l : 1 ≤ k) (hi : k ≤ a.sum-2) :
    (distribution (diagram a) (shift a+k) < distribution (diagram a) (shift a+(k-1)) ↔
      drops a k) ∧
    (drops a k → distribution (diagram a) (shift a+k) + 1 =
      distribution (diagram a) (shift a+(k-1))) := by
  obtain ⟨negative,nonneg⟩ := classify shape pos u seven l hi
  refine ⟨⟨fun lt => ?_,fun h => ?_⟩,fun h => ?_⟩
  · by_contra no
    have := nonneg no
    omega
  · have := negative h
    omega
  have := negative h
  omega

end HookAudit
