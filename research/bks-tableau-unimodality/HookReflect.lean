import HookStrict

/-! # Transport along the transpose used for the sporadic shapes -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {a : Shape}

theorem cell_iff (p : a.Pairwise (· ≥ ·)) (i b : ℕ) :
    i < height a b ↔ b < width a i := by
  refine ⟨fun h => at_height p h,?_⟩
  intro e
  have h : i < a.length := by
    by_contra! le
    simp [width,List.getElem?_eq_none le] at e
  let j : Fin a.length := ⟨i,h⟩
  have sub : Iic j ⊆ (univ.filter fun k : Fin a.length => b < width a k.val) := by
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,e.trans_le (decreasing p (show k ≤ j from mem_Iic.mp hk))⟩
  have q := card_le_card sub
  rw [Fin.card_Iic] at q
  exact q

private theorem head (a : Shape) : a.headD 0 = width a 0 := by cases a <;> rfl

theorem across (a : Shape) : (transpose a).length = width a 0 := by
  rw [transpose,List.length_map,List.length_range,head]

theorem other (p : a.Pairwise (· ≥ ·)) (j : ℕ) :
    width (transpose a) j = height a j := by
  by_cases e : j < width a 0
  · have count (u : Shape) : u.countP (fun i => j < i) = height u j := by
      induction u with
      | nil => simp [height]
      | cons x t ih =>
        rw [rise,List.countP_cons,ih]
        simp [Nat.add_comm]
    rw [← count]
    unfold width transpose
    rw [head]
    simp [e]
  have z : height a j = 0 := Nat.eq_zero_of_not_pos fun h => e ((cell_iff p 0 j).mp h)
  rw [z]
  have lt : (transpose a).length ≤ j := by rwa [across,← not_lt]
  simp [width,List.getElem?_eq_none lt]

theorem order (p : a.Pairwise (· ≥ ·)) : (transpose a).Pairwise (· ≥ ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  have d := heights_down a lt.le
  rw [← other p,← other p] at d
  simpa [width,hi,hj] using d

theorem back (p : a.Pairwise (· ≥ ·)) (j : ℕ) :
    height (transpose a) j = width a j := by
  have f (i) : i < height (transpose a) j ↔ i < width a j := by
    rw [cell_iff (order p),other p,cell_iff p]
  exact le_antisymm (le_of_not_gt fun h => (lt_irrefl _ ((f _).mp h)))
    (le_of_not_gt fun h => (lt_irrefl _ ((f _).mpr h)))

theorem flip_pos (p : a.Pairwise (· ≥ ·)) : ∀ x ∈ transpose a, 0 < x := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hx
  have u := (cell_iff p 0 j).mpr (by rwa [across] at hj)
  rw [← other p] at u
  simpa [width,hj] using u

theorem first_col (pos : ∀ x ∈ a, 0 < x) : height a 0 = a.length := by
  induction a with
  | nil => simp [height]
  | cons x t ih =>
    rw [rise,ite_eq_left (pos _ List.mem_cons_self),ih (fun v hv => pos _ (List.mem_cons_of_mem _ hv))]
    simp [add_comm]

theorem flip_shorter (p : a.Pairwise (· ≥ ·)) (u : Unequal a) (pos : ∀ x ∈ a, 0 < x) :
    Unequal (transpose a) := by
  obtain ⟨i,x,y⟩ := u
  have hi := ((cell_iff p i 0).mpr x).trans_le (height_le _ _)
  refine ⟨width a i,?_⟩
  rw [other p,other p,first_col pos,cell_iff p]
  have low : height a (width a i) ≤ i := not_lt.mp fun h =>
    (lt_irrefl _ ((cell_iff p i _).mp h))
  exact ⟨y,low.trans_lt hi⟩

/-- The symmetric form of each individual hook length. -/
theorem arms (p : a.Pairwise (· ≥ ·)) (i : Fin a.length) {b : ℕ} (e : b < width a i.val) :
    hook a i b + (i.val+b+1) = width a i.val + height a b := by
  have h := difference (decreasing p) i e
  have k := card_filter_add_card_filter_not (s := univ) (fun j : Fin a.length => b < width a j.val)
  rw [card_univ,Fintype.card_fin] at k
  simp only [col,pivot,heights,Fin.val_rev] at h
  unfold height
  omega

end HookAudit.Gaps
