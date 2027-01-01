import HookPathBottom
import HookPathSlab
import HookPathLine

/-! # A cut with a long row -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {a b c d p : ℕ} {G : Finset ℕ} {t : Shape}

theorem paid (shape : t.Pairwise (· ≥ ·)) (unequal : Unequal t)
    (size : 501 ≤ t.sum) (sem : Closed G) (mem : p ∈ G)
    (bound : ∀ j ∈ G, j ≤ p) (pb : p ≤ b)
    (eq : t.drop a = [c,b]) :
    2*G.card ≤ tally G t + (if debt t ∈ G then 1 else 0) := by
  have e : t = (t.take a) ++ [c,b] := by rw [← eq,List.take_append_drop]
  rw [e] at shape unequal size ⊢
  cases h : t.take a with
  | nil =>
    rw [h,List.nil_append] at shape size
    rw [List.nil_append]
    have bc : b ≤ c := (List.pairwise_cons.mp shape).1 _ List.mem_cons_self
    simp only [List.sum_cons,List.sum_nil,add_zero] at size
    rw [debt_two (by omega : 3 ≤ c)]
    exact bottom_bound sem bound pb bc
  | cons x u =>
    rw [h] at shape unequal
    exact (bottom_three shape unequal sem mem bound pb).trans (Nat.le_add_right _ _)

private theorem cap_long (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (unequal : Unequal t) (sem : Closed G) (mem : p ∈ G)
    (bound : ∀ j ∈ G, j ≤ p) (size : 501 ≤ t.sum)
    (hi : a+1 < t.length) (wide : 2*p ≤ width t (a+1))
    (tail : (t.drop (a+2)).sum < p) :
    2*G.card ≤ tally G t + (if debt t ∈ G then 1 else 0) := by
  have bc := decreasing shape (show a ≤ a+1 by omega)
  have eq : t.drop a = width t a :: width t (a+1) :: t.drop (a+2) := by
    rw [drop_cons (show a < t.length by omega),drop_cons hi]
  by_cases h : 0 < (t.drop (a+2)).sum
  · have u := two_long_rows shape.drop sem mem bound tail h wide (wide.trans bc)
    rw [← eq] at u
    exact (u.trans (drop_le _ _ _)).trans (Nat.le_add_right _ _)
  have nil : t.drop (a+2) = [] := by
    cases e : t.drop (a+2) with
    | nil => rfl
    | cons x l =>
      rw [e,List.sum_cons] at h
      have m : x ∈ t.drop (a+2) := by rw [e]; exact List.mem_cons_self
      have := pos _ (List.mem_of_mem_drop m)
      omega
  rw [nil] at eq
  exact paid shape unequal size sem mem bound (by omega) eq

private theorem medium_cut (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (sem : Closed G) (mem : p ∈ G) (bound : ∀ j ∈ G, j ≤ p)
    (hi : a < t.length) (wide : p ≤ width t a) (tail : (t.drop (a+1)).sum < p)
    (big : 11 ≤ p) (three : 2 ≤ a) (short : a = 2 → 63 ≤ p) :
    2*G.card ≤ tally G t := by
  by_cases eq : a = 2
  · have high := short eq
    subst a
    have q := drop_le t G 0
    rw [drop_cons (by omega : 0 < t.length),drop_cons (by omega : 1 < t.length),
      drop_cons hi] at q
    exact (three_long_rows sem mem bound tail high wide
      (wide.trans (decreasing shape (by decide))) (wide.trans (decreasing shape (by decide)))).trans q
  obtain ⟨k,e⟩ : ∃ k, a = k+3 := ⟨a-3,by omega⟩
  subst a
  have q := drop_le t G k
  rw [drop_cons (by omega : k < t.length),drop_cons (by omega : k+1 < t.length),
      drop_cons (by omega : k+2 < t.length),drop_cons hi] at q
  refine le_trans ?_ q
  exact four_long_rows shape.drop (fun x h => pos x (List.mem_of_mem_drop h))
    sem mem bound tail big wide (wide.trans (decreasing shape (by omega)))
      (wide.trans (decreasing shape (by omega))) (wide.trans (decreasing shape (by omega)))

theorem long_cut (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (unequal : Unequal t) (sem : Closed G) (mem : p ∈ G)
    (bound : ∀ j ∈ G, j ≤ p) (size : 501 ≤ t.sum) (seven : 7*p ≤ t.sum)
    (first : 1 ≤ a) (wide : p ≤ width t a) (orient : a < width t a)
    (area : t.sum ≤ (a+1)*width t a + 2*(p-1)) (tail : (t.drop (a+1)).sum < p) :
    2*G.card ≤ tally G t + (if debt t ∈ G then 1 else 0) := by
  have hi : a < t.length := by
    by_contra! no
    simp [width,List.getElem?_eq_none no] at orient
  by_cases huge : 2*p ≤ width t a
  · obtain ⟨b,e⟩ : ∃ b, a = b+1 := ⟨a-1,by omega⟩
    subst a
    exact cap_long shape pos unequal sem mem bound size hi huge tail
  have big : 11 ≤ p := by
    by_contra! no
    have := Nat.mul_le_mul (show a+1 ≤ 20 by omega) (show width t a ≤ 20 by omega)
    omega
  have three : 2 ≤ a := by
    by_contra! no
    have := Nat.mul_le_mul_right (width t a) (show a+1 ≤ 2 by omega)
    omega
  have short (h : a = 2) : 63 ≤ p := by
    have := Nat.mul_le_mul_right (width t a) (show a+1 ≤ 3 by omega)
    omega
  exact (medium_cut shape pos sem mem bound hi wide tail big three short).trans
    (Nat.le_add_right _ _)

end HookAudit.Gaps
