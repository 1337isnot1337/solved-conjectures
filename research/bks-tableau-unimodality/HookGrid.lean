import HookReflect

/-! # The strict numerical semigroup inequality in either orientation -/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {a : Shape}

private def value (a : Shape) (f : ℕ → ℕ) (i : Fin a.length) (j : ℕ) :=
  if j < width a i.val then f (hook a i j) else 0

private theorem across_sum {m : ℕ} (p : a.Pairwise (· ≥ ·)) (len : m = width a 0)
    (f : ℕ → ℕ) (i : Fin a.length) :
    (∑ j : Fin m, value a f i j.val) = ∑ j ∈ range (width a i.val), f (hook a i j) := by
  rw [Fin.sum_univ_eq_sum_range (value a f i)]
  have sub : range (width a i.val) ⊆ range m :=
    range_mono (len ▸ decreasing p (Nat.zero_le i.val))
  rw [← sum_subset sub (f := value a f i) fun j _ h =>
    ite_eq_right (fun t => h (mem_range.mpr t))]
  apply sum_congr rfl
  intro j hj
  exact ite_eq_left (mem_range.mp hj)

private theorem swap (p : a.Pairwise (· ≥ ·)) (f : ℕ → ℕ)
    (i : Fin a.length) (j : Fin (transpose a).length) :
    value a f i j.val = value (transpose a) f j i.val := by
  by_cases yes : j.val < width a i.val
  · have h : i.val < width (transpose a) j.val := by rwa [other p,cell_iff p]
    have x := arms p i yes
    have y := arms (order p) j h
    rw [back p,other p] at y
    rw [value,value,ite_eq_left yes,ite_eq_left h]
    congr 1
    omega
  have no : ¬ i.val < width (transpose a) j.val := by rwa [other p,cell_iff p]
  rw [value,value,ite_eq_right yes,ite_eq_right no]

theorem reflect_sum (p : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x) (f : ℕ → ℕ) :
    (∑ i : Fin a.length, ∑ j ∈ range (width a i.val), f (hook a i j)) =
      ∑ j : Fin (transpose a).length, ∑ i ∈ range (width (transpose a) j.val),
        f (hook (transpose a) j i) := by
  have otherLen : a.length = width (transpose a) 0 := by rw [other p,first_col pos]
  simp_rw [← across_sum p (across a),← across_sum (order p) otherLen]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => swap p f i j

theorem transpose_size (p : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x) :
    (transpose a).sum = a.sum := by
  simpa [cells_total] using (reflect_sum p pos fun _ => 1).symm

theorem transpose_tally (p : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x) (G : Finset ℕ) :
    tally G (transpose a) = tally G a := by
  rw [row_tally,row_tally]
  simp only [card_filter]
  exact (reflect_sum p pos fun j => if j ∈ G then 1 else 0).symm

/-- Inequality G2 for all nonrectangles, including their transposes. -/
theorem strict (shape : a.Pairwise (· ≥ ·)) (pos : ∀ x ∈ a, 0 < x)
    (u : Unequal a) {G : Finset ℕ} (sem : Closed G) (non : G.Nonempty)
    (seven : 7 ≤ a.sum) (low : ∀ g ∈ G, 2*g ≤ a.sum) : G.card < tally G a := by
  rcases le_total a.length (width a 0) with h|h
  · exact wide shape pos u h sem non seven low
  rw [← transpose_tally shape pos G]
  apply wide (order shape) (flip_pos shape) (flip_shorter shape u pos) _ sem non
  · rwa [transpose_size shape pos]
  · rwa [transpose_size shape pos]
  rwa [across,other shape,first_col pos]

end HookAudit.Gaps
