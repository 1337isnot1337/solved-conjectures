import HookPathLong

/-!
# Two copies of a small gap set

Let t be a nonrectangular partition of n ≥ 501 with m cells off a
longest line. If every element of a gap set G is at most min(m,n/7),
at least 2|G| cells have hook length in G, with a possible loss of
one cell when debt t belongs to G. This counts cells in total.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {t : Shape} {G : Finset ℕ} {p q a w : ℕ}

def offLine (t : Shape) := t.sum - max t.length (width t 0)

private theorem oriented (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (unequal : Unequal t) (sem : Closed G) (mem : q+1 ∈ G)
    (bound : ∀ j ∈ G, j ≤ q+1) (size : 501 ≤ t.sum) (seven : 7*(q+1) ≤ t.sum)
    (first : 1 ≤ a) (row : q+1 ≤ (t.drop a).sum) (below : (t.drop (a+1)).sum < q+1)
    (col : q+1 ≤ ((transpose t).drop w).sum) (right : ((transpose t).drop (w+1)).sum < q+1)
    (orient : a ≤ w) :
    2*G.card ≤ tally G t + (if debt t ∈ G then 1 else 0) := by
  by_cases short : w+1 ≤ q
  · exact (paths_between shape pos sem mem bound size seven row col
      (by omega) (by omega) orient short).trans (Nat.le_add_right _ _)
  by_cases cell : w < width t a
  · have A := excess_mass shape cell (show ((transpose t).drop (w+1)).sum ≤ q by omega)
    have area := cell_size A (show (t.drop (a+1)).sum ≤ q by omega)
    have more := Nat.mul_le_mul_left (a+1) (show w+1 ≤ width t a by omega)
    exact long_cut shape pos unequal sem mem bound size seven first (by omega) (by omega)
      (by omega) below
  have h := two_cuts (r := 0) (s := 0) (e := 0) (f := 0) (M := 0) shape sem mem
    bound row col (fun h => (cell h).elim)
  exact h.trans (Nat.le_add_right _ _)

/-- The two-copy hook count, including both orientations of a two-line shape. -/
theorem two_copies (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (unequal : Unequal t) (size : 501 ≤ t.sum) (off : p ≤ offLine t)
    (seven : 7*p ≤ t.sum) (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p) :
    2*G.card ≤ tally G t + (if debt t ∈ G then 1 else 0) := by
  rcases G.eq_empty_or_nonempty with rfl|ne
  · simp
  obtain ⟨q,mem,top⟩ : ∃ q, q+1 ∈ G ∧ ∀ j ∈ G, j ≤ q+1 := by
    have m := max'_mem G ne
    obtain ⟨q,eq⟩ := Nat.exists_eq_succ_of_ne_zero (show G.max' ne ≠ 0 by
      intro z
      exact sem.zero (z ▸ m))
    exact ⟨q,by rw [eq] at m; exact m,fun j h => (le_max' G j h).trans_eq eq⟩
  have u := bound _ mem
  have l := width_sum t 1
  have r := width_sum (transpose t) 1
  rw [transpose_size shape pos] at r
  simp only [sum_range_one,other shape,first_col pos] at l r
  unfold offLine at off
  obtain ⟨a,fa,ma,ba⟩ := cut_exists (show 1 ≤ q+1 by omega)
    (show q+1 ≤ (t.drop 1).sum by omega)
  obtain ⟨w,fw,mw,bw⟩ := cut_exists (show 1 ≤ q+1 by omega)
    (show q+1 ≤ ((transpose t).drop 1).sum by omega)
  rcases le_total a w with h|h
  · exact oriented shape pos unequal sem mem top size (by omega) fa ma ba mw bw h
  have flip := transpose_back shape pos
  rw [← transpose_tally shape pos G,← debt_transpose shape pos]
  exact oriented (order shape) (flip_pos shape) (flip_shorter shape unequal pos) sem
    mem top (by rwa [transpose_size shape pos]) (by rw [transpose_size shape pos]; omega)
    fw mw bw (a := w) (w := a) (by rwa [flip]) (by rwa [flip]) h

end HookAudit.Gaps
