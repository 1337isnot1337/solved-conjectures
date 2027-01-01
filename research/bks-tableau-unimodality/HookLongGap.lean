import HookQuadratic

/-!
# The regular-sequence transfer with a long first line

Cancel the initial hook lengths of the first row and apply the
one-copy inequality to the tail. This leaves 2m consecutive
numerator degrees and the denominator degrees 2 through m.
-/

namespace HookAudit.Long
open Finset Forms Formula Gaps Cells Sporadic Rows

variable {a : Shape} {p m k : ℕ} {G : Finset ℕ}

private theorem number_hits (G : Finset ℕ) (m : ℕ) :
    hits G (numbers m) ≤ (before G m).card := by
  have e : hits G (numbers m) = hits (before G m) (numbers m) := by
    unfold hits
    congr 1
    apply List.filter_congr
    intro i hi
    simp [before,(number_mem.mp hi).2]
  rw [e]
  exact number_set _ _

private theorem long_row (shape : a.Pairwise (· ≥ ·)) (eq : a.sum = p+2*m)
    (wide : width a 0 = p+m) (size : 1 ≤ m)
    (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p) :
    hits G (numbers p ++ 1 :: second m 0) ≤ tally G a := by
  cases a with
  | nil => simp at eq; omega
  | cons L t =>
    change L = p+m at wide
    rw [List.sum_cons] at eq
    have s : t.sum = m := by omega
    have h : height t (L-p+0+0) ≤ 0 := by
      rw [height_zero _ _ ?_]
      intro j hj
      have : j ≤ t.sum := List.single_le_sum
        (fun _ _ => Nat.zero_le _) j hj
      omega
    have x := top_count sem bound (by omega : p ≤ L) (i := 0) (u := 0) h
    have y := lower (List.pairwise_cons.mp shape).2 sem
    rw [s] at y
    have z := number_set G p
    have b := number_hits G m
    have one : 1 ∈ numbers m := number_mem.mpr ⟨le_rfl,size⟩
    have no : 0 ∉ numbers m := by simp [number_mem]
    have d : hits G (1::second m 0) = hits G (numbers m) := by
      rw [second,List.erase_of_not_mem no]
      exact ((List.perm_cons_erase one).filter _).length_eq.symm
    rw [hits_append,d,suffix]
    omega

theorem long_gap (shape : a.Pairwise (· ≥ ·)) (pos : ∀ j ∈ a, 0 < j)
    (eq : a.sum = p+2*m) (off : offLine a = m) (size : 1 ≤ m)
    (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p) :
    hits G (numbers p ++ 1 :: second m 0) ≤ tally G a := by
  unfold offLine at off
  rcases le_total a.length (width a 0) with h|h
  · exact long_row shape eq (by omega) size sem bound
  rw [← transpose_tally shape pos G]
  refine long_row (order shape) (by rwa [transpose_size shape pos]) ?_ size sem bound
  rw [other shape,first_col pos]
  omega

theorem long_transfer (shape : a.Pairwise (· ≥ ·)) (pos : ∀ j ∈ a, 0 < j)
    (eq : a.sum = p+2*m) (off : offLine a = m) (size : 1 ≤ m) (le : m ≤ p)
    {A : Seq}
    (product : factors (second m 0) A = factors ((numbers a.sum).drop p) HookAudit.start)
    (sign : ∀ j ≤ k, 0 ≤ A j) :
    ∀ j, 1 ≤ j → j ≤ k →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  refine transfer shape (p := p) (number_split (by omega : p ≤ a.sum)) ?_
    (fun _ => long_gap shape pos eq off size) product sign
  intro j hj
  rcases List.mem_append.mp hj with h|h
  · exact (number_mem.mp h).2
  rcases List.mem_cons.mp h with rfl|m
  · omega
  exact (number_mem.mp (List.erase_subset (List.erase_subset m))).2.trans le

end HookAudit.Long
