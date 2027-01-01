import HookPathRows
import HookPathProfiles

/-!
# The last three or four rows reaching the cut

Column heights of the tail pay for any omitted lengths. Three rows
suffice for large gaps by using the same cutoff in every row.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {t : Shape} {G : Finset ℕ} {p b c d e : ℕ}

theorem four_long_rows (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (sem : Closed G) (mem : p ∈ G) (bound : ∀ j ∈ G, j ≤ p)
    (size : t.sum < p) (high : 11 ≤ p)
    (hb : p ≤ b) (hc : p ≤ c) (hd : p ≤ d) (he : p ≤ e) :
    2*G.card ≤ tally G (e::d::c::b::t) := by
  have x := row_column [] t sem bound hb
  have y := row_column [b] t sem bound hc
  have z := row_column [c,b] t sem bound hd
  have w := row_column [d,c,b] t sem bound he
  norm_num [List.length_nil,List.length_cons,List.nil_append,List.cons_append] at x y z w
  have h := width_sum (transpose t) 4
  rw [transpose_size shape pos] at h
  simp only [sum_range_succ,sum_range_zero,zero_add,other shape] at h
  have l := many_gaps sem mem
  have m := suffix_density shape sem mem size.le
  rw [suffix,suffix,suffix,suffix]
  omega

private theorem row_bound (a : Shape) (sem : Closed G) (bound : ∀ j ∈ G, j ≤ p)
    (size : t.sum < p) (high : 63 ≤ p) (hb : p ≤ b) :
    G.card ≤ (first G b (a ++ t)).card + a.length+p/7 := by
  apply row_count sem bound hb
  refine (heights_down t (show p/7 ≤ b-p+a.length+p/7 by omega)).trans ?_
  by_contra! no
  have h := Nat.mul_le_mul (show 7 ≤ p/7+1 by omega) (show p/7+1 ≤ height t (p/7) by omega)
  have k := h.trans (height_mass t _)
  omega

theorem three_long_rows (sem : Closed G) (mem : p ∈ G) (bound : ∀ j ∈ G, j ≤ p)
    (size : t.sum < p) (high : 63 ≤ p)
    (hb : p ≤ b) (hc : p ≤ c) (hd : p ≤ d) :
    2*G.card ≤ tally G (d::c::b::t) := by
  have x := row_bound [] sem bound size high hb
  have y := row_bound [b] sem bound size high hc
  have z := row_bound [c,b] sem bound size high hd
  simp only [List.length_nil,List.length_cons,List.nil_append,List.cons_append] at x y z
  have l := many_gaps sem mem
  rw [suffix,suffix,suffix]
  omega

theorem two_long_rows (shape : t.Pairwise (· ≥ ·)) (sem : Closed G)
    (mem : p ∈ G) (bound : ∀ j ∈ G, j ≤ p)
    (size : t.sum < p) (non : 0 < t.sum) (hb : 2*p ≤ b) (hc : 2*p ≤ c) :
    2*G.card ≤ tally G (c::b::t) := by
  have cap (i : ℕ) (hi : p ≤ i) : height t i ≤ 0 := by
    rw [height_zero _ _ ?_]
    intro j hj
    have h : j ≤ t.sum := List.single_le_sum (fun _ _ => Nat.zero_le _) j hj
    omega
  have x := row_count (a := []) sem bound (show p ≤ b by omega)
    (u := 0) (cap _ (by omega))
  have y := row_count (a := [b]) sem bound (show p ≤ c by omega)
    (u := 0) (cap _ (by omega))
  simp only [List.length_nil,List.length_cons,List.nil_append,List.cons_append] at x y
  have l := suffix_density shape sem mem size.le
  rw [suffix,suffix]
  omega

end HookAudit.Gaps
