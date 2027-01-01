import HookPathBoard
import HookPathSize
import HookPathCuts

/-!
# Profiles of a partition and its transpose

Obtain the disjoint-path conclusion directly from the two suffix
sizes, without hypotheses on the choice of paths.
-/

namespace HookAudit.Gaps
open Finset Sporadic Formula Cells

variable {t : Shape} {G : Finset ℕ} {a w p q : ℕ}

def excess (t : Shape) (a w : ℕ) (i : ℕ) := width t (a-i) - (w+1)

theorem width_sum (t : Shape) (a : ℕ) :
    (∑ i ∈ range a, width t i) + (t.drop a).sum = t.sum := by
  induction t generalizing a with
  | nil => simp [width]
  | cons b t ih =>
    cases a with
    | zero => simp
    | succ a =>
      rw [sum_range_succ',List.drop_succ_cons,List.sum_cons]
      have h (i : ℕ) : width (b::t) (i+1) = width t i := by simp [width]
      simp only [h,show width (b::t) 0 = b from rfl]
      have := ih a
      omega

theorem excess_mass (shape : t.Pairwise (· ≥ ·))
    (cell : w < width t a) (cap : ((transpose t).drop (w+1)).sum ≤ q) :
    Profile (a+1) q (excess t a w) := by
  constructor
  · intro i hi j hj lt
    exact Nat.sub_le_sub_right (decreasing shape (show a-j ≤ a-i by omega)) _
  let b := (transpose t).drop (w+1)
  have ord : b.Pairwise (· ≥ ·) := (order shape).drop
  have good : ∀ x ∈ b, 0 < x := fun x h => flip_pos shape _ (List.mem_of_mem_drop h)
  have eq (i : ℕ) (hi : i < a+1) : width (transpose b) i = width t i - (w+1) := by
    rw [other ord]
    have h : w+1 ≤ height (transpose t) i := by
      rw [back shape]
      exact Nat.succ_le_of_lt (cell.trans_le (decreasing shape (by omega)))
    rcases h.eq_or_lt with he|he
    · have no : ¬ 0 < height b i := by
        rw [cell_iff ord]
        unfold b
        rw [width_after,← cell_iff (order shape),he]
        omega
      rw [← back shape,← he]
      omega
    have e := height_after (order shape) (w+1) i he
    rw [back shape] at e
    unfold b
    omega
  have total := width_sum (transpose b) (a+1)
  rw [transpose_size ord good] at total
  have hit : (∑ i ∈ range (a+1), excess t a w i) =
      ∑ i ∈ range (a+1), width (transpose b) i := by
    have rev := sum_range_reflect (fun i => width t i - (w+1)) (a+1)
    rw [Nat.add_sub_cancel] at rev
    exact rev.trans (sum_congr rfl fun i hi => (eq i (mem_range.mp hi)).symm)
  rw [hit]
  change b.sum ≤ q at cap
  omega

theorem cell_size (A : Profile (a+1) q (excess t a w))
    (tail : (t.drop (a+1)).sum ≤ q) :
    t.sum ≤ (a+1)*(w+1)+2*q := by
  have b := A.sum_le
  have rev := sum_range_reflect (fun i => width t i - (w+1)) (a+1)
  rw [Nat.add_sub_cancel] at rev
  unfold excess at b
  rw [rev] at b
  have h : (∑ i ∈ range (a+1), width t i) ≤
      ∑ i ∈ range (a+1), ((w+1) + (width t i-(w+1))) := by
    apply sum_le_sum
    intro i _
    omega
  rw [sum_add_distrib,sum_const,card_range,smul_eq_mul] at h
  have := width_sum t (a+1)
  omega

theorem transpose_back (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x) :
    transpose (transpose t) = t := by
  apply List.ext_getElem?
  intro i
  have b : width (transpose (transpose t)) i = width t i := by
    rw [other (order shape),back shape]
  have l : (transpose (transpose t)).length = t.length := by
    rw [across,other shape,first_col pos]
  by_cases h : i < t.length
  · simpa [width,l,h] using b
  simp [List.getElem?_eq_none (not_lt.mp h),List.getElem?_eq_none
    (show (transpose (transpose t)).length ≤ i by omega)]

theorem paths_between (shape : t.Pairwise (· ≥ ·)) (pos : ∀ x ∈ t, 0 < x)
    (sem : Closed G) (mem : q+1 ∈ G) (bound : ∀ j ∈ G, j ≤ q+1)
    (size : 501 ≤ t.sum) (seven : 7*(q+1) ≤ t.sum)
    (row : q+1 ≤ (t.drop a).sum) (col : q+1 ≤ ((transpose t).drop w).sum)
    (below : (t.drop (a+1)).sum ≤ q) (right : ((transpose t).drop (w+1)).sum ≤ q)
    (orient : a ≤ w) (short : w+1 ≤ q) :
    2*G.card ≤ tally G t := by
  by_cases cell : w < width t a
  · have A := excess_mass shape cell right
    have B : Profile (w+1) q (excess (transpose t) w a) := by
      have otherCell : a < width (transpose t) w := by rwa [other shape,cell_iff shape]
      have tw := transpose_back shape pos
      exact excess_mass (order shape) otherCell (by rwa [tw])
    have area := cell_size A below
    have d : Dimensions (a+1) (w+1) q := ⟨by omega,short,by omega,by omega⟩
    obtain ⟨r,s,ar,ws,hr,hs,u,v⟩ := rectangle_sides d A B
    unfold excess at hr hs u v
    rw [other shape] at hr
    rw [other shape,other shape] at u v
    refine two_cuts (r := r) (s := s) (e := width t a - (w+1))
      (f := height t w - (a+1)) (M := len t (a-r,w-s)) shape sem mem bound row col ?_
    intro _
    have h := (cell_iff shape _ _).mpr cell
    have m := decreasing shape (show a-r ≤ a by omega)
    have n := heights_down t (show w-s ≤ w by omega)
    simp only [Nat.sub_zero,len] at *
    exact ⟨by omega,by omega,hr,hs,by omega,by omega,trivial,by omega,by omega⟩
  exact two_cuts (r := 0) (s := 0) (e := 0) (f := 0) (M := 0) shape sem mem
    bound row col (fun h => (cell h).elim)

end HookAudit.Gaps
