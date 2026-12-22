import Conjectures.ErdosFaudreeOrdmanFiveGroups
import Conjectures.ErdosFaudreeOrdmanSlack

/-! Reduction of the five-label case to a local projection inequality.
Each selected group pays its share of the requested cost, and each
ordered pair is covered by the product of the two resulting budgets. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing Allocation
open scoped Classical
noncomputable section

variable {Y : Face → Face → ℝ} {x : Face → ℝ} {u : Fin 5 → ℝ} {i j : Face}

def bill (Y : Face → Face → ℝ) (i j : Face) :=
  (kind i.card j.card).cost (Y i j) (penalty Y i) (penalty Y j)

def piece (Y : Face → Face → ℝ) (i j : Face) :=
  if requested Y i j then room j * bill Y i j else 0

def spare (Y : Face → Face → ℝ) (i j : Face) := room j * penalty Y j - piece Y i j

def share (Y : Face → Face → ℝ) (i j : Face) :=
  (∑ c, if j ∈ cluster i c then portion i c else 0) * piece Y i j

def Local (Y : Face → Face → ℝ) (u : Fin 5 → ℝ) : Prop :=
  ∀ i c, 0 < portion i c → Projection (remaining (vector u) Y) (cluster i c) (piece Y i)

theorem piece_bounds (h : Dual (masks 5) Y) (i j : Face) :
    0 ≤ piece Y i j ∧ piece Y i j ≤ room j * penalty Y j := by
  unfold piece bill
  split
  · next hr =>
      obtain ⟨hl,hu⟩ := (kind i.card j.card).on_pair h hr.2.1
      exact ⟨mul_nonneg (room_nn _) hl,mul_le_mul_of_nonneg_left hu (room_nn _)⟩
  exact ⟨le_rfl,mul_nonneg (room_nn _) (penalty_nn _ _)⟩

theorem diagonal (a : Entries Y x u) (j : Face) :
    room j * penalty Y j ≤ remaining (vector u) Y j j := by
  have le : room j ≤ 1 - gram (vector u) j j := by linarith only [a.diag j]
  exact mul_le_mul le (penalty_raw Y j) (penalty_nn _ _) ((room_nn _).trans le)

theorem share_budget (h : Dual (masks 5) Y) (a : Entries Y x u) (b : Local Y u)
    (i : Face) : Budget (remaining (vector u) Y) (share Y i) := by
  convert (a.coordinates.cost h).mix (cluster i) (portion i) (portion_nn _) (portion_sum _)
    (fun j => (piece_bounds h i j).1)
    (fun j => (piece_bounds h i j).2.trans (diagonal a j)) (b i) using 1
  funext j
  unfold share
  congr 1
  exact sum_congr rfl fun c _ => by split_ifs <;> rfl

theorem share_product (h : Dual (masks 5) Y) (a : Entries Y x u)
    (hn : 0 < need x Y u i j) : need x Y u i j ^ 2 ≤ share Y i j * share Y j i := by
  obtain ⟨hr,hu⟩ := need_bound a h hn
  have hs := requested_sym h hr
  have eq := (kind i.card j.card).cost_mul hr.2.1
    (penalty_pos h hr.2.1) (penalty_pos h hs.2.1)
  rw [share,share,inclusion hr.1,inclusion hs.1,piece,piece,ite_eq_left hr,ite_eq_left hs]
  unfold bill
  rw [kind_swap j.card i.card,h.sym j i]
  refine hu.trans_eq ?_
  rw [demand,← eq]
  ring

private theorem slope_identity (p : ℝ) :
    slope (max 0 p) - max 0 (-p) = p + max 0 (p - 5858/10000) := by
  rcases le_total p 0 with he|he
  · rw [max_eq_left he,slope_zero,max_eq_right (neg_nonneg.mpr he),max_eq_left (by linarith)]
    ring
  rw [max_eq_right he,max_eq_left (neg_nonpos.mpr he),slope,sub_zero,add_max]
  congr 1 <;> ring

theorem local_bound (h : Dual (masks 5) Y) (s : Stationary Y x) (a : Entries Y x u)
    (b : Local Y u) : bilinear x Y x ≤ 5/28 := by
  let v := vector u
  let T (i j : Face) := Y i j + max 0 (Y i j - 5858/10000)
  have total : bilinear x (fun i j => T i j * gram v i j) x ≤ 0 := by
    rw [← gram_sum]
    refine sum_nonpos fun k _ => h.slope_two (fun i => mul_nonneg (s.nn i) (a.coordinates.nn i k)) ?_
    intro i j hi hj
    exact a.coordinates.clique i j k
      (pos_of_mul_pos_right hi (s.nn i)) (pos_of_mul_pos_right hj (s.nn j))
  have paid := (a.coordinates.cost h).aggregate s.nn (share_budget h a b)
    (fun _ _ => share_product h a)
  have cap := h.capped_homogeneous s.nn
  rw [s.one] at cap
  have eq : bilinear x Y x - 5/14 * bilinear x (cut Y) x =
      bilinear x (fun i j => T i j * gram v i j) x + bilinear x (need x Y u) x -
      bilinear x (remaining (vector u) Y) x := by
    simp only [bilinear,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases (s.nn i).eq_or_lt with hi|hi
    · simp [← hi]
    rcases (s.nn j).eq_or_lt with hj|hj
    · simp [← hj]
    rw [need,ite_eq_left ⟨hi,hj⟩]
    unfold T v remaining negative charge target cut
    rw [← slope_identity]
    have e : max 0 (Y i j) - max 0 (-Y i j) = Y i j := by
      rcases le_total (Y i j) 0 with he|he
      · rw [max_eq_left he,max_eq_right (neg_nonneg.mpr he)]
        ring
      rw [max_eq_right he,max_eq_left (neg_nonpos.mpr he),sub_zero]
    linear_combination -(x i*x j)*e
  linarith only [eq,paid,total,cap]

theorem reduce (h : Dual (masks 5) Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (loc : ∀ y u, Entries Y y u → Local Y u) : bilinear x Y x / 2 ≤ 5/56 := by
  obtain ⟨y,s,he⟩ := h.stationary hx sx
  by_contra! hh
  have gt : 5/28 < bilinear y Y y := by linarith only [hh,he]
  obtain ⟨w,a⟩ := stationary_entries h s gt
  exact gt.not_ge (local_bound h s a (loc _ _ a))

end
end ErdosFaudreeOrdmanRectangle.Five
