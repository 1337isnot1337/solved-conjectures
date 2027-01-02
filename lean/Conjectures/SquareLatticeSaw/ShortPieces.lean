import Conjectures.SquareLatticeSaw.Upper

/-!
# Section 3: the short-piece exit bound `A_t`

At a fixed entry vertex on a face of its cell, the pieces of fewer than `t` edges, together
with their exit step, have total weight at most `A_t = (2d)^2 (2t+1)^{2d}`.
-/

namespace SquareLatticeSaw

open Finset

variable {d : ℕ}

/-- `A_t = (2d)^2 (2t+1)^{2d}`. -/
noncomputable def Aconst (d t : ℕ) : ℝ := (2 * d : ℝ) ^ 2 * ((2 * t + 1 : ℕ) : ℝ) ^ (2 * d)

theorem Aconst_pos (hd : 1 ≤ d) (t : ℕ) : 0 < Aconst d t := by
  unfold Aconst
  have : (0 : ℝ) < d := by exact_mod_cast hd
  positivity

/-- Short pieces: `∑_{α, e cut, |α| < t} z_w^{|α|+1} ≤ A_t` at an entry vertex. -/
theorem short_exit_le {o : Pt d} {w : ℕ} (hd : 1 ≤ d) (hw : 1 ≤ w) {x : Pt d}
    (hx : OnFace (corner o w x) w x) (t : ℕ) :
    ∑ p ∈ (cellSaws o w x).filter (fun α => len α < t) ×ˢ (univ : Finset (Fin d × Bool)),
      (if Cut o w (p.1.getLastD x) (nextEntry x p) then zw d w ^ (len p.1 + 1) else 0) ≤
      Aconst d t := by
  classical
  have hz := zw_pos d w
  have hzZ : zw d w * bw d w = 1 := by simp only [bw]; exact mul_inv_cancel₀ hz.ne'
  set T := ((2 * t + 1 : ℕ) : ℝ)
  refine (exit_sum_le hw hz.le _ (filter_subset _ _) (box (x - fun _ => (t : ℤ)) (2 * t + 1))
    ?_ (by positivity) (M := T ^ d * bw d w ^ 2) ?_).trans ?_
  · intro α hα
    obtain ⟨hα1, hlt⟩ := mem_filter.mp hα
    exact mem_box_ball (mem_sawsIn.mp hα1).1 hlt _ (getLastD_mem_of_mem_cellSaws hα1).2
  · intro q hq
    refine le_trans (W_mono hz.le ?_) (cell_bound_short hx hq t)
    intro α hα
    obtain ⟨hα1, hα2⟩ := mem_filter.mp hα
    refine mem_filter.mpr ⟨filter_last_subset_pq (filter_subset _ _) hα, (mem_filter.mp hα1).2⟩
  · rw [card_box]
    have hZ := bw_le_two_d hd hw
    have : ((2 * t + 1 : ℕ) : ℝ) ^ d * (T ^ d * bw d w ^ 2 * (2 * d * zw d w)) =
        2 * d * T ^ (2 * d) * bw d w := by
      rw [show 2 * d = d + d by ring, pow_add]
      have : bw d w ^ 2 * zw d w = bw d w := by
        rw [sq, mul_assoc, mul_comm (bw d w) (zw d w), hzZ, mul_one]
      simp only [T]
      linear_combination (2 * d * ((2 * t + 1 : ℕ) : ℝ) ^ d * ((2 * t + 1 : ℕ) : ℝ) ^ d) * this
    push_cast at this ⊢
    rw [this]
    unfold Aconst
    have h0 : (0 : ℝ) ≤ 2 * d * T ^ (2 * d) := by positivity
    have hT : T ^ (2 * d) = ((2 : ℝ) * t + 1) ^ (2 * d) := by simp only [T]; push_cast; ring
    calc 2 * d * T ^ (2 * d) * bw d w ≤ 2 * d * T ^ (2 * d) * (2 * d) :=
          mul_le_mul_of_nonneg_left hZ h0
      _ = (2 * d : ℝ) ^ 2 * ((2 : ℝ) * t + 1) ^ (2 * d) := by rw [hT]; ring
      _ = _ := by push_cast; ring

end SquareLatticeSaw
