import Conjectures.SumCurveSequence

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def spill (w : ℕ → ℝ) (s : ℕ) := Rohrbach.square w s - 2 * capped w s

def collisions (A : Finset ℤ) :=
  (A.card:ℝ)^2 + A.card - 2*(sums A).card

theorem Profile.spill (h : Profile n w) : Profile (2*n) (SumCurve.spill w) := by
  constructor
  · intro i
    rw [SumCurve.spill,capped]
    linarith [min_le_right (1:ℝ) (Rohrbach.square w i / 2)]
  intro i hi
  rw [SumCurve.spill,capped,h.last (by omega)]
  norm_num

theorem Inside.leftover (ha : Inside n A) :
    total (2*n) (spill (marks A)) ≤ collisions A := by
  rw [total]
  simp only [spill,sum_sub_distrib,← mul_sum]
  rw [← total,ha.marks_profile.total_square,ha.total_marks,← SumCurve.score,collisions]
  linarith only [ha.score]

theorem Inside.collision_pos (ha : Inside n A) : 0 ≤ collisions A :=
  le_trans (sum_nonneg fun _ _ => ha.marks_profile.spill.pos _) ha.leftover

theorem Profile.window_le (h : Profile n w) (m s : ℕ) :
    Rohrbach.window m w s ≤ total n w := by
  have hl : Rohrbach.window m w s ≤ Rohrbach.window (s+1) w s := by
    unfold Rohrbach.window
    rcases le_total m (s+1) with hm | hm
    · exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
        (fun i _ _ => translate_pos h.pos i s)
    exact (sum_subset (range_mono hm) (by
      intro i _ hi
      rw [mem_range] at hi
      exact translate_zero w (by omega))).ge
  rw [window_formula w le_rfl] at hl
  have hh : (∑ t ∈ range (s+1), w (s-t)) = total (s+1) w := by
    simpa [total] using sum_range_reflect w (s+1)
  rw [hh] at hl
  rcases le_total (s+1) n with h₁ | h₁
  · exact hl.trans (total_mono h.pos h₁)
  exact hl.trans_eq (h.total_eq h₁)

end
end SumCurve
