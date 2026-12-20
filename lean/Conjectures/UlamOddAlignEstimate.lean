import Conjectures.UlamOddAlignMean

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem total_nn (A R : System (Fin n)) (U : Finset (Fin n)) : 0 ≤ total A R U :=
  sum_nonneg fun _ _ => prob_nonneg _

theorem total_base [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A) :
    t^d*E ≤ N^7 * (n:ℝ)^d * total A R U := by
  have p := s.pos
  have pE := r.pos s
  have m := total_nn A R U
  calc
    _ ≤ N^6*A.card*E := mul_le_mul_of_nonneg_right a.low pE.le
    _ ≤ N^6 * (4*(n:ℝ)^d*total A R U) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mean_lower r a) (by positivity)
    _ = (4*N^6)*(n:ℝ)^d*total A R U := by ring
    _ ≤ _ := by gcongr; linarith only [s.room (i:=6) (j:=7) (by decide),pow_pos p 6]

theorem total_large [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A) :
    (n:ℝ) ≤ N^11 * total A R U := by
  have p := s.pos
  have pn := s.npos
  have pt := s.tpos
  have pz := s.zpos
  have pE := r.pos s
  have pc := s.cpos
  refine le_of_mul_le_mul_left ?_ (pow_pos pn d)
  calc
    _ ≤ (n:ℝ)^d * (N*t^(arity d)) := mul_le_mul_of_nonneg_left s.lower (by positivity)
    _ = N*t^d*((n:ℝ)^d*t^(d+1)) := by unfold arity; ring
    _ ≤ N*t^d*(N*N^2*E) := by
      refine mul_le_mul_of_nonneg_left (r.base.trans ?_) (by positivity)
      gcongr
      · exact s.cap
      exact s.zcap
    _ = N^4*(t^d*E) := by ring
    _ ≤ N^4*(N^7*(n:ℝ)^d*total A R U) :=
      mul_le_mul_of_nonneg_left (total_base r s a) (by positivity)
    _ = _ := by ring

theorem total_pos [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A) : 0 < total A R U :=
  pos_of_mul_pos_right (s.npos.trans_le (total_large r s a)) (pow_nonneg s.pos.le _)

end
end Ulam.Odd.Align
