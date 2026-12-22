import Conjectures.UlamOddAlignThreshold

namespace Ulam.Odd.Align
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V]

abbrev Trial (V : Type) := V × Finset V

def occurs (R : System V) (p : Trial V) (f : V → V) := hit R {p.1} p.2 f

def total [Fintype V] (A R : System V) (U : Finset V) :=
  ∑ p ∈ U ×ˢ A, prob (occurs R p)

def Z (A R : System V) (U : Finset V) (k : ℕ) (f : V → V) :=
  ∑ w ∈ U, excess k (H A R {w} f)

theorem total_eq [Fintype V] (A R : System V) (U : Finset V) :
    total A R U = ∑ w ∈ U, avg (fun f => (H A R {w} f:ℝ)) := by
  rw [total,sum_product]
  refine sum_congr rfl fun w _ => ?_
  exact (avg_filter A (fun f e => hit R {w} e f)).symm

variable {d n K k : ℕ} {C t z N E : ℝ} {A R : System (Fin n)}
    {U : Finset (Fin n)} {l : Finset (Fin n) → Finset (Fin n)}

theorem mean_lower [NeZero n] (r : Spread d n C t z N E R U l)
    (a : Row d n t N A) : A.card * E ≤ 4*(n:ℝ)^d*total A R U := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have one (w : Fin n) : A.card*(degree R w:ℝ) ≤
      (n:ℝ)^d * avg (fun f => (H A R {w} f:ℝ)) := by
    have h := expected_hits a.uniform r.uniform (S:={w}) (by simp [Nat.add_comm])
    rw [unitHit,Fintype.card_fin,show codegree R {w} = degree R w by simp [codegree,degree],
      div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm] at h
    exact h.trans_eq (mul_comm _ _)
  refine (mul_le_mul_of_nonneg_left r.mass (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm, mul_assoc 4,total_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun w _ => one w

theorem mean_gain [NeZero n] (r : Spread d n C t z N E R U l)
    (s : Scale d K n C t z N) (a : Row d n t N A)
    (hk : k = quota d n C t z A.card) :
    total A R U ≤ N^3 * avg (Z A R U k) := by
  rw [total_eq]
  unfold Z
  rw [avg_sum,mul_sum]
  exact sum_le_sum fun w m => row_gain r s a m hk

end
end Ulam.Odd.Align
