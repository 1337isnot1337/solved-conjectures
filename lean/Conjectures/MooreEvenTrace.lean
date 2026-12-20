import Conjectures.MooreEvenBasic

/-! The sum of the squares on a fixed factor supplies an integral
approximation with a common denominator parameter. -/

namespace MooreGap.Even
open Finset Filter Real Topology Roots Approx Limit
open scoped Classical
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {z : ℕ → ℕ} {S : ℕ → Finset ℝ} {b : ℕ → ℝ → Fin k}
  {δ : ℕ → ℝ}

def observed (u : Filter ℕ) (z : ℕ → ℕ) (k : ℕ) : Set (Fin k → ℚ) :=
  {v | Good u z (∑ i, (v i:ℝ)*alpha i ^ 2)}

theorem observe {v : Fin k → ℚ}
    (small : Tendsto δ u (𝓝 0))
    (ok : ∀ᶠ n in u, (∃ a : ℤ, ∑ x ∈ S n, x^2 = (a:ℝ)) ∧ vector (S n) (b n) = v ∧
      ∀ x ∈ S n, (z n:ℝ) * |x^2 - (z n:ℝ) * alpha (b n x) ^ 2| ≤ δ n) :
    v ∈ observed u z k := by
  obtain ⟨a,ha⟩ := Filter.skolem.mp (ok.mono fun _ h => h.1)
  refine ⟨1,one_pos,a,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have upper := small.const_mul (∑ i, (v i:ℝ))
  rw [mul_zero] at upper
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ upper
  filter_upwards [ok,ha] with n h trace
  have e : (fun i => (v i:ℝ)) = count (S n) (b n) := by
    rw [← h.2.1,cast_vector]
  simp only [sub_zero,Real.norm_eq_abs,← trace,congrFun e,total,Nat.cast_one,one_mul]
  rw [← sum_bins (S n) (b n) (fun i => alpha i ^ 2),mul_sum,← sum_sub_distrib,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg (z n))]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)).trans ?_
  rw [mul_sum]
  simpa using sum_le_sum (s:=S n) h.2.2

theorem ones (hk : 0 < k) : (1 : Fin k → ℚ) ∈ observed u z k := by
  change Good u z _
  have eq : ∑ i : Fin k, alpha i^2 = 4*(k:ℝ) - 2*((k:ℝ)+1) := by
    have hw := congrArg (fun x : ℝ => 2*((k:ℝ)+1)*x) (Limit.mass hk)
    simp only [mul_sum,weight_cos,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hw
    linarith
  simp only [Pi.one_apply,Rat.cast_one,one_mul,eq]
  simpa using Good.rat u z (4*(k:ℚ) - 2*((k:ℚ)+1))

end
end MooreGap.Even
