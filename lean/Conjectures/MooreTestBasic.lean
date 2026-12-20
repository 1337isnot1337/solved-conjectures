import Conjectures.MooreScalarBasic
import Conjectures.MooreJointIntegral

namespace MooreGap.Test
open Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

def T (z : ℝ) (A : Matrix V V ℝ) (m : ℕ) :=
  (if m = 3 then 0 else (z^2)⁻¹ • Walk.P z A 4) - z⁻¹ • Walk.P z A 2

theorem eval {A : Matrix V V ℝ} {v : V → ℝ} {x : ℝ}
    (ev : A *ᵥ v = x • v) (z : ℝ) (m : ℕ) :
    (1 + T z A m) *ᵥ v = Scalar.R z m x • v := by
  unfold T Scalar.R
  by_cases hm : m = 3
  · rw [ite_eq_left hm,ite_eq_left hm,add_zero,add_mulVec,one_mulVec,sub_mulVec,
      zero_mulVec,smul_mulVec,Spectrum.mul_walk ev,smul_smul,← div_eq_inv_mul,
      sub_smul,one_smul,zero_sub,sub_eq_add_neg]
  · rw [ite_eq_right hm,ite_eq_right hm,add_mulVec,one_mulVec,sub_mulVec,
      smul_mulVec,smul_mulVec,Spectrum.mul_walk ev,Spectrum.mul_walk ev,
      smul_smul,smul_smul,← div_eq_inv_mul,← div_eq_inv_mul,add_smul,sub_smul,one_smul]
    rw [← add_sub_assoc,sub_add_eq_add_sub]

variable {G : SimpleGraph V} [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem entry (hm : m = 3 ∨ m = 5) (hd : 2 ≤ d) (h : EvenWalk.Data G d m c σ)
    (i j : V) : |T ((d:ℝ)-1) (G.adjMatrix ℝ) m i j| ≤ 2/((d:ℝ)-1) := by
  let z := (d:ℝ)-1
  let A := G.adjMatrix ℝ
  have hz : 1 ≤ z := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    unfold z
    linarith
  have zp : 0 < z := by linarith
  have cell (k : ℕ) (hk : k < m) (u : ℝ) (hu : 0 ≤ u) :
      |(u • Walk.P z A k) i j| ≤ u := by
    rw [Matrix.smul_apply,smul_eq_mul]
    rcases h.binary k hk i j with hi|hi
    · change Walk.P z A k i j = 0 at hi
      rw [hi,mul_zero,abs_zero]
      exact hu
    · change Walk.P z A k i j = 1 at hi
      rw [hi,mul_one,abs_of_nonneg hu]
  have aux : |(if m = 3 then 0 else (z^2)⁻¹ • Walk.P z A 4) i j| ≤ z⁻¹ := by
    by_cases m3 : m = 3
    · rw [ite_eq_left m3,Matrix.zero_apply,abs_zero]
      exact inv_nonneg.mpr zp.le
    · rw [ite_eq_right m3]
      exact (cell 4 (by omega) _ (by positivity)).trans
        (by rw [← one_div,← one_div z]; exact one_div_le_one_div_of_le zp (by nlinarith))
  rw [T,Matrix.sub_apply]
  refine (abs_sub _ _).trans ((add_le_add aux (cell 2 (by omega) z⁻¹ (by positivity))).trans_eq ?_)
  change z⁻¹ + z⁻¹ = 2/z
  rw [← two_mul,div_eq_mul_inv]

end
end MooreGap.Test
