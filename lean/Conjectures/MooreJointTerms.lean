import Conjectures.MooreJointIntegral

/-! Eigenvalues of the two part-indicator combinations. -/

namespace MooreGap.Joint
open Finset Matrix Spectrum EvenWalk Bi
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

omit [DecidableEq V] in
theorem sign_J (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d) (c : G.Coloring (Fin 2))
    (m : ℕ) : J c m *ᵥ signs c =
      ((if Even m then (1:ℝ) else -1)*((Fintype.card V:ℝ)/2)) • signs c := by
  funext u
  rw [mulVec_apply_eq_sum,Pi.smul_apply,smul_eq_mul,← sum_J hd reg c m u,
    mul_comm (if Even m then _ else _),mul_assoc,sum_mul]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : Even m ↔ c u = c v
  · by_cases he : Even m
    · simp [signs,he,h.mp he]
    · have ne : c u ≠ c v := h.not.mp he
      simp [signs,he,tag_opposite _ _ ne]
  · simp [J,h]

theorem parity (z x : ℝ) (m : ℕ) :
    Roots.P z m (-x) = (if Even m then 1 else -1) * Roots.P z m x := by
  induction m using Nat.twoStepInduction with
  | zero => simp [Roots.P_zero]
  | one => simp [Roots.P_one]
  | more n a b =>
    rw [Roots.P_step,Roots.P_step,b,a]
    simp only [Nat.even_add_one,not_not]
    split_ifs <;> ring

theorem principal [Nonempty V] (hd : 1 ≤ d) (h : EvenWalk.Data G d m c σ) :
    Roots.P ((d:ℝ)-1) m d = T d m := by
  let u := Classical.arbitrary V
  have eq := congrFun (mul_walk (positive h.regular) ((d:ℝ)-1) m) u
  simp only [mulVec_apply_eq_sum,Pi.smul_apply,Pi.one_apply,mul_one,smul_eq_mul,
    row_poly hd h.regular,← Nat.cast_sum] at eq
  exact eq.symm.trans (congrArg Nat.cast (regular_volume hd h.regular m u))

theorem signs_error [Nonempty V] (hd : 1 ≤ d) (h : EvenWalk.Data G d m c σ) :
    E G d m c σ *ᵥ signs c =
      ((if Even m then (1:ℝ) else -1) * gap V d m) • signs c := by
  have sum : gap V d m = σ * ((Fintype.card V:ℝ) - 2*T d m)/2 :=
    (h.error (Classical.arbitrary V)).symm.trans (sum_E hd h.regular c m σ _)
  rw [E,smul_mulVec,sub_mulVec,sign_J hd h.regular,mul_walk (negative c h.regular),
    parity,principal hd h,← sub_smul,smul_smul,sum]
  congr 1
  ring

end
end MooreGap.Joint
