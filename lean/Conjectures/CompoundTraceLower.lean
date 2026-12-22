import Conjectures.CompoundTraceHeight

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {k m : Degree I} {b : ℕ}

theorem Binary.lower_last (h : Binary E b) (ht : 0 < (compound E m).trace) :
    (budget (Fintype.card I) b)⁻¹ ≤ rho E m := by
  let n := Fintype.card I
  have hr : (compound E m).trace ≤ 2 ^ n * rho E m := by
    refine (trace_bound _).trans (mul_le_mul_of_nonneg_right ?_ (rho_nn _ _))
    exact_mod_cast face_bound m
  have hd : (2^n : ℝ) * (2^b)^n ≤ budget n b := by
    rw [height_eq]
    have h1 : (1:ℝ) ≤ (2 ^ n)^n := one_le_pow₀ (one_le_pow₀ (by norm_num))
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) h1) (by positivity)
  refine (inv_le_inv₀ (budget_pos _ _) (by positivity)).mpr hd |>.trans ?_
  rw [mul_inv,inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2 ^ n)]
  exact (below_trace h ht).trans hr

theorem Binary.lower_root (h : Binary E b) (hk : 0 < rho E k) :
    (budget (Fintype.card I) b)⁻¹ ≤ rho E k := by
  obtain ⟨m,hle,ht⟩ := find_trace h.nn hk
  exact prefix_bound h.nn (inv_le_one_of_one_le₀ (budget_ge _ _)) (h.lower_last ht) hle

theorem Binary.padded_root (h : Binary E b) (hk : 0 < rho E k) (j : ℕ) (hj : j ≤ k.val) :
    (budget (Fintype.card I) b)⁻¹ ≤ pad (rho E) j ∧
      pad (rho E) j ≤ budget (Fintype.card I) b := by
  let l : Degree I := ⟨j,hj.trans_lt k.isLt⟩
  have e : pad (rho E) j = rho E l := pad_val (rho E) l
  rw [e]
  exact ⟨prefix_bound h.nn (inv_le_one_of_one_le₀ (budget_ge _ _)) (h.lower_root hk)
    (show l ≤ k from hj), h.upper_root l⟩

end
end CompoundTrace
