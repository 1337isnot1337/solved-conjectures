module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridBudget.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridWindow

/-! The constants passed to the concentration theorem. The exponent
in the record count charges the two released regions separately. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid
open Digit

theorem precision_mul (d : ℕ) : precision d * d ≤ 1 := by
  refine (mul_le_mul_of_nonneg_right (precision_le d) (Nat.cast_nonneg _)).trans ?_
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _),mul_one]
  refine le_trans ?_ (add_one_le_exp _)
  rw [Scale.tol_eq]
  nlinarith [Scale.G_lower d,Nat.cast_nonneg (α := ℝ) d,sq_nonneg (Scale.G d-1)]

namespace Neighbors
variable {i j k : ℕ} (h : Neighbors i j) (B : ℕ → ℕ)
include h

theorem count (hk : k*(schedule B i).l ≤ (schedule B j).m) : k ≤ 4*(schedule B i).d := by
  apply Nat.le_of_mul_le_mul_right _ (valid B i).l_pos
  exact hk.trans ((h.m_bound B).trans
    ((Nat.mul_le_mul_left _ (valid B i).h_le).trans_eq (by ring)))

theorem tol : precision (schedule B i).d * (schedule B j).m ≤ 2*((schedule B i).h:ℝ) := by
  have hm : ((schedule B j).m:ℝ) ≤ 2*(schedule B i).d*(schedule B i).h := by
    exact_mod_cast h.m_bound B
  refine (mul_le_mul_of_nonneg_left hm (precision_pos _).le).trans ?_
  linarith [mul_le_mul_of_nonneg_right (precision_mul (schedule B i).d)
    (Nat.cast_nonneg (α := ℝ) (schedule B i).h)]

theorem released : (schedule B i).freeBits (schedule B j).m ≤ 2*(schedule B i).h := by
  rw [freeBits_top _ ((strict_m B).monotone h.1)]
  have := h.m_le B
  omega

theorem records {r : ℕ} (hk : k*(schedule B i).l ≤ (schedule B j).m)
    (hl : log r ≤ ((k:ℝ) + 2*precision (schedule B i).d*(schedule B j).m +
      ((schedule B i).freeBits (0+(schedule B j).m) - ((schedule B i).freeBits 0:ℝ)) +
      ((schedule B j).freeBits (0+(schedule B j).m) - ((schedule B j).freeBits 0:ℝ)))*log 2) :
    log r ≤ 64*W B i := by
  rw [zero_add,freeBits_m] at hl
  have h₁ : (k:ℝ) ≤ 4*(schedule B i).h :=
    by exact_mod_cast ((h.count B hk).trans (Nat.mul_le_mul_left 4 (valid B i).d_le))
  have h₂ : ((schedule B i).freeBits (schedule B j).m:ℝ) ≤ 2*(schedule B i).h :=
    by exact_mod_cast h.released B
  have h₃ : ((schedule B j).h:ℝ) ≤ 2*(schedule B i).h := by exact_mod_cast h.h_le B
  rw [W,← mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_right ?_ log_two_pos.le)
  linarith [h.tol B,
    Nat.cast_nonneg (α := ℝ) ((schedule B i).freeBits 0),
    Nat.cast_nonneg (α := ℝ) ((schedule B j).freeBits 0),
    Nat.cast_nonneg (α := ℝ) (schedule B i).h]

variable {B} {c : ℝ} {A : Library}

theorem P_sq (ht : Timing c B) : (P B i j)^2 ≤ L B j := by
  rw [P,← pow_mul,show 16*(schedule B i).d*2 = 32*(schedule B i).d by omega]
  exact (ready ht h.1).power

theorem match_pair (ht : Timing c B) (hA : Prepared B A) :
    ∃ z r : ℕ, z ≤ 16*(schedule B i).d ∧ log r ≤ 64*W B i ∧
      ((schedule B i).full A 0 (schedule B j).m).Matched ((schedule B j).lower A)
        (Q B j) (precision (schedule B i).d) (P B i j) z r := by
  have hc := (ready ht h.1).size
  obtain ⟨k,z,r,_,hk,hz,hl,hm⟩ := summary (precision_pos _).le
    ((precision_lt _).le.trans (by norm_num)) hc (valid B i) (valid B j) hA.radix
    (catalog hA le_rfl h.1) (catalog hA h.1 le_rfl) (h.align B)
  have hk' : k ≤ 16*(schedule B i).d := (h.count B hk).trans (by omega)
  exact ⟨z,r,hz.trans hk',h.records B hk hl,hm.mono
    (pow_le_pow_right₀ (by linarith) hk')⟩

theorem scales (hc : 0 < c) (ht : Timing c B) :
    Scale c (L B j) (P B i j) (precision (schedule B i).d) (W B i) (schedule B i).d 0 (K B i) :=
  ⟨hc,(by decide : 2 ≤ 8).trans (valid B i).big,(ready ht h.1).minLength,
    h.P_sq ht,one_le_pow₀ (show 1 ≤ 2*log (L B j) by
      unfold L; linarith [(ready ht h.1).size]),
    Nat.zero_le _,(precision_pos _).le,precision_le _,h.step_low B,h.step_high B,(W_eq B i).le⟩

end Neighbors
end Erdos66.Grid
