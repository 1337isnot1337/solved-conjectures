module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridWindow.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Timing

/-! A single set of inequalities covers both pairs (i,i) and (i,i+1).
Columns always use the later radix. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid

def Q (B : ℕ → ℕ) (j : ℕ) := 2^(schedule B j).m
def K (B : ℕ → ℕ) (i : ℕ) := 2^(schedule B i).h
def L (B : ℕ → ℕ) (j : ℕ) := log (X B j)
def W (B : ℕ → ℕ) (i : ℕ) := ((schedule B i).h:ℝ)*log 2
def P (B : ℕ → ℕ) (i j : ℕ) := (2*log (L B j))^(16*(schedule B i).d)

theorem Q_pos (B : ℕ → ℕ) (j : ℕ) : 0 < Q B j := by unfold Q; positivity
theorem K_pos (B : ℕ → ℕ) (i : ℕ) : 0 < K B i := by unfold K; positivity
theorem W_eq (B : ℕ → ℕ) (i : ℕ) : W B i = log (K B i) := (log_power_two _).symm
theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

def Neighbors (i j : ℕ) : Prop := i ≤ j ∧ j ≤ i+1

theorem neighbors_refl (i : ℕ) : Neighbors i i := ⟨le_rfl,Nat.le_succ _⟩
theorem neighbors_succ (i : ℕ) : Neighbors i (i+1) := ⟨Nat.le_succ _,le_rfl⟩

namespace Neighbors
variable {i j k : ℕ} (h : Neighbors i j) (B : ℕ → ℕ)
include h

theorem cases : i = j ∨ j = i+1 := by unfold Neighbors at h; omega

theorem align : schedule B i = schedule B j ∨ (schedule B i).Aligned (schedule B j) := by
  rcases h.cases with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ((valid B i).align B)

theorem h_le : (schedule B j).h ≤ 2*(schedule B i).h :=
  (mono_h B h.2).trans (Valid.next_h B).2

theorem m_le : (schedule B j).m ≤ (schedule B i).m + (schedule B i).h :=
  ((strict_m B).monotone h.2).trans_eq (step B i)

theorem m_bound : (schedule B j).m ≤ 2*(schedule B i).d*(schedule B i).h :=
  (h.m_le B).trans (schedule B i).m_hi

theorem lo : (schedule B j).m + (schedule B i).h ≤ bits B i := by
  have hm := h.m_le B
  have hb := (m_bounds B i).1
  omega

theorem hi : bits B (j+1) ≤ (schedule B j).m + 14*(schedule B i).h := by
  have hm := h.h_le B
  have hb := (m_bounds B j).2.2
  omega

theorem bit_bound : bits B (j+1) ≤ 4 * bits B j := by
  have hp := h.hi B
  have hm := h.m_bound B
  have hu := (strict_bits B).monotone h.1
  have hl := (bits_bounds B i).1
  have hv := Nat.mul_le_mul_right (schedule B i).h (valid B i).big
  rw [Nat.mul_assoc] at hm
  omega

theorem bits_lo : (schedule B i).d * (schedule B i).h ≤ bits B j :=
  (bits_bounds B i).1.trans ((strict_bits B).monotone h.1)

theorem step_low : L B j ≤ 64 * (schedule B i).d * W B i := by
  have hb := ((strict_bits B).monotone h.2).trans (bits_bounds B i).2
  have hc : bits B j ≤ 64*(schedule B i).d*(schedule B i).h :=
    hb.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  rw [L,log_X,W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) log_two_pos.le

theorem step_high : (schedule B i).d * W B i ≤ 64 * L B j := by
  have hb := (h.bits_lo B).trans (Nat.le_mul_of_pos_left (bits B j) (show 0 < 64 by decide))
  rw [L,log_X,W,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) log_two_pos.le

theorem start (hk : i ≤ k) : K B i ≤ X B k / Q B j := by
  rw [Nat.le_div_iff_mul_le (Q_pos B _),mul_comm,Q,K,← pow_add]
  exact Nat.pow_le_pow_right (by decide) ((h.lo B).trans ((strict_bits B).monotone hk))

theorem dvd (hk : i ≤ k) : Q B j ∣ X B k :=
  pow_dvd_pow _ ((Nat.le_add_right _ _).trans ((h.lo B).trans ((strict_bits B).monotone hk)))

theorem end_le (hk : k ≤ j+1) : X B k / Q B j ≤ 2^(14*(schedule B i).h) := by
  have hx : X B k ≤ Q B j * 2^(14*(schedule B i).h) := by
    rw [Q,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (((strict_bits B).monotone hk).trans (h.hi B))
  exact (Nat.div_le_div_right hx).trans_eq (Nat.mul_div_cancel_left _ (Q_pos B _))

theorem columns :
    log (((X B (i+1)/Q B j:ℕ):ℝ) + (X B (j+1)/Q B j:ℕ) + 2) ≤ 64 * W B i := by
  have h₁ := h.end_le B (Nat.add_le_add_right h.1 1)
  have h₂ := h.end_le B le_rfl
  have ha : 1 ≤ 2^(14*(schedule B i).h) := Nat.one_le_two_pow
  have hb : X B (i+1)/Q B j + X B (j+1)/Q B j + 2 ≤ 2^(14*(schedule B i).h+2) := by
    rw [pow_add]
    omega
  have hc : 14*(schedule B i).h+2 ≤ 64*(schedule B i).h := by
    have := (valid B i).h_pos
    omega
  refine (log_le_log (by positivity) (y := (↑(2^(14*(schedule B i).h+2):ℕ):ℝ))
    (by exact_mod_cast hb)).trans ?_
  rw [log_power_two,W,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) log_two_pos.le

theorem length :
    log (2*((Q B j:ℝ)*(X B (i+1)/Q B j:ℕ) + (Q B j:ℝ)*(X B (j+1)/Q B j:ℕ) + Q B j + 2)) ≤
      64 * L B j := by
  have h₁ := Nat.mul_div_cancel' (h.dvd B (show i ≤ i+1 by omega))
  have h₂ := Nat.mul_div_cancel' (h.dvd B (h.1.trans (show j ≤ j+1 by omega)))
  have hb : Q B j ≤ X B (j+1) := Nat.le_of_dvd (X_pos B _) (h.dvd B (h.1.trans (show j ≤ j+1 by omega)))
  have hu := (strict_X B).monotone (Nat.add_le_add_right h.1 1)
  have ht := X_pos B (j+1)
  have hc : 2*(Q B j*(X B (i+1)/Q B j) + Q B j*(X B (j+1)/Q B j) + Q B j + 2) ≤
      2^(bits B (j+1)+4) := by
    rw [pow_add,mul_comm (2^bits B (j+1))]
    change _ ≤ 16*X B (j+1)
    rw [h₁,h₂]
    omega
  have he : bits B (j+1)+4 ≤ 64*bits B j := by
    have hp := h.bit_bound B
    have hq := h.bits_lo B
    have := Nat.mul_pos (schedule B i).d_pos (valid B i).h_pos
    omega
  refine (log_le_log (by positivity) (y := (↑(2^(bits B (j+1)+4):ℕ):ℝ))
    (by exact_mod_cast hc)).trans ?_
  rw [log_power_two,L,log_X,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast he) log_two_pos.le

end Neighbors
end Erdos66.Grid
