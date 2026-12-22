module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridGrowth.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Grid
public import Mathlib.Order.Filter.AtTopBot.Finite

/-! The delays may be arbitrarily large. Every parameter is nevertheless
eventually attained, and a full interval is separated from the preceding cut. -/

@[expose] public section
open Filter
namespace Erdos66.Grid
variable (B : ℕ → ℕ)

theorem grow_h : Tendsto (fun j ↦ (schedule B j).h) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop (2*n^2+1)] with j hj
  have hu := ((strict_m B).id_le j).trans (valid B j).m_square
  by_contra! h
  exact (not_lt_of_ge (hu.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le 2)))) hj

theorem grow_l : Tendsto (fun j ↦ (schedule B j).l) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [(grow_h B).eventually (eventually_ge_atTop (2*n))] with j hj
  have h : 2*n ≤ 2*(schedule B j).l := hj.trans (valid B j).h_le
  omega

theorem wrap_after (j : ℕ) : ∃ k ≥ j, (schedule B k).a = 0 := by
  have h (i : ℕ) (hi : i ≤ (schedule B j).a) :
      (schedule B (j+i)).a = (schedule B j).a - i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hle := ih (by omega)
      have hpos : 0 < (schedule B (j+i)).a := by omega
      rw [← Nat.add_assoc, schedule, advance, ite_eq_left hpos]
      dsimp only
      omega
  exact ⟨j+(schedule B j).a, Nat.le_add_right _ _, (h _ le_rfl).trans (Nat.sub_self _)⟩

theorem grow_d : Tendsto (fun j ↦ (schedule B j).d) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ Nat.zero_le _
  | succ n ih =>
    obtain ⟨J,hJ⟩ := eventually_atTop.1
      (ih.and ((grow_h B).eventually (eventually_ge_atTop (max (2*n) (B (2*n))))))
    obtain ⟨k,hk,hwrap⟩ := wrap_after B J
    obtain ⟨hd,hh⟩ := hJ k hk
    have he : n+1 ≤ (schedule B (k+1)).d := by
      rcases hd.eq_or_lt with hd | hd
      · change n = (schedule B k).d at hd
        have hpos := (schedule B k).d_pos
        have h₁ : 2*(schedule B k).d ≤ (schedule B k).h ∧
            B (2*(schedule B k).d) ≤ (schedule B k).h := by
          rw [← hd]
          exact max_le_iff.mp hh
        rw [schedule, advance, ite_eq_right (show ¬ 0 < (schedule B k).a by omega), ite_eq_left h₁]
        change n+1 ≤ 2*(schedule B k).d-1+1+0
        omega
      · exact hd.trans_le ((mono_d B) (Nat.le_succ k))
    filter_upwards [eventually_ge_atTop (k+1)] with j hj
    exact he.trans (mono_d B hj)

def bits (j : ℕ) := (schedule B (j+2)).m

def X (j : ℕ) := 2^(bits B j)

theorem strict_bits : StrictMono (bits B) :=
  fun _ _ hij ↦ strict_m B (Nat.add_lt_add_right hij 2)

theorem strict_X : StrictMono (X B) :=
  fun _ _ hij ↦ Nat.pow_lt_pow_right (by decide : 1 < 2) (strict_bits B hij)

theorem X_pos (j : ℕ) : 0 < X B j := pow_pos (by decide : 0 < 2) _

theorem bits_step (j : ℕ) :
    bits B (j+1) = bits B j + (schedule B (j+2)).h := step B (j+2)

theorem X_step (j : ℕ) : X B (j+1) = X B j * 2^(schedule B (j+2)).h := by
  unfold X
  rw [bits_step, pow_add]

theorem gap_X (C : ℕ) : ∀ᶠ j in atTop, C * X B j + 2 ≤ X B (j+1) := by
  filter_upwards [(grow_h B).eventually (eventually_ge_atTop (C+2))] with j hj
  have he : C+2 ≤ 2^(schedule B (j+2)).h :=
    (hj.trans (mono_h B (Nat.le_add_right _ 2))).trans (Nat.lt_two_pow_self).le
  rw [X_step, mul_comm (X B j)]
  exact (show C*X B j+2 ≤ (C+2)*X B j by rw [add_mul]; have := X_pos B j; omega).trans
    (Nat.mul_le_mul_right _ he)

theorem m_bounds (j : ℕ) :
    let g := schedule B j
    g.m + 2*g.h ≤ bits B j ∧ bits B j ≤ g.m + 3*g.h ∧
      bits B (j+1) ≤ g.m + 7*g.h := by
  have h₁ : (schedule B (j+1)).h ≤ 2*(schedule B j).h :=
    (Valid.next_h (g := schedule B j) B).2
  have h₂ : (schedule B (j+2)).h ≤ 2*(schedule B (j+1)).h :=
    (Valid.next_h (g := schedule B (j+1)) B).2
  have h₃ : (schedule B j).h ≤ (schedule B (j+1)).h := mono_h B (Nat.le_succ _)
  rw [bits_step, bits, step B (j+1), step B j]
  dsimp only
  omega

theorem bits_bounds (j : ℕ) :
    let g := schedule B j
    g.d * g.h ≤ bits B j ∧ bits B (j+1) ≤ 3*g.d*g.h := by
  obtain ⟨h₁,_,h₂⟩ := m_bounds B j
  have h₃ := (schedule B j).m_hi
  have h₄ := Nat.mul_le_mul_right (schedule B j).h (valid B j).big
  have h₅ := (schedule B j).m_lo
  dsimp only
  simp only [mul_assoc] at h₃ ⊢
  omega

end Erdos66.Grid
