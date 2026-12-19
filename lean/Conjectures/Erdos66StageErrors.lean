module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/StageErrors.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66ExperimentNear

/-! The probabilities of failure form a summable tail. The estimates
must hold for every horizon N, on exactly the same sample space. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Classical Topology
namespace Erdos66.Experiment
open Grid

variable {B : ℕ → ℕ} {A : Library} {c η γ : ℝ} {i j N : ℕ}

def farEvent (η : ℝ) (B : ℕ → ℕ) (A : Library) (j : ℕ) (C : Finset V) : Prop :=
  ¬∀ n : ℕ, conv (cut (memWeight (selected B A C)) 0 (X B j))
    (cut (memWeight (selected B A C)) (X B (j+1)) (X B (j+2))) n ≤ η * log (X B (j+1))

def Far (c : ℝ) (B : ℕ → ℕ) (A : Library) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ j : ℕ in atTop, ∀ N > j,
    eventMass (S B N).powerset (bernoulliWeight (S B N) (p c B A)) (farEvent η B A j) ≤
      1/(X B (j+1):ℝ)^2

theorem bits_eventually (B : ℕ → ℕ) (m : ℕ) :
    ∀ᶠ i : ℕ in atTop, m*(i+4) ≤ bits B (i+1) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp ((grow_h B).eventually_ge_atTop (2*m))
  have hb (t : ℕ) : 2*m*t ≤ bits B (J+t) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,bits_step]
      exact Nat.add_le_add ih (hJ _ (by omega))
  filter_upwards [eventually_ge_atTop (2*J+4)] with i hi
  calc
    _ ≤ m*(2*(i+1-J)) := Nat.mul_le_mul_left m (by omega)
    _ = 2*m*(i+1-J) := by ring
    _ ≤ _ := by simpa only [Nat.add_sub_of_le (by omega : J ≤ i+1)] using hb (i+1-J)

theorem exponential (B : ℕ → ℕ) (hγ : 0 < γ) :
    ∀ᶠ i : ℕ in atTop, exp (-γ*L B (i+1)) ≤ (1/16:ℝ)*(1/2)^i := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/γ)
  have hm' : 1 ≤ γ*m := ((div_lt_iff₀' hγ).mp hm).le
  filter_upwards [bits_eventually B m] with i hi
  have hx : ((i+4:ℕ):ℝ) ≤ γ * bits B (i+1) := by
    have hb : (m:ℝ)*(↑(i+4:ℕ):ℝ) ≤ bits B (i+1) := by exact_mod_cast hi
    exact (le_mul_of_one_le_left (Nat.cast_nonneg _) hm').trans
      ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left hb hγ.le))
  calc
    _ ≤ exp (-(((i+4:ℕ):ℝ)*log 2)) := by
      rw [L,log_X,neg_mul,← mul_assoc,exp_le_exp,neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_right hx log_two_pos.le
    _ = _ := by
      rw [exp_neg,exp_nat_mul,exp_log (by norm_num),pow_add]
      norm_num [mul_inv,inv_pow,mul_comm,div_pow,one_div]

theorem inverse_sq (B : ℕ → ℕ) :
    ∀ᶠ i : ℕ in atTop, 1/(X B (i+1):ℝ)^2 ≤ (1/16:ℝ)*(1/2)^i := by
  filter_upwards [exponential B (show (0:ℝ) < 2 by norm_num)] with i hi
  rw [neg_mul,exp_neg,two_mul,exp_add,← sq,L,exp_log (Nat.cast_pos.mpr (X_pos B _))] at hi
  rwa [one_div]

theorem union (C : Finset V) (h : ¬StageGood c (X B) (selected B A C) j η) :
    (nearEvent c η B A (j+1) (j+1) C ∨ nearEvent c η B A j (j+1) C) ∨ farEvent η B A j C := by
  by_contra! he
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he
  apply h
  intro n
  exact ⟨le_of_not_gt (fun hn ↦ h₁ ⟨n,hn⟩),le_of_not_gt (fun hn ↦ h₂ ⟨n,hn⟩),
    not_not.mp h₃ n⟩

end Erdos66.Experiment
