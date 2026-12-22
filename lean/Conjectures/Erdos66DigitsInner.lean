module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsInner.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsSlots
public import Conjectures.Erdos66AlgebraWordBounds
public import Mathlib.Basic.Real.Basic

/-! Summing the leaf counts separately for every path yields the two
flatness bounds and the repeated-pair bound for the inner period. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote

theorem branch_estimate {n f : ℕ} {α : Type*} {a b : ℝ} (hf : 0 < f)
    (j : Fin n → ℕ) (hj : ∀ i, j i < f) (S : (Fin n → Bool) → Finset α)
    (hs : ∀ e, a ≤ (#(S e):ℝ) ∧ (#(S e):ℝ) ≤ b)
    (d : (Fin n → Bool) → α → Fin n → Bool) :
    let N := ∑ e : Fin n → Bool, ∑ x ∈ S e, ∏ i, fillers f (j i) (d e x i) (e i)
    a * ((f:ℝ)-1)^n ≤ N ∧ (N:ℝ) ≤ b * ((f:ℝ)+1)^n := by
  dsimp only
  have h₀ := sum_filler_bounds j hj 0
  have h₁ := sum_filler_bounds j hj 1
  rw [show f - 1 + 2*1 = f+1 by omega] at h₁
  simp only [Nat.mul_zero, Nat.add_zero] at h₀
  have he₀ : ((f:ℝ)-1)^n = ((∑ e : Fin n → Bool, ∏ i, lower f (j i) (e i) : ℕ):ℝ) := by
    rw [h₀, Nat.cast_pow, Nat.cast_sub hf, Nat.cast_one]
  have he₁ : ((f:ℝ)+1)^n = ((∑ e : Fin n → Bool, ∏ i, (lower f (j i) (e i)+1) : ℕ):ℝ) := by
    rw [h₁, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [he₀,he₁]
  simp only [Nat.cast_sum, mul_sum]
  constructor
  · refine sum_le_sum fun e _ ↦ ?_
    refine (mul_le_mul_of_nonneg_right (hs e).1 (Nat.cast_nonneg _)).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ Nat.cast_le.mpr ?_
    exact prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).1
  · refine sum_le_sum fun e _ ↦ ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs e).2 (Nat.cast_nonneg _))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun x _ ↦ Nat.cast_le.mpr ?_
    exact prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun i _ ↦ (fillers_between (hj i) (d e x i) (e i)).2

namespace Encoding
variable {m : Fin 16 → ℕ} {p : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem restrict_bounds {t : ℕ} (ht : t < E.q)
    {S : Bits → Finset (WordPair m (ZMod p))} (hS : ∀ b, S b ⊆ E.branches t b)
    {a b : ℝ} (h : ∀ e, a ≤ (#(S e):ℝ) ∧ (#(S e):ℝ) ≤ b) :
    a * ((E.f:ℝ)-1)^33 ≤ #(E.restrict t S) ∧
      (#(E.restrict t S):ℝ) ≤ b * ((E.f:ℝ)+1)^33 := by
  rw [E.restrict_card ht hS]
  exact branch_estimate E.f_pos (fun i ↦ (E.coins t i).val)
    (fun i ↦ (E.coins t i).isLt) S h E.delta

theorem restrict_all (t : ℕ) : E.restrict t (E.branches t) = E.outer_pairs E.q t :=
  filter_true_of_mem fun _ hx ↦ E.reads_mem hx

def badBranches (t : ℕ) (b : Bits) :=
  repeatedPairs E.A E.shifts (t%I m) (E.target t b)

def bad (t : ℕ) := E.restrict t (E.badBranches t)

theorem bad_subset (t : ℕ) (b : Bits) : E.badBranches t b ⊆ E.branches t b :=
  filter_subset _ _

theorem inner_bounds {θ : ℝ} (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₀ : 0 ≤ θ) (h₁ : θ ≤ 1) {t : ℕ} (ht : t < E.q) :
    (1-θ)^16 * (I m:ℝ) * ((E.f:ℝ)-1)^33 ≤ #(E.outer_pairs E.q t) ∧
      (#(E.outer_pairs E.q t):ℝ) ≤ (1+θ)^16 * (I m:ℝ) * ((E.f:ℝ)+1)^33 := by
  rw [← E.restrict_all t]
  exact E.restrict_bounds ht (fun _ ↦ Subset.rfl) (fun b ↦
    ⟨wordPairs_lower hA hf h₁ (Nat.mod_lt t E.I_pos) (E.target t b),
      wordPairs_upper hA hf h₀ (Nat.mod_lt t E.I_pos) (E.target t b)⟩)

theorem inner_bad {θ : ℝ} (hA : ∀ i, (E.A i).Good θ)
    (hf : PrefixShift E.shifts) (h₀ : 0 ≤ θ) {t : ℕ} (ht : t < E.q) :
    (#(E.bad t):ℝ) ≤ 16*θ*((1+θ)^16 * (I m:ℝ) * ((E.f:ℝ)+1)^33) := by
  refine (E.restrict_bounds ht (E.bad_subset t) (fun b ↦ ⟨Nat.cast_nonneg _,
    repeatedPairs_card hA hf h₀ (Nat.mod_lt t E.I_pos) (E.target t b)⟩)).2.trans_eq ?_
  simp only [mul_assoc]

end Encoding
end Erdos66.Digit
