module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsProfile.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsWeights
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Quantitative deterministic bounds for a column below the common cut.
The error and repeat estimates count only common restricted digits. -/

@[expose] public section

open Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Block

def mean (A : Block) : ℝ := (#A.left : ℝ) * #A.right / A.q

theorem mean_nonneg (A : Block) : 0 ≤ A.mean := by
  unfold mean
  positivity

theorem mean_join (A B : Block) : (A.join B).mean = A.mean * B.mean := by
  unfold mean
  rw [join_left, join_right, show (A.join B).q = A.q * B.q from rfl]
  push_cast
  rw [div_mul_div_comm]
  ring

theorem free_flat (A : Block) (hf : A.left = range A.q ∨ A.right = range A.q)
    {t : ℕ} (ht : t < A.q) (h : Bool) : (A.cyclic t h : ℝ) = A.mean := by
  have hq : (A.q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast A.pos)
  unfold mean
  rcases hf with hf | hf
  · rw [cyclic_left_free A hf ht, hf, card_range]
    field_simp
  · rw [cyclic_right_free A hf ht, hf, card_range]
    field_simp

theorem cyclic_join_between (A B : Block) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool)
    {a b : ℝ} (hB : ∀ z, a ≤ (B.cyclic s z : ℝ) ∧ (B.cyclic s z : ℝ) ≤ b) :
    (A.cyclic t h : ℝ) * a ≤ ((A.join B).cyclic (t + A.q*s) h : ℝ) ∧
      ((A.join B).cyclic (t + A.q*s) h : ℝ) ≤ (A.cyclic t h : ℝ) * b := by
  rw [cyclic_join A B ht]
  simp only [cyclic, Nat.cast_sum] at hB
  simp only [cyclic, Nat.cast_sum, Nat.cast_mul, sum_mul]
  constructor
  · exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z).1 (Nat.cast_nonneg _)
  · exact sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hB z).2 (Nat.cast_nonneg _)

end Block

namespace Labeled

variable {α β γ δ : Type*}

theorem Deterministic.cyclic_entry {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) (u : α) (v : β) (g : ℕ → ℕ) (hg : g 0 = 0) :
    g ((A.fiber u v).cyclic t h) = ∑ e, g (A.entry t h e u v) := by
  change g (∑ e, A.entry t h e u v) = _
  rw [Fintype.sum_bool, Fintype.sum_bool]
  rcases ha.zero ht h u v with h₀ | h₁
  · simp [h₀, hg]
  · simp [h₁, hg]

theorem Deterministic.edgeBound {A : Labeled α β} (ha : A.Deterministic)
    {m : ℕ} (hm : ∀ t < A.q, ∀ e u v, A.entry t false e u v ≤ m) : A.EdgeBound m := by
  intro t ht h e u v
  have hu := adjusted_lt ht h
  calc
    A.entry t h e u v ≤ (A.fiber u v).cyclic t h := by
      change A.entry t h e u v ≤ ∑ b, A.entry t h b u v
      rw [Fintype.sum_bool]
      cases e <;> omega
    _ = (A.fiber u v).cyclic (adjusted A.q t h) false := Block.cyclic_adjusted _ _ _
    _ ≤ m := by
      change (∑ b, A.entry (adjusted A.q t h) false b u v) ≤ m
      rw [Fintype.sum_bool]
      have h₀ := hm _ hu false u v
      have h₁ := hm _ hu true u v
      have h₂ := ha.zero hu false u v
      omega

variable [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

theorem Deterministic.heavy_eq {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.heavy t h = ∑ u, ∑ v, repeated ((A.fiber u v).cyclic t h) := by
  simp_rw [ha.cyclic_entry ht h _ _ repeated (by decide)]
  unfold heavy heavyRow
  simp_rw [sum_comm (s := (univ : Finset β)) (t := (univ : Finset Bool))]
  rw [sum_comm]

theorem Deterministic.heavy_adjusted {A : Labeled α β} (ha : A.Deterministic)
    {t : ℕ} (ht : t < A.q) (h : Bool) :
    A.heavy t h = A.heavy (adjusted A.q t h) false := by
  rw [ha.heavy_eq ht, ha.heavy_eq (adjusted_lt ht h)]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  exact congrArg repeated (Block.cyclic_adjusted (A.fiber u v) t h)

theorem heavy_join_le {A : Labeled α β} (ha : A.Deterministic)
    (B : Labeled γ δ) {t : ℕ} (ht : t < A.q) (s : ℕ) (h : Bool)
    {b d : ℝ} (hb : ∀ z, (B.cyclic s z : ℝ) ≤ b) (hd : ∀ z, (B.heavy s z : ℝ) ≤ d) :
    ((A.join B).heavy (t + A.q*s) h : ℝ) ≤
      (A.heavy t h : ℝ) * b + (A.cyclic t h : ℝ) * d := by
  have H := Nat.cast_le (α := ℝ) |>.mpr (heavy_join ha B ht s h)
  refine H.trans ?_
  simp only [Block.cyclic, Nat.cast_sum] at hb
  simp only [heavy, Nat.cast_sum] at hd
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, heavy, Block.cyclic, sum_mul,
    ← sum_add_distrib]
  exact sum_le_sum fun z _ ↦
    add_le_add (mul_le_mul_of_nonneg_left (hb z) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (hd z) (Nat.cast_nonneg _))

/-- Simultaneous bounds with n common restricted positions and at most
r distinct graphs below the common cut. -/
structure Profile (A : Labeled α β) (ε : ℝ) (n r : ℕ) : Prop where
  det : A.Deterministic
  edge : A.EdgeBound ((2^16)^n)
  records : #A.graphs ≤ r
  flat : ∀ t < A.q, ∀ h,
    (1-ε)^n * A.mean ≤ (A.cyclic t h : ℝ) ∧
      (A.cyclic t h : ℝ) ≤ (1+ε)^n * A.mean
  repeats : ∀ t < A.q, ∀ h,
    (A.heavy t h : ℝ) ≤ n * ε * ((1+ε)^n * A.mean)

theorem profile_free {A : Labeled α β} (ε : ℝ)
    (hf : A.left = range A.q ∨ A.right = range A.q) (ha : A.FixedSide) :
    A.Profile ε 0 A.q where
  det := ha.deterministic
  edge := by simpa using ha.edgeBound
  records := A.card_graphs_le_radix
  flat t ht h := by simp [A.free_flat hf ht h]
  repeats t ht h := by simp [ha.heavy_eq_zero ht h]

/-- The ordinary (input-zero) finite-digit hypotheses extend to
both input states, including target zero. -/
theorem profile_restricted {A : Labeled α β} {ε₀ ε : ℝ} (h₀ : 0 ≤ ε₀) (hle : ε₀ ≤ ε)
    (ha : A.Deterministic)
    (he : ∀ t < A.q, ∀ e u v, A.entry t false e u v ≤ 2^16)
    (hf : ∀ t < A.q, |(A.cyclic t false : ℝ) - A.mean| ≤ ε₀ * A.mean)
    (hr : ∀ t < A.q, (A.heavy t false : ℝ) ≤ ε₀ * A.mean) :
    A.Profile ε 1 (#A.rows * (#A.rows * 2)) where
  det := ha
  edge := by simpa only [pow_one] using ha.edgeBound he
  records := A.card_graphs_le_rows
  flat t ht h := by
    rw [Block.cyclic_adjusted]
    have H := abs_le.mp (hf _ (adjusted_lt ht h))
    have hm := mul_le_mul_of_nonneg_right hle A.mean_nonneg
    simp only [pow_one]
    constructor <;> linarith
  repeats t ht h := by
    rw [ha.heavy_adjusted ht, Nat.cast_one, one_mul, pow_one]
    have hε := h₀.trans hle
    refine (hr _ (adjusted_lt ht h)).trans ?_
    exact mul_le_mul hle (le_mul_of_one_le_left A.mean_nonneg (by linarith))
      A.mean_nonneg hε

theorem Profile.join {A : Labeled α β} {B : Labeled γ δ}
    {ε : ℝ} {n m r s : ℕ} (ha : A.Profile ε n r) (hb : B.Profile ε m s)
    (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) : (A.join B).Profile ε (n+m) (r*s) where
  det := ha.det.join hb.det
  edge := by rw [pow_add]; exact ha.edge.join hb.edge ha.det
  records := (A.card_graphs_join B).trans (Nat.mul_le_mul ha.records hb.records)
  flat k hk h := by
    have ht := Nat.mod_lt k A.pos
    have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
      rw [Nat.mul_comm]
      exact hk)
    have H := A.toBlock.cyclic_join_between B.toBlock ht (k/A.q) h (hb.flat _ hs)
    rw [Nat.mod_add_div] at H
    have Hl := (mul_le_mul_of_nonneg_right (ha.flat _ ht h).1
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr h₁) m) B.mean_nonneg)).trans H.1
    have Hu := H.2.trans (mul_le_mul_of_nonneg_right (ha.flat _ ht h).2
      (mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1+ε) m) B.mean_nonneg))
    change (1-ε)^(n+m) * (A.toBlock.join B.toBlock).mean ≤ _ ∧
      _ ≤ (1+ε)^(n+m) * (A.toBlock.join B.toBlock).mean
    rw [Block.mean_join, pow_add, pow_add, mul_mul_mul_comm _ _ A.mean,
      mul_mul_mul_comm _ _ A.mean]
    exact ⟨Hl, Hu⟩
  repeats k hk h := by
    have ht := Nat.mod_lt k A.pos
    have hs : k / A.q < B.q := (Nat.div_lt_iff_lt_mul A.pos).mpr (by
      rw [Nat.mul_comm]
      exact hk)
    have H := heavy_join_le ha.det B ht (k/A.q) h
      (fun z ↦ (hb.flat _ hs z).2) (hb.repeats _ hs)
    rw [Nat.mod_add_div] at H
    have hB := mul_nonneg (pow_nonneg (by linarith : 0 ≤ 1+ε) m) B.mean_nonneg
    refine H.trans ((add_le_add
      (mul_le_mul_of_nonneg_right (ha.repeats _ ht h) hB)
      (mul_le_mul_of_nonneg_right (ha.flat _ ht h).2
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg m) h₀) hB))).trans_eq ?_)
    change _ = ((n+m : ℕ) : ℝ) * ε * ((1+ε)^(n+m) * (A.toBlock.join B.toBlock).mean)
    rw [Block.mean_join, pow_add, Nat.cast_add]
    ring

end Labeled
end Erdos66.Digit
