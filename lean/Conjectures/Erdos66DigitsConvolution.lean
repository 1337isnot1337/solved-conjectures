module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsConvolution.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsMean

/-! Uniform finite mean estimate for all target integers. Neither a
discontinuity in the support nor an exceptionally unbalanced carry split
requires deleting any target. -/

@[expose] public section

open Real Finset
open scoped Classical
noncomputable section

namespace Erdos66.Digit

theorem ideal_upper_all {c : ℝ} (hc : 0 < c) (n : ℕ) :
    ideal c n ≤ c * log ((n : ℝ)+2) := by
  by_cases hn : 2 ≤ n
  · exact ideal_upper hc hn
  · have h : ideal c n = 0 := by
      refine sum_eq_zero fun p hp ↦ ?_
      have hs := mem_antidiagonal.mp hp
      have hz : p.1 = 0 ∨ p.2 = 0 := by omega
      rcases hz with h | h <;> simp [h]
    rw [h]
    exact mul_nonneg hc.le (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))

theorem ideal_masked_upper {c : ℝ} (hc : 0 < c) (q : ℕ) (L R : Finset ℕ) (n : ℕ) :
    conv (masked q (range q) L (weight c)) (masked q (range q) R (weight c)) n ≤
      c * log ((n : ℝ)+2) := by
  refine le_trans ?_ (ideal_upper_all hc n)
  refine sum_le_sum fun p _ ↦ ?_
  unfold masked
  split_ifs <;> simp [mul_nonneg (weight_nonneg c p.1) (weight_nonneg c p.2)]

namespace Block

variable {A : Block} {k d d' a b i j : ℕ} {c ρ σ l u η : ℝ}

theorem Flat.conv_error (hA : A.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a) (hki : k ≤ i)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (n : ℕ) :
    |conv (masked A.q A.left (Ico a b) (sample c d ρ))
        (masked A.q A.right (Ico i j) (sample c d' σ)) n -
      conv (masked A.q (range A.q) (Ico a b) (weight c))
        (masked A.q (range A.q) (Ico i j) (weight c)) n| ≤
      (relError l u η + 2*u/k) * (c * log ((n:ℝ)+2)) := by
  let L := Ico a b
  let R := Ico i j
  let F := full A.q A.pos
  let s := n/A.q
  let t := n%A.q
  let P := fun x ↦ ¬(partner s x false ∈ R ↔ partner s x true ∈ R)
  let S := fun x ↦ A.row R s t x (sample c d ρ) (sample c d' σ)
  let I := fun x ↦ F.row R s t x (weight c) (weight c)
  have hR : ∀ y ∈ R, k ≤ y := fun _ hy ↦ hki.trans (mem_Ico.mp hy).1
  have hR' : ∀ y ∈ R, 0 < y := fun y hy ↦ (by omega : 0 < k).trans_le (hR y hy)
  have hn : t+A.q*s = n := Nat.mod_add_div _ _
  have ht : t < A.q := Nat.mod_lt _ A.pos
  have hS := A.conv_rows L R hR' (sample c d ρ) (sample c d' σ) ht s
  have hI := F.conv_rows L R hR' (weight c) (weight c) ht s
  change conv (masked A.q (range A.q) L (weight c)) (masked A.q (range A.q) R (weight c))
    (t+A.q*s) = ∑ x ∈ L, I x at hI
  rw [hn] at hS hI
  have hsum : (∑ x ∈ L, I x) ≤ c * log ((n:ℝ)+2) := hI.ge.trans (ideal_masked_upper hc _ _ _ _)
  have heps := relError_nonneg hA.lower hA.upper hη
  have hP : #(L.filter P) ≤ 2 := one_partner_card s i j (by omega) L
  have hpos : 0 ≤ cap c u k n := cap_nonneg hc.le (by linarith [hA.upper]) k n
  have hrow (x : ℕ) (hx : x ∈ L) :
      |S x - I x| ≤ relError l u η * I x + (if P x then cap c u k n else 0) := by
    have H := hA.row_error hc hk hη he (hka.trans (mem_Ico.mp hx).1) hR hd hd' s ht
    rw [hn] at H
    exact H
  rw [hS, hI, ← sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ L, |S x - I x| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ L, (relError l u η * I x + (if P x then cap c u k n else 0)) :=
      sum_le_sum hrow
    _ = relError l u η * (∑ x ∈ L, I x) + (#(L.filter P) : ℝ) * cap c u k n := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ relError l u η * (c * log ((n:ℝ)+2)) + 2 * cap c u k n :=
      add_le_add (mul_le_mul_of_nonneg_left hsum heps)
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hP) hpos)
    _ = _ := by unfold cap; ring

/-- In the notation of the manuscript d and d' are the two stage
rounding periods, both dividing the common cut A.q. -/
theorem Flat.cut_error (hA : A.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hka : k ≤ a) (hki : k ≤ i)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (n : ℕ) :
    |conv (cut (fun x ↦ if x % A.q ∈ A.left then sample c d ρ x else 0) (A.q*a) (A.q*b))
        (cut (fun y ↦ if y % A.q ∈ A.right then sample c d' σ y else 0) (A.q*i) (A.q*j)) n -
      conv (cut (weight c) (A.q*a) (A.q*b)) (cut (weight c) (A.q*i) (A.q*j)) n| ≤
      (relError l u η + 2*u/k) * (c * log ((n:ℝ)+2)) := by
  have H := hA.conv_error (b := b) (j := j) hc hk hη he hka hki hd hd' n
  rw [masked_full A.pos, masked_full A.pos, masked_Ico A.pos, masked_Ico A.pos] at H
  exact H

end Block

namespace Labeled

variable {α β : Type*} [Fintype α] [Fintype β]

theorem Profile.flatBlock {A : Labeled α β} {ε ρ σ : ℝ} {m r : ℕ} (ha : A.Profile ε m r)
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hmean : A.mean = A.q * (ρ*σ)) :
    A.toBlock.Flat ρ σ ((1-ε)^m) ((1+ε)^m) where
  left_pos := hρ
  right_pos := hσ
  mean_eq := hmean
  lower := pow_le_one₀ (sub_nonneg.mpr hε') (by linarith)
  upper := one_le_pow₀ (by linarith)
  estimate t ht := ha.flat t ht false

omit [Fintype α] [Fintype β] in
theorem densities (A : Labeled α β) :
    A.mean = A.q * (((#A.left : ℝ) / A.q) * ((#A.right : ℝ) / A.q)) := by
  have hq : (A.q : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast A.pos)
  unfold Block.mean
  field_simp

end Labeled
end Erdos66.Digit
