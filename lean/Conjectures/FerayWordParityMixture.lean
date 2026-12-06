import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.SetTheory.Cardinal.Finite

/-! Recover the uniform permutation law by averaging uniform laws on sign fibers. -/

namespace FerayConjugatePowerWord.Mixture

local notation "S" n => Equiv.Perm (Fin n)

variable {n : ℕ}

/-- The probability of `z` under the uniform law on the permutations with the sign of `c`. -/
noncomputable def parityAtom (c z : S n) : ℝ :=
  if z.sign = c.sign then 1 / ((Equiv.Perm.ofSign c.sign : Finset (S n)).card : ℝ) else 0

theorem parityAtom_nonneg (c z : S n) : 0 ≤ parityAtom c z := by
  unfold parityAtom
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

/-- Each sign fiber used here contains its representative, even for degrees zero and one. -/
theorem sum_parityAtom (c : S n) : (∑ z : S n, parityAtom c z) = 1 := by
  have hc : (Equiv.Perm.ofSign c.sign : Finset (S n)).Nonempty :=
    ⟨c, Equiv.Perm.mem_ofSign.mpr rfl⟩
  have hcard : ((Equiv.Perm.ofSign c.sign : Finset (S n)).card : ℝ) ≠ 0 := by
    exact_mod_cast hc.card_pos.ne'
  simp only [parityAtom, ← Finset.sum_filter]
  change (∑ _ ∈ (Equiv.Perm.ofSign c.sign : Finset (S n)),
    1 / ((Equiv.Perm.ofSign c.sign : Finset (S n)).card : ℝ)) = 1
  simp [nsmul_eq_mul, hcard]

/-- All representatives contributing to an atom have exactly the same sign fiber. -/
private theorem parityAtom_symm (c z : S n) : parityAtom c z = parityAtom z c := by
  by_cases h : c.sign = z.sign
  · simp [parityAtom, h]
  · simp [parityAtom, h, Ne.symm h]

/-- The representative-weighted mixture is uniform on the entire symmetric group. -/
theorem parity_representative_mixture (z : S n) :
    (∑ c : S n, parityAtom c z) / (Nat.card (S n) : ℝ) = 1 / (Nat.card (S n) : ℝ) := by
  simp_rw [fun c => parityAtom_symm c z]
  rw [sum_parityAtom]

end FerayConjugatePowerWord.Mixture
