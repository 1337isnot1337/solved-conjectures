import Conjectures.FerayWordLowModes

/-! A fixed exponent suffices after removing the first and second ranks.
On typical representatives one sixth for each character leaves two thirds
of the reciprocal dimension after taking the product. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- The remaining characters are specified by their functions. No partition
classification is built into the Lean index. -/
def higherMode (i : IrredChar (S n)) : Prop :=
  1 < Module.finrank ℂ i.rep ∧ ¬ firstMatch i ∧ ¬ quadraticMatch i

def higherWeight (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : IrredChar (S n) => higherMode i),
    (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ)

/-- Only the two classes in a typical conditional product are tested. -/
def sixthBound (n : ℕ) : Prop :=
  ∀ i : IrredChar (S n), higherMode i → ∀ c ∈ typical n,
    ‖i.val (c^2)‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) ∧
    ‖i.val c‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ)

private theorem product_sixth_bound {a b d : ℝ} (hd : 0 < d)
    (hb₀ : 0 ≤ b)
    (ha : a ≤ d ^ (1/6 : ℝ)) (hb : b ≤ d ^ (1/6 : ℝ)) :
    a * b / d ≤ d ^ (-(2/3) : ℝ) := by
  have h := mul_le_mul ha hb hb₀ (Real.rpow_nonneg hd.le _)
  apply (div_le_div_of_nonneg_right h hd.le).trans_eq
  rw [← Real.rpow_add hd, ← Real.rpow_sub_one hd.ne']
  congr 1
  norm_num

theorem higher_moment_le_of_sixth (hn : 2 ≤ n) {i : IrredChar (S n)}
    (hi : higherMode i) (h : ∀ c ∈ typical n,
      ‖i.val (c^2)‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) ∧
      ‖i.val c‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ)) :
    ‖characterMoment typicalResidual i‖ ≤
      (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ) := by
  apply (moment_norm_le_average hn hi.2.1 hi.1).trans
  let d := (Module.finrank ℂ i.rep : ℝ)
  have hd : 0 < d := by
    have h₁ := hi.1
    unfold d
    positivity
  have hcard : ((typical n).card : ℝ) ≤ Fintype.card (S n) := by
    exact_mod_cast (Finset.card_le_univ (typical n))
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (S n))).mpr
  calc
    _ ≤ ∑ _ ∈ typical n, d ^ (-(2/3) : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨ha, hb⟩ := h c hc
      exact product_sixth_bound hd (norm_nonneg _) ha hb
    _ = d ^ (-(2/3) : ℝ) * (typical n).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (Real.rpow_nonneg hd.le _)

theorem higher_moment_le (hn : 2 ≤ n) (h : sixthBound n) {i : IrredChar (S n)}
    (hi : higherMode i) :
    ‖characterMoment typicalResidual i‖ ≤
      (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ) :=
  higher_moment_le_of_sixth hn hi (h i hi)

/-- On higher modes alone, the same published growth hypothesis as in the
mixing reduction eventually supplies the fixed one-sixth exponent. -/
theorem eventually_sixthBound (A : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ i : IrredChar (S n), higherMode i → ∀ g : S n,
      ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n)) :
    ∀ᶠ n : ℕ in atTop, sixthBound n := by
  let K : ℝ := 8 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [hchar, eventually_loglog_ratio_le (Real.log K + A) (b := 1/6) (by norm_num),
    eventually_ge_atTop 2] with n hc hratio hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  intro i hi c htyp
  have hd : (1 : ℝ) ≤ Module.finrank ℂ i.rep := by exact_mod_cast hi.1.le
  have hbound (g : S n) (hg : (cycleCount g : ℝ) ≤ 8 * Real.logb 2 n) :
      ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) := by
    have he : 8 * Real.logb 2 n = K * Real.log n := by rw [Real.logb]; dsimp [K]; ring
    have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid g)) := ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have hcnt : 0 < cycleCount g := Nat.card_pos
    have hg' := Real.log_le_log (by exact_mod_cast hcnt : (0 : ℝ) < cycleCount g)
      (hg.trans_eq he)
    rw [Real.log_mul hK.ne' hl.ne'] at hg'
    apply (hc i hi g).trans
    apply Real.rpow_le_rpow_of_exponent_le hd
    apply le_trans _ hratio
    apply div_le_div_of_nonneg_right _ hl.le
    linarith
  have he : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by
    simpa [typical, exceptional] using htyp
  have hs : (cycleCount (c ^ 2) : ℝ) ≤ 2 * cycleCount c := by exact_mod_cast cycleCount_square_le c
  constructor <;> apply hbound <;> linarith [Nat.cast_nonneg (α := ℝ) (cycleCount c)]

end
end FerayConjugatePowerWord.Mixture
