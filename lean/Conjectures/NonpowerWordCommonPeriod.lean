import Conjectures.NonpowerWordKernelPowers

/-! If two numbers of steps preserve a law, their greatest common divisor
also preserves it. The letter counts therefore reduce the phase ambiguity
without ever assuming that the word has a singly occurring letter. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {μ : Measure (ℕ → ℝ)} {a b : ℕ}

theorem InvariantPower.add (ha : InvariantPower μ a) (hb : InvariantPower μ b) :
    InvariantPower μ (a+b) := by
  intro F
  rw [Function.iterate_add_apply,ha,hb]

theorem InvariantPower.mul (ha : InvariantPower μ a) (d : ℕ) :
    InvariantPower μ (a*d) := by
  induction d with
  | zero => rw [mul_zero]; exact fun _ => rfl
  | succ d ih => rw [Nat.mul_succ]; exact ih.add ha

theorem InvariantPower.mod (ha : InvariantPower μ a) (hb : InvariantPower μ b) :
    InvariantPower μ (b % a) := by
  intro F
  have he := (ha.mul (b/a)) (splitMerge^[b%a] F)
  rw [← Function.iterate_add_apply,add_comm,Nat.mod_add_div] at he
  exact he.symm.trans (hb F)

theorem InvariantPower.gcd (ha : InvariantPower μ a) (hb : InvariantPower μ b) :
    InvariantPower μ (Nat.gcd a b) := by
  induction a, b using Nat.gcd.induction with
  | H0 n => rwa [Nat.gcd_zero_left]
  | H1 m n _ ih => rw [Nat.gcd_rec]; exact ih (ha.mod hb) ha

variable {n : ℕ} [NeZero n] {w : Fin n → Bool}

def letterPeriod (w : Fin n → Bool) := Nat.gcd (occurrences w false n) (occurrences w true n)

theorem letterPeriod_pos (w : Fin n → Bool) : 0 < letterPeriod w := by
  cases he : w 0 with
  | false => exact Nat.gcd_pos_of_pos_left _ (occurrences_positive he)
  | true => exact Nat.gcd_pos_of_pos_right _ (occurrences_positive he)

theorem rankLaw_period (hw : NonPower w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hl : RankLaw w φ μ) : InvariantPower μ (letterPeriod w) :=
  (rankLaw_power hw hφ hl false).gcd (rankLaw_power hw hφ hl true)

theorem rankLaw_coprime (hw : NonPower w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (hl : RankLaw w φ μ) (hc : Nat.Coprime (occurrences w false n) (occurrences w true n)) :
    InvariantPower μ 1 :=
  hc.gcd_eq_one ▸ (show InvariantPower μ (Nat.gcd (occurrences w false n)
    (occurrences w true n)) from rankLaw_period hw hφ hl)

/-- Word-free remaining target, with the exact period kept explicit. -/
def UniquePowerLaw (r : ℕ) :=
  ∀ μ : ProbabilityMeasure (ℕ → ℝ), (∀ᵐ x ∂(μ : Measure (ℕ → ℝ)), massPartition x) →
    InvariantPower μ r → UniformStickLaw μ

theorem identification_of_unique (h : UniquePowerLaw (letterPeriod w)) :
    IdentifiesRankLaw w :=
  fun _ hd μ hm hl hs => h μ hm
    ((power_of_switched hd hl (hs false)).gcd (power_of_switched hd hl (hs true)))

theorem both_limits_of_unique (hw : NonPower w) (h : UniquePowerLaw (letterPeriod w)) :
    RankedLimit w ∧ ∀ t : ℝ,
      Tendsto (wordMark w (atMost t)) atTop (𝓝 (min 1 (max 0 t))) :=
  both_limits_of_identification hw (identification_of_unique h)

end
end FerayNonpower
