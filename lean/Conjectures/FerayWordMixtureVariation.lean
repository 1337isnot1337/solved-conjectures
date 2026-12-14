import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convexity and the exceptional-set bound for finite mixtures in Féray's word proof. -/

namespace FerayConjugatePowerWord.Mixture

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- A finite real atom law is nonnegative and has total mass one. -/
def IsAtomLaw (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Total variation in the probability convention of the written proof. -/
noncomputable def atomTV (p q : α → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

/-- Atom masses obtained by choosing an index uniformly and then drawing from its law. -/
noncomputable def averageAtom (p : ι → α → ℝ) (x : α) : ℝ := (∑ i, p i x) / Fintype.card ι

theorem averageAtom_isAtomLaw [Nonempty ι] {p : ι → α → ℝ} (hp : ∀ i, IsAtomLaw (p i)) :
    IsAtomLaw (averageAtom p) := by
  constructor
  · intro x
    exact div_nonneg (Finset.sum_nonneg fun i _ => (hp i).1 x) (Nat.cast_nonneg _)
  · simp only [averageAtom, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp [fun i => (hp i).2, Fintype.card_ne_zero]

/-- Nonnegativity and normalization imply the universal unit bound for two atom laws. -/
theorem atomTV_le_one {p q : α → ℝ} (hp : IsAtomLaw p) (hq : IsAtomLaw q) :
    atomTV p q ≤ 1 := by
  have hsum : (∑ x, |p x - q x|) ≤ ∑ x, (p x + q x) := by
    apply Finset.sum_le_sum
    intro x _
    exact abs_le.mpr ⟨by linarith [(hp.1 x)], by linarith [(hq.1 x)]⟩
  rw [Finset.sum_add_distrib, hp.2, hq.2] at hsum
  dsimp [atomTV]
  linarith

/-- The distance of the uniformly averaged atom masses is at most the mean distance. -/
theorem atomTV_average_le (p q : ι → α → ℝ) :
    atomTV (averageAtom p) (averageAtom q) ≤ (∑ i, atomTV (p i) (q i)) / Fintype.card ι := by
  have hterm (x : α) : |averageAtom p x - averageAtom q x| ≤
      (∑ i, |p i x - q i x|) / Fintype.card ι := by
    rw [averageAtom, averageAtom, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  calc
    atomTV (averageAtom p) (averageAtom q)
        ≤ (∑ x, (∑ i, |p i x - q i x|) / Fintype.card ι) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hterm x) (by norm_num)
    _ = (∑ i, atomTV (p i) (q i)) / Fintype.card ι := by
      simp only [atomTV, ← Finset.sum_div]
      rw [Finset.sum_comm]
      ring

/-- With error at most ε off the exceptional set, uniform mixing costs at most
ε plus the fraction of exceptional indices. -/
theorem uniform_mixture_tv_le [Nonempty ι] (p q : ι → α → ℝ) (bad : Finset ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hp : ∀ i, IsAtomLaw (p i)) (hq : ∀ i, IsAtomLaw (q i))
    (hgood : ∀ i ∉ bad, atomTV (p i) (q i) ≤ ε) :
    atomTV (averageAtom p) (averageAtom q) ≤ ε + bad.card / (Fintype.card ι : ℝ) := by
  classical
  have hpoint (i : ι) : atomTV (p i) (q i) ≤ ε + (if i ∈ bad then 1 else 0) := by
    by_cases hi : i ∈ bad
    · simp only [hi, ↓reduceIte]
      linarith [atomTV_le_one (hp i) (hq i)]
    · simpa [hi] using hgood i hi
  have hbad : (∑ i, if i ∈ bad then (1 : ℝ) else 0) = bad.card := by
    simp
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (atomTV_average_le p q).trans ?_
  calc
    (∑ i, atomTV (p i) (q i)) / Fintype.card ι
        ≤ (∑ i, (ε + if i ∈ bad then 1 else 0)) / Fintype.card ι :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpoint i) (Nat.cast_nonneg _)
    _ = ε + bad.card / (Fintype.card ι : ℝ) := by
      rw [Finset.sum_add_distrib, hbad, add_div]
      simp [hcard]

end FerayConjugatePowerWord.Mixture
