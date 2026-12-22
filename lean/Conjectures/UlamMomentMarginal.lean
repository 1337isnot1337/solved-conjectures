import Conjectures.UlamMomentProduct

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {S X I : Type} [Fintype S] [Fintype X] [Fintype I]

variable [DecidableEq I]

theorem give {a : S → ℝ} {h : S → I → X → ℝ} {P : (I → X) → Prop}
    (ha : ∀ s, 0 ≤ a s) (hh : ∀ s i x, 0 ≤ h s i x)
    (ok : ∀ s v, 0 < a s → (∀ i, 0 < h s i (v i)) → P v)
    (B : I → Finset X)
    (lt : (∑ i, ∑ x ∈ B i, Marginal a h i x) < Total a h) :
    ∃ v, P v ∧ ∀ i, v i ∉ B i := by
  let L (s : S) (i : I) := a s * (∏ j ∈ univ.erase i, ∑ y, h s j y)
  have lp (s : S) (i : I) : 0 ≤ L s i := mul_nonneg (ha s)
    (prod_nonneg fun j _ => sum_nonneg fun x _ => hh s j x)
  have split : (∑ i, ∑ x ∈ B i, Marginal a h i x) =
      ∑ s, ∑ i, L s i * ∑ x ∈ B i, h s i x := by
    rw [sum_comm (f := fun s i => L s i * ∑ x ∈ B i, h s i x)]
    refine sum_congr rfl fun i _ => ?_
    simp only [Marginal, L, Finset.mul_sum]
    exact sum_comm
  rw [split, Total] at lt
  obtain ⟨s,_,good⟩ := exists_lt_of_sum_lt lt
  have pos (i : I) : 0 ≤ L s i * ∑ x ∈ B i, h s i x :=
    mul_nonneg (lp s i) (sum_nonneg fun x _ => hh s i x)
  have p : 0 < a s := by
    refine (ha s).lt_of_ne ?_
    intro bad
    rw [← bad,zero_mul] at good
    exact (not_lt.mpr (sum_nonneg fun i _ => pos i)) good
  have choose_one (i : I) : ∃ x, 0 < h s i x ∧ x ∉ B i := by
    by_contra! n
    have e : (∑ x ∈ B i, h s i x) = ∑ x, h s i x := by
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      exact le_antisymm (le_of_not_gt fun t => hx (n x t)) (hh _ _ _)
    have low := (single_le_sum (fun j _ => pos j) (mem_univ i)).trans_lt good
    unfold L at low
    rw [e, mul_assoc,
      prod_erase_mul _ _ (mem_univ i)] at low
    exact lt_irrefl _ low
  choose v hp nf using choose_one
  exact ⟨v, ok s v p hp, nf⟩

end
end Ulam.Moment
