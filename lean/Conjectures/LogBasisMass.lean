import Conjectures.Erdos66Bernoulli

/-!
A finite coupling argument for the two additional one-sided conclusions of
the logarithmic basis theorem. A Bernoulli selection with larger parameters
dominates one with smaller parameters. The comparison works for two different
events related by inclusion of their arguments.
-/

namespace LogBasis
open Finset Erdos66
open scoped Classical
noncomputable section

variable {V : Type*}

private theorem coin (v : V) (p : V → ℝ) (f : Finset V → ℝ) :
    bernoulliMean {v} p f = (1-p v) * f ∅ + p v * f {v} := by
  have h : ({v} : Finset V).powerset = {∅, {v}} := by
    change (insert v (∅ : Finset V)).powerset = _
    rw [powerset_insert]
    simp
  simp [bernoulliMean, bernoulliWeight, h]

private theorem split (U : Finset V) (v : V) (hv : v ∉ U)
    (p : V → ℝ) (f : Finset V → ℝ) :
    bernoulliMean (insert v U) p f =
      (1-p v) * bernoulliMean U p f +
        p v * bernoulliMean U p (fun X => f (insert v X)) := by
  rw [← singleton_union, bernoulli_split p (disjoint_singleton_left.mpr hv), coin]
  simp only [empty_union, singleton_union]

theorem compare {U : Finset V} {p q : V → ℝ}
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) (hq : ∀ v ∈ U, q v ∈ Set.Icc 0 1)
    (hpq : ∀ v ∈ U, p v ≤ q v) (f g : Finset V → ℝ)
    (h : ∀ X Y, X ⊆ Y → f X ≤ g Y) : bernoulliMean U p f ≤ bernoulliMean U q g := by
  induction U using Finset.induction_on generalizing f g with
  | empty => simpa [bernoulliMean, bernoulliWeight] using h ∅ ∅ Subset.rfl
  | @insert v U hv ih =>
    rw [split U v hv, split U v hv]
    have ih' := ih (fun x hx => hp x (mem_insert_of_mem hx))
      (fun x hx => hq x (mem_insert_of_mem hx)) (fun x hx => hpq x (mem_insert_of_mem hx))
    have h00 := ih' f g h
    have h01 := ih' f (fun X => g (insert v X)) (fun X Y hxy => h X _ (hxy.trans (subset_insert _ _)))
    have h11 := ih' (fun X => f (insert v X)) (fun Y => g (insert v Y))
      (fun X Y hxy => h _ _ (insert_subset_insert v hxy))
    have u := mem_insert_self v U
    linarith only [mul_le_mul_of_nonneg_left h00 (sub_nonneg.mpr (hq v u).2),
      mul_le_mul_of_nonneg_left h01 (sub_nonneg.mpr (hpq v u)),
      mul_le_mul_of_nonneg_left h11 (hp v u).1]

private theorem mass_eq (U : Finset V) (p : V → ℝ) (E : Finset V → Prop) :
    eventMass U.powerset (bernoulliWeight U p) E =
      bernoulliMean U p (fun X => if E X then 1 else 0) := by
  simp only [bernoulliMean, eventMass, sum_filter, mul_ite, mul_one, mul_zero]

/-- Both orientations are needed, since we approach a limit from either side. -/
def Along {α : Type*} [LE α] (up : Bool) (x y : α) : Prop :=
  if up then x ≤ y else y ≤ x

theorem mass_le {U : Finset V} {p q : V → ℝ} {up : Bool}
    (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 1) (hq : ∀ v ∈ U, q v ∈ Set.Icc 0 1)
    (hpq : ∀ v ∈ U, Along up (p v) (q v))
    {E F : Finset V → Prop} (h : ∀ X Y, Along up X Y → F Y → E X) :
    eventMass U.powerset (bernoulliWeight U q) F ≤
      eventMass U.powerset (bernoulliWeight U p) E := by
  rw [mass_eq, mass_eq]
  cases up with
  | false =>
    refine compare hq hp (fun v hv => hpq v hv) _ _ ?_
    intro X Y hxy
    have h' : F X → E Y := h Y X hxy
    by_cases ht : F X
    · simp only [ht, h' ht, ↓reduceIte, le_refl]
    · split_ifs <;> simp_all
  | true =>
    let f := fun X => if E X then (1 : ℝ) else 0
    let g := fun X => if F X then (1 : ℝ) else 0
    have hc := compare hp hq (fun v hv => hpq v hv) (fun X => -f X) (fun X => -g X) (by
      intro X Y hxy
      have h' : F Y → E X := h X Y hxy
      apply neg_le_neg
      unfold f g
      by_cases ht : F Y
      · simp [ht, h' ht]
      · split_ifs <;> simp_all)
    simpa only [bernoulliMean, mul_neg, sum_neg_distrib, neg_le_neg_iff, f, g] using hc

end
end LogBasis
