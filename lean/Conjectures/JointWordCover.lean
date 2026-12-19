import Conjectures.JointWordEntropy

/-! Equality in the twofold entropy bound for the signed phase lists. -/

namespace FerayNonpower.Joint

open Finset
open scoped Classical
noncomputable section

variable {I C A : Type*} [Fintype I] [Fintype C]
variable {p : (I → C) → ℝ}

private def twice (S : A → Finset I) (l : Finset A) : Finset I :=
  univ.filter fun i => 2 ≤ (l.filter fun a => i ∈ S a).card

private theorem twice_insert (S : A → Finset I) (l : Finset A) {a : A} (ha : a ∉ l) :
    twice S (insert a l) = twice S l ∪ (S a ∩ l.biUnion S) := by
  ext i
  have he : i ∈ l.biUnion S ↔ 0 < (l.filter fun b => i ∈ S b).card := by
    simp [card_pos, Finset.Nonempty]
  have hn : a ∉ l.filter (fun b => i ∈ S b) := fun h => ha (mem_filter.mp h).1
  simp only [twice, mem_filter, mem_univ, true_and, mem_union, mem_inter, he, filter_insert]
  split
  · next hi => rw [card_insert_of_notMem hn, and_iff_right hi]; omega
  · next hi => simp [hi]

private theorem layers (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x)
    (S : A → Finset I) (l : Finset A) :
    projectedEntropy p (l.biUnion S) + projectedEntropy p (twice S l) ≤
      ∑ a ∈ l, projectedEntropy p (S a) := by
  induction l using Finset.induction_on with
  | empty => simp [twice, projectedEntropy, cylinder_empty hp]
  | @insert a l ha ih =>
    rw [biUnion_insert, twice_insert S l ha, sum_insert ha]
    have h₁ := projected_submodular h (S a) (l.biUnion S)
    have h₂ := projected_submodular h (twice S l) (S a ∩ l.biUnion S)
    have h₃ := projected_nonnegative hp h (twice S l ∩ (S a ∩ l.biUnion S))
    linarith only [ih,h₁,h₂,h₃]

variable [Fintype A]

/-- Every phase occurs twice, in two distinct indexed lists. The lists themselves
can be equal, as for an isolated circuit consisting of a single letter. -/
def Twofold (S : A → Finset I) : Prop :=
  ∀ i, (univ.filter fun a => i ∈ S a).card = 2

omit [Fintype I] in
private theorem erase_count {S : A → Finset I} (hs : Twofold S) (a : A) (i : I) :
    ((univ.erase a).filter (fun b => i ∈ S b)).card = if i ∈ S a then 1 else 2 := by
  rw [filter_erase]
  split
  · next hi => rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ a,hi⟩), hs]
  · next hi =>
      have ha : a ∉ univ.filter (fun b => i ∈ S b) := fun h => hi (mem_filter.mp h).2
      rw [erase_eq_of_notMem ha, hs]

/-- A quantitative bound, keeping the independence deficit of any one list.
After removing this list, each phase remains at least once, and exactly the
phases outside the removed list remain twice. -/
theorem cover_deficit (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x)
    {S : A → Finset I} (hs : Twofold S) (a : A) :
    2 * projectedEntropy p univ + deficit p (fun i => decide (i ∈ S a)) ≤
      ∑ b, projectedEntropy p (S b) := by
  have ho : (univ.erase a).biUnion S = univ := by
    ext i
    have ht : 0 < ((univ.erase a).filter (fun b => i ∈ S b)).card := by
      rw [erase_count hs]
      split <;> decide
    obtain ⟨b,hb⟩ := card_pos.mp ht
    exact iff_of_true (mem_biUnion.mpr ⟨b, mem_filter.mp hb⟩) (mem_univ _)
  have ht : twice S (univ.erase a) = univ.filter (fun i => decide (i ∈ S a) = false) := by
    ext i
    simp only [twice, mem_filter, mem_univ, true_and, erase_count hs, decide_eq_false_iff_not]
    by_cases hi : i ∈ S a <;> simp [hi]
  have hs₀ : univ.filter (fun i => decide (i ∈ S a) = true) = S a := by ext; simp
  have hb := layers hp h S (univ.erase a)
  rw [ho, ht] at hb
  unfold deficit
  rw [hs₀, ← sum_erase_add _ (fun b => projectedEntropy p (S b)) (mem_univ a)]
  linarith only [hb]

/-- The signed phase argument only needs the upper bound from counting. -/
theorem factors_of_cover (hp : totalMass p = 1) (h : ∀ x, 0 ≤ p x)
    {S : A → Finset I} (hs : Twofold S)
    (hc : ∑ b, projectedEntropy p (S b) ≤ 2 * projectedEntropy p univ) (a : A) :
    Factors p (fun i => decide (i ∈ S a)) := by
  apply factors_of_zero hp h
  exact le_antisymm (by linarith only [cover_deficit hp h hs a,hc]) (deficit_nonneg hp h _)

end
end FerayNonpower.Joint
