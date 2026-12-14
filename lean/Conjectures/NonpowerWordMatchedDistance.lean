import Conjectures.NonpowerWordMatched

/-! Adding the same parts cannot increase the largest coordinate gap.
Separated ranks therefore force a cut of a dominant part to leave
both residual lists spread over more than one piece. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {m x y : Parts} {δ t a b z : ℝ}

theorem ordered_bound (h : NonnegativeParts x) (i : ℕ) : orderedParts x i ≤ x.sum := by
  by_cases hi : i < x.card
  · exact h.bound (ordered_mem h hi)
  rw [(ordered_data h).2.2.1 i (not_lt.mp hi)]
  exact h.mass

theorem ordered_near (hx : NonnegativeParts x) (hy : NonnegativeParts y)
    (h1 : x.sum ≤ δ) (h2 : y.sum ≤ δ) :
    ∀ i, |orderedParts x i - orderedParts y i| ≤ δ := by
  intro i
  rw [abs_le]
  have h3 := (ordered_bound hx i).trans h1
  have h4 := (ordered_bound hy i).trans h2
  constructor <;> linarith [(ordered_data hx).1 i,(ordered_data hy).1 i]

theorem add_common (hm : NonnegativeParts m) (hx : NonnegativeParts x) (hy : NonnegativeParts y)
    (hδ : 0 ≤ δ) (h : ∀ i, |orderedParts x i - orderedParts y i| ≤ δ) :
    ∀ i, |orderedParts (m+x) i - orderedParts (m+y) i| ≤ δ := by
  induction m using Multiset.induction_on with
  | empty => simpa using h
  | @cons a m ih =>
    have hm' : NonnegativeParts m := fun b hb => hm b (Multiset.mem_cons_of_mem hb)
    rw [Multiset.cons_add,Multiset.cons_add,ordered_cons (hm'.add hx),ordered_cons (hm'.add hy)]
    exact insert_close (ih hm') (by simpa using hδ)

theorem Matched.far_mass (h : Matched m x y) (hδ : 0 ≤ δ) (hf : far δ m x y) :
    δ < x.sum := by
  by_contra! hn
  exact hf (add_common h.common h.left h.right hδ
    (ordered_near h.left h.right hn (h.equal.symm.le.trans hn)))

theorem Matched.far_pair (h : Matched m x y) (hδ : 0 ≤ δ) (hf : far δ m x y)
    (ha : a ∈ x) (hb : b ∈ y) (hl : x.sum - δ ≤ a) : b ≤ y.sum - δ := by
  by_contra! hr
  apply hf
  apply add_common h.common h.left h.right hδ
  have hc := ordered_near (h.left.erase a) (h.right.erase b)
    (show (x.erase a).sum ≤ δ by rw [erase_total ha]; linarith)
    (show (y.erase b).sum ≤ δ by rw [erase_total hb]; linarith)
  have hab : |a-b| ≤ δ := by
    rw [abs_le]
    constructor <;> linarith [h.left.bound ha,h.right.bound hb,h.equal]
  have ht := insert_close hc hab
  rwa [← ordered_cons (h.left.erase a),← ordered_cons (h.right.erase b),
    Multiset.cons_erase ha,Multiset.cons_erase hb] at ht

theorem partsSplit_sum (ha : a ∈ x) (z : ℝ) : (partsSplit x a z).sum = x.sum := by
  rw [partsSplit,Multiset.sum_cons,Multiset.sum_cons,erase_total ha]
  ring

theorem Matched.spread_split (h : Matched m x y) (ht : 0 < t) (hd : 4*t ≤ δ)
    (hf : far δ m x y) (ha : a ∈ x) (hg : x.sum - t ≤ a)
    (hz : z ∈ Set.Icc (x.sum - 3*t) (x.sum - 2*t)) :
    spread t (partsSplit x a z) y := by
  have hu := h.far_mass (by linarith) hf
  have hl := hz.1
  have hr := hz.2
  have hh := h.left.bound ha
  rw [spread,partsSplit_sum ha]
  refine ⟨by linarith,?_,fun b hb => ?_⟩
  · intro b hb
    simp only [partsSplit,Multiset.mem_cons] at hb
    rcases hb with rfl|rfl|hb
    · linarith
    · linarith
    have h' := (h.left.erase a).bound hb
    rw [erase_total ha] at h'
    linarith
  exact (h.far_pair (by linarith) hf ha hb (by linarith)).trans (by linarith)


end
end FerayNonpower
