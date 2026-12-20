import Conjectures.ABSSPartImages

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V] [DecidableEq ι]
    {T : Finset ι} {X : ι → V} {S : ι → Finset V} {L : V → V → Prop}
    {b c D q : ℝ}

structure Tests (T : Finset ι) (X : ι → V) (S : ι → Finset V) (b c D : ℝ) : Prop where
  sizes : ∀ i ∈ T, b ≤ vol (S i) ∧ vol (insert (X i) (S i)) ≤ c
  count : vol T ≤ Fintype.card V * D
  load : ∀ x, vol (T.filter fun i => x ∈ insert (X i) (S i)) ≤ c * D

omit [DecidableEq ι] in
theorem tests_local (T : Finset ι) (X : ι → V) (S : ι → Finset V) (L : V → V → Prop) (q : ℝ) :
    Local T (fun i => insert (X i) (S i)) (fun i => bad q L (X i) (S i)) := by
  intro i _ σ h τ m
  have e := mem_block.mp m
  have eq : partners L (X i) (S i) τ = partners L (X i) (S i) σ := by
    refine filter_congr ?_
    intro y hy
    rw [e _ (mem_insert_self ..),e _ (mem_insert_of_mem hy)]
  exact mem_filter.mpr ⟨mem_univ _,by rw [eq]; exact (mem_filter.mp h).2⟩

omit [DecidableEq ι] in
theorem Tests.positions (s : Tests T X S b c D) (hn : 5 ≤ Fintype.card V)
    (nq : 0 ≤ q) (high : q ≤ 1) (a : cap L q) (x : V) :
    (∑ i ∈ T, if x ∈ insert (X i) (S i) then vol (bad q L (X i) (S i)) else 0) ≤
      c * D * (risk q b * Fintype.card (Perm V)) := by
  rw [← sum_filter]
  refine (sum_le_sum fun i m => unconditioned hn nq high a
    (s.sizes i (mem_filter.mp m).1).1 (X i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (s.load _) (by unfold risk; positivity)

omit [DecidableEq ι] in
theorem Tests.images (s : Tests T X S b c D) (hn : 5 ≤ Fintype.card V)
    (nq : 0 ≤ q) (high : q ≤ 1) (a : cap L q) (x : V) (hc : 0 ≤ c) :
    (∑ i ∈ T, vol ((bad q L (X i) (S i)).filter fun σ : Perm V =>
      x ∈ (insert (X i) (S i)).image σ)) ≤ c * D * (risk q b * Fintype.card (Perm V)) := by
  have h (i) (m : i ∈ T) := (label_tail hn nq high a (s.sizes i m).1 (X i) x
    (insert (X i) (S i))).trans (mul_le_mul_of_nonneg_right (s.sizes i m).2
      (by unfold risk; positivity))
  have n0 : (0:ℝ) < Fintype.card V := by exact_mod_cast (show 0 < Fintype.card V by omega)
  apply le_of_mul_le_mul_right _ n0
  rw [sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right s.count (by unfold risk; positivity)).trans ?_
  exact le_of_eq (by ring)
end
end ABSS.Part
