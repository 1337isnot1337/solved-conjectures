import Conjectures.ABSSFlowEvents

/-! Independent group draws. Two tests can interact only when their read sets meet. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

open ABSS.Flow

variable {V T : Type} [Fintype V] [DecidableEq V] [Fintype T]
  {π : V → T → ℝ} {cost D : ℝ}

theorem simultaneous (nn : ∀ z s, 0 ≤ π z s) (one : ∀ z, ∑ s, π z s = 1)
    (read : V → Finset V) (self : ∀ i, i ∈ read i)
    (sym : ∀ i j, i ∈ read j → j ∈ read i)
    (degree : ∀ i, ((read i).card:ℝ) ≤ D) (nd : 0 ≤ D)
    (bad : V → (V → T) → Prop)
    (loc : ∀ i ω η, (∀ j ∈ read i, ω j = η j) → (bad i ω ↔ bad i η))
    (rare : ∀ i, chance (law π) (bad i) ≤ cost) (nc : 0 ≤ cost)
    (limit : 4 * D^2 * cost ≤ 1) :
    ∃ ω, (∀ z, π z (ω z) ≠ 0) ∧ ∀ i, ¬bad i ω := by
  let N (i : V) := (read i).biUnion read
  have me (i) : i ∈ N i := mem_biUnion.mpr ⟨i,self _,self _⟩
  have bound (i) : ∑ _ ∈ N i, cost ≤ 1/4 := by
    have size : ((N i).card:ℝ) ≤ D^2 := calc
      _ ≤ ((∑ j ∈ read i, (read j).card:ℕ):ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ _ ∈ read i, D := by rw [Nat.cast_sum]; exact sum_le_sum fun j _ => degree j
      _ = ((read i).card:ℝ) * D := by rw [sum_const,nsmul_eq_mul]
      _ ≤ D^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (degree i) nd
    rw [sum_const,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_right size nc]
  have h := law_nonneg nn
  have indep (i) (A : Finset V) (d : Disjoint A (N i)) :
      chance (law π) (fun ω => bad i ω ∧ avoid bad A ω) ≤
        cost * chance (law π) (avoid bad A) := by
    refine (law_independent one (read i) _ _ (loc i) ?_).trans_le
      (mul_le_mul_of_nonneg_right (rare i) (chance_nonneg h _))
    intro x y e
    have eq (j) (hj : j ∈ A) : bad j x ↔ bad j y := by
      refine loc j _ _ (fun k hk => e k ?_)
      exact fun hi => disjoint_left.mp d hj (mem_biUnion.mpr ⟨k,hi,sym _ _ hk⟩)
    exact ⟨fun b j hj => (eq j hj).not.mp (b j hj),
      fun b j hj => (eq j hj).not.mpr (b j hj)⟩
  obtain ⟨ω,pos,ok⟩ := local_lemma (law_sum one) h N (cost:=fun _ => cost)
    (fun _ => nc) bound indep me
  exact ⟨ω,fun z hz => pos.ne' (prod_eq_zero (mem_univ z) hz),ok⟩

end
end ABSS.Label
