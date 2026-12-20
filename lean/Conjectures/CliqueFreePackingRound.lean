import Conjectures.CliqueFreePackingRectangleUnion
import Conjectures.CliqueFreePackingUniform

/-!
# One flag distribution for the resource and rectangle tests

The baseline chosen for each multiplier is the same at every
occurrence of a cell. The local rate and support counts also include
its own drop flag. No simultaneous choice of a good outcome is made here.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I A : Type} {U L τ P μ Λ H θ p E : ℝ}

private theorem count_touching {R : Finset I} {J : I → Finset A} (hP : 1 ≤ P)
    (hJ : ∀ a, readsCount R J a ≤ P) (a : A ⊕ I) :
    readsCount R (Adjustment.touching J) a ≤ P := by
  cases a with
  | inl a => simpa only [readsCount,Adjustment.touching,inl_mem_disjSum] using hJ a
  | inr j =>
    have h : (R.filter (fun i => j = i)).card ≤ 1 := by
      refine card_le_one.mpr fun i hi i' hi' => ?_
      exact (mem_filter.mp hi).2.symm.trans (mem_filter.mp hi').2
    simp only [readsCount,Adjustment.touching,inr_mem_disjSum,mem_singleton]
    exact le_trans (by exact_mod_cast h) hP

section Trial
variable [Fintype I] [Fintype A] [DecidableEq I] [DecidableEq A]

structure Trial (d : Adjustment I A) (J : I → Finset A) (b : I → ℝ) (U L τ : ℝ) : Prop where
  moments : Moments d τ (17*U^2*(τ*L)^2) (44*U^2*(τ*L)^2)
    (law (d.probability τ)) (d.realized J b)
  bounded : ∀ i z, d.realized J b i z ≤ 2*U
  nonneg : ∀ a, 0 ≤ d.probability τ a
  prob_le : ∀ a, d.probability τ a ≤ 1
  touched : ∀ i, ∑ a ∈ Adjustment.touching J i, d.probability τ a ≤ τ*L

theorem exists_trial (d : Adjustment I A) (J : I → Finset A)
    (off : ∀ i a, a ∉ J i → d.mult a i = 1) (covered : ∀ a, ∃ i, a ∈ J i)
    (rate : ∀ i, d.drop i + ∑ a ∈ J i, d.rate a ≤ L)
    (upper : ∀ a i, d.mult a i ≤ U) (hU : 1 ≤ U) (hτ : 0 ≤ τ)
    (small : 4*U*(τ*L) ≤ 1) :
    ∃ b : I → ℝ, Trial d J b U L τ := by
  obtain ⟨b,hb,hm⟩ := adjustment_moments d J off covered rate upper hU hτ small
  have hq (a) : 0 ≤ d.probability τ a := by
    cases a with
    | inl a => exact mul_nonneg hτ (d.rate_nonneg a)
    | inr i => exact mul_nonneg hτ (d.drop_nonneg i)
  have ht (i) : ∑ a ∈ Adjustment.touching J i, d.probability τ a ≤ τ*L := by
    rw [Adjustment.touching,sum_disjSum,sum_singleton]
    simp only [Adjustment.probability,← mul_sum,← mul_add]
    rw [add_comm]
    exact mul_le_mul_of_nonneg_left (rate i) hτ
  refine ⟨b,hm,hb,hq,?_,ht⟩
  intro a
  obtain ⟨i,hi⟩ : ∃ i, a ∈ Adjustment.touching J i := by
    cases a with
    | inl a =>
      obtain ⟨i,hi⟩ := covered a
      exact ⟨i,inl_mem_disjSum.mpr hi⟩
    | inr i => exact ⟨i,inr_mem_disjSum.mpr (mem_singleton_self _)⟩
  have ha := (single_le_sum (fun a _ => hq a) hi).trans (ht i)
  have h₀ := (hq a).trans ha
  linarith only [ha,h₀,mul_le_mul_of_nonneg_right hU h₀,small]

end Trial

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V}
    {x q b : Cell B k V → ℝ} {J : Cell B k V → Finset A}
    {d : Adjustment (Cell B k V) A} {t : B}

private theorem home_cell {i : Cell B k V} (h : i ∈ support D t) : i ∈ support D i.1 := by
  rw [(mem_filter.mp h).2.1]
  exact h

variable [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq V]

/-- The starting raw weights are p² times the normalized weights.
The chance of reading a flag is bounded by the rates of all touching
operations together with the proposed conflicts. -/
theorem Trial.update (s : Trial d J b U L τ) (h : ProposalBounds G D x q θ τ)
    (u : StepCaps G D d x Λ μ H) (hp : 0 ≤ p) (hp' : p ≤ 1) (t : B) :
    UpdateBounds (support D t) (boardNeighbors G D) (Adjustment.touching J)
      (fun i => p^2 * x i) q (d.probability τ) (d.realized J b) U μ (τ*L+τ*Λ) := by
  have hq (i) : ∑ a ∈ boardNeighbors G D i, q a ≤ τ*load (boardNeighbors G D) x i := by
    unfold load
    rw [mul_sum]
    exact sum_le_sum fun a _ => h.dom a
  refine ⟨?_,h.q_nonneg,h.q_lt,s.nonneg,s.prob_le,?_,?_,?_,?_⟩
  · intro i hi
    have hm := home_cell hi
    have hx := (h.positive i hm).le
    exact ⟨mul_nonneg (sq_nonneg p) hx,
      (mul_le_of_le_one_left hx (pow_le_one₀ hp hp')).trans (u.weight i hm)⟩
  · exact fun i _ z => ⟨s.moments.nonneg i z,s.bounded i z⟩
  · exact fun i _ z z' agree => Adjustment.realized_local b i z z' agree
  · exact fun i hi => (hq i).trans (h.light i (home_cell hi))
  exact fun i hi => add_le_add (s.touched i)
    ((hq i).trans (mul_le_mul_of_nonneg_left (u.exposure i (home_cell hi)) h.tau))

theorem Trial.mean_le (s : Trial d J b U L τ) (hτ : 0 ≤ τ) (i : Cell B k V) :
    mean (law (d.probability τ)) (d.realized J b i) ≤ 1 := by
  rw [s.moments.first]
  exact sub_le_self _ (mul_nonneg hτ (d.drop_nonneg i))

/-- A simultaneous upper-tail bound on one board for the actual
flagged multipliers. The event can be any subset of samples on which
some rectangle exceeds its allowed increase. -/
theorem Trial.rectangles (s : Trial d J b U L τ) (h : ProposalBounds G D x q θ τ)
    (u : StepCaps G D d x Λ μ H) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (square : (D t).cols.card = (D t).rows.card)
    (count : ∀ a, readsCount (support D t) J a ≤ P)
    (hP : 1 ≤ P) (hU : 0 < U) (hμ : 0 < μ) (hL : 0 ≤ L) (hΛ : 0 ≤ Λ) (hE : 0 < E)
    (hx : ∀ i, 0 ≤ x i) (rows : ∀ i ∈ (D t).rows,
      p*(∑ a ∈ resource (support D t) row i, x a) ≤ 2)
    (small : ((D t).rows.card:ℝ)^2 * rectangleRate E P U μ (τ*L+τ*Λ) ≤ 1)
    (failure : Finset ((A ⊕ Cell B k V) ⊕ Cell B k V → Bool))
    (bad : ∀ ω ∈ failure, ∃ X ⊆ (D t).rows, ∃ Y ⊆ (D t).cols,
      0 < max X.card Y.card ∧
      (∑ i ∈ box (support D t) row col X Y, p^2*x i) + E*((max X.card Y.card : ℕ) : ℝ) <
        together (updateSum (boardNeighbors G D) (fun i => p^2*x i) q (d.realized J b)
          (box (support D t) row col X Y)) ω) :
    prob (law (Sum.elim (d.probability τ) q)) failure ≤
      ((D t).rows.card+1 : ℝ)^2 *
        (2*(((D t).rows.card:ℝ)^2 * rectangleRate E P U μ (τ*L+τ*Λ))) := by
  refine old_rectangles h.matching square (s.update h u hp hp' t) (fun i _ => s.mean_le h.tau i)
    (count_touching hP count) hP hU hμ (add_nonneg (mul_nonneg h.tau hL)
      (mul_nonneg h.tau hΛ)) hE (fun i => mul_nonneg (sq_nonneg p) (hx i)) ?_ small failure bad
  intro i hi
  rw [← mul_sum,sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (rows i hi) hp).trans (by linarith only [hp'])

end
end CliqueFreePacking.Drift
