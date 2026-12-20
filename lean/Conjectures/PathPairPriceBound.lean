import Conjectures.PathPairBenefit

namespace PathPair.Price
open Finset Real PCF
open scoped Classical
noncomputable section

variable {P V X Y I : Type} [Fintype V] [Fintype X] [Fintype Y] [Fintype I]
    [DecidableEq I] {m ρ : ℝ} {R : X → Y → Finset I} {C : I → ℕ}

/-- A uniform random choice of the two ports prices the whole routing
problem at the expected resource loads. -/
theorem expected_cost (hm : 0 ≤ m)
    (uniform : ∀ i, m * prob (fun p : X × Y => i ∈ R p.1 p.2) ≤ ρ * C i)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) :
    m * avg (fun xy : X × Y => clipped R p xy.1 xy.2) ≤ ∑ i, ρ * C i * p i := by
  let f (i : I) (xy : X × Y) := p i * if i ∈ R xy.1 xy.2 then 1 else 0
  have step (xy : X × Y) : clipped R p xy.1 xy.2 ≤ ∑ i, f i xy := by
    apply le_trans (min_le_right _ _)
    unfold f
    simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,le_refl]
  refine (mul_le_mul_of_nonneg_left (avg_mono step) hm).trans ?_
  rw [avg_sum univ f,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold f
  rw [avg_mul,mul_left_comm,mul_comm (p i)]
  have eq : avg (fun xy : X × Y => if i ∈ R xy.1 xy.2 then 1 else 0) =
      prob (fun xy : X × Y => i ∈ R xy.1 xy.2) := by
    unfold prob
    congr 1
    funext xy
    by_cases h : i ∈ R xy.1 xy.2 <;> simp [h]
  rw [eq]
  exact mul_le_mul_of_nonneg_right (uniform i) (hp i)

omit [Fintype V] in
theorem exception_sum {S : Finset P} {a b : P → V} {A B : Finset V} {β : ℝ}
    (ha : Set.InjOn a ↑S) (hb : Set.InjOn b ↑S) (hβ : 0 ≤ β) (g : P → ℝ)
    (unit : ∀ p ∈ S, g p ≤ 1) (h : ∀ p ∈ S, a p ∉ A → b p ∉ B → g p ≤ β) :
    ∑ p ∈ S, g p ≤ S.card * β + A.card + B.card := by
  have bound (p : P) (hp : p ∈ S) :
      g p ≤ β + (if a p ∈ A then 1 else 0) + (if b p ∈ B then 1 else 0) := by
    by_cases h₁ : a p ∈ A
    · rw [ite_eq_left h₁]
      split <;> linarith [unit p hp]
    rw [ite_eq_right h₁]
    by_cases h₂ : b p ∈ B
    · rw [ite_eq_left h₂]
      linarith [unit p hp]
    simpa [h₂] using h p hp h₁ h₂
  refine (sum_le_sum bound).trans ?_
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  have card (j : P → V) (T : Finset V) (hj : Set.InjOn j ↑S) :
      (S.filter fun p => j p ∈ T).card ≤ T.card :=
    card_le_card_of_injOn j (fun _ h' => (mem_filter.mp h').2)
      (hj.mono (filter_subset _ _))
  simp only [sum_const,nsmul_eq_mul,mul_one]
  exact add_le_add (add_le_add le_rfl (Nat.cast_le.mpr (card a A ha)))
    (Nat.cast_le.mpr (card b B hb))

end
end PathPair.Price
