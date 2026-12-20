import Conjectures.CliqueFreePackingOrder

/-!
# A bound for an incorrect normalized order

A bad order forces either a deviation of the provisional row count or
too many rejected proposals on the board. Both events involve only
the proposal flags, and the resulting probability estimate does not
depend on the number of boards.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {t : B}
    {p θ τ r s E Λ u : ℝ} {q x : Cell B k V → ℝ}

private theorem row_mem {A K : Type} {S : Finset A} {f : A → K} (i : A) (hi : i ∈ S) :
    i ∈ resource S f (f i) := mem_filter.mpr ⟨hi,rfl⟩

theorem board_rate (hq : ∀ i, 0 ≤ q i)
    (row_mass : ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ) :
    ∑ i, q i * boardCharge D t i ≤ (D t).rows.card*θ := by
  have h := cover_bound hq (support D t) (D t).rows (resource (support D t) row)
    (fun _ => θ)
    (fun i hi => ⟨row i,(mem_filter.mp hi).2.2.1,row_mem i hi⟩)
    (fun i hi => (row_mass i hi).le)
  rw [sum_const,nsmul_eq_mul] at h
  simp only [boardCharge,mul_ite,mul_one,mul_zero,← sum_filter,
    filter_mem_eq_of_subset (subset_univ (support D t))]
  exact h

variable [DecidableEq B] [DecidableEq V]

theorem order_tail (b : ProposalBounds G D x q θ τ) (hΛ : 0 ≤ Λ)
    (light : ∀ i ∈ support D i.1, load (boardNeighbors G D) x i ≤ Λ)
    (row_mass : ∀ i ∈ (D t).rows, ∑ a ∈ resource (support D t) row i, q a = θ)
    (hk : 0 < k) (hp : 0 < p) (hr : 0 < r) (hs : 0 ≤ s)
    (budget : (D t).rows.card*θ^2 + r + s ≤ E*(k*(p*(1-θ))))
    (small : (2*θ+τ*Λ)*((D t).rows.card*θ) ≤ s/32)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (scaled : u*(2*θ+τ*Λ) ≤ 1) :
    prob (law q) (univ.filter fun ω =>
      E < |(leftRows G D ω t).card / (k*(p*(1-θ))) - (D t).rows.card / (k*p)|) ≤
      2 * exp (-(r^2 / (4*(θ*(D t).rows.card+r)))) +
      7*(exp (-(3-exp 1)*(s/4)*u/4) + exp (-(3-exp 1)*(s/8)*u/4)) := by
  let R := univ.filter (fun ω => r < |rowCount D t ω - mean (law q) (rowCount D t)|)
  let S := univ.filter (fun ω => s < rejectedCost (rivals G D) (boardCharge D t) ω)
  have hq := b.q_nonneg
  have hq' := fun a => (b.q_lt a).le
  have hprob := law_nonneg hq hq'
  have sub : univ.filter (fun ω =>
      E < |(leftRows G D ω t).card / (k*(p*(1-θ))) - (D t).rows.card / (k*p)|) ⊆ R ∪ S := by
    intro ω hω
    by_contra hn
    have h₁ : |rowCount D t ω - mean (law q) (rowCount D t)| ≤ r :=
      le_of_not_gt (fun h => hn (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    have h₂ : rejectedCost (rivals G D) (boardCharge D t) ω ≤ s :=
      le_of_not_gt (fun h => hn (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)))
    exact (mem_filter.mp hω).2.not_ge
      (order_estimate hq hq' row_mass hk hp (by linarith only [b.small]) hs h₁ h₂ budget)
  have hc (a) : 0 ≤ boardCharge D t a ∧ boardCharge D t a ≤ 1 := by
    unfold boardCharge
    split <;> norm_num
  have h₂ := board_rejection_tail b hΛ light (fun i => (hc i).1) (fun i => (hc i).2)
    zero_le_one (board_rate hq row_mass) hs small hu (by simpa using hu') (by simpa using scaled)
  have hi : 0 ≤ ∑ ω ∈ R ∩ S, law q ω := sum_nonneg fun ω _ => hprob ω
  refine (sum_le_sum_of_subset_of_nonneg sub (fun ω _ _ => hprob ω)).trans ?_
  refine (le_add_of_nonneg_right hi).trans ?_
  rw [sum_union_inter]
  exact add_le_add (rowCount_tail hq hq' row_mass hr) h₂

end
end CliqueFreePacking.Drift
