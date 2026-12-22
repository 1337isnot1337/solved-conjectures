import Conjectures.CliqueFreePackingRejection
import Conjectures.CliqueFreePackingUniform

/-!
# Competitors of a proposed cell

Two supported cells compete when they share a row or column of one
board or when the cover makes them conflict across boards in the
same row. A proposal competes only with distinct cells.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {i j : Cell B k V}

def rivals (G : SimpleGraph V) (D : B → Board k V) (i : Cell B k V) :=
  univ.filter fun j => j ≠ i ∧ i ∈ support D i.1 ∧ j ∈ support D j.1 ∧
    ((i.1 = j.1 ∧ (row i = row j ∨ col i = col j)) ∨ j ∈ boardNeighbors G D i)

theorem mem_rivals : j ∈ rivals G D i ↔
    j ≠ i ∧ i ∈ support D i.1 ∧ j ∈ support D j.1 ∧
      ((i.1 = j.1 ∧ (row i = row j ∨ col i = col j)) ∨ j ∈ boardNeighbors G D i) :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem rivals_irrefl (G : SimpleGraph V) (D : B → Board k V) (i : Cell B k V) :
    i ∉ rivals G D i := fun h => (mem_rivals.mp h).1 rfl

private theorem rivals_reverse (h : j ∈ rivals G D i) : i ∈ rivals G D j := by
  obtain ⟨hne,hi,hj,h⟩ := mem_rivals.mp h
  refine mem_rivals.mpr ⟨hne.symm,hj,hi,?_⟩
  rcases h with ⟨he,hr|hc⟩|h
  · exact .inl ⟨he.symm,.inl hr.symm⟩
  · exact .inl ⟨he.symm,.inr hc.symm⟩
  exact .inr (reverse_neighbor hi h)

theorem rivals_sym (G : SimpleGraph V) (D : B → Board k V) (i j : Cell B k V) :
    j ∈ rivals G D i ↔ i ∈ rivals G D j := ⟨rivals_reverse,rivals_reverse⟩

theorem neighbor_of_adj (hi : i ∈ support D i.1) (hj : j ∈ support D j.1)
    (hne : i.1 ≠ j.1) (hr : row i = row j) (hadj : G.Adj (col i) (col j)) :
    j ∈ boardNeighbors G D i := by
  have a := (mem_filter.mp hi).2.2.2.1
  obtain ⟨_,h₁,h₂,h₃⟩ := (mem_filter.mp hj).2
  have near : j.1 ∈ closed G D i.1 := mem_filter.mpr ⟨mem_univ _,
    .inr ⟨col i,(D i.1).inside a,col j,(D j.1).inside h₂,hadj⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,near,hne,hr.symm,h₂,?_,?_,hadj⟩
  · change row i ∈ (D j.1).rows
    rw [hr]
    exact h₁
  change (D j.1).retained (row i) (col j)
  rw [hr]
  exact h₃

private theorem resource_mem {I J : Type} {j : I} {S : Finset I} {r : I → J} {a : J} :
    j ∈ resource S r a ↔ j ∈ S ∧ r j = a := mem_filter

private theorem rivals_subset (G : SimpleGraph V) (D : B → Board k V) (i : Cell B k V) :
    rivals G D i ⊆ rowSet D i ∪ colSet D i ∪ boardNeighbors G D i := by
  intro j hj
  obtain ⟨_,_,hs,h⟩ := mem_rivals.mp hj
  rcases h with ⟨he,hr|hc⟩|hadj
  · rw [← he] at hs
    exact mem_union_left _ (mem_union_left _ (resource_mem.mpr ⟨hs,hr.symm⟩))
  · rw [← he] at hs
    exact mem_union_left _ (mem_union_right _ (resource_mem.mpr ⟨hs,hc.symm⟩))
  exact mem_union_right _ hadj

private theorem union_charge {I : Type} [DecidableEq I] {q : I → ℝ}
    (hq : ∀ i, 0 ≤ q i) (X Y : Finset I) :
    ∑ a ∈ X ∪ Y, q a ≤ (∑ a ∈ X, q a) + ∑ a ∈ Y, q a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hq a)

variable {x q a : Cell B k V → ℝ} {τ θ Λ A S r t : ℝ}

theorem rivals_rate (b : ProposalBounds G D x q θ τ) (hΛ : 0 ≤ Λ)
    (light : ∀ i ∈ support D i.1, load (boardNeighbors G D) x i ≤ Λ) (i : Cell B k V) :
    ∑ j ∈ rivals G D i, q j ≤ 2*θ + τ*Λ := by
  by_cases hi : i ∈ support D i.1
  · have hn : ∑ j ∈ boardNeighbors G D i, q j ≤ τ*Λ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (light i hi) b.tau)
      rw [load,mul_sum]
      exact sum_le_sum fun a _ => b.dom a
    refine (sum_le_sum_of_subset_of_nonneg (rivals_subset G D i)
      (fun j _ _ => b.q_nonneg j)).trans ?_
    refine (union_charge b.q_nonneg _ _).trans ?_
    refine add_le_add ((union_charge b.q_nonneg _ _).trans ?_) hn
    rw [b.row i hi,b.col i hi,two_mul]
  have he : rivals G D i = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ hj => hi (mem_rivals.mp hj).2.1
  rw [he,sum_empty]
  exact add_nonneg (mul_nonneg (by norm_num) b.theta) (mul_nonneg b.tau hΛ)

/-- A cell is accepted exactly when its proposal has no competing
proposal. Only supported cells can be accepted. -/
def accepted (G : SimpleGraph V) (D : B → Board k V) (ω : Cell B k V → Bool) (i : Cell B k V) :=
  i ∈ support D i.1 ∧ ω i = true ∧ ∀ j ∈ rivals G D i, ω j = false

variable {ω : Cell B k V → Bool}

theorem rejected_of_not_accepted (hi : i ∈ support D i.1) (hω : ω i = true)
    (hn : ¬accepted G D ω i) : rejected (rivals G D) ω i := by
  by_contra h
  apply hn
  refine ⟨hi,hω,fun j hj => ?_⟩
  cases he : ω j with
  | false => rfl
  | true => exact False.elim (h ⟨hω,j,hj,he⟩)

theorem accepted_unique (hi : accepted G D ω i) (hj : accepted G D ω j)
    (he : i.1 = j.1) (same : row i = row j ∨ col i = col j) : i = j := by
  by_contra h
  have r : j ∈ rivals G D i := mem_rivals.mpr ⟨Ne.symm h,hi.1,hj.1,Or.inl ⟨he,same⟩⟩
  exact Bool.false_ne_true ((hi.2.2 _ r).symm.trans hj.2.1)

theorem accepted_compatible (hi : accepted G D ω i) (hj : accepted G D ω j)
    (hne : i.1 ≠ j.1) (hr : row i = row j) : ¬G.Adj (col i) (col j) := by
  intro ha
  have h : j ≠ i := fun he => hne (congrArg Prod.fst he.symm)
  have r := mem_rivals.mpr ⟨h,hi.1,hj.1,.inr (neighbor_of_adj hi.1 hj.1 hne hr ha)⟩
  exact Bool.false_ne_true ((hi.2.2 _ r).symm.trans hj.2.1)

variable [DecidableEq B] [DecidableEq V]

theorem board_rejection_tail (b : ProposalBounds G D x q θ τ) (hΛ : 0 ≤ Λ)
    (light : ∀ i ∈ support D i.1, load (boardNeighbors G D) x i ≤ Λ)
    (ha : ∀ i, 0 ≤ a i) (cap : ∀ i, a i ≤ A) (hA : 0 ≤ A)
    (hs : ∑ i, q i * a i ≤ S) (hr : 0 ≤ r) (small : (2*θ+τ*Λ)*S ≤ r/32)
    (ht : 0 ≤ t) (ht₁ : t*A ≤ 1) (ht₂ : t*((2*θ+τ*Λ)*A) ≤ 1) :
    prob (law q) (univ.filter fun ω => r < rejectedCost (rivals G D) a ω) ≤
      7*(exp (-(3-exp 1)*(r/4)*t/4) + exp (-(3-exp 1)*(r/8)*t/4)) :=
  rejection_tail (rivals_irrefl G D) (rivals_sym G D) b.q_nonneg (fun i => (b.q_lt i).le)
    ha cap hA (rivals_rate b hΛ light)
    (add_nonneg (mul_nonneg (by norm_num) b.theta) (mul_nonneg b.tau hΛ))
    hs hr small ht ht₁ ht₂

end
end CliqueFreePacking.Drift
