import Conjectures.JointWordCost

/-! Compare products on all circuits to the product of the independent
block means. Only the joint colored row estimate and the separate
within-block collision bounds enter the argument. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {I J V C : Type*} [Fintype I] [Fintype V] [Nonempty V]
    {L : J → Type*} [∀ j, Fintype (L j)]

def blockCost (S : Finset J) (L : J → Type*) [∀ j, Fintype (L j)] (M : ℝ) :=
  M ^ S.card * (∑ j ∈ S, (1 + 2 * M * (2 * (Fintype.card (L j) : ℝ))^2)) +
    4 * M ^ S.card

theorem blockCost_nonneg (S : Finset J) (L : J → Type*) [∀ j, Fintype (L j)]
    {M : ℝ} (hm : 0 ≤ M) : 0 ≤ blockCost S L M := by
  unfold blockCost
  positivity

/-- Match the fine colors but charge collisions of coarse colors. -/
theorem blocks_refined {U : Type*} (S : Finset J) (e : ∀ j, L j ↪ I)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k l, e i k ≠ e j l)
    (F : ∀ j, (L j → V) → (L j → V) → ℝ)
    (d : J → V → C) (coarse : J → V → U) (p : (I → V) → I → C) (a : V → I → V)
    (hp : ∀ j ∈ S, ∀ x, p x ∘ e j = d j ∘ (x ∘ e j))
    {M ρ : ℝ} (hM : 1 ≤ M) (hρ : 0 ≤ ρ)
    (hf : ∀ j ∈ S, ∀ x y, |F j x y| ≤ M)
    (hc : ∀ j ∈ S, Thin (coarse j) ρ ∧
      ∀ x y u v, d j ∘ x = d j ∘ u → d j ∘ y = d j ∘ v →
        Function.Injective (bothRows (coarse j ∘ x) (coarse j ∘ y)) →
          |F j x y - F j u v| ≤ ρ)
    (he : ∀ H : (I → C) → (I → C) → ℝ, (∀ r s, |H r s| ≤ M ^ S.card) →
      |pairMean (fun u v => H (p (a u)) (p (a v))) -
        pairMean (fun x y => H (p x) (p y))| ≤ 4 * M ^ S.card * ρ) :
    |pairMean (fun u v => ∏ j ∈ S, F j (a u ∘ e j) (a v ∘ e j)) -
      ∏ j ∈ S, pairMean (F j)| ≤ blockCost S L M * ρ := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  let G (x y : I → V) := ∏ j ∈ S, F j (x ∘ e j) (y ∘ e j)
  let D (j : J) (x y : I → V) := loss (coarse j) M ρ (x ∘ e j) (y ∘ e j)
  have hg (x y) : |G x y| ≤ M ^ S.card := by
    rw [show G x y = _ from rfl,Finset.abs_prod,← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => hf j hj _ _
  have hh (x y u v) (hx : p x = p u) (hy : p y = p v) :
      |G x y - G u v| ≤ M ^ S.card * ∑ j ∈ S, D j x y := by
    refine (block_product_change S (fun j => F j (x ∘ e j) (y ∘ e j))
      (fun j => F j (u ∘ e j) (v ∘ e j)) hM (fun j hj => hf j hj _ _)
        (fun j hj => hf j hj _ _)).trans ?_
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j hj => ?_) (by positivity)
    unfold D loss
    split
    · rw [mul_one]
      refine (abs_sub _ _).trans ?_
      linarith only [hf j hj (x ∘ e j) (y ∘ e j),hf j hj (u ∘ e j) (v ∘ e j),hρ]
    · next hinj =>
      rw [mul_zero,add_zero]
      refine (hc j hj).2 _ _ _ _ ?_ ?_ (not_not.mp hinj)
      · rw [← hp j hj,← hp j hj,hx]
      · rw [← hp j hj,← hp j hj,hy]
  rw [← disjoint_blocks S e hd F]
  refine (fiber_transfer (by positivity) hg hh he).trans ?_
  simp only [pairMean,mean_smul]
  change M ^ S.card * pairMean (fun x y => ∑ j ∈ S, D j x y) + _ ≤ _
  rw [pair_sum,blockCost,add_mul,mul_assoc (M ^ S.card),Finset.sum_mul]
  refine add_le_add ?_ le_rfl
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun j hj =>
    loss_bound hm hρ (hc j hj).1 (e j)) (by positivity)

theorem blocks_compare (S : Finset J) (e : ∀ j, L j ↪ I)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k l, e i k ≠ e j l)
    (F : ∀ j, (L j → V) → (L j → V) → ℝ)
    (d : J → V → C) (p : (I → V) → I → C) (a : V → I → V)
    (hp : ∀ j ∈ S, ∀ x, p x ∘ e j = d j ∘ (x ∘ e j))
    {M ρ : ℝ} (hM : 1 ≤ M) (hρ : 0 ≤ ρ)
    (hf : ∀ j ∈ S, ∀ x y, |F j x y| ≤ M)
    (hc : ∀ j ∈ S, Thin (d j) ρ ∧ ColorStable (d j) (F j) ρ)
    (he : ∀ H : (I → C) → (I → C) → ℝ, (∀ r s, |H r s| ≤ M ^ S.card) →
      |pairMean (fun u v => H (p (a u)) (p (a v))) -
        pairMean (fun x y => H (p x) (p y))| ≤ 4 * M ^ S.card * ρ) :
    |pairMean (fun u v => ∏ j ∈ S, F j (a u ∘ e j) (a v ∘ e j)) -
      ∏ j ∈ S, pairMean (F j)| ≤ blockCost S L M * ρ :=
  blocks_refined S e hd F d d p a hp hM hρ hf (fun j hj => ⟨(hc j hj).1,(hc j hj).2⟩) he

end
end FerayNonpower.Joint
