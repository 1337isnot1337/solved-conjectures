import Conjectures.ABSSRowsTargets

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G} {e : V → V → ℝ}
    {B d Q p K : ℝ} {b : ℕ} {i z x y t : V} {X Z : Finset V} {g : V → V}

theorem pair_bound {U W : Finset V} (s : ∀ x, (W.filter (G.R x)).card < 40)
    (few : (U ∩ around G.R W).card < 40) : (pairs G.R U W : ℝ) ≤ 1600 := by
  have sub : (U ×ˢ W).filter (fun p => G.R p.1 p.2) ⊆
      (U ∩ around G.R W).biUnion (fun x => (W.filter (G.R x)).image (Prod.mk x)) := by
    rintro ⟨x,y⟩ m
    obtain ⟨h,e⟩ := mem_filter.mp m
    obtain ⟨u,w⟩ := mem_product.mp h
    exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨u,mem_around.mpr ⟨y,w,G.rs e⟩⟩,
      mem_image.mpr ⟨y,mem_filter.mpr ⟨w,e⟩,rfl⟩⟩
  have b (x : V) (_ : x ∈ U ∩ around G.R W) :
      ((W.filter (G.R x)).image (Prod.mk x)).card ≤ 40 :=
    card_image_le.trans (s _).le
  have h := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum b))
  rw [sum_const,smul_eq_mul] at h
  have h' : pairs G.R U W ≤ 1600 := h.trans (Nat.mul_le_mul_right 40 few.le)
  exact_mod_cast h'

structure SafeBlock (S : State G) (e : V → V → ℝ) (b : ℕ) (z : V) (U : Finset V) : Prop where
  lo : U.Nonempty → (b:ℝ) ≤ vol U
  hi : vol U ≤ 2*(b:ℝ)
  col : ∀ i ∈ S.part true (G.g z), column (fun x i => S.w (x,i)) U i
  pair : ∀ i ∈ S.part true (G.g z), ∀ j ∈ S.part true (G.g z),
    correlation (fun x i => S.w (x,i)) e U (i,j)
  few : ∀ x, (U.filter (G.R x)).card < 40
  apart : ∀ x ∈ U, ∀ y ∈ U, ¬ G.R x y

structure Placed (S : State G) (e : V → V → ℝ) (b : ℕ)
    (X : Finset V) (g : V → V) : Prop where
  kept : ∀ x ∈ X, g x ∈ X
  parent : ∀ x ∈ X, G.g (g x) = G.g x
  block : ∀ z ∈ X, SafeBlock S e b z (fiber X g z)
  pair : ∀ z ∈ X, ∀ t ∈ X, (pairs G.R (fiber X g z) (fiber X g t):ℝ) ≤ 1600

theorem SafeBlock.diag {U : Finset V} (h : SafeBlock S e b z U) :
    (pairs G.R U U:ℝ) ≤ 1600 := by
  have empty : (U ×ˢ U).filter (fun p => G.R p.1 p.2) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro ⟨x,y⟩ m
    obtain ⟨a,c⟩ := mem_filter.mp m
    exact h.apart _ (mem_product.mp a).1 _ (mem_product.mp a).2 c
  rw [pairs,empty,card_empty,Nat.cast_zero]
  norm_num
end
end ABSS.Rows
