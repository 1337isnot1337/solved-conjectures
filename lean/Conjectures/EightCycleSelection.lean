import Conjectures.EightCycleVote

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable [Fintype α] {R : α → α → Prop} {δ ℓ : ℝ}

def foes (B : Finset α) (R : α → α → Prop) (x : α) := B.filter (R x)

/-- A vertex has priority over all its forbidden partners. -/
def chosen (B : Finset α) (R : α → α → Prop) (o : Orderings α) :=
  B.filter fun x => o ∈ first (insert x (foes B R x)) x

def hits (B : Finset α) (R : α → α → Prop) (X : Finset α) :=
  (univ : Finset (Orderings α)).filter fun o => ∃ x ∈ X, x ∈ chosen B R o

theorem compatible {o : Orderings α} (hr : ∀ x y, R x y → R y x)
    (hx : x ∈ chosen B R o) (hy : y ∈ chosen B R o) (hne : x ≠ y) : ¬R x y := by
  intro h
  obtain ⟨hx,ex⟩ := mem_filter.mp hx
  obtain ⟨hy,ey⟩ := mem_filter.mp hy
  exact hne (first_unique ex ey (mem_insert_of_mem (mem_filter.mpr ⟨hy,h⟩))
    (mem_insert_of_mem (mem_filter.mpr ⟨hx,hr _ _ h⟩)))

theorem vote_bound (h : X ⊆ B) (hδ : 0 ≤ δ)
    (hd : ∀ x ∈ B, ((foes B R x).card : ℝ) ≤ δ) :
    (X.card : ℝ) * ballots α ≤ (X.card + δ) * (hits B R X).card := by
  let F (x : α) := first (X ∪ foes B R x) x
  have disj : (X : Set α).PairwiseDisjoint F := by
    intro x hx y hy hne
    exact disjoint_left.mpr fun _ ex ey =>
      hne (first_unique ex ey (mem_union_left _ hy) (mem_union_left _ hx))
  have sub : X.biUnion F ⊆ hits B R X := by
    intro o ho
    obtain ⟨x,hx,he⟩ := mem_biUnion.mp ho
    refine mem_filter.mpr ⟨mem_univ _,x,hx,mem_filter.mpr ⟨h hx,first_mono x ?_ he⟩⟩
    exact insert_subset (mem_union_left _ hx) subset_union_right
  calc
    _ = ∑ _ ∈ X, (ballots α : ℝ) := by simp
    _ ≤ ∑ x ∈ X, (X.card + δ) * (F x).card := by
      refine sum_le_sum fun x hx => ?_
      have h1 := first_weight (mem_union_left (foes B R x) hx)
      have h2 : ((X ∪ foes B R x).card : ℝ) ≤ X.card + δ := by
        apply le_trans _ (add_le_add_right (hd x (h hx)) (X.card : ℝ))
        exact_mod_cast card_union_le X (foes B R x)
      have h3 : (ballots α : ℝ) ≤ ((X ∪ foes B R x).card : ℝ) * (F x).card := by
        exact_mod_cast h1
      exact h3.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = (X.card + δ) * (X.biUnion F).card := by
      rw [← mul_sum,card_biUnion disj,Nat.cast_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast card_le_card sub) (by positivity)

theorem hit_bound (h : X ⊆ B) (hδ : 0 ≤ δ) (hl : ℓ ≤ (X.card : ℝ))
    (hd : ∀ x ∈ B, ((foes B R x).card : ℝ) ≤ δ) :
    ℓ * ballots α ≤ (ℓ + δ) * (hits B R X).card := by
  have hh : ((hits B R X).card : ℝ) ≤ ballots α := by
    unfold ballots
    exact_mod_cast card_le_univ (hits B R X)
  nlinarith only [vote_bound h hδ hd,mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hh)]

end
end EightCycle
