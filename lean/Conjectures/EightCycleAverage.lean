import Conjectures.EightCycleSelection

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable [Fintype α] {R : α → α → Prop} {δ ℓ : ℝ}

def score (X : α → Finset α) (P S : Finset α) :=
  ∑ u ∈ P with ∃ x ∈ X u, x ∈ S, ((X u).card : ℝ)

theorem score_sum (X : α → Finset α) (P B : Finset α) (R : α → α → Prop) :
    ∑ o : Orderings α, score X P (chosen B R o) =
      ∑ u ∈ P, ((hits B R (X u)).card : ℝ) * (X u).card := by
  simp only [score,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [← sum_filter,sum_const,nsmul_eq_mul,hits]

theorem select {X : α → Finset α} (hr : ∀ x y, R x y → R y x)
    (hδ : 0 ≤ δ) (hl : 0 ≤ ℓ) (hd : ∀ x ∈ B, ((foes B R x).card : ℝ) ≤ δ)
    (hv : ∀ u ∈ P, X u ⊆ B) (hp : ∀ u ∈ P, ℓ ≤ ((X u).card : ℝ)) :
    ∃ S ⊆ B, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬ R x y) ∧
      ℓ * (∑ u ∈ P, ((X u).card : ℝ)) ≤ (ℓ + δ) * score X P S := by
  let f (o : Orderings α) := score X P (chosen B R o)
  obtain ⟨o,_,ho⟩ := univ.exists_max_image f ⟨Fintype.equivFin α,mem_univ _⟩
  refine ⟨chosen B R o,filter_subset _ _,fun _ hx _ hy => compatible hr hx hy,?_⟩
  have hb : 0 < (ballots α : ℝ) := by exact_mod_cast ballots_pos α
  apply le_of_mul_le_mul_left _ hb
  have hs : ∑ t, f t ≤ (ballots α : ℝ) * f o := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,ballots] using
      sum_le_sum (s := univ) (g := fun _ => f o) ho
  calc
    _ = ∑ u ∈ P, (ℓ * ballots α) * (X u).card := by rw [← mul_sum];ring
    _ ≤ ∑ u ∈ P, ((ℓ + δ) * (hits B R (X u)).card) * (X u).card := by
      exact sum_le_sum fun u hu =>
        mul_le_mul_of_nonneg_right (hit_bound (hv u hu) hδ (hp u hu) hd) (by positivity)
    _ = (ℓ + δ) * ∑ t, f t := by
      unfold f
      rw [score_sum,mul_sum]
      exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ ≤ (ℓ + δ) * ((ballots α : ℝ) * f o) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by unfold f;ring

end
end EightCycle
