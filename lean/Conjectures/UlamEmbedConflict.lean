import Conjectures.UlamEmbedRows
import Conjectures.UlamEmbedGain

namespace Ulam.Embed
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {R : System V}
    {T D : Finset V} {labels : Finset V → Finset V} {N t L z W b : ℝ}

private theorem pair_prob (bad : V → Finset V) {x y : V} (h : x ≠ y)
    {M : ℝ} (size : ∀ u, ((bad u).card:ℝ) ≤ M) :
    prob (fun f : V → V => f y ∈ bad (f x)) ≤ M / Fintype.card V := by
  let E (u : V) (f : V → V) := f x ∈ ({u} : Finset V) ∧ f y ∈ bad u
  have p : (0:ℝ) < Fintype.card V := by positivity
  have bound (u : V) : prob (E u) ≤ (1 / Fintype.card V) * (M / Fintype.card V) := by
    rw [show prob (E u) = _ from prob_two x y h (fun a => a ∈ ({u} : Finset V))
      (fun a => a ∈ bad u),prob_mem,prob_mem,card_singleton,Nat.cast_one]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (size _) p.le) (by positivity)
  refine (prob_mono (F := fun f => ∃ i ∈ univ, E i f)
    (fun f e => ⟨f x,mem_univ _,mem_singleton_self _,e⟩)).trans
    ((prob_exists univ E).trans ((sum_le_sum (fun i _ => bound i)).trans ?_))
  rw [sum_const,card_univ,nsmul_eq_mul,← mul_assoc,mul_one_div_cancel p.ne',one_mul]

theorem collision_bound (E : (V → V) → Prop) (T : Finset V) (bad : V → Finset V)
    {M : ℝ} (hp : 0 ≤ M) (size : ∀ u, ((bad u).card:ℝ) ≤ M)
    (find : ∀ f, E f → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ f y ∈ bad (f x)) :
    prob E ≤ (T.card:ℝ)^2 * M / Fintype.card V := by
  let B := (T ×ˢ T).filter fun p => p.1 ≠ p.2
  let H (p : V × V) (f : V → V) := f p.2 ∈ bad (f p.1)
  have sub : prob E ≤ prob (fun f => ∃ p ∈ B, H p f) := by
    refine prob_mono ?_
    intro f e
    obtain ⟨x,u,y,v,h,w⟩ := find f e
    exact ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨u,v⟩,h⟩,w⟩
  have card : (B.card:ℝ) ≤ (T.card:ℝ)^2 := by
    have h : B.card ≤ (T ×ˢ T).card := card_le_card (filter_subset _ _)
    rw [card_product,← pow_two] at h
    exact_mod_cast h
  have a (p) (h : p ∈ B) : prob (H p) ≤ M / Fintype.card V :=
    pair_prob bad (mem_filter.mp h).2 size
  refine sub.trans ((prob_exists B H).trans ((sum_le_sum a).trans ?_))
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right card hp) (by positivity)
end
end Ulam.Embed
