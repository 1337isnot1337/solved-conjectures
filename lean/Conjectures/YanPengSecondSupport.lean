import Conjectures.YanPengSecondRelabel

/-! Restricting a nonnegative weighting to its support, including the
missing edge when comparing with the clique polynomial. -/

namespace YanPengSparsePerfection

open Finset

variable {V : Type} [Fintype V] {x : V → ℝ}

theorem support_mass (hx : x ∈ simplex V) : ∑ i ∈ univ.filter (fun i => 0 < x i), x i = 1 := by
  rw [← hx.2]
  apply sum_subset (subset_univ _)
  intro i _ outside
  exact le_antisymm (le_of_not_gt (fun h => outside (mem_filter.mpr ⟨mem_univ _,h⟩))) (hx.1 i)

theorem support_pos (hx : x ∈ simplex V) :
    0 < (univ.filter fun i => 0 < x i).card := by
  by_contra! e
  have h := support_mass hx
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero e),sum_empty] at h
  exact zero_ne_one h

theorem support_pull {q : ℕ} (hx : x ∈ simplex V) (f : Fin q ↪ V)
    (eq : univ.map f = univ.filter fun i => 0 < x i) :
    (fun i => x (f i)) ∈ simplex (Fin q) := by
  have mass := support_mass hx
  rw [← eq,sum_map] at mass
  exact ⟨fun i => hx.1 _,mass⟩

theorem support_poly [DecidableEq V] {r : ℕ} {G : Finset (Finset V)}
    (hG : IsUniform r G) (hx : x ∈ simplex V) {D : Finset V} (miss : D ∉ G) :
    lagPoly r G x ≤ (r.factorial:ℝ) *
      ∑ T ∈ ((univ.filter fun i => 0 < x i).powersetCard r).erase D, ∏ i ∈ T, x i := by
  let X := univ.filter fun i => 0 < x i
  have restrict : ∑ T ∈ G.filter (fun T => T ⊆ X), ∏ i ∈ T, x i =
      ∑ T ∈ G, ∏ i ∈ T, x i := by
    apply sum_subset (filter_subset _ _)
    intro T hT no
    obtain ⟨i,hi,out⟩ := not_subset.mp (fun b : T ⊆ X => no (mem_filter.mpr ⟨hT,b⟩))
    exact prod_eq_zero hi (le_antisymm (le_of_not_gt
      (fun a => out (mem_filter.mpr ⟨mem_univ _,a⟩))) (hx.1 i))
  rw [lagPoly,← restrict]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum_of_subset_of_nonneg
  · intro T hT
    obtain ⟨mem,sub⟩ := mem_filter.mp hT
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem mem miss,mem_powersetCard.mpr ⟨sub,hG T mem⟩⟩
  exact fun T _ _ => prod_nonneg (fun i _ => hx.1 i)

end YanPengSparsePerfection
