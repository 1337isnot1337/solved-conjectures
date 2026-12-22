import Conjectures.RuzsaSlowBases
import Mathlib.Data.Set.Card

/-!
# Ordered positive representations

The finite count uses a positive first summand strictly below the target.
The set formulation makes both lower bounds explicit, including when the set
also contains zero.
-/

namespace RuzsaSlowBases

theorem repCountBetween_eq_ncard (A B : Set ℕ) (n : ℕ) :
    repCountBetween A B n =
      ({p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n} :
        Set (ℕ × ℕ)).ncard := by
  classical
  have hfin : ({p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ∈ A ∧ p.2 ∈ B ∧ p.1 + p.2 = n} :
      Set (ℕ × ℕ)) = (((Finset.Ico 1 n).filter fun a => a ∈ A ∧ n - a ∈ B).image
        fun a => (a, n - a) : Finset (ℕ × ℕ)) := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Finset.coe_image, Finset.coe_filter,
      Set.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨ha0, hb0, ha, hb, hab⟩
      refine ⟨a, ⟨⟨by omega, by omega⟩, ha, by rwa [show n - a = b by omega]⟩,
        rfl, by omega⟩
    · rintro ⟨a', ⟨⟨ha0, ha'lt⟩, ha', hb'⟩, rfl, rfl⟩
      exact ⟨by omega, by omega, ha', hb', by omega⟩
  rw [hfin, Set.ncard_coe_finset, Finset.card_image_of_injective]
  · rfl
  · intro x y hxy
    exact congrArg Prod.fst hxy

theorem repCount_eq_ncard (A : Set ℕ) (n : ℕ) (hA : ∀ a ∈ A, 0 < a) :
    repCount A n = ({p : ℕ × ℕ | p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 + p.2 = n} : Set (ℕ × ℕ)).ncard := by
  rw [repCount_eq_between, repCountBetween_eq_ncard]
  congr 1
  ext ⟨a, b⟩
  exact ⟨fun h => h.2.2, fun h => ⟨hA a h.1, hA b h.2.1, h⟩⟩

end RuzsaSlowBases
