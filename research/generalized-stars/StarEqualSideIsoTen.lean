import StarEqualExampleData

/-! # Relabelling ten points by a covering list -/

namespace Stars.Eleven.Examples
open Finset

/-- Listing ten points of a ten-set without omissions gives an embedding. -/
theorem ten_embedding {A : Type*} [DecidableEq A] {V : Finset A}
    (a b c d e f g h i j : A) (size : V.card = 10)
    (cover : {a,b,c,d,e,f,g,h,i,j} = V) :
    ∃ u : Fin 10 ↪ A, univ.map u = V ∧ u 0 = a ∧ u 1 = b ∧ u 2 = c ∧ u 3 = d ∧
      u 4 = e ∧ u 5 = f ∧ u 6 = g ∧ u 7 = h ∧ u 8 = i ∧ u 9 = j := by
  let k : Fin 10 → A
    | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e
    | 5 => f | 6 => g | 7 => h | 8 => i | 9 => j
  have all : univ.image k = V := by
    rw [show (univ : Finset (Fin 10)) = {0,1,2,3,4,5,6,7,8,9} by decide]
    simp only [image_insert, image_singleton]
    exact cover
  have inj : Set.InjOn k ↑(univ : Finset (Fin 10)) := by
    rw [← card_image_iff, all, size, card_univ, Fintype.card_fin]
  let u : Fin 10 ↪ A := ⟨k, fun _ _ h => inj (mem_univ _) (mem_univ _) h⟩
  exact ⟨u, (map_eq_image u univ).trans all, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Stars.Eleven.Examples
