import Definitions.Def_Prove2MeDobbertinTriples

open scoped Classical

open Prove2MeDobbertinTriples

theorem Prove2MeDobbertinTriples.vertical_count (h : ℕ) (hh : 1 ≤ h)
    (F : Type*) [Field F] [Fintype F] [CharP F 2] (hF : Fintype.card F = (4^h)^5)
    (b : F) (hb : b ≠ 0) :
    let q : ℕ := 4^h
    let G : ℤ := -(q : ℤ)^2 * (-2)^h
    let d : ℕ := q^4 + q^3 + q^2 + q - 1
    6 * (tripleCount d b : ℤ) =
      (q : ℤ)^5 - 2 + (if ∃ x : F, x^3 = b then 2*G else -G) := by sorry
