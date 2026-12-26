import WildElevenTriangle

/-!
# Seven vertices with at most seven collisions

Apply the elementary six-vertex Ramsey argument to finish the reduction.
The conclusion needs no hypothesis about a forbidden core or colours on
six vertices.
-/

namespace WildFour.Factorization
open Finset Eleven

variable {V C : Type*} [DecidableEq V]

/-- Colour an edge red if its weight is at most two, blue otherwise.
A monochromatic triangle cannot have weight seven or eight. -/
private theorem ramsey_six {S : Finset V} (sz : S.card = 6) (w : V → V → ℕ)
    (tri : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
      7 ≤ w x y + w x z + w y z ∧ w x y + w x z + w y z ≤ 8) : False := by
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < S.card by omega)
  let T := S.erase x
  have forbidden (A : Finset V) (sub : A ⊆ T) (big : 3 ≤ A.card)
      (same : (∀ y ∈ A, w x y ≤ 2) ∨ (∀ y ∈ A, ¬ w x y ≤ 2)) : False := by
    obtain ⟨y, hy, z, hz, t, ht, yz, yt, zt⟩ := Dense.three_points big
    obtain ⟨yx, sy⟩ := mem_erase.mp (sub hy)
    obtain ⟨zx, szz⟩ := mem_erase.mp (sub hz)
    obtain ⟨tx, st⟩ := mem_erase.mp (sub ht)
    have a := tri x hx y sy z szz yx.symm zx.symm yz
    have b := tri x hx y sy t st yx.symm tx.symm yt
    have c := tri x hx z szz t st zx.symm tx.symm zt
    have d := tri y sy z szz t st yz yt zt
    rcases same with h | h <;> have := h y hy <;> have := h z hz <;> have := h t ht <;> omega
  have total := card_filter_add_card_filter_not (s := T) (fun y => w x y ≤ 2)
  rw [show T.card = 5 by unfold T; rw [card_erase_of_mem hx, sz]] at total
  by_cases red : 3 ≤ (T.filter fun y => w x y ≤ 2).card
  · exact forbidden _ (filter_subset _ _) red (.inl fun _ h => (mem_filter.mp h).2)
  exact forbidden (T.filter fun y => ¬ w x y ≤ 2) (filter_subset _ _) (by omega)
    (.inr fun _ h => (mem_filter.mp h).2)

variable [Fintype C] [Fintype V] (F : Factorization V C)

/-- In every one-factorization of the complete graph on sixteen vertices,
every eleven-set contains a seven-set with at most seven collisions. -/
theorem seven_of_eleven_strong (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 11) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 7 := by
  classical
  by_contra none
  have d : Dense F O := {
    size := size
    palette := nc
    range := fun c => by
      have := F.endpoints_range O c
      have := F.endpoints_even O c
      omega
    seven := fun B sub card => Nat.lt_of_not_ge (fun h => none ⟨B, sub, card, h⟩)
  }
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (rest F O).card by rw [d.size_rest]; decide)
  exact ramsey_six d.size_full (surviving F O u)
    (fun _ hx _ hy _ hz xy xz yz => d.triangle hx hy hz xy xz yz hu)

/-- The selected seven-set meets at least fourteen of the fifteen
colours. A third edge in a colour would count as three collisions. -/
theorem fourteen_of_eleven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 11) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 7 ∧ (F.missing B).card ≤ 1 := by
  obtain ⟨B, sub, card, low⟩ := F.seven_of_eleven_strong nv nc size
  refine ⟨B, sub, card, low, ?_⟩
  have point (c : C) (_ : c ∈ univ) :
      4 * (F.ends B c).card + 8 * (if (F.ends B c).card = 0 then 1 else 0) ≤
      (F.ends B c).card * ((F.ends B c).card - 2) + 8 := by
    have := F.endpoints_even B c
    have := card_le_card (show F.ends B c ⊆ B from filter_subset _ _)
    rcases (show (F.ends B c).card = 0 ∨ (F.ends B c).card = 2 ∨
      (F.ends B c).card = 4 ∨ (F.ends B c).card = 6 by omega) with h | h | h | h <;>
        rw [h] <;> decide
  have total := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← card_filter, F.mass, card,
    ← F.collision_mass, sum_const, nsmul_eq_mul, card_univ, nc] at total
  unfold missing
  omega

/-- The no-core reduction on eleven vertices gives the same exact
seven-set and six-set weights as the twelve-vertex reduction. -/
theorem no_core_eleven (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    {O : Finset V} (size : O.card = 11)
    (miss : ∀ A ⊆ O, A.card = 6 → 2 ≤ (F.missing A).card)
    (no : ∀ A ⊆ O, ¬ F.Core A) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card = 7 ∧
      ∀ A ⊆ B, A.card = 6 → (F.collisions A).card = 3 := by
  have six (A : Finset V) (sub : A ⊆ O) (card : A.card = 6) : 3 ≤ (F.collisions A).card :=
    F.six_without_core nc card (miss A sub card) (no A sub)
  obtain ⟨B, sub, card, low⟩ := F.seven_of_eleven_strong nv nc size
  have eq := low.antisymm (F.seven_lower_bound six sub card)
  exact ⟨B, sub, card, eq, F.exact_seven six sub card eq⟩

end WildFour.Factorization
