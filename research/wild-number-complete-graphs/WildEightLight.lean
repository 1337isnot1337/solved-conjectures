import WildEightOne

/-!
# A minimum seven-set and the excess over a tight six-set

For nine ordinary vertices, the extension weights of a tight six-set sum
to 78. A lower bound of ten on every ordinary extension would cost 79.
With lower bounds nine and seven there are exactly two units of excess.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
  {O B S : Finset V}

/-- At weight at most nine, one of the seven deletions has weight
strictly below four. The ordinary lower bound makes it tight. -/
theorem tight_of_light (six : F.OrdinaryThree O) (sub : B ⊆ O)
    (sz : B.card = 7) (wt : (F.collisions B).card ≤ 9) :
    (F.tightSix B).Nonempty := by
  have lt : (∑ x ∈ B, (F.collisions (B.erase x)).card) < ∑ _x ∈ B, 4 := by
    rw [F.erase_weight_sum, sum_const, nsmul_eq_mul, sz]
    omega
  obtain ⟨x, hx, small⟩ := exists_lt_of_sum_lt lt
  have card : (B.erase x).card = 6 := by rw [card_erase_of_mem hx, sz]
  have lo := six _ ((erase_subset x B).trans sub) card
  exact ⟨B.erase x, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨erase_subset x B, card⟩,
    by omega⟩⟩

/-- At weight nine, maximize only among the weight-nine bases. -/
def NineBest (O B : Finset V) (w : ℕ) : Prop :=
  (F.tightSix B).Nonempty ∧
    (w = 9 → ∀ A ⊆ O, A.card = 7 → (F.collisions A).card = 9 →
      (F.tightSix A).card ≤ (F.tightSix B).card)

variable [Fintype V]

/-- The excess over the two role bounds is counted on all ten extensions. -/
def NineCredits (O : Finset V) : Prop :=
  ∀ S ⊆ O, S.card = 6 → (F.collisions S).card = 3 →
    (∑ x ∈ Sᶜ, ((F.collisions (insert x S)).card - (if x ∈ O then 9 else 7))) = 2

/-- Every partial choice of centres respects the same two-unit budget. -/
theorem nine_partial_credits (credits : F.NineCredits O) (sub : S ⊆ O) (sz : S.card = 6)
    (tight : (F.collisions S).card = 3) {X : Finset V} (outside : X ⊆ Sᶜ) :
    (∑ x ∈ X, ((F.collisions (insert x S)).card - (if x ∈ O then 9 else 7))) ≤ 2 := by
  rw [← credits S sub sz tight]
  exact sum_le_sum_of_subset outside

/-- The three ordinary extensions cannot all have weight at least ten. -/
theorem nine_small_extension (nv : Fintype.card V = 16) (size : O.card = 9)
    (one : ∀ T ⊆ O, T.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x T)).card)
    (sub : S ⊆ O) (sz : S.card = 6) (tight : (F.collisions S).card = 3) :
    ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card ≤ 9 := by
  have lt : (∑ x ∈ Sᶜ, (F.collisions (insert x S)).card) <
      ∑ x ∈ Sᶜ, if x ∈ O then 10 else 7 := by
    rw [F.extension_six_sum nv sz, tight, nine_exterior_roles nv size sub, sz]
    decide
  obtain ⟨x, hx, small⟩ := exists_lt_of_sum_lt lt
  by_cases xo : x ∈ O
  · rw [ite_eq_left xo] at small
    exact ⟨insert x S, insert_subset xo sub, by rw [card_insert_of_notMem (mem_compl.mp hx), sz],
      by omega⟩
  rw [ite_eq_right xo] at small
  exact (not_lt_of_ge (one _ sub sz x xo) small).elim

theorem nine_credits (nv : Fintype.card V = 16) (size : O.card = 9)
    (ord : ∀ B ⊆ O, B.card = 7 → 9 ≤ (F.collisions B).card)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card) :
    F.NineCredits O := by
  intro S sub sz tight
  have lo := F.nine_extension_lower ord sub sz (one S sub sz)
  rw [sum_tsub_distrib _ lo, F.extension_six_sum nv sz, tight, nine_exterior_roles nv size sub, sz]

/-- Choose an ordinary seven-set of minimum weight. At weight nine,
break ties by the number of tight six-subsets. -/
theorem nine_light (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (size : O.card = 9) (six : F.OrdinaryThree O)
    (seven : ∀ B ⊆ O, B.card = 7 → 8 ≤ (F.collisions B).card)
    (one : ∀ S ⊆ O, S.card = 6 → ∀ x ∉ O, 7 ≤ (F.collisions (insert x S)).card)
    (tight : ∃ S ⊆ O, S.card = 6 ∧ (F.collisions S).card = 3) :
    ∃ w : ℕ, (w = 8 ∨ w = 9) ∧ F.WeightTable O w (2*w) (if w = 8 then 30 else 33) ∧
      (w = 9 → F.NineCredits O) ∧
      ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card = w ∧ F.NineBest O B w := by
  by_cases eight : ∃ B ⊆ O, B.card = 7 ∧ (F.collisions B).card = 8
  · obtain ⟨B, sub, sz, wt⟩ := eight
    exact ⟨8, Or.inl rfl, F.weight_table nc (by decide) seven one,
      by simp, B, sub, sz, wt, F.tight_of_light six sub sz (by omega), by simp⟩
  have ord (B : Finset V) (sub : B ⊆ O) (sz : B.card = 7) : 9 ≤ (F.collisions B).card := by
    have := seven B sub sz
    have ne : (F.collisions B).card ≠ 8 := fun h => eight ⟨B, sub, sz, h⟩
    omega
  obtain ⟨S, so, sizeS, wtS⟩ := tight
  obtain ⟨A, ao, sizeA, wtA⟩ := F.nine_small_extension nv size one so sizeS wtS
  have val : (F.collisions A).card = 9 := le_antisymm wtA (ord A ao sizeA)
  let bases := (O.powersetCard 7).filter fun B => (F.collisions B).card = 9
  have mem : A ∈ bases := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨ao, sizeA⟩, val⟩
  obtain ⟨B, hb, best⟩ := exists_max_image bases (fun T => (F.tightSix T).card) ⟨A, mem⟩
  obtain ⟨hs, wt⟩ := mem_filter.mp hb
  obtain ⟨sub, sz⟩ := mem_powersetCard.mp hs
  exact ⟨9, Or.inr rfl, F.weight_table nc (by decide) ord one,
    fun _ => F.nine_credits nv size ord one, B, sub, sz, wt, F.tight_of_light six sub sz wt.le,
    fun _ T toO card weight => best T (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨toO, card⟩, weight⟩)⟩

end WildFour.Factorization
