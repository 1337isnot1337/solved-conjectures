import StarNestedCost

/-!
# Forced support on a suffix

When the suffix forces a coordinate of support at most A,
conditioning on more coordinates preserves the same bound.
-/

namespace Stars.Extras
open Finset
open Stars.Nested

variable {r n a g A : ℕ} {R : Finset (Fin r → Fin n)}
    {Z Y T : Finset (Fin r)}

/-- Every a-set of Z forces a point in its complement that is outside Y. -/
def Forces (R : Finset (Fin r → Fin n)) (a A : ℕ) (Z Y : Finset (Fin r)) : Prop :=
  ∀ P ⊆ Z, P.card = a → ∃ x ∈ Z \ P, x ∉ Y ∧ peak R P x ≤ A

/-- If g-j points of Z are unknown, omit j known members of Y to
form the required a-set. Its target has to be one of the unknowns. -/
theorem cheap_step (size : Z.card = a+g) (force : Forces R a A Z Y)
    (sub : Y ⊆ Z) (apart : Disjoint T Y)
    (low : g ≤ (T ∩ Z).card + Y.card) (high : (T ∩ Z).card ≤ g) :
    ∃ x ∈ T ∩ Z, peak R Tᶜ x ≤ A := by
  obtain ⟨E, ey, count⟩ := exists_subset_card_eq
    (show g - (T ∩ Z).card ≤ Y.card by omega)
  have sep : Disjoint (T ∩ Z) E :=
    disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right ey apart)
  let P := Z \ ((T ∩ Z) ∪ E)
  have total : P.card = a := by
    unfold P
    rw [card_sdiff_of_subset (union_subset inter_subset_right (ey.trans sub)),
      card_union_of_disjoint sep]
    omega
  obtain ⟨x, hx, fresh, cost⟩ := force P sdiff_subset total
  obtain ⟨xz, out⟩ := mem_sdiff.mp hx
  have hit : x ∈ T ∩ Z := by
    by_contra miss
    exact out (mem_sdiff.mpr ⟨xz, fun h => fresh (ey ((mem_union.mp h).resolve_left miss))⟩)
  have known : P ⊆ Tᶜ := by
    intro y hy
    obtain ⟨yz, away⟩ := mem_sdiff.mp hy
    exact mem_compl.mpr fun yt => away (mem_union_left _ (mem_inter.mpr ⟨yt,yz⟩))
  exact ⟨x, hit, (peak_mono R known x).trans cost⟩

end Stars.Extras
