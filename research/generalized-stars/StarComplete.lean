import StarSteiner

/-!
# Completing a design by one point

The short blocks determine which blocks receive the new point.
Deleting it recovers every level of the original family of subsets.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A]

/-- Keep the blocks of size k and adjoin z to the remaining blocks. -/
def addPoint (z : A) (k : ℕ) (B : Finset (Finset A)) : Finset (Finset A) :=
  B.image fun X => if X.card = k then X else insert z X

/-- Unique coverage of the old (i+1)-sets, and of the old i-sets by short
blocks, gives a Steiner system after adjoining z to those short blocks. -/
theorem complete_design {B : Finset (Finset A)} {i k : ℕ} (z : A) (hk : i+2 ≤ k)
    (sub : ∀ X ∈ B, z ∉ X) (shapes : ∀ X ∈ B, X.card = k ∨ X.card = k-1)
    (cover : ∀ P : Finset A, z ∉ P → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X)
    (small : ∀ P : Finset A, z ∉ P → P.card = i →
      ∃! X, X ∈ B ∧ P ⊆ X ∧ X.card = k-1) :
    IsSteiner (addPoint z k B) (i+1) k ∧ ∀ r : ℕ,
      (((addPoint z k B).biUnion (powersetCard r)).filter fun F => z ∉ F) =
        B.biUnion (powersetCard r) := by
  let f (X : Finset A) := if X.card = k then X else insert z X
  have keep (X : Finset A) : X ⊆ f X := by
    unfold f
    split
    · exact Subset.rfl
    exact subset_insert _ _
  have reduce {P X : Finset A} (h : P ⊆ f X) : P.erase z ⊆ X := by
    apply subset_insert_iff.mp
    apply h.trans
    unfold f
    split
    · exact subset_insert _ _
    exact Subset.rfl
  have old {P X : Finset A} (out : z ∉ P) (h : P ⊆ f X) : P ⊆ X := by
    simpa only [erase_eq_of_notMem out] using reduce h
  unfold addPoint
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro T ht
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ht
    split
    · assumption
    rw [card_insert_of_notMem (sub X hx)]
    have := shapes X hx
    omega
  · intro P hp
    by_cases zp : z ∈ P
    · obtain ⟨X, ⟨hx, px, sz⟩, unique⟩ :=
        small (P.erase z) (notMem_erase _ _) (by rw [card_erase_of_mem zp, hp, Nat.add_sub_cancel])
      refine ⟨f X, ⟨mem_image_of_mem f hx, ?_⟩, ?_⟩
      · unfold f
        rw [ite_eq_right (show X.card ≠ k by omega)]
        exact subset_insert_iff.mpr px
      rintro T ⟨ht, pt⟩
      obtain ⟨Y, hy, rfl⟩ := mem_image.mp ht
      have short : Y.card = k-1 := (shapes Y hy).resolve_left fun full =>
        sub Y hy (by simpa [full] using pt zp)
      exact congrArg f (unique Y ⟨hy, reduce pt, short⟩)
    obtain ⟨X, ⟨hx, px⟩, unique⟩ := cover P zp hp
    refine ⟨f X, ⟨mem_image_of_mem f hx, px.trans (keep X)⟩, ?_⟩
    rintro T ⟨ht, pt⟩
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp ht
    exact congrArg f (unique Y ⟨hy, old zp pt⟩)
  intro r
  ext F
  constructor
  · intro h
    obtain ⟨mem, out⟩ := mem_filter.mp h
    obtain ⟨T, ht, ft⟩ := mem_biUnion.mp mem
    obtain ⟨X, hx, rfl⟩ := mem_image.mp ht
    obtain ⟨fx, sz⟩ := mem_powersetCard.mp ft
    exact mem_biUnion.mpr ⟨X, hx, mem_powersetCard.mpr ⟨old out fx, sz⟩⟩
  intro h
  obtain ⟨X, hx, mem⟩ := mem_biUnion.mp h
  obtain ⟨fx, sz⟩ := mem_powersetCard.mp mem
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨f X, mem_image_of_mem f hx,
    mem_powersetCard.mpr ⟨fx.trans (keep X), sz⟩⟩, fun hz => sub X hx (fx hz)⟩

end Stars
