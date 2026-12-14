import Conjectures.FerayWordMarkedRuns

/-! Count marked sets by first choosing their exits. For fixed exits
all marks are in a small set of predecessors. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def runPool (g : S n) (r : ℕ) (E : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.range r ×ˢ (E ∪ cycleAnchors g)).image
    (fun p => (g^p.1)⁻¹ p.2)

theorem runPool_card (g : S n) (r : ℕ) (E : Finset (Fin n)) :
    (runPool g r E).card ≤ r * (E.card + cycleCount g) := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (cycleAnchors_card g) _))

theorem runPool_contains (g : S n) (A : Finset (Fin n)) :
    A ⊆ runPool g A.card (leavingMarks A g) := by
  intro x hx
  obtain ⟨k,hk,h⟩ := marked_run g A hx
  exact Finset.mem_image.mpr ⟨(k,(g^k) x),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk,h⟩, Perm.inv_eq_iff_eq.mpr rfl⟩

def exitSets (g : S n) (r m : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard r).filter (fun B => (leavingMarks B g).card = m)

theorem exitSets_bound (g : S n) (r m : ℕ) :
    (exitSets g r m).card ≤ (r * (m + cycleCount g))^r * n^m := by
  let f := fun B => leavingMarks B g
  let t := Finset.univ.powersetCard m (α := Fin n)
  have hf (B) (hB : B ∈ exitSets g r m) : f B ∈ t :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hB).2⟩
  have ht : t.card ≤ n^m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  apply Finset.card_le_mul_card_image_of_maps_to hf
  intro E hE
  have hs : ((exitSets g r m).filter (fun B => f B = E)) ⊆
      (runPool g r E).powersetCard r := by
    intro B hB
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hB
    have hr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
    exact Finset.mem_powersetCard.mpr ⟨by rw [← hr, ← he]; exact runPool_contains g B, hr⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_powersetCard]
  apply (Nat.choose_le_pow _ _).trans
  have h := runPool_card g r E
  rw [(Finset.mem_powersetCard.mp hE).2] at h
  exact Nat.pow_le_pow_left h r


end
end FerayConjugatePowerWord.Mixture
