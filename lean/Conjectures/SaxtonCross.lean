import Conjectures.SaxtonSides
import Conjectures.SaxtonExtreme

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable {i k l : I} {p q : J}
theorem two_weight (hkl : k ≠ l) (hpq : p ≠ q) (c : I → J → K) :
    weight c ones {k,l} {p,q} = c k p * c l q + c l p * c k q := by
  have ht : target ones ({k,l}:Finset I) = pairExp k l (0+1) (0+1) := by
    simp [target,ones,hkl,pairExp]
  rw [weight,ht,pair_step hkl _ (by simpa using hpq)]
  have h₁ := pure_coefficient (show l ∈ ({k,l}:Finset I) by simp) c {q}
  have h₂ := pure_coefficient (show k ∈ ({k,l}:Finset I) by simp) c {q}
  simp [pairExp] at h₁ h₂ ⊢
  rw [h₁,h₂]

variable [CharZero K]
theorem cross (hi : i ∈ R) (hkl : k ≠ l) (he : R.erase i = {k,l})
    (hn : ¬ Survives c ones R D) (hw : 3 ≤ (hits c D {i}).card)
    (hp : p ∈ D) (hz : c i p = 0) (hq : q ∈ D) (hpq : p ≠ q) :
    c k p * c l q + c l p * c k q = 0 := by
  have h₁ : (R.erase i).card = 2 := by simp [he,hkl]
  have h₂ := wide_fix hi hn (by omega) hp hz (B:={p,q}) (insert_subset hp (singleton_subset_iff.mpr hq))
    (by simp [hpq,h₁]) (by simp)
  rwa [he,two_weight hkl hpq] at h₂
end
end Saxton
