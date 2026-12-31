import HookAdvance
import HookAdvanceEquality

/-! # All comparisons through n−2 away from the two possible obstructions -/

namespace HookAudit
open Gaps Cells Sporadic Formula

def coprimeEnds (a : Shape) : Prop :=
  (a.sum+1 = width a 0+a.length → (width a 0-1).Coprime (a.length-1)) ∧
  (a.sum = width a 0+a.length → (width a 0).Coprime a.length)

theorem early_refined {a : Shape} (shape : a.Pairwise (· ≥ ·))
    (pos : ∀ x ∈ a, 0 < x) (u : Unequal a) (seven : 7 ≤ a.sum)
    (apart : coprimeEnds a) :
    (∀ j < shift a, distribution (diagram a) j = 0) ∧
    distribution (diagram a) (shift a) = 1 ∧
    ∀ j, 1 ≤ j → j ≤ a.sum-2 →
      distribution (diagram a) (shift a + (j-1)) ≤ distribution (diagram a) (shift a + j) := by
  apply early_of_gaps shape pos u seven (by omega)
  intro G sem ne low
  by_contra! bad
  obtain ⟨m,big,form,_⟩ := equality_pattern shape pos u sem ne seven
    (fun i h => by have := low i h; omega) bad
  have one : m ∣ 1 := by
    rcases form with ⟨eq,p,q⟩|⟨eq,p,q⟩
    · exact (Nat.coprime_iff_gcd_eq_one.mp (apart.1 eq)) ▸ Nat.dvd_gcd p q
    exact (Nat.coprime_iff_gcd_eq_one.mp (apart.2 eq)) ▸ Nat.dvd_gcd p q
  exact (by omega : m ≠ 1) (Nat.dvd_one.mp one)

end HookAudit
