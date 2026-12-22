import Conjectures.UlamRemove
import Conjectures.UlamPotential

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

/-- A bounded potential that pays for each extraction bounds the number
of nonempty parts. The potential only needs to depend on the edge count. -/
theorem greedy (φ : ℕ → ℝ) {b : ℝ} (hb : 0 < b) (start : 0 ≤ φ 0)
    (step : ∀ {m : ℕ} {H : Fin k → System V}, Inputs H m → 0 < m →
      ∃ F, Piece H F ∧ φ (m-F.card) + b ≤ φ m)
    (h : Inputs H m) : ∃ r, Split H r ∧ (r:ℝ)*b ≤ φ m := by
  induction m using Nat.strong_induction_on generalizing H with
  | h m ih =>
    by_cases z : m = 0
    · subst m
      exact ⟨0,empty_split h,by simpa using start⟩
    obtain ⟨F,g,cost⟩ := step h (Nat.pos_of_ne_zero z)
    have pos : 0 < F.card := by
      by_contra! lo
      rw [Nat.eq_zero_of_le_zero lo,Nat.sub_zero] at cost
      linarith only [cost,hb]
    obtain ⟨p,hp⟩ := g.images
    obtain ⟨r,part,lim⟩ := ih (m-F.card) (by omega) (residual p hp h)
    exact ⟨r+1,prepend p hp (card_pos.mp pos) part,by push_cast; linarith only [cost,lim]⟩

/-- Upper and lower bounds on the worst minimum number of parts, with
a lower example allowed to depend on n. -/
def Order (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
    (∀ ⦃m : ℕ⦄ (H : Fin k → System (Fin n)), Inputs H m →
      ∃ r, Split H r ∧ (r:ℝ) ≤ C * f n) ∧
    ∃ (m : ℕ) (H : Fin k → System (Fin n)), Inputs H m ∧
      ∀ r, Split H r → c * f n ≤ r

theorem example_cost (h : Inputs H m) (hk : 0 < k) (hm : 0 < m)
    {z : ℝ} (all : ∀ F, Piece H F → z * F.card ≤ m) :
    ∀ r, Split H r → z ≤ r := by
  intro r s
  rcases le_total 0 z with p|p
  · exact s.cost h hk p all hm
  exact p.trans (Nat.cast_nonneg _)

end
end Ulam
