import Conjectures.UlamOddDefs
import Conjectures.UlamLink
import Conjectures.UlamEmbedBase

namespace Ulam.Odd.Align
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n : ℕ}

def height (n : ℕ) (t : ℝ) := ⌈t * log n⌉₊

structure Source (d : ℕ) (C t : ℝ) (Q : System (Fin n)) : Prop where
  uniform : Uniform (d+1) Q
  cap : ∀ s : Finset (Fin n), 1 ≤ s.card → s.card ≤ d+1 →
    (codegree Q s:ℝ) ≤ C * (height n t:ℝ)^(d+1-s.card)
  proj : ∀ j : ℕ, 1 ≤ j → j ≤ d → ∃ P : System (Fin n), Uniform j P ∧
    (P.card:ℝ) ≤ C * (height n t:ℝ)^j ∧
    t^(d+1) ≤ C * ((Q.filter fun e => ∃ s ∈ P, s ⊆ e).card:ℝ)
  rows : ∃ P : Finset (Fin n), (P.card:ℝ) ≤ C * height n t ∧
    t^(d+1) ≤ C * ∑ y ∈ P, min (degree Q y:ℝ) (t^d)

structure Target (d K : ℕ) (C t z : ℝ) (R : System (Fin n))
    (l : Finset (Fin n) → Finset (Fin n)) : Prop where
  uniform : Uniform (d+1) R
  mass : (n:ℝ)^d * t^(d+1) ≤ C * z^2 * R.card
  light : ∀ e ∈ R, ((l e).card:ℝ) ≤ (log n)^K
  bound : ∀ s : Finset (Fin n), ∀ i, s.card = d →
    ((R.filter fun e => s ⊆ e ∧ i ∈ l e).card:ℝ) ≤ (log n)^K

/-- A common family with no repeated labels on its target edges. -/
def Lemma (d : ℕ) : Prop :=
  ∀ (K : ℕ) (C : ℝ), 1 ≤ C → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    ∀ {t z : ℝ}, Middle d n t → 1 ≤ z → z ≤ (log n)^K →
    ∀ {Q R : System (Fin n)} {l : Finset (Fin n) → Finset (Fin n)},
    Source d C t Q → Target d K C t z R l →
    Embed.Found Q R l (c*t*log n/(denom d n t + 2*log z))

end
end Ulam.Odd.Align
