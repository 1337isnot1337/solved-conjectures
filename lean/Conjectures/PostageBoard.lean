import Conjectures.PostageAlmost

namespace Postage
open Finset
noncomputable section

open Filter
open scoped Topology
variable {h n m k r : ℕ} {pos : Bool} {A B : Finset ℤ} {x y : ℤ}

variable {D d Q u v : ℕ} {C L : ℝ}

variable {b M P t s : ℕ}

/-- A bucket assigns each incident vertex a position and a slot.
A missing position marks nonincidence. -/
structure Board (h : ℕ) (V C : Type) where
  mark : V → ℤ
  row : C → V → Option (Fin h)
  slot : C → V → ℕ

variable {V E : Type} {G : Board h V E} {e : Fin h → V} {a : E}

def Fits (G : Board h V E) (a : E) (e : Fin h → V) :=
  (∀ i, G.row a (e i) = some i) ∧ ∀ b ≠ a, ∃ i, G.row b (e i) = none

theorem Fits.inj (hg : Fits G a e) : Function.Injective e := by
  intro i j he
  exact Option.some.inj (by rw [← hg.1 i,he,hg.1])

def Suitable (G : Board h V E) (pos : Bool) (s : ℕ) :=
  (pos = true → ∀ v, 0 ≤ G.mark v) ∧ (∀ a v, G.slot a v < s^h)

/-- A shift of h blocks leaves space for negative rounding errors.
A usable block has all h possible coarse sums in the same bucket. -/
def Good (G : Board h V E) (s m : ℕ) :=
  ∃ a, ∀ z : ℤ, (m:ℤ) - h - h < z → z ≤ (m:ℤ) - h →
    ∀ l : ℕ, l < s^h → ∃ e, Fits G a e ∧ (∀ i, G.slot a (e i) = l) ∧
      (∑ i, G.mark (e i)) = z

def Placed (pos : Bool) (h n k Q : ℕ) :=
  ∃ (V E : Type) (fv : Fintype V) (_ : Fintype E)
    (G : Board h V E) (b s t : ℕ) (T : Finset ℕ),
    0 < b ∧ 0 < s ∧ Q*t ≤ (Q+1)*s ∧ @Fintype.card V fv ≤ k*b*t ∧
    Suitable G pos s ∧ T.card ≤ (k/Q*b)^h ∧
    ∀ m ≤ n*b^h, m ∉ T → Good G s m

def Filled [Fintype V] (G : Board h V E) (pos : Bool) (s Q u : ℕ) :=
  ∃ (A : Finset ℤ) (P : ℕ), Allowed pos A ∧
    (Q+1)*s*A.card ≤ (Q+2)*Fintype.card V*u ∧ u^h ≤ P ∧ P ≤ 2*u^h ∧
    ∀ m : ℕ, Good G s (m/P) → Rep A h m

def Lifts (h : ℕ) :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {pos : Bool} {s : ℕ} (G : Board h V E),
    0 < s → Suitable G pos s → ∀ Q : ℕ, ∃ D d : ℕ, 0 < D ∧ 0 < d ∧
    ∀ᶠ t in atTop, Filled G pos s Q (scale D d t)

end
end Postage
