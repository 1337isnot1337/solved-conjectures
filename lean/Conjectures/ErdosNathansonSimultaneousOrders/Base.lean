import Conjectures.ErdosNathansonSimultaneousOrders.Stage

/-!
# The auxiliary elements and the group keys of one stage
-/

namespace ErdosNathansonSimultaneousOrders

open Finset

open scoped Classical in
/-- What the later parts of a stage use about the fixed auxiliary set `U`: `Cm` are the common
auxiliaries and `res y 0`, `res y 1` the two reserved for `y ∈ Ys`. -/
structure Base (w Q : ℕ) (R : Set ℕ) (O : Finset ℕ) (b c X J : ℕ) (U Cm Ys : Finset ℕ)
    (res : ℕ → Fin 2 → ℕ) : Prop where
  hw : 3 ≤ w
  hQ : 0 < Q
  hbc : (c : ZMod Q) ≠ b
  hbO : b ∈ O
  hOR : ∀ x ∈ O, x ∉ R
  hOS : Sidon (↑O ∪ R)
  hOX : ∀ x ∈ O, x < X
  hJX : J < X
  hUX : ∀ u ∈ U, X ≤ u ∧ u ≤ 2 * X
  hUR : ∀ u ∈ U, u ∉ R
  hUO : ∀ u ∈ U, u ∉ O
  hCm : Cm ⊆ U
  hYs : ∀ y ∈ Ys, y ∈ O ∧ y ≠ b
  hres : ∀ y ∈ Ys, ∀ e, res y e ∈ U ∧ res y e ∉ Cm
  hresinj : ∀ y ∈ Ys, ∀ y' ∈ Ys, ∀ e e', res y e = res y' e' → y = y' ∧ e = e'
  hF'b : ∀ f ∈ (O ∪ U).erase b, (f : ZMod Q) ≠ b
  hind : Indep R O (20 * X) U
  hsid : Sidon (↑(O ∪ U ∪ (range (J + 1)).filter (· ∈ R)) : Set ℕ)

/-- A group of `key.1` new entries of class `c` with sum `n - key.2`. -/
structure KeyProp (w Q : ℕ) (R : Set ℕ) (O U Cm Ys : Finset ℕ) (res : ℕ → Fin 2 → ℕ)
    (b c X : ℕ) (key : ℕ × ℕ) : Prop where
  size : key.1 = w - 1 ∨ key.1 = w - 2
  le : key.2 ≤ 8 * X
  cls : (key.2 : ZMod Q) = b + ((w : ZMod Q) + 1) * c - (key.1 : ZMod Q) * c
  noD : ∀ D : Multiset ℕ, D.card = w + 2 - key.1 →
    (∀ d ∈ D, d ∈ (O ∪ U).erase b ∨ (d ∈ R ∧ (d : ZMod Q) = c)) → D.sum ≠ key.2
  big : key.1 = w - 1 → ∃ (plus minus : Multiset ℕ) (c0 : ℕ),
    key.2 + minus.sum = plus.sum ∧ plus.card ≤ 4 ∧ minus.card ≤ 1 ∧ (∀ z ∈ plus, z ∈ O ∪ U) ∧
    (∀ z ∈ minus, z ∈ O) ∧ c0 ∈ Cm ∧ c0 ∈ plus
  small : key.1 = w - 2 → ∃ y ∈ Ys, key.2 = y + b + res y 0 + res y 1

end ErdosNathansonSimultaneousOrders
