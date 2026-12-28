import Mathlib

namespace Prove2MeTransitiveSpheres

open Finset
open scoped Classical

noncomputable section

universe u

variable {V : Type u}

def IsOrientation (A : V → V → Prop) : Prop := ∀ x y, A x y → ¬ A y x

def IsVertexTransitive (A : V → V → Prop) : Prop := ∀ x y, ∃ e : A ≃r A, e x = y

def lexProd {α β : Type*} (Q : α → α → Prop) (H : β → β → Prop) : α × β → α × β → Prop :=
  fun a b => Q a.1 b.1 ∨ (a.1 = b.1 ∧ H a.2 b.2)

def cyclePower (n k : ℕ) : ZMod n → ZMod n → Prop :=
  fun x y => ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y = x + j

def IsRegularTournament (A : V → V → Prop) : Prop :=
  IsOrientation A ∧ IsVertexTransitive A ∧ (∀ x y, x ≠ y → A x y ∨ A y x) ∧
    ∃ d : ℕ, ∀ x, {y | A x y}.ncard = d ∧ {y | A y x}.ncard = d

inductive IsIterated : ∀ {V : Type u}, (V → V → Prop) → Prop
  | edgeless {V : Type u} [Finite V] {A : V → V → Prop} (h : ∀ x y, ¬ A x y) : IsIterated A
  | cycle {V : Type u} {A : V → V → Prop} (n k : ℕ) (hk : 1 ≤ k) (hn : 2 * k < n)
      (e : V ≃ ZMod n) (h : ∀ x y, A x y ↔ cyclePower n k (e x) (e y)) : IsIterated A
  | tournament {V : Type u} [Finite V] {A : V → V → Prop} (h : IsRegularTournament A) :
      IsIterated A
  | lex {V α β : Type u} {A : V → V → Prop} {Q : α → α → Prop} {H : β → β → Prop}
      (hQ : IsIterated Q) (hH : IsIterated H) (e : V ≃ α × β)
      (h : ∀ x y, A x y ↔ lexProd Q H (e x) (e y)) : IsIterated A

variable [Fintype V]

def out (A : V → V → Prop) (x : V) : Finset V := univ.filter (fun y => A x y)

def secondSphere (A : V → V → Prop) (x : V) : Finset V :=
  univ.filter (fun z => z ≠ x ∧ ¬ A x z ∧ ∃ y, A x y ∧ A y z)

end

end Prove2MeTransitiveSpheres
