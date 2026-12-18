module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-!
# Finite tournaments and the integer repair score

The vertex set is explicit. This lets us delete vertices or change arcs without
changing the ambient type. Colours may be unused.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical

abbrev Color := Fin 3

variable {α : Type*}

structure Tournament (V : Finset α) (G : α → α → Prop) : Prop where
  loopless : ∀ x ∈ V, ¬ G x x
  pair : ∀ x ∈ V, ∀ y ∈ V, x ≠ y → (G x y ↔ ¬ G y x)

def wins (V : Finset α) (G : α → α → Prop) (x : α) : Finset α :=
  V.filter (G x)

def deg (V : Finset α) (G : α → α → Prop) (x : α) : ℕ :=
  (wins V G x).card

def hits (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) (j : Color) : ℕ :=
  ((wins V G x).filter fun y => c y = j).card

def ValidAt (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) : Prop :=
  2 * hits V G c x (c x) ≤ deg V G x

def Valid (V : Finset α) (G : α → α → Prop) (c : α → Color) : Prop :=
  ∀ x ∈ V, ValidAt V G c x

def Colorable (V : Finset α) (G : α → α → Prop) : Prop :=
  ∃ c : α → Color, Valid V G c

def Reduced (V : Finset α) (G : α → α → Prop) : Prop :=
  (∀ x ∈ V, 3 ≤ deg V G x) ∧ (∀ x ∈ V, ∀ y ∈ V, deg V G x = 3 → deg V G y = 3 → x = y)

def slack (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) : ℤ :=
  (↑(deg V G x / 2) : ℤ) - ↑(hits V G c x (c x))

def flagged (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) : Prop :=
  slack V G c x = 1 ∧ ∃ j : Color, j ≠ c x ∧ hits V G c x j = deg V G x / 2 + 2

def rowScore (V : Finset α) (G : α → α → Prop) (c : α → Color) (x : α) : ℕ :=
  if slack V G c x ≤ -2 then 8
  else if slack V G c x = -1 then 5
  else if slack V G c x = 0 ∨ flagged V G c x then 2
  else 0

def score (V : Finset α) (G : α → α → Prop) (c : α → Color) : ℕ :=
  ∑ x ∈ V, rowScore V G c x

end MajorityTournament
