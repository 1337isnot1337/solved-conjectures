import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeSearlesFacets

abbrev Vector8 := Fin 8 → ℝ

noncomputable def weight : Vector8 := ![35,73,96,143,192,402,420,804]

noncomputable def total (x : Vector8) (a : Finset (Fin 8)) : ℝ := ∑ i ∈ a, x i

def chamber : Set Vector8 :=
  {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧
    ∀ a b, total weight a < total weight b → total x a ≤ total x b}

def facet (f : Set Vector8) : Prop :=
  (∃ (l : Vector8 →ₗ[ℝ] ℝ) (c : ℝ), (∀ x ∈ chamber, l x ≤ c) ∧
      f = {x ∈ chamber | l x = c}) ∧
  Module.finrank ℝ (Submodule.span ℝ {v | ∃ x ∈ f, ∃ y ∈ f, v = x-y}) = 6

end Prove2MeSearlesFacets
