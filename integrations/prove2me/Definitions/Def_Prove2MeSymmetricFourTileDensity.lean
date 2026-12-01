import Mathlib

namespace Prove2MeSymmetricFourTileDensity

noncomputable def prefixDensity (A : Set ℤ) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter (fun a => (a : ℤ) ∈ A)).card : ℝ) / N

noncomputable def upperDensity (A : Set ℤ) : ℝ := Filter.limsup (prefixDensity A) Filter.atTop

noncomputable def lowerDensity (A : Set ℤ) : ℝ := Filter.liminf (prefixDensity A) Filter.atTop

def tile (a b : ℕ) : Set ℤ := {0, (a : ℤ), (b : ℤ), (a : ℤ) + b}

def translate (T : Set ℤ) (c : ℤ) : Set ℤ := {x | x-c ∈ T}

def Packs (T A : Set ℤ) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → Disjoint (translate T p) (translate T q)

def Covers (T A : Set ℤ) : Prop :=
  ∀ z : ℤ, ∃ p ∈ A, z ∈ translate T p

noncomputable def packing (T : Set ℤ) : ℝ :=
  sSup {v : ℝ | ∃ A : Set ℤ, Packs T A ∧ v = upperDensity A}

noncomputable def covering (T : Set ℤ) : ℝ :=
  sInf {v : ℝ | ∃ A : Set ℤ, Covers T A ∧ v = lowerDensity A}

end Prove2MeSymmetricFourTileDensity
