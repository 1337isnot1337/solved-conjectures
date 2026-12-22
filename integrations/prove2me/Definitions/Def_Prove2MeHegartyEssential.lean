import Mathlib

open Filter
open scoped Topology

namespace Prove2MeHegartyEssential

def sufficient (A : Set ℕ) (h : ℕ) : Prop :=
  0 < h ∧ ∀ᶠ n : ℕ in atTop, ∃ f : Fin h → ℕ, (∀ i, f i ∈ A) ∧ ∑ i, f i = n

def essential (A : Set ℕ) (S : Finset ℕ) : Prop :=
  ↑S ⊆ A ∧ (¬ ∃ h, sufficient (A \ ↑S) h) ∧
    ∀ T : Finset ℕ, T ⊂ S → ∃ h, sufficient (A \ ↑T) h

def counts (h k : ℕ) : Set ℕ :=
  {m | ∃ A : Set ℕ, 0 ∉ A ∧ IsLeast {j | sufficient A j} h ∧
    ∃ F : Finset (Finset ℕ), F.card = m ∧ ∀ S ∈ F, S.card = k ∧ essential A S}

noncomputable def diam (k N : ℕ) : ℕ :=
  sInf {t : ℕ | ∃ S : Finset (ZMod N), S.card = k ∧ 0 ∉ S ∧
    ∀ z : ZMod N, ∃ j ≤ t, ∃ f : Fin j → ZMod N, (∀ i, f i ∈ S) ∧ ∑ i, f i = z}

noncomputable def ratio (k : ℕ) : ℝ :=
  liminf (fun N : ℕ => (diam k N : ℝ) / (k * (N : ℝ) ^ (1 / (k : ℝ)))) atTop

end Prove2MeHegartyEssential
