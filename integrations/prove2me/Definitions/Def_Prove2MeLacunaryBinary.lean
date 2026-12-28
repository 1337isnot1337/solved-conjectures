import Mathlib

namespace Prove2MeLacunaryBinary

open Filter
open scoped Classical

noncomputable section

def GoodApprox (x t : ℝ) : Prop :=
  {p : ℤ × ℕ | 0 < p.2 ∧ Nat.Coprime p.1.natAbs p.2 ∧
      |x - (p.1 : ℝ) / p.2| < (p.2 : ℝ) ^ (-t)}.Infinite

def window (n : ℕ → ℕ) (m H : ℕ) : Finset ℕ :=
  (Finset.range (H*m+1)).filter fun x => m < H*x ∧ x ∈ Set.range n

def Choices (W S : Finset ℕ) (c : ℕ → ℤ) (m H : ℕ) : Prop :=
  0 ∈ S ∧ S.card ≤ H ∧
  (∀ s ∈ S, H*s + m ≤ H*m ∧ c s ≠ 0 ∧ (c s).natAbs ≤ H ∧
    ∃ (l : ℕ) (f : Fin l → ℤ), l ≤ H ∧ (∀ i, (f i).natAbs ∈ W) ∧
      (s : ℤ) = ∑ i, f i) ∧
  (2 : ℤ)^(H-1) ≤ |∑ s ∈ S.filter (· ≤ H), c s * 2^(H-s)|

def Component (U : Finset ℕ) (H l r : ℕ) : Prop :=
  l ≤ r ∧ l ∈ U ∧ r ∈ U ∧
  (∀ u ∈ U, u < l → u + H < l) ∧ (∀ u ∈ U, r < u → r + H < u) ∧
  ∀ u ∈ U, l ≤ u → u < r → ∃ v ∈ U, u < v ∧ v ≤ u + H ∧ v ≤ r

def Beats (n : ℕ → ℕ) (m H : ℕ) (y : ℝ) : Prop :=
  let W := window n m H
  y * m < (H : ℝ) * m ∧ ∃ (S : Finset ℕ) (c : ℕ → ℤ), Choices W S c m H ∧
    ∀ l r, Component ((S ×ˢ W).image fun p => p.1 + p.2) H l r → m < l →
      (∑ p ∈ (S ×ˢ W).filter (fun p => l ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ r),
        c p.1 * 2^(r-(p.1+p.2))) ≠ 0 → y * m < (l : ℝ)

end

end Prove2MeLacunaryBinary
