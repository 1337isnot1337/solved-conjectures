import Conjectures.GrekosGrowthDefs

/-! Labelled positions for the omission construction. A row prescribes
residues, one for each of its positions. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

structure Scheme (I : Type) where
  len : I → ℕ
  value : (i : I) → Fin (len i) → ℕ

structure Device {I : Type} (a : Scheme I) (P T : Set ℕ) (m R r H N : ℕ) : Prop where
  high : R < H
  last : H ≤ N
  target : m ∣ N
  sub : T ⊆ {x | R < x ∧ x ∈ P}
  cover : ∀ i, ∀ n ≥ H, ∀ c ≤ R, (∑ j, a.value i j) + c ≡ n [MOD m] →
    Rep T (a.len i) (n-c)
  force : ∀ x : Fin r → ℕ, (∀ j, x j < H ∨ x j ∈ T) → ∑ j, x j = N →
    ∃ i, ∃ f : Fin (a.len i) ↪ Fin r, ∀ j, x (f j) ≡ a.value i j [MOD m]

structure Gap (P S T : Set ℕ) (h k m R b H N : ℕ) : Prop where
  high : R < H
  last : H ≤ N
  target : m ∣ N
  sub : T ⊆ {x | R < x ∧ x ∈ P}
  base : ∀ n ≥ H, Rep (insert b T) h n
  extra : ∀ n ≥ H, Rep T k n
  omission : ¬ Rep ({x | x < H ∧ x ∈ S} ∪ T) (k-1) N

end
end GrekosOrderGrowth
