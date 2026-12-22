import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeVincularMeans

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Pattern (d : ℕ) := Σ k : Fin (d+1), Perm k.val × Finset (Fin k.val)

def fitsPattern {k n : ℕ} (p : Perm k) (a : Finset (Fin k)) (w : Perm n)
    (f : Fin k → Fin n) : Prop :=
  StrictMono f ∧ (∀ i j, p i < p j ↔ w (f i) < w (f j)) ∧
    ∀ i ∈ a, ∀ j : Fin k, j.val = i.val+1 → (f j).val = (f i).val+1

noncomputable def evaluate {n d : ℕ} (ps : List (Pattern d)) (w : Perm n) : ℕ :=
  (ps.map fun p => (Finset.univ.filter (fitsPattern p.2.1 p.2.2 w)).card).sum

abbrev Stat := (n : ℕ) → Perm n → ℕ

noncomputable def mean (s : Stat) (n : ℕ) : ℚ :=
  (∑ w : Perm n, (s n w : ℚ)) / n.factorial

end Prove2MeVincularMeans
