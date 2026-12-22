import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeHartRowleySigned

abbrev Window (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

def invol {n : ℕ} (w : Window n) : Prop :=
  ∀ i, w.1 (w.1 i) = i ∧ w.2 (w.1 i) = w.2 i

def entry {n : ℕ} (w : Window n) (i : Fin n) : ℤ :=
  let v : ℤ := ((w.1 i).val : ℤ) + 1
  if w.2 i then -v else v

def negatives {n : ℕ} (w : Window n) : ℕ :=
  (Finset.univ.filter fun i => w.2 i = true).card

def lenD {n : ℕ} (w : Window n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ entry w p.2 < entry w p.1).card +
  (Finset.univ.filter fun p : Fin n × Fin n =>
    p.1 < p.2 ∧ entry w p.1 + entry w p.2 < 0).card

def oneMode (a : ℕ → ℕ) : Prop :=
  ∃ m, (∀ j < m, a j ≤ a (j+1)) ∧ ∀ j ≥ m, a (j+1) ≤ a j

def fixed {n : ℕ} (w : Window n) (neg : Bool) : ℕ :=
  (Finset.univ.filter fun i => w.1 i = i ∧ w.2 i = neg).card

noncomputable def count (n a b k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Window n =>
    invol w ∧ fixed w false = a ∧ fixed w true = b ∧ lenD w + negatives w = k).card

end Prove2MeHartRowleySigned
