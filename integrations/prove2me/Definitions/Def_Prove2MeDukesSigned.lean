import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeDukesSigned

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

noncomputable def freq (n p k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Window n =>
    invol w ∧ negatives w % 2 = p ∧ lenD w = k).card

end Prove2MeDukesSigned
