import Mathlib

namespace Prove2MeFixedPerimeter

abbrev Multiplicities (n : ℕ) := Fin n → Fin (n+1)

def perimeter {n : ℕ} (p : Multiplicities n) : ℕ :=
  let maxima := (Finset.univ : Finset (Fin n)).filter (fun i => 0 < (p i).val)
  maxima.sup (fun i => i.val+1) + (∑ i, (p i).val) - 1

def countD (j k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Multiplicities n)).filter (fun p =>
    (∃ i, 0 < (p i).val) ∧ perimeter p = n ∧
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => 0 < (p i).val ∧ k ≤ (p i).val)).card = j)).card

def countO (j k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Multiplicities n)).filter (fun p =>
    (∃ i, 0 < (p i).val) ∧ perimeter p = n ∧
    ((Finset.univ : Finset (Fin n)).filter
      (fun i => 0 < (p i).val ∧ k ∣ (i.val+1))).card = j)).card

end Prove2MeFixedPerimeter
