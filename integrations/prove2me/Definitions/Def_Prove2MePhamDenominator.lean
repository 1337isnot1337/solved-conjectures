import Mathlib

namespace Prove2MePhamDenominator

open Polynomial

def word : List ℕ := [0,0,0,1,0,0,1,0,1,1]

def bit (w : List ℕ) (i : ℕ) : ℕ :=
  w.getD (i%w.length) 0

def RotationsDistinct (w : List ℕ) : Prop :=
  ∀ q r : Fin w.length,
    (∀ i : Fin w.length, bit w (q.val+i.val) = bit w (r.val+i.val)) → q=r

def cycleList (w : List ℕ) (k q : ℕ) : List ℕ :=
  let L := w.length*k
  let b := w.getD (if q=0 then w.length-1 else q-1) 0
  (List.range (L-1+b)).map (fun i => L-1-i+bit w (q+i))

def cycleSet (w : List ℕ) (k : ℕ) : Finset (Multiset ℕ) :=
  (Finset.range w.length).image (fun q => (cycleList w k q : Multiset ℕ))

def decrement : ℕ → Option ℕ
  | 0 => none
  | 1 => none
  | n+2 => some (n+1)

def forward (p : Multiset ℕ) : Multiset ℕ :=
  p.card ::ₘ (p.filterMap decrement)

def Level (C : Finset (Multiset ℕ)) (n : ℕ) : Set (Multiset ℕ) :=
  {p | (∀ a ∈ p, 0 < a) ∧
    (forward^[n]) p ∈ C ∧ (∀ j < n, (forward^[j]) p ∉ C)}

def OrbitLevelLimit (w : List ℕ) (H : PowerSeries ℚ) : Prop :=
  ∀ n, ∃ K, ∀ k, K ≤ k →
    ((Level (cycleSet w k) n).ncard : ℚ) = PowerSeries.coeff n H

noncomputable def denominator : Polynomial ℚ :=
  1-X^3-4*X^4-6*X^5

noncomputable def numerator : Polynomial ℚ :=
  10+4*X+10*X^2+8*X^3-14*X^4-34*X^5+14*X^6+2*X^7

end Prove2MePhamDenominator
