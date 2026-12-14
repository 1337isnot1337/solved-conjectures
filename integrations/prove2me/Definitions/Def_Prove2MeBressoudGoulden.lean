/- Adapted from Yassine Smara (Krabs-dev), https://github.com/Krabs-dev/bressoud-goulden-lean.
   Licensed under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
   Changes: platform namespace and removal of documentation comments. -/
import Mathlib

namespace Prove2MeBressoudGoulden

open Polynomial

structure Tournament (n : ℕ) where
  beats : Fin n → Fin n → Bool
  irrefl : ∀ x, beats x x = false
  total : ∀ x y, x ≠ y → (beats x y = true ↔ beats y x = false)

def words {n : ℕ} (a : Fin n → ℕ) : Finset (List (Fin n)) :=
  ((List.finRange n).flatMap (fun i => List.replicate (a i) i)).permutations.toFinset

def invPair {n : ℕ} (T : Tournament n) : List (Fin n) → ℕ
  | [] => 0
  | x :: xs => xs.countP (fun y => T.beats y x) + invPair T xs

def inv {n : ℕ} (T : Tournament n) (w : List (Fin n)) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    invPair T (w.filter (fun x => x = p.1 ∨ x = p.2))

def majPair {n : ℕ} (T : Tournament n) (v : List (Fin n)) : ℕ :=
  ∑ k : Fin v.length, if h : k.val + 1 < v.length then
    (if T.beats (v.get ⟨k.val + 1, h⟩) (v.get k) = true then k.val + 1 else 0) else 0

def maj {n : ℕ} (T : Tournament n) (w : List (Fin n)) : ℕ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
    majPair T (w.filter (fun x => x = p.1 ∨ x = p.2))

noncomputable def genPoly {n : ℕ} (a : Fin n → ℕ) (stat : List (Fin n) → ℕ) : ℕ[X] :=
  ∑ w ∈ words a, X ^ stat w

def Unimodal (p : ℕ[X]) : Prop :=
  ∃ c : ℕ, (∀ i j, i ≤ j → j ≤ c → p.coeff i ≤ p.coeff j) ∧
    (∀ i j, c ≤ i → i ≤ j → p.coeff j ≤ p.coeff i)

def Conjecture : Prop :=
  ∀ (n : ℕ) (T : Tournament n) (a : Fin n → ℕ),
    Unimodal (genPoly a (inv T)) ∧ Unimodal (genPoly a (maj T))

end Prove2MeBressoudGoulden
