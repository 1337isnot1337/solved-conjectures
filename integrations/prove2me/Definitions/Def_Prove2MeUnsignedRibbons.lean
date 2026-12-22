import Mathlib

namespace Prove2MeUnsignedRibbons

open scoped Classical

abbrev Shape (n : ℕ) := Finset (Fin n × Fin n)
abbrev Weight (n : ℕ) := Fin n → Fin (n+1)
abbrev History (n : ℕ) := Fin (n+1) → Shape n

variable {n : ℕ}

def young (D : Shape n) : Prop :=
  ∀ p ∈ D, ∀ q : Fin n × Fin n, q ≤ p → q ∈ D

def adjacent (p q : Fin n × Fin n) : Prop :=
  Nat.dist p.1.val q.1.val + Nat.dist p.2.val q.2.val = 1

def ribbon (R : Shape n) : Prop :=
  (∀ U : Shape n, U ⊆ R → U.Nonempty → U ≠ R →
    ∃ p ∈ U, ∃ q ∈ R, q ∉ U ∧ adjacent p q) ∧
  ¬ ∃ a b c d : Fin n, b.val = a.val + 1 ∧ d.val = c.val + 1 ∧
    (a,c) ∈ R ∧ (a,d) ∈ R ∧ (b,c) ∈ R ∧ (b,d) ∈ R

def strip (H : History n) (i : Fin n) : Shape n := H i.succ \ H i.castSucc

noncomputable def histories (D : Shape n) (μ : Weight n) : Finset (History n) :=
  Finset.univ.filter fun H =>
    H 0 = ∅ ∧ H (Fin.last n) = D ∧ (∀ i, young (H i)) ∧
    ∀ i : Fin n, H i.castSucc ⊆ H i.succ ∧
      (strip H i).card = (μ i).val ∧ ribbon (strip H i)

def paritySign (H : History n) : ℤ :=
  ∏ i : Fin n, (-1 : ℤ) ^ (((strip H i).image Prod.fst).card - 1)

noncomputable def coeff (D E : Shape n) : ℤ :=
  ∑ μ ∈ (Finset.univ.filter fun μ : Weight n =>
    Antitone μ ∧ (∑ i, (μ i).val) = n),
    ((histories D μ).card : ℤ) * ∑ H ∈ histories E μ, paritySign H

noncomputable def standard (D : Shape n) : ℤ :=
  (histories D (fun i => ⟨1, by have := i.isLt; omega⟩)).card

end Prove2MeUnsignedRibbons
