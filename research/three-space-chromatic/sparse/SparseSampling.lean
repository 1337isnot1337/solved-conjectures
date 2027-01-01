import SparseWitness
import Mathlib.Algebra.BigOperators.Field

/-!
# Passing from a thinned sample to a deterministic input

The sample space and its nonnegative weights are arbitrary and finite.
The estimates on the thinned score and on the trimming cost are inputs.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [Fintype V] [DecidableEq V]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (G : SimpleGraph V) (I : Finset ℕ) {t : ℕ}

theorem total_thin (X : Finset V) (i : Fin t) :
    (t : R) * (∑ l, total R G I 1 (thin X i l)) ≤
      Fintype.card (V → Fin t) * total R G I t X := by
  have p : (0 : R) < t := Nat.cast_pos.mpr (Fin.pos i)
  unfold total
  rw [sum_comm,mul_sum,mul_sum]
  apply sum_le_sum
  intro k _
  have u : (t : R)*t * (∑ l, (cost G k 1 (thin X i l) : R)) ≤
      Fintype.card (V → Fin t) * (cost G k t X : R) := by
    exact_mod_cast cost_thin G k X i
  unfold price
  rw [← sum_div]
  simp only [Nat.cast_one]
  field_simp
  linarith

theorem total_erase (X D : Finset V) (ht : 0 < t) :
    total R G I t X ≤ total R G I t (X \ D) + (I.card : R)*D.card := by
  have p : (0 : R) < t := Nat.cast_pos.mpr ht
  have e (k : ℕ) (_ : k ∈ I) :
      price R G k t X ≤ price R G k t (X \ D) + D.card := by
    have u : (cost G k t X : R) ≤ cost G k t (X \ D) + 2*(t : R)*D.card := by
      exact_mod_cast erase_bound G X D k t
    unfold price
    field_simp
    linarith
  simpa only [total,sum_add_distrib,sum_const,nsmul_eq_mul] using sum_le_sum e

theorem sampled {Ω : Type*} [Fintype Ω] (X F : Ω → Finset V) (w : Ω → R)
    (hw : ∀ o, 0 ≤ w o) (i : Fin t) (D a μ : R) (ha : 0 < a) (hd : a ≤ D)
    (p : 0 < μ) (mean : ∑ o, w o * (X o).card = μ)
    (score : (D-a/2)*μ ≤ ∑ o, w o *
      ((t : R) * (∑ l, total R G I 1 (thin (X o) i l)) / Fintype.card (V → Fin t)))
    (trim : ∑ o, w o * ((I.card : R)*(F o).card) ≤ a/4*μ) :
    ∃ o, (X o \ F o).Nonempty ∧
      (D-a)*(X o \ F o).card ≤ total R G I t (X o \ F o) := by
  have : Nonempty (V → Fin t) := ⟨fun _ => i⟩
  have cp : (0 : R) < Fintype.card (V → Fin t) := Nat.cast_pos.mpr Fintype.card_pos
  by_contra! no
  have each (o : Ω) (_ : o ∈ (univ : Finset Ω)) :
      w o * ((t : R) * (∑ l, total R G I 1 (thin (X o) i l)) /
        Fintype.card (V → Fin t)) ≤
      (D-a)*(w o*(X o).card) + w o*((I.card : R)*(F o).card) := by
    have low : total R G I t (X o \ F o) ≤ (D-a)*(X o).card := by
      by_cases m : (X o \ F o).Nonempty
      · exact (no o m).le.trans (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card sdiff_subset)) (sub_nonneg.mpr hd))
      rw [not_nonempty_iff_eq_empty.mp m]
      have zero (k : ℕ) : price R G k t ∅ = 0 := by
        have u := cost_le G t ∅ (fun _ => (none : Option (Fin k)))
        simp [charge,holes,conflicts] at u
        simp [price,u]
      simp only [total,zero,sum_const_zero]
      exact mul_nonneg (sub_nonneg.mpr hd) (Nat.cast_nonneg _)
    have l := (div_le_iff₀ cp).mpr ((total_thin (R := R) G I (X o) i).trans_eq (mul_comm _ _))
    have e := total_erase (R := R) G I (X o) (F o) (Fin.pos i)
    have b := l.trans (e.trans (add_le_add_left low _))
    have z := mul_le_mul_of_nonneg_left b (hw o)
    linarith only [z]
  have agg := sum_le_sum each
  rw [sum_add_distrib,← mul_sum,mean] at agg
  linarith only [agg,score,trim,mul_pos ha p]

end
end SparseColour
