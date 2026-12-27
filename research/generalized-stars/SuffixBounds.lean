import SuffixCode
import SuffixLower
import SuffixScale
import SuffixGrowth
import Mathlib.FieldTheory.Finite.Basic

/-!
# Matching finite-relation bounds for successive suffixes

Adapt the finite-field construction from small.md to the single threshold
D(i,r), allowing one private label at each of the r coordinates. A prime
in a suitable interval gives an explicit factor for arbitrary alphabet
sizes. When the alphabet is exactly a field times the private labels, the
upper and lower bounds coincide under the first-suffix hypotheses.
-/

namespace Stars
open Finset

variable {n r i : ℕ}

/-- A polynomial evaluation word paired with one independent label per position. -/
theorem field_relation (B : Type*) [Field B] [Fintype B] (d : ℕ → ℕ)
    (lo : 1 ≤ i) (hi : i < r) (split : 1 < d i) (enough : r ≤ Fintype.card B)
    (fit : Fintype.card B * blockProduct d i r ≤ n) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧
      R.card = (Fintype.card B) ^ i * blockProduct d i r ^ r := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := B × Fin (blockProduct d i r)) (β := Fin n) (by simpa using fit)
  obtain ⟨C, size, code⟩ := polynomial_code (B := B) i hi.le enough
  simpa only [size] using lower_from_code d i lo hi split C code e

/-- The lower bound for any one active split, with a factor depending
only on the uniformity and the chosen split. -/
theorem suffix_lower_bound (d : ℕ → ℕ) (lo : 1 ≤ i) (hi : i < r) (split : 1 < d i)
    (pos : 0 < blockProduct d i r) (fit : blockProduct d i r ≤ n) :
    ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧
      n ^ i * blockProduct d i r ^ (r - i) ≤ (2 * r) ^ i * R.card := by
  have hr : 2 ≤ r := by omega
  rcases suffix_scale (n := n) hr pos with small | ⟨p, prime, enough, fit', scale⟩
  · let C : Finset (Fin r → Unit) := {fun _ => ()}
    have code : Determines C i := fun _ _ _ _ _ _ _ => Subsingleton.elim _ _
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
      (α := Unit × Fin (blockProduct d i r)) (β := Fin n) (by simpa using fit)
    obtain ⟨R, obs, size⟩ := lower_from_code d i lo hi split C code e
    exact ⟨R, obs, by simpa [size, C] using suffix_scale_small hi.le small⟩
  · let _ : Fact p.Prime := ⟨prime⟩
    obtain ⟨R, obs, size⟩ := field_relation (n := n) (ZMod p) d lo hi split
      (by rwa [ZMod.card]) (by rwa [ZMod.card])
    rw [ZMod.card] at size
    exact ⟨R, obs, by rw [size]; exact suffix_scale_prime hr hi.le scale⟩

variable (r n : ℕ) (d : ℕ → ℕ) (a : ℕ) (tail : List ℕ)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (sorted : (a :: tail).Pairwise (· < ·))
    (active : ∀ k, k ∈ a :: tail ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (late : r - a ≤ a + 1)
    (growth : ∀ i j, List.IsInfix [i,j] (a :: tail) →
      n ^ (j - i) ≤ d i * blockProduct d i r ^ (j - i))
include pos sorted active late growth

/-- Two-sided estimate for the finite optimization over relations. -/
theorem relation_bounds (small : blockProduct d a r ≤ n) :
    (∃ R : Finset (Fin r → Fin n), Obstructing R d ∧
      n ^ a * blockProduct d a r ^ (r - a) ≤ (2 * r) ^ a * R.card) ∧
    (∀ S : Finset (Fin r → Fin n), Obstructing S d →
      S.card ≤ n ^ a * blockProduct d a r ^ (r - a)) := by
  obtain ⟨lo, hi, split⟩ := (active a).mp (by simp)
  exact ⟨suffix_lower_bound d lo hi split (blockProduct_pos pos lo le_rfl) small,
    fun S => first_suffix_bound S r n d a tail (Fintype.card_fin r)
      (Fintype.card_fin n).le pos sorted active small late growth⟩

/-- Exact maximum when the ratio n / D(a,r) is the size of a field
with at least r elements. The assertion concerns the relation problem. -/
theorem relation_exact (B : Type*) [Field B] [Fintype B] (enough : r ≤ Fintype.card B)
    (eq : n = Fintype.card B * blockProduct d a r) :
    IsGreatest {m : ℕ | ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧ R.card = m}
      (n ^ a * blockProduct d a r ^ (r - a)) := by
  obtain ⟨lo, hi, split⟩ := (active a).mp (by simp)
  obtain ⟨R, obs, size⟩ := field_relation B d lo hi split enough (ge_of_eq eq)
  refine ⟨⟨R, obs, ?_⟩, ?_⟩
  · exact size.trans (by
      conv_rhs => rw [eq, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi.le])
  · have small : blockProduct d a r ≤ n :=
      (Nat.le_mul_of_pos_left _ (show 0 < Fintype.card B by omega)).trans_eq eq.symm
    rintro m ⟨S, hs, rfl⟩
    exact first_suffix_bound S r n d a tail (Fintype.card_fin r)
      (Fintype.card_fin n).le pos sorted active small late growth hs

end Stars
