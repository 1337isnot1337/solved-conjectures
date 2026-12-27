import GrekosSegmentReflect

/-!
# Choosing one replacement across many pivot fibers

Each first option forbids at most m+1 replacements. In a fiber of
size at least 4(m+1), at least half the replacements retain at least
half the first options. Counting these incidences in the opposite
order gives a single replacement for many fibers.
-/

namespace GrekosScalar
open Finset

variable {m n P Q : ℕ}

/-- One replacement retains a fraction at least 1/(2Q) in each of
a collection of fibers of density at least 1/(2P). -/
theorem segment_pairs {X : Type*} [Fintype X] (hn : 0 < n)
    (room : 4*(m+1)*Q ≤ n) (S : Finset X) (U : X → Finset (Fin n))
    (F : X → Fin n → Finset (Fin n))
    (mass : Fintype.card X * n ≤ P * ∑ t ∈ S, (U t).card)
    (many : ∀ t ∈ S, n ≤ Q * (U t).card)
    (small : ∀ t ∈ S, ∀ b ∈ U t, (F t b).card ≤ m+1) :
    ∃ (c : Fin n) (V : Finset X), V ⊆ S ∧ Fintype.card X ≤ 2*P*V.card ∧
      ∀ t ∈ V, c ∈ U t ∧ n ≤ 2*Q*((U t).filter fun b => c ∉ F t b).card := by
  let keep (t : X) (c : Fin n) := (U t).filter fun b => c ∉ F t b
  let choices (t : X) := (U t).filter fun c => (U t).card ≤ 2*(keep t c).card
  let rows (c : Fin n) := S.filter fun t => c ∈ choices t
  have half (t) (ht : t ∈ S) : (U t).card ≤ 2 * (choices t).card := by
    have pos : 0 < Q := Nat.pos_of_ne_zero fun hz => by
      have h := many t ht
      rw [hz, zero_mul] at h
      omega
    have large : 4*(m+1) ≤ (U t).card := by
      apply Nat.le_of_mul_le_mul_right _ pos
      exact room.trans ((many t ht).trans_eq (mul_comm _ _))
    have few := few_unsuitable (pool := U t) (U t) (F t) (small t ht)
    have both := card_filter_add_card_filter_not (s := U t)
      (fun c => (U t).card ≤ 2 * (keep t c).card)
    simp only [not_le] at both
    unfold choices keep at *
    omega
  have count : (∑ t ∈ S, (choices t).card) = ∑ c, (rows c).card := by
    simp only [rows, card_filter]
    rw [sum_comm]
    simp
  have ne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le (f := fun _ => Fintype.card X)
    (g := fun c => 2 * P * (rows c).card) ne (by
      calc
        _ = Fintype.card X * n := by simp [mul_comm]
        _ ≤ _ := mass
        _ ≤ _ := Nat.mul_le_mul_left P (sum_le_sum half)
        _ = _ := by rw [← mul_sum, count, ← mul_sum]; ring)
  refine ⟨c, rows c, filter_subset _ _, hc, ?_⟩
  intro t ht
  obtain ⟨hs, h⟩ := mem_filter.mp ht
  obtain ⟨hu, enough⟩ := mem_filter.mp h
  exact ⟨hu, (many t hs).trans ((Nat.mul_le_mul_left Q enough).trans_eq (by
    change Q * (2 * (keep t c).card) = 2 * Q * (keep t c).card
    ring))⟩

end GrekosScalar
