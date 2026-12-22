import Conjectures.Erdos866Triangle
import Conjectures.Erdos866Fibonacci
import Conjectures.Erdos866Boundary

/-!
Erlbacher's five-positive-summand conjecture. We formalize the separate
large-order theorem and the example showing why the conjectured range
cannot be enlarged downwards. The proof here does not deduce that the
range of the large-order theorem starts at 13.
-/
namespace E866
open Finset

/-- Every sufficiently large set avoiding the witness, of size at
least n+z(n), consists of all odds and exactly z(n) admissible evens. -/
theorem classification (n : ℕ) (hn : F threshold ≤ n)
    (A : Finset ℕ) (ha : A ⊆ Icc 1 (2*n)) :
    (n+z n ≤ A.card ∧ ¬Witness A) ↔
    ∃ E ⊆ Icc 1 n, Free E ∧ E.card = z n ∧ A = pack n E := by
  constructor
  · rintro ⟨hc,hw⟩
    have hc' := count ha
    have hz := z_large hn
    have he : halves n A ⊆ Icc 1 n := filter_subset _ _
    have ht : threshold ≤ (halves n A).card := by omega
    have hf := (structure_theorem ha (by omega) ht).mp hw
    have hmax := free_bound he hf
    have hem : holes n A = ∅ := card_eq_zero.mp (by omega)
    refine ⟨_,he,hf,by omega,?_⟩
    simpa only [hem, union_empty] using partition ha
  rintro ⟨E,he,hf,hz,rfl⟩
  refine ⟨by rw [pack_card, hz], free_avoids ha ?_⟩
  rwa [(unpack he).2]

/-- The maximum cardinality, with an explicit (very large) cutoff.
The strict inequality in the forcing assertion makes the choice of
inclusive threshold unambiguous. -/
theorem eventual_formula :
    ∃ N : ℕ, ∀ n ≥ N,
      (∃ A ⊆ Icc 1 (2*n), ¬Witness A ∧ A.card = n+z n) ∧
      (∀ A ⊆ Icc 1 (2*n), n+z n < A.card → Witness A) ∧
      (∀ A ⊆ Icc 1 (2*n), (A.card = n+z n ∧ ¬Witness A) ↔
        ∃ E ⊆ Icc 1 n, Free E ∧ E.card = z n ∧ A = pack n E) := by
  refine ⟨F threshold, fun n hn => ⟨lower n, ?_, ?_⟩⟩
  · intro A ha hc
    by_contra hw
    obtain ⟨E,_,_,hz,rfl⟩ := (classification n hn A ha).mp ⟨hc.le,hw⟩
    rw [pack_card, hz] at hc
    exact hc.false
  intro A ha
  constructor
  · exact fun h => (classification n hn A ha).mp ⟨h.1.ge,h.2⟩
  intro h
  have hw := ((classification n hn A ha).mpr h).2
  obtain ⟨E,_,_,hz,rfl⟩ := h
  exact ⟨by rw [pack_card,hz],hw⟩

/-- The proposed upper bound fails one below the conjectured range. -/
theorem failure_at_twelve :
    ∃ A ⊆ Icc 1 (2*12), 12+z 12 < A.card ∧ ¬Witness A := by
  obtain ⟨A,ha,hc,hw⟩ := sharpness
  exact ⟨A,ha,by rw [hc]; decide +kernel,hw⟩

end E866
