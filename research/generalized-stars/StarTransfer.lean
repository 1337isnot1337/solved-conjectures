import StarOrder
import StarHost
import StarThin
import StarEmbed

/-! # Realizing an obstructing relation by a star-free uniform family -/

namespace Stars
open Finset

def realizationFactor (r : ℕ) := (2*r)^r * (4*r.factorial)^r.factorial

theorem realize {r n : ℕ} (R : Finset (Fin r → Fin n)) (d : ℕ → ℕ)
    (hr : 0 < r) (room : r ≤ n) (pos : ∀ k ∈ Ico 1 r, 0 < d k)
    (obs : Obstructing R d) :
    ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧
      R.card ≤ realizationFactor r * E.card := by
  obtain ⟨S, blocked, alphabet⟩ := shrink_alphabet R d hr room obs
  obtain ⟨T, _, trimmed, bound⟩ := trim_tests S d blocked
  obtain ⟨E, c, uniform, count, classes, small⟩ :=
    class_host T d hr (Nat.mul_div_le n r) trimmed
  refine ⟨E, uniform, ?_, ?_⟩
  · rintro ⟨U, b⟩
    obtain ⟨L, tuple⟩ := b.routes
    obtain ⟨l, nd, all, large⟩ := tuple.order_large pos classes
    exact large.not_ge (tuple.order_bound pos classes small nd all)
  · rw [realizationFactor, Nat.mul_assoc, count]
    exact alphabet.trans (Nat.mul_le_mul_left _ bound)

end Stars

/-! # The finite reduction for arbitrary positive branching degrees

Every star-free family gives an obstructing relation and conversely,
up to explicit multiplicative constants depending only on r.
-/

namespace Stars
open Finset

def upperFactor (r : ℕ) := r^r * (2 * (r*r*workingFactor r)^r.factorial)

/-- Keep a partite family, then either embed the star using a common
working order or thin the rows to enforce all the interval constraints. -/
theorem extract_relation {r : ℕ} {A : Type*} [DecidableEq A] [Fintype A]
    (E : Finset (Finset A)) (d : ℕ → ℕ) (hr : 0 < r) (pos : ∀ j ∈ Ico 1 r, 0 < d j)
    (uniform : Uniform E r) (free : ¬ HasStar E r d) (ne : E.Nonempty) :
    ∃ S : Finset (Fin r → A), Obstructing S d ∧ E.card ≤ upperFactor r * S.card := by
  obtain ⟨c, R, bound, rows⟩ := partite_rows E uniform hr
  have nr : R.Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left ((card_pos.mpr ne).trans_le bound))
  have hc : 0 < workingFactor r :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by decide) (Nat.factorial_pos _))
  rcases level_pigeon R d hc nr with ⟨l, nd, all, X, sub, good, many⟩ | ⟨S, _, obs, many⟩
  · exact (free (embedding (fun x hx => (rows x hx).1) c (fun x hx => (rows x hx).2)
      pos nr nd all sub good many)).elim
  · refine ⟨S, obs, ?_⟩
    rw [upperFactor, Nat.mul_assoc]
    exact bound.trans (Nat.mul_le_mul_left _ many)

/-- No prescribed class order on the paths of the forbidden tree.
A genuine split ensures that even the empty relation is obstructing. -/
theorem finite_reduction (r n : ℕ) (d : ℕ → ℕ) (room : r ≤ n)
    (pos : ∀ k ∈ Ico 1 r, 0 < d k) (split : ∃ i ∈ Ico 1 r, 1 < d i) :
    (∀ E : Finset (Finset (Fin n)), Uniform E r → ¬ HasStar E r d →
      ∃ R : Finset (Fin r → Fin n), Obstructing R d ∧ E.card ≤ upperFactor r * R.card) ∧
    (∀ R : Finset (Fin r → Fin n), Obstructing R d →
      ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ¬ HasStar E r d ∧
        R.card ≤ realizationFactor r * E.card) := by
  obtain ⟨i, hi, many⟩ := split
  obtain ⟨lo, lt⟩ := mem_Ico.mp hi
  have hr : 0 < r := by omega
  refine ⟨?_, fun R => realize R d hr room pos⟩
  intro E uniform free
  rcases E.eq_empty_or_nonempty with empty | ne
  · refine ⟨∅, ?_, by simp [empty]⟩
    intro l nd all
    have len : l.length = r := by
      rw [← List.toFinset_card_of_nodup nd, all, card_univ, Fintype.card_fin]
    exact ⟨i, i+1, lo, Nat.lt_succ_self _, by rw [Fintype.card_fin]; omega,
      many, l[i]'(by omega), List.getElem?_eq_getElem (by omega), by simp⟩
  · exact extract_relation E d hr pos uniform free ne

end Stars
