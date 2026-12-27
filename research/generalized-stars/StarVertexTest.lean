import StarVertexGround
import StarVertexRecurrence

/-!
# A single finite test per residue

For fixed block, clique and host sizes, the rounded formula at all orders
reduces to a single finite extremal calculation in each residue. The
recurrence gives the actual optimum beyond the cutoff even if the test fails.
-/

namespace Stars
open Finset

/-- Maximum number of r-cliques of a (j+1)-uniform host with vertex
degree cap D on n vertices. -/
noncomputable def vertexOpt (n j r D : ℕ) : ℕ :=
  vertexMax (univ : Finset (Fin n)) j r D

/-- Last order in residue b no larger than the cutoff. -/
def vertexTest (t r b : ℕ) : ℕ :=
  b + ((vertexCutoff t r b - b) / (t+1)) * (t+1)

variable {j t r n b : ℕ}

theorem vertexTest_spec (rem : b < t+1) :
    vertexTest t r b % (t+1) = b ∧ vertexTest t r b ≤ vertexCutoff t r b ∧
      vertexCutoff t r b < vertexTest t r b + (t+1) := by
  unfold vertexTest
  constructor
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rem]
  have le : b ≤ vertexCutoff t r b := le_max_left _ _
  have eq := Nat.div_add_mod' (vertexCutoff t r b - b) (t+1)
  have small := Nat.mod_lt (vertexCutoff t r b - b) (show 0 < t+1 by omega)
  omega

private theorem vertexOpt_eq {A : Type*} [DecidableEq A] [Fintype A] {W : Finset A}
    (high : j+1 < r) (size : W.card = n) (D : ℕ) :
    vertexMax W j r D = vertexOpt n j r D := by
  exact vertexMax_ground (by simpa using size) high.le D

/-- The exact step, independent of the validity of the rounded formula. -/
theorem vertexOpt_step (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (big : vertexCutoff t r (n % (t+1)) < n + (t+1)) :
    vertexOpt (n+(t+1)) j r (t.choose j) =
      vertexOpt n j r (t.choose j) + (t+1).choose r := by
  let V := (univ : Finset (Fin (n+(t+1))))
  have size : V.card = n+(t+1) := by simp [V]
  obtain ⟨W, _, hw⟩ := exists_subset_card_eq (s := V) (show n ≤ V.card by omega)
  rw [← vertexOpt_eq high hw]
  exact vertexMax_recurrence (V := V) low high fit
    (by rw [size, Nat.add_mod_right]; exact big) (by rw [hw, size])

/-- Any counterexample in this residue gives a counterexample on the test order. -/
theorem vertexOpt_residue (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (rem : b < t+1) :
    (∀ n, n % (t+1) = b → vertexOpt n j r (t.choose j) = rounded n (t+1) r) ↔
    vertexOpt (vertexTest t r b) j r (t.choose j) = rounded (vertexTest t r b) (t+1) r := by
  obtain ⟨hb, _, last⟩ := vertexTest_spec (r := r) rem
  refine ⟨fun all => all _ hb, ?_⟩
  intro test n hn
  let U := (univ : Finset (Fin (vertexTest t r b + n)))
  have size : U.card = vertexTest t r b + n := by simp [U]
  obtain ⟨V, _, hv⟩ := exists_subset_card_eq (s := U) (show vertexTest t r b ≤ U.card by omega)
  obtain ⟨W, _, hw⟩ := exists_subset_card_eq (s := U) (show n ≤ U.card by omega)
  have base : vertexMax V j r (t.choose j) = rounded V.card (t+1) r := by
    rw [vertexOpt_eq high hv, hv, test]
  have exactW := (vertexMax_residue_single (V := V) low high fit
    (by rw [hv, hb]; exact last)).mpr base W (by rw [hw, hn, hv, hb])
  rwa [vertexOpt_eq high hw, hw] at exactW

theorem vertexOpt_iff (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1) :
    (∀ n, vertexOpt n j r (t.choose j) = rounded n (t+1) r) ↔
    (∀ b < t+1, vertexOpt (vertexTest t r b) j r (t.choose j) =
      rounded (vertexTest t r b) (t+1) r) := by
  refine ⟨fun all b _ => all _, ?_⟩
  intro tests n
  have rem := Nat.mod_lt n (show 0 < t+1 by omega)
  exact (vertexOpt_residue low high fit rem).mpr (tests _ rem) n rfl

end Stars
