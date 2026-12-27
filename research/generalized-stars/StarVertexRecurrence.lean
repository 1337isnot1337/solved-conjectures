import StarVertexExtend
import StarVertexPeel

/-!
# Eventual exact recurrence for maximum clique counts

The rounded construction has total clique-degree deficit depending only on
the remainder b. A strict improvement costs at least r incidences, so above
the cutoff it must have a vertex of maximum possible clique degree. This
forces a complete block. Extension by a block also propagates any excess
over the rounded construction to larger sizes.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {V W : Finset A} {j r t : ℕ}

/-- The rounded degree deficit less the r incidences of one extra clique.
Taking the maximum with b leaves room to remove a block above the cutoff. -/
def vertexCutoff (t r b : ℕ) : ℕ :=
  max b (b * t.choose (r-1) - r * b.choose r - r)

private theorem rounded_above_cutoff {n : ℕ} (hr : 1 ≤ r)
    (large : vertexCutoff t r (n % (t+1)) < n) :
    n * t.choose (r-1) < (rounded n (t+1) r + 1) * r + n := by
  have full : (t+1).choose r * r = (t+1) * t.choose (r-1) := by
    simpa using Nat.choose_mul (n := t+1) hr
  have count := congrArg (· * t.choose (r-1)) (Nat.div_add_mod' n (t+1))
  rw [Nat.add_mul, Nat.mul_assoc, ← full] at count
  rw [rounded, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_assoc,
    Nat.mul_comm ((n % (t+1)).choose r)]
  unfold vertexCutoff at large
  omega

private theorem rounded_add_block (n t r : ℕ) :
    rounded (n + (t+1)) (t+1) r = rounded n (t+1) r + (t+1).choose r := by
  unfold rounded
  rw [Nat.add_mod_right, Nat.add_div_right _ (show 0 < t+1 by omega), Nat.add_mul,
    Nat.one_mul, Nat.add_right_comm]

/-- A smaller counterexample in the same residue would extend to V. -/
private theorem vertexMax_downward (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (rem : W.card % (t+1) = V.card % (t+1)) (le : W.card ≤ V.card)
    (exactV : vertexMax V j r (t.choose j) = rounded V.card (t+1) r) :
    vertexMax W j r (t.choose j) = rounded W.card (t+1) r := by
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    rcases le.eq_or_lt with eq | lt
    · rw [vertexMax_congr eq, eq, exactV]
    have gap := Nat.ModEq.add_le_of_lt rem lt
    obtain ⟨U, sub, size⟩ := exists_subset_card_eq (s := V) (Nat.sub_le V.card (t+1))
    have step : U.card + (t+1) = V.card := by omega
    have strict : U ⊂ V := ⟨sub, fun h => by have := card_le_card h; omega⟩
    rw [← step, Nat.add_mod_right] at rem
    refine ih U strict rem (by omega) (le_antisymm ?_ (vertexMax_rounded U low high fit))
    have bound := vertexMax_extend low high fit sub step
    rw [exactV, ← step, rounded_add_block] at bound
    exact Nat.le_of_add_le_add_right bound

private theorem vertexMax_remove (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (large : vertexCutoff t r (V.card % (t+1)) < V.card) :
    ∃ W ⊆ V, W.card + (t+1) = V.card ∧
      vertexMax V j r (t.choose j) = vertexMax W j r (t.choose j) + (t+1).choose r := by
  rcases (vertexMax_rounded V low high fit).eq_or_lt with eq | better
  · have block : t+1 ≤ V.card := by
      by_contra! small
      rw [Nat.mod_eq_of_lt small, vertexCutoff] at large
      omega
    obtain ⟨W, sub, size⟩ := exists_subset_card_eq (s := V) (Nat.sub_le V.card (t+1))
    have step : W.card + (t+1) = V.card := by omega
    refine ⟨W, sub, step, le_antisymm ?_ (vertexMax_extend low high fit sub step)⟩
    rw [← eq, ← step, rounded_add_block]
    exact Nat.add_le_add_right (vertexMax_rounded W low high fit) _
  have lower := Nat.mul_le_mul_right r better
  have many := (rounded_above_cutoff (by omega : 1 ≤ r) large).trans_le
    (Nat.add_le_add_right lower V.card)
  obtain ⟨W, sub, size, upper⟩ := vertexMax_peel low high fit many
  exact ⟨W, sub, size, le_antisymm upper (vertexMax_extend low high fit sub size)⟩

/-- Above the residue cutoff, deleting one block gives an exact recurrence.
The smaller ground set can be any set of the prescribed cardinality. -/
theorem vertexMax_recurrence (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (large : vertexCutoff t r (V.card % (t+1)) < V.card)
    (size : W.card + (t+1) = V.card) :
    vertexMax V j r (t.choose j) = vertexMax W j r (t.choose j) + (t+1).choose r := by
  obtain ⟨U, _, step, eq⟩ := vertexMax_remove low high fit large
  rw [eq, vertexMax_congr (show U.card = W.card by omega)]

/-- For a fixed residue, only ground sets up to the cutoff need checking. -/
theorem vertexMax_residue_iff (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1) (b : ℕ) :
    (∀ V : Finset A, V.card % (t+1) = b →
      vertexMax V j r (t.choose j) = rounded V.card (t+1) r) ↔
    (∀ V : Finset A, V.card % (t+1) = b → V.card ≤ vertexCutoff t r b →
      vertexMax V j r (t.choose j) = rounded V.card (t+1) r) := by
  refine ⟨fun all V rem _ => all V rem, ?_⟩
  intro base V
  induction V using Finset.strongInductionOn with
  | _ V ih =>
    intro rem
    by_cases small : V.card ≤ vertexCutoff t r b
    · exact base V rem small
    obtain ⟨W, sub, size, eq⟩ := vertexMax_remove (V := V) low high fit (by rw [rem]; omega)
    have strict : W ⊂ V := ⟨sub, fun h => by have := card_le_card h; omega⟩
    rw [← size, Nat.add_mod_right] at rem
    rw [eq, ih W strict rem, ← size, rounded_add_block]

/-- One representative suffices. Its order may be the largest in the
residue at most the cutoff, or any larger order in that residue. -/
theorem vertexMax_residue_single (low : 1 ≤ j) (high : j+1 < r) (fit : r ≤ t+1)
    (last : vertexCutoff t r (V.card % (t+1)) < V.card + (t+1)) :
    (∀ W : Finset A, W.card % (t+1) = V.card % (t+1) →
      vertexMax W j r (t.choose j) = rounded W.card (t+1) r) ↔
    vertexMax V j r (t.choose j) = rounded V.card (t+1) r := by
  refine ⟨fun all => all V rfl, fun exactV => (vertexMax_residue_iff low high fit _).mpr ?_⟩
  intro W rem small
  exact vertexMax_downward low high fit rem (Nat.ModEq.le_of_lt_add rem (small.trans_lt last))
    exactV

end Stars
