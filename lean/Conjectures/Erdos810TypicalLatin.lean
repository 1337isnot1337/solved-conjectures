import Conjectures.Erdos810TypicalLatin.Prob

/-!
# Rainbow four-cycles in typical Latin squares (partial formalization)

Source: `results/erdos-810-typical-latin`.  A Latin square of order `n` is an array
`L : Fin n → Fin n → Fin n` with no repeated symbol in a row or a column; the uniform random Latin
square is the uniform distribution on the finite set of these arrays (`prob`).  `R L` is the largest
number of cells that can be kept so that every fully kept rectangle has four different symbols;
`I L` is the number of intercalates; `q`, `h` are the template densities; `sigma`, `beta`, `Pn`
are the invariants of `LATIN-EXPONENT.md` and `LATIN-PROFILE.md`.

Proved here without hypotheses:

* `rainbow_iff_B_eq_zero`, `card_sub_B_le_R`: a selection is rainbow iff it has no bad rectangle,
  and `|S| - B(S) ≤ R(L)`.
* `q_pow_six_le_h`, `sigma_mem`, `beta_mem`: `h ≥ q^6`, `5 ≤ σ ≤ 6`, `7/4 ≤ β ≤ 9/5` (Behrend's
  progression-free sets give the lower bound on `σ` through the exact counts `q_cyc`, `h_cyc`).
* `rpow_sigma_le_h`, `sigma_le_of_forall`, `beta_eq_iff`: `σ` is the least exponent with
  `h ≥ q^σ`, and `β = 7/4` exactly when `h ≥ q^5` for every template.
* `Pn_le`: `P_n ≤ (24/n)^{1/5}`.
* `labels_lower_bound`: the random-label selection bound for any template.
* `block_bound`, `block_lower_bound`: the progression-free block construction, giving
  `R(L) ≥ n^{7/4} exp(-10 √log n)` for large Latin squares with at most `n^{11/4}` intercalates.
* `exponent_lower_bound`: `R(L) ≥ n^{β-η}` for large Latin squares with at most `D n^2`
  intercalates.
* `profile_lower_bound`: `R(L) ≥ n^2 P_n / 8` for Latin squares with at most `n^2` intercalates.

Proved from the explicit hypothesis `KwanSahSawhney` (Theorem 1.1 of Kwan–Sah–Sawhney, the
intercalate count of a uniform Latin square): the three lower bounds hold with probability tending
to one (`block_lower_whp`, `exponent_lower_whp`, `profile_lower_whp`).

Not formalized: every upper bound for random squares (the `C n^{9/5}` bound, the `n^3` count of bad
rectangles, the upper half of `R(L) = Θ(n^2 P_n)` and of the exponent theorem), the matching
examples with few bad rectangles, the Section 3 consequences of `LATIN-PROFILE.md` (other than
`Pn_le`), the universal lower bound, the threshold test, the exceptional-probability estimate and the matrix obstruction.
-/

namespace Erdos810TypicalLatin

open Filter Topology

/-- **Summary.** The exponent `β` lies in `[7/4, 9/5]`, and, assuming the intercalate count of
Kwan–Sah–Sawhney, for every `η > 0` a uniform Latin square of order `n` has
`R(L) ≥ n^{β - η}` with probability tending to one. -/
theorem erdos810_typical_latin :
    (7 / 4 ≤ beta ∧ beta ≤ 9 / 5) ∧
      (KwanSahSawhney → ∀ η : ℝ, 0 < η →
        Tendsto (fun n : ℕ => prob n fun L => (n : ℝ) ^ (beta - η) ≤ R L) atTop (𝓝 1)) :=
  ⟨beta_mem, fun hK η hη => exponent_lower_whp hK η hη⟩

end Erdos810TypicalLatin


namespace Erdos810TypicalLatin

open Finset LatinSquareSymbolCoverage

/-- The cyclic Latin square of order 2. -/
def L2 : Square 2 := fun i j => i + j

lemma isLatin_L2 : IsLatin L2 :=
  ⟨fun i a b h => by simpa [L2] using h, fun j a b h => by simpa [L2] using h⟩

/-- Sanity check: the order-2 square is one intercalate. -/
example : I L2 = 1 := by
  classical
  unfold I
  rw [Finset.card_eq_one]
  refine ⟨(0, 1, 0, 1), ?_⟩
  ext ⟨a, b, c, d⟩
  simp only [rects, IsIntercalate, L2, mem_filter, mem_univ, true_and, mem_singleton,
    Prod.mk.injEq]
  revert a b c d; decide

/-- Sanity check: in the order-2 square at most three cells can be kept, and three can. -/
example : R L2 = 3 := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun S hS => ?_
    have hR : Rainbow L2 S := (Finset.mem_filter.1 hS).2
    by_contra hc
    push Not at hc
    have hS4 : S = univ := Finset.eq_univ_of_card S (by
      have := Finset.card_le_univ S; simp at this ⊢; omega)
    have := hR (0, 1, 0, 1) (by simp [rects]) (by simp [InSel, hS4])
    simp [FourSymbols, L2] at this
  · have : Rainbow L2 ({(0, 0), (0, 1), (1, 0)} : Finset (Cell 2)) := by
      rintro ⟨a, b, c, d⟩ hr hS
      simp only [rects, mem_filter, mem_univ, true_and] at hr
      simp only [InSel, mem_insert, mem_singleton, Prod.mk.injEq] at hS
      revert a b c d; decide
    exact le_R this

/-- `β` is not a junk value: it lies strictly between `1` and `2`. -/
example : 1 < beta ∧ beta < 2 := by
  have := beta_mem; constructor <;> linarith

/-- Sanity: `prob` is a probability measure on a nonempty set (the certain event has
probability one). -/
example (n : ℕ) : prob n (fun _ => True) = 1 := by
  classical
  unfold prob
  have hne : (latinSquares n).card ≠ 0 := by
    rw [Finset.card_ne_zero]
    rcases n with _ | n
    · exact ⟨fun i => i.elim0, mem_latinSquares.2 ⟨fun i => i.elim0, fun j => j.elim0⟩⟩
    · exact ⟨fun i j => i + j, mem_latinSquares.2
        ⟨fun i => add_right_injective i, fun j => add_left_injective j⟩⟩
  simp [hne]

end Erdos810TypicalLatin
