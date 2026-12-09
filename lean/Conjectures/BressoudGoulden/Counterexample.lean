import Conjectures.BressoudGoulden.Lemmas

/-!
# A counterexample to the Bressoud–Goulden conjecture

`n = 5`, `a = (1,1,1,1,4)`; letters `1, …, 5` are `0, …, 4 : Fin 5`.
On `{1,2,3,4}` each letter beats those after it in the order `4,1,3,2`;
the remaining arcs are `1→5`, `2→5`, `5→3`, `5→4`.
There are `1680` words and the coefficients of `q^10, q^11, q^12` in the generating
polynomial of `INV_T` are `234, 232, 234`, so it is not unimodal.

The number of words and the three coefficients are checked by the kernel (`decide +kernel`)
on the explicit enumeration `gen 8 a5`; no `native_decide` is used.
-/

namespace BressoudGoulden

/-- `beatsTable x y = true` iff letter `x+1` beats letter `y+1`. -/
def beatsTable : Fin 5 → Fin 5 → Bool :=
  ![![false, true,  true,  false, true ],   -- 1 beats 2, 3, 5
    ![false, false, false, false, true ],   -- 2 beats 5
    ![false, true,  false, false, false],   -- 3 beats 2
    ![true,  true,  true,  false, false],   -- 4 beats 1, 2, 3
    ![false, false, true,  true,  false]]   -- 5 beats 3, 4

/-- The tournament of the counterexample. -/
def T5 : Tournament 5 where
  beats := beatsTable
  irrefl := by decide
  total := by decide

/-- The multiplicities `a = (1,1,1,1,4)`. -/
def a5 : Fin 5 → ℕ := ![1, 1, 1, 1, 4]

theorem words_a5 : words a5 = (gen 8 a5).toFinset := by
  have hbase : ∀ i, ((List.finRange 5).flatMap (fun i => List.replicate (a5 i) i)).count i
      = a5 i := by decide
  have hlen : ((List.finRange 5).flatMap (fun i => List.replicate (a5 i) i)).length = 8 := by
    decide
  ext w
  rw [words, List.mem_toFinset, List.mem_toFinset, List.mem_permutations, mem_gen]
  constructor
  · intro h
    exact ⟨h.length_eq.trans hlen, fun i => (List.perm_iff_count.1 h i).trans (hbase i)⟩
  · rintro ⟨-, hc⟩
    exact List.perm_iff_count.2 fun i => (hc i).trans (hbase i).symm

theorem card_words_a5 : (words a5).card = 1680 := by
  rw [words_a5, List.toFinset_card_of_nodup (nodup_gen _ _)]
  decide +kernel

-- Count each inversion once using the proved equality with the direct pair count.
namespace Family

open Finset

theorem pair_count : ∀ y z : Fin 5,
    (∑ p ∈ (univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2),
      if (y = p.1 ∨ y = p.2) ∧ (z = p.1 ∨ z = p.2) ∧ T5.beats z y = true then 1 else 0)
      = if T5.beats z y = true then 1 else 0 := by
  decide

/-- For the tournament `T5`, `INV_T(W)` counts the pairs of positions `k < l` with `W_l` beating `W_k`. -/
theorem inv_eq_invPair (L : List (Fin 5)) : inv T5 L = invPair T5 L := by
  induction L with
  | nil => simp [inv, invPair]
  | cons y L ih =>
    have key : ∀ M : List (Fin 5),
        (∑ p ∈ (univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 < p.2),
          if (y = p.1 ∨ y = p.2) then
            (M.filter (fun x => x = p.1 ∨ x = p.2)).countP (fun z => T5.beats z y) else 0)
        = M.countP (fun z => T5.beats z y) := by
      intro M
      induction M with
      | nil => simp
      | cons z M ihM =>
        have hz := pair_count y z
        rw [List.countP_cons, ← ihM, ← hz, ← sum_add_distrib]
        refine sum_congr rfl fun p _ => ?_
        by_cases h1 : y = p.1 ∨ y = p.2 <;> by_cases h2 : z = p.1 ∨ z = p.2 <;>
          by_cases h3 : T5.beats z y = true <;> simp [h1, h2, h3]
    rw [invPair, ← ih, ← key L, inv, inv, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases h1 : y = p.1 ∨ y = p.2 <;> simp [h1, invPair]

end Family

theorem count_inv_10 : ((gen 8 a5).filter (fun w => inv T5 w = 10)).length = 234 := by
  simp only [Family.inv_eq_invPair]
  decide +kernel

theorem count_inv_11 : ((gen 8 a5).filter (fun w => inv T5 w = 11)).length = 232 := by
  simp only [Family.inv_eq_invPair]
  decide +kernel

theorem count_inv_12 : ((gen 8 a5).filter (fun w => inv T5 w = 12)).length = 234 := by
  simp only [Family.inv_eq_invPair]
  decide +kernel

theorem coeff_inv (k : ℕ) :
    (genPoly a5 (inv T5)).coeff k = ((gen 8 a5).filter (fun w => inv T5 w = k)).length :=
  coeff_genPoly a5 (inv T5) _ (nodup_gen _ _) words_a5 k

/-- `INV_T` is not unimodal for this tournament and `a = (1,1,1,1,4)`. -/
theorem not_unimodal_inv : ¬ Unimodal (genPoly a5 (inv T5)) := by
  apply not_unimodal_of_dip
  · rw [coeff_inv, coeff_inv, count_inv_10, count_inv_11]; decide
  · rw [coeff_inv, coeff_inv, count_inv_11, count_inv_12]; decide

/-- The Bressoud–Goulden conjecture is false. -/
theorem main : ¬ Conjecture := fun h => not_unimodal_inv (h 5 T5 a5).1

end BressoudGoulden
