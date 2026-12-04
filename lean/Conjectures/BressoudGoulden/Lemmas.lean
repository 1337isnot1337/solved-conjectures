import Conjectures.BressoudGoulden.Statement

/-!
# Generic lemmas

* `not_unimodal_of_dip`: a polynomial with a strict dip `c₁₀ > c₁₁ < c₁₂` is not unimodal.
* `gen k c`: an explicit duplicate-free enumeration of the words of length `k` with `c i`
  letters `i`, and its characterisation by letter counts.
* `coeff_genPoly`: the `k`-th coefficient of `genPoly a stat` counts the words of an explicit
  duplicate-free list enumerating `words a` whose statistic equals `k`.
-/

namespace BressoudGoulden

open Polynomial

/-- A unimodal polynomial cannot have `coeff 10 > coeff 11 < coeff 12`. -/
theorem not_unimodal_of_dip {p : ℕ[X]} (h₁ : p.coeff 11 < p.coeff 10)
    (h₂ : p.coeff 11 < p.coeff 12) : ¬ Unimodal p := by
  rintro ⟨c, hup, hdown⟩
  by_cases hc : 11 ≤ c
  · exact absurd (hup 10 11 (by omega) hc) (by omega)
  · exact absurd (hdown 11 12 (by omega) (by omega)) (by omega)

/-- The words of length `k` with `c i` letters `i`, listed by first letter. -/
def gen {n : ℕ} : ℕ → (Fin n → ℕ) → List (List (Fin n))
  | 0, c => if ∀ i, c i = 0 then [[]] else []
  | k + 1, c => (List.finRange n).flatMap fun i =>
      if 0 < c i then (gen k (Function.update c i (c i - 1))).map (i :: ·) else []

theorem mem_gen {n : ℕ} (k : ℕ) (c : Fin n → ℕ) (w : List (Fin n)) :
    w ∈ gen k c ↔ w.length = k ∧ ∀ i, w.count i = c i := by
  induction k generalizing c w with
  | zero =>
    simp only [gen]
    split_ifs with h
    · simp only [List.mem_singleton]
      constructor
      · rintro rfl; simp [h]
      · rintro ⟨hl, -⟩; exact List.eq_nil_of_length_eq_zero hl
    · simp only [List.not_mem_nil, false_iff, not_and]
      intro hl hc
      obtain rfl := List.eq_nil_of_length_eq_zero hl
      exact h fun i => by simpa using (hc i).symm
  | succ k ih =>
    simp only [gen, List.mem_flatMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with hpos
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hi
        obtain ⟨hl, hc⟩ := (ih _ t).1 ht
        refine ⟨by simp [hl], fun j => ?_⟩
        rw [List.count_cons, hc j]
        by_cases hji : j = i
        · subst hji; simp; omega
        · simp [Function.update_of_ne hji, Ne.symm hji]
      · simp at hi
    · rintro ⟨hl, hc⟩
      cases w with
      | nil => simp at hl
      | cons i t =>
        have hci := hc i
        simp only [List.count_cons_self] at hci
        refine ⟨i, ?_⟩
        simp only [show 0 < c i by omega, ↓reduceIte]
        refine List.mem_map.2 ⟨t, (ih _ t).2 ⟨by simpa using hl, fun j => ?_⟩, rfl⟩
        by_cases hji : j = i
        · subst hji; simp; omega
        · have := hc j
          rw [List.count_cons] at this
          simp [Function.update_of_ne hji, Ne.symm hji] at this ⊢
          exact this

theorem nodup_gen {n : ℕ} (k : ℕ) (c : Fin n → ℕ) : (gen k c).Nodup := by
  induction k generalizing c with
  | zero => simp only [gen]; split_ifs <;> simp
  | succ k ih =>
    simp only [gen]
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · split_ifs
      · exact (ih _).map List.cons_injective
      · exact List.nodup_nil
    · refine (List.nodup_finRange n).pairwise_of_forall_ne fun i _ j _ hij w hi hj => hij ?_
      beta_reduce at hi hj
      split_ifs at hi hj <;> simp only [List.mem_map, List.not_mem_nil] at hi hj
      obtain ⟨t, -, rfl⟩ := hi
      obtain ⟨u, -, hu⟩ := hj
      exact (List.cons_eq_cons.1 hu).1.symm

/-- The `k`-th coefficient of `genPoly a stat`, computed on a duplicate-free list
enumerating `words a`. -/
theorem coeff_genPoly {n : ℕ} (a : Fin n → ℕ) (stat : List (Fin n) → ℕ)
    (L : List (List (Fin n))) (hL : L.Nodup) (hw : words a = L.toFinset) (k : ℕ) :
    (genPoly a stat).coeff k = (L.filter (fun w => stat w = k)).length := by
  rw [genPoly, hw, Polynomial.finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole, Nat.cast_id, ← List.toFinset_card_of_nodup (hL.filter _),
    List.toFinset_filter]
  congr 1
  ext w
  simp [eq_comm]

end BressoudGoulden
