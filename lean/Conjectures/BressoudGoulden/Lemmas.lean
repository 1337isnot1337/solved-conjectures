import Conjectures.BressoudGoulden.Statement

/-!
# Generic lemmas

* `not_unimodal_of_dip`: a polynomial with a strict dip `c₁₀ > c₁₁ < c₁₂` is not unimodal.
* `gen k c`: an explicit duplicate-free enumeration of the words of length `k` with `c i`
  letters `i`, and its characterisation by letter counts.
* `coeff_genPoly`: the `k`-th coefficient of `genPoly a stat` counts the words of an explicit
  duplicate-free list enumerating `words a` whose statistic equals `k`.
* `inv_eq_invPair`: `INV_T` is the plain inversion count `invPair` of the whole word, which
  the kernel evaluates without any `Finset` sum.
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

/-- For a fixed pair of distinct letters, exactly one ordered pair `p` with `p.1 < p.2`
contains both. -/
theorem card_pairs_containing {n : ℕ} {x y : Fin n} (hxy : x ≠ y) :
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ (x = p.1 ∨ x = p.2) ∧ (y = p.1 ∨ y = p.2))).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨(min x y, max x y), ?_⟩
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hlt, hx, hy⟩
    obtain ⟨a, b⟩ := p
    simp only at hlt hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd rfl hxy
    · simp [min_eq_left hlt.le, max_eq_right hlt.le]
    · simp [min_eq_right hlt.le, max_eq_left hlt.le]
    · exact absurd rfl hxy
  · rintro rfl
    rcases lt_or_gt_of_ne hxy with h | h
    · simp [min_eq_left h.le, max_eq_right h.le, h]
    · simp [min_eq_right h.le, max_eq_left h.le, h]

theorem invPair_filter_cons {n : ℕ} (T : Tournament n) (p : Fin n × Fin n) (x : Fin n)
    (xs : List (Fin n)) :
    invPair T ((x :: xs).filter (fun z => z = p.1 ∨ z = p.2)) =
      invPair T (xs.filter (fun z => z = p.1 ∨ z = p.2)) +
        if x = p.1 ∨ x = p.2 then
          (xs.filter (fun z => z = p.1 ∨ z = p.2)).countP (fun y => T.beats y x) else 0 := by
  by_cases h : x = p.1 ∨ x = p.2
  · simp [h, invPair, Nat.add_comm]
  · simp [h]

theorem sum_countP_pairs {n : ℕ} (T : Tournament n) (x : Fin n) (xs : List (Fin n)) :
    ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2),
      (if x = p.1 ∨ x = p.2 then
        (xs.filter (fun z => z = p.1 ∨ z = p.2)).countP (fun y => T.beats y x) else 0) =
      xs.countP (fun y => T.beats y x) := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have step : ∀ p : Fin n × Fin n,
        (if x = p.1 ∨ x = p.2 then
          ((y :: ys).filter (fun z => z = p.1 ∨ z = p.2)).countP (fun y => T.beats y x) else 0) =
        (if x = p.1 ∨ x = p.2 then
          (ys.filter (fun z => z = p.1 ∨ z = p.2)).countP (fun y => T.beats y x) else 0) +
        (if (x = p.1 ∨ x = p.2) ∧ (y = p.1 ∨ y = p.2) then
          (if T.beats y x then 1 else 0) else 0) := by
      intro p
      by_cases hx : x = p.1 ∨ x = p.2 <;> by_cases hy : y = p.1 ∨ y = p.2 <;>
        simp [hx, hy, List.countP_cons]
    rw [Finset.sum_congr rfl (fun p _ => step p), Finset.sum_add_distrib, ih, List.countP_cons]
    congr 1
    by_cases hb : T.beats y x = true
    · have hxy : x ≠ y := by
        rintro rfl; simp [T.irrefl] at hb
      simp only [hb, ite_true]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.filter_filter]
      simpa using card_pairs_containing hxy
    · simp [hb]

/-- `INV_T` summed over the two-letter subwords is the plain inversion count of the word:
each pair of positions with distinct letters lies in exactly one subword, and a letter never
beats itself. -/
theorem inv_eq_invPair {n : ℕ} (T : Tournament n) (w : List (Fin n)) :
    inv T w = invPair T w := by
  induction w with
  | nil => simp [inv, invPair]
  | cons x xs ih =>
    simp only [inv] at ih ⊢
    rw [Finset.sum_congr rfl (fun p _ => invPair_filter_cons T p x xs), Finset.sum_add_distrib, ih,
      sum_countP_pairs, invPair, Nat.add_comm]

end BressoudGoulden
