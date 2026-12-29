import Conjectures.Erdos954RosenSequence.TableFacts
import Conjectures.Erdos954RosenSequence.Windows

/-!
# The finite prefix and the unconditional window bounds

The listed numbers are the terms up to `10 ^ 6`. This gives the start of the induction in
`Conjectures.Erdos954RosenSequence.Windows`, and with it the inequalities `(4)`, `(5)` and `(6)`
without a range restriction.
-/

namespace Erdos954RosenSequence

open Finset

theorem cnt2_filter (S : Finset ℕ) (n : ℕ) : cnt2 {x ∈ S | x ≤ n} n = cnt2 S n := by
  unfold cnt2
  congr 1
  · congr 1
    · congr 1
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1.1, h2.1⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨⟨h1, by omega⟩, ⟨h2, by omega⟩⟩, h3⟩
    · congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
  · congr 2
    ext x
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2⟩, h.2⟩⟩

/-- The terms up to `n` are the listed numbers up to `n`, for `n ≤ 10 ^ 6`. -/
theorem T_eq_table : ∀ n ≤ 1000000, T n = {x ∈ table | x ≤ n} := by
  intro n
  induction n with
  | zero =>
    intro _
    ext x
    simp only [mem_filter]
    constructor
    · intro h; have := T_bounds h; omega
    · rintro ⟨h1, h2⟩; have := table_pos h1; omega
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    obtain ⟨c1, c2⟩ := terms_count
    have ins : ∀ S : Finset ℕ, n + 1 ∈ S →
        ({x ∈ S | x ≤ n + 1} : Finset ℕ) = insert (n + 1) {x ∈ S | x ≤ n} := fun S hS => by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨h1, h2⟩
        rcases h2.eq_or_lt with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨hS, le_rfl⟩
        · exact ⟨h1, by omega⟩
    have nins : ∀ S : Finset ℕ, n + 1 ∉ S →
        ({x ∈ S | x ≤ n + 1} : Finset ℕ) = {x ∈ S | x ≤ n} := fun S hS => by
      ext x
      simp only [mem_filter]
      refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, by omega⟩⟩
      rcases h.2.eq_or_lt with e | e
      · rw [e] at h; exact absurd h.1 hS
      · omega
    by_cases h1 : n + 1 ∈ T (n + 1)
    · by_cases h2 : n + 1 ∈ table
      · rw [T_succ_of_mem h1, ih, ins _ h2]
      · exfalso
        obtain ⟨k, _, e, _⟩ := mem_T.mp h1
        have h3 := R_rosen k
        have h4 := two_mul_R (n + 1)
        rw [T_succ_of_mem h1, cnt2_insert_top fun x hx => T_bounds hx, ih, ← nins _ h2,
          cnt2_filter] at h4
        rw [e] at h3
        have := (c1 (n + 1) hn).1
        omega
    · by_cases h2 : n + 1 ∈ table
      · exfalso
        have h3 := c2 _ h2
        have h4 := two_mul_R (n + 1)
        have h5 := le_R (n + 1)
        rw [← cnt2_filter, ins _ h2, cnt2_insert_top fun x hx => by
          rw [mem_filter] at hx; exact ⟨table_pos hx.1, hx.2⟩] at h3
        rw [T_succ_of_notMem h1, ih] at h4
        omega
      · rw [T_succ_of_notMem h1, ih, nins _ h2]

/-- The finite range of the main theorem. -/
theorem R_le_small {n : ℕ} (hn : n ≤ 1000000) : 4 * R n ≤ 5 * n := by
  have h1 := two_mul_R n
  rw [T_eq_table n hn, cnt2_filter] at h1
  have := (terms_count.1 n hn).2
  omega

theorem weight_base : Weight 1000000 := by
  intro s h0 h
  refine (terms_weight h0 h).trans (le_of_eq ?_)
  have hn : ⌊s⌋₊ ≤ 1000000 := by
    have := Nat.floor_le_floor h
    simpa using this
  rw [J, T_eq_table _ hn, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  have h1 : x ≤ ⌊s⌋₊ ↔ (x : ℝ) ≤ s := Nat.le_floor_iff h0
  split_ifs with h2
  · exact max_eq_right (sub_nonneg.mpr (Real.sqrt_le_sqrt (h1.mp h2)))
  · exact max_eq_left (sub_nonpos.mpr (Real.sqrt_le_sqrt (not_le.mp (mt h1.mpr h2)).le))

theorem weight_all (S : ℝ) : Weight S := by
  have h : ∀ n : ℕ, Weight (2 ^ n * 1000000) := by
    intro n
    induction n with
    | zero => simpa using weight_base
    | succ n ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
      have := Weight.double (by linarith) ih
      rwa [← mul_assoc, ← pow_succ'] at this
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt S (show (1 : ℝ) < 2 by norm_num)
  intro s h0 hs
  refine h n s h0 (hs.trans (hn.le.trans ?_))
  have : (0 : ℝ) < 2 ^ n := by positivity
  linarith

/-- `(4)`: the weighted sum of the earlier terms, with `1 / L = 10 / 13`. -/
theorem weighted_lower {s : ℝ} (hs : 0 ≤ s) : 10 / 13 * s - √s ≤ J s :=
  weight_all s s hs le_rfl

/-- `(5)`: at most `1.3 √h` terms lie in `(x, x + h]` when `x ≥ h`. -/
theorem window_bound {x h : ℕ} (hx : h ≤ x) : (A (x + h) : ℝ) - A x ≤ 13 / 10 * √h :=
  window_of_weight (weight_all h) hx le_rfl

/-- `(6)`: at most `1.93 √t` positive terms are at most `t`. -/
theorem A_bound {t : ℝ} (ht : 0 ≤ t) : (A ⌊t⌋₊ : ℝ) ≤ 193 / 100 * √t :=
  A_bound_of_weight (weight_all t) ht (by linarith)

/-! ### The first terms -/

theorem A_eq_length {n : ℕ} (hn : n ≤ 1000000) : A n = (terms.filter (· ≤ n)).length := by
  rw [A, T_eq_table n hn, ← List.toFinset_card_of_nodup (terms_nodup.filter _)]
  refine congrArg Finset.card (Finset.ext fun x => ?_)
  rw [mem_filter, table, List.mem_toFinset, List.mem_toFinset, List.mem_filter, decide_eq_true_iff]

theorem rosen_eq_of_count {k n : ℕ} (hn : n + 1 ≤ 1000000)
    (h1 : (terms.filter (· ≤ n)).length = k) (h2 : (terms.filter (· ≤ n + 1)).length = k + 1) :
    rosen (k + 1) = n + 1 := by
  rw [← A_eq_length (by omega)] at h1
  rw [← A_eq_length hn] at h2
  have h3 := le_A_iff.mp h2.ge
  have h4 : ¬ rosen (k + 1) ≤ n := fun h => by have := le_A_iff.mpr h; omega
  omega

/-- The sequence begins `0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53`. -/
theorem rosen_initial : (List.range 12).map rosen =
    [0, 1, 3, 5, 9, 13, 17, 24, 31, 38, 45, 53] := by
  have h1 := rosen_eq_of_count (k := 0) (n := 0) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h2 := rosen_eq_of_count (k := 1) (n := 2) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h3 := rosen_eq_of_count (k := 2) (n := 4) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h4 := rosen_eq_of_count (k := 3) (n := 8) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h5 := rosen_eq_of_count (k := 4) (n := 12) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h6 := rosen_eq_of_count (k := 5) (n := 16) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h7 := rosen_eq_of_count (k := 6) (n := 23) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h8 := rosen_eq_of_count (k := 7) (n := 30) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h9 := rosen_eq_of_count (k := 8) (n := 37) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h10 := rosen_eq_of_count (k := 9) (n := 44) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  have h11 := rosen_eq_of_count (k := 10) (n := 52) (by norm_num) (by decide +kernel)
    (by decide +kernel)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  simp [List.range_succ, rosen_zero, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

/-- Several pairs can share a sum: `R 6 = 7`. -/
theorem R_six : R 6 = 7 := by
  have h := rosen_initial
  simp [List.range_succ] at h
  have h4 : rosen (3 + 1) = 9 := h.2.2.2.2.1
  rw [R_eq (k := 3) (by omega),
    pairCount_congr (b := fun i => [0, 1, 3, 5].getD i 0) (fun i hi => by
      interval_cases i <;> simp [h])]
  decide

end Erdos954RosenSequence
