import Conjectures.CommonDecompositions.Blocks
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# The linear range (Section 8)

`can_linear` covers `1.45 n ≤ m ≤ 1000 n` with at most `(3/4 - η) n` parts. The written proof
passes to a subsequence along which `m / n` converges. Here each limit ratio `c` gets a
neighbourhood (`linear_local`) and compactness of `[1.45, 1000]` gives the uniform statement.
-/

namespace CommonDecompositions

open Finset

lemma exists_scale (A : ℝ) : ∃ N : ℕ, ∀ n ≥ N, A ≤ n := by
  obtain ⟨N, hN⟩ := exists_nat_ge A
  exact ⟨N, fun n hn => hN.trans (by exact_mod_cast hn)⟩

/-- For large `n` the number of matching colors beyond `D` is `o(n)`. -/
lemma exists_sqrt_small {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, 4001 * ((n.sqrt : ℝ) + 1) ≤ η * n := by
  obtain ⟨N, hN⟩ := exists_scale ((8002 / η) ^ 2 + 8002 / η + 1)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have h0 : 0 < 8002 / η := by positivity
  have h1 : (n.sqrt : ℝ) * n.sqrt ≤ n := by exact_mod_cast Nat.sqrt_le n
  have h2 : (n.sqrt : ℝ) ≤ n / (8002 / η) := by
    rw [le_div_iff₀ h0]
    by_contra hc
    push Not at hc
    have h3 : (0 : ℝ) ≤ n.sqrt := Nat.cast_nonneg _
    have h4 : (8002 / η) ^ 2 < n := by linarith
    nlinarith
  have h5 : (n : ℝ) / (8002 / η) = η * n / 8002 := by field_simp
  have h6 : 8002 ≤ η * n := by
    have : 8002 / η ≤ n := by
      have := sq_nonneg (8002 / η)
      linarith
    rwa [div_le_iff₀ hη, mul_comm] at this
  rw [h5] at h2
  linarith

/-- Matchings after the blocks. -/
lemma can_tail {n E D : ℕ} (hE : E ≤ 1000 * n) :
    Can (cls (Fin n) E D) (D + 4001 * (n.sqrt + 1)) :=
  can_matchings (Nat.succ_pos _) (by simpa using (Nat.lt_succ_sqrt n).le) (by simpa using hE)

-- the three residue cases of the written proof share one long context
set_option maxHeartbeats 1600000 in
/-- Section 8 near one limit ratio `c`. -/
lemma linear_local (c : ℝ) (hc : 145 / 100 ≤ c) (hc' : c ≤ 1000) :
    ∃ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, |(m : ℝ) - c * n| ≤ ε * n →
      m ≤ 1000 * n → ∃ k : ℕ, Can (cls (Fin n) m n) k ∧ (k : ℝ) ≤ (3 / 4 - η) * n := by
  set q := ⌊c⌋₊ with hq
  set r₀ := c - q with hr₀
  have hc0 : 0 ≤ c := by linarith
  have hr0 : 0 ≤ r₀ := by
    have := Nat.floor_le hc0
    rw [← hq] at this
    linarith
  have hr1 : r₀ < 1 := by
    have := Nat.lt_floor_add_one c
    rw [← hq] at this
    linarith
  have hq1 : 1 ≤ q := Nat.le_floor (by push_cast; linarith)
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqc : (q : ℝ) = c - r₀ := by rw [hr₀]; ring
  have hqb : (q : ℝ) ≤ 1000 := by linarith
  have hRr : ∀ (n m : ℕ) (ε : ℝ), |(m : ℝ) - c * n| ≤ ε * n →
      (((m : ℤ) - q * n : ℤ) : ℝ) ≤ (r₀ + ε) * n ∧
        (r₀ - ε) * n ≤ (((m : ℤ) - q * n : ℤ) : ℝ) := by
    intro n m ε h
    obtain ⟨h1, h2⟩ := abs_le.1 h
    push_cast
    rw [hqc]
    exact ⟨by linarith, by linarith⟩
  by_cases hhalf : r₀ = 0 ∨ r₀ = 1 / 2
  · -- the two exceptional residues, with one three-edge star in every block
    set τ : ℝ := 1 / (16 * (2 * q + 1)) with hτ
    have hτ0 : 0 < τ := by positivity
    have hτ1 : τ * (16 * (2 * q + 1)) = 1 := by rw [hτ]; field_simp
    have hτs : τ ≤ 1 / 48 := by nlinarith
    set η : ℝ := 1 / (16 * (2 * q + 1)) with hη
    have hη0 : 0 < η := by positivity
    obtain ⟨N1, hN1⟩ := exists_scale ((50 * ((q : ℝ) + 1) ^ 2 + 1) / (τ / 2))
    obtain ⟨N2, hN2⟩ := exists_sqrt_small hη0
    obtain ⟨N3, hN3⟩ := exists_scale ((2 * q + 1) / η)
    refine ⟨τ / 2, by positivity, η, hη0, max N1 (max N2 N3), fun n hn m hm hmn => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hn
    obtain ⟨hRu, hRl⟩ := hRr n m _ hm
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have hB : (0 : ℝ) ≤ 1 / 2 + τ := by positivity
    have h1 := hN1 n hn.1
    rw [div_le_iff₀ (by positivity)] at h1
    obtain ⟨b, E', D', hD, hE', -, hDl, hDu, hcan⟩ := exists_phase (V := Fin n) (q := q) (β := 1)
      (E := m) (D := n) (B := 1 / 2 + τ) (δ := τ / 2) hq1 le_rfl ((m : ℤ) - q * n) rfl
      (by positivity) (by rw [Fintype.card_fin]; linarith) (by linarith)
      (by rw [Fintype.card_fin]; exact mul_le_of_le_one_left hn0 (by linarith))
      (by
        rw [Fintype.card_fin]
        have : 0 ≤ r₀ * n := mul_nonneg hr0 hn0
        linarith)
      (fun _ => by
        rw [Fintype.card_fin]
        rcases hhalf with h | h
        · have hq2 : (2 : ℝ) ≤ q := by
            have : 1 < q := by
              have : (1 : ℝ) < q := by rw [hqc, h]; linarith
              exact_mod_cast this
            exact_mod_cast this
          have h3 : (2 : ℝ) * ((1 / 2 + τ) * n) ≤ q * ((1 / 2 + τ) * n) :=
            mul_le_mul_of_nonneg_right hq2 (mul_nonneg hB hn0)
          have h4 : 0 ≤ τ * n := mul_nonneg hτ0.le hn0
          rw [h] at hRl
          linarith
        · have h3 : (1 : ℝ) * ((1 / 2 + τ) * n) ≤ q * ((1 / 2 + τ) * n) :=
            mul_le_mul_of_nonneg_right hqr (mul_nonneg hB hn0)
          rw [h] at hRl
          linarith)
      (by
        rw [Fintype.card_fin]
        have : r₀ * n ≤ 1 / 2 * n := by
          refine mul_le_mul_of_nonneg_right ?_ hn0
          rcases hhalf with h | h <;> linarith only [h]
        linarith)
    rw [Fintype.card_fin] at hDl hDu
    refine ⟨D' + 4001 * (n.sqrt + 1) + b * q, hcan _ (can_tail (hE'.trans hmn)), ?_⟩
    have h2 := hN2 n hn.2.1
    have h3 := hN3 n hn.2.2
    rw [div_le_iff₀ hη0] at h3
    have hDr : (n : ℝ) = D' + b * (2 * q + 1) := by exact_mod_cast hD
    push_cast at hDu ⊢
    have key : ((b : ℝ) * q) * (2 * q + 1) = (n - D') * q := by rw [hDr]; ring
    have hmain : ((D' : ℝ) + b * q) * (2 * q + 1) ≤ (3 / 4 - 3 * η) * n * (2 * q + 1) := by
      have h4 : (D' : ℝ) * (q + 1) ≤ ((1 / 2 + τ) * n + (2 * q + 1)) * (q + 1) :=
        mul_le_mul_of_nonneg_right hDu (by positivity)
      have h5 : η * (16 * (2 * q + 1)) = 1 := hτ1
      have h6 : (2 * (q : ℝ) + 1) * (q + 1) ≤ η * n * (2 * q + 1) := by
        have h7 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ q + 1 by positivity)
        have h8 : (n : ℝ) * η * (q + 1) ≤ n * η * (2 * q + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hn0 hη0.le)
        linarith
      nlinarith
    have := le_of_mul_le_mul_right hmain (by positivity)
    linarith
  rw [not_or] at hhalf
  have hr0' : 0 < r₀ := lt_of_le_of_ne hr0 (Ne.symm hhalf.1)
  rcases lt_or_gt_of_ne hhalf.2 with hlow | hhigh
  · set M := max r₀ (1 / 2 - r₀) with hM
    have hM1 : M < 1 / 2 := max_lt hlow (by linarith)
    have hMr : r₀ ≤ M := le_max_left _ _
    have hMr' : 1 / 2 - r₀ ≤ M := le_max_right _ _
    set g := (1 / 2 - M) / 2 with hg
    have hg0 : 0 < g := by rw [hg]; linarith
    have hη0 : 0 < g / 8 := by positivity
    obtain ⟨N1, hN1⟩ := exists_scale ((50 * ((q : ℝ) + 1) ^ 2 + 1) / (g / 2))
    obtain ⟨N2, hN2⟩ := exists_sqrt_small hη0
    obtain ⟨N3, hN3⟩ := exists_scale ((2 * q) / (g / 8))
    refine ⟨g / 2, by positivity, g / 8, hη0, max N1 (max N2 N3), fun n hn m hm hmn => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hn
    obtain ⟨hRu, hRl⟩ := hRr n m _ hm
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 := hN1 n hn.1
    rw [div_le_iff₀ (by positivity)] at h1
    have hMg : M = 1 / 2 - 2 * g := by rw [hg]; ring
    have hM0 : 1 / 4 ≤ M := by linarith
    have hgs : g ≤ 1 / 8 := by linarith
    obtain ⟨b, E', D', hD, hE', -, hDl, hDu, hcan⟩ := exists_phase (V := Fin n) (q := q) (β := 0)
      (E := m) (D := n) (B := M + g) (δ := g / 2) hq1 zero_le_one ((m : ℤ) - q * n) rfl
      (by positivity) (by rw [Fintype.card_fin]; linarith) (by linarith)
      (by rw [Fintype.card_fin]; exact mul_le_of_le_one_left hn0 (by linarith))
      (by
        rw [Fintype.card_fin]
        have : (1 / 2 + g / 2) * n ≤ (r₀ - g / 2) * n + (M + g) * n := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hn0
        linarith)
      (fun h => absurd h zero_ne_one)
      (by
        rw [Fintype.card_fin]
        have : (r₀ + g / 2) * n ≤ (M + g - g / 2) * n :=
          mul_le_mul_of_nonneg_right (by linarith) hn0
        linarith)
    rw [Fintype.card_fin] at hDl hDu
    refine ⟨D' + 4001 * (n.sqrt + 1) + b * q, hcan _ (can_tail (hE'.trans hmn)), ?_⟩
    have h2 := hN2 n hn.2.1
    have h3 := hN3 n hn.2.2
    rw [div_le_iff₀ hη0] at h3
    have hDr : (n : ℝ) = D' + b * (2 * q) := by exact_mod_cast hD
    push_cast at hDu ⊢
    have key : (b : ℝ) * q = (n - D') / 2 := by rw [hDr]; ring
    have h4 : (M + g) * n = (1 / 2 - g) * n := by rw [hMg]; ring
    have h5 : 0 ≤ g * n := mul_nonneg hg0.le hn0
    rw [h4] at hDu
    rw [key]
    linarith
  · set g := r₀ - 1 / 2 with hg
    have hg0 : 0 < g := by rw [hg]; linarith
    have hg1 : g < 1 / 2 := by rw [hg]; linarith
    set τ := min (g / (16 * (q + 2))) ((1 - r₀) / 2) with hτ
    have hτ0 : 0 < τ := lt_min (by positivity) (by linarith)
    have hτ1 : τ * (16 * (q + 2)) ≤ g := by
      have := min_le_left (g / (16 * ((q : ℝ) + 2))) ((1 - r₀) / 2)
      rwa [← hτ, le_div_iff₀ (by positivity)] at this
    have hτ2 : τ ≤ (1 - r₀) / 2 := min_le_right _ _
    have hτg : τ ≤ g / 48 := by nlinarith
    set η := g / (32 * (q + 2)) with hη
    have hη0 : 0 < η := by positivity
    have hη1 : η * (32 * (q + 2)) = g := by rw [hη]; field_simp
    have hr : r₀ = 1 / 2 + g := by rw [hg]; ring
    clear_value τ η g r₀ q
    obtain ⟨N1, hN1⟩ := exists_scale ((50 * ((q : ℝ) + 2) ^ 2 + 1) / (τ / 2))
    obtain ⟨N2, hN2⟩ := exists_sqrt_small hη0
    obtain ⟨N3, hN3⟩ := exists_scale ((2 * q + 3) / η)
    obtain ⟨N4, hN4⟩ := exists_scale (16 * q / τ)
    refine ⟨τ / 4, by positivity, η, hη0, max N1 (max N2 (max N3 N4)), fun n hn m hm hmn => ?_⟩
    simp only [ge_iff_le, max_le_iff] at hn
    obtain ⟨hRu, hRl⟩ := hRr n m _ hm
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h1 := hN1 n hn.1
    rw [div_le_iff₀ (by positivity)] at h1
    have h4 := hN4 n hn.2.2.2
    rw [div_le_iff₀ hτ0] at h4
    have hsq : 50 * ((q : ℝ) + 1) ^ 2 ≤ 50 * ((q : ℝ) + 2) ^ 2 := by
      have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      nlinarith
    have hτn : 0 ≤ τ * n := mul_nonneg hτ0.le hn0
    obtain ⟨b1, E1, D1, hD, hE1, hR1, hDl, hDu, hcan⟩ := exists_phase (V := Fin n) (q := q)
      (β := 0) (E := m) (D := n) (B := r₀ + τ) (δ := τ / 2) hq1 zero_le_one ((m : ℤ) - q * n) rfl
      (by positivity) (by rw [Fintype.card_fin]; linarith only [h1, hsq]) (by linarith only [hτ0, hr0])
      (by rw [Fintype.card_fin]; exact mul_le_of_le_one_left hn0 (by linarith only [hτ2, hτ0, hr1]))
      (by
        rw [Fintype.card_fin]
        have : (1 / 2 + τ / 2) * n ≤ (r₀ - τ / 4) * n + (r₀ + τ) * n := by
          rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hn0
        linarith)
      (fun h => absurd h zero_ne_one)
      (by
        rw [Fintype.card_fin]
        have : (r₀ + τ / 4) * n ≤ (r₀ + τ - τ / 2) * n :=
          mul_le_mul_of_nonneg_right (by linarith) hn0
        linarith)
    rw [Fintype.card_fin] at hDl hDu
    push_cast at hDu
    -- the difference preserved by the second group of blocks
    set R2 : ℤ := (E1 : ℤ) - ((q + 1 : ℕ) : ℤ) * D1 with hR2
    have hR2r : (R2 : ℝ) = (((m : ℤ) - q * n : ℤ) : ℝ) - D1 := by
      rw [← hR1, hR2]
      push_cast
      ring
    have hR2u : (R2 : ℝ) ≤ (τ / 4 - τ) * n := by
      rw [hR2r]
      have e : (r₀ + τ / 4) * n - (r₀ + τ) * n = (τ / 4 - τ) * n := by ring
      linarith
    have hR2l : (-(τ / 4) - τ) * n - 2 * q ≤ (R2 : ℝ) := by
      rw [hR2r]
      have e : (r₀ - τ / 4) * n - (r₀ + τ) * n = (-(τ / 4) - τ) * n := by ring
      linarith
    have hBA : 1 / 2 + 2 * τ ≤ r₀ + τ := by linarith
    have hB0 : (0 : ℝ) ≤ 1 / 2 + 2 * τ := by positivity
    obtain ⟨b2, E2, D2, hD2, hE2, -, hD2l, hD2u, hcan2⟩ := exists_phase (V := Fin n)
      (q := q + 1) (β := 1) (E := E1) (D := D1) (B := 1 / 2 + 2 * τ) (δ := τ / 2)
      (Nat.succ_pos q) le_rfl R2 hR2 (by positivity)
      (by rw [Fintype.card_fin, Nat.cast_add_one, add_assoc (q : ℝ), one_add_one_eq_two, mul_comm (τ / 2)]; exact h1)
      (by linarith only [hτ0])
      (by
        rw [Fintype.card_fin]
        exact (mul_le_mul_of_nonneg_right hBA hn0).trans hDl)
      (by
        rw [Fintype.card_fin]
        linarith)
      (fun _ => by
        rw [Fintype.card_fin]
        push_cast
        have h5 : (2 : ℝ) * ((1 / 2 + 2 * τ) * n) ≤ (q + 1) * ((1 / 2 + 2 * τ) * n) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hB0 hn0)
        linarith)
      (by
        rw [Fintype.card_fin]
        linarith)
    rw [Fintype.card_fin] at hD2l hD2u
    push_cast at hD2u
    refine ⟨D2 + 4001 * (n.sqrt + 1) + b2 * (q + 1) + b1 * q,
      hcan _ (hcan2 _ (can_tail (hE2.trans (hE1.trans hmn)))), ?_⟩
    have h2 := hN2 n hn.2.1
    have h3 := hN3 n hn.2.2.1
    rw [div_le_iff₀ hη0] at h3
    have hDr : (n : ℝ) = D1 + b1 * (2 * q) := by exact_mod_cast hD
    have hD2r : (D1 : ℝ) = D2 + b2 * (2 * q + 3) := by
      have : D1 = D2 + b2 * (2 * q + 3) := by rw [hD2]; ring
      exact_mod_cast this
    push_cast
    have key1 : (b1 : ℝ) * q = (n - D1) / 2 := by rw [hDr]; ring
    have key2 : ((b2 : ℝ) * (q + 1)) * (2 * q + 3) = (D1 - D2) * (q + 1) := by rw [hD2r]; ring
    have hmain : ((D2 : ℝ) + b2 * (q + 1) + b1 * q) * (2 * (2 * q + 3)) ≤
        (3 / 4 - 2 * η) * n * (2 * (2 * q + 3)) := by
      have hqn : (0 : ℝ) ≤ q := Nat.cast_nonneg _
      have h6 : (D2 : ℝ) * (q + 2) ≤ ((1 / 2 + 2 * τ) * n + (2 * q + 3)) * (q + 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith
      have h7 : (r₀ + τ) * n ≤ D1 := hDl
      have h8 : (2 * (q : ℝ) + 3) * (q + 2) ≤ η * n * (q + 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h9 : τ * n * (16 * (q + 2)) ≤ g * n := by
        have := mul_le_mul_of_nonneg_right hτ1 hn0
        linarith
      have h10 : η * n * (32 * (q + 2)) = g * n := by rw [← hη1]; ring
      have h11 : 0 ≤ η * n := mul_nonneg hη0.le hn0
      rw [hr] at h7
      nlinarith
    have := le_of_mul_le_mul_right hmain (by positivity)
    linarith

/-- Section 8: every edge count between `1.45 n` and `1000 n`. -/
lemma can_linear : ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 145 * n ≤ 100 * m →
    m ≤ 1000 * n → ∃ k : ℕ, Can (cls (Fin n) m n) k ∧ (k : ℝ) ≤ (3 / 4 - η) * n := by
  have key : ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m : ℝ) / n ∈ Set.Icc (145 / 100 : ℝ) 1000 → m ≤ 1000 * n →
      ∃ k : ℕ, Can (cls (Fin n) m n) k ∧ (k : ℝ) ≤ (3 / 4 - η) * n := by
    refine isCompact_Icc.induction_on (p := fun s : Set ℝ => ∃ η > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
      ∀ m : ℕ, (m : ℝ) / n ∈ s → m ≤ 1000 * n →
      ∃ k : ℕ, Can (cls (Fin n) m n) k ∧ (k : ℝ) ≤ (3 / 4 - η) * n) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, 0, fun _ _ _ h => h.elim⟩
    · rintro s t hst ⟨η, hη, N, h⟩
      exact ⟨η, hη, N, fun n hn m hm => h n hn m (hst hm)⟩
    · rintro s t ⟨η, hη, N, h⟩ ⟨η', hη', N', h'⟩
      refine ⟨min η η', lt_min hη hη', max N N', fun n hn m hm hmn => ?_⟩
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rw [ge_iff_le, max_le_iff] at hn
      rcases hm with hm | hm
      · obtain ⟨k, hk, hk'⟩ := h n hn.1 m hm hmn
        refine ⟨k, hk, hk'.trans (mul_le_mul_of_nonneg_right ?_ hn0)⟩
        exact sub_le_sub_left (min_le_left _ _) _
      · obtain ⟨k, hk, hk'⟩ := h' n hn.2 m hm hmn
        refine ⟨k, hk, hk'.trans (mul_le_mul_of_nonneg_right ?_ hn0)⟩
        exact sub_le_sub_left (min_le_right _ _) _
    · intro c hc
      obtain ⟨ε, hε, η, hη, N, h⟩ := linear_local c hc.1 hc.2
      refine ⟨Metric.ball c ε, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε), η, hη,
        max N 1, fun n hn m hm hmn => ?_⟩
      rw [ge_iff_le, max_le_iff] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.2
      refine h n hn.1 m ?_ hmn
      rw [Metric.mem_ball, Real.dist_eq] at hm
      have e : (m : ℝ) - c * n = ((m : ℝ) / n - c) * n := by field_simp
      rw [e, abs_mul, abs_of_pos hn0]
      exact mul_le_mul_of_nonneg_right hm.le hn0.le
  obtain ⟨η, hη, N, h⟩ := key
  refine ⟨η, hη, max N 1, fun n hn m h1 h2 => ?_⟩
  rw [ge_iff_le, max_le_iff] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.2
  refine h n hn.1 m ⟨?_, ?_⟩ h2
  · rw [le_div_iff₀ hn0]
    have : (145 * n : ℝ) ≤ 100 * m := by exact_mod_cast h1
    linarith
  · rw [div_le_iff₀ hn0]
    exact_mod_cast h2

end CommonDecompositions
