import Conjectures.ErdosBalogDistinctCircumradii.Polygon
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The minimum, the equality cases and stability
-/

namespace ErdosBalogDistinctCircumradii

open Finset Filter
open scoped Pointwise Topology

noncomputable section

/-- The minimum number of radii of `m + 1` points, for large `m`. -/
def minimumCount (m : ℕ) : ℕ := (m + 1) / 2 - if m % 3 = 0 ∨ m % 6 = 5 then 1 else 0

/-- The orders `N` listed in the table of the source. -/
def IsOptimalOrder (m N : ℕ) : Prop :=
  (N = m ∧ m % 6 ≠ 5) ∨ (N = m + 1 ∧ (m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 5)) ∨
    (N = m + 2 ∧ (m % 6 = 1 ∨ m % 6 = 4))

theorem polygonCount_mod (N : ℕ) : polygonCount N = (N + 1) / 2 - if N % 3 = 0 then 1 else 0 := by
  unfold polygonCount; simp only [Nat.dvd_iff_mod_eq_zero]

/-- The minimum of `b(N)` over `N ≥ m`, and the orders that attain it. -/
theorem polygonCount_minimum {m N : ℕ} (hm : 1 ≤ m) (h : m ≤ N) :
    minimumCount m ≤ polygonCount N ∧ (polygonCount N = minimumCount m ↔ IsOptimalOrder m N) := by
  rw [polygonCount_mod]
  unfold minimumCount IsOptimalOrder
  split_ifs <;> omega

theorem exists_optimalOrder (m : ℕ) : ∃ N, IsOptimalOrder m N := by
  by_cases h : m % 6 = 5
  · exact ⟨m + 1, Or.inr (Or.inl ⟨rfl, by omega⟩)⟩
  · exact ⟨m, Or.inl ⟨rfl, h⟩⟩

theorem IsOptimalOrder.bounds {m N : ℕ} (h : IsOptimalOrder m N) : m ≤ N ∧ N ≤ m + 2 := by
  unfold IsOptimalOrder at h; omega

/-- `minimumCount m = min_{N ≥ m} b(N)`. -/
theorem minimumCount_isLeast {m : ℕ} (hm : 1 ≤ m) :
    IsLeast {b | ∃ N, m ≤ N ∧ b = polygonCount N} (minimumCount m) := by
  constructor
  · obtain ⟨N, hN⟩ := exists_optimalOrder m
    exact ⟨N, hN.bounds.1, ((polygonCount_minimum hm hN.bounds.1).2.mpr hN).symm⟩
  · rintro b ⟨N, hN, rfl⟩; exact (polygonCount_minimum hm hN).1

/-- The table of the source, with the least supporting orders and the minimum. -/
theorem minimum_table (q N : ℕ) :
    (minimumCount (6 * q) = 3 * q - 1 ∧ (IsOptimalOrder (6 * q) N ↔ N = 6 * q)) ∧
    (minimumCount (6 * q + 1) = 3 * q + 1 ∧
      (IsOptimalOrder (6 * q + 1) N ↔ N = 6 * q + 1 ∨ N = 6 * q + 1 + 1 ∨ N = 6 * q + 1 + 2)) ∧
    (minimumCount (6 * q + 2) = 3 * q + 1 ∧
      (IsOptimalOrder (6 * q + 2) N ↔ N = 6 * q + 2 ∨ N = 6 * q + 2 + 1)) ∧
    (minimumCount (6 * q + 3) = 3 * q + 1 ∧ (IsOptimalOrder (6 * q + 3) N ↔ N = 6 * q + 3)) ∧
    (minimumCount (6 * q + 4) = 3 * q + 2 ∧
      (IsOptimalOrder (6 * q + 4) N ↔ N = 6 * q + 4 ∨ N = 6 * q + 4 + 2)) ∧
    (minimumCount (6 * q + 5) = 3 * q + 2 ∧
      (IsOptimalOrder (6 * q + 5) N ↔ N = 6 * q + 5 + 1)) := by
  unfold minimumCount IsOptimalOrder
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    first | omega | (split_ifs <;> omega)

/-- The full regular `m`-gon attains the minimum unless `m + 1` is a multiple of six, when it has
one more radius. -/
theorem full_polygon_count (m : ℕ) :
    polygonCount m = minimumCount m + if 6 ∣ m + 1 then 1 else 0 := by
  rw [polygonCount_mod]; unfold minimumCount
  split_ifs <;> omega

/-- Three points of a circle and its center are neither collinear nor concyclic. -/
theorem admissible_centered (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 3 ≤ A.card) :
    Admissible (centered c ρ A) := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := two_lt_card.mp (show 2 < A.card from hA)
  have inj := circle_point_injective c hρ
  have mem : ∀ a ∈ A, c + ρ * pt a ∈ centered c ρ A := fun a ha => mem_centered.mpr
    (Or.inr ⟨a, ha, rfl⟩)
  have hd := det_ne_zero_of_dist (dist_circle_point c hρ x) (dist_circle_point c hρ y)
    (dist_circle_point c hρ z) (inj.ne hxy) (inj.ne hxz) (inj.ne hyz)
  constructor
  · intro h
    refine hd ((collinear_iff _ _ _).mp (h.subset ?_))
    rintro w (rfl | rfl | rfl)
    · exact mem x hx
    · exact mem y hy
    · exact mem z hz
  · rintro ⟨c', r, h⟩
    have hc := center_unique hd (dist_circle_point c hρ x) (dist_circle_point c hρ y)
      (dist_circle_point c hρ z) (h _ (mem x hx)) (h _ (mem y hy)) (h _ (mem z hz))
    have h1 := h c (mem_centered.mpr (Or.inl rfl))
    have h2 := h _ (mem x hx)
    rw [← hc, dist_self] at h1
    rw [← hc, dist_circle_point c hρ x] at h2
    linarith

/-- For `3 ≤ m ≤ N`, there is an admissible set with the center and `m` vertices of a regular
`N`-gon. -/
theorem exists_centeredSelection {m N : ℕ} (hm : 3 ≤ m) (h : m ≤ N) :
    ∃ P : Finset ℂ, Admissible P ∧ P.card = m + 1 ∧ IsCenteredSelection P N := by
  have hN : 0 < N := by omega
  obtain ⟨A, hA, hc⟩ := exists_subset_card_eq (s := mu N) (n := m) (by rwa [card_mu hN])
  refine ⟨centered 0 1 A, admissible_centered 0 one_pos (by omega), by
    rw [card_centered 0 one_pos, hc], isCenteredSelection_centered 0 one_pos (by omega) ?_⟩
  intro x hx y hy
  exact (mem_mu hN).mp (sub_mem_mu hN (hA hx) (hA hy))

/-- Every listed choice attains the listed value, for every `m ≥ 3`. -/
theorem minimum_attained_of_optimal {P : Finset ℂ} {N : ℕ} (hP : 4 ≤ P.card)
    (hN : IsOptimalOrder (P.card - 1) N) (h : IsCenteredSelection P N) :
    radiusCount P = minimumCount (P.card - 1) := by
  have hb := hN.bounds
  rw [h.radiusCount_eq hP (by omega)]
  exact (polygonCount_minimum (by omega) hb.1).2.mpr hN

theorem minimum_attained {m : ℕ} (hm : 3 ≤ m) :
    ∃ P : Finset ℂ, Admissible P ∧ P.card = m + 1 ∧ radiusCount P = minimumCount m := by
  obtain ⟨N, hN⟩ := exists_optimalOrder m
  obtain ⟨P, h1, h2, h3⟩ := exists_centeredSelection hm hN.bounds.1
  refine ⟨P, h1, h2, ?_⟩
  have := minimum_attained_of_optimal (P := P) (by omega) (by rwa [h2, Nat.add_sub_cancel]) h3
  rwa [h2, Nat.add_sub_cancel] at this

/-- Large sets with at most `n - 6` radii have the centered form. -/
theorem centered_of_few (hU : UnitCircleBound) : ∃ N₀ : ℕ, ∀ P : Finset ℂ, N₀ ≤ P.card →
    Admissible P → radiusCount P + 6 ≤ P.card →
      ∃ (c : ℂ) (ρ : ℝ) (A : Finset Turn), 0 < ρ ∧ P = centered c ρ A ∧ A.card + 1 = P.card := by
  obtain ⟨N, hN⟩ := inverse_theorem hU 1
  refine ⟨N, fun P hP hadm hR => ?_⟩
  rcases hN P hP hadm (by rw [one_mul]; exact_mod_cast (by omega : radiusCount P ≤ P.card)) with
    ⟨c, hc, ρ, hρ, h⟩ | ⟨-, h⟩
  · obtain ⟨A, hA, hA'⟩ := exists_param hc hρ h
    exact ⟨c, ρ, A, hρ, hA, hA'⟩
  · omega

theorem centered_stability {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {A : Finset Turn} (hA : 3 ≤ A.card)
    (hR : 4 * radiusCount (centered c ρ A) + 4 < 3 * A.card) :
    ∃ N, A.card ≤ N ∧ N ≤ 2 * radiusCount (centered c ρ A) + 2 ∧
      IsCenteredSelection (centered c ρ A) N := by
  have h1 := (card_diff_le c hρ hA).1
  have h2 := small_diff (A := A) (by omega)
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  have h3 : A.card ≤ (A - A).card := by
    rw [← card_image_of_injective A (sub_left_injective (b := a))]
    refine card_le_card fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact sub_mem_sub hx ha
  refine ⟨(A - A).card, h3, h1, isCenteredSelection_centered c hρ (by omega) fun x hx y hy => ?_⟩
  rw [← mem_mu (by omega), ← h2]
  exact sub_mem_sub hx hy

/-- **Stability.** For large `n`, a set with `R(P) < 3 (n - 1) / 4 - 1` consists of the center and
`n - 1` vertices of a regular polygon of order `N`, where
`n - 1 ≤ N ≤ 2 R(P) + 2 < 3 (n - 1) / 2`. -/
theorem stability (hU : UnitCircleBound) : ∃ N₀ : ℕ, ∀ P : Finset ℂ, N₀ ≤ P.card →
    Admissible P → (radiusCount P : ℝ) < 3 * (P.card - 1) / 4 - 1 →
      ∃ N : ℕ, P.card - 1 ≤ N ∧ N ≤ 2 * radiusCount P + 2 ∧
        (2 * radiusCount P + 2 : ℝ) < 3 * (P.card - 1) / 2 ∧ IsCenteredSelection P N := by
  obtain ⟨N₀, hN₀⟩ := centered_of_few hU
  refine ⟨max N₀ 20, fun P hP hadm hR => ?_⟩
  have h20 : 20 ≤ P.card := (le_max_right _ _).trans hP
  have hR' : 4 * radiusCount P + 7 < 3 * P.card := by
    have : (4 * radiusCount P + 7 : ℝ) < 3 * P.card := by linarith
    exact_mod_cast this
  obtain ⟨c, ρ, A, hρ, rfl, hA⟩ := hN₀ P ((le_max_left _ _).trans hP) hadm (by omega)
  obtain ⟨N, h1, h2, h3⟩ := centered_stability (c := c) hρ (by omega) (by omega : _ < 3 * A.card)
  exact ⟨N, by omega, h2, by linarith, h3⟩

/-- **Minimum and equality.** For large `n`, every admissible set of `n` points has at least
`minimumCount (n - 1)` radii. Equality holds exactly for the center and `n - 1` vertices of a
regular polygon of one of the listed orders. -/
theorem minimum_and_equality (hU : UnitCircleBound) : ∃ N₀ : ℕ, ∀ P : Finset ℂ, N₀ ≤ P.card →
    Admissible P → minimumCount (P.card - 1) ≤ radiusCount P ∧
      (radiusCount P = minimumCount (P.card - 1) ↔
        ∃ N, IsOptimalOrder (P.card - 1) N ∧ IsCenteredSelection P N) := by
  obtain ⟨N₀, hN₀⟩ := stability hU
  refine ⟨max N₀ 20, fun P hP hadm => ?_⟩
  have h20 : 20 ≤ P.card := (le_max_right _ _).trans hP
  have hmin : 2 * minimumCount (P.card - 1) ≤ P.card := by
    unfold minimumCount; split_ifs <;> omega
  have key : radiusCount P ≤ minimumCount (P.card - 1) →
      radiusCount P = minimumCount (P.card - 1) ∧
        ∃ N, IsOptimalOrder (P.card - 1) N ∧ IsCenteredSelection P N := by
    intro hle
    obtain ⟨N, h1, h2, -, h4⟩ := hN₀ P ((le_max_left _ _).trans hP) hadm (by
      have : (2 * radiusCount P : ℝ) ≤ P.card := by exact_mod_cast (by omega)
      have h20' : (20 : ℝ) ≤ P.card := by exact_mod_cast h20
      linarith)
    have h5 := h4.radiusCount_eq (by omega) (by omega)
    have h6 := polygonCount_minimum (by omega) h1
    have h7 : radiusCount P = minimumCount (P.card - 1) := by omega
    exact ⟨h7, N, h6.2.mp (by omega), h4⟩
  refine ⟨?_, fun h => (key h.le).2, ?_⟩
  · by_contra h
    push Not at h
    have := (key h.le).1
    omega
  · rintro ⟨N, hN, h⟩
    exact minimum_attained_of_optimal (by omega) hN h

/-- The minimum over admissible sets of `m + 1` points equals `min_{N ≥ m} b(N)`, for large `m`. -/
theorem minimum_isLeast (hU : UnitCircleBound) : ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    IsLeast {r | ∃ P : Finset ℂ, Admissible P ∧ P.card = m + 1 ∧ radiusCount P = r}
      (minimumCount m) := by
  obtain ⟨N₀, hN₀⟩ := minimum_and_equality hU
  refine ⟨max N₀ 3, fun m hm => ⟨minimum_attained ((le_max_right _ _).trans hm), ?_⟩⟩
  rintro r ⟨P, h1, h2, rfl⟩
  have := (hN₀ P (by have := (le_max_left _ _).trans hm; omega) h1).1
  rwa [h2, Nat.add_sub_cancel] at this

/-- In the equality cases the listed order is the least order of a regular polygon that supports
the set. -/
theorem optimalOrder_isLeast {P : Finset ℂ} (hP : 5 ≤ P.card) {N : ℕ}
    (hN : IsOptimalOrder (P.card - 1) N) (h : IsCenteredSelection P N) :
    IsLeast {N' | IsCenteredSelection P N'} N := by
  refine ⟨h, fun N' h' => ?_⟩
  have hb := hN.bounds
  exact Nat.le_of_dvd (by have := h'.1; omega) ((h.order_dvd hP (by omega) h'.1).mp h')

/-- **Asymptotic stability.** Along a sequence with `R(P) ≤ (1 / 2 + o(1)) n`, eventually `P` is the
center and all but `o(n)` vertices of a regular polygon. -/
theorem asymptotic_stability (hU : UnitCircleBound) (P : ℕ → Finset ℂ)
    (hadm : ∀ i, Admissible (P i)) (hcard : Tendsto (fun i => (P i).card) atTop atTop)
    (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hR : ∀ i, (radiusCount (P i) : ℝ) ≤ (1 / 2 + ε i) * (P i).card) :
    ∃ N : ℕ → ℕ, (∀ᶠ i in atTop, IsCenteredSelection (P i) (N i) ∧ (P i).card - 1 ≤ N i) ∧
      Tendsto (fun i => ((N i : ℝ) - ((P i).card - 1)) / (P i).card) atTop (𝓝 0) := by
  classical
  obtain ⟨N₀, hN₀⟩ := stability hU
  have hev : ∀ᶠ i in atTop, ∃ N : ℕ, IsCenteredSelection (P i) N ∧ (P i).card - 1 ≤ N ∧
      N ≤ 2 * radiusCount (P i) + 2 := by
    filter_upwards [hcard.eventually_ge_atTop (max N₀ 20), hε.eventually_lt_const
      (show (0 : ℝ) < 1 / 8 by norm_num)] with i hi hεi
    have h20 : (20 : ℝ) ≤ (P i).card := by exact_mod_cast (le_max_right _ _).trans hi
    obtain ⟨N, h1, h2, -, h4⟩ := hN₀ (P i) ((le_max_left _ _).trans hi) (hadm i)
      (by have := hR i; nlinarith)
    exact ⟨N, h4, h1, h2⟩
  let N : ℕ → ℕ := fun i => if h : ∃ N : ℕ, IsCenteredSelection (P i) N ∧ (P i).card - 1 ≤ N ∧
      N ≤ 2 * radiusCount (P i) + 2 then h.choose else 0
  have hN : ∀ᶠ i in atTop, IsCenteredSelection (P i) (N i) ∧ (P i).card - 1 ≤ N i ∧
      N i ≤ 2 * radiusCount (P i) + 2 := by
    filter_upwards [hev] with i hi
    simp only [N, dite_eq_left hi]
    exact hi.choose_spec
  refine ⟨N, hN.mono fun i h => ⟨h.1, h.2.1⟩, ?_⟩
  have hinv : Tendsto (fun i => (3 : ℝ) / (P i).card) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat 3).comp hcard
  have hup : Tendsto (fun i => 2 * ε i + 3 / ((P i).card : ℝ)) atTop (𝓝 0) := by
    simpa using (hε.const_mul 2).add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [hN] with i hi
    have h : ((P i).card : ℝ) ≤ N i + 1 := by exact_mod_cast (by omega)
    exact div_nonneg (by linarith) (Nat.cast_nonneg _)
  · filter_upwards [hN, hcard.eventually_ge_atTop 1] with i hi h1
    have hpos : (0 : ℝ) < (P i).card := by exact_mod_cast h1
    have h : (N i : ℝ) ≤ 2 * radiusCount (P i) + 2 := by exact_mod_cast hi.2.2
    have := hR i
    rw [div_le_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    linarith

end

end ErdosBalogDistinctCircumradii
