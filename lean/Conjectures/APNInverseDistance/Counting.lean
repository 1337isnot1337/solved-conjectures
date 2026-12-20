import Conjectures.APNInverseDistance.Basic

/-! # APN distance from the binary inverse: the simultaneous count

The changed set `D`, the triple lower bound on `|E_x ∩ D|`, and the Cauchy–Schwarz
inequality `2ℓ ≤ d + √(2Q + (6√Q + 20) d)` of `results/apn-inverse-distance/PROOF.md`.
-/

set_option linter.unusedSectionVars false

namespace APNInverseDistance

open Finset

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] {n : ℕ}

/-- The changed set `D = {x : G x ≠ x⁻¹}`. -/
def changed (G : F → F) : Finset F := univ.filter (fun x => G x ≠ x⁻¹)

theorem hammingDist_eq_card_changed (G : F → F) :
    hammingDist G (fun x : F => x⁻¹) = (changed G).card := rfl

theorem mem_changed {G : F → F} {x : F} : x ∈ changed G ↔ G x ≠ x⁻¹ := by
  simp [changed]

/-- At a changed input, `|𝒯(x, G x)| ≤ |E_x ∩ D|`. -/
theorem card_T_le_inter (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {G : F → F}
    (hG : IsAPN G) {x : F} (hx : x ∈ changed G) :
    (T x (G x)).card ≤ (changed G ∩ E x (G x)).card := by
  have hx' := mem_changed.mp hx
  classical
  let f : Finset F → F := fun s =>
    if hs : s ∈ T x (G x) then Classical.choose (triple_meets_changed hG hx' hs) else x
  have hf : ∀ s (hs : s ∈ T x (G x)), f s ∈ s ∧ G (f s) ≠ (f s)⁻¹ := by
    intro s hs
    have := Classical.choose_spec (triple_meets_changed hG hx' hs)
    simp only [f, hs, ↓reduceDIte]
    exact this
  refine card_le_card_of_injOn f (fun s hs => ?_) (fun s hs t ht hst => ?_)
  · have hs : s ∈ T x (G x) := hs
    obtain ⟨h1, h2⟩ := hf s hs
    refine mem_inter.mpr ⟨mem_changed.mpr h2, ?_⟩
    unfold E
    exact mem_biUnion.mpr ⟨s, hs, h1⟩
  · have hs : s ∈ T x (G x) := hs
    have ht : t ∈ T x (G x) := ht
    by_contra hne
    have hd := T_disjoint hcard hn hs ht hne
    have h1 := (hf s hs).1
    have h2 := (hf t ht).1
    rw [hst] at h1
    exact Finset.disjoint_left.mp hd h1 h2

theorem inter_subset_erase {G : F → F} (x : F) :
    changed G ∩ E x (G x) ⊆ (changed G).erase x := by
  intro z hz
  obtain ⟨h1, h2⟩ := mem_inter.mp hz
  refine mem_erase.mpr ⟨?_, h1⟩
  rintro rfl
  exact not_mem_E h2

/-- Every changed input gives `d ≥ |𝒯(x, G x)| + 1`. -/
theorem card_T_add_one_le (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {G : F → F}
    (hG : IsAPN G) {x : F} (hx : x ∈ changed G) :
    (T x (G x)).card + 1 ≤ (changed G).card := by
  have h1 := card_T_le_inter hcard hn hG hx
  have h2 := card_le_card (inter_subset_erase (G := G) x)
  rw [card_erase_of_mem hx] at h2
  have : 0 < (changed G).card := card_pos.mpr ⟨x, hx⟩
  omega

/-- Equality structure: if `d = L + 1` for a lower bound `L` on the row sizes at changed
inputs, every changed row has exactly `L` triples and `D \ {x} ⊆ E_x`. -/
theorem equality_structure (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) {G : F → F}
    (hG : IsAPN G) {L : ℕ} (hL : ∀ x ∈ changed G, L ≤ (T x (G x)).card)
    (hd : (changed G).card = L + 1) {x : F} (hx : x ∈ changed G) :
    (T x (G x)).card = L ∧ (changed G).erase x ⊆ E x (G x) := by
  have h1 := card_T_le_inter hcard hn hG hx
  have h2 := card_le_card (inter_subset_erase (G := G) x)
  rw [card_erase_of_mem hx] at h2
  have h3 := hL x hx
  refine ⟨by omega, ?_⟩
  have heq : changed G ∩ E x (G x) = (changed G).erase x :=
    eq_of_subset_of_card_le (inter_subset_erase x) (by rw [card_erase_of_mem hx]; omega)
  rw [← heq]
  exact inter_subset_right

/-- At most two changed inputs share a pole set. -/
theorem card_same_poles_le {G : F → F} (P0 : Finset F) :
    ((changed G).filter (fun y => poles y (G y) = P0)).card ≤ 2 := by
  set S := (changed G).filter (fun y => poles y (G y) = P0) with hS
  by_cases hemp : S.Nonempty
  · obtain ⟨y0, hy0⟩ := hemp
    have hy0' := mem_filter.mp hy0
    by_cases h0 : (0 : F) ∈ S
    · have h0' := mem_filter.mp h0
      have hG0 : G 0 ≠ 0 := by have := mem_changed.mp h0'.1; simpa using this
      have hP0 : P0 = {(G 0)⁻¹} := by rw [← h0'.2, poles_zero hG0]
      calc S.card ≤ ({0, (G 0)⁻¹} : Finset F).card := card_le_card fun y hy => by
            have hy' := mem_filter.mp hy
            by_cases hy0 : y = 0
            · simp [hy0]
            · have := self_mem_poles (g := G y) hy0
              rw [hy'.2, hP0] at this
              simp [mem_singleton.mp this]
        _ ≤ 2 := card_le_two
    · calc S.card ≤ P0.card := card_le_card fun y hy => by
            have hy' := mem_filter.mp hy
            have hyne : y ≠ 0 := by rintro rfl; exact h0 hy
            rw [← hy'.2]; exact self_mem_poles hyne
        _ ≤ 2 := by rw [← hy0'.2]; exact card_poles_le _ _
  · rw [not_nonempty_iff_eq_empty.mp hemp]; simp

/-- The inner product of two incidence signs is at most `Q`. -/
theorem sum_rsign_mul_le (x g y h : F) :
    ∑ z : F, ((rsign x g z * rsign y h z : ℤ) : ℝ) ≤ (Fintype.card F : ℝ) := by
  calc ∑ z : F, ((rsign x g z * rsign y h z : ℤ) : ℝ) ≤ ∑ _z : F, (1 : ℝ) :=
        sum_le_sum fun z _ => rsign_mul_le _ _ _ _ _
    _ = Fintype.card F := by simp

/-- **The simultaneous count.** For an APN map with `d ≥ 1` changed inputs, and any lower
bound `L` on `|𝒯(x, G x)|` over changed inputs, `2L ≤ d + √(2Q + (6√Q + 20) d)`. -/
theorem main_inequality (hcard : Fintype.card F = 2 ^ n) (hn : Odd n) (hW : WeilBound F n)
    {G : F → F} (hG : IsAPN G) (L : ℕ) (hL : ∀ x ∈ changed G, L ≤ (T x (G x)).card)
    (hd : 0 < (changed G).card) :
    2 * (L : ℝ) ≤ (changed G).card + Real.sqrt (2 * Fintype.card F +
      (6 * Real.sqrt (Fintype.card F) + 20) * (changed G).card) := by
  set D := changed G with hD
  set d := D.card with hdd
  set Q : ℝ := (Fintype.card F : ℝ) with hQ
  set C : ℝ := 6 * Real.sqrt (Fintype.card F) + 20 with hC
  have hC0 : 0 ≤ C := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  let r : F → F → ℝ := fun x z => (rsign x (G x) z : ℝ)
  let S : F → ℝ := fun z => ∑ x ∈ D, r x z
  -- the second moment
  have hsq : ∑ z, S z ^ 2 = ∑ x ∈ D, ∑ y ∈ D, ∑ z, ((rsign x (G x) z * rsign y (G y) z : ℤ) : ℝ) := by
    simp only [S, sq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    refine sum_congr rfl fun z _ => ?_
    push_cast; rfl
  have hrow : ∀ x ∈ D, ∑ y ∈ D, ∑ z, ((rsign x (G x) z * rsign y (G y) z : ℤ) : ℝ) ≤
      2 * Q + d * C := by
    intro x hx
    rw [← sum_filter_add_sum_filter_not D (fun y => poles y (G y) = poles x (G x))]
    have hA : ∑ y ∈ D.filter (fun y => poles y (G y) = poles x (G x)),
        ∑ z, ((rsign x (G x) z * rsign y (G y) z : ℤ) : ℝ) ≤ 2 * Q := by
      calc _ ≤ ∑ _y ∈ D.filter (fun y => poles y (G y) = poles x (G x)), Q :=
            sum_le_sum fun y _ => sum_rsign_mul_le _ _ _ _
        _ = (D.filter (fun y => poles y (G y) = poles x (G x))).card * Q := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ 2 * Q := by
            have := card_same_poles_le (G := G) (poles x (G x))
            have : ((D.filter (fun y => poles y (G y) = poles x (G x))).card : ℝ) ≤ 2 := by
              exact_mod_cast this
            nlinarith
    have hB : ∑ y ∈ D.filter (fun y => ¬ poles y (G y) = poles x (G x)),
        ∑ z, ((rsign x (G x) z * rsign y (G y) z : ℤ) : ℝ) ≤ d * C := by
      calc _ ≤ ∑ _y ∈ D.filter (fun y => ¬ poles y (G y) = poles x (G x)), (C - 1) := by
            refine sum_le_sum fun y hy => ?_
            have hy' := mem_filter.mp hy
            have := correlation_bound hcard hn hW (mem_changed.mp hx) (mem_changed.mp hy'.1)
              (Ne.symm hy'.2)
            rw [hC]; linarith
        _ ≤ ∑ _y ∈ D, C := by
            rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
            have : ((D.filter (fun y => ¬ poles y (G y) = poles x (G x))).card : ℝ) ≤ d := by
              exact_mod_cast card_filter_le _ _
            nlinarith
        _ = d * C := by rw [sum_const, nsmul_eq_mul]
    linarith
  have hsq_le : ∑ z, S z ^ 2 ≤ d * (2 * Q + d * C) := by
    rw [hsq]
    calc _ ≤ ∑ _x ∈ D, (2 * Q + d * C) := sum_le_sum hrow
      _ = d * (2 * Q + d * C) := by rw [sum_const, nsmul_eq_mul]
  -- the first moment over `D`
  have hrowsum : ∀ x ∈ D, 2 * (L : ℝ) - d ≤ ∑ z ∈ D, r x z := by
    intro x hx
    have e : ∑ z ∈ D, r x z = 2 * ((D ∩ E x (G x)).card : ℝ) - d := by
      simp only [r, rsign]
      push_cast
      rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, filter_mem_eq_inter]
      have := card_filter_add_card_filter_not (s := D) (fun z => z ∈ E x (G x))
      rw [filter_mem_eq_inter] at this
      have : ((D.filter (fun z => z ∉ E x (G x))).card : ℝ) =
          d - ((D ∩ E x (G x)).card : ℝ) := by
        rw [hdd, ← this]; push_cast; ring
      rw [this]; ring
    rw [e]
    have h1 := card_T_le_inter hcard hn hG hx
    have h2 := hL x hx
    have : (L : ℝ) ≤ ((D ∩ E x (G x)).card : ℝ) := by exact_mod_cast h2.trans h1
    linarith
  have hfirst : d * (2 * (L : ℝ) - d) ≤ ∑ z ∈ D, S z := by
    have : ∑ z ∈ D, S z = ∑ x ∈ D, ∑ z ∈ D, r x z := by
      simp only [S]; rw [sum_comm]
    rw [this]
    calc d * (2 * (L : ℝ) - d) = ∑ _x ∈ D, (2 * (L : ℝ) - d) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum hrowsum
  -- Cauchy–Schwarz
  have hcs : (∑ z ∈ D, S z) ^ 2 ≤ d * ∑ z, S z ^ 2 := by
    have h := sum_mul_sq_le_sq_mul_sq D (fun _ => (1 : ℝ)) S
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
    refine h.trans ?_
    have : ∑ z ∈ D, S z ^ 2 ≤ ∑ z, S z ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ D) fun z _ _ => sq_nonneg _
    have hd0 : (0 : ℝ) ≤ d := by positivity
    exact mul_le_mul_of_nonneg_left this hd0
  -- conclusion
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  by_cases hneg : 2 * (L : ℝ) - d ≤ 0
  · have := Real.sqrt_nonneg (2 * Q + C * d)
    linarith
  push Not at hneg
  have hkey : (2 * (L : ℝ) - d) ^ 2 ≤ 2 * Q + C * d := by
    have h1 : (d * (2 * (L : ℝ) - d)) ^ 2 ≤ (∑ z ∈ D, S z) ^ 2 := by
      have : 0 ≤ d * (2 * (L : ℝ) - d) := by positivity
      exact pow_le_pow_left₀ this hfirst 2
    have h2 : (d * (2 * (L : ℝ) - d)) ^ 2 ≤ d * (d * (2 * Q + d * C)) :=
      h1.trans (hcs.trans (mul_le_mul_of_nonneg_left hsq_le hdpos.le))
    have h3 : d ^ 2 * (2 * (L : ℝ) - d) ^ 2 ≤ d ^ 2 * (2 * Q + C * d) := by nlinarith
    exact le_of_mul_le_mul_left h3 (by positivity)
  have := Real.le_sqrt_of_sq_le hkey
  linarith

end APNInverseDistance
