import Conjectures.ZanelloLevelInterval.Connect
import Conjectures.ZanelloLevelInterval.Failure

/-!
# The interval property in socle degrees at most three

Socle degrees one and two are settled by explicit lists of the level vectors over every field. In
socle degree three each entry varies in an interval over every infinite field in which `2 ≠ 0`, in
particular in characteristic zero.
-/

namespace ZanelloLevelInterval

open MvPolynomial Module

variable {K : Type*} [Field K]

/-- The first value is one, there are no values above the socle degree, and the type is positive. -/
theorem IsLevelHilbert.bounds {e : ℕ} {h : ℕ → ℕ} (hh : IsLevelHilbert K e h) :
    h 0 = 1 ∧ (∀ j, e < j → h j = 0) ∧ 0 < h e := by
  obtain ⟨n, W, hW⟩ := isLevelHilbert_iff.1 hh
  refine ⟨?_, hW.eq_zero, ?_⟩
  · rw [← hW.finrank_eq e 0 rfl]
    exact finrank_der_top hW.le_form hW.ne_bot
  · have hfin := finite_of_le_form hW.le_form
    rw [← hW.finrank_eq 0 e (zero_add e), der_zero]
    exact Nat.pos_of_ne_zero fun h => hW.ne_bot (Submodule.finrank_eq_zero.1 h)

theorem monomial_space_le {r j : ℕ} :
    Submodule.span K (lc K '' (monos (Fin r) j : Set (Fin r →₀ ℕ))) ≤ Form (Fin r) K j := by
  rw [Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  exact lc_mem_form (mem_monos.1 hm)

/-- **Socle degree one.** The level Hilbert functions are `(1, t)` with `t ≥ 1`. -/
theorem isLevelHilbert_one_iff {h : ℕ → ℕ} :
    IsLevelHilbert K 1 h ↔ h 0 = 1 ∧ 0 < h 1 ∧ ∀ j, 1 < j → h j = 0 := by
  refine ⟨fun hh => ⟨hh.bounds.1, hh.bounds.2.2, hh.bounds.2.1⟩, fun ⟨h0, h1, h2⟩ => ?_⟩
  have hd := finrank_span_lc_finset (K := K) (monos (Fin (h 1)) 1)
  rw [card_monos_fin, Nat.multichoose_one_right] at hd
  have hb : Submodule.span K (lc K '' (monos (Fin (h 1)) 1 : Set (Fin (h 1) →₀ ℕ))) ≠ ⊥ := by
    intro h3
    rw [h3, finrank_bot] at hd
    omega
  refine isLevelHilbert_iff.2 ⟨h 1, _, monomial_space_le, hb, fun m j hj => ?_, h2⟩
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (m = 0 ∧ j = 1) ∨ (m = 1 ∧ j = 0) := by omega
  · rw [der_zero, hd]
  · rw [finrank_der_top monomial_space_le hb, h0]

/-- **Socle degree two.** The level Hilbert functions are `(1, r, t)` with `t` from one to the
number of quadratic monomials in `r` variables. -/
theorem isLevelHilbert_two_iff {h : ℕ → ℕ} :
    IsLevelHilbert K 2 h ↔ h 0 = 1 ∧ 0 < h 2 ∧ h 2 ≤ Nat.multichoose (h 1) 2 ∧
      ∀ j, 2 < j → h j = 0 := by
  constructor
  · intro hh
    refine ⟨hh.bounds.1, hh.bounds.2.2, ?_, hh.bounds.2.1⟩
    obtain ⟨n, W, hW⟩ := isLevelHilbert_iff.1 hh
    have h1 := finrank_der_add_ann hW.le_form (rfl : 1 + 1 = 2)
    rw [hW.finrank_eq 1 1 rfl, add_comm] at h1
    have h2 := finrank_le_multichoose inf_le_left h1 (fun F hF l hl => hl.2 F hF) hW.le_form
    rwa [← der_zero W, hW.finrank_eq 0 2 rfl] at h2
  · rintro ⟨h0, h1, h2, h3⟩
    classical
    have hd := finrank_span_lc_finset (K := K) (monos (Fin (h 1)) 2)
    rw [card_monos_fin] at hd
    let B := Submodule.span K (lc K '' (monos (Fin (h 1)) 2 : Set (Fin (h 1) →₀ ℕ)))
    have hfinB : FiniteDimensional K B := finite_of_le_form monomial_space_le
    let F : Fun (Fin (h 1)) K := ∑ i, lc K (Finsupp.single i 2)
    have hF : K ∙ F ≤ B := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.sum_mem _ fun i _ => Submodule.subset_span
        ⟨_, mem_monos.2 (Finsupp.degree_single _ _), rfl⟩
    obtain ⟨W, hFW, hWB, hW⟩ := exists_between hF (n := h 2)
      ((finrank_le_of_le_span {F} (by rw [Finset.coe_singleton])).trans h1) (h2.trans hd.ge)
    have hle : W ≤ Form (Fin (h 1)) K 2 := hWB.trans monomial_space_le
    have hb : W ≠ ⊥ := by
      rintro rfl
      rw [finrank_bot] at hW
      omega
    have hrad : Pol (Fin (h 1)) K 1 ⊓ (ann W).restrictScalars K = ⊥ := by
      refine (Submodule.eq_bot_iff _).2 fun l hl => linear_eq_zero hl.1 fun x => ?_
      have h4 := LinearMap.congr_fun (hl.2 F (hFW (Submodule.mem_span_singleton_self F)))
        (monomial (Finsupp.single x 1) 1)
      rw [con_apply, LinearMap.sum_apply, Finset.sum_eq_single x] at h4
      · rw [lc_apply, show Finsupp.single x 2 = Finsupp.single x 1 + Finsupp.single x 1 by
          rw [← Finsupp.single_add], coeff_mul_monomial, mul_one] at h4
        exact h4
      · intro y _ hy
        rw [lc_apply, coeff_mul_monomial', ite_eq_right]
        rw [Finsupp.single_le_iff, Finsupp.single_eq_of_ne (Ne.symm hy)]
        omega
      · exact fun h => absurd (Finset.mem_univ x) h
    refine isLevelHilbert_iff.2 ⟨h 1, W, hle, hb, fun m j hj => ?_, h3⟩
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      (m = 0 ∧ j = 2) ∨ (m = 1 ∧ j = 1) ∨ (m = 2 ∧ j = 0) := by omega
    · rw [der_zero, hW]
    · have h4 := finrank_der_add_ann hle (rfl : 1 + 1 = 2)
      rwa [hrad, finrank_bot, finrank_pol, Fintype.card_fin, Nat.multichoose_one_right] at h4
    · rw [finrank_der_top hle hb, h0]

theorem isLevelHilbert_three_iff {h : ℕ → ℕ} :
    IsLevelHilbert K 3 h ↔ h 0 = 1 ∧ Att K (h 1) (h 2) (h 3) ∧ ∀ j, 3 < j → h j = 0 := by
  have key : h 0 = 1 → (∀ j, 3 < j → h j = 0) →
      (IsLevelHilbert K 3 h ↔ IsLevelVector K [1, h 1, h 2, h 3]) := by
    intro h0 h1
    have : h = fun j => [1, h 1, h 2, h 3].getD j 0 := by
      funext j
      rcases Nat.lt_or_ge 3 j with hj | hj
      · rw [h1 j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (show 4 ≤ j by omega)]
        rfl
      · interval_cases j
        exacts [h0, rfl, rfl, rfl]
    change _ ↔ IsLevelHilbert K 3 fun j => [1, h 1, h 2, h 3].getD j 0
    rw [← this]
  constructor
  · intro hh
    exact ⟨hh.bounds.1, level_iff_full.1 ((key hh.bounds.1 hh.bounds.2.1).1 hh), hh.bounds.2.1⟩
  · rintro ⟨h0, h1, h2⟩
    exact (key h0 h2).2 (level_iff_full.2 h1)

theorem intervalProperty_zero : IntervalProperty K 0 := by
  intro h h' i hh hh' _ m h1 h2
  have : m = h i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have := hh.bounds.1; have := hh'.bounds.1; omega
    · have := hh.bounds.2.1 i hi; have := hh'.bounds.2.1 i hi; omega
  rwa [this, Function.update_eq_self]

theorem intervalProperty_one : IntervalProperty K 1 := by
  intro h h' i hh hh' _ m h1 h2
  have h3 := isLevelHilbert_one_iff.1 hh
  have h4 := isLevelHilbert_one_iff.1 hh'
  by_cases hi : i = 1
  · subst hi
    refine isLevelHilbert_one_iff.2 ⟨?_, ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega), h3.1]
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne (by omega), h3.2.2 j hj]
  · have : m = h i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · omega
      · have := h3.2.2 i (by omega); have := h4.2.2 i (by omega); omega
    rwa [this, Function.update_eq_self]

theorem intervalProperty_two : IntervalProperty K 2 := by
  intro h h' i hh hh' hne m h1 h2
  obtain ⟨a0, a1, a2, a3⟩ := isLevelHilbert_two_iff.1 hh
  obtain ⟨b0, b1, b2, b3⟩ := isLevelHilbert_two_iff.1 hh'
  by_cases hi : i = 1 ∨ i = 2
  · refine isLevelHilbert_two_iff.2 ⟨?_, ?_, ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega), a0]
    all_goals rcases hi with rfl | rfl
    · rw [Function.update_of_ne (by omega)]; exact a1
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne (by omega), Function.update_self]
      exact a2.trans (multichoose_mono h1 2)
    · rw [Function.update_self, Function.update_of_ne (by omega), hne 1 (by omega)]
      exact h2.trans b2
    · rw [Function.update_of_ne (by omega), a3 j hj]
    · rw [Function.update_of_ne (by omega), a3 j hj]
  · have : m = h i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · omega
      · have := a3 i (by omega); have := b3 i (by omega); omega
    rwa [this, Function.update_eq_self]

/-- **Cubics.** Any one of the entries of a level vector `(1, r, a, t)` varies in an interval. -/
theorem intervalProperty_three [Infinite K] (h2 : (2 : K) ≠ 0) : IntervalProperty K 3 := by
  intro h h' i hh hh' hne m h3 h4
  obtain ⟨a0, a1, a2⟩ := isLevelHilbert_three_iff.1 hh
  obtain ⟨b0, b1, b2⟩ := isLevelHilbert_three_iff.1 hh'
  by_cases hi : i = 1 ∨ i = 2 ∨ i = 3
  · refine isLevelHilbert_three_iff.2 ⟨?_, ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (by omega), a0]
    · rcases hi with rfl | rfl | rfl
      · rw [← hne 2 (by omega), ← hne 3 (by omega)] at b1
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact interval_variables h2 a1 b1 h3 h4
      · rw [← hne 1 (by omega), ← hne 3 (by omega)] at b1
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact interval_middle a1 b1 h3 h4
      · rw [← hne 1 (by omega), ← hne 2 (by omega)] at b1
        rw [Function.update_self, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
        exact interval_type h2 a1 b1 h3 h4
    · rw [Function.update_of_ne (by omega), a2 j hj]
  · have : m = h i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi'
      · omega
      · have := a2 i (by omega); have := b2 i (by omega); omega
    rwa [this, Function.update_eq_self]

/-- **The first socle degree of failure.** Over an infinite field with `2 ≠ 0` the interval
property holds in socle degree `e` exactly when `e ≤ 3`. -/
theorem intervalProperty_iff_of_two_ne_zero [Infinite K] (h2 : (2 : K) ≠ 0) (e : ℕ) :
    IntervalProperty K e ↔ e ≤ 3 := by
  constructor
  · intro h
    by_contra h0
    exact not_intervalProperty K (by omega) h
  · intro h
    interval_cases e
    exacts [intervalProperty_zero, intervalProperty_one, intervalProperty_two,
      intervalProperty_three h2]

/-- **Characteristic zero.** -/
theorem intervalProperty_iff [CharZero K] (e : ℕ) : IntervalProperty K e ↔ e ≤ 3 :=
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  intervalProperty_iff_of_two_ne_zero two_ne_zero e

end ZanelloLevelInterval
