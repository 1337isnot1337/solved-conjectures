import Conjectures.QuadraticTriplicateRadicalTest.Ext

/-!
# The pair test

Formula (1) of `results/quadratic-triplicate-functions/RADICALS.md`: for nonzero `x, y` with
`B(x, u) = F(x)` and `B(y, u') = F(y)`, the pair `(x, y)` fails exactly when
`B(u, y) + B(x, u')` lies outside `{0, B(x, y)}`. Pairs with a zero entry never fail.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

/-- The radical conditions `B_a x = B_c y` and `B_b y = B_c x`. -/
lemma mem_radg_iff (a b c : W →+ ZMod 2) (x y : V) :
    (x, y) ∈ radg (Hq F a b c) ↔
      (∀ v, a (polar F x v) = c (polar F y v)) ∧ (∀ v, b (polar F y v) = c (polar F x v)) := by
  simp only [radg, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun v => ?_, fun v => ?_⟩
    · have := h (v, 0)
      rw [hF.polar_Hq] at this
      simp only [hF.polar_zero_right, map_zero, add_zero, zero_add, polar_comm F v y] at this
      exact eq_iff_add_eq_zero.2 this
    · have := h (0, v)
      rw [hF.polar_Hq] at this
      simp only [hF.polar_zero_right, hF.polar_zero_left, map_zero, add_zero, zero_add] at this
      exact eq_iff_add_eq_zero.2 this
  · rintro ⟨h1, h2⟩ ⟨v, w⟩
    rw [hF.polar_Hq]
    simp only
    rw [map_add, h1, h2, polar_comm F v y]
    c2

/-- The value of the quadratic at a pair in its radical. -/
lemma Hq_of_mem {a b c : W →+ ZMod 2} {x y u u' : V} (hr : (x, y) ∈ radg (Hq F a b c))
    (hu : polar F x u = F x) (hu' : polar F y u' = F y) :
    Hq F a b c (x, y) = c (polar F u y + polar F x u' + polar F x y) := by
  obtain ⟨h1, h2⟩ := (mem_radg_iff hF a b c x y).1 hr
  simp only [Hq]
  rw [← hu, ← hu', h1, h2, map_add, map_add, polar_comm F y u]

/-- Formula (1): the pair test. -/
theorem fail_iff {x y u u' : V} (hx : x ≠ 0) (hy : y ≠ 0) (hu : polar F x u = F x)
    (hu' : polar F y u' = F y) :
    Fail F x y ↔ (polar F u y + polar F x u' ≠ 0 ∧
      polar F u y + polar F x u' ≠ polar F x y) := by
  constructor
  · rintro ⟨a, b, c, hr, hne⟩
    rw [Hq_of_mem hF hr hu hu'] at hne
    have hc : c (polar F x y) = 0 := by
      have := ((mem_radg_iff hF a b c x y).1 hr).1 x
      rw [hF.polar_self, map_zero, polar_comm] at this
      exact this.symm
    have hD : c (polar F u y + polar F x u') = 1 := by
      rw [map_add, hc, add_zero] at hne
      exact zmod2_ne_zero hne
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, map_zero] at hD; exact zero_ne_one hD
    · rw [h, hc] at hD; exact zero_ne_one hD
  · rintro ⟨h0, h1⟩
    obtain ⟨c, hc1, hc2⟩ := exists_sep h0 h1
    obtain ⟨a, ha⟩ := exists_comp_eq (hF.B x) (c.comp (hF.B y)) (by
      intro d hd
      simp only [Triplicate.B_apply] at hd
      rcases hF.apn hx hd with rfl | rfl
      · simp [hF.polar_zero_right]
      · simp only [AddMonoidHom.comp_apply, Triplicate.B_apply]; rw [polar_comm]; exact hc1)
    obtain ⟨b, hb⟩ := exists_comp_eq (hF.B y) (c.comp (hF.B x)) (by
      intro d hd
      simp only [Triplicate.B_apply] at hd
      rcases hF.apn hy hd with rfl | rfl
      · simp [hF.polar_zero_right]
      · simp only [AddMonoidHom.comp_apply, Triplicate.B_apply]; exact hc1)
    have hr : (x, y) ∈ radg (Hq F a b c) := (mem_radg_iff hF a b c x y).2
      ⟨fun v => by simpa using ha v, fun v => by simpa using hb v⟩
    refine ⟨a, b, c, hr, ?_⟩
    rw [Hq_of_mem hF hr hu hu', map_add, hc1, hc2]
    decide

lemma not_fail_zero_right (x : V) : ¬ Fail F x 0 := by
  rintro ⟨a, b, c, hr, hne⟩
  obtain ⟨h1, h2⟩ := (mem_radg_iff hF a b c x 0).1 hr
  apply hne
  simp only [Hq, hF.F_zero, hF.polar_zero_right, map_zero, add_zero]
  by_cases hx : x = 0
  · rw [hx, hF.F_zero, map_zero]
  · obtain ⟨u, hu⟩ := hF.exists_u hx
    rw [← hu, h1 u, hF.polar_zero_left, map_zero]

lemma not_fail_zero_left (y : V) : ¬ Fail F 0 y := by
  rintro ⟨a, b, c, hr, hne⟩
  obtain ⟨h1, h2⟩ := (mem_radg_iff hF a b c 0 y).1 hr
  apply hne
  simp only [Hq, hF.F_zero, hF.polar_zero_left, map_zero, add_zero, zero_add]
  by_cases hy : y = 0
  · rw [hy, hF.F_zero, map_zero]
  · obtain ⟨u, hu⟩ := hF.exists_u hy
    rw [← hu, h2 u, hF.polar_zero_left, map_zero]

lemma card_le_Ex {x : V} {s : Finset V} (h : ∀ y ∈ s, Fail F x y) : s.card ≤ Ex F x := by
  unfold Ex
  exact card_le_card fun y hy => by simp only [mem_filter, mem_univ, true_and]; exact h y hy

end RadTest

end QuadraticTriplicateRadicalTest
