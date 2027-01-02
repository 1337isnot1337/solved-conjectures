import Conjectures.RelayInitialSlope.Main
import Mathlib.Analysis.Convex.Deriv

/-!
# Time sharing

Codes are concatenated, so the capacity is a concave function of the pipe rate. Its right derivative at
zero therefore exists. It is at most one, and less than one when the unit-slope test fails.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}

/-- The success probability of a code for a primitive channel, message by message. -/
lemma success_prim {n M ℓ : ℕ} (c : RelayCode X Unit Y Z n M ℓ) :
    c.success (prim W V) = ∑ m, ∑ y, ∑ z,
      if c.dec y (c.index z) = m then
        (M : ℝ)⁻¹ * ((∏ i, W (c.enc m i) (y i)) * ∏ i, V (c.enc m i) (z i)) else 0 := by
  unfold RelayCode.success RelayCode.joint RelayCode.Ok prim
  simp only [Fintype.sum_prod_type, prod_mul_distrib]

/-- Use one code after the other. -/
lemma exists_concat {n₁ n₂ M₁ M₂ ℓ₁ ℓ₂ : ℕ} (c₁ : RelayCode X Unit Y Z n₁ M₁ ℓ₁)
    (c₂ : RelayCode X Unit Y Z n₂ M₂ ℓ₂) :
    ∃ c : RelayCode X Unit Y Z (n₁ + n₂) (M₁ * M₂) (ℓ₁ * ℓ₂),
      c.success (prim W V) = c₁.success (prim W V) * c₂.success (prim W V) := by
  refine ⟨⟨fun m => Fin.append (c₁.enc (finProdFinEquiv.symm m).1) (c₂.enc (finProdFinEquiv.symm m).2),
    fun _ _ => (),
    fun z => finProdFinEquiv (c₁.index fun i => z (Fin.castAdd n₂ i), c₂.index fun i => z (Fin.natAdd n₁ i)),
    fun y j => finProdFinEquiv (c₁.dec (fun i => y (Fin.castAdd n₂ i)) (finProdFinEquiv.symm j).1,
      c₂.dec (fun i => y (Fin.natAdd n₁ i)) (finProdFinEquiv.symm j).2)⟩, ?_⟩
  rw [success_prim, success_prim, success_prim, ← finProdFinEquiv.sum_comp]
  simp only [← (Fin.appendEquiv n₁ n₂).sum_comp]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Equiv.symm_apply_apply, Fin.append_left,
    Fin.append_right, Fin.prod_univ_add, EmbeddingLike.apply_eq_iff_eq, Nat.cast_mul, mul_inv]
  rw [← split_sum]
  refine sum_congr rfl fun m _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases h1 : c₁.dec y.1 (c₁.index z.1) = m.1
  · by_cases h2 : c₂.dec y.2 (c₂.index z.2) = m.2
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (Prod.ext h1 h2)]; ring
    · rw [ite_eq_right h2, mul_zero, ite_eq_right fun h => h2 (Prod.ext_iff.1 h).2]
  · rw [ite_eq_right h1, zero_mul, ite_eq_right fun h => h1 (Prod.ext_iff.1 h).1]

/-- A code with one message. -/
lemma exists_idle [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) (k : ℕ) :
    ∃ c : RelayCode X Unit Y Z k 1 1, c.success (prim W V) = 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hY := nonempty_of_isLaw (hW x₀)
  have hZ := nonempty_of_isLaw (hV x₀)
  refine ⟨⟨fun _ _ => x₀, fun _ _ => (), fun _ => 0, fun _ _ => 0⟩, ?_⟩
  rw [← (RelayCode.joint_isLaw (prim_isRelayChannel hW hV) _ Nat.one_pos).sum_one]
  exact sum_congr rfl fun ω _ => ite_eq_left (Subsingleton.elim _ _)

lemma floor_rate {x m : ℝ} (h1 : m ≤ x) (h2 : x < m + 1) (r : ℝ) : x * r - |r| ≤ m * r := by
  have h3 : (x - m) * r ≤ |r| := (le_abs_self _).trans (by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    exact mul_le_of_le_one_left (abs_nonneg r) (by linarith))
  linarith

/-- **Time sharing.** -/
theorem Achievable.share [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {R₁ R₂ r₁ r₂ a b r : ℝ}
    (h₁ : Achievable W V R₁ r₁) (h₂ : Achievable W V R₂ r₂) (hR₁ : 0 ≤ R₁) (hR₂ : 0 ≤ R₂)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (hr : r < a * r₁ + b * r₂) :
    Achievable W V (a * R₁ + b * R₂) r := by
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := h₁ (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := h₂ (ε / 2) (by positivity)
  set g := a * r₁ + b * r₂ - r
  have hg : 0 < g := sub_pos.2 hr
  have hev : ∀ᶠ n : ℕ in atTop, (N₁ + 1 : ℝ) ≤ a * n ∧ (N₂ + 1 : ℝ) ≤ b * n ∧ |r₁| + |r₂| ≤ g * n := by
    have t := tendsto_natCast_atTop_atTop (R := ℝ)
    exact ((t.const_mul_atTop ha).eventually_ge_atTop _).and
      (((t.const_mul_atTop hb).eventually_ge_atTop _).and ((t.const_mul_atTop hg).eventually_ge_atTop _))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN n hn
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have f1 := Nat.floor_le (mul_nonneg ha.le n0)
  have f2 := Nat.floor_le (mul_nonneg hb.le n0)
  have g1 := Nat.lt_floor_add_one (a * n)
  have g2 := Nat.lt_floor_add_one (b * n)
  set n₁ := ⌊a * n⌋₊
  set n₂ := ⌊b * n⌋₊
  have l1 : N₁ ≤ n₁ := by
    have : (N₁ : ℝ) < n₁ := by linarith
    exact_mod_cast this.le
  have l2 : N₂ ≤ n₂ := by
    have : (N₂ : ℝ) < n₂ := by linarith
    exact_mod_cast this.le
  have l3 : n₁ + n₂ ≤ n := by
    have : (n₁ : ℝ) + n₂ ≤ n := by
      have : (a + b) * n = n := by rw [hab, one_mul]
      linarith
    exact_mod_cast this
  obtain ⟨M₁, ℓ₁, c₁, m1, p1, s1⟩ := hN₁ n₁ l1
  obtain ⟨M₂, ℓ₂, c₂, m2, p2, s2⟩ := hN₂ n₂ l2
  obtain ⟨c₀, s0⟩ := exists_idle (X := X) hW hV (n - (n₁ + n₂))
  obtain ⟨c, hc⟩ := exists_concat (W := W) (V := V) c₁ c₂
  obtain ⟨c', hc'⟩ := exists_concat (W := W) (V := V) c c₀
  have hlen : n₁ + n₂ + (n - (n₁ + n₂)) = n := by omega
  replace hc' := hc'.trans (by rw [s0, mul_one, hc])
  have two : (1 : ℝ) ≤ 2 := one_le_two
  have hM : (2 : ℝ) ^ (n * r) ≤ (M₁ * M₂ * 1 : ℕ) := by
    push_cast
    rw [mul_one]
    refine le_trans ?_ (mul_le_mul m1 m2 (by positivity) (by positivity))
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le two ?_
    have q1 := floor_rate f1 g1 r₁
    have q2 := floor_rate f2 g2 r₂
    have q3 : g * n = a * n * r₁ + b * n * r₂ - n * r := by simp only [g]; ring
    linarith
  have hℓ : ((ℓ₁ * ℓ₂ * 1 : ℕ) : ℝ) ≤ 2 ^ (n * (a * R₁ + b * R₂)) := by
    push_cast
    rw [mul_one]
    refine (mul_le_mul p1 p2 (by positivity) (by positivity)).trans ?_
    rw [← Real.rpow_add two_pos]
    refine Real.rpow_le_rpow_of_exponent_le two ?_
    have b1 := mul_le_mul_of_nonneg_right f1 hR₁
    have b2 := mul_le_mul_of_nonneg_right f2 hR₂
    linarith
  have hs : 1 - ε ≤ c₁.success (prim W V) * c₂.success (prim W V) := by
    have hK := prim_isRelayChannel hW hV
    obtain ⟨x₀⟩ := ‹Nonempty X›
    have hY := nonempty_of_isLaw (hW x₀)
    have hZ := nonempty_of_isLaw (hV x₀)
    have pos : ∀ {n r : ℝ} {M : ℕ}, (2 : ℝ) ^ (n * r) ≤ M → 0 < M := fun h => by
      exact_mod_cast (Real.rpow_pos_of_pos two_pos _).trans_le h
    have b1 := c₁.success_le_one hK (pos m1)
    have b2 := c₂.success_le_one hK (pos m2)
    have b3 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b2)
    linarith
  rw [← hc'] at hs
  clear_value n₁ n₂
  generalize n - (n₁ + n₂) = k at c₀ c' hc' hlen hs
  subst hlen
  exact ⟨_, _, c', hM, hℓ, hs⟩

/-- **The capacity is concave in the pipe rate.** -/
theorem capacity_concaveOn [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) :
    ConcaveOn ℝ (Set.Ici 0) (capacity W V) := by
  refine concaveOn_iff_forall_pos.2 ⟨convex_Ici 0, fun R₁ h₁ R₂ h₂ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  have ne : ∀ R : ℝ, 0 ≤ R → {r | Achievable W V R r}.Nonempty := fun R hR =>
    ⟨0, achievable_zero hW hV hR⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨r₁, a₁, l₁⟩ := exists_lt_of_lt_csSup (ne R₁ h₁) (sub_lt_self (capacity W V R₁) hε)
  obtain ⟨r₂, a₂, l₂⟩ := exists_lt_of_lt_csSup (ne R₂ h₂) (sub_lt_self (capacity W V R₂) hε)
  have := (a₁.share hW hV a₂ h₁ h₂ ha hb hab (r := a * (capacity W V R₁ - ε) + b * (capacity W V R₂ - ε))
    (by nlinarith [mul_lt_mul_of_pos_left l₁ ha, mul_lt_mul_of_pos_left l₂ hb])).le_capacity hW hV
  have e : a * (capacity W V R₁ - ε) + b * (capacity W V R₂ - ε) =
    a * capacity W V R₁ + b * capacity W V R₂ - ε := by linear_combination (-ε) * hab
  linarith

/-- The right derivative of the capacity at zero exists, and is the supremum of the slopes of the chords
from zero. -/
theorem exists_initial_slope [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) :
    HasDerivWithinAt (capacity W V) (sSup (slope (capacity W V) 0 '' Set.Ioi 0)) (Set.Ici 0) 0 := by
  obtain ⟨P, hP⟩ := exists_capacityAchieving W
  have hc := capacity_concaveOn hW hV
  have hb : BddAbove (slope (capacity W V) 0 '' Set.Ioi 0) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨R, hR, rfl⟩
    have hR' : 0 < R := hR
    rw [slope_def_field, capacity_zero hW hV hP, sub_zero, div_le_one hR']
    linarith [capacity_le_add hW hV hP hR'.le]
  have ha : AntitoneOn (slope (capacity W V) 0) (Set.Ioi 0) :=
    (hc.slope_anti (Set.mem_Ici.2 le_rfl)).mono fun R hR => ⟨(Set.mem_Ioi.1 hR).le, (Set.mem_Ioi.1 hR).ne'⟩
  rw [hasDerivWithinAt_iff_tendsto_slope, show Set.Ici (0 : ℝ) \ {0} = Set.Ioi 0 from Set.Ici_sdiff_left]
  exact ha.tendsto_nhdsGT hb

/-- **The initial slope lies in `[0, 1]`, and it is less than one when the test fails.** -/
theorem initial_slope_lt_one [Nonempty X] {Ps : X → ℝ} (hW : IsChannel W) (hV : IsChannel V)
    (hd : Degraded W V) (hPs : CapacityAchieving W Ps) (h : ¬ UnitSlopeTest W V Ps) :
    ∃ m, 0 ≤ m ∧ m < 1 ∧ HasDerivWithinAt (capacity W V) m (Set.Ici 0) 0 := by
  have hm := exists_initial_slope hW hV
  obtain ⟨s, -, s1, hs, -⟩ := strict_converse hW hV hd hPs fun h' =>
    h ((unit_slope_iff hW hV hd hPs).1 h')
  refine ⟨_, ?_, (slope_le_of_capacity_le hW hV hPs hs hm).trans_lt s1, hm⟩
  refine Real.sSup_nonneg ?_
  rintro _ ⟨R, hR, rfl⟩
  have hR' : 0 < R := hR
  rw [slope_def_field, sub_zero]
  refine div_nonneg (sub_nonneg.2 ?_) hR'.le
  exact csSup_le ⟨0, achievable_zero hW hV le_rfl⟩ fun r hr =>
    (hr.mono hR'.le le_rfl).le_capacity hW hV

end RelayInitialSlope
