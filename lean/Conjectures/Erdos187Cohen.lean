import Conjectures.Erdos187Cohen.Finite
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Basic.Real.ENatENNReal
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Cohen's logarithmic question on monochromatic progressions (Erdős problem 187)

One two-coloring of the integers has only monochromatic progressions of length
`O(log d / log log d)` for each large common difference `d`. In particular no positive multiple of
`log d` is guaranteed for infinitely many differences.
-/

namespace Erdos187Cohen

open Filter

/-- The `k` terms `a, a + d, …, a + (k - 1) d` have the same color. -/
def IsMonoAP (c : ℤ → Bool) (a : ℤ) (d k : ℕ) : Prop :=
  ∀ s < k, ∀ t < k, c (a + (s : ℤ) * d) = c (a + (t : ℤ) * d)

/-- The supremum of the lengths of the monochromatic progressions with common difference `d`.
It takes values in `ℕ∞`, and it is `⊤` when the lengths are unbounded. -/
noncomputable def maxLength (c : ℤ → Bool) (d : ℕ) : ℕ∞ :=
  ⨆ (k : ℕ) (_ : ∃ a : ℤ, IsMonoAP c a d k), (k : ℕ∞)

/-- Compactness: the colorings of finite intervals give a coloring of all integers. -/
theorem infinite_col : ∃ C : ℤ → ZMod 2, ∀ i, 1000 ≤ i →
    ∀ a d : ℤ, ((2 ^ al i : ℕ) : ℤ) ≤ d → d < ((2 ^ al (i + 1) : ℕ) : ℤ) → Tail i a d →
    ¬ ∃ c, ∀ t : ℕ, t < 2 ^ (40 * i) → C (a + (t : ℤ) * d) = c := by
  classical
  choose F hF using fun J : ℕ => finite_col J (Finset.Icc (-(J : ℤ)) J)
  let U := hyperfilter ℕ
  let C : ℤ → ZMod 2 := fun n => if ∀ᶠ J in U, F J n = 0 then 0 else 1
  have hC : ∀ n, ∀ᶠ J in U, F J n = C n := by
    intro n
    by_cases h : ∀ᶠ J in U, F J n = 0
    · simp only [C, h, ite_true]
    · simp only [C, h, ite_false]
      refine (Ultrafilter.eventually_not.2 h).mono fun J hJ => ?_
      have : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
      exact this _ hJ
  refine ⟨C, ?_⟩
  rintro i hi a d h1 h2 h3 ⟨c, hc⟩
  have e1 : ∀ᶠ J in U, ∀ t ∈ Finset.range (2 ^ (40 * i)),
      F J (a + (t : ℤ) * d) = C (a + (t : ℤ) * d) :=
    (eventually_all_finset _).2 fun t _ => hC _
  have e2 : ∀ N : ℕ, ∀ᶠ J in U, N ≤ J := fun N =>
    Nat.hyperfilter_le_atTop (eventually_ge_atTop N)
  have e3 : ∀ᶠ J in U, ∀ t ∈ Finset.range (2 ^ (40 * i)), (a + (t : ℤ) * d).natAbs ≤ J :=
    (eventually_all_finset _).2 fun t _ => e2 _
  obtain ⟨J, g1, g2, g3⟩ := (e1.and (e3.and (e2 i))).exists
  refine hF J i hi g3 a d h1 h2 h3 (fun t ht => ?_)
    ⟨c, fun t ht => (g1 t (Finset.mem_range.2 ht)).trans (hc t ht)⟩
  have := g2 t (Finset.mem_range.2 ht)
  rw [Finset.mem_Icc]
  omega

/-- One of the two halves of a progression does not cross the coarse grid. -/
theorem half_tail {i d : ℕ} (hi : 1000 ≤ i) (hd : d < 2 ^ al (i + 1)) (a : ℤ) :
    Tail i a d ∨ Tail i (a + ((2 ^ (40 * i) : ℕ) : ℤ) * d) d := by
  have hspan := span_lt hi hd
  have hU : (0 : ℤ) < ((2 ^ al (i + 2) : ℕ) : ℤ) := by exact_mod_cast Nat.two_pow_pos _
  unfold Tail
  generalize 2 ^ al (i + 2) = U at *
  generalize 2 ^ (40 * i) = k at *
  have hs : 2 * (k : ℤ) * d < U := by exact_mod_cast hspan
  have hd0 : (0 : ℤ) ≤ d := by positivity
  have hmono : ∀ s t : ℤ, s ≤ t → (a + s * d) / (U : ℤ) ≤ (a + t * d) / (U : ℤ) := by
    intro s t h
    exact Int.ediv_le_ediv hU (by nlinarith)
  have htop : (a + 2 * (k : ℤ) * d) / (U : ℤ) ≤ a / (U : ℤ) + 1 := by
    rw [show a / (U : ℤ) + 1 = (a + U) / U by
      rw [Int.add_ediv_of_dvd_right (dvd_refl (U : ℤ)), Int.ediv_self hU.ne']]
    exact Int.ediv_le_ediv hU (by linarith)
  have hbot : ∀ t : ℤ, 0 ≤ t → a / (U : ℤ) ≤ (a + t * d) / (U : ℤ) := by
    intro t ht
    have := hmono 0 t ht
    simpa only [zero_mul, add_zero] using this
  by_cases h : (a + (k : ℤ) * d) / (U : ℤ) = a / (U : ℤ)
  · left
    intro t ht
    have h1 := hmono t k (by omega)
    have h2 := hbot t (by positivity)
    omega
  · right
    intro t ht
    have h0 := hbot k (by positivity)
    have h1 := hmono k (k + t) (by omega)
    have h2 := hmono (k + t) (2 * k) (by omega)
    have e : a + (k : ℤ) * d + (t : ℤ) * d = a + ((k : ℤ) + t) * d := by ring
    rw [e]
    omega

theorem exists_band {d : ℕ} (hd : 2 ^ al 1000 ≤ d) :
    ∃ i, 1000 ≤ i ∧ 2 ^ al i ≤ d ∧ d < 2 ^ al (i + 1) := by
  classical
  have hex : ∃ n, d < 2 ^ al (1000 + n) := by
    refine ⟨d, lt_of_lt_of_le (Nat.lt_two_pow_self) (pow_mono ?_)⟩
    unfold al
    calc d ≤ (1000 + d) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, Nat.add_zero] at this
    exact absurd this (not_lt.2 hd)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨1000 + m, by omega, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  have := Nat.find_spec hex
  rw [hm] at this
  exact this

theorem growth_num {i d m : ℕ} (hi : 1000 ≤ i) (h1 : 2 ^ al i ≤ d) (h2 : d < 2 ^ al (i + 1))
    (hm : m ≤ 2 * 2 ^ (40 * i)) :
    (m : ℝ) ≤ 164 * 2 ^ 200 * Real.log d / Real.log (Real.log d) := by
  have l1 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have l2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hd0 : (0 : ℝ) < d := by
    exact_mod_cast lt_of_lt_of_le (Nat.two_pow_pos _) h1
  have a1 : (al i : ℝ) * Real.log 2 ≤ Real.log d := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast h1)
  have a2 : Real.log d ≤ 2 ^ (41 * i) := by
    have h3 : Real.log d ≤ (al (i + 1) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow]
      exact Real.log_le_log hd0 (by exact_mod_cast h2.le)
    have h4 : al (i + 1) ≤ 2 ^ (41 * i) := by
      rcases al_le i with h | h
      · exact h.trans (pow_mono (by omega))
      · omega
    have h5 : (al (i + 1) : ℝ) ≤ 2 ^ (41 * i) := by exact_mod_cast h4
    calc _ ≤ (al (i + 1) : ℝ) * Real.log 2 := h3
      _ ≤ 2 ^ (41 * i) * 1 := by gcongr
      _ = _ := mul_one _
  have hY : (al i : ℝ) = i * 2 ^ (40 * i - 200) := by unfold al; push_cast; ring
  have hYk : (2 : ℝ) ^ (40 * i) = 2 ^ 200 * 2 ^ (40 * i - 200) := by
    rw [← pow_add]; exact congrArg (fun n : ℕ => (2 : ℝ) ^ n) (by omega)
  have hY1 : (1 : ℝ) ≤ 2 ^ (40 * i - 200) := one_le_pow₀ (by norm_num)
  have hi' : (1000 : ℝ) ≤ i := by exact_mod_cast hi
  set Y : ℝ := 2 ^ (40 * i - 200) with hYdef
  have a3 : (i : ℝ) * Y / 2 ≤ Real.log d := by
    rw [hY] at a1
    calc (i : ℝ) * Y / 2 = i * Y * (1 / 2) := by ring
      _ ≤ i * Y * Real.log 2 := by gcongr
      _ ≤ _ := a1
  have a4 : 1 < Real.log d := by
    calc (1 : ℝ) < 1000 * 1 / 2 := by norm_num
      _ ≤ i * Y / 2 := by gcongr
      _ ≤ _ := a3
  have a5 : 0 < Real.log (Real.log d) := Real.log_pos a4
  have a6 : Real.log (Real.log d) ≤ 41 * i := by
    have h3 := Real.log_le_log (zero_lt_one.trans a4) a2
    rw [Real.log_pow] at h3
    push_cast at h3
    calc _ ≤ 41 * (i : ℝ) * Real.log 2 := h3
      _ ≤ 41 * (i : ℝ) * 1 := by gcongr
      _ = _ := mul_one _
  rw [le_div_iff₀ a5]
  have hm' : (m : ℝ) ≤ 2 * (2 ^ 200 * Y) := by
    rw [← hYk]; exact_mod_cast hm
  have hZ : (0 : ℝ) < 2 ^ 200 := by positivity
  generalize (2 : ℝ) ^ 200 = Z at *
  calc (m : ℝ) * Real.log (Real.log d) ≤ (2 * (Z * Y)) * (41 * i) := by
        gcongr
    _ = 164 * Z * (i * Y / 2) := by ring
    _ ≤ _ := by gcongr

/-- **The coloring.** One coloring has only monochromatic progressions of length at most
`C * log d / log (log d)`, for every common difference `d ≥ D`. -/
theorem exists_coloring_progression_bound :
    ∃ c : ℤ → Bool, ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ d : ℕ, D ≤ d → ∀ (a : ℤ) (k : ℕ),
      IsMonoAP c a d k → (k : ℝ) ≤ C * Real.log d / Real.log (Real.log d) := by
  obtain ⟨F, hF⟩ := infinite_col
  refine ⟨fun n => decide (F n = 0), 164 * 2 ^ 200, 2 ^ al 1000, by positivity, ?_⟩
  intro d hd a k hk
  obtain ⟨i, hi, h1, h2⟩ := exists_band hd
  refine growth_num hi h1 h2 ?_
  by_contra hcon
  have two : ∀ x y : ZMod 2, decide (x = 0) = decide (y = 0) → x = y := by decide
  have heq : ∀ s < k, ∀ t < k, F (a + (s : ℤ) * d) = F (a + (t : ℤ) * d) :=
    fun s hs t ht => two _ _ (hk s hs t ht)
  have hd1 : ((2 ^ al i : ℕ) : ℤ) ≤ (d : ℤ) := by exact_mod_cast h1
  have hd2 : (d : ℤ) < ((2 ^ al (i + 1) : ℕ) : ℤ) := by exact_mod_cast h2
  rcases half_tail hi h2 a with ht | ht
  · exact hF i hi a d hd1 hd2 ht ⟨_, fun t h => heq t (by omega) 0 (by omega)⟩
  · refine hF i hi _ d hd1 hd2 ht ⟨F (a + ((0 : ℕ) : ℤ) * d), fun t h => ?_⟩
    have := heq (2 ^ (40 * i) + t) (by omega) 0 (by omega)
    rw [← this]
    congr 1
    push_cast; ring

/-- The bound for the supremum of the lengths, in particular the supremum is finite. -/
theorem exists_coloring_maxLength_bound :
    ∃ c : ℤ → Bool, ∃ C : ℝ, ∃ D : ℕ, 0 < C ∧ ∀ d : ℕ, D ≤ d → maxLength c d ≠ ⊤ ∧
      (maxLength c d : ENNReal) ≤
        ENNReal.ofReal (C * Real.log d / Real.log (Real.log d)) := by
  obtain ⟨c, C, D, hC, h⟩ := exists_coloring_progression_bound
  refine ⟨c, C, D, hC, fun d hd => ?_⟩
  set x := C * Real.log d / Real.log (Real.log d) with hx
  have h0 : 0 ≤ x := by
    have := h d hd 0 0 (fun s hs => absurd hs (Nat.not_lt_zero s))
    simpa using this
  have h1 : maxLength c d ≤ (⌊x⌋₊ : ℕ∞) := by
    refine iSup₂_le fun k hk => ?_
    obtain ⟨a, ha⟩ := hk
    exact_mod_cast Nat.le_floor (h d hd a k ha)
  refine ⟨ne_top_of_le_ne_top (ENat.natCast_ne_top _) h1, ?_⟩
  calc (maxLength c d : ENNReal) ≤ ((⌊x⌋₊ : ℕ∞) : ENNReal) := ENat.toENNReal_le.2 h1
    _ = ((⌊x⌋₊ : ℕ) : ENNReal) := ENat.toENNReal_coe _
    _ = ENNReal.ofReal (⌊x⌋₊ : ℝ) := (ENNReal.ofReal_natCast _).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (Nat.floor_le h0)

/-- The same coloring has maximal lengths `o(log d)`. -/
theorem exists_coloring_maxLength_little_o :
    ∃ c : ℤ → Bool, ∀ ε : ℝ, 0 < ε → ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      (maxLength c d : ENNReal) ≤ ENNReal.ofReal (ε * Real.log d) := by
  obtain ⟨c, C, D, hC, h⟩ := exists_coloring_maxLength_bound
  refine ⟨c, fun ε hε => ?_⟩
  have hlog : Tendsto (fun d : ℕ => Real.log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog := Real.tendsto_log_atTop.comp hlog
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hloglog.eventually_ge_atTop (max 1 (C / ε))).and (hlog.eventually_ge_atTop 0))
  refine ⟨max D N, fun d hd => ?_⟩
  obtain ⟨h1, h2⟩ := hN d (le_trans (le_max_right _ _) hd)
  have h3 : 1 ≤ Real.log (Real.log d) := (le_max_left _ _).trans h1
  have h4 : C / ε ≤ Real.log (Real.log d) := (le_max_right _ _).trans h1
  refine (h d (le_trans (le_max_left _ _) hd)).2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ (by linarith)]
  rw [div_le_iff₀ hε] at h4
  calc C * Real.log d ≤ (Real.log (Real.log d) * ε) * Real.log d := by gcongr
    _ = _ := by ring

/-- **The negative answer to Cohen's question.** There is no absolute `a > 0` such that every
two-coloring `c` of the integers satisfies `maxLength c d ≥ a * log d` for infinitely many `d`. -/
theorem cohen_logarithmic_guarantee_false :
    ¬ ∃ a : ℝ, 0 < a ∧ ∀ c : ℤ → Bool,
      {d : ℕ | 0 < d ∧ ENNReal.ofReal (a * Real.log d) ≤ (maxLength c d : ENNReal)}.Infinite := by
  rintro ⟨a, ha, h⟩
  obtain ⟨c, hc⟩ := exists_coloring_maxLength_little_o
  obtain ⟨D, hD⟩ := hc (a / 2) (by linarith)
  obtain ⟨d, ⟨-, h1⟩, h2⟩ := (h c).exists_gt (max D 2)
  have h3 : D < d := lt_of_le_of_lt (le_max_left _ _) h2
  have h4 : 2 < d := lt_of_le_of_lt (le_max_right _ _) h2
  have h5 : 0 < Real.log d := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have h6 := h1.trans (hD d h3.le)
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  nlinarith

end Erdos187Cohen
