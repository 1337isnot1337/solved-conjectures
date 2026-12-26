import Conjectures.ErdosSymmetricRootCounts.Construct
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Group.Integral

/-!
# The central roots `sin (δ u)`

The points are `-λ`, `j - 1/2` and `-j` for `1 ≤ j ≤ M`; they are compared with the integral over
`[-L, L]`, `L = M + 1/2`.
-/

namespace ErdosSymmetricRootCounts

open Real MeasureTheory

/-- The sum of `g` over the central points. -/
noncomputable def psum (M : ℕ) (lam : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range M, g (-(j + 1))) + (∑ j ∈ Finset.range M, g (j + 1 / 2)) + g (-lam)

lemma psum_neg (M : ℕ) (lam : ℝ) (g : ℝ → ℝ) :
    psum M lam (fun u => -g u) = -psum M lam g := by
  simp only [psum, Finset.sum_neg_distrib]
  ring

lemma psum_add_sub (M : ℕ) (lam c : ℝ) (g h : ℝ → ℝ) :
    psum M lam (fun u => g u + h u - c) = psum M lam g + psum M lam h - (2 * M + 1) * c := by
  simp only [psum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- One cell of a monotone function. -/
lemma abs_cell_le {g : ℝ → ℝ} {l r a b pt : ℝ} (hg : MonotoneOn g (Set.Icc a b)) (hal : a ≤ l)
    (hlr : l ≤ r) (hrb : r ≤ b) (hpt : pt ∈ Set.Icc l r) :
    |(r - l) * g pt - ∫ u in l..r, g u| ≤ (r - l) * (g r - g l) := by
  have hsub : Set.Icc l r ⊆ Set.Icc a b := Set.Icc_subset_Icc hal hrb
  have hi : IntervalIntegrable g volume l r := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hlr]
    exact hg.mono hsub
  have e : (r - l) * g pt - ∫ u in l..r, g u = ∫ u in l..r, (g pt - g u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [e, ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := g r - g l)
    fun u hu => ?_).trans_eq ?_
  · rw [Set.uIoc_of_le hlr] at hu
    have hu' : u ∈ Set.Icc l r := ⟨hu.1.le, hu.2⟩
    have h1 := hg (hsub ⟨le_rfl, hlr⟩) (hsub hu') hu'.1
    have h2 := hg (hsub hu') (hsub ⟨hlr, le_rfl⟩) hu'.2
    have h3 := hg (hsub ⟨le_rfl, hlr⟩) (hsub hpt) hpt.1
    have h4 := hg (hsub hpt) (hsub ⟨hlr, le_rfl⟩) hpt.2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · rw [abs_of_nonneg (sub_nonneg.2 hlr), mul_comm]

lemma abs_psum_sub_integral_le {g : ℝ → ℝ} {M : ℕ} {lam L : ℝ} (hL : L = M + 1 / 2)
    (hlam : lam ∈ Set.Icc (0 : ℝ) (1 / 2)) (hM : 1 ≤ M) (hg : MonotoneOn g (Set.Icc (-L) L)) :
    |psum M lam g - ∫ u in (-L)..L, g u| ≤ 3 * (g L - g (-L)) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hint : ∀ x y : ℝ, -L ≤ x → x ≤ y → y ≤ L → IntervalIntegrable g volume x y := by
    intro x y hx hxy hy
    refine MonotoneOn.intervalIntegrable (hg.mono ?_)
    rw [Set.uIcc_of_le hxy]
    exact Set.Icc_subset_Icc hx hy
  have hmono : ∀ x y : ℝ, -L ≤ x → x ≤ y → y ≤ L → g x ≤ g y := by
    intro x y hx hxy hy
    exact hg ⟨hx, hxy.trans hy⟩ ⟨hx.trans hxy, hy⟩ hxy
  -- the negative cells
  set a : ℕ → ℝ := fun j => -(j + 1 / 2) with ha
  have haL : ∀ j ≤ M, -L ≤ a j ∧ a j ≤ -(1 / 2) := by
    intro j hj
    have h1 : (j : ℝ) ≤ M := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    simp only [ha]
    constructor <;> linarith
  have haM : a M = -L := by simp only [ha, hL]
  have ha0 : a 0 = -(1 / 2) := by simp [ha]
  have hstep : ∀ j : ℕ, a (j + 1) = a j - 1 := by
    intro j
    simp only [ha]
    push_cast
    ring
  have hneg : ∀ j < M, |g (-(j + 1)) - ∫ u in a (j + 1)..a j, g u| ≤ g (a j) - g (a (j + 1)) := by
    intro j hj
    have h1 := haL (j + 1) hj
    have h2 := haL j hj.le
    have h3 := hstep j
    have h4 : -(j + 1 : ℝ) ∈ Set.Icc (a (j + 1)) (a j) := by
      simp only [ha]
      push_cast
      constructor <;> linarith
    have h := abs_cell_le hg h1.1 (by linarith) (by linarith [h2.2]) h4
    rwa [show a j - a (j + 1) = 1 by linarith, one_mul, one_mul] at h
  have hsumneg : ∑ j ∈ Finset.range M, ∫ u in a (j + 1)..a j, g u =
      ∫ u in (-L)..(-(1 / 2)), g u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := a) (n := M) fun j hj => by
        have h1 := haL (j + 1) hj
        have h2 := haL j hj.le
        exact (hint _ _ h1.1 (by linarith [hstep j]) (by linarith [h2.2])).symm
    rw [haM, ha0] at h
    rw [intervalIntegral.integral_symm, ← h, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_symm _ _
  have htelneg : ∑ j ∈ Finset.range M, (g (a j) - g (a (j + 1))) = g (-(1 / 2)) - g (-L) := by
    rw [Finset.sum_range_sub' (fun j => g (a j)), ha0, haM]
  -- the positive cells
  have hpos : ∀ j < M, |g (j + 1 / 2) - ∫ u in (j : ℝ)..((j + 1 : ℕ) : ℝ), g u| ≤
      g ((j + 1 : ℕ) : ℝ) - g j := by
    intro j hj
    have h1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have h4 : (j : ℝ) + 1 / 2 ∈ Set.Icc (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
      push_cast
      constructor <;> linarith
    have h := abs_cell_le hg (l := (j : ℝ)) (r := ((j + 1 : ℕ) : ℝ)) (by linarith)
      (by push_cast; linarith) (by push_cast; linarith) h4
    rwa [show ((j + 1 : ℕ) : ℝ) - j = 1 by push_cast; ring, one_mul, one_mul] at h
  have hsumpos : ∑ j ∈ Finset.range M, ∫ u in (j : ℝ)..((j + 1 : ℕ) : ℝ), g u =
      ∫ u in (0 : ℝ)..M, g u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (f := g) (μ := volume)
      (a := fun j : ℕ => (j : ℝ)) (n := M) fun j hj => by
        have h1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
        have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        exact hint _ _ (by linarith) (by push_cast; linarith) (by push_cast; linarith)
    simpa using h
  have htelpos : ∑ j ∈ Finset.range M, (g ((j + 1 : ℕ) : ℝ) - g j) = g M - g 0 := by
    rw [Finset.sum_range_sub (fun j : ℕ => g j), Nat.cast_zero]
  -- the two half cells
  have hlam0 := hlam.1
  have hlam1 := hlam.2
  have half : ∀ l r : ℝ, -L ≤ l → r = l + 1 / 2 → r ≤ L →
      |g (-lam) / 2 - ∫ u in l..r, g u| ≤ (g L - g (-L)) / 2 := by
    intro l r hl hr hrL
    have hlr : l ≤ r := by linarith
    have e : g (-lam) / 2 - ∫ u in l..r, g u = ∫ u in l..r, (g (-lam) - g u) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint l r hl hlr hrL),
        intervalIntegral.integral_const, smul_eq_mul, hr]
      ring
    rw [e, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := g L - g (-L))
      fun u hu => ?_).trans_eq ?_
    · rw [Set.uIoc_of_le hlr] at hu
      have h1 := hmono (-L) u le_rfl (by linarith [hu.1]) (hu.2.trans hrL)
      have h2 := hmono u L (by linarith [hu.1]) (hu.2.trans hrL) le_rfl
      have h3 := hmono (-L) (-lam) le_rfl (by linarith) (by linarith)
      have h4 := hmono (-lam) L (by linarith) (by linarith) le_rfl
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · rw [show r - l = 1 / 2 by linarith, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      ring
  have hh1 := half (-(1 / 2)) 0 (by linarith) (by ring) (by linarith)
  have hh2 := half M L (by linarith) hL le_rfl
  have hsplit : ∫ u in (-L)..L, g u = (∫ u in (-L)..(-(1 / 2)), g u) +
      (∫ u in (-(1 / 2))..0, g u) + (∫ u in (0 : ℝ)..M, g u) + ∫ u in (M : ℝ)..L, g u := by
    have i1 := hint (-L) (-(1 / 2)) le_rfl (by linarith) (by linarith)
    have i2 := hint (-(1 / 2)) 0 (by linarith) (by linarith) (by linarith)
    have i3 := hint 0 M (by linarith) (by linarith) (by linarith)
    have i4 := hint M L (by linarith) (by linarith) le_rfl
    rw [intervalIntegral.integral_add_adjacent_intervals i1 i2,
      intervalIntegral.integral_add_adjacent_intervals (i1.trans i2) i3,
      intervalIntegral.integral_add_adjacent_intervals ((i1.trans i2).trans i3) i4]
  have s1 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj => hneg j (Finset.mem_range.1 hj))
  have s2 := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j hj => hpos j (Finset.mem_range.1 hj))
  rw [Finset.sum_sub_distrib, hsumneg, htelneg] at s1
  rw [Finset.sum_sub_distrib, hsumpos, htelpos] at s2
  have m1 := hmono (-(1 / 2)) 0 (by linarith) (by linarith) (by linarith)
  have m2 := hmono 0 M (by linarith) (by linarith) (by linarith)
  have m3 := hmono M L (by linarith) (by linarith) le_rfl
  rw [abs_le] at s1 s2 hh1 hh2
  rw [hsplit, psum, abs_le]
  constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, hh1.1, hh1.2, hh2.1, hh2.2]

/-! ### The roots -/

section Roots

variable {M : ℕ} {lam L δ : ℝ}

/-- The logarithm of the distance to the root `sin (δ u)`. -/
noncomputable def lg (δ X u : ℝ) : ℝ := log |X - sin (δ * u)|

lemma intervalIntegrable_lg (δ X a b : ℝ) : IntervalIntegrable (lg δ X) volume a b := by
  have h : AnalyticOnNhd ℝ (fun u => X - sin (δ * u)) Set.univ := fun u _ =>
    analyticAt_const.sub (analyticAt_sin.comp (analyticAt_const.mul analyticAt_id))
  exact MeromorphicOn.intervalIntegrable_log_norm (h.mono (Set.subset_univ _)).meromorphicOn

lemma delta_mul_mem (hδ : 0 ≤ δ) {u : ℝ} (hu : u ∈ Set.Icc (-L) L) :
    δ * u ∈ Set.Icc (-(L * δ)) (L * δ) := by
  have h1 := mul_le_mul_of_nonneg_left hu.1 hδ
  have h2 := mul_le_mul_of_nonneg_left hu.2 hδ
  constructor <;> linarith

lemma sin_delta_mono (hδ : 0 ≤ δ) (hα : L * δ ≤ 1 / 2) :
    MonotoneOn (fun u => sin (δ * u)) (Set.Icc (-L) L) := by
  intro u hu v hv huv
  have h1 := delta_mul_mem hδ hu
  have h2 := delta_mul_mem hδ hv
  have hpi := two_le_pi
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h1.1]) (by linarith [h2.2])
    (mul_le_mul_of_nonneg_left huv hδ)

lemma abs_sin_delta_le (hδ : 0 ≤ δ) (hα : L * δ ≤ 1 / 2) {u : ℝ} (hu : u ∈ Set.Icc (-L) L) :
    |sin (δ * u)| ≤ sin (L * δ) := by
  have h1 := delta_mul_mem hδ hu
  have hpi := two_le_pi
  rw [abs_le, ← sin_neg]
  constructor
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h1.1, h1.2])
      (by linarith [h1.1, h1.2]) h1.1
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [h1.1, h1.2])
      (by linarith [h1.1, h1.2]) h1.2

/-- Away from the roots. -/
lemma psum_lg_far {X κ : ℝ} (hL : L = M + 1 / 2) (hlam : lam ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hM : 1 ≤ M) (hδ : 0 < δ) (hα : L * δ ≤ 1 / 2) (hκ : 1 < κ) (hX : κ * sin (L * δ) ≤ |X|) :
    psum M lam (lg δ X) ≤ (∫ u in (-L)..L, lg δ X u) + 3 * log ((κ + 1) / (κ - 1)) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL0 : 0 < L := by linarith
  set A := sin (L * δ) with hA
  have hA0 : 0 < A := by
    refine sin_pos_of_pos_of_lt_pi (mul_pos hL0 hδ) ?_
    linarith [two_le_pi]
  have hAX : A < |X| := lt_of_lt_of_le (lt_mul_of_one_lt_left hA0 hκ) hX
  have hends : sin (δ * L) = A ∧ sin (δ * -L) = -A := by
    rw [mul_neg, sin_neg, mul_comm δ, ← hA]
    exact ⟨rfl, rfl⟩
  have hratio : log (|X| + A) - log (|X| - A) ≤ log ((κ + 1) / (κ - 1)) := by
    have h1 : 0 < |X| - A := sub_pos.2 hAX
    have h2 : 0 < |X| + A := by linarith
    rw [← log_div h2.ne' h1.ne']
    refine log_le_log (div_pos h2 h1) ?_
    rw [div_le_div_iff₀ h1 (sub_pos.2 hκ)]
    nlinarith
  have hsin := sin_delta_mono hδ.le hα
  have hb := fun u (hu : u ∈ Set.Icc (-L) L) => abs_le.1 (abs_sin_delta_le hδ.le hα hu)
  have hLm : L ∈ Set.Icc (-L) L := ⟨by linarith, le_rfl⟩
  have hLm' : -L ∈ Set.Icc (-L) L := ⟨le_rfl, by linarith⟩
  rcases le_total 0 X with h | h
  · rw [abs_of_nonneg h] at hAX hratio
    have hg : MonotoneOn (fun u => -lg δ X u) (Set.Icc (-L) L) := by
      intro u hu v hv huv
      have h1 := hsin hu hv huv
      have h2 := (hb v hv).2
      have h3 := (hb u hu).2
      simp only [lg, neg_le_neg_iff]
      simp only at h1
      rw [abs_of_pos (show 0 < X - sin (δ * v) by linarith),
        abs_of_pos (show 0 < X - sin (δ * u) by linarith)]
      exact log_le_log (by linarith) (by linarith)
    have key := abs_psum_sub_integral_le hL hlam hM hg
    rw [psum_neg, intervalIntegral.integral_neg] at key
    have eL : lg δ X L = log (X - A) := by
      rw [lg, hends.1, abs_of_pos (by linarith)]
    have eL' : lg δ X (-L) = log (X + A) := by
      rw [lg, hends.2, sub_neg_eq_add, abs_of_pos (by linarith)]
    rw [eL, eL'] at key
    have := (abs_le.1 key).1
    linarith
  · rw [abs_of_nonpos h] at hAX hratio
    have hg : MonotoneOn (lg δ X) (Set.Icc (-L) L) := by
      intro u hu v hv huv
      have h1 := hsin hu hv huv
      have h2 := (hb v hv).1
      have h3 := (hb u hu).1
      simp only at h1
      unfold lg
      rw [abs_of_neg (show X - sin (δ * v) < 0 by linarith),
        abs_of_neg (show X - sin (δ * u) < 0 by linarith)]
      exact log_le_log (by linarith) (by linarith)
    have key := abs_psum_sub_integral_le hL hlam hM hg
    have eL : lg δ X L = log (-X + A) := by
      rw [lg, hends.1, abs_of_neg (by linarith)]
      congr 1
      ring
    have eL' : lg δ X (-L) = log (-X - A) := by
      rw [lg, hends.2, abs_of_neg (by linarith)]
      congr 1
      ring
    rw [eL, eL'] at key
    have := (abs_le.1 key).2
    linarith

lemma integrable_posPart_neg_log :
    Integrable (Set.indicator (Set.Icc (-1) 1) fun t : ℝ => -log t) ∧
      ∫ t, Set.indicator (Set.Icc (-1) 1) (fun t : ℝ => -log t) t = 2 := by
  have hi : IntervalIntegrable (fun t : ℝ => -log t) volume (-1) 1 :=
    intervalIntegral.intervalIntegrable_log'.neg
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at hi
  refine ⟨(integrable_indicator_iff measurableSet_Icc).2 hi, ?_⟩
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_neg, integral_log,
    log_one, log_neg_eq_log, log_one]
  norm_num

/-- Near the roots: truncate the logarithm at `δ / 2`. -/
lemma psum_lg_near {X B : ℝ} (hL : L = M + 1 / 2) (hlam : lam ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hM : 1 ≤ M) (hδ : 0 < δ) (hα : L * δ ≤ 1 / 2) (hXB : |X| ≤ B) (hX1 : |X| ≤ 1)
    (hAB : sin (L * δ) ≤ B) (hδB : δ / 2 ≤ 2 * B)
    (hne : ∀ u : ℝ, u = -lam ∨ (∃ j < M, u = -(j + 1)) ∨ (∃ j < M, u = j + 1 / 2) →
      X - sin (δ * u) ≠ 0) :
    psum M lam (lg δ X) ≤ (∫ u in (-L)..L, lg δ X u) + 2 + 6 * log (4 * B / δ) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL0 : 0 < L := by linarith
  have hpi := two_le_pi
  have hB0 : 0 < B := by linarith
  set G : ℝ → ℝ := fun u => log (max |X - sin (δ * u)| (δ / 2)) with hG
  set u₀ := max (-L) (min (arcsin X / δ) L) with hu₀
  have hu₀m : u₀ ∈ Set.Icc (-L) L := ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hsin := sin_delta_mono hδ.le hα
  have hX := abs_le.1 hX1
  -- `sin (δ u₀)` is the point of `[-A, A]` closest to `X`
  have hclose : ∀ u ∈ Set.Icc (-L) L,
      (u ≤ u₀ → sin (δ * u₀) ≤ X ∨ u = u₀) ∧ (u₀ ≤ u → X ≤ sin (δ * u₀) ∨ u = u₀) := by
    intro u hu
    have ha := arcsin_le_pi_div_two X
    have ha' := neg_pi_div_two_le_arcsin X
    have hsX := sin_arcsin hX.1 hX.2
    rcases le_total (arcsin X / δ) (-L) with h1 | h1
    · have e : u₀ = -L := by
        rw [hu₀, min_eq_left (by linarith), max_eq_left h1]
      have h2 : X ≤ sin (δ * u₀) := by
        rw [div_le_iff₀ hδ] at h1
        have h3 := delta_mul_mem hδ.le hu₀m
        rw [← hsX]
        refine sin_le_sin_of_le_of_le_pi_div_two ha' (by linarith [h3.2]) ?_
        rw [e]
        linarith
      exact ⟨fun h => Or.inr (le_antisymm h (e ▸ hu.1)), fun _ => Or.inl h2⟩
    rcases le_total (arcsin X / δ) L with h2 | h2
    · have e : u₀ = arcsin X / δ := by rw [hu₀, min_eq_left h2, max_eq_right h1]
      have h3 : sin (δ * u₀) = X := by rw [e, mul_div_cancel₀ _ hδ.ne', hsX]
      exact ⟨fun _ => Or.inl h3.le, fun _ => Or.inl h3.ge⟩
    · have e : u₀ = L := by rw [hu₀, min_eq_right h2, max_eq_right (by linarith)]
      have h3 : sin (δ * u₀) ≤ X := by
        rw [le_div_iff₀ hδ] at h2
        have h4 := delta_mul_mem hδ.le hu₀m
        rw [← hsX]
        refine sin_le_sin_of_le_of_le_pi_div_two (by linarith [h4.1]) ha ?_
        rw [e]
        linarith
      exact ⟨fun _ => Or.inl h3, fun h => Or.inr (le_antisymm (e ▸ hu.2) h)⟩
  have hGmono : ∀ u v, |X - sin (δ * u)| ≤ |X - sin (δ * v)| → G u ≤ G v := by
    intro u v h
    exact log_le_log (lt_max_of_lt_right (by positivity)) (max_le_max h le_rfl)
  have g1 : MonotoneOn (fun u => -G (min u u₀)) (Set.Icc (-L) L) := by
    intro u hu v hv huv
    have mu : min u u₀ ∈ Set.Icc (-L) L := ⟨le_min hu.1 hu₀m.1, (min_le_left _ _).trans hu.2⟩
    have mv : min v u₀ ∈ Set.Icc (-L) L := ⟨le_min hv.1 hu₀m.1, (min_le_left _ _).trans hv.2⟩
    have huv' : min u u₀ ≤ min v u₀ := min_le_min huv le_rfl
    refine neg_le_neg (hGmono _ _ ?_)
    rcases (hclose _ mu).1 (min_le_right _ _) with h | h
    · have h1 := hsin mu mv huv'
      have h2 := hsin mv hu₀m (min_le_right _ _)
      simp only at h1 h2
      rw [abs_of_nonneg (show 0 ≤ X - sin (δ * min v u₀) by linarith),
        abs_of_nonneg (show 0 ≤ X - sin (δ * min u u₀) by linarith)]
      linarith
    · have e : min v u₀ = u₀ := le_antisymm (min_le_right _ _) (h.symm.le.trans huv')
      rw [h, e]
  have g2 : MonotoneOn (fun u => G (max u u₀)) (Set.Icc (-L) L) := by
    intro u hu v hv huv
    have mu : max u u₀ ∈ Set.Icc (-L) L := ⟨le_max_of_le_left hu.1, max_le hu.2 hu₀m.2⟩
    have mv : max v u₀ ∈ Set.Icc (-L) L := ⟨le_max_of_le_left hv.1, max_le hv.2 hu₀m.2⟩
    have huv' : max u u₀ ≤ max v u₀ := max_le_max huv le_rfl
    refine hGmono _ _ ?_
    rcases (hclose _ mv).2 (le_max_right _ _) with h | h
    · have h1 := hsin mu mv huv'
      have h2 := hsin hu₀m mu (le_max_right _ _)
      simp only at h1 h2
      rw [abs_of_nonpos (show X - sin (δ * max u u₀) ≤ 0 by linarith),
        abs_of_nonpos (show X - sin (δ * max v u₀) ≤ 0 by linarith)]
      linarith
    · have e : max u u₀ = u₀ := le_antisymm (huv'.trans h.le) (le_max_right _ _)
      rw [h, e]
  have hsplit : ∀ u, G u = G (min u u₀) + G (max u u₀) - G u₀ := by
    intro u
    rcases le_total u u₀ with h | h
    · rw [min_eq_left h, max_eq_right h]
      ring
    · rw [min_eq_right h, max_eq_left h]
      ring
  have i1 : IntervalIntegrable (fun u => G (min u u₀)) volume (-L) L := by
    have h : IntervalIntegrable (fun u => -G (min u u₀)) volume (-L) L := by
      refine MonotoneOn.intervalIntegrable ?_
      rwa [Set.uIcc_of_le (by linarith)]
    refine h.neg.congr fun u _ => ?_
    simp only [Pi.neg_apply, neg_neg]
  have i2 : IntervalIntegrable (fun u => G (max u u₀)) volume (-L) L := by
    refine MonotoneOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by linarith)]
  have k1 := abs_psum_sub_integral_le hL hlam hM g1
  have k2 := abs_psum_sub_integral_le hL hlam hM g2
  rw [psum_neg, intervalIntegral.integral_neg] at k1
  have hGi : IntervalIntegrable G volume (-L) L := by
    refine ((i1.add i2).sub
      (intervalIntegrable_const : IntervalIntegrable (fun _ => G u₀) volume (-L) L)).congr fun u _ => ?_
    exact (hsplit u).symm
  have hGsum : psum M lam G - ∫ u in (-L)..L, G u ≤
      6 * log (4 * B / δ) := by
    have e1 : psum M lam G = psum M lam (fun u => G (min u u₀)) +
        psum M lam (fun u => G (max u u₀)) - (2 * M + 1) * G u₀ := by
      rw [← psum_add_sub]
      exact congrArg (psum M lam) (funext hsplit)
    have e2 : ∫ u in (-L)..L, G u = (∫ u in (-L)..L, G (min u u₀)) +
        (∫ u in (-L)..L, G (max u u₀)) - (2 * M + 1) * G u₀ := by
      rw [intervalIntegral.integral_congr fun u _ => hsplit u,
        intervalIntegral.integral_sub (i1.add i2) intervalIntegrable_const,
        intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const, smul_eq_mul]
      rw [show L - -L = 2 * M + 1 by rw [hL]; ring]
    have hrange : ∀ u ∈ Set.Icc (-L) L, G u - G u₀ ≤ log (4 * B / δ) := by
      intro u hu
      have h1 : max |X - sin (δ * u)| (δ / 2) ≤ 2 * B := by
        refine max_le ?_ hδB
        have h2 := abs_sin_delta_le hδ.le hα hu
        refine (abs_sub _ _).trans ?_
        linarith
      have h3 := log_le_log (lt_max_of_lt_right (by positivity)) h1
      have h4 := log_le_log (by positivity : 0 < δ / 2) (le_max_right |X - sin (δ * u₀)| (δ / 2))
      have e : log (4 * B / δ) = log (2 * B) - log (δ / 2) := by
        rw [← log_div (by positivity) (by positivity)]
        congr 1
        field_simp
        ring
      simp only [hG]
      linarith
    have m1 : min L u₀ = u₀ := min_eq_right hu₀m.2
    have m2 : min (-L) u₀ = -L := min_eq_left hu₀m.1
    have m3 : max L u₀ = L := max_eq_left hu₀m.2
    have m4 : max (-L) u₀ = u₀ := max_eq_right hu₀m.1
    have r1 := hrange (-L) ⟨le_rfl, by linarith⟩
    have r2 := hrange L ⟨by linarith, le_rfl⟩
    have a1 := (abs_le.1 k1).1
    have a2 := (abs_le.1 k2).2
    rw [m1, m2] at a1
    rw [m3, m4] at a2
    rw [e1, e2]
    linarith
  -- the sum is below the truncated sum
  have hle : psum M lam (lg δ X) ≤ psum M lam G := by
    have h : ∀ u : ℝ, u = -lam ∨ (∃ j < M, u = -(j + 1)) ∨ (∃ j < M, u = j + 1 / 2) →
        lg δ X u ≤ G u := fun u hu =>
      log_le_log (abs_pos.2 (hne u hu)) (le_max_left _ _)
    refine add_le_add (add_le_add (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum fun j hj => ?_)) (h _ (Or.inl rfl))
    · exact h _ (Or.inr (Or.inl ⟨j, Finset.mem_range.1 hj, rfl⟩))
    · exact h _ (Or.inr (Or.inr ⟨j, Finset.mem_range.1 hj, rfl⟩))
  -- the truncation costs at most `2`
  have hcost : ∫ u in (-L)..L, G u ≤ (∫ u in (-L)..L, lg δ X u) + 2 := by
    set φ : ℝ → ℝ := Set.indicator (Set.Icc (-1) 1) fun t : ℝ => -log t with hφ
    obtain ⟨φi, φv⟩ := integrable_posPart_neg_log
    rw [← hφ] at φi φv
    have φ0 : ∀ t, 0 ≤ φ t := by
      intro t
      refine Set.indicator_nonneg (fun t ht => ?_) t
      have := log_abs t
      rw [← this]
      exact neg_nonneg.2 (log_nonpos (abs_nonneg _) (abs_le.2 ht))
    have φi' : Integrable fun u => φ (u - u₀) := Integrable.comp_sub_right φi u₀
    have hne' : ∀ᵐ u : ℝ, u ≠ u₀ := Measure.ae_ne volume u₀
    have hpt : ∀ᵐ u ∂volume.restrict (Set.Icc (-L) L), G u ≤ lg δ X u + φ (u - u₀) := by
      filter_upwards [ae_restrict_of_ae hne', ae_restrict_mem measurableSet_Icc] with u hu hm
      have hlow : δ / 2 * |u - u₀| ≤ |X - sin (δ * u)| := by
        have h1 : δ / 2 * |u - u₀| ≤ |sin (δ * u₀) - sin (δ * u)| := by
          have key : ∀ x y, x ∈ Set.Icc (-L) L → y ∈ Set.Icc (-L) L → x ≤ y →
              δ / 2 * (y - x) ≤ sin (δ * y) - sin (δ * x) := by
            intro x y hx hy hxy
            have h2 := delta_mul_mem hδ.le hx
            have h3 := delta_mul_mem hδ.le hy
            have h4 := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc (-(1 / 2) : ℝ) (1 / 2))
              continuous_sin.continuousOn differentiable_sin.differentiableOn (C := 1 / 2)
              (fun t ht => by
                rw [interior_Icc] at ht
                rw [Real.deriv_sin]
                have h5 := one_sub_sq_div_two_le_cos (x := t)
                have h6 : t ^ 2 ≤ 1 / 4 := by nlinarith [ht.1, ht.2]
                linarith)
              (δ * x) ⟨by linarith [h2.1], by linarith [h2.2]⟩
              (δ * y) ⟨by linarith [h3.1], by linarith [h3.2]⟩
              (mul_le_mul_of_nonneg_left hxy hδ.le)
            linarith
          rcases le_total u u₀ with h | h
          · have h2 := key u u₀ hm hu₀m h
            rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
            exact h2.trans (le_abs_self _)
          · have h2 := key u₀ u hu₀m hm h
            rw [abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
            exact h2.trans (le_abs_self _)
        refine h1.trans ?_
        rcases le_total u u₀ with h | h
        · rcases (hclose u hm).1 h with h2 | h2
          · have h3 := hsin hm hu₀m h
            simp only at h3
            rw [abs_of_nonneg (show 0 ≤ sin (δ * u₀) - sin (δ * u) by linarith),
              abs_of_nonneg (show 0 ≤ X - sin (δ * u) by linarith)]
            linarith
          · exact absurd h2 hu
        · rcases (hclose u hm).2 h with h2 | h2
          · have h3 := hsin hu₀m hm h
            simp only at h3
            rw [abs_of_nonpos (show sin (δ * u₀) - sin (δ * u) ≤ 0 by linarith),
              abs_of_nonpos (show X - sin (δ * u) ≤ 0 by linarith)]
            linarith
          · exact absurd h2 hu
      have hd : 0 < |u - u₀| := abs_pos.2 (sub_ne_zero.2 hu)
      have hv : 0 < |X - sin (δ * u)| := lt_of_lt_of_le (mul_pos (by positivity) hd) hlow
      rcases le_total (δ / 2) |X - sin (δ * u)| with h | h
      · have e : G u = lg δ X u := by simp only [hG, lg, max_eq_left h]
        rw [e]
        linarith [φ0 (u - u₀)]
      · have e : G u = log (δ / 2) := by simp only [hG, max_eq_right h]
        have h1 : |u - u₀| ≤ 1 := by
          have h2 := hlow.trans h
          have h3 : δ / 2 * |u - u₀| ≤ δ / 2 * 1 := by rwa [mul_one]
          exact le_of_mul_le_mul_left h3 (by positivity)
        have h4 := log_le_log (mul_pos (by positivity) hd) hlow
        rw [log_mul (by positivity) hd.ne', log_abs] at h4
        have h5 : φ (u - u₀) = -log (u - u₀) := Set.indicator_of_mem (show u - u₀ ∈ Set.Icc (-1 : ℝ) 1 from abs_le.1 h1) _
        rw [e, h5]
        unfold lg
        linarith
    have hr : IntervalIntegrable (fun u => φ (u - u₀)) volume (-L) L := φi'.intervalIntegrable
    have h := intervalIntegral.integral_mono_ae_restrict (by linarith : -L ≤ L) hGi
      ((intervalIntegrable_lg δ X _ _).add hr) hpt
    rw [intervalIntegral.integral_add (intervalIntegrable_lg δ X _ _) hr] at h
    have h2 : ∫ u in (-L)..L, φ (u - u₀) ≤ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith : -L ≤ L)]
      refine (setIntegral_le_integral φi' (Filter.Eventually.of_forall fun u => φ0 _)).trans_eq ?_
      rw [integral_sub_right_eq_self φ u₀, φv]
    linarith
  linarith

/-- The product of `2M` consecutive half integers. -/
lemma sum_log_half (M : ℕ) : (∑ j ∈ Finset.range M, log ((j : ℝ) + 1)) +
    (∑ j ∈ Finset.range M, log ((j : ℝ) + 1 / 2)) =
      log ((2 * M).factorial : ℝ) - 2 * M * log 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have e : (2 * (M + 1)).factorial = (2 * M + 2) * ((2 * M + 1) * (2 * M).factorial) := by
      rw [show 2 * (M + 1) = 2 * M + 1 + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
    have e1 : ((2 * M + 2 : ℕ) : ℝ) = 2 * ((M : ℝ) + 1) := by push_cast; ring
    have e2 : ((2 * M + 1 : ℕ) : ℝ) = 2 * ((M : ℝ) + 1 / 2) := by push_cast; ring
    have h3 : ((2 * M).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, e, Nat.cast_mul, Nat.cast_mul, e1, e2,
      log_mul (by positivity) (mul_ne_zero (by positivity) h3), log_mul (by positivity) h3,
      log_mul two_ne_zero h1.ne', log_mul two_ne_zero h2.ne']
    push_cast
    linear_combination ih

/-- At the centre. -/
lemma psum_lg_zero (hL : L = M + 1 / 2) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hM : 1 ≤ M)
    (hδ : 0 < δ) (hα : L * δ ≤ 1 / 2) :
    (∫ u in (-L)..L, lg δ 0 u) + log lam - log M / 2 - 1 / 2 - (2 * M + 1) * (L * δ) ^ 2 ≤
      psum M lam (lg δ 0) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL0 : 0 < L := by linarith
  have hpi := two_le_pi
  have hsin : ∀ u : ℝ, u ≠ 0 → |u| ≤ L →
      log δ + log u - (L * δ) ^ 2 ≤ lg δ 0 u ∧ lg δ 0 u ≤ log δ + log u := by
    intro u hu huL
    set x := δ * |u| with hx
    have hx0 : 0 < x := mul_pos hδ (abs_pos.2 hu)
    have hxα : x ≤ L * δ := by
      rw [hx, mul_comm L]
      exact mul_le_mul_of_nonneg_left huL hδ.le
    have hx1 : x ≤ 1 / 2 := hxα.trans hα
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx0 (by linarith)
    have e : lg δ 0 u = log (sin x) := by
      have h1 : |sin (δ * u)| = sin x := by
        rcases le_total 0 u with h | h
        · rw [hx, abs_of_nonneg h] at hs ⊢
          exact abs_of_pos hs
        · have h2 : δ * u = -x := by rw [hx, abs_of_nonpos h]; ring
          rw [h2, sin_neg, abs_neg, abs_of_pos hs]
      rw [lg, zero_sub, abs_neg, h1]
    have elog : log x = log δ + log u := by
      rw [hx, log_mul hδ.ne' (abs_ne_zero.2 hu), log_abs]
    rw [e, ← elog]
    refine ⟨?_, log_le_log hs (sin_le hx0.le)⟩
    set t := x ^ 2 / 6 with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 24 := by
      have := pow_le_pow_left₀ hx0.le hx1 2
      rw [ht]
      linarith
    have h1 : x * (1 - t) ≤ sin x := by
      refine le_of_eq_of_le ?_ (sin_gt_sub_cube hx0).le
      rw [ht]
      ring
    have h2 := log_le_log (mul_pos hx0 (by linarith)) h1
    rw [log_mul hx0.ne' (by linarith)] at h2
    have h3 : -(2 * t) ≤ log (1 - t) := by
      have h4 := one_sub_inv_le_log_of_pos (show 0 < 1 - t by linarith)
      refine le_trans ?_ h4
      have h5 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
        rw [inv_le_iff_one_le_mul₀ (by linarith)]
        have := mul_nonneg ht0 (show 0 ≤ 1 - 2 * t by linarith)
        nlinarith
      linarith
    have h6 : 2 * t ≤ (L * δ) ^ 2 := by
      have h7 := pow_le_pow_left₀ hx0.le hxα 2
      have h8 := sq_nonneg x
      rw [ht]
      linarith
    linarith
  have hlam0 := hlam.1
  have hlam1 := hlam.2
  have hlamL : |-lam| ≤ L := by
    rw [abs_neg, abs_of_pos hlam0]
    linarith
  have hjL : ∀ j < M, |-(j + 1 : ℝ)| ≤ L ∧ |(j : ℝ) + 1 / 2| ≤ L := by
    intro j hj
    have h1 : (j : ℝ) + 1 ≤ M := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    rw [abs_neg, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    constructor <;> linarith
  have low : psum M lam (fun u => log δ + log u - (L * δ) ^ 2) ≤ psum M lam (lg δ 0) := by
    refine add_le_add (add_le_add (Finset.sum_le_sum fun j hj => ?_)
      (Finset.sum_le_sum fun j hj => ?_)) (hsin _ (neg_ne_zero.2 hlam0.ne') hlamL).1
    · have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      exact (hsin _ (neg_ne_zero.2 (by positivity)) (hjL j (Finset.mem_range.1 hj)).1).1
    · exact (hsin _ (by positivity) (hjL j (Finset.mem_range.1 hj)).2).1
  have elow : psum M lam (fun u => log δ + log u - (L * δ) ^ 2) =
      (2 * M + 1) * log δ + (log ((2 * M).factorial : ℝ) - 2 * M * log 2) + log lam -
        (2 * M + 1) * (L * δ) ^ 2 := by
    rw [← sum_log_half]
    simp only [psum, log_neg_eq_log, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  have hup : ∫ u in (-L)..L, lg δ 0 u ≤ (2 * M + 1) * log δ + (2 * M + 1) * log L - (2 * M + 1) := by
    have hi : IntervalIntegrable (fun u => log δ + log u) volume (-L) L :=
      intervalIntegrable_const.add intervalIntegral.intervalIntegrable_log'
    have h := intervalIntegral.integral_mono_ae_restrict (by linarith : -L ≤ L)
      (intervalIntegrable_lg δ 0 _ _) hi (by
        filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ)),
          ae_restrict_mem measurableSet_Icc] with u hu hm
        exact (hsin u hu (abs_le.2 hm)).2)
    rw [intervalIntegral.integral_add intervalIntegrable_const
      intervalIntegral.intervalIntegrable_log', intervalIntegral.integral_const, integral_log,
      log_neg_eq_log, smul_eq_mul] at h
    refine h.trans_eq ?_
    rw [show (2 : ℝ) * M + 1 = 2 * L by rw [hL]; ring]
    ring
  have hst := Stirling.le_log_factorial_stirling (n := 2 * M) (by omega)
  have hMpos : (0 : ℝ) < M := by linarith
  have e2M : ((2 * M : ℕ) : ℝ) = 2 * M := by push_cast; ring
  rw [e2M, log_mul two_ne_zero hMpos.ne'] at hst
  have h2pi : 0 ≤ log (2 * π) := log_nonneg (by linarith)
  have hlog2 : 0 ≤ log 2 := log_nonneg one_le_two
  have hlogL : (2 * M + 1) * log L ≤ (2 * M + 1) * log M + 1 + 1 / (2 * M) := by
    have h1 : L = M * (1 + 1 / (2 * M)) := by
      rw [hL]
      field_simp
    have h2 : log L ≤ log M + 1 / (2 * M) := by
      rw [h1, log_mul hMpos.ne' (by positivity)]
      have := log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (2 * M) by positivity)
      linarith
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
    field_simp
    ring
  have hinv : 1 / (2 * (M : ℝ)) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one two_pos (by linarith)
  linarith

end Roots

end ErdosSymmetricRootCounts
