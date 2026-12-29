import Conjectures.HadamardGapLowerGrowth.Levels
import Conjectures.HadamardGapLowerGrowth.LogStep
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# The lower limit is finite almost everywhere

This file contains Section 2 of the written proof. The supermartingale is replaced by a finite
induction on the levels: the bound for the measure of the set on which `Z` is large is carried from
the intervals of one level to the interval of the level above.
-/

open MeasureTheory Real Complex Filter Topology Finset

namespace HadamardGapLowerGrowth

variable {q : ℝ} {n : ℕ → ℝ} {a : ℕ → ℂ}

/-- `J = (u, v]` is admissible at the level `x`: its length is between `1 / (2 N(x))` and
`1 / N(x)`. -/
structure Adm (q : ℝ) (a : ℕ → ℂ) (n : ℕ → ℝ) (x u v : ℝ) : Prop where
  lt : u < v
  le_one : n (kap q a n x) * (v - u) ≤ 1
  half_lt : 1 / 2 < n (kap q a n x) * (v - u)

lemma Core.continuous_Z (H : Core q n a) {x : ℝ} (hx : 0 < x) : Continuous (Z a n x) :=
  (continuous_G (H.summ_coef hx) n).norm.div_const _

lemma Z_nonneg (H : Core q n a) {x : ℝ} (hx : 0 < x) (θ : ℝ) : 0 ≤ Z a n x θ :=
  div_nonneg (norm_nonneg _) (H.mu_pos hx).le

/-- One step: the mean of `U ∘ Z` over an admissible interval at the next level is at most its value
at any point of the interval at the present level. -/
lemma exists_step (hq : 1 < q) : ∃ s₀ : ℝ, 8 ≤ s₀ ∧ ∀ (n : ℕ → ℝ) (a : ℕ → ℂ), Core q n a →
    ∀ x u v θ₀ : ℝ, 0 < x → Adm q a n x u v → θ₀ ∈ Set.Ioc u v → s₀ ≤ Z a n x θ₀ →
    ∃ y, 0 < y ∧ y < x ∧ ∑' k, c a n k x ^ 2 + mu a n x ^ 2 ≤ ∑' k, c a n k y ^ 2 ∧
      ∫ θ, U (Z a n y θ) ∂iv u v ≤ U (Z a n x θ₀) := by
  have hg := one_lt_gc hq
  obtain ⟨C, hC, hmom⟩ := lac_moments hq 4
  obtain ⟨s₁, hs₁, hstep⟩ := step_mean (16 * C + 6 * gc q) (by linarith)
  refine ⟨max s₁ (2 * gc q + 1) ^ 2, by nlinarith [le_max_left s₁ (2 * gc q + 1)], ?_⟩
  intro n a H x u v θ₀ hx hJ hθ₀ hs
  have hmx := H.mu_pos hx
  have hm1 : 1 ≤ max s₁ (2 * gc q + 1) := by linarith [le_max_left s₁ (2 * gc q + 1)]
  have hs1 : s₁ ≤ Z a n x θ₀ := (le_max_left _ _).trans ((le_self_pow₀ hm1 (by norm_num)).trans hs)
  have hroot : max s₁ (2 * gc q + 1) ≤ √(Z a n x θ₀) := Real.le_sqrt_of_sq_le hs
  obtain ⟨T, hT⟩ : ∃ T, T = √(Z a n x θ₀) ^ 3 := ⟨_, rfl⟩
  have hT2 : 2 * gc q + 1 ≤ T := by
    rw [hT]
    exact (le_max_right _ _).trans (hroot.trans (le_self_pow₀ (hm1.trans hroot) (by norm_num)))
  obtain ⟨y, hy, hyx, h2, hQ, hc⟩ := H.exists_next hx (show 2 * gc q < T by linarith)
  refine ⟨y, hy, hyx, H.energy_step hy hyx hT2 hc, ?_⟩
  have := isProb_iv hJ.lt
  have hb : 0 < v - u := sub_pos.2 hJ.lt
  have hmy := H.mu_pos hy
  have hmm := H.mu_anti hy hyx.le
  set k := kap q a n x with hk
  have hnk := H.freq.pos k
  let h : ℕ → ℂ := fun i => coef a n y (k + 1 + i) / mu a n x
  have hsum1 : Summable fun i => ‖coef a n y (k + 1 + i)‖ := by
    simp only [norm_coef]; exact H.summ_tail hy _
  have nh : ∀ i, ‖h i‖ = c a n (k + 1 + i) y / mu a n x := fun i => by
    simp only [h]
    rw [norm_div, norm_coef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmx]
  have hsum : Summable fun i => ‖h i‖ := by
    simp only [nh]; exact (H.summ_tail hy _).div_const _
  have hG : ∀ θ, G h (fun i => n (k + 1 + i)) θ = hi q a n x y θ / mu a n x := fun θ => by
    rw [G, hi, G, ← tsum_div_const]
    exact tsum_congr fun i => by simp only [h]; ring
  have hTT : ∑' i, ‖h i‖ ^ 2 = Q a n k y / mu a n x ^ 2 := by
    rw [Q, ← tsum_div_const]
    exact tsum_congr fun i => by rw [nh, div_pow]
  have hκ : 2 / (v - u) / n (k + 1 + 0) ≤ 4 := by
    have h1 := H.freq.lt_succ k
    have h3 := hJ.half_lt
    rw [← hk] at h3
    rw [div_div, div_le_iff₀ (mul_pos hb (H.freq.pos _)), add_zero]
    nlinarith
  have hκ0 : 0 ≤ 2 / (v - u) / n (k + 1 + 0) :=
    div_nonneg (by positivity) (H.freq.pos _).le
  obtain ⟨m1, m2, m3, m4⟩ := hmom (iv u v) (2 / (v - u)) (decay_iv hJ.lt) (by positivity)
    (fun i => n (k + 1 + i)) h 2 (H.freq.shift (k + 1)) hκ hsum (fun i => by
      rw [nh, div_le_iff₀ hmx]; exact (H.c_le_mu hy _).trans h2)
  have hC4 : C * (2 / (v - u) / n (k + 1 + 0)) ≤ C * 4 := by gcongr
  rw [hTT] at m3 m4
  have hQ0 : 0 ≤ Q a n k y := Core.Q_nonneg k y
  have hz : ‖F a n x θ₀ / mu a n x‖ = Z a n x θ₀ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmx, Z]
  have key := hstep (iv u v) (F a n x θ₀ / mu a n x) (fun θ => F a n y θ / mu a n x)
    (G h fun i => n (k + 1 + i))
    (max ((∑' i, ‖coef a n y i‖) / mu a n x) (∑' i, ‖h i‖)) (mu a n y / mu a n x)
    (Q a n k y / mu a n x ^ 2)
    ((continuous_G (H.summ_coef hy) n).div_const _) (continuous_G hsum _)
    (fun t => le_max_of_le_left (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmx]
      gcongr; exact norm_G_le (H.summ_coef hy) n t))
    (fun t => le_max_of_le_right (norm_G_le hsum _ t)) (by rwa [hz]) ?_
    (m1.trans (by linarith)) (m2.trans (by linarith)) (m3.trans (by linarith))
    (m4.trans (by gcongr; linarith)) (by positivity) ?_ ?_ ?_ ?_
  · rw [hz] at key
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun θ => ?_)) key
    dsimp only
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmx, Z]
    congr 1; field_simp
  · filter_upwards [ae_iv u v] with θ hθ
    have h3 : n k * |θ - θ₀| ≤ 1 := by
      refine le_trans ?_ hJ.le_one
      rw [← hk]
      gcongr
      rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2, hθ₀.1, hθ₀.2]
    have h4 := H.norm_change_le hy hyx.le h2 (H.kap_mul_le hy hyx h2) h3
    rw [hG, ← sub_div, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hmx,
      div_le_iff₀ hmx]
    refine h4.trans ?_
    gcongr; linarith
  · rw [hz, ← hT, div_le_iff₀ (by positivity)]; exact hQ
  · rwa [one_le_div hmx]
  · rwa [div_le_iff₀ hmx]
  · rw [hz, ← hT]
    rcases hc with hc | hc
    · right; rw [hc]; field_simp
    · left; rw [hc]; field_simp

/-- The points at which `Z` is at least `K` below the level `x₀` and at least `Λ` below `y₀`. -/
def big (a : ℕ → ℂ) (n : ℕ → ℝ) (x₀ y₀ K Λ : ℝ) : Set ℝ :=
  {θ | (∀ y, 0 < y → y ≤ x₀ → K ≤ Z a n y θ) ∧ ∀ y, 0 < y → y ≤ y₀ → Λ ≤ Z a n y θ}

/-- Division of an admissible interval into admissible intervals of a later level. -/
lemma exists_partition (H : Core q n a) {x y u v : ℝ} (hy : 0 < y) (h : y ≤ x)
    (hJ : Adm q a n x u v) : ∃ (p : ℕ) (t : ℕ → ℝ), 0 < p ∧ t 0 = u ∧ t p = v ∧
      ∀ i, Adm q a n y (t i) (t (i + 1)) := by
  have hb : 0 < v - u := sub_pos.2 hJ.lt
  have hm : n (kap q a n x) ≤ n (kap q a n y) := H.freq.strictMono.monotone (H.kap_mono hy h)
  set m := n (kap q a n y)
  have hm0 : 0 < m := H.freq.pos _
  have hlen : 1 / 2 < m * (v - u) := hJ.half_lt.trans_le (by gcongr)
  have h1 := Nat.le_ceil (m * (v - u))
  have h2 := Nat.ceil_lt_add_one (by positivity : 0 ≤ m * (v - u))
  set p := ⌈m * (v - u)⌉₊
  have hp : 0 < p := Nat.ceil_pos.2 (by positivity)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  refine ⟨p, fun i => u + i * ((v - u) / p), hp, by simp, by field_simp; ring, fun i => ?_⟩
  have e : u + ((i + 1 : ℕ) : ℝ) * ((v - u) / p) - (u + i * ((v - u) / p)) = (v - u) / p := by
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_pos, e]; positivity
  · rw [e, ← mul_div_assoc, div_le_one hp0]; exact h1
  · rw [e, ← mul_div_assoc, lt_div_iff₀ hp0]
    rcases Nat.lt_or_ge p 2 with h3 | h3
    · have : p = 1 := by omega
      rw [this]; push_cast; linarith
    · have : (2 : ℝ) ≤ p := by exact_mod_cast h3
      linarith

/-- The set `big` has a small proportion in every admissible interval. -/
lemma measure_big_le (hq : 1 < q) : ∃ s₀ : ℝ, 8 ≤ s₀ ∧ ∀ (n : ℕ → ℝ) (a : ℕ → ℂ), Core q n a →
    ∀ x₀ y₀ Λ : ℝ, 0 < x₀ → 0 < y₀ → 8 * gc q ≤ Λ → ∀ (N : ℕ) (x u v θ₀ : ℝ), 0 < x → x ≤ x₀ →
    ∑' k, c a n k y₀ ^ 2 < ∑' k, c a n k x ^ 2 + N * mu a n x₀ ^ 2 → Adm q a n x u v →
    θ₀ ∈ Set.Ioc u v →
    volume.real (big a n x₀ y₀ (s₀ + 8 * gc q) Λ ∩ Set.Ioc u v)
      ≤ (v - u) * U (Z a n x θ₀) / U (Λ - 8 * gc q) := by
  have hg := one_lt_gc hq
  obtain ⟨s₀, hs₀, hstep⟩ := exists_step hq
  refine ⟨s₀, hs₀, ?_⟩
  intro n a H x₀ y₀ Λ hx₀ hy₀ hΛ N
  have hUΛ : 0 < U (Λ - 8 * gc q) := by linarith [one_le_U (Λ - 8 * gc q)]
  set A := big a n x₀ y₀ (s₀ + 8 * gc q) Λ with hA
  have hfin : ∀ u v : ℝ, volume (A ∩ Set.Ioc u v) ≠ ⊤ := fun u v =>
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have near : ∀ {x u v θ θ' : ℝ}, 0 < x → Adm q a n x u v → θ ∈ Set.Ioc u v → θ' ∈ Set.Ioc u v →
      Z a n x θ ≤ Z a n x θ' + 8 * gc q := by
    intro x u v θ θ' hx hJ h1 h2
    refine H.Z_sub_le hx (le_trans ?_ hJ.le_one)
    have := (H.freq.pos (kap q a n x)).le
    gcongr
    rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  -- the levels below `y₀`
  have low : ∀ (x u v θ₀ : ℝ), 0 < x → x ≤ y₀ → Adm q a n x u v → θ₀ ∈ Set.Ioc u v →
      volume.real (A ∩ Set.Ioc u v) ≤ (v - u) * U (Z a n x θ₀) / U (Λ - 8 * gc q) := by
    intro x u v θ₀ hx hxy hJ hθ₀
    have hb : 0 < v - u := sub_pos.2 hJ.lt
    rcases (A ∩ Set.Ioc u v).eq_empty_or_nonempty with h | ⟨θ, h1, h2⟩
    · rw [h, measureReal_empty]
      have := one_le_U (Z a n x θ₀)
      positivity
    · have h3 : Λ - 8 * gc q ≤ Z a n x θ₀ := by
        linarith [h1.2 x hx hxy, near hx hJ h2 hθ₀]
      have h4 := U_mono (by linarith) h3
      calc _ ≤ volume.real (Set.Ioc u v) :=
            measureReal_mono Set.inter_subset_right measure_Ioc_lt_top.ne
        _ = v - u := by rw [Real.volume_real_Ioc_of_le hJ.lt.le]
        _ ≤ _ := by rw [mul_div_assoc]; exact le_mul_of_one_le_right hb.le ((one_le_div hUΛ).2 h4)
  induction N with
  | zero =>
    intro x u v θ₀ hx _ hE hJ hθ₀
    refine low x u v θ₀ hx ?_ hJ hθ₀
    by_contra hc
    push Not at hc
    have s1 : Summable fun k => c a n k x ^ 2 := by simpa using H.summ_sq hx 0
    have s2 : Summable fun k => c a n k y₀ ^ 2 := by simpa using H.summ_sq hy₀ 0
    have := s1.tsum_le_tsum (fun k => by
      have := c_nonneg a n k x; gcongr; exact H.c_anti k hc.le) s2
    simp at hE
    linarith
  | succ N ih =>
    intro x u v θ₀ hx hxx hE hJ hθ₀
    have hb : 0 < v - u := sub_pos.2 hJ.lt
    rcases (A ∩ Set.Ioc u v).eq_empty_or_nonempty with h | ⟨θ, h1, h2⟩
    · rw [h, measureReal_empty]
      have := one_le_U (Z a n x θ₀)
      positivity
    have hs : s₀ ≤ Z a n x θ₀ := by linarith [h1.1 x hx hxx, near hx hJ h2 hθ₀]
    obtain ⟨y, hy, hyx, hen, hint⟩ := hstep n a H x u v θ₀ hx hJ hθ₀ hs
    obtain ⟨p, t, hp, ht0, htp, ht⟩ := exists_partition H hy hyx.le hJ
    have hmu : mu a n x₀ ^ 2 ≤ mu a n x ^ 2 := by
      have := H.mu_pos hx₀
      gcongr; exact H.mu_anti hx hxx
    have hE' : ∑' k, c a n k y₀ ^ 2 < ∑' k, c a n k y ^ 2 + N * mu a n x₀ ^ 2 := by
      push_cast at hE; linarith
    have hcont : Continuous fun θ => U (Z a n y θ) := continuous_U.comp (H.continuous_Z hy)
    have hpiece : ∀ i, volume.real (A ∩ Set.Ioc (t i) (t (i + 1)))
        ≤ (∫ θ in (t i)..(t (i + 1)), U (Z a n y θ)) / U (Λ - 8 * gc q) := by
      intro i
      have hbi : 0 < t (i + 1) - t i := sub_pos.2 (ht i).lt
      have h3 : ∀ θ ∈ Set.Icc (t i) (t (i + 1)), θ ∈ Set.Ioc (t i) (t (i + 1)) →
          volume.real (A ∩ Set.Ioc (t i) (t (i + 1))) * U (Λ - 8 * gc q) / (t (i + 1) - t i)
            ≤ U (Z a n y θ) := by
        intro θ _ hθ
        have := ih y (t i) (t (i + 1)) θ hy (hyx.le.trans hxx) hE' (ht i) hθ
        rw [le_div_iff₀ hUΛ] at this
        rw [div_le_iff₀ hbi]; linarith
      have h4 : ∫ θ in (t i)..(t (i + 1)),
          volume.real (A ∩ Set.Ioc (t i) (t (i + 1))) * U (Λ - 8 * gc q) / (t (i + 1) - t i)
          ≤ ∫ θ in (t i)..(t (i + 1)), U (Z a n y θ) := by
        rw [intervalIntegral.integral_of_le (ht i).lt.le,
          intervalIntegral.integral_of_le (ht i).lt.le]
        refine setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne)
          (hcont.integrableOn_Ioc) measurableSet_Ioc fun θ hθ => h3 θ ⟨hθ.1.le, hθ.2⟩ hθ
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_div_cancel₀ _ hbi.ne'] at h4
      rwa [le_div_iff₀ hUΛ]
    have hcover : A ∩ Set.Ioc u v ⊆ ⋃ i ∈ range p, A ∩ Set.Ioc (t i) (t (i + 1)) := by
      rintro θ ⟨hθA, hθ⟩
      have hex : ∃ j, θ ≤ t j := ⟨p, by rw [htp]; exact hθ.2⟩
      classical
      have hj := Nat.find_spec hex
      have hj0 : Nat.find hex ≠ 0 := fun h => by
        rw [h, ht0] at hj; exact absurd hθ.1 (not_lt.2 hj)
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_one_of_ne_zero hj0
      have hle : Nat.find hex ≤ p := Nat.find_min' hex (by rw [htp]; exact hθ.2)
      have hlt := Nat.find_min hex (m := i) (by omega)
      rw [hi] at hj
      exact Set.mem_biUnion (mem_range.2 (by omega : i < p)) ⟨hθA, not_le.1 hlt, hj⟩
    have hfin' : ∀ i ∈ range p, volume (A ∩ Set.Ioc (t i) (t (i + 1))) ≠ ⊤ := fun i _ => hfin _ _
    calc _ ≤ volume.real (⋃ i ∈ range p, A ∩ Set.Ioc (t i) (t (i + 1))) :=
          measureReal_mono hcover ((measure_biUnion_finset_le _ _).trans_lt
            (ENNReal.sum_lt_top.2 fun i hi => (hfin' i hi).lt_top)).ne
      _ ≤ ∑ i ∈ range p, volume.real (A ∩ Set.Ioc (t i) (t (i + 1))) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ range p, (∫ θ in (t i)..(t (i + 1)), U (Z a n y θ)) / U (Λ - 8 * gc q) :=
          sum_le_sum fun i _ => hpiece i
      _ = (∫ θ in u..v, U (Z a n y θ)) / U (Λ - 8 * gc q) := by
          rw [← sum_div, intervalIntegral.sum_integral_adjacent_intervals
            fun i _ => hcont.intervalIntegrable _ _, ht0, htp]
      _ ≤ _ := by
          rw [integral_iv hJ.lt, smul_eq_mul, ← intervalIntegral.integral_of_le hJ.lt.le,
            inv_mul_le_iff₀ hb] at hint
          gcongr

/-- The statement (8): the lower limit of `Z` is finite almost everywhere. -/
theorem ae_not_tendsto (hq : 1 < q) (H : Core q n a) :
    ∀ᵐ θ : ℝ, ¬ Tendsto (fun x => Z a n x θ) (𝓝[>] 0) atTop := by
  have hg := one_lt_gc hq
  obtain ⟨s₀, hs₀, hbig⟩ := measure_big_le hq
  let D : ℕ → Set ℝ := fun j => {θ | Tendsto (fun x => Z a n x θ) (𝓝[>] 0) atTop ∧
    ∀ y, 0 < y → y ≤ 1 / ((j : ℝ) + 1) → s₀ + 8 * gc q ≤ Z a n y θ}
  have hsub : {θ | ¬¬ Tendsto (fun x => Z a n x θ) (𝓝[>] 0) atTop} ⊆ ⋃ j, D j := by
    intro θ hθ
    have hθ : Tendsto (fun x => Z a n x θ) (𝓝[>] 0) atTop := not_not.1 hθ
    obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1
      (hθ.eventually_ge_atTop (s₀ + 8 * gc q))
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show 0 < δ from hδ)
    exact Set.mem_iUnion.2 ⟨j, hθ, fun y h1 h2 => h ⟨h1, h2.trans hj.le⟩⟩
  refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℝ, x₀ = 1 / ((j : ℝ) + 1) := ⟨_, rfl⟩
  have hx0 : 0 < x₀ := by rw [hx₀]; positivity
  set m := n (kap q a n x₀) with hm
  have hm0 : 0 < m := H.freq.pos _
  refine measure_null_of_locally_null _ fun θ _ =>
    ⟨D j ∩ Set.Ioc (θ - 1 / (2 * m)) (θ + 1 / (2 * m)),
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      (Ioc_mem_nhds (by linarith [show 0 < 1 / (2 * m) by positivity])
        (by linarith [show 0 < 1 / (2 * m) by positivity]))), ?_⟩
  set u := θ - 1 / (2 * m) with hu
  set v := θ + 1 / (2 * m) with hv
  have huv : m * (v - u) = 1 := by rw [hu, hv]; field_simp; ring
  have hlt : u < v := by
    have : 0 < 1 / (2 * m) := by positivity
    linarith
  have hJ : Adm q a n x₀ u v := ⟨hlt, by rw [← hm, huv], by rw [← hm, huv]; norm_num⟩
  have hb : 0 < v - u := sub_pos.2 hlt
  -- the bound for every `Λ`
  have key : ∀ Λ, 8 * gc q ≤ Λ → volume (D j ∩ Set.Ioc u v)
      ≤ ENNReal.ofReal ((v - u) * U (Z a n x₀ v) / U (Λ - 8 * gc q)) := by
    intro Λ hΛ
    let E : ℕ → Set ℝ := fun i =>
      big a n x₀ (1 / ((i : ℝ) + 1)) (s₀ + 8 * gc q) Λ ∩ Set.Ioc u v
    have hE : Monotone E := by
      intro i i' hi θ' hθ'
      refine ⟨⟨hθ'.1.1, fun y h1 h2 => hθ'.1.2 y h1 (h2.trans ?_)⟩, hθ'.2⟩
      gcongr
    have hsub : D j ∩ Set.Ioc u v ⊆ ⋃ i, E i := by
      rintro θ' ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h1.eventually_ge_atTop Λ)
      obtain ⟨i, hi⟩ := exists_nat_one_div_lt (show 0 < δ from hδ)
      exact Set.mem_iUnion.2 ⟨i, ⟨by rwa [hx₀], fun y h4 h5 => h ⟨h4, h5.trans hi.le⟩⟩, h3⟩
    refine (measure_mono hsub).trans ?_
    rw [hE.measure_iUnion]
    refine iSup_le fun i => ?_
    have hy : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have hmx := H.mu_pos hx0
    obtain ⟨N, hN⟩ := exists_nat_gt ((∑' k, c a n k (1 / ((i : ℝ) + 1)) ^ 2) / mu a n x₀ ^ 2)
    rw [div_lt_iff₀ (by positivity)] at hN
    have h0 : 0 ≤ ∑' k, c a n k x₀ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
    have := hbig n a H x₀ (1 / ((i : ℝ) + 1)) Λ hx0 hy hΛ N x₀ u v v hx0 le_rfl (by linarith) hJ
      ⟨hlt, le_rfl⟩
    rw [← ofReal_measureReal
      ((measure_mono Set.inter_subset_right).trans_lt (measure_Ioc_lt_top (a := u) (b := v))).ne]
    exact ENNReal.ofReal_le_ofReal this
  have hlim : Tendsto (fun Λ : ℝ => ENNReal.ofReal ((v - u) * U (Z a n x₀ v) / U (Λ - 8 * gc q)))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Tendsto.div_atTop tendsto_const_nhds ?_)
    exact tendsto_U.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
  exact le_antisymm (ge_of_tendsto hlim (eventually_atTop.2 ⟨8 * gc q, key⟩)) bot_le

end HadamardGapLowerGrowth
