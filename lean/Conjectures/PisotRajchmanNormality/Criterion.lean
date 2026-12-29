import Conjectures.PisotRajchmanNormality.Mixing
import Conjectures.PisotRajchmanNormality.Pisot
import Conjectures.PisotRajchmanNormality.Slab
import Conjectures.PisotRajchmanNormality.Phase

/-!
# The product criterion

For Pisot numbers `b i`, not assumed distinct, and arbitrary real starting points `y i`, joint
equidistribution of the greedy orbits for the product of the Rényi–Parry probabilities is
equivalent to Haar equidistribution of the vectors `b i ^ n y i (1, b i, …, b i ^ (d i - 1))` on
the product of the tori.
-/

open MeasureTheory Filter Topology Finset Set
open scoped ENNReal BoundedContinuousFunction

namespace PisotRajchmanNormality

variable {ι : Type*}

/-- The orbits of the starting points `y i` under the greedy maps in the bases `b i`. -/
noncomputable def greedySeq (b y : ι → ℝ) (n : ℕ) : ι → ℝ := fun i => (greedy (b i))^[n] (y i)

/-- The index set of the product of the tori of dimensions `deg (b i)`. -/
abbrev TorusIndex (b : ι → ℝ) : Type _ := Σ i, Fin (deg (b i))

/-- The vectors `(b i ^ n y i v(b i) mod 1)_i` with `v(b) = (1, b, …, b^(d-1))`. -/
noncomputable def torusSeq (b y : ι → ℝ) (n : ℕ) : UnitAddTorus (TorusIndex b) :=
  fun p => ((b p.1 ^ n * y p.1 * b p.1 ^ (p.2 : ℕ) : ℝ) : UnitAddCircle)

/-- The digit removed at time `n + 1`. -/
noncomputable def digit (b y : ℝ) (n : ℕ) : ℤ := ⌊b * (greedy b)^[n] y⌋

lemma iterate_succ_eq (b y : ℝ) (n : ℕ) :
    (greedy b)^[n + 1] y = b * (greedy b)^[n] y - digit b y n := by
  rw [Function.iterate_succ_apply']; rfl

lemma expansion (b y : ℝ) (n : ℕ) :
    b ^ n * y = (greedy b)^[n] y + ∑ j ∈ range n, digit b y j * b ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_eq, pow_succ, mul_right_comm, ih, sum_range_succ, add_mul, sum_mul]
    have : ∀ j ∈ range n, (digit b y j : ℝ) * b ^ (n - 1 - j) * b
        = digit b y j * b ^ (n + 1 - 1 - j) := by
      intro j hj
      have : n + 1 - 1 - j = n - 1 - j + 1 := by have := Finset.mem_range.1 hj; omega
      rw [this, pow_succ, mul_assoc]
    rw [sum_congr rfl this]
    simp; ring

lemma abs_iterate_le (b y : ℝ) (n : ℕ) : |(greedy b)^[n] y| ≤ |y| + 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := iterate_greedy_mem' b y (Nat.le_add_left 1 n)
    rw [abs_of_nonneg h.1]
    linarith [h.2, abs_nonneg y]

lemma abs_digit_le {b : ℝ} (hb : 1 < b) (y : ℝ) (n : ℕ) :
    |(digit b y n : ℝ)| ≤ b * (|y| + 1) + 1 := by
  have h1 := iterate_succ_eq b y n
  have h2 := iterate_greedy_mem' b y (Nat.le_add_left 1 n)
  have h3 := abs_iterate_le b y n
  have h4 : (digit b y n : ℝ) = b * (greedy b)^[n] y - (greedy b)^[n + 1] y := by linarith
  rw [h4]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_pos (by linarith : 0 < b), abs_of_nonneg h2.1]
  gcongr
  exact h2.2.le

/-- The trace decomposition: up to integers, `b^(n+L) y v(b)` equals `b^L T^n(y) v(b)` minus an
error `e n L` of size `O(ρ^L)` that lies in the kernel of a fixed functional `g` with
`g (v(b)) = 1`. -/
theorem trace_decomposition {b : ℝ} (hb : IsPisot b) (y : ℝ) :
    ∃ (g : Fin (deg b) → ℝ) (B ρ : ℝ) (e : ℕ → ℕ → Fin (deg b) → ℝ)
      (z : ℕ → ℕ → Fin (deg b) → ℤ), 0 ≤ B ∧ 0 < ρ ∧ ρ < 1 ∧ ∑ l, g l * b ^ (l : ℕ) = 1 ∧
      (∀ n L (l : Fin (deg b)), b ^ (n + L) * y * b ^ (l : ℕ)
        = b ^ L * (greedy b)^[n] y * b ^ (l : ℕ) - e n L l + z n L l) ∧
      (∀ n L l, |e n L l| ≤ B * ρ ^ L) ∧ ∀ n L, ∑ l, g l * e n L l = 0 := by
  obtain ⟨t, C, ρ, g, hC, hρ0, hρ1, h1, h2, h3⟩ := hb.traces
  set A := b * (|y| + 1) + 1
  have hb1 := hb.2.1
  have hA : 0 ≤ A := by positivity
  refine ⟨g, A * C * (1 - ρ)⁻¹, ρ,
    fun n L l => ∑ j ∈ range n, digit b y j *
      ((t (n - 1 - j + L + l) : ℝ) - b ^ (n - 1 - j + L + (l : ℕ))),
    fun n L l => ∑ j ∈ range n, digit b y j * t (n - 1 - j + L + l),
    by have : 0 < 1 - ρ := by linarith
       positivity, hρ0, hρ1, h3, ?_, ?_, ?_⟩
  · intro n L l
    have e1 : b ^ (n + L) * y * b ^ (l : ℕ) = b ^ L * (b ^ n * y) * b ^ (l : ℕ) := by
      rw [pow_add]; ring
    rw [e1, expansion b y n]
    push_cast
    simp only [mul_sub, sum_sub_distrib, mul_add, add_mul]
    rw [mul_sum, sum_mul]
    have : ∑ j ∈ range n, b ^ L * ((digit b y j : ℝ) * b ^ (n - 1 - j)) * b ^ (l : ℕ)
        = ∑ j ∈ range n, (digit b y j : ℝ) * b ^ (n - 1 - j + L + (l : ℕ)) :=
      sum_congr rfl fun j _ => by rw [pow_add, pow_add]; ring
    rw [this]; ring
  · intro n L l
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ j ∈ range n, |(digit b y j : ℝ) *
        ((t (n - 1 - j + L + l) : ℝ) - b ^ (n - 1 - j + L + (l : ℕ)))|
        ≤ A * C * ρ ^ L * ρ ^ (n - 1 - j) := by
      intro j _
      rw [abs_mul]
      calc _ ≤ A * (C * ρ ^ (n - 1 - j + L + (l : ℕ))) := by
            gcongr
            · exact abs_digit_le hb1 y j
            · exact h1 _
        _ ≤ A * (C * ρ ^ (n - 1 - j + L)) := by
            gcongr ?_ * (?_ * ?_)
            exact pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_add_right _ _)
        _ = _ := by rw [pow_add]; ring
    refine (sum_le_sum hle).trans ?_
    rw [← mul_sum, sum_range_reflect (fun j => ρ ^ j) n]
    have h4 : ∑ j ∈ range n, ρ ^ j ≤ (1 - ρ)⁻¹ := by
      rw [← tsum_geometric_of_lt_one hρ0.le hρ1]
      exact (summable_geometric_of_lt_one hρ0.le hρ1).sum_le_tsum _ fun _ _ => by positivity
    calc _ ≤ A * C * ρ ^ L * (1 - ρ)⁻¹ := by gcongr
      _ = _ := by ring
  · intro n L
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have := h2 (n - 1 - j + L)
    calc _ = (digit b y j : ℝ) * ∑ l, g l *
          ((t (n - 1 - j + L + l) : ℝ) - b ^ (n - 1 - j + L + (l : ℕ))) := by
          rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
      _ = 0 := by rw [this, mul_zero]

variable [Fintype ι]

/-- The Fourier transform of the Rényi–Parry probability tends to zero along the powers of the
base. -/
lemma tendsto_fourier_parry {b : ℝ} (hb : 1 < b) {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun L : ℕ => ∫ u, ex (b ^ L * c * u) ∂(parry b)) atTop (𝓝 0) := by
  have hm := one_le_mass hb
  have h1 := tendsto_integral_ex_mul
    ((Set.Icc (0 : ℝ) 1).indicator fun x => parryDensity b x / mass b)
  have h2 : Tendsto (fun L : ℕ => b ^ L * c) atTop (cocompact ℝ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    have := (tendsto_pow_atTop_atTop_of_one_lt hb).atTop_mul_const (abs_pos.2 hc)
    refine this.congr fun L => ?_
    rw [norm_mul, norm_pow, Real.norm_of_nonneg (by linarith : 0 ≤ b), Real.norm_eq_abs]
  refine (h1.comp h2).congr fun L => ?_
  simp only [Function.comp]
  rw [parry, integral_withDensity_eq_integral_toReal_smul, integral_parryDensity hb,
    ← integral_indicator measurableSet_Icc]
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [Set.indicator_of_mem hx]
      rw [ENNReal.toReal_ofReal (div_nonneg (parryDensity_nonneg hb x) (by linarith)), mul_comm,
        Complex.real_smul]
    · simp only [Set.indicator_of_notMem hx]; simp
  · exact ((measurable_parryDensity b).div_const _).ennreal_ofReal
  · exact ae_of_all _ fun x => ENNReal.ofReal_lt_top

lemma mFourier_torusSeq (b y : ι → ℝ) (k : TorusIndex b → ℤ) (n : ℕ) :
    UnitAddTorus.mFourier k (torusSeq b y n)
      = ex (∑ i, ∑ l, (k ⟨i, l⟩ : ℝ) * (b i ^ n * y i * b i ^ (l : ℕ))) := by
  unfold torusSeq
  rw [mFourier_coe k fun p => b p.1 ^ n * y p.1 * b p.1 ^ (p.2 : ℕ), Fintype.sum_sigma]

/-- From the greedy orbits to the powers. -/
theorem torus_of_greedy {b : ι → ℝ} (hb : ∀ i, IsPisot (b i)) {y : ι → ℝ}
    (h : Equidistributes (greedySeq b y) (parryPi b)) :
    Equidistributes (torusSeq b y) volume := by
  classical
  have hP := isProbabilityMeasure_parryPi fun i => (hb i).2.1
  have hPi := fun i => isProbabilityMeasure_parry (hb i).2.1
  rw [equidistributes_torus_iff]
  intro k hk
  choose g B ρ e z hB hρ0 hρ1 hg hdec he hge using fun i => trace_decomposition (hb i) (y i)
  set c : ι → ℝ := fun i => ∑ l, (k ⟨i, l⟩ : ℝ) * b i ^ (l : ℕ) with hc
  -- the error of the truncated expansion
  set δ : ℕ → ℝ := fun L => 2 * Real.pi * ∑ i, ∑ l, |(k ⟨i, l⟩ : ℝ)| * (B i * ρ i ^ L) with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    have : Tendsto δ atTop (𝓝 (2 * Real.pi * ∑ i, ∑ l, |(k ⟨i, l⟩ : ℝ)| * (B i * 0))) := by
      refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => ?_)
      exact ((tendsto_pow_atTop_nhds_zero_of_lt_one (hρ0 i).le (hρ1 i)).const_mul _).const_mul _
    simpa using this
  have hcomp : ∀ n L, ‖UnitAddTorus.mFourier k (torusSeq b y (n + L))
      - ex (∑ i, b i ^ L * c i * greedySeq b y n i)‖ ≤ δ L := by
    intro n L
    have e1 : ∑ i, ∑ l, (k ⟨i, l⟩ : ℝ) * (b i ^ (n + L) * y i * b i ^ (l : ℕ))
        = ∑ i, b i ^ L * c i * greedySeq b y n i - ∑ i, ∑ l, (k ⟨i, l⟩ : ℝ) * e i n L l
          + ((∑ i, ∑ l, k ⟨i, l⟩ * z i n L l : ℤ) : ℝ) := by
      push_cast
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      simp only [hdec, hc, greedySeq]
      rw [mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun l _ => by ring
    rw [mFourier_torusSeq, e1, ex_add_int]
    refine (norm_ex_sub_le _ _).trans ?_
    rw [sub_sub_cancel_left, abs_neg, hδ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (he i n L l) (abs_nonneg _)
  set J : ℕ → ℂ := fun L => ∫ x, ex (∑ i, b i ^ L * c i * x i) ∂(parryPi b) with hJ
  have hJ0 : Tendsto J atTop (𝓝 0) := by
    have e1 : ∀ L, J L = ∏ i, ∫ u, ex (b i ^ L * c i * u) ∂(parry (b i)) := by
      intro L
      rw [hJ]
      simp only [ex_sum]
      exact integral_fintype_prod_eq_prod (fun i u => ex (b i ^ L * c i * u))
    obtain ⟨⟨i₀, l₀⟩, hkl⟩ := Function.ne_iff.1 hk
    have hci : c i₀ ≠ 0 := sum_ne_zero (b i₀) (k := fun l => k ⟨i₀, l⟩)
      (fun h0 => hkl (congrFun h0 l₀))
    refine squeeze_zero_norm (fun L => ?_)
      (tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_fourier_parry (hb i₀).2.1 hci))
    rw [e1, ← mul_prod_erase _ _ (Finset.mem_univ i₀), norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) ?_
    rw [norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun u => by simp)).trans ?_
    simp
  have havg : ∀ L, Tendsto (avg fun n => ex (∑ i, b i ^ L * c i * greedySeq b y n i)) atTop
      (𝓝 (J L)) := fun L =>
    h.complex (f := fun x => ex (∑ i, b i ^ L * c i * x i)) (by fun_prop) (C := 1) (by simp)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL1, hL2⟩ : ∃ L, δ L < ε / 4 ∧ ‖J L‖ < ε / 4 := ((hδ0.eventually (gt_mem_nhds (by positivity : 0 < ε / 4))).and
    (hJ0.norm.eventually (gt_mem_nhds (by simpa using (by positivity : 0 < ε / 4))))).exists
  have hsh := tendsto_avg_shift_sub (a := fun n => UnitAddTorus.mFourier k (torusSeq b y n))
    (C := 1) (fun n => ((UnitAddTorus.mFourier k).norm_coe_le_norm _).trans
      UnitAddTorus.mFourier_norm.le) L
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (havg L) (ε / 4) (by positivity)
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 hsh (ε / 4) (by positivity)
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have h1 := hN1 N ((le_max_left _ _).trans hN)
  have h2 := hN2 N ((le_max_right _ _).trans hN)
  have h3 : ‖avg (fun n => UnitAddTorus.mFourier k (torusSeq b y (n + L))) N
      - avg (fun n => ex (∑ i, b i ^ L * c i * greedySeq b y n i)) N‖ ≤ δ L := by
    rw [← avg_sub]
    exact norm_avg_le_const ((norm_nonneg _).trans (hcomp 0 L)) (fun n _ => hcomp n L) N
  rw [dist_eq_norm] at h1
  rw [dist_zero_right] at h2 ⊢
  set a := avg (fun n => UnitAddTorus.mFourier k (torusSeq b y n)) N
  set a' := avg (fun n => UnitAddTorus.mFourier k (torusSeq b y (n + L))) N
  set a'' := avg (fun n => ex (∑ i, b i ^ L * c i * greedySeq b y n i)) N
  calc ‖a‖ = ‖(a' - a'') + (a'' - J L) + J L - (a' - a)‖ := by congr 1; ring
    _ ≤ ‖a' - a''‖ + ‖a'' - J L‖ + ‖J L‖ + ‖a' - a‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add₃_le)
    _ < ε := by linarith

omit [Fintype ι] in
lemma prodGreedy_greedySeq (b y : ι → ℝ) (n : ℕ) :
    prodGreedy b (greedySeq b y n) = greedySeq b y (n + 1) :=
  funext fun i => by simp only [prodGreedy, greedySeq, Function.iterate_succ_apply']

lemma continuousAt_prodGreedy {b : ι → ℝ} (hb : ∀ i, 1 < b i) :
    ∀ᵐ x : ι → ℝ, ContinuousAt (prodGreedy b) x := by
  have h1 : ∀ i, ∀ᵐ x : ι → ℝ, x i ∉ Set.range fun m : ℤ => (m : ℝ) / b i := by
    intro i
    have h2 : ∀ᵐ t : ℝ, t ∉ Set.range fun m : ℤ => (m : ℝ) / b i :=
      measure_eq_zero_iff_ae_notMem.1 ((Set.countable_range _).measure_zero volume)
    exact (Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure ℝ)) i).ae h2
  filter_upwards [ae_all_iff.2 h1] with x hx
  refine continuousAt_pi.2 fun i => ?_
  have h3 : ContinuousAt (greedy (b i)) (x i) := by
    have h4 : ∀ m : ℤ, b i * x i ≠ m := fun m hm => hx i ⟨m, by
      have : b i ≠ 0 := by linarith [hb i]
      simp only
      rw [← hm]; field_simp⟩
    have h5 : ContinuousAt (Int.fract : ℝ → ℝ) (b i * x i) := continuousAt_fract (h4 _)
    exact ContinuousAt.comp (f := fun t => b i * t) h5 (by fun_prop)
  exact ContinuousAt.comp (f := fun z : ι → ℝ => z i) h3 (continuous_apply i).continuousAt

/-- Frequencies of a closed set of greedy vectors are controlled by its volume, when the powers
equidistribute on the torus. -/
lemma exists_volume_bound {b : ι → ℝ} (hb : ∀ i, IsPisot (b i)) {y : ι → ℝ}
    (h : Equidistributes (torusSeq b y) volume) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : Set (ι → ℝ), IsClosed F →
      limsup (fun N => emp (greedySeq b y) N F) atTop ≤ C * volume F := by
  classical
  choose g B ρ e z hB hρ0 hρ1 hg hdec he hge using fun i => trace_decomposition (hb i) (y i)
  let l : (TorusIndex b → ℝ) → (ι → ℝ) := fun p i => ∑ j, g i j * p ⟨i, j⟩
  let V : (ι → ℝ) → (TorusIndex b → ℝ) := fun τ p => τ p.1 * b p.1 ^ (p.2 : ℕ)
  have hl : Continuous l := by fun_prop
  have hV : Continuous V := by fun_prop
  have hlV : ∀ p τ, l (p - V τ) = l p - τ := by
    intro p τ
    funext i
    simp only [l, V, Pi.sub_apply, mul_sub, sum_sub_distrib]
    congr 1
    calc _ = τ i * ∑ j, g i j * b i ^ (j : ℕ) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = τ i := by rw [hg, mul_one]
  -- the lifts of the torus points
  let Y : ℕ → (TorusIndex b → ℝ) := fun n p =>
    greedySeq b y n p.1 * b p.1 ^ (p.2 : ℕ) - e p.1 n 0 p.2
  have hY : ∀ n, toTorus (Y n) = torusSeq b y n := by
    intro n
    funext p
    simp only [toTorus, torusSeq, Y]
    have h1 := hdec p.1 n 0 p.2
    simp only [add_zero, pow_zero, one_mul] at h1
    rw [h1, QuotientAddGroup.eq_iff_sub_mem]
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨-z p.1 n 0 p.2, ?_⟩
    simp only [zsmul_eq_mul, mul_one]
    push_cast; simp only [greedySeq]; ring
  have hlY : ∀ n, l (Y n) = greedySeq b y n := by
    intro n
    funext i
    simp only [l, Y, mul_sub, sum_sub_distrib, hge, sub_zero]
    calc _ = greedySeq b y n i * ∑ j, g i j * b i ^ (j : ℕ) := by
          rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      _ = _ := by rw [hg, mul_one]
  obtain ⟨R, hR⟩ : ∃ R : ℝ, ∀ n p, |Y n p| ≤ R := by
    refine ⟨∑ p : TorusIndex b, ((|y p.1| + 1) * b p.1 ^ (p.2 : ℕ) + B p.1), fun n p => ?_⟩
    have hb0 : ∀ i, 0 < b i := fun i => by linarith [(hb i).2.1]
    have h1 : |Y n p| ≤ (|y p.1| + 1) * b p.1 ^ (p.2 : ℕ) + B p.1 := by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos (pow_pos (hb0 p.1) _)]
        exact mul_le_mul_of_nonneg_right (abs_iterate_le _ _ _) (pow_pos (hb0 p.1) _).le
      · simpa using he p.1 n 0 p.2
    refine h1.trans (single_le_sum (f := fun p : TorusIndex b =>
      (|y p.1| + 1) * b p.1 ^ (p.2 : ℕ) + B p.1) (fun q _ => ?_) (Finset.mem_univ p))
    have := hB q.1; have := pow_pos (hb0 q.1) (q.2 : ℕ)
    positivity
  obtain ⟨C, hC, hvol⟩ := volume_slab_le hl hV hlV R
  refine ⟨C, hC, fun F hF => ?_⟩
  have hSc : IsCompact (toTorus '' slab l R F) :=
    (isCompact_slab hl R hF).image continuous_toTorus
  have h1 : ∀ N, emp (greedySeq b y) N F ≤ emp (torusSeq b y) N (toTorus '' slab l R F) := by
    intro N
    simp only [emp, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    gcongr with n _
    rw [Measure.dirac_apply' _ hF.measurableSet, Measure.dirac_apply' _ hSc.isClosed.measurableSet]
    by_cases hn : greedySeq b y n ∈ F
    · have : torusSeq b y n ∈ toTorus '' slab l R F :=
        ⟨Y n, ⟨by rw [hlY]; exact hn, hR n⟩, hY n⟩
      simp [hn, this]
    · simp [hn]
  have h2 := (equidistributes_iff (P := ⟨volume, inferInstance⟩)).1 h
  calc _ ≤ limsup (fun N => emp (torusSeq b y) N (toTorus '' slab l R F)) atTop :=
        limsup_le_limsup (Eventually.of_forall h1)
    _ ≤ volume (toTorus '' slab l R F) :=
        ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h2 hSc.isClosed
    _ ≤ volume (slab l R F) := volume_image_toTorus_le hSc.isClosed.measurableSet
    _ ≤ _ := hvol F hF

/-- From the powers to the greedy orbits. -/
theorem greedy_of_torus {b : ι → ℝ} (hb : ∀ i, IsPisot (b i)) {y : ι → ℝ}
    (h : Equidistributes (torusSeq b y) volume) :
    Equidistributes (greedySeq b y) (parryPi b) := by
  classical
  have hb1 : ∀ i, 1 < b i := fun i => (hb i).2.1
  have hP := isProbabilityMeasure_parryPi hb1
  obtain ⟨C, hC, hvol⟩ := exists_volume_bound hb h
  refine (equidistributes_iff (P := ⟨parryPi b, hP⟩)).2 (tendsto_of_subseq_tendsto fun ns hns => ?_)
  set Q : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 with hQ
  have hQc : IsCompact Q := isCompact_univ_pi fun _ => isCompact_Icc
  have hempQ : ∀ N, emp (greedySeq b y) N Qᶜ = 0 := emp_eq_one hQc.isClosed.measurableSet
    fun n hn i _ => ⟨(iterate_greedy_mem' _ _ hn).1, (iterate_greedy_mem' _ _ hn).2.le⟩
  have hcomp : IsCompact (closure (Set.range (empP (greedySeq b y)))) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    refine fun ε _ => ⟨Q, hQc, ?_⟩
    rintro _ ⟨_, ⟨N, rfl⟩, rfl⟩
    change emp (greedySeq b y) N Qᶜ ≤ ε
    rw [hempQ]; exact bot_le
  obtain ⟨ν, -, ms, hms, hν⟩ := hcomp.tendsto_subseq (x := fun n => empP (greedySeq b y) (ns n))
    fun n => subset_closure ⟨_, rfl⟩
  have hsub : Tendsto (fun k => ns (ms k)) atTop atTop := hns.comp hms.tendsto_atTop
  refine ⟨ms, ?_⟩
  have hν' : Tendsto (fun k => empP (greedySeq b y) (ns (ms k))) atTop (𝓝 ν) := hν
  -- the limit is absolutely continuous
  have hopen : ∀ U : Set (ι → ℝ), IsOpen U → (ν : Measure (ι → ℝ)) U ≤ C * volume (closure U) := by
    intro U hU
    calc _ ≤ liminf (fun k => emp (greedySeq b y) (ns (ms k)) U) atTop :=
          ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν' hU
      _ ≤ limsup (fun k => emp (greedySeq b y) (ns (ms k)) (closure U)) atTop :=
          (liminf_le_limsup).trans (limsup_le_limsup (Eventually.of_forall fun k =>
            measure_mono subset_closure))
      _ ≤ limsup (fun N => emp (greedySeq b y) N (closure U)) atTop :=
          limsup_le_limsup_of_le (u := fun N => emp (greedySeq b y) N (closure U)) hsub
      _ ≤ _ := hvol _ isClosed_closure
  have hcompact : ∀ K : Set (ι → ℝ), IsCompact K → (ν : Measure (ι → ℝ)) K ≤ C * volume K := by
    intro K hK
    have h1 : Tendsto (fun r : ℝ => C * volume (Metric.cthickening r K)) (𝓝[>] 0)
        (𝓝 (C * volume K)) :=
      (ENNReal.Tendsto.const_mul (tendsto_measure_cthickening_of_isCompact hK) (Or.inr hC)).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    calc _ ≤ (ν : Measure (ι → ℝ)) (Metric.thickening r K) :=
          measure_mono (Metric.self_subset_thickening hr K)
      _ ≤ _ := hopen _ Metric.isOpen_thickening
      _ ≤ _ := by gcongr; exact Metric.closure_thickening_subset_cthickening r K
  have hac : (ν : Measure (ι → ℝ)) ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [hs.measure_eq_iSup_isCompact]
    simp only [ENNReal.iSup_eq_zero]
    intro K hK hKc
    have := hcompact K hKc
    rwa [measure_mono_null hK h0, mul_zero, nonpos_iff_eq_zero] at this
  have hνQ : (ν : Measure (ι → ℝ)) Qᶜ = 0 := by
    have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hν' hQc.isClosed.isOpen_compl
    have h2 : ∀ k, ((empP (greedySeq b y) (ns (ms k)) : ProbabilityMeasure (ι → ℝ)) :
        Measure (ι → ℝ)) Qᶜ = 0 := fun k => hempQ _
    simpa [h2] using h1
  have hac' : (ν : Measure (ι → ℝ)) ≪ cubeVol ι := by
    rw [cubeVol_eq]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
    rw [Measure.restrict_apply hs] at h0
    have h1 := hac h0
    refine measure_mono_null (t := (s ∩ Q) ∪ Qᶜ) (fun x hx => ?_) (measure_union_null h1 hνQ)
    by_cases hxQ : x ∈ Q
    · exact Or.inl ⟨hx, hxQ⟩
    · exact Or.inr hxQ
  -- the limit is invariant
  have hinv : (ν : Measure (ι → ℝ)).map (prodGreedy b) = ν := by
    have hTm := measurable_prodGreedy b
    have h1 := tendsto_map_of_ae_continuousAt hν' hTm (hac.ae_le (continuousAt_prodGreedy hb1))
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun G => ?_
    have h2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h1 G
    have h3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hν' G
    have h4 := (tendsto_avg_shift_sub (a := fun n => G (greedySeq b y n)) (C := ‖G‖)
      (fun n => G.norm_coe_le_norm _) 1).comp ((tendsto_add_atTop_nat 1).comp hsub)
    have h5 := h3.add h4
    rw [add_zero] at h5
    refine tendsto_nhds_unique h2 (h5.congr fun k => ?_)
    change ∫ x, G x ∂(emp (greedySeq b y) (ns (ms k)))
      + (avg (fun n => G (greedySeq b y (n + 1))) (ns (ms k) + 1)
        - avg (fun n => G (greedySeq b y n)) (ns (ms k) + 1))
      = ∫ x, G x ∂((emp (greedySeq b y) (ns (ms k))).map (prodGreedy b))
    rw [emp_map hTm, integral_emp G.continuous.stronglyMeasurable,
      integral_emp G.continuous.stronglyMeasurable]
    simp only [prodGreedy_greedySeq]
    ring
  have : ν = ⟨parryPi b, hP⟩ := Subtype.ext (@eq_parryPi _ _ _ hb1 ν.1 ν.2 hac' hinv)
  rw [← this]
  exact hν'

/-- **The product criterion.** For Pisot numbers `b i` and arbitrary real starting points `y i`
the greedy vectors `(T_{b i}^n (y i))_i` equidistribute for the product of the Rényi–Parry
probabilities if and only if the vectors `(b i ^ n y i (1, b i, …, b i ^ (d i - 1)) mod 1)_i`
equidistribute for Haar probability on the product of the tori. -/
theorem product_criterion {b : ι → ℝ} (hb : ∀ i, IsPisot (b i)) (y : ι → ℝ) :
    Equidistributes (greedySeq b y) (parryPi b) ↔ Equidistributes (torusSeq b y) volume :=
  ⟨torus_of_greedy hb, greedy_of_torus hb⟩

/-- Replacing the starting points by their fractional parts does not change equidistribution. -/
theorem greedySeq_fract_iff {b : ι → ℝ} (hb : ∀ i, IsPisot (b i)) (y : ι → ℝ) :
    Equidistributes (greedySeq b fun i => Int.fract (y i)) (parryPi b)
      ↔ Equidistributes (greedySeq b y) (parryPi b) := by
  rw [product_criterion hb, product_criterion hb, equidistributes_torus_iff,
    equidistributes_torus_iff]
  refine forall_congr' fun k => forall_congr' fun _ => ?_
  choose t C ρ g hC hρ0 hρ1 h1 h2 h3 using fun i => (hb i).traces
  have key : Tendsto (fun n => UnitAddTorus.mFourier k (torusSeq b (fun i => Int.fract (y i)) n)
      - UnitAddTorus.mFourier k (torusSeq b y n)) atTop (𝓝 0) := by
    set δ : ℕ → ℝ := fun n => ∑ i, ∑ l, (k ⟨i, l⟩ : ℝ) * ⌊y i⌋ *
      ((t i (n + l) : ℝ) - b i ^ (n + (l : ℕ))) with hδ
    have hδ0 : Tendsto δ atTop (𝓝 0) := by
      have h4 : ∀ i (l : Fin (deg (b i))), Tendsto (fun n : ℕ =>
          (t i (n + l) : ℝ) - b i ^ (n + (l : ℕ))) atTop (𝓝 0) := by
        intro i l
        refine (squeeze_zero_norm (f := fun n : ℕ => (t i n : ℝ) - b i ^ n)
          (a := fun n => C i * ρ i ^ n) (h1 i) ?_).comp (tendsto_add_atTop_nat (l : ℕ))
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (hρ0 i).le (hρ1 i)).const_mul (C i)
      have : Tendsto δ atTop (𝓝 (∑ i, ∑ l : Fin (deg (b i)), (k ⟨i, l⟩ : ℝ) * ⌊y i⌋ * 0)) :=
        tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun l _ => (h4 i l).const_mul _
      simpa using this
    refine squeeze_zero_norm (a := fun n => 2 * Real.pi * |δ n|) (fun n => ?_)
      (by simpa using hδ0.abs.const_mul (2 * Real.pi))
    have e1 : ∑ i, ∑ l, (k ⟨i, l⟩ : ℝ) * (b i ^ n * y i * b i ^ (l : ℕ))
        = ∑ i, ∑ l, (k ⟨i, l⟩ : ℝ) * (b i ^ n * Int.fract (y i) * b i ^ (l : ℕ)) - δ n
          + ((∑ i, ∑ l : Fin (deg (b i)), k ⟨i, l⟩ * ⌊y i⌋ * t i (n + l) : ℤ) : ℝ) := by
      push_cast
      rw [hδ, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [pow_add]
      nth_rewrite 1 [← Int.fract_add_floor (y i)]
      ring
    rw [mFourier_torusSeq, mFourier_torusSeq, e1, ex_add_int]
    refine (norm_ex_sub_le _ _).trans (le_of_eq ?_)
    rw [sub_sub_cancel]
  constructor <;> intro h
  · refine tendsto_avg_of_sub ?_ h
    simpa using key.neg
  · exact tendsto_avg_of_sub key h

/-- Each coordinate of a jointly equidistributed sequence of greedy vectors is
equidistributed. -/
lemma Equidistributes.marginal {b y : ι → ℝ} (hb : ∀ i, 1 < b i)
    (h : Equidistributes (greedySeq b y) (parryPi b)) (i : ι) :
    Equidistributes (fun n => (greedy (b i))^[n] (y i)) (parry (b i)) := by
  classical
  have hP := isProbabilityMeasure_parryPi hb
  have hPi := fun i => isProbabilityMeasure_parry (hb i)
  have h1 := h.map (measurable_pi_apply i)
    (ae_of_all _ fun x => (continuous_apply i).continuousAt)
  rwa [parryPi, (measurePreserving_eval (fun i => parry (b i)) i).map_eq] at h1

/-- The one-base case of joint equidistribution. -/
lemma equidistributes_single {b y : ℝ} (hb : 1 < b) :
    Equidistributes (greedySeq (fun _ : Unit => b) fun _ => y) (parryPi fun _ : Unit => b)
      ↔ Equidistributes (fun n => (greedy b)^[n] y) (parry b) := by
  have hP := isProbabilityMeasure_parry hb
  refine ⟨fun h => h.marginal (fun _ => hb) (), fun h => ?_⟩
  have h1 := h.map (F := fun (t : ℝ) (_ : Unit) => t) (by fun_prop)
    (ae_of_all _ fun x => by fun_prop)
  have h2 : (parry b).map (fun (t : ℝ) (_ : Unit) => t) = parryPi fun _ : Unit => b := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    rw [Fintype.prod_unique]
    congr 1; ext x; simp only [Set.mem_pi, Set.mem_preimage, Set.mem_univ, true_imp_iff]
    exact ⟨fun h => h _, fun h _ => h⟩
  rwa [h2] at h1

/-- Greedy normality in a Pisot base implies that the powers `b^n y` are uniformly distributed
modulo one. -/
theorem powers_of_greedy {b y : ℝ} (hb : IsPisot b)
    (h : Equidistributes (fun n => (greedy b)^[n] y) (parry b)) :
    Equidistributes (fun n => ((b ^ n * y : ℝ) : UnitAddCircle)) volume := by
  have h1 := torus_of_greedy (fun _ => hb) ((equidistributes_single hb.2.1).2 h)
  let p : TorusIndex (fun _ : Unit => b) := ⟨(), ⟨0, hb.deg_pos⟩⟩
  have h2 := h1.map (measurable_pi_apply p)
    (ae_of_all _ fun x => (continuous_apply p).continuousAt)
  rw [show Measure.map (fun x : UnitAddTorus (TorusIndex fun _ : Unit => b) => x p) volume
    = volume from (measurePreserving_eval (fun _ => (volume : Measure UnitAddCircle)) p).map_eq]
    at h2
  simpa [torusSeq, p] using h2

/-- The character averages in `powers_of_greedy`. -/
lemma powers_character {b y : ℝ} (hb : IsPisot b)
    (h : Equidistributes (fun n => (greedy b)^[n] y) (parry b)) {a : ℤ} (ha : a ≠ 0) :
    Tendsto (avg fun n => ex (a * (b ^ n * y))) atTop (𝓝 0) := by
  have h1 := torus_of_greedy (fun _ => hb) ((equidistributes_single hb.2.1).2 h)
  classical
  have h3 := equidistributes_torus_iff.1 h1 (Pi.single ⟨(), ⟨0, hb.deg_pos⟩⟩ a) (by simpa using ha)
  refine h3.congr fun N => avg_congr fun n _ => ?_
  unfold torusSeq
  rw [mFourier_coe _ fun p : TorusIndex (fun _ : Unit => b) => b ^ n * y * b ^ (p.2 : ℕ)]
  congr 1
  rw [Fintype.sum_eq_single (⟨(), ⟨0, hb.deg_pos⟩⟩ : TorusIndex fun _ : Unit => b)]
  · simp
  · intro q hq
    rw [Pi.single_eq_of_ne hq]; simp

end PisotRajchmanNormality
