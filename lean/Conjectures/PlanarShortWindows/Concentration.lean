import Conjectures.PlanarShortWindows.Pairs
import Conjectures.PlanarShortWindows.Sites

/-! # Concentration of the number of missed sites

Equation (9) of the written proof: after `k` crossings with `k b = o(log² m)` the number of missed
sites of the range is `e^{-c k / log m} R (1 + o(1))` in probability. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι}

/-- The probability that the `k`-th exit has not yet found `y`. -/
noncomputable def qq₁ (r : ℝ) (k : ℕ) (y : Site) : ℝ := Pr (Miss r {y} k st₀)

open Classical in
lemma card_mis (r : ℝ) (V : Finset Site) (k : ℕ) (ω : Steps) : ((mis r V k ω).card : ℝ) =
    ∑ y ∈ V, (Miss r {y} k st₀).indicator (fun _ => (1 : ℝ)) ω := by
  rw [mis, Finset.card_filter]; push_cast
  exact Finset.sum_congr rfl fun y _ => by simp [indicator_apply]

lemma mean_mis (r : ℝ) (V : Finset Site) (k : ℕ) :
    ∫ ω, ((mis r V k ω).card : ℝ) ∂W = ∑ y ∈ V, qq₁ r k y := by
  simp only [card_mis]
  rw [integral_finsetSum _ fun y _ => (integrable_const 1).indicator (meas_miss r {y} k st₀)]
  exact Finset.sum_congr rfl fun y _ => (Pr_eq_integral (meas_miss r {y} k st₀)).symm

lemma mis_integrable (r : ℝ) (V : Finset Site) (k : ℕ) (f : ℕ → ℝ) :
    Integrable (fun ω => f (mis r V k ω).card) W := by
  have hm : Measurable fun ω => f (mis r V k ω).card := by
    intro s _
    exact meas_mis r V k fun T => f T.card ∈ s
  refine Integrable.of_bound hm.aestronglyMeasurable (∑ j ∈ Finset.range (V.card + 1), |f j|)
    (ae_of_all _ fun ω => ?_)
  classical
  rw [Real.norm_eq_abs]
  refine Finset.single_le_sum (f := fun j => |f j|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 ?_)
  exact Nat.lt_succ_of_le (Finset.card_le_card (Finset.filter_subset _ _))

lemma miss_inter {r : ℝ} (hr : 2 ≤ r) (k : ℕ) (y z : Site) :
    Pr (Miss r {y} k st₀ ∩ Miss r {z} k st₀) = Pr (Miss r {y, z} k st₀) := by
  refine measureReal_congr ?_
  filter_upwards [first_as hr k] with ω ⟨j, hj⟩
  refine propext ?_
  change (ω ∈ Miss r {y} k st₀ ∧ ω ∈ Miss r {z} k st₀) ↔ ω ∈ Miss r {y, z} k st₀
  rw [mem_miss_iff hj, mem_miss_iff hj, mem_miss_iff hj]
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or]
  exact ⟨fun h i hi => ⟨h.1 i hi, h.2 i hi⟩, fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩⟩

lemma mean_mis_sq {r : ℝ} (hr : 2 ≤ r) (V : Finset Site) (k : ℕ) :
    ∫ ω, ((mis r V k ω).card : ℝ) ^ 2 ∂W = ∑ y ∈ V, ∑ z ∈ V, Pr (Miss r {y, z} k st₀) := by
  classical
  have hm : ∀ y z, MeasurableSet (Miss r {y} k st₀ ∩ Miss r {z} k st₀) := fun y z =>
    (meas_miss r {y} k st₀).inter (meas_miss r {z} k st₀)
  have e : ∀ ω, ((mis r V k ω).card : ℝ) ^ 2 = ∑ y ∈ V, ∑ z ∈ V,
      (Miss r {y} k st₀ ∩ Miss r {z} k st₀).indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    rw [card_mis, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    by_cases hy : ω ∈ Miss r {y} k st₀ <;> by_cases hz : ω ∈ Miss r {z} k st₀ <;> simp [hy, hz]
  simp only [e]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => (integrable_const 1).indicator (hm y z)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_finsetSum _ fun z _ => (integrable_const 1).indicator (hm y z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Pr_eq_integral (hm y z), miss_inter hr]

/-- The second moment argument for a fixed set of sites. -/
lemma second_moment {r p δ s lam : ℝ} {m : ℕ} (hr : 2 ≤ r) (hp : 0 < p) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (V : Finset Site) (k : ℕ) (hV : 0 < V.card)
    (h1 : ∀ y ∈ V, qq₁ r k y ≤ (1 + δ) * p) (h2 : ∀ y ∈ V, s < nm y → (1 - δ) * p ≤ qq₁ r k y)
    (h3 : ∀ y ∈ V, ∀ z ∈ V, y ≠ z →
      Pr (Miss r {y, z} k st₀) ≤ (1 + δ) * p ^ 2 * (1 + lam * (√m / nm (y - z))))
    (h4 : 1 ≤ δ * (p * V.card)) (h5 : (near s V : ℝ) ≤ δ * V.card)
    (h6 : lam * pairSum m V ≤ δ * (V.card : ℝ) ^ 2) {ε : ℝ} (hε : 0 < ε) :
    Pr {ω | ε * (p * V.card) ≤ |((mis r V k ω).card : ℝ) - p * V.card|} ≤ 8 * δ / ε ^ 2 := by
  classical
  set R : ℝ := (V.card : ℝ) with hR
  have hR0 : 0 < R := by rw [hR]; exact_mod_cast hV
  have hq0 : ∀ y, 0 ≤ qq₁ r k y := fun y => Pr_nonneg _
  have i1 : Integrable (fun ω => ((mis r V k ω).card : ℝ)) W := mis_integrable r V k fun j => (j : ℝ)
  have i2 : Integrable (fun ω => ((mis r V k ω).card : ℝ) ^ 2) W := mis_integrable r V k fun j => (j : ℝ) ^ 2
  have hmean : (1 - δ) * p * ((1 - δ) * R) ≤ ∫ ω, ((mis r V k ω).card : ℝ) ∂W := by
    rw [mean_mis]
    have a1 : ((V.filter fun y => ¬ nm y ≤ s).card : ℝ) = R - near s V := by
      have := Finset.card_filter_add_card_filter_not (s := V) (fun y => nm y ≤ s)
      rw [near, hR, ← this]; push_cast; ring
    calc (1 - δ) * p * ((1 - δ) * R) ≤ (1 - δ) * p * (V.filter fun y => ¬ nm y ≤ s).card := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) hp.le)
          rw [a1]; linarith
      _ = ∑ y ∈ V.filter fun y => ¬ nm y ≤ s, (1 - δ) * p := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ y ∈ V.filter fun y => ¬ nm y ≤ s, qq₁ r k y := Finset.sum_le_sum fun y hy => by
          have := Finset.mem_filter.1 hy; exact h2 y this.1 (not_le.1 this.2)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ => hq0 y
  have hsq : ∫ ω, ((mis r V k ω).card : ℝ) ^ 2 ∂W ≤ (1 + δ) * p * R + (1 + δ) * p ^ 2 * (R ^ 2 + δ * R ^ 2) := by
    rw [mean_mis_sq hr]
    have a1 : ∀ y ∈ V, ∑ z ∈ V, Pr (Miss r {y, z} k st₀) ≤ (1 + δ) * p +
        ∑ z ∈ V, (1 + δ) * p ^ 2 * (1 + lam * (if y = z then 0 else √m / nm (y - z))) := by
      intro y hy
      have a2 : ∀ z ∈ V, Pr (Miss r {y, z} k st₀) ≤ (if y = z then (1 + δ) * p else 0) +
          (1 + δ) * p ^ 2 * (1 + lam * (if y = z then 0 else √m / nm (y - z))) := by
        intro z hz
        by_cases hyz : y = z
        · subst hyz
          simp only [ite_true, mul_zero, add_zero, mul_one, Finset.pair_eq_singleton]
          have := h1 y hy
          have : 0 ≤ (1 + δ) * p ^ 2 := by positivity
          unfold qq₁ at *; linarith
        · simp only [hyz, ite_false, zero_add]; exact h3 y hy z hz hyz
      refine (Finset.sum_le_sum a2).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq]; simp [hy]
    refine (Finset.sum_le_sum a1).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← hR]
    have a3 : ∑ y ∈ V, ∑ z ∈ V, (1 + δ) * p ^ 2 * (1 + lam * (if y = z then 0 else √m / nm (y - z))) =
        (1 + δ) * p ^ 2 * (R ^ 2 + lam * pairSum m V) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, pairSum, Finset.sum_const, nsmul_eq_mul, mul_one, ← hR]
      ring
    rw [a3]
    have : (1 + δ) * p ^ 2 * (R ^ 2 + lam * pairSum m V) ≤ (1 + δ) * p ^ 2 * (R ^ 2 + δ * R ^ 2) := by
      gcongr
    linarith
  have hvar : ∫ ω, (((mis r V k ω).card : ℝ) - p * R) ^ 2 ∂W ≤ 8 * δ * (p * R) ^ 2 := by
    have e1 : ∀ ω, (((mis r V k ω).card : ℝ) - p * R) ^ 2 =
        ((mis r V k ω).card : ℝ) ^ 2 - 2 * (p * R) * ((mis r V k ω).card : ℝ) + (p * R) ^ 2 := fun ω => by ring
    have i3 : Integrable (fun ω => 2 * (p * R) * ((mis r V k ω).card : ℝ)) W := i1.const_mul _
    have i4 : Integrable (fun ω => ((mis r V k ω).card : ℝ) ^ 2 - 2 * (p * R) * ((mis r V k ω).card : ℝ)) W := i2.sub i3
    simp only [e1]
    rw [integral_add i4 (integrable_const _), integral_sub i2 i3, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hpR : 0 < p * R := by positivity
    have a1 := mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 2 * (p * R))
    have a2 : (1 + δ) * p * R ≤ (1 + δ) * (δ * (p * R) ^ 2) := by
      have := mul_le_mul_of_nonneg_right h4 (by positivity : 0 ≤ (1 + δ) * (p * R))
      calc _ = 1 * ((1 + δ) * (p * R)) := by ring
        _ ≤ _ := this
        _ = _ := by ring
    have a3 : 0 ≤ (p * R) ^ 2 := by positivity
    have a4 : (1 + δ) * (δ * (p * R) ^ 2) + (1 + δ) * p ^ 2 * (R ^ 2 + δ * R ^ 2) -
        2 * (p * R) * ((1 - δ) * p * ((1 - δ) * R)) + (p * R) ^ 2 = (7 * δ) * (p * R) ^ 2 := by ring
    have a5 : 0 ≤ δ * (p * R) ^ 2 := by positivity
    linarith
  have h7 := cheb (μ := W) (f := fun ω => (((mis r V k ω).card : ℝ) - p * R) ^ 2)
    (mis_integrable r V k fun j => ((j : ℝ) - p * R) ^ 2) (fun _ => sq_nonneg _)
    (show 0 < (ε * (p * R)) ^ 2 by positivity)
  refine (Pr_mono fun ω hω => ?_).trans (h7.trans ?_)
  · have hω' : ε * (p * R) ≤ |((mis r V k ω).card : ℝ) - p * R| := hω
    change (ε * (p * R)) ^ 2 ≤ (((mis r V k ω).card : ℝ) - p * R) ^ 2
    rw [← sq_abs (_ - p * R)]; exact pow_le_pow_left₀ (by positivity) hω' 2
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc _ ≤ 8 * δ * (p * R) ^ 2 * ε ^ 2 := by gcongr
      _ = _ := by ring

/-! ### Typical futures -/

/-- The future range lies in the disk of radius `r/2`. -/
def Inside (r : ℝ) (V : Finset Site) : Prop := ∀ y ∈ V, nm y ≤ r / 2

lemma inside_lim {m : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) :
    Tendsto (fun i => Pr {η | ¬ Inside (r i) (rng (m i) η)}) l (𝓝 0) := by
  have h1 : Tendsto (fun i => 4 * Real.exp (-(2 * b i))) l (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (h.b_top.const_mul_atTop two_pos)).const_mul 4
    simpa using this
  refine squeeze_zero' (Eventually.of_forall fun _ => Pr_nonneg _) ?_ h1
  filter_upwards [h.ev, h.r_top.eventually_gt_atTop 0] with i hi hr
  have hm0 : (0 : ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  refine (Pr_mono fun η hη => ?_).trans ((max_ineq (m i) (half_pos hr)).trans (le_of_eq ?_))
  · simp only [Inside, mem_ofPred_eq] at hη; push Not at hη
    obtain ⟨y, hy, h2⟩ := hη
    obtain ⟨j, hj, rfl⟩ := mem_rng.1 hy
    exact ⟨j, hj, h2.le⟩
  · rw [h.r_eq, div_pow, mul_pow, Real.sq_sqrt hm0.le, show -(2 * b i) = -(b i) + -(b i) by ring,
      Real.exp_add, Real.exp_neg]
    field_simp; norm_num

/-- The range has the expected order of magnitude. -/
lemma size_lim {m : ι → ℕ} (hm : Tendsto m l atTop) :
    Tendsto (fun i => Pr {η | ¬ (m i / Real.log (m i) ≤ ((rng (m i) η).card : ℝ))}) l (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => Pr_nonneg _) ?_
    ((range_law (show (0 : ℝ) < 1 / 2 by norm_num)).comp hm)
  filter_upwards [hm.eventually_ge_atTop 2, (log_cast_top.comp hm).eventually_gt_atTop 0] with i hi hl
  have hl' : 0 < Real.log (m i) := hl
  have hm0 : (0 : ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  refine Pr_mono fun η hη => ?_
  have hη' : ((rng (m i) η).card : ℝ) < m i / Real.log (m i) := not_le.1 hη
  have h1 : ((rng (m i) η).card : ℝ) * (Real.log (m i) / (π * m i)) ≤ 1 / 2 := by
    calc _ ≤ m i / Real.log (m i) * (Real.log (m i) / (π * m i)) := by gcongr
      _ = 1 / π := by field_simp
      _ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) Real.two_le_pi
  change (1 / 2 : ℝ) ≤ |((rng (m i) η).card : ℝ) * (Real.log (m i) / (π * m i)) - 1|
  rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)

/-- Everything needed of a typical future. -/
structure Typ (m k : ℕ) (b r δ : ℝ) (V : Finset Site) : Prop where
  inside : Inside r V
  size : m / Real.log m ≤ (V.card : ℝ)
  near : (near (√m * Real.exp (-b)) V : ℝ) ≤ δ * V.card
  pairs : lam₂ m k * pairSum m V ≤ δ * (V.card : ℝ) ^ 2

lemma typ_lim {m k : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r)
    (hk : Tendsto (fun i => k i * (1 + b i) / Real.log (m i) ^ 2) l (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i => Pr {η | ¬ Typ (m i) (k i) (b i) (r i) δ (rng (m i) η)}) l (𝓝 0) := by
  have hLm : Tendsto (fun i => Real.log (m i) / m i) l (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact h0.comp h.mr
  have hb : Tendsto (fun i => Real.exp (-b i)) l (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp h.b_top
  have hn : Tendsto (fun i => (Real.log (m i) / m i + Real.exp (-b i) * 5000) / δ) l (𝓝 0) := by
    have := (hLm.add (hb.mul_const 5000)).div_const δ; simpa using this
  have hlam : Tendsto (fun i => lam₂ (m i) (k i)) l (𝓝 0) := by
    have h1 : Tendsto (fun i => (k i : ℝ) / Real.log (m i) ^ 2) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hk
      filter_upwards [h.ev] with i hi
      gcongr
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hi.2.2])
    have := h1.const_mul (16 * dd / κ); rwa [mul_zero] at this
  have hp : Tendsto (fun i => lam₂ (m i) (k i) * (2 * (ER (m i) * (Real.log (m i) / m i)) * 5000) / δ) l (𝓝 0) := by
    have := (hlam.mul (((ER_lim.comp h.m_top).const_mul 2).mul_const 5000)).div_const δ
    simpa using this
  have hsum := ((inside_lim h).add (size_lim h.m_top)).add (hn.add hp)
  simp only [add_zero] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => Pr_nonneg _) ?_ hsum
  filter_upwards [h.ev] with i hi
  set M : ℝ := m i / Real.log (m i) with hM
  have hm0 : (0 : ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
  have hL0 : 0 < Real.log (m i) := by linarith [hi.2.1]
  have hM0 : 0 < M := by positivity
  set A := {η | δ * M ≤ (near (√(m i) * Real.exp (-b i)) (rng (m i) η) : ℝ)} with hA
  set B := {η | δ * M ^ 2 ≤ lam₂ (m i) (k i) * pairSum (m i) (rng (m i) η)} with hB
  have h1 : Pr A ≤ (Real.log (m i) / m i + Real.exp (-b i) * 5000) / δ := by
    refine (cheb (int_rng (m i) fun V => (near (√(m i) * Real.exp (-b i)) V : ℝ))
      (fun _ => Nat.cast_nonneg _) (by positivity)).trans ?_
    refine (div_le_div_of_nonneg_right (near_mean hi.1 (Real.exp_pos _).le) (by positivity)).trans (le_of_eq ?_)
    rw [hM]; field_simp
  have h2 : Pr B ≤ lam₂ (m i) (k i) * (2 * (ER (m i) * (Real.log (m i) / m i)) * 5000) / δ := by
    refine (cheb (int_rng (m i) fun V => lam₂ (m i) (k i) * pairSum (m i) V)
      (fun _ => mul_nonneg (lam₂_nonneg _ _) (pairSum_nonneg _ _)) (by positivity)).trans ?_
    rw [integral_const_mul]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pairSum_mean hi.1) (lam₂_nonneg _ _))
      (by positivity)).trans (le_of_eq ?_)
    rw [hM]; field_simp
  refine le_trans (Pr_mono (B := ({η | ¬ Inside (r i) (rng (m i) η)} ∪
    {η | ¬ (m i / Real.log (m i) ≤ ((rng (m i) η).card : ℝ))}) ∪ (A ∪ B)) ?_) ?_
  · intro η hη
    by_contra hc
    simp only [mem_union, not_or, mem_ofPred_eq, not_not] at hc
    refine hη ⟨hc.1.1, hc.1.2, ?_, ?_⟩
    · have : ¬ (δ * M ≤ _) := hc.2.1
      have := not_le.1 this; exact this.le.trans (mul_le_mul_of_nonneg_left hc.1.2 hδ.le)
    · have : ¬ (δ * M ^ 2 ≤ _) := hc.2.2
      have := not_le.1 this
      exact this.le.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM0.le hc.1.2 2) hδ.le)
  · exact (Pr_union _ _).trans (add_le_add (Pr_union _ _) ((Pr_union _ _).trans (add_le_add h1 h2)))

/-- **Concentration (equation (9)).** -/
theorem concentration {m k : ι → ℕ} {b r : ι → ℝ} (h : Mid l m b r) (hk1 : ∀ i, 1 ≤ k i)
    (hk : Tendsto (fun i => k i * (1 + b i) / Real.log (m i) ^ 2) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i => PP {p | ε * (pm (m i) (k i) * (rng (m i) p.1).card) ≤
      |((mis (r i) (rng (m i) p.1) (k i) p.2).card : ℝ) - pm (m i) (k i) * (rng (m i) p.1).card|}) l (𝓝 0) := by
  -- `p m / log m → ∞`
  have hbig : Tendsto (fun i => pm (m i) (k i) * (m i / Real.log (m i))) l atTop := by
    have hk1' : Tendsto (fun i => (k i : ℝ) / Real.log (m i) ^ 2) l (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun i => by positivity) ?_ hk
      filter_upwards [h.ev] with i hi
      gcongr
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hi.2.2])
    have h1 : Tendsto (fun i => (1 - cc * (k i / Real.log (m i) ^ 2) -
        Real.log (Real.log (m i)) / Real.log (m i)) * Real.log (m i)) l atTop := by
      refine Tendsto.pos_mul_atTop (C := 1) one_pos ?_ h.L_top
      have := ((hk1'.const_mul cc).const_sub 1).sub (loglogR.comp h.mr)
      simpa using this
    refine (Real.tendsto_exp_atTop.comp h1).congr' ?_
    filter_upwards [h.ev] with i hi
    have hm0 : (0 : ℝ) < m i := by exact_mod_cast (by omega : 0 < m i)
    have hL0 : 0 < Real.log (m i) := by linarith [hi.2.1]
    have e : (1 - cc * (k i / Real.log (m i) ^ 2) - Real.log (Real.log (m i)) / Real.log (m i)) * Real.log (m i) =
        -(k i * (cc / Real.log (m i))) + (Real.log (m i) - Real.log (Real.log (m i))) := by field_simp; ring
    simp only [Function.comp]
    rw [e, Real.exp_add, Real.exp_sub, Real.exp_log hm0, Real.exp_log hL0]; rfl
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (PP_nonneg _), fun a ha => ?_⟩
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 8 * δ / ε ^ 2 < a / 2 := by
    refine ⟨min 1 (a * ε ^ 2 / 32), by positivity, min_le_left _ _, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have := min_le_right 1 (a * ε ^ 2 / 32)
    have : 0 < a * ε ^ 2 := by positivity
    linarith
  filter_upwards [one_up h hk1 hk hδ, one_low h hk1 hk hδ, two_up h hk1 hk hδ, h.ev,
    h.r_top.eventually_ge_atTop 2, hbig.eventually_ge_atTop (1 / δ),
    (typ_lim h hk hδ).eventually_lt_const (half_pos ha)] with i h1 h2 h3 hi hr hb ht
  have hp := pm_pos (m i) (k i)
  let Q : Finset Site → Steps → Prop := fun V ω => ε * (pm (m i) (k i) * V.card) ≤
      |((mis (r i) V (k i) ω).card : ℝ) - pm (m i) (k i) * V.card|
  have hQ : ∀ V, MeasurableSet {ω | Q V ω} := fun V => meas_mis (r i) V (k i) fun T =>
    ε * (pm (m i) (k i) * V.card) ≤ |(T.card : ℝ) - pm (m i) (k i) * V.card|
  have h4 := PP_rng_and_le (m i) (P := Typ (m i) (k i) (b i) (r i) δ) hQ (c := 8 * δ / ε ^ 2) fun η hT => by
    refine second_moment hr hp hδ hδ1 _ _ (card_rng_pos _ _) (fun y hy => h1 y (hT.inside y hy))
      (fun y hy hs => h2 y hs (hT.inside y hy))
      (fun y hy z hz hyz => h3 y z hyz (hT.inside y hy) (hT.inside z hz)) ?_ hT.near hT.pairs hε
    have h5 : 1 / δ ≤ pm (m i) (k i) * (rng (m i) η).card := hb.trans (mul_le_mul_of_nonneg_left hT.size hp.le)
    rw [div_le_iff₀ hδ] at h5; linarith
  calc PP {p | Q (rng (m i) p.1) p.2}
      ≤ PP ({p | Typ (m i) (k i) (b i) (r i) δ (rng (m i) p.1) ∧ Q (rng (m i) p.1) p.2} ∪
        {p | p.1 ∈ {η | ¬ Typ (m i) (k i) (b i) (r i) δ (rng (m i) η)}}) := PP_mono fun p hp => by
          by_cases hT : Typ (m i) (k i) (b i) (r i) δ (rng (m i) p.1)
          · exact Or.inl ⟨hT, hp⟩
          · exact Or.inr hT
    _ ≤ 8 * δ / ε ^ 2 * 1 + Pr {η | ¬ Typ (m i) (k i) (b i) (r i) δ (rng (m i) η)} := by
        refine (PP_union _ _).trans (add_le_add (h4.trans ?_) (le_of_eq ?_))
        · exact mul_le_mul_of_nonneg_left (Pr_le_one _) (by positivity)
        · exact PP_fst (meas_rng (m i) fun V => ¬ Typ (m i) (k i) (b i) (r i) δ V)
    _ < a := by linarith

end PlanarShortWindows
