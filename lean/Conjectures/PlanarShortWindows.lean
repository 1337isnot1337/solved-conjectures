import Conjectures.PlanarShortWindows.Endpoint

/-! # New sites in short windows of a planar random walk

Let `S` be the simple random walk on `ℤ²` started at `0`. For a window of length `m` after time `n`, `F n m` is
the number of sites of `S[n+1, n+m]` outside `S[0, n]`, `R n m` is the number of sites of `S[n, n+m]`,
`loc n` is the number of visits to `S_n` through time `n`, and `En' n = π * loc n / log n`.

The hypothesis `Win l n m` says that `n` and `m` tend to infinity along `l` and `log m / log n` tends to `0`.
The hypothesis `DPRZ` is the cover-time theorem of Dembo, Peres, Rosen and Zeitouni. It is used exactly
where it appears in a statement below. -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ}

/-- **Theorem 1 (size)**, for one window. -/
theorem theorem_one (hD : DPRZ) (h : Win l n m) :
    TendstoInDistribution (fun i => En' (n i)) l id (fun _ => W) (expMeasure 1) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => Pr {ω | ε ≤ |Real.log (1 + F (n i) (m i) ω) / Real.log (m i) -
      max (1 - Real.log (n i) * En' (n i) ω / Real.log (m i) ^ 2) 0|}) l (𝓝 0)) ∧
    (Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0) →
      Tendsto (fun i => Pr {ω | F (n i) (m i) ω = 0}) l (𝓝 1)) ∧
    (∀ a : ℝ, 0 < a → Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 a) →
      Tendsto (fun i => Pr {ω | F (n i) (m i) ω = 0 ↔ a < En' (n i) ω}) l (𝓝 1)) ∧
    (Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l atTop →
      Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 1) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun i => Pr {ω | ε ≤ |Real.log (m i) / Real.log (n i) *
        Real.log (R (n i) (m i) ω / max (F (n i) (m i) ω : ℝ) 1) - En' (n i) ω|}) l (𝓝 0)) := by
  have key : ∀ A : ι → Set Steps, (∀ i, MeasurableSet (A i)) → Tendsto (fun i => Pr (A i)ᶜ) l (𝓝 0) →
      Tendsto (fun i => Pr (A i)) l (𝓝 1) := fun A hA h0 => by
    have h1 := h0.const_sub 1
    rw [sub_zero] at h1
    exact h1.congr fun i => by rw [Pr_compl (hA i), sub_sub_cancel]
  have hF : ∀ i (P : ℕ → Prop), MeasurableSet {ω | P (F (n i) (m i) ω)} := fun i P =>
    ((dep_F (n i) (m i)).comp P).measurableSet
  refine ⟨En'_law h.n_top, fun ε hε => size_law hD h hε, fun ha => key _ (fun i => hF i fun k => k = 0)
    (no_discovery hD h ha), fun a ha0 ha => key _ (fun i => ?_) (critical_zero hD h ha0 ha), fun ha =>
    ⟨key _ (fun i => hF i fun k => 0 < k) ((discovery hD h ha).congr fun i => ?_), fun ε hε => ratio_law h ha hε⟩⟩
  · exact measurable_triple (n i) (m i) (fun _ f k => f = 0 ↔ a < π * (k : ℝ) / Real.log (n i)) |>.setOf
  · refine congrArg Pr (Set.ext fun ω => ?_)
    simp only [mem_compl_iff, mem_ofPred_eq, Nat.pos_iff_ne_zero, not_not]

/-- **Theorem 1**, the curve of counts at `m = ⌊exp (u √(log n))⌋`. -/
theorem theorem_one_curve (hD : DPRZ) (hn : Tendsto n l atTop) {a b : ℝ} (ha : 0 < a) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i => Pr {ω | ε ≤ ⨆ u : Icc a b,
      |Real.log (1 + F (n i) (win (n i) u) ω) / √(Real.log (n i)) - max (u - En' (n i) ω / u) 0|}) l (𝓝 0)) ∧
    ∀ Ψ : BoundedContinuousFunction (UniformFun (Icc a b) ℝ) ℝ,
      Tendsto (fun i => ∫ ω, Ψ (obs a b (n i) ω) ∂W) l (𝓝 (∫ e, Ψ (lim a b e) ∂(expMeasure 1))) :=
  ⟨fun _ hε => curve_sup hD hn ha hε, curve_limit hD hn ha⟩

/-- **Theorem 2 (tails and moments)**. -/
theorem theorem_two (hD : DPRZ) (h : Win l n m) :
    (∀ t₀ : ℝ, 0 < t₀ → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ t : ℝ, t₀ ≤ t →
      |Pr {ω | Real.exp (-t) ≤ (F (n i) (m i) ω : ℝ) / R (n i) (m i) ω} /
        (1 - Real.exp (-(min t (Real.log (m i)) * Real.log (m i) / Real.log (n i)))) - 1| ≤ ε) ∧
    Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω} /
      (1 - Real.exp (-(Real.log (m i) ^ 2 / Real.log (n i))))) l (𝓝 1) ∧
    (Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l (𝓝 0) → ∀ x : ℝ,
      Tendsto (fun i => Pr {ω | 0 < F (n i) (m i) ω ∧ Real.log (F (n i) (m i) ω) / Real.log (m i) ≤ x} /
        Pr {ω | 0 < F (n i) (m i) ω}) l (𝓝 (max 0 (min x 1)))) ∧
    ∀ p : ℝ, 0 < p →
      Tendsto (fun i => (∫ ω, ((F (n i) (m i) ω : ℝ) / R (n i) (m i) ω) ^ p ∂W) /
        (Real.log (m i) / (p * Real.log (n i)))) l (𝓝 1) ∧
      Tendsto (fun i => (∫ ω, (F (n i) (m i) ω : ℝ) ^ p ∂W) /
        ((π * m i / Real.log (m i)) ^ p * (Real.log (m i) / (p * Real.log (n i))))) l (𝓝 1) :=
  ⟨fun _ ht₀ _ hε => tail_law hD h ht₀ hε, positive_law hD h, fun ha => uniform_law hD h ha,
    fun _ hp => ⟨frac_moment hD h hp, count_moment hD h hp⟩⟩

/-- **Theorem 3 (fluctuations)**. No published theorem is assumed. -/
theorem theorem_three (h : Win l n m)
    (hL : Tendsto (fun i => Real.log (n i) / Real.log (m i) ^ 2) l (𝓝 0)) :
    TendstoInDistribution (fun i ω => (En' (n i) ω, √(Real.log (m i) / Real.log (n i)) *
        (Real.log (R (n i) (m i) ω / max (F (n i) (m i) ω : ℝ) 1) - π * loc (n i) ω / Real.log (m i)))) l
      (fun q : ℝ × ℝ => (q.1, √(2 * q.1) * q.2)) (fun _ => W) ((expMeasure 1).prod (gaussianReal 0 1)) ∧
    ((expMeasure 1).prod (gaussianReal 0 1)).map (fun q : ℝ × ℝ => √(2 * q.1) * q.2) =
      volume.withDensity fun x => ENNReal.ofReal (Real.exp (-|x|) / 2) :=
  ⟨fluctuations h hL, laplace_marginal⟩

end PlanarShortWindows

/-! ### Discovery above the transition without the cover-time theorem -/

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology Real

namespace PlanarShortWindows

/-- **Theorem 1**, above the transition, without assuming `DPRZ`: a new site appears. -/
theorem discovery_free {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ} (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l atTop) :
    Tendsto (fun i => Pr {ω | F (n i) (m i) ω = 0}) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a h1 => Eventually.of_forall fun i => h1.trans_le (Pr_nonneg _), fun e he => ?_⟩
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ Real.exp (-M) < e := by
    obtain ⟨M, h1, h2⟩ := ((Real.tendsto_exp_neg_atTop_nhds_zero.eventually_lt_const he).and
      (eventually_ge_atTop 0)).exists
    exact ⟨M, h2, h1⟩
  have hR : Tendsto (fun i => Pr {ω | (1 / 2 : ℝ) ≤ |(R (n i) (m i) ω : ℝ) *
      (Real.log (m i) / (π * m i)) - 1|}) l (𝓝 0) := by
    refine ((range_law (ε := 1 / 2) (by norm_num)).comp h.m_top).congr fun i => ?_
    simp only [Function.comp_apply, R_eq]
    have := Pr_indep (k := n i) (D := univ) (Q := {η | (1 / 2 : ℝ) ≤ |((rng (m i) η).card : ℝ) *
      (Real.log (m i) / (π * m i)) - 1|}) (fun _ _ _ => rfl)
      ((dep_rng (m i)).comp fun V : Finset Site => (1 / 2 : ℝ) ≤ |(V.card : ℝ) *
        (Real.log (m i) / (π * m i)) - 1|).measurableSet
    rw [show Pr univ = 1 from probReal_univ, one_mul] at this
    rw [← this]; simp
  have hE := (En'_le h.n_top hM0).const_sub 1
  have hsum := ((ratio_law h ha one_pos).add hR).add hE
  rw [show (0 : ℝ) + 0 + (1 - (1 - Real.exp (-M))) = Real.exp (-M) by ring] at hsum
  have hlog : Tendsto (fun i => Real.log (Real.log (m i)) / Real.log (m i)) l (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp h.L_top
  filter_upwards [hsum.eventually_lt_const hM, hlog.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    h.L_top.eventually_gt_atTop 0, h.H_top.eventually_gt_atTop 0, h.m_top.eventually_gt_atTop 0,
    ha.eventually_gt_atTop (2 * (M + 1))] with i h1 h2 hL hH hm h3
  refine lt_of_le_of_lt ?_ h1
  have hc : 1 - Pr {ω | En' (n i) ω ≤ M} = Pr {ω | En' (n i) ω ≤ M}ᶜ := (Pr_compl
    ((dep_loc (n i)).comp fun k : ℕ => π * (k : ℝ) / Real.log (n i) ≤ M).measurableSet).symm
  rw [hc]
  refine (Pr_mono fun ω hω => ?_).trans ((Pr_union _ _).trans (add_le_add_left (Pr_union _ _) _))
  by_contra h4
  simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_le] at h4
  obtain ⟨⟨h5, h6⟩, h7⟩ := h4
  have h0 : F (n i) (m i) ω = 0 := hω
  rw [h0, Nat.cast_zero, max_eq_right zero_le_one, div_one] at h5
  have hm0 : (0 : ℝ) < m i := by exact_mod_cast hm
  have h8 := (abs_lt.1 h6).1
  have h9 : (m i : ℝ) / Real.log (m i) ≤ R (n i) (m i) ω := by
    have h10 : 1 / 2 < (R (n i) (m i) ω : ℝ) * (Real.log (m i) / (π * m i)) := by linarith
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at h10
    rw [div_le_iff₀ hL]
    have := mul_le_mul_of_nonneg_right Real.two_le_pi hm0.le
    linarith
  have h11 : Real.log (m i) / 2 ≤ Real.log (R (n i) (m i) ω) := by
    have h12 := Real.log_le_log (by positivity) h9
    rw [Real.log_div hm0.ne' hL.ne'] at h12
    rw [div_lt_iff₀ hL] at h2
    linarith
  have h13 : Real.log (m i) ^ 2 / Real.log (n i) / 2 ≤
      Real.log (m i) / Real.log (n i) * Real.log (R (n i) (m i) ω) := by
    have := mul_le_mul_of_nonneg_left h11 (div_pos hL hH).le
    refine le_trans (le_of_eq (by ring)) this
  linarith [(abs_lt.1 h5).2]

/-- A discovery in each of finitely many windows above the transition, without `DPRZ`. -/
theorem discovery_free_list {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ}
    {κ' : Type*} [Finite κ'] {m : κ' → ι → ℕ} (h : ∀ k, Win l n (m k))
    (ha : ∀ k, Tendsto (fun i => Real.log (m k i) ^ 2 / Real.log (n i)) l atTop) :
    Tendsto (fun i => Pr {ω | ∃ k, F (n i) (m k i) ω = 0}) l (𝓝 0) :=
  Pr_exists fun k => discovery_free (h k) (ha k)

/-- The same for the count that includes time `n`. -/
theorem discovery_free_incl {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n m : ι → ℕ} (h : Win l n m)
    (ha : Tendsto (fun i => Real.log (m i) ^ 2 / Real.log (n i)) l atTop) :
    Tendsto (fun i => Pr {ω | Fi (n i) (m i) ω = 0}) l (𝓝 0) :=
  squeeze_zero (fun _ => Pr_nonneg _) (fun i => Pr_mono fun ω hω =>
    Nat.le_zero.1 ((F_le_Fi (n i) (m i) ω).trans (le_of_eq hω))) (discovery_free h ha)

end PlanarShortWindows

namespace PlanarShortWindows

section Lists
variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {n : ι → ℕ}
variable {κ' : Type*} [Finite κ'] {m : κ' → ι → ℕ}

/-- No discovery in any of finitely many windows below the transition. -/
theorem no_discovery_list (hD : DPRZ) (h : ∀ k, Win l n (m k))
    (ha : ∀ k, Tendsto (fun i => Real.log (m k i) ^ 2 / Real.log (n i)) l (𝓝 0)) :
    Tendsto (fun i => Pr {ω | ∃ k, F (n i) (m k i) ω ≠ 0}) l (𝓝 0) :=
  Pr_exists fun k => no_discovery hD (h k) (ha k)

end Lists

/-- Windows as in the theorems exist: `n = 2 ^ k ^ 2`, `m = 2 ^ k`. -/
theorem win_exists : Win atTop (fun k : ℕ => 2 ^ k ^ 2) fun k : ℕ => 2 ^ k where
  n_top := (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_pow_atTop two_ne_zero)
  m_top := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  small := by
    refine (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k => ?_
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      push_cast
      rw [Real.log_pow, Real.log_pow]; push_cast
      field_simp

end PlanarShortWindows
