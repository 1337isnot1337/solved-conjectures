import Conjectures.PlanarShortWindows.CoverLimit

/-! # The range is not covered before the threshold

Equation (7) of the written proof: at every crossing index `k ≤ q log² m / c` with `q < 1` the range is
covered with probability tending to zero. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- Continuing the walk for some further crossings without leaving the large disk. -/
lemma cover_chain {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
    {E E' : ℕ} (hE : 1 ≤ E) (hEE : E ≤ E') (V : Finset Site) :
    (1 - lamU r G ^ (E' - E)) * Pr {ω | mis r V E ω = ∅ ∧ E ≤ Cnt r G ω} ≤
      Pr {ω | unvG G V ω = ∅ ∧ Cnt r G ω < E'} := by
  have hr0 : 0 ≤ r := by linarith
  have h1 := exit_ge (r := r) hr hE (P := fun k ω => unv V k ω = ∅ ∧ ∀ j ≤ k, nm (pos ω j) ≤ G)
    (fun k ω ω' h => by
      refine propext (and_congr (by rw [dep_unv V k ω ω' h]) (forall₂_congr fun j hj => ?_))
      rw [show pos ω j = pos ω' j from (dep_pos j).mono hj ω ω' h])
    (Q := fun s => (Ev (nx r) (stopG G E') (fun s => E' ≤ s.c) s)ᶜ) (ε := 1 - lamU r G ^ (E' - E))
    (fun s => (meas_Ev _ _).compl) (fun s hs hc => by
      rw [Pr_compl (meas_Ev _ _)]
      have := (count_le hr hrG (by linarith [eps_nonneg hr0]) E').2 s hs
      rw [hc] at this; linarith)
    (U := {ω | (∃ i, G < nm (pos ω i)) → unvG G V ω = ∅ ∧ Cnt r G ω < E'}) (by
      intro k ω hf ⟨hu, hk⟩ hq hi
      have ht := tau_spec hi
      have hkt : k ≤ tau G ω := by
        by_contra h1
        linarith [hk _ (not_le.1 h1).le, ht.1]
      refine ⟨Finset.subset_empty.1 (hu ▸ unv_anti V hkt ω), ?_⟩
      by_contra hc
      obtain ⟨k', hk', hf'⟩ := exists_first (r := r) (E := E') (j := tau G ω) (ω := ω) (not_lt.1 hc)
      have hkk : k ≤ k' := by
        by_contra h1
        exact hf.2 k' (not_le.1 h1) (hEE.trans hf'.1)
      refine hq ⟨k' - k, ⟨Or.inr ?_, ?_⟩, fun i hi' hp => ?_⟩
      · rw [← run_add, Nat.add_sub_cancel' hkk]; exact hf'.1
      · rw [← run_add, Nat.add_sub_cancel' hkk]; exact hf'.1
      · rw [← run_add] at hp
        rcases hp with hp | hp
        · rw [run_x₀] at hp; linarith [ht.2 (k + i) (by omega)]
        · exact hf'.2 (k + i) (by omega) hp)
  have hla := leave_as (G := G) (by linarith)
  have h2 : Pr {ω | ∃ k, First r E k ω ∧ unv V k ω = ∅ ∧ ∀ j ≤ k, nm (pos ω j) ≤ G} =
      Pr {ω | mis r V E ω = ∅ ∧ E ≤ Cnt r G ω} := by
    refine measureReal_congr ?_
    filter_upwards [first_as hr E, hla] with ω ⟨k, hk⟩ hi
    have ht := tau_spec hi
    refine propext ⟨?_, ?_⟩
    · rintro ⟨k', hk', h3, h4⟩
      refine ⟨by rw [mis_eq hk']; exact h3, hk'.1.trans (c_mono r st₀ ω ?_)⟩
      by_contra h5
      linarith [h4 _ (not_le.1 h5).le, ht.1]
    · rintro ⟨h3, h4⟩
      refine ⟨k, hk, by rw [← mis_eq hk]; exact h3, fun j hj => ?_⟩
      obtain ⟨k'', hk'', hf⟩ := exists_first (r := r) (E := E) (j := tau G ω) (ω := ω) h4
      have hkk := hk.unique hf
      subst hkk
      rcases lt_or_eq_of_le (hj.trans hk'') with h5 | h5
      · exact ht.2 j h5
      · have h6 : j = k := by omega
        have h7 := (hk.exit hr0 hE).1.2.2
        rw [run_x₀] at h7; rw [h6]; linarith
  rw [h2] at h1
  refine h1.trans (Pr_mono_ae ?_)
  filter_upwards [hla] with ω hi h3 using h3 hi

/-- The first moment bound for the number of missed sites. -/
lemma mis_markov {r : ℝ} (V : Finset Site) (E : ℕ) {q x : ℝ} (hx : 0 < x)
    (h : ∀ y ∈ V, Pr (Miss r {y} E st₀) ≤ q) :
    Pr {ω | x ≤ ((mis r V E ω).card : ℝ)} ≤ V.card * q / x := by
  refine (cheb (mis_integrable r V E fun j => (j : ℝ)) (fun _ => Nat.cast_nonneg _) hx).trans ?_
  refine div_le_div_of_nonneg_right ?_ hx.le
  rw [mean_mis]
  refine (Finset.sum_le_sum h).trans (le_of_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

variable {ι : Type*} {l : Filter ι} {m : ι → ℕ} {b r : ι → ℝ}

/-- The joint form of the first moment bound on the range. -/
lemma mis_markov_joint (hM : Mid l m b r) {η : ℝ} (hη : 0 < η) : ∀ᶠ i in l, ∀ E : ℕ, 1 ≤ E → ∀ x : ℝ, 0 < x →
    PP {p | Inside (r i) (rng (m i) p.1) ∧ x ≤ ((mis (r i) (rng (m i) p.1) E p.2).card : ℝ)} ≤
      (m i + 1) * (2 * Real.exp (-(((E - 1 : ℕ) : ℝ) * ((1 - η) * cc / Real.log (m i))))) / x := by
  filter_upwards [miss_first hM hη] with i hi E hE x hx
  refine (PP_rng_and_le (m i) (P := Inside (r i)) (Q := fun V ω => x ≤ ((mis (r i) V E ω).card : ℝ))
    (fun V => meas_mis (r i) V E fun T => x ≤ (T.card : ℝ)) (c := (m i + 1) *
      (2 * Real.exp (-(((E - 1 : ℕ) : ℝ) * ((1 - η) * cc / Real.log (m i))))) / x) fun ζ hζ => ?_).trans
    (mul_le_of_le_one_right (by positivity) (Pr_le_one _))
  refine (mis_markov _ E hx fun y hy => (hi y (hζ y hy) E hE).1).trans ?_
  gcongr
  exact_mod_cast card_rng_le _ _

lemma cover_chain_joint {r G : ℝ} (hr : 2 ≤ r) (hrG : 2 * r + 1 ≤ G) (hd : 2 * eps r ≤ al G - al (2 * r))
    {E E' : ℕ} (hE : 1 ≤ E) (hEE : E ≤ E') (m : ℕ) :
    (1 - lamU r G ^ (E' - E)) * PP {p | mis r (rng m p.1) E p.2 = ∅ ∧ E ≤ Cnt r G p.2} ≤
      PP {p | unvG G (rng m p.1) p.2 = ∅} - Pr {ω | E' ≤ Cnt r G ω} +
        PP {p | Inside r (rng m p.1) ∧ 1 ≤ ((mis r (rng m p.1) E' p.2).card : ℝ)} +
        Pr {η | ¬ Inside r (rng m η)} := by
  have hm1 : ∀ V : Finset Site, MeasurableSet {ω | mis r V E ω = ∅ ∧ E ≤ Cnt r G ω} := fun V =>
    (meas_mis r V E fun T => T = ∅).inter (measurable_Cnt r G (MeasurableSet.of_discrete (s := Ici E)))
  have hm2 : ∀ V : Finset Site, MeasurableSet {ω | unvG G V ω = ∅ ∧ Cnt r G ω < E'} := fun V =>
    (measurable_unvG G V fun T => T = ∅).inter (measurable_Cnt r G (MeasurableSet.of_discrete (s := Iio E')))
  have h1 : (1 - lamU r G ^ (E' - E)) * PP {p | mis r (rng m p.1) E p.2 = ∅ ∧ E ≤ Cnt r G p.2} ≤
      PP {p | unvG G (rng m p.1) p.2 = ∅ ∧ Cnt r G p.2 < E'} := by
    rw [PP_rng m hm1, PP_rng m hm2, ← integral_const_mul]
    exact integral_mono ((int_rng m fun V => Pr {ω | mis r V E ω = ∅ ∧ E ≤ Cnt r G ω}).const_mul _)
      (int_rng m fun V => Pr {ω | unvG G V ω = ∅ ∧ Cnt r G ω < E'}) fun η => cover_chain hr hrG hd hE hEE _
  have h2 : PP {p | p.2 ∈ {ω | E' ≤ Cnt r G ω}} ≤
      PP {p | unvG G (rng m p.1) p.2 = ∅ ∧ ¬ Cnt r G p.2 < E'} +
        (PP {p | Inside r (rng m p.1) ∧ 1 ≤ ((mis r (rng m p.1) E' p.2).card : ℝ)} +
          PP {p | p.1 ∈ {η | ¬ Inside r (rng m η)}}) := by
    refine (PP_mono_ae ?_).trans ((PP_union _ _).trans (add_le_add_right (PP_union _ _) _))
    have h3 : ∀ᵐ ω ∂W, ∀ c V, E' ≤ c → mis r V c ω ⊆ mis r V E' ω := by
      have h4 : ∀ᵐ ω ∂W, ∀ c, ∃ k, First r c k ω := ae_all_iff.2 fun c => first_as hr c
      filter_upwards [h4] with ω hω c V hc
      obtain ⟨k, hk⟩ := hω E'; obtain ⟨k', hk'⟩ := hω c
      rw [mis_eq hk, mis_eq hk']
      refine unv_anti V ?_ ω
      by_contra h1
      exact hk.2 k' (not_le.1 h1) (hc.trans hk'.1)
    filter_upwards [PP_ae_snd h3, PP_ae_snd (unvG_ae hr hrG)] with p h5 h6 h7
    by_cases hI : Inside r (rng m p.1)
    · by_cases h8 : mis r (rng m p.1) E' p.2 = ∅
      · refine Or.inl ⟨?_, not_lt.2 h7⟩
        rw [(h6 _ hI).2]
        exact Finset.subset_empty.1 (h8 ▸ h5 _ _ h7)
      · exact Or.inr (Or.inl ⟨hI, by exact_mod_cast Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 h8)⟩)
    · exact Or.inr (Or.inr hI)
  rw [PP_snd (show MeasurableSet {ω | E' ≤ Cnt r G ω} from
    measurable_Cnt r G (MeasurableSet.of_discrete (s := Ici E')))] at h2
  have h3 := PP_fst_le {η | ¬ Inside r (rng m η)}
  have h4 : PP {p | unvG G (rng m p.1) p.2 = ∅ ∧ Cnt r G p.2 < E'} +
      PP {p | unvG G (rng m p.1) p.2 = ∅ ∧ ¬ Cnt r G p.2 < E'} = PP {p | unvG G (rng m p.1) p.2 = ∅} :=
    measureReal_inter_add_sdiff (s := {p : Steps × Steps | unvG G (rng m p.1) p.2 = ∅})
      (t := {p : Steps × Steps | Cnt r G p.2 < E'})
      (measurable_snd (measurable_Cnt r G (MeasurableSet.of_discrete (s := Iio E'))))
  linarith

/-- The time scale `t = e^{s L²} L`. -/
lemma time_scale {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : Tendsto L l atTop) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun i => Real.log (⌈Real.exp (s * L i ^ 2 / 2) ^ 2 * L i⌉₊ : ℕ) / L i ^ 2) l (𝓝 s) := by
  let G : ι → ℝ := fun i => Real.exp (s * L i ^ 2 / 2)
  let t : ι → ℕ := fun i => ⌈G i ^ 2 * L i⌉₊
  change Tendsto (fun i => Real.log (t i) / L i ^ 2) l (𝓝 s)
  have h1 : Tendsto (fun i => s + (L i)⁻¹) l (𝓝 s) := by
    have := hL.inv_tendsto_atTop.const_add s; simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  all_goals
    filter_upwards [hL.eventually_ge_atTop 1] with i hi
    have hL0 : 0 < L i := by linarith
    have hG2 : G i ^ 2 = Real.exp (s * L i ^ 2) := by
      simp only [G]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hGL : 1 ≤ G i ^ 2 * L i := by
      rw [hG2]; exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) hi
    have h2 : G i ^ 2 * L i ≤ t i := Nat.le_ceil _
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (Real.log_le_log (by linarith) h2)
    rw [hG2, Real.log_mul (Real.exp_pos _).ne' hL0.ne', Real.log_exp]
    linarith [Real.log_nonneg hi]
  · rw [div_le_iff₀ (by positivity)]
    have h3 : (t i : ℝ) ≤ 2 * (G i ^ 2 * L i) := by
      have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ G i ^ 2 * L i)).le
      simp only [t]; linarith
    have h4 : 2 * (G i ^ 2 * L i) ≤ Real.exp (s * L i ^ 2 + L i) := by
      rw [Real.exp_add, hG2, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h5 := Real.quadratic_le_exp_of_nonneg hL0.le
      nlinarith
    have h5 := Real.log_le_log (by linarith : (0 : ℝ) < t i) (h3.trans h4)
    rw [Real.log_exp] at h5
    refine h5.trans (le_of_eq ?_)
    field_simp

/-- Passing from an exit to a deterministic time. -/
lemma unvG_time (G : ℝ) (m t : ℕ) : PP {p | unvG G (rng m p.1) p.2 = ∅} ≤
    PP {p | unv (rng m p.1) t p.2 = ∅} + Pr {ω | ¬ tau G ω ≤ t} := by
  refine (PP_mono (D' := {p | unv (rng m p.1) t p.2 = ∅} ∪ {p | p.2 ∈ {ω | ¬ tau G ω ≤ t}}) ?_).trans
    ((PP_union _ _).trans (add_le_add_right (PP_snd_le _) _))
  intro p hp
  by_cases h11 : tau G p.2 ≤ t
  · left
    have hp' : unv (rng m p.1) (tau G p.2) p.2 = ∅ := hp
    exact Finset.subset_empty.1 (hp' ▸ unv_anti _ h11 p.2)
  · exact Or.inr h11

/-- Above the threshold the first moment is small. -/
lemma above_numeric {m L η K c : ℝ} (hm : 1 ≤ m) (hL : 0 < L) (hLm : Real.exp L = m) (hc : 0 < c)
    (hη : 0 < η) (hη1 : η < 1 / 2) (hK : (1 + η) * L ^ 2 / c ≤ K) :
    (m + 1) * (2 * Real.exp (-(K * ((1 - η / 4) * c / L)))) ≤ 4 * Real.exp (-(η / 4 * L)) := by
  have h11 : (1 + η / 4) * L ≤ K * ((1 - η / 4) * c / L) := by
    calc (1 + η / 4) * L ≤ (1 + η) * (1 - η / 4) * L := by gcongr; nlinarith
      _ = (1 + η) * L ^ 2 / c * ((1 - η / 4) * c / L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (div_nonneg (mul_nonneg (by linarith) hc.le) hL.le)
  calc (m + 1) * (2 * Real.exp (-(K * ((1 - η / 4) * c / L)))) ≤
        (2 * m) * (2 * Real.exp (-((1 + η / 4) * L))) := by gcongr; linarith
    _ = 4 * Real.exp (-(η / 4 * L)) := by
      have hm0 : 0 < m := by linarith
      rw [show -((1 + η / 4) * L) = -(η / 4 * L) + -L by ring, Real.exp_add, Real.exp_neg L, hLm]
      field_simp; norm_num

/-- The estimate at one index that gives equation (7). -/
lemma threshold_step {r G s a ρ η q : ℝ} {m k : ℕ} (hc : 0 < cc) (hs : 0 < s) (ha : 0 < a) (hsa : 2 / s ≤ a / 4)
    (hρd : ρ = 1 - Real.exp (-((1 - q) / (4 * s)))) (hρ : 0 < ρ) (hη : 0 < η) (hη1 : η < 1 / 2)
    (hη2 : Real.exp (-1 / s) - ρ * a / 16 < Real.exp (-(1 + 5 * η) / s)) (hq1 : q < 1) (hk1 : 1 ≤ k)
    (e1 : 4 ≤ r) (e2 : 2 * r + 1 ≤ G) (e3 : 0 < al G - al r)
    (e4 : 2 * eps r ≤ al G - al (2 * r))
    (e7 : 0 ≤ lamL r G) (hGi : 2 * Real.log G = s * Real.log m ^ 2) (hG0 : 0 < G) (hm2 : 2 ≤ m)
    (hL1 : 1 ≤ Real.log m) (h1 : cc * k / Real.log m ^ 2 ≤ q)
    (h2 : ∀ k : ℕ, Real.exp (-((1 + η) * k * (cc / (2 * Real.log G)))) ≤ Pr {ω | k + 1 ≤ Cnt r G ω} ∧
      Pr {ω | k + 1 ≤ Cnt r G ω} ≤ Real.exp (-((1 - η) * k * (cc / (2 * Real.log G)))))
    (h3 : PP {p | unv (rng m p.1) (⌈G ^ 2 * Real.log m⌉₊) p.2 = ∅} ≤ Real.exp (-1 / s) + ρ * a / 16)
    (h5 : ∀ E : ℕ, 1 ≤ E → ∀ x : ℝ, 0 < x →
      PP {p | Inside r (rng m p.1) ∧ x ≤ ((mis r (rng m p.1) E p.2).card : ℝ)} ≤
        (m + 1) * (2 * Real.exp (-(((E - 1 : ℕ) : ℝ) * ((1 - η / 4) * cc / Real.log m)))) / x)
    (h6 : 4 * Real.exp (-(η / 4 * Real.log m)) < ρ * a / 16)
    (h7 : Pr {ζ | ¬ Inside r (rng m ζ)} < ρ * a / 16)
    (h8 : cc * (Real.log m ^ 2)⁻¹ < min η (1 - q) / 2) (h9 : 4 * (Real.log m)⁻¹ < ρ * a / 16)
    (h10 : cc / 2 ≤ 2 * Real.log G * (1 - lamU r G)) :
    PP {p | mis r (rng m p.1) k p.2 = ∅} < a := by
  obtain ⟨t, htd⟩ : ∃ t, t = ⌈G ^ 2 * Real.log m⌉₊ := ⟨_, rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K, K = ⌈(1 + η) * Real.log m ^ 2 / cc⌉₊ + 1 := ⟨_, rfl⟩
  rw [← htd] at h3
  have hr : 2 ≤ r := by linarith
  set L := Real.log m with hLd
  have hL0 : 0 < L := by linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hk2 : (k : ℝ) ≤ q * L ^ 2 / cc := by
    rw [div_le_iff₀ (by positivity)] at h1; rw [le_div_iff₀ hc]; linarith
  have hK1 : (1 + η) * L ^ 2 / cc ≤ ((K - 1 : ℕ) : ℝ) := by
    rw [hKd, Nat.add_sub_cancel]; exact Nat.le_ceil _
  have hK2 : ((K - 1 : ℕ) : ℝ) ≤ (1 + 2 * η) * L ^ 2 / cc := by
    rw [hKd, Nat.add_sub_cancel]
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    have h11 : cc * (L ^ 2)⁻¹ < η := h8.trans_le (by
      have := min_le_left η (1 - q); linarith)
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at h11
    rw [div_add_one hc.ne']
    refine div_le_div_of_nonneg_right ?_ hc.le
    linarith
  have hKcast : ((K : ℕ) : ℝ) = ((K - 1 : ℕ) : ℝ) + 1 := by
    have : K = (K - 1) + 1 := by omega
    exact_mod_cast this
  have hkK : k ≤ K := by
    have : (k : ℝ) ≤ K := by
      rw [hKcast]
      have : q * L ^ 2 / cc ≤ (1 + η) * L ^ 2 / cc := by gcongr; linarith
      linarith
    exact_mod_cast this
  -- the continuation probability
  have hcont : ρ ≤ 1 - lamU r G ^ (K - k) := by
    have hlU : 0 ≤ lamU r G := e7.trans (by
      unfold lamL lamU
      have := eps_nonneg (r := r) (by linarith)
      gcongr; linarith)
    have h11 := one_sub_pow_le (x := 1 - lamU r G) (by linarith) (K - k)
    rw [sub_sub_cancel] at h11
    rw [hρd]
    refine sub_le_sub_left (h11.trans (Real.exp_le_exp.2 (neg_le_neg ?_))) 1
    rw [hGi] at h10
    have h12 : cc / (2 * (s * L ^ 2)) ≤ 1 - lamU r G := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h13 : (1 - q) * L ^ 2 / cc ≤ ((K - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkK, hKcast]
      have h14 : (1 - q) * L ^ 2 / cc = L ^ 2 / cc - q * L ^ 2 / cc := by ring
      have h15 : L ^ 2 / cc ≤ (1 + η) * L ^ 2 / cc := by
        gcongr; exact le_mul_of_one_le_left (sq_nonneg L) (by linarith)
      linarith
    have hq0 : 0 < 1 - q := by linarith
    calc (1 - q) / (4 * s) ≤ (1 - q) / (2 * s) := by gcongr; norm_num
      _ = (1 - q) * L ^ 2 / cc * (cc / (2 * (s * L ^ 2))) := by field_simp
      _ ≤ _ := mul_le_mul h13 h12 (by positivity) (Nat.cast_nonneg _)
  have hchain := cover_chain_joint hr e2 e4 hk1 hkK m
  set x := PP {p | mis r (rng m p.1) k p.2 = ∅ ∧ k ≤ Cnt r G p.2} with hx
  have hx0 : 0 ≤ x := PP_nonneg _
  -- passing from the exit to the time `t`
  have hG1 : 1 ≤ G := by linarith
  have ht0 : 0 < t := htd ▸ Nat.ceil_pos.2 (by positivity)
  have hlate : Pr {ω | ¬ tau G ω ≤ t} < ρ * a / 16 := by
    refine (late_le hG0.le ht0).trans_lt (lt_of_le_of_lt ?_ h9)
    have h11 : G ^ 2 * L ≤ t := htd ▸ Nat.le_ceil _
    calc (G + 1) ^ 2 / (t : ℝ) ≤ (2 * G) ^ 2 / (G ^ 2 * L) := by gcongr; linarith
      _ = 4 * L⁻¹ := by field_simp; norm_num
  have hcov : PP {p | unvG G (rng m p.1) p.2 = ∅} ≤
      PP {p | unv (rng m p.1) t p.2 = ∅} + Pr {ω | ¬ tau G ω ≤ t} :=
    unvG_time _ _ _
  have hcntK : Real.exp (-(1 + 5 * η) / s) ≤ Pr {ω | K ≤ Cnt r G ω} := by
    have h11 := (h2 (K - 1)).1
    rw [show K - 1 + 1 = K by omega, hGi] at h11
    refine le_trans (Real.exp_le_exp.2 ?_) h11
    rw [neg_div]
    refine neg_le_neg ?_
    calc (1 + η) * ((K - 1 : ℕ) : ℝ) * (cc / (s * L ^ 2)) ≤
          (1 + η) * ((1 + 2 * η) * L ^ 2 / cc) * (cc / (s * L ^ 2)) := by gcongr
      _ = (1 + η) * (1 + 2 * η) / s := by field_simp
      _ ≤ (1 + 5 * η) / s := by
        have := mul_le_mul_of_nonneg_left hη1.le hη.le
        gcongr; linarith
  have hmisK : PP {p | Inside r (rng m p.1) ∧ 1 ≤ ((mis r (rng m p.1) K p.2).card : ℝ)} <
      ρ * a / 16 := by
    refine (h5 K (by omega) 1 one_pos).trans_lt (lt_of_le_of_lt ?_ h6)
    rw [div_one]
    exact above_numeric hm1 hL0 (Real.exp_log hm0) hc hη hη1 hK1
  have hxa : x < 5 * a / 16 := by
    have h11 : ρ * x ≤ (1 - lamU r G ^ (K - k)) * x := mul_le_mul_of_nonneg_right hcont hx0
    have h12 : ρ * x < ρ * (5 * a / 16) := by
      have : ρ * (5 * a / 16) = 5 * (ρ * a / 16) := by ring
      linarith
    exact lt_of_mul_lt_mul_left h12 hρ.le
  have hcntk : Pr {ω | ¬ k ≤ Cnt r G ω} ≤ 2 / s := by
    have h11 := (h2 (k - 1)).1
    rw [Nat.sub_add_cancel hk1, hGi] at h11
    have h12 := Pr_compl (show MeasurableSet {ω | k ≤ Cnt r G ω} from
      measurable_Cnt _ _ (MeasurableSet.of_discrete (s := Ici k)))
    change Pr {ω | k ≤ Cnt r G ω}ᶜ ≤ _
    rw [h12]
    have h13 := Real.add_one_le_exp (-((1 + η) * ((k - 1 : ℕ) : ℝ) * (cc / (s * L ^ 2))))
    have h14 : ((k - 1 : ℕ) : ℝ) ≤ 1 * L ^ 2 / cc := by
      have : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
      refine this.trans (hk2.trans ?_)
      gcongr
    have h15 : (1 + η) * ((k - 1 : ℕ) : ℝ) * (cc / (s * L ^ 2)) ≤ 2 / s := by
      calc _ ≤ 2 * (1 * L ^ 2 / cc) * (cc / (s * L ^ 2)) := by gcongr; linarith
        _ = 2 / s := by field_simp
    linarith
  refine lt_of_le_of_lt (b := x + Pr {ω | ¬ k ≤ Cnt r G ω}) ?_ (by linarith)
  refine (PP_mono (D' := {p | mis r (rng m p.1) k p.2 = ∅ ∧ k ≤ Cnt r G p.2} ∪
    {p | p.2 ∈ {ω | ¬ k ≤ Cnt r G ω}}) fun p hp => ?_).trans
    ((PP_union _ _).trans (add_le_add_right (PP_snd_le _) _))
  by_cases h11 : k ≤ Cnt r G p.2
  · exact Or.inl ⟨hp, h11⟩
  · exact Or.inr h11

/-- **Equation (7)**: below the threshold the range is not covered. -/
theorem uncovered (hD : DPRZ) (hM : Mid l m b r) {k : ι → ℕ} (hk1 : ∀ i, 1 ≤ k i) {q : ℝ} (hq1 : q < 1)
    (hq : ∀ᶠ i in l, cc * k i / Real.log (m i) ^ 2 ≤ q) :
    Tendsto (fun i => PP {p | mis (r i) (rng (m i) p.1) (k i) p.2 = ∅}) l (𝓝 0) := by
  have hc := cc_pos
  have hL := hM.L_top
  have hL2 : Tendsto (fun i => Real.log (m i) ^ 2) l atTop := (tendsto_pow_atTop two_ne_zero).comp hL
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun i => ha.trans_le (PP_nonneg _), fun a ha => ?_⟩
  -- the time scale
  set s := max 1 (8 / a) with hsd
  have hs : 0 < s := lt_max_of_lt_left one_pos
  have hsa : 2 / s ≤ a / 4 := by
    rw [div_le_iff₀ hs]
    have : 8 / a ≤ s := le_max_right _ _
    rw [div_le_iff₀ ha] at this; linarith
  set ρ := 1 - Real.exp (-((1 - q) / (4 * s))) with hρd
  have hρ : 0 < ρ := by
    rw [hρd, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact div_pos (by linarith) (by positivity)
  obtain ⟨η, hη, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧
      Real.exp (-1 / s) - ρ * a / 16 < Real.exp (-(1 + 5 * η) / s) := by
    have h1 : Tendsto (fun η : ℝ => Real.exp (-(1 + 5 * η) / s)) (𝓝[>] 0) (𝓝 (Real.exp (-1 / s))) := by
      have : Continuous fun η : ℝ => Real.exp (-(1 + 5 * η) / s) := by fun_prop
      have h2 := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      rwa [show -(1 + 5 * (0 : ℝ)) / s = -1 / s by ring] at h2
    obtain ⟨η, h3, h4, h5⟩ := ((h1.eventually_const_lt (show Real.exp (-1 / s) - ρ * a / 16 < _ by
      have : 0 < ρ * a := by positivity
      linarith)).and (((eventually_lt_nhds (show (0 : ℝ) < 1 / 2 by norm_num)).filter_mono nhdsWithin_le_nhds).and
        self_mem_nhdsWithin)).exists
    exact ⟨η, h5, h4, h3⟩
  let G : ι → ℝ := fun i => Real.exp (s * Real.log (m i) ^ 2 / 2)
  have hG : ∀ i, 2 * Real.log (G i) = s * Real.log (m i) ^ 2 := fun i => by
    simp only [G, Real.log_exp]; ring
  have hwide : Wide l r G :=
    { pos := Eventually.of_forall fun i => Real.exp_pos _
      r_top := hM.r_top
      log_top := by
        simp only [G, Real.log_exp]
        exact (hL2.const_mul_atTop hs).atTop_div_const two_pos
      small := by
        have h1 := (hM.small.const_add (1 / 2)).mul (hL.inv_tendsto_atTop.const_mul (2 / s))
        rw [mul_zero, mul_zero] at h1
        refine h1.congr' ?_
        filter_upwards [hM.log_r, hL.eventually_gt_atTop 0] with i h2 h3
        simp only [G, Real.log_exp, Pi.inv_apply]; rw [h2]; field_simp }
  -- the time
  let t : ι → ℕ := fun i => ⌈G i ^ 2 * Real.log (m i)⌉₊
  have htlim : Tendsto (fun i => Real.log (t i) / Real.log (m i) ^ 2) l (𝓝 s) := time_scale hL hs
  have hmark : Tendsto (fun i => 4 * Real.exp (-(η / 4 * Real.log (m i)))) l (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop (show 0 < η / 4 by positivity))).const_mul 4
    simpa using this
  have hsmall := (hL2.inv_tendsto_atTop.const_mul cc)
  rw [mul_zero] at hsmall
  have hearly : Tendsto (fun i => 4 * (Real.log (m i))⁻¹) l (𝓝 0) := by
    have := hL.inv_tendsto_atTop.const_mul 4; simpa using this
  have hρa : 0 < ρ * a / 16 := by positivity
  filter_upwards [hq, hwide.ev, cnt_bounds hwide hη, cover_up hD hM.m_top hs htlim hρa, hM.ev,
    mis_markov_joint hM (show 0 < η / 4 by positivity), hmark.eventually_lt_const hρa,
    (inside_lim hM).eventually_lt_const hρa, hsmall.eventually_lt_const (show 0 < min η (1 - q) / 2 by
      have : 0 < 1 - q := by linarith
      positivity), hearly.eventually_lt_const hρa, ev_ge_of_lim hwide.lamU_lim (half_lt_self hc)]
    with i h1 ⟨e1, e2, e3, e4, _, _, e7⟩ h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact threshold_step hc hs ha hsa hρd hρ hη hη1 hη2 hq1 (hk1 i) e1 e2 e3 e4 e7 (hG i) (Real.exp_pos _)
    h4.1 h4.2.1 h1 h2 h3 h5 h6 h7 h8 h9 h10

end PlanarShortWindows
