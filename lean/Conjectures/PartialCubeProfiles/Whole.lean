import Conjectures.PartialCubeProfiles.Region
import Conjectures.PartialCubeProfiles.Prob
import Conjectures.PartialCubeProfiles.Crit

/-! # The whole path, and the scale of the cube itself -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-! ### Infinite horizon -/

/-- The statistics of the whole path from `x`, the start included. -/
noncomputable def gam0T (r : ℝ) (x : Site d) (ω : Steps d) : Stat d
  | (none, φ) => (∑' k : ℕ, φ.1 (r⁻¹ • emb (x + pos ω k))) / r ^ d
  | (some V, φ) => (∑' y : Site d, φ.1 (r⁻¹ • emb y) * (1 - allW (wt V) (x - y) ω)) / r ^ d

/-- The statistics `Γ_r(z, {1, 2, …})` of all positions at the times `k ≥ 1`, seen from `z`. -/
noncomputable def gamT (r : ℝ) (z : Site d) (ω : Steps d) : Stat d := gam0T r (pos ω 1 - z) (shift 1 ω)

omit [NeZero d] in
/-- If every site is visited finitely often, the statistics of the prefixes converge to those of the whole path. -/
lemma gam0T_lim {r : ℝ} (hr : 0 < r) (x : Site d) {ω : Steps d} (hω : ∀ u : Site d, {j : ℕ | pos ω j = u}.Finite) :
    Tendsto (fun N => gam0 r x ω N) atTop (𝓝 (gam0T r x ω)) := by
  refine tendsto_pi_nhds.2 ?_
  rintro ⟨o, φ⟩
  obtain ⟨R, hR⟩ := φ.2.2.isCompact.isBounded.subset_ball 0
  have hF : ∀ y : Site d, φ.1 (r⁻¹ • emb y) ≠ 0 → y ∈ gridB d 1 (R * r) := fun y hy => by
    have h1 := hR (subset_tsupport _ hy)
    rw [mem_ball_zero_iff, norm_scale hr, div_lt_iff₀ hr] at h1
    exact mem_gridB_one h1.le
  cases o with
  | none =>
    have hfin : {k : ℕ | φ.1 (r⁻¹ • emb (x + pos ω k)) ≠ 0}.Finite := by
      refine ((gridB d 1 (R * r)).finite_toSet.biUnion fun y _ => hω (y - x)).subset fun k hk => mem_iUnion₂.2 ⟨x + pos ω k, hF _ hk, ?_⟩
      change pos ω k = x + pos ω k - x
      abel
    exact ((summable_of_hasFiniteSupport hfin).hasSum.tendsto_sum_nat).div_const _
  | some V =>
    refine Tendsto.div_const ?_ _
    have e : ∀ f : Site d → ℝ, ∑' y, φ.1 (r⁻¹ • emb y) * f y = ∑ y ∈ gridB d 1 (R * r), φ.1 (r⁻¹ • emb y) * f y := fun f =>
      tsum_eq_sum fun y hy => by by_contra h; exact hy (hF y (left_ne_zero_of_mul h))
    simp only [e]
    refine tendsto_finsetSum _ fun y _ => Tendsto.const_mul _ (tendsto_const_nhds.sub ?_)
    refine ((wt_pat V).allW_lim (x - y) ω).congr fun N => Finset.prod_congr rfl fun t _ => ?_
    congr 1; abel

/-- Almost surely every site is visited finitely often. -/
lemma fin_all (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ u : Site d, {j : ℕ | pos ω j = u}.Finite :=
  ae_all_iff.2 fun u => by simpa only [zero_add] using fin_visits hd 0 u

omit [NeZero d] in
/-- The statistics up to time `N` converge to those of all times `k ≥ 1`. -/
lemma gamT_lim {r : ℝ} (hr : 0 < r) (z : Site d) {ω : Steps d} (hω : ∀ u : Site d, {j : ℕ | pos ω j = u}.Finite) :
    Tendsto (fun N => gam r z ω 0 N) atTop (𝓝 (gamT r z ω)) := by
  refine (gam0T_lim hr (pos ω 1 - z) (ω := shift 1 ω) fun u => ?_).congr fun N => (gam_eq r z ω 0 N).symm
  refine ((hω (pos ω 1 + u)).preimage (f := fun j => 1 + j) (add_right_injective 1).injOn).subset fun j hj => ?_
  change pos ω (1 + j) = pos ω 1 + u
  rw [pos_add, show pos (shift 1 ω) j = u from hj]

lemma Pr_mono_ae {A B : Set (Steps d)} (h : ∀ᵐ ω ∂(W d), ω ∈ A → ω ∈ B) : Pr A ≤ Pr B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

/-- **Formula (7) at infinite time**: the upper bound for the statistics of the whole path, uniform in the starting point. -/
theorem fixed_upper_top (hd : 3 ≤ d) {q : ℝ} (hq : 0 ≤ q) {O : Set (Stat d)} (hO : IsOpen O) (hsub : target d q ∞ ⊆ O) :
    ∃ q' > q, ∀ᶠ r : ℝ in atTop, ∀ x, Pr {ω | gam0T r x ω ∉ O} ≤ Real.exp (-(q' * r ^ (d - 2))) := by
  obtain ⟨O', h1, h2, h3⟩ := (target_compact (b := ∞) hd hq).exists_isOpen_closure_subset (hO.mem_nhdsSet.2 hsub)
  obtain ⟨q', hq', h⟩ := fixed_upper hd hq h1 h2
  refine ⟨q', hq', ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r a1 a2 x
  refine (Pr_mono_ae ?_).trans (a1 x)
  filter_upwards [fin_all hd] with ω hω h4
  by_contra hcon
  have h5 : ∀ N : ℕ, gam0 r x ω N ∈ O' := fun N => by
    by_contra h6; exact hcon ⟨N, le_top, h6⟩
  exact h4 (h3 (mem_closure_of_tendsto (gam0T_lim a2 x hω) (Eventually.of_forall h5)))

/-- **Formula (8) at infinite time**: the lower bound for the statistics of the whole path. -/
theorem fixed_lower_top (hd : 3 ≤ d) {a : ℝ} {h : Eu d → ℝ} (hp : Prof h (2 * d * a) ∞) {O : Set (Stat d)} (hO : IsOpen O)
    (hsub : prof h ∈ O) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ r : ℝ in atTop, Real.exp (-((a + ξ) * r ^ (d - 2))) ≤ Pr {ω | gam0T r 0 ω ∈ O} := by
  obtain ⟨O', h1, h2, h3⟩ := (isCompact_singleton (x := prof h)).exists_isOpen_closure_subset (hO.mem_nhdsSet.2 (singleton_subset_iff.2 hsub))
  obtain ⟨τ, -, -, h4⟩ := fixed_lower hd ENNReal.zero_lt_top hp h1 (h2 rfl) hξ
  filter_upwards [h4, eventually_gt_atTop 0] with r a1 a2
  refine a1.trans (Pr_mono_ae ?_)
  filter_upwards [fin_all hd] with ω hω h5
  refine h3 (mem_closure_of_tendsto (gam0T_lim a2 0 hω) ?_)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (τ * r ^ d)] with M hM
  exact h5 M (by linarith)

/-- **The conditional limit at infinite time.** Given that the whole path visits at least the fraction `p` of the cube, the conditional probability is
exponentially small in `r^(d-2)` that the statistics of the whole path lie outside a neighbourhood of those of the minimiser. -/
theorem fixed_cube_profile_top (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {I : ℝ} {h₀ : Eu d → ℝ} (H : Mini p ∞ I h₀)
    {U : Set (Stat d)} (hU : IsOpen U) (hh : prof h₀ ∈ U) :
    ∃ c > 0, ∀ᶠ r : ℝ in atTop, 0 < Pr (CovEv (d := d) p ∞ r) ∧
      Pr (CovEv p ∞ r ∩ {ω | gamT r 0 ω ∉ U}) ≤ Real.exp (-(c * r ^ (d - 2))) * Pr (CovEv (d := d) p ∞ r) := by
  obtain ⟨O', h1, h2, h3⟩ := (isCompact_singleton (x := prof h₀)).exists_isOpen_closure_subset (hU.mem_nhdsSet.2 (singleton_subset_iff.2 hh))
  obtain ⟨c, hc, h⟩ := fixed_cube_profile hd hp hp1 H.cvr H.min h1 (h2 rfl)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h, eventually_gt_atTop 0] with r a1 a2
  refine ⟨a1.1, (Pr_mono_ae ?_).trans (a1.2.2 rfl)⟩
  filter_upwards [fin_all hd] with ω hω h4
  refine ⟨h4.1, fun hcon => h4.2 (h3 (mem_closure_of_tendsto (gamT_lim a2 0 hω) ?_))⟩
  exact hcon.mono fun N hN => not_not.1 hN

/-! ### The optimal profile -/

/-- **`H_(p,b)(ρ x)` is the minimiser `h_(p, b/ρ^d)`**, for every budget. Its cost is `ρ^(2-d)`. -/
theorem Hpb_mini_budget (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) :
    Mini p (b / ENNReal.ofReal (rho d p b ^ d)) ((rho d p b ^ (d - 2))⁻¹) fun x => Hpb d p b (rho d p b • x) := by
  have hρ := (rho_spec hd hp hp1 hb).1
  have h1 := (Hpb_spec hd hp hp1 hb).cvr hd hρ
  rw [mul_one] at h1
  refine ⟨h1, fun a h' hc => ?_⟩
  have h2 := rho_energy hd hp hp1 hb (Cvr.fsb hd hρ hc)
  rw [inv_le_iff_one_le_mul₀' (pow_pos hρ _)]; exact h2

/-! ### Regions at the scale of the cube itself -/

omit [NeZero d] in
lemma gam_dil {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) (z : Site d) (ω : Steps d) (i N : ℕ) (o : Option (Pat d)) (φ φ' : Tst d)
    (h : ∀ y, φ'.1 y = φ.1 (ρ⁻¹ • y)) : gam (ρ * r) z ω i N (o, φ) = (ρ ^ d)⁻¹ * gam r z ω i N (o, φ') := by
  have e : r / (ρ * r) = ρ⁻¹ := by field_simp
  have e' : φ'.1 = fun y => φ.1 (ρ⁻¹ • y) := funext h
  rw [gam_eq, gam_eq, ← inv_pow]
  cases o with
  | none => simp only [gam0]; rw [occT_scale (mul_pos hρ hr) hr, e, e']
  | some V => simp only [gam0]; rw [trT_scale (mul_pos hρ hr) hr, e, e']

/-- **The limit at the scale of the radii.** If the statistics at the scale `r` converge to those of `h` and `l / r → ρ > 0`, then the statistics at
the scale `l` converge to those of `x ↦ h(ρ x)`. -/
theorem gam_own {ι : Type*} {L : Filter ι} {r l : ι → ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hr : ∀ᶠ a in L, 0 < r a) (hl : Tendsto (fun a => l a / r a) L (𝓝 ρ))
    {z : ι → Site d} {ω : ι → Steps d} {i N : ι → ℕ} {h : Eu d → ℝ} (H : Tendsto (fun a => gam (r a) (z a) (ω a) (i a) (N a)) L (𝓝 (prof h))) :
    Tendsto (fun a => gam (l a) (z a) (ω a) (i a) (N a)) L (𝓝 (prof fun x => h (ρ • x))) := by
  have h1 : Tendsto (fun a => gam (ρ * r a) (z a) (ω a) (i a) (N a)) L (𝓝 (prof fun x => h (ρ • x))) := by
    refine tendsto_pi_nhds.2 ?_
    rintro ⟨o, φ⟩
    let φ' : Tst d := ⟨fun y => φ.1 (ρ⁻¹ • y), φ.2.1.comp (continuous_const_smul _), φ.2.2.comp_smul (inv_ne_zero hρ.ne')⟩
    have e : prof (fun x => h (ρ • x)) (o, φ) = (ρ ^ d)⁻¹ * prof h (o, φ') := by
      cases o with
      | none =>
        simp only [prof, φ']; rw [← int_dil hρ]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
      | some V =>
        simp only [prof, φ']; rw [← int_dil hρ]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    rw [e]
    refine ((tendsto_pi_nhds.1 H (o, φ')).const_mul _).congr' (hr.mono fun a ha => ?_)
    exact (gam_dil ha hρ _ _ _ _ o φ φ' fun _ => rfl).symm
  simp only [gam_eq] at h1 ⊢
  refine gam0_scale (hr.mono fun a ha => mul_pos hρ ha) ?_ h1
  have h2 := hl.div_const ρ
  rw [div_self hρ.ne'] at h2
  refine h2.congr fun a => ?_
  rw [div_div, mul_comm]

/-- **The visited fraction of a region**, when the statistics converge. -/
theorem region_frac (hd : 3 ≤ d) {ι : Type*} {L : Filter ι} {r : ι → ℝ} (hr : Tendsto r L atTop) {z : ι → Site d} {ω : ι → Steps d} {i j : ι → ℕ}
    (hij : ∀ᶠ a in L, 1 ≤ i a ∧ i a ≤ j a) {h : Eu d → ℝ} (hm : Measurable h)
    (hlim : Tendsto (fun a => gam (r a) (z a) (ω a) (i a - 1) (j a + 1 - i a)) L (𝓝 (prof h)))
    {S : Set (Eu d)} (hS : Bornology.IsBounded S) (hfr : volume (frontier S) = 0) (hpos : 0 < volume S) :
    Tendsto (fun a => ({x : Site d | (r a)⁻¹ • emb x ∈ S ∧ z a + x ∈ sites (ω a) (i a) (j a)}.ncard : ℝ) / ({x : Site d | (r a)⁻¹ • emb x ∈ S}.ncard : ℝ)) L
      (𝓝 ((∫ y in S, (1 - Real.exp (-(h y ^ 2 / gg d)))) / volume.real S)) := by
  have key := fun (K : Finset (Site d)) (f : (K → ℕ) → ℝ) (C : ℝ) (hf : ∀ N, |f N| ≤ C) => region_lim hd hr hm hlim K hf hS hfr
  have hfin : ∀ a, 0 < r a → {x : Site d | (r a)⁻¹ • emb x ∈ S}.Finite := fun a ha => by
    obtain ⟨H, hH⟩ := hS.subset_ball 0
    refine (gridB d 1 (r a * H)).finite_toSet.subset fun x hx => ?_
    have h1 := mem_ball_zero_iff.1 (hH hx)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ha.le, inv_mul_lt_iff₀ ha] at h1
    exact mem_gridB_one h1.le
  have t1 := key {0} (fun N => if N ⟨0, Finset.mem_singleton_self 0⟩ = 0 then (0 : ℝ) else 1) 1 fun N => by split_ifs <;> norm_num
  have t2 := key {0} (fun _ => 1) 1 fun N => by norm_num
  simp only [ilc_zero hd (sq_nonneg _)] at t1
  have hsum : ∀ A : Set (Site d), A.Finite → ∑' x : Site d, A.indicator (fun _ => (1 : ℝ)) x = A.ncard := fun A hA => by
    classical
    have e : ∑ x ∈ hA.toFinset, A.indicator (fun _ => (1 : ℝ)) x = ∑ x ∈ hA.toFinset, (1 : ℝ) := Finset.sum_congr rfl fun x hx => indicator_of_mem (by simpa using hx) _
    rw [tsum_eq_sum (s := hA.toFinset) fun x hx => indicator_of_notMem (by simpa using hx) _, e, Finset.sum_const, nsmul_eq_mul, mul_one, ncard_eq_toFinset_card A hA]
  have e0 : ∫ y in S, ∫ _N, (1 : ℝ) ∂(ilc ({0} : Finset (Site d)) (h y ^ 2)) = volume.real S := by
    have : ∀ y, ∫ _N, (1 : ℝ) ∂(ilc ({0} : Finset (Site d)) (h y ^ 2)) = 1 := fun y => by
      have := ilc_prob ({0} : Finset (Site d)) (sq_nonneg (h y)); simp
    simp only [this]; simp [Measure.real]
  rw [e0] at t2
  have t3 := t1.div t2 (ENNReal.toReal_pos hpos.ne' hS.measure_lt_top.ne).ne'
  have e1 : ∀ y, Real.exp (-(ks d * h y ^ 2)) = Real.exp (-(h y ^ 2 / gg d)) := fun y => by
    have h1 := ks_mul_gg hd
    have h2 : gg d ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact zero_ne_one h1
    rw [show ks d = 1 / gg d by rw [eq_div_iff h2, h1]]; congr 2; ring
  simp only [e1] at t3
  refine t3.congr' ?_
  filter_upwards [hr.eventually_gt_atTop 0, hij] with a ha hqa
  have hA := hfin a ha
  have hB : {x : Site d | (r a)⁻¹ • emb x ∈ S ∧ z a + x ∈ sites (ω a) (i a) (j a)}.Finite := hA.subset fun x hx => hx.1
  simp only [Pi.div_apply, mul_one]
  rw [div_div_div_cancel_right₀ (pow_pos ha d).ne', ← hsum _ hA, ← hsum _ hB]
  congr 1
  refine tsum_congr fun x => ?_
  have h1 := hqa.1
  have h2 := hqa.2
  have e2 : pcnt ({0} : Finset (Site d)) (z a) (ω a) (i a - 1) (j a + 1 - i a) x ⟨0, Finset.mem_singleton_self 0⟩ = 0 ↔ z a + x ∉ sites (ω a) (i a) (j a) := by
    rw [pcnt, Finset.card_eq_zero, Finset.filter_eq_empty_iff, sites, Finset.mem_image, show i a - 1 + (j a + 1 - i a) = j a by omega]
    simp only [add_zero, not_exists, not_and, Finset.mem_Ioc, Finset.mem_Icc]
    exact ⟨fun h t ht => h (by omega), fun h t ht => h t (by omega)⟩
  by_cases hx : (r a)⁻¹ • emb x ∈ S
  · by_cases hv : z a + x ∈ sites (ω a) (i a) (j a)
    · simp [e2, hx, hv]
    · simp [e2, hx, hv]
  · simp [hx]

/-- **Boxes at the cube's own scale.** Along every sequence of witnesses with `l / R_n → ρ(p,b)`, the statistics at the scale `l` converge to those of
`h(x) = H_(p,b)(ρ x)`, and the visited fraction of every bounded region of positive volume with null boundary, measured in units of `l`,
converges to the average of `1 - e^(-h²/g)` there. -/
theorem largest_own_scale (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ p : ℝ, 0 < p → p < 1 → ∀ b : ℝ≥0∞, 0 < b →
    ∀ {ι : Type} {L : Filter ι} {n l i j : ι → ℕ} {z : ι → Site d}, Tendsto n L atTop → (∀ᶠ a in L, Qual ω p b (n a) (l a) (z a) (i a) (j a)) →
      Tendsto (fun a => l a / rad d (n a)) L (𝓝 (rho d p b)) →
        Tendsto (fun a => gam (l a) (z a) ω (i a - 1) (j a + 1 - i a)) L (𝓝 (prof fun x => Hpb d p b (rho d p b • x))) ∧
        ∀ S : Set (Eu d), Bornology.IsBounded S → volume (frontier S) = 0 → 0 < volume S →
          Tendsto (fun a => ({x : Site d | (l a : ℝ)⁻¹ • emb x ∈ S ∧ z a + x ∈ sites ω (i a) (j a)}.ncard : ℝ) /
            ({x : Site d | (l a : ℝ)⁻¹ • emb x ∈ S}.ncard : ℝ)) L
            (𝓝 ((∫ y in S, (1 - Real.exp (-(Hpb d p b (rho d p b • y) ^ 2 / gg d)))) / volume.real S)) := by
  filter_upwards [largest_cubes hd] with ω hω p hp hp1 b hb ι L n l i j z hn hq hl
  have hlim := ((hω p hp hp1 b hb).2.2.2.2 hn hq hl).2
  have hr : Tendsto (fun a => rad d (n a)) L atTop := (rad_tendsto hd).comp hn
  have hρ := (rho_spec hd hp hp1 hb).1
  have h1 := gam_own (l := fun a => (l a : ℝ)) (ω := fun _ => ω) hρ (hr.eventually_gt_atTop 0) hl hlim
  have h2 : Tendsto (fun a => (l a : ℝ)) L atTop := (hl.pos_mul_atTop hρ hr).congr' ((hr.eventually_gt_atTop 0).mono fun a ha => div_mul_cancel₀ _ ha.ne')
  exact ⟨h1, fun S hS hfr hpos => region_frac hd h2 (ω := fun _ => ω) (hq.mono fun a ha => ⟨ha.one_le, ha.le⟩)
    ((Hpb_spec hd hp hp1 hb).pr.meas.comp (measurable_const_smul _)) h1 hS hfr hpos⟩

end PartialCubeProfiles
