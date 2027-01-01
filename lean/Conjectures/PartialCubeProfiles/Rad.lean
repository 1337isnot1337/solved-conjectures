import Conjectures.PartialCubeProfiles.Wit

/-! # The size of the largest cubes and their profiles -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

omit [NeZero d] in
lemma Qual.sum_le {ω : Steps d} {p : ℝ} {b : ℝ≥0∞} {n l : ℕ} {z : Site d} {i j : ℕ} (h : Qual ω p b n l z i j) : i - 1 + (j + 1 - i) ≤ n := by
  have := h.one_le; have := h.le; have := h.le_n; omega

/-- **Limits of witnesses.** The conclusion of `upper_all` for the intervals of witnesses gives a profile that covers the fraction `p`. -/
lemma wit_lim (hd : 3 ≤ d) {ω : Steps d} {ι : Type*} {L : Filter ι} [L.NeBot] {n l i j : ι → ℕ} {z : ι → Site d} {p α : ℝ} (hp : 0 ≤ p) {b : ℝ≥0∞} (hn : Tendsto n L atTop)
    (hq : ∀ᶠ a in L, Qual ω p b (n a) (l a) (z a) (i a) (j a)) (hl : Tendsto (fun a => l a / rad d (n a)) L (𝓝 α)) (hα : 0 < α) {h : Eu d → ℝ} {D : ℝ}
    (hh : Prof h D b) (hlim : Tendsto (fun a => gam (rad d (n a)) (z a) ω (i a - 1) (j a + 1 - i a)) L (𝓝 (prof h))) : p * (2 * α) ^ d ≤ cov α h := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨δ, hδ, -, h2, -⟩ := vol_near (d := d) hα hε
  obtain ⟨φ, p1, p2, p3⟩ := cube_test (d := d) (show α + δ / 2 < α + δ by linarith)
  have h3 : p * (2 * α) ^ d ≤ prof h (some (star d), φ) := by
    refine le_of_tendsto_of_tendsto ((((hl.const_mul 2).pow d).const_mul p)) (tendsto_pi_nhds.1 hlim (some (star d), φ)) ?_
    filter_upwards [hq, hl.eventually_lt_const (show α < α + δ / 2 by linarith), ((rad_tendsto hd).comp hn).eventually_gt_atTop 0] with a a1 a2 a3
    have a3' : 0 < rad d (n a) := a3
    refine le_trans ?_ (count_le a3' a1.one_le (by have := a1.le; omega) p1 p2 a2.le)
    refine le_trans ?_ (div_le_div_of_nonneg_right a1.cov (by positivity))
    rw [cube_card, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hp
    push_cast
    rw [← div_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ d
    rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by linarith) a3'.le
  have h4 := (cov_test hh.hom.meas p1 p2 p3).2
  have h5 := cov_diff hh.hom.meas hα.le (show α ≤ α + δ by linarith)
  linarith

/-- The covered volume grows at most quadratically. -/
lemma cov_grow (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Hom h D) {a : ℝ} (ha : 1 ≤ a) : cov a h ≤ ks d * gA d D * (d + 1) ^ 2 * a ^ 2 := by
  have hk := ks_nonneg (d := d)
  have ha0 : 0 < a := by linarith
  have hda : 0 ≤ (d : ℝ) * a := by positivity
  obtain ⟨h1, h2⟩ := H.ball hd 0 (show 0 < (d + 1 : ℝ) * a by positivity)
  have hsub : Qb d a ⊆ Metric.ball 0 ((d + 1) * a) := fun x hx => by
    rw [mem_ball_zero_iff]; have := Qb_norm ha0.le hx; linarith
  calc cov a h ≤ ∫ x in Qb d a, ks d * h x ^ 2 := by
        refine integral_mono (dens_int H.meas a) ((h1.mono_set hsub).const_mul _) fun x => ?_
        have := Real.add_one_le_exp (-(ks d * h x ^ 2))
        simp only [dens]; linarith
    _ = ks d * ∫ x in Qb d a, h x ^ 2 := integral_const_mul _ _
    _ ≤ ks d * ∫ x in Metric.ball 0 ((d + 1) * a), h x ^ 2 :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set h1 (ae_of_all _ fun x => sq_nonneg _) hsub.eventuallyLE) hk
    _ ≤ ks d * (gA d D * ((d + 1) * a) ^ 2) := mul_le_mul_of_nonneg_left h2 hk
    _ = _ := by ring

/-- The conclusion of `upper_all`. -/
def Upp (ω : Steps d) : Prop := ∀ (ι : Type) (L : Ultrafilter ι) (n : ι → ℕ) (z : ι → Site d) (i N : ι → ℕ) (b : ℝ≥0∞),
    Tendsto n L atTop → (∀ᶠ a in L, i a + N a ≤ n a) → (∀ᶠ a in L, (N a : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d (n a) ^ d)) →
      ∃ h, Prof h (2 * d) b ∧ Tendsto (fun a => gam (rad d (n a)) (z a) ω (i a) (N a)) L (𝓝 (prof h))

/-- **All radii are of order `R_n`.** -/
lemma wit_bdd (hd : 3 ≤ d) {ω : Steps d} (hω : Upp ω) {p : ℝ} (hp : 0 < p) (b : ℝ≥0∞) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ l z i j, Qual ω p b n l z i j → l ≤ K * rad d n := by
  set C := ks d * gA d (2 * d) * (d + 1) ^ 2
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg ks_nonneg (gA_nonneg _)) (by positivity)
  set q := p / 4 ^ d
  have hq : 0 < q := by positivity
  set K := C / q + 1
  have hK1 : 1 ≤ K := by have : 0 ≤ C / q := by positivity
                         linarith
  refine ⟨4 * K, by positivity, ?_⟩
  by_contra hcon
  have : ∀ m : ℕ, ∃ n ≥ m, ∃ l z i j, Qual ω p b n l z i j ∧ 4 * K * rad d n < l := fun m => by
    obtain ⟨n, h1, h2⟩ := ((not_eventually.1 hcon).and_eventually (eventually_ge_atTop m)).exists
    push Not at h1
    exact ⟨n, h2, h1⟩
  choose n hn l z i j hq1 hq2 using this
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have hyp : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hr := (rad_tendsto hd).comp hnt
  let m : ℕ → ℕ := fun k => ⌊K * rad d (n k)⌋₊
  have h1 : ∀ᶠ k in atTop, ∃ z', Qual ω q b (n k) (m k) z' (i k) (j k) := by
    filter_upwards [hr.eventually_ge_atTop 2] with k hk
    have hk' : 2 ≤ rad d (n k) := hk
    have h2 : (m k : ℝ) ≤ K * rad d (n k) := Nat.floor_le (by positivity)
    have h3 : 3 * (2 * (m k : ℝ) + 1) ≤ 2 * l k + 1 := by nlinarith [hq2 k]
    obtain ⟨z', h4⟩ := sub_cube (hq1 k).cov hp.le (m := m k) (by exact_mod_cast h3)
    exact ⟨z', (hq1 k).one_le, (hq1 k).le, (hq1 k).le_n, (hq1 k).len, h4⟩
  have h1' : ∀ k, ∃ z', (∃ z', Qual ω q b (n k) (m k) z' (i k) (j k)) → Qual ω q b (n k) (m k) z' (i k) (j k) := fun k => by
    by_cases h : ∃ z', Qual ω q b (n k) (m k) z' (i k) (j k)
    · obtain ⟨z', h⟩ := h; exact ⟨z', fun _ => h⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose z' hz' using h1'
  have h2 : ∀ᶠ k in atTop, Qual ω q b (n k) (m k) (z' k) (i k) (j k) := h1.mono hz'
  have h3 : Tendsto (fun k => (m k : ℝ) / rad d (n k)) atTop (𝓝 K) := (tendsto_nat_floor_mul_div_atTop (show 0 ≤ K by linarith)).comp hr
  obtain ⟨h, h4, h5⟩ := hω ℕ (hyperfilter ℕ) n z' (fun k => i k - 1) (fun k => j k + 1 - i k) b (hnt.mono_left hyp)
    ((h2.filter_mono hyp).mono fun k h => h.sum_le) ((h2.filter_mono hyp).mono fun k h => h.len)
  have h6 := wit_lim hd hq.le (hnt.mono_left hyp) (h2.filter_mono hyp) (h3.mono_left hyp) (by linarith) h4 h5
  have h7 := cov_grow hd h4.hom hK1
  have h8 : K ^ 3 ≤ (2 * K) ^ d := (pow_le_pow_left₀ (by linarith) (by linarith) 3).trans (pow_le_pow_right₀ (by linarith) hd)
  have h9 : q * K ^ 3 ≤ C * K ^ 2 := (mul_le_mul_of_nonneg_left h8 hq.le).trans (h6.trans h7)
  have h10 : q * K = C + q := by simp only [K]; field_simp
  have h11 : q * K ^ 3 = (C + q) * K ^ 2 := by rw [← h10]; ring
  have : 0 < q * K ^ 2 := by positivity
  nlinarith

/-- The conclusion of `lower_all`. -/
def Low (ω : Steps d) : Prop := ∀ b : ℝ≥0∞, 0 < b → ∀ h, Prof h (2 * d) b → ∀ O : Set (Stat d), IsOpen O → prof h ∈ O →
    (b < ∞ → ∀ᶠ n in atTop, ∃ z i, i + lng d b n ≤ n ∧ gam (rad d n) z ω i (lng d b n) ∈ O) ∧
    (b = ∞ → ∀ᶠ n in atTop, ∃ z, gam (rad d n) z ω 0 n ∈ O)

omit [NeZero d] in
lemma lng_le {b : ℝ≥0∞} (n : ℕ) (hbt : b < ∞) : ((lng d b n : ℕ) : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d n ^ d) := by
  have h0 : 0 ≤ rad d n := scl_nonneg (Real.log_natCast_nonneg _)
  rw [← ENNReal.ofReal_toReal hbt.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [lng, ENNReal.ofReal_toReal hbt.ne]
  exact Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg (by positivity))

/-- **All radii below `ρ R_n` are attained.** -/
lemma wit_exists (hd : 3 ≤ d) {ω : Steps d} (hω : Low ω) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) {a : ℝ} (ha : 0 < a) (har : a < rho d p b) :
    ∀ᶠ n in atTop, ∃ z i j, Qual ω p b n ⌊a * rad d n⌋₊ z i j := by
  obtain ⟨H, h1, h2⟩ := Ca_slack hd hp hp1 (c := 1) ha (by rw [ENNReal.ofReal_one]; exact Ca_lt hd hp hp1 hb ha har)
  rw [mul_one] at h1
  set η := cov a H - p * (2 * a) ^ d
  have hη : 0 < η := sub_pos.2 h2
  obtain ⟨δ, h3, h4, -, h5⟩ := vol_near (d := d) ha (half_pos hη)
  obtain ⟨φ, p1, p2, p3⟩ := cube_test (d := d) (show a - δ < a by linarith)
  have h6 := (cov_test h1.hom.meas p1 p2 p3).1
  have h7 := cov_diff h1.hom.meas (show 0 ≤ a - δ by linarith) (show a - δ ≤ a by linarith)
  let O : Set (Stat d) := {S | p * (2 * a) ^ d + η / 2 < S (some (star d), φ)}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_apply _)
  have hHO : prof H ∈ O := by
    change p * (2 * a) ^ d + η / 2 < prof H (some (star d), φ)
    simp only [η] at h5 ⊢; linarith
  obtain ⟨h8, h9⟩ := hω b hb H h1 O hO hHO
  have hr := rad_tendsto hd
  -- the grid error
  have h10 : ∀ᶠ n in atTop, p * (2 * ⌊a * rad d n⌋₊ + 1) ^ d / rad d n ^ d < p * (2 * a) ^ d + η / 2 := by
    have e1 : Tendsto (fun n => p * ((2 * ((⌊a * rad d n⌋₊ : ℝ) / rad d n) + 1 / rad d n)) ^ d) atTop (𝓝 (p * (2 * a + 0) ^ d)) :=
      ((((tendsto_nat_floor_mul_div_atTop ha.le).comp hr).const_mul 2).add (tendsto_const_nhds.div_atTop hr)).pow d |>.const_mul p
    rw [add_zero] at e1
    filter_upwards [e1.eventually_lt_const (show _ < p * (2 * a) ^ d + η / 2 by linarith), hr.eventually_gt_atTop 0] with n a1 a2
    refine lt_of_eq_of_lt ?_ a1
    rw [mul_div_assoc, ← div_pow]; congr 2; field_simp
  have fin : ∀ n z i N, 0 < rad d n → p * (2 * ⌊a * rad d n⌋₊ + 1) ^ d / rad d n ^ d < p * (2 * a) ^ d + η / 2 → 1 ≤ N → i + N ≤ n →
      (N : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d n ^ d) → gam (rad d n) z ω i N ∈ O → Qual ω p b n ⌊a * rad d n⌋₊ z (i + 1) (i + N) := by
    intro n z i N a1 a2 a3 a4 a5 a6
    have e : i + N + 1 - (i + 1) = N := by omega
    refine ⟨by omega, by omega, a4, by rw [e]; exact a5, ?_⟩
    have a7 := le_count (z := z) (ω := ω) (i := i + 1) (j := i + N) (l := ⌊a * rad d n⌋₊) a1 (by omega) (by omega) p1 p3 (by rw [mul_comm]; exact Nat.lt_floor_add_one _)
    rw [e, Nat.add_sub_cancel] at a7
    have a8 := (a2.trans a6).le.trans a7
    rw [div_le_div_iff_of_pos_right (by positivity)] at a8
    rw [cube_card]; push_cast; exact a8
  rcases eq_or_ne b ∞ with hbt | hbt
  · filter_upwards [h9 hbt, h10, hr.eventually_gt_atTop 0, eventually_ge_atTop 1] with n ⟨z, a1⟩ a2 a3 a4
    refine ⟨z, _, _, fin n z 0 n a3 a2 a4 (by omega) ?_ a1⟩
    rw [hbt, ENNReal.top_mul (ENNReal.ofReal_pos.2 (pow_pos a3 d)).ne']; exact le_top
  · have hbt' := lt_top_iff_ne_top.2 hbt
    have h11 : Tendsto (fun n => b.toReal * rad d n ^ d) atTop atTop :=
      ((tendsto_pow_atTop (NeZero.ne d)).comp hr).const_mul_atTop (ENNReal.toReal_pos hb.ne' hbt)
    filter_upwards [h8 hbt', h10, hr.eventually_gt_atTop 0, h11.eventually_ge_atTop 1] with n ⟨z, i, a0, a1⟩ a2 a3 a4
    exact ⟨z, _, _, fin n z i _ a3 a2 (Nat.le_floor (by exact_mod_cast a4)) a0 (lng_le n hbt') a1⟩

/-- **The largest radius is `(ρ + o(1)) R_n`.** -/
theorem radius_lim (hd : 3 ≤ d) {ω : Steps d} (hu : Upp ω) (hlo : Low ω) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) :
    Tendsto (fun n => (Dn ω p b n : ℝ) / rad d n) atTop (𝓝 (rho d p b)) := by
  have hρ := (rho_spec hd hp hp1 hb).1
  have hd1 : 1 ≤ d := by omega
  obtain ⟨K, hK, hbd⟩ := wit_bdd hd hu hp b
  have hr := rad_tendsto hd
  have hmem : ∀ᶠ n in atTop, ∃ z i j, Qual ω p b n (Dn ω p b n) z i j :=
    (wit_exists hd hlo hp hp1 hb (half_pos hρ) (by linarith)).mono fun n ⟨z, i, j, h⟩ => Dn_mem hd1 hp ⟨_, z, i, j, h⟩
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  have h1 : ∀ᶠ n in (g : Filter ℕ), (Dn ω p b n : ℝ) / rad d n ∈ Icc 0 K := by
    filter_upwards [(hmem.and (hbd.and (hr.eventually_gt_atTop 0))).filter_mono hg] with n ⟨⟨z, i, j, a1⟩, a2, a3⟩
    exact ⟨by positivity, (div_le_iff₀ a3).2 (a2 _ _ _ _ a1)⟩
  obtain ⟨α, hα, hlim⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := K)).ultrafilter_le_nhds (g.map fun n => (Dn ω p b n : ℝ) / rad d n) (le_principal_iff.2 h1)
  have hlim' : Tendsto (fun n => (Dn ω p b n : ℝ) / rad d n) g (𝓝 α) := hlim
  suffices h : α = rho d p b by rwa [← h]
  have hge : rho d p b ≤ α := by
    refine le_of_forall_lt_imp_le_of_dense fun a ha => ?_
    rcases le_or_gt a 0 with h0 | h0
    · exact h0.trans hα.1
    · refine le_of_tendsto_of_tendsto (((tendsto_nat_floor_mul_div_atTop h0.le).comp hr).mono_left hg) hlim' ?_
      filter_upwards [((wit_exists hd hlo hp hp1 hb h0 ha).and (hr.eventually_gt_atTop 0)).filter_mono hg] with n ⟨⟨z, i, j, a1⟩, a2⟩
      exact div_le_div_of_nonneg_right (by exact_mod_cast a1.le_Dn hd1 hp) a2.le
  have hα0 := hρ.trans_le hge
  have : ∀ n, ∃ (z : Site d) (i j : ℕ), (∃ z i j, Qual ω p b n (Dn ω p b n) z i j) → Qual ω p b n (Dn ω p b n) z i j := fun n => by
    by_cases h : ∃ z i j, Qual ω p b n (Dn ω p b n) z i j
    · obtain ⟨z, i, j, h⟩ := h; exact ⟨z, i, j, fun _ => h⟩
    · exact ⟨0, 0, 0, fun h' => absurd h' h⟩
  choose z i j hq using this
  have hq' : ∀ᶠ n in (g : Filter ℕ), Qual ω p b n (Dn ω p b n) (z n) (i n) (j n) := (hmem.mono hq).filter_mono hg
  obtain ⟨h, h4, h5⟩ := hu ℕ g id z (fun k => i k - 1) (fun k => j k + 1 - i k) b hg (hq'.mono fun k h => h.sum_le) (hq'.mono fun k h => h.len)
  refine le_antisymm ?_ hge
  exact (rho_iff hd hp hp1 hb hα0).1 ⟨h, by rwa [mul_one], wit_lim hd hp.le (n := id) hg hq' hlim' hα0 h4 h5⟩

/-- **Every sequence of witnesses of nearly largest radius has the profile `H_(p,b)`.** -/
theorem profile_lim (hd : 3 ≤ d) {ω : Steps d} (hu : Upp ω) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b)
    {ι : Type} {L : Filter ι} {n l i j : ι → ℕ} {z : ι → Site d} (hn : Tendsto n L atTop)
    (hq : ∀ᶠ a in L, Qual ω p b (n a) (l a) (z a) (i a) (j a)) (hl : Tendsto (fun a => l a / rad d (n a)) L (𝓝 (rho d p b))) :
    Tendsto (fun a => gam (rad d (n a)) (z a) ω (i a - 1) (j a + 1 - i a)) L (𝓝 (prof (Hpb d p b))) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_
  have hq' := hq.filter_mono hg
  obtain ⟨h, h4, h5⟩ := hu ι g n z (fun k => i k - 1) (fun k => j k + 1 - i k) b (hn.mono_left hg) (hq'.mono fun k h => h.sum_le) (hq'.mono fun k h => h.len)
  have h6 := wit_lim hd hp.le (hn.mono_left hg) hq' (hl.mono_left hg) (rho_spec hd hp hp1 hb).1 h4 h5
  have h7 := rho_unique hd hp hp1 hb ⟨by rwa [mul_one], h6⟩ (Hpb_spec hd hp hp1 hb)
  have e : prof h = prof (Hpb d p b) := prof_congr (h7.mono fun x hx => by rw [hx])
  rw [← e]; exact h5

/-- **Nearly largest cubes are far away.** -/
theorem escape_lower (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ p : ℝ, 0 < p → p < 1 → ∀ b : ℝ≥0∞, 0 < b → ∀ {ι : Type} {L : Filter ι} {n l i j : ι → ℕ} {z : ι → Site d},
    Tendsto n L atTop → (∀ᶠ a in L, Qual ω p b (n a) (l a) (z a) (i a) (j a)) → Tendsto (fun a => l a / rad d (n a)) L (𝓝 (rho d p b)) →
      ∀ β < (1 / 2 : ℝ), ∀ᶠ a in L, (n a : ℝ) ^ β < ‖emb (z a)‖ := by
  have hall : ∀ᵐ ω ∂(W d), ∀ q : ℚ, (hq : (0 : ℝ) < q ∧ (q : ℝ) < 1 / 2) → ∀ (ι : Type) (L : Ultrafilter ι) (n : ι → ℕ)
    (z : ι → Site d) (i N : ι → ℕ) (b : ℝ≥0∞),
    Tendsto n L atTop → (∀ᶠ a in L, i a + N a ≤ n a) → (∀ᶠ a in L, (N a : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d (n a) ^ d)) →
    (∀ᶠ a in L, ‖emb (z a)‖ ≤ (n a : ℝ) ^ (q : ℝ)) →
      ∃ h, Prof h (2 * d * (2 * q)) b ∧ Tendsto (fun a => gam (rad d (n a)) (z a) ω (i a) (N a)) L (𝓝 (prof h)) :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun hq => upper_ball hd hq.1 hq.2.le
  filter_upwards [hall] with ω hω p hp hp1 b hb ι L n l i j z hn hq hl β hβ
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (max_lt hβ (show (0 : ℝ) < 1 / 2 by norm_num))
  have h3 : β < q := (le_max_left _ _).trans_lt h1
  have h4 : (0 : ℝ) < q := (le_max_right _ _).trans_lt h1
  by_contra hcon
  have hfr : ∃ᶠ a in L, ‖emb (z a)‖ ≤ (n a : ℝ) ^ β := (not_eventually.1 hcon).mono fun a h => not_lt.1 h
  have : (L ⊓ 𝓟 {a | ‖emb (z a)‖ ≤ (n a : ℝ) ^ β}).NeBot := frequently_mem_iff_neBot.1 hfr
  let g := Ultrafilter.of (L ⊓ 𝓟 {a | ‖emb (z a)‖ ≤ (n a : ℝ) ^ β})
  have hg : (g : Filter ι) ≤ L ⊓ 𝓟 {a | ‖emb (z a)‖ ≤ (n a : ℝ) ^ β} := Ultrafilter.of_le _
  have hgL := hg.trans inf_le_left
  have h5 : ∀ᶠ a in (g : Filter ι), ‖emb (z a)‖ ≤ (n a : ℝ) ^ β := (le_principal_iff.1 (hg.trans inf_le_right))
  have hq' := hq.filter_mono hgL
  obtain ⟨h, h6, h7⟩ := hω q ⟨h4, h2⟩ ι g n z (fun k => i k - 1) (fun k => j k + 1 - i k) b (hn.mono_left hgL) (hq'.mono fun k h => h.sum_le) (hq'.mono fun k h => h.len) (by
    filter_upwards [h5, (hn.mono_left hgL).eventually_ge_atTop 1] with a a1 a2
    exact a1.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast a2) h3.le))
  have h8 := wit_lim hd hp.le (hn.mono_left hgL) hq' (hl.mono_left hgL) (rho_spec hd hp hp1 hb).1 h6 h7
  have := rho_energy hd hp hp1 hb ⟨h6, h8⟩
  linarith

end PartialCubeProfiles
