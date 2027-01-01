import Conjectures.PartialCubeProfiles.Wit
import Conjectures.PartialCubeProfiles.Cost
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog

/-! # The probability of covering a fraction of a fixed cube -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

lemma Pr_shift_le (k : ℕ) (A : Set (Steps d)) : Pr (shift k ⁻¹' A) ≤ Pr A :=
  ENNReal.toReal_mono (measure_ne_top _ _) ((mp_shift k).measure_preimage_le A)

/-- The bound (7) for the positions after the first step. -/
lemma walk_upper (hd : 3 ≤ d) {q : ℝ} (hq : 0 ≤ q) {b : ℝ≥0∞} {O : Set (Stat d)} (hO : IsOpen O) (hsub : target d q b ⊆ O) :
    ∃ q' > q, ∀ᶠ r : ℝ in atTop, Pr {ω | ∃ N : ℕ, ENNReal.ofReal (N / r ^ d) ≤ b ∧ gam r 0 ω 0 N ∉ O} ≤ Real.exp (-(q' * r ^ (d - 2))) := by
  have hd0 := d_pos (d := d)
  obtain ⟨Q, hQ, h⟩ := fixed_upper hd hq hO hsub
  obtain ⟨q', h1, h2⟩ := exists_between hQ
  refine ⟨q', h1, ?_⟩
  have hpow : Tendsto (fun r : ℝ => r ^ (d - 2)) atTop atTop := tendsto_pow_atTop (by omega)
  filter_upwards [h, (hpow.const_mul_atTop (sub_pos.2 h2)).eventually_ge_atTop (Real.log (2 * d))] with r a1 a2
  calc _ ≤ Pr (⋃ e ∈ (Finset.univ : Finset (Dir d)), shift 1 ⁻¹' {ω | ∃ N : ℕ, ENNReal.ofReal (N / r ^ d) ≤ b ∧ gam0 r (vec e) ω N ∉ O}) := by
        refine Pr_mono ?_
        rintro ω ⟨N, h3, h4⟩
        refine mem_iUnion₂.2 ⟨ω 0, Finset.mem_univ _, N, h3, ?_⟩
        rw [gam_eq, sub_zero] at h4
        rwa [show pos ω (0 + 1) = vec (ω 0) by simp [pos]] at h4
    _ ≤ ∑ e : Dir d, Real.exp (-(Q * r ^ (d - 2))) := (Pr_biUnion _ _).trans (Finset.sum_le_sum fun e _ => (Pr_shift_le 1 _).trans (a1 _))
    _ = 2 * d * Real.exp (-(Q * r ^ (d - 2))) := by simp; ring
    _ ≤ Real.exp ((Q - q') * r ^ (d - 2)) * Real.exp (-(Q * r ^ (d - 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        rw [← Real.exp_log (show (0 : ℝ) < 2 * d by positivity)]; exact Real.exp_le_exp.2 a2
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

/-- The sites visited at the times `k ≥ 1` with `k ≤ t r^d`, so at all times `k ≥ 1` if `t = ∞`. -/
def rng (t : ℝ≥0∞) (r : ℝ) (ω : Steps d) : Set (Site d) := {x | ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ≥0∞) ≤ t * ENNReal.ofReal (r ^ d) ∧ pos ω k = x}

/-- **The event of (10)**: at least the fraction `p` of the lattice points of `[-r,r]^d` is visited by these times. -/
def CovEv (p : ℝ) (t : ℝ≥0∞) (r : ℝ) : Set (Steps d) :=
  {ω | p * (cube (0 : Site d) ⌊r⌋₊).card ≤ ((↑(cube (0 : Site d) ⌊r⌋₊) ∩ rng t r ω : Set (Site d)).ncard : ℝ)}

omit [NeZero d] in
/-- The number of times `k ≥ 1` up to which (10) looks is allowed. -/
lemma allowed {t : ℝ≥0∞} {r : ℝ} (hr : 0 < r) {N : ℕ} : ENNReal.ofReal (N / r ^ d) ≤ t ↔ (N : ℝ≥0∞) ≤ t * ENNReal.ofReal (r ^ d) := by
  have h1 : 0 < r ^ d := by positivity
  rw [ENNReal.ofReal_div_of_pos h1, ENNReal.ofReal_natCast, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 h1).ne' ENNReal.ofReal_ne_top]

omit [NeZero d] in
/-- The sites visited by a single late allowed time suffice for the event. -/
lemma CovEv.time {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {r : ℝ} {ω : Steps d} (h : ω ∈ CovEv p t r) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ (N₀ : ℝ≥0∞) ≤ t * ENNReal.ofReal (r ^ d) ∧ ∀ N ≥ N₀, p * (cube (0 : Site d) ⌊r⌋₊).card ≤ ((cube (0 : Site d) ⌊r⌋₊ ∩ sites ω 1 N).card : ℝ) := by
  classical
  have hfin : (↑(cube (0 : Site d) ⌊r⌋₊) ∩ rng t r ω : Set (Site d)).Finite := (Finset.finite_toSet _).inter_of_left _
  set F := hfin.toFinset
  have hF : ∀ x ∈ F, ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ≥0∞) ≤ t * ENNReal.ofReal (r ^ d) ∧ pos ω k = x := fun x hx => (hfin.mem_toFinset.1 hx).2
  have h1 : p * (cube (0 : Site d) ⌊r⌋₊).card ≤ (F.card : ℝ) := by
    have h2 : p * (cube (0 : Site d) ⌊r⌋₊).card ≤ ((↑(cube (0 : Site d) ⌊r⌋₊) ∩ rng t r ω : Set (Site d)).ncard : ℝ) := h
    rwa [ncard_eq_toFinset_card _ hfin] at h2
  have hne : F.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (lt_of_lt_of_le (by rw [cube_card]; positivity) h1))
  choose! k hk1 hk2 hk3 using hF
  obtain ⟨x, hx, hmax⟩ := F.exists_max_image k hne
  refine ⟨k x, hk1 x hx, hk2 x hx, fun N hN => h1.trans ?_⟩
  exact_mod_cast Finset.card_le_card fun y hy => by
    refine Finset.mem_inter.2 ⟨(hfin.mem_toFinset.1 hy).1, ?_⟩
    simp only [sites, Finset.mem_image, Finset.mem_Icc]
    exact ⟨k y, ⟨hk1 y hy, (hmax y hy).trans hN⟩, hk3 y hy⟩

/-- **Compactness.** If all profiles of cost `q` that cover the fraction `p` lie in an open set, then the remaining ones
are detected by a single continuous test. -/
lemma cov_sep (hd : 3 ≤ d) {p q : ℝ} (hq : 0 ≤ q) {t : ℝ≥0∞} {V : Set (Stat d)} (hV : IsOpen V) (h : ∀ h : Eu d → ℝ, Cvr p t q h → prof h ∈ V) :
    ∃ (η : ℝ) (φ : Tst d), 0 < η ∧ (∀ x, 0 ≤ φ.1 x ∧ φ.1 x ≤ 1) ∧ (∀ x ∈ Qb d 1, φ.1 x = 1) ∧ target d q t ⊆ {S | S (some (star d), φ) < p * 2 ^ d - η} ∪ V := by
  by_contra hcon
  have hv : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ (2 * (1 + δ)) ^ d - (2 * 1) ^ d < 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨δ, h1, -, h2, -⟩ := vol_near (d := d) one_pos (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨δ, h1, h2⟩
  choose δ hδ hδ2 using hv
  choose φ p1 p2 p3 using fun k => cube_test (d := d) (show (1 : ℝ) < 1 + δ k by linarith [hδ k])
  have hx : ∀ k : ℕ, ∃ h : Eu d → ℝ, Prof h (2 * d * q) t ∧ p * 2 ^ d - 1 / ((k : ℝ) + 1) ≤ prof h (some (star d), φ k) ∧ prof h ∉ V := fun k => by
    by_contra hk
    push Not at hk
    refine hcon ⟨1 / ((k : ℝ) + 1), φ k, by positivity, p1 k, p2 k, ?_⟩
    rintro _ ⟨h, h1, rfl⟩
    by_contra h2
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h2
    exact h2.2 (hk h h1 h2.1)
  choose u u1 u2 u3 using hx
  have hyp : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨h', h1, h2⟩ := prof_limit hd (hyperfilter ℕ) u1 (A := q) (b := t) (fun c hc => Eventually.of_forall fun _ => le_of_lt hc) hq
    (fun c hc => Eventually.of_forall fun _ => le_of_lt hc)
  have h3 : p * 2 ^ d ≤ cov 1 h' := by
    have e1 : Tendsto (fun k : ℕ => p * 2 ^ d - 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 1)) (hyperfilter ℕ) (𝓝 (p * 2 ^ d - 0 - 0)) :=
      ((tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat).sub tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hyp
    rw [sub_zero, sub_zero] at e1
    refine le_of_tendsto_of_tendsto' e1 (cov_lim (Eventually.of_forall fun k => (u1 k).hom.meas) h1.hom.meas h2 one_pos) fun k => ?_
    have a1 := (cov_test (u1 k).hom.meas (p1 k) (p2 k) (p3 k)).2
    have a2 := (cov_diff (u1 k).hom.meas zero_le_one (show (1 : ℝ) ≤ 1 + δ k by linarith [hδ k])).trans (add_le_add_right (hδ2 k).le _)
    have a3 := u2 k
    linarith
  have h4 := h2.eventually (hV.mem_nhds (h h' ⟨h1, h3⟩))
  obtain ⟨k, hk⟩ := h4.exists
  exact u3 k hk

/-- **The upper bound** for the event together with statistics outside an open set at arbitrarily late allowed times. -/
lemma cov_upper (hd : 3 ≤ d) {p q : ℝ} (hq : 0 ≤ q) {t : ℝ≥0∞} {V : Set (Stat d)} (hV : IsOpen V) (h : ∀ h : Eu d → ℝ, Cvr p t q h → prof h ∈ V) :
    ∃ q' > q, ∀ᶠ r : ℝ in atTop,
      Pr {ω | ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ≥0∞) ≤ t * ENNReal.ofReal (r ^ d) ∧ p * (cube (0 : Site d) ⌊r⌋₊).card ≤ ((cube (0 : Site d) ⌊r⌋₊ ∩ sites ω 1 N).card : ℝ) ∧ gam r 0 ω 0 N ∉ V} ≤
        Real.exp (-(q' * r ^ (d - 2))) := by
  obtain ⟨η, φ, hη, p1, p2, hsub⟩ := cov_sep hd hq hV h
  obtain ⟨q', hq', hev⟩ := walk_upper hd hq ((isOpen_lt (continuous_apply _) continuous_const).union hV) hsub
  refine ⟨q', hq', ?_⟩
  have h10 : ∀ᶠ r : ℝ in atTop, p * 2 ^ d - η < p * (2 * ⌊r⌋₊ + 1) ^ d / r ^ d := by
    have e1 : Tendsto (fun r : ℝ => p * ((2 * ((⌊r⌋₊ : ℝ) / r) + 1 / r)) ^ d) atTop (𝓝 (p * (2 * 1 + 0) ^ d)) :=
      (((tendsto_nat_floor_div_atTop).const_mul 2).add (tendsto_const_nhds.div_atTop tendsto_id)).pow d |>.const_mul p
    rw [add_zero, mul_one] at e1
    filter_upwards [e1.eventually_const_lt (show p * 2 ^ d - η < _ by linarith), eventually_gt_atTop 0] with r a1 a2
    refine lt_of_lt_of_eq a1 ?_
    rw [mul_div_assoc, ← div_pow]; congr 2; field_simp
  filter_upwards [hev, h10, eventually_gt_atTop 0] with r a1 a2 a3
  refine (Pr_mono ?_).trans a1
  rintro ω ⟨N, hN, h1, h2, h3⟩
  refine ⟨N, (allowed a3).2 h1, ?_⟩
  rintro (h4 | h4)
  · have h5 := count_le (z := 0) (ω := ω) (i := 1) (j := N) (l := ⌊r⌋₊) a3 le_rfl (by omega) p1 p2 ((div_le_one a3).2 (Nat.floor_le a3.le))
    rw [Nat.sub_self, Nat.add_sub_cancel] at h5
    have h6 := div_le_div_of_nonneg_right h2 (show 0 ≤ r ^ d by positivity)
    rw [cube_card] at h6; push_cast at h6
    have h4' : gam r 0 ω 0 N (some (star d), φ) < p * 2 ^ d - η := h4
    linarith
  · exact h3 h4

lemma CovEv_upper (hd : 3 ≤ d) {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) {t : ℝ≥0∞} (h : ENNReal.ofReal q < Ip (d := d) p t) :
    ∃ q' > q, ∀ᶠ r : ℝ in atTop, Pr (CovEv (d := d) p t r) ≤ Real.exp (-(q' * r ^ (d - 2))) := by
  obtain ⟨q', h1, h2⟩ := cov_upper hd hq isOpen_empty fun u hu => absurd (Ip_le hd hp hu) (not_le.2 h)
  refine ⟨q', h1, h2.mono fun r hr => (Pr_mono fun ω hω => ?_).trans hr⟩
  obtain ⟨N, h3, h4, h5⟩ := CovEv.time hp hω
  exact ⟨N, h3, h4, h5 N le_rfl, notMem_empty _⟩

/-- **The lower bound.** -/
lemma CovEv_lower (hd : 3 ≤ d) {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} (h : Ip (d := d) p t < ENNReal.ofReal q) :
    ∀ᶠ r : ℝ in atTop, Real.exp (-(q * r ^ (d - 2))) ≤ Pr (CovEv (d := d) p t r) := by
  have hd0 := d_pos (d := d)
  have h1 : ENNReal.ofReal (tz d p) < t := by
    by_contra hcon; rw [(Ip_top hd hp hp1).2 (not_lt.1 hcon)] at h; exact not_top_lt h
  obtain ⟨I, u, hI, H, hmin⟩ := exists_min hd hp hp1 h1
  rw [Ip_eq hd hp H hmin, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hI.le] at h
  obtain ⟨u', t', ht', h2, h3⟩ := slack hd hp hp1 h1 H (half_pos (sub_pos.2 h))
  set η := cov 1 u' - p * 2 ^ d
  have hη : 0 < η := sub_pos.2 h3
  obtain ⟨δ, b1, b2, -, b3⟩ := vol_near (d := d) one_pos (half_pos hη)
  obtain ⟨φ, p1, p2, p3⟩ := cube_test (d := d) (show 1 - δ < 1 by linarith)
  have h6 := (cov_test h2.hom.meas p1 p2 p3).1
  have h7 := (cov_diff h2.hom.meas (show 0 ≤ 1 - δ by linarith) (show 1 - δ ≤ 1 by linarith)).trans (add_le_add_right b3.le _)
  let O : Set (Stat d) := {S | p * 2 ^ d + η / 4 < S (some (star d), φ)}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_apply _)
  have hHO : prof u' ∈ O := by
    change p * 2 ^ d + η / 4 < prof u' (some (star d), φ)
    simp only [η] at h7 ⊢; linarith
  obtain ⟨τ, hτ, hτt, hev⟩ := fixed_lower hd (bot_le.trans_lt h1) (h2.mono le_rfl ht'.le) hO hHO (half_pos (sub_pos.2 h))
  have h10 : ∀ᶠ r : ℝ in atTop, (p * (2 * ⌊r⌋₊ + 1) ^ d + 1) / r ^ d < p * 2 ^ d + η / 4 := by
    have e1 : Tendsto (fun r : ℝ => p * ((2 * ((⌊r⌋₊ : ℝ) / r) + 1 / r)) ^ d + 1 / r ^ d) atTop (𝓝 (p * (2 * 1 + 0) ^ d + 0)) :=
      ((((tendsto_nat_floor_div_atTop).const_mul 2).add (tendsto_const_nhds.div_atTop tendsto_id)).pow d |>.const_mul p).add
        (tendsto_const_nhds.div_atTop (tendsto_pow_atTop (NeZero.ne d)))
    rw [add_zero, add_zero, mul_one] at e1
    filter_upwards [e1.eventually_lt_const (show _ < p * 2 ^ d + η / 4 by linarith), eventually_gt_atTop 0] with r a1 a2
    refine lt_of_eq_of_lt ?_ a1
    rw [add_div, mul_div_assoc, ← div_pow]; congr 3; field_simp
  filter_upwards [hev, h10, eventually_gt_atTop 0, ((tendsto_pow_atTop (NeZero.ne d)).const_mul_atTop hτ).eventually_ge_atTop 1] with r a1 a2 a3 a4
  rw [show I + (q - I) / 2 + (q - I) / 2 = q by ring] at a1
  refine a1.trans (Pr_mono fun ω hω => ?_)
  set M := ⌊τ * r ^ d⌋₊ + 1
  have hM : gam0 r 0 ω M ∈ O := hω M (by
    have := (Nat.lt_floor_add_one (τ * r ^ d)).le
    simp only [M]; push_cast; linarith)
  -- move the walk by one step
  let ω' : Steps d := splice 1 (fun _ => default) ω
  have e1 : gam r (pos ω' 1) ω' 0 M = gam0 r 0 ω M := by rw [gam_eq, sub_self]; simp only [ω']; rw [show 0 + 1 = 1 from rfl, shift_splice]
  have e2 := le_count (r := r) (a := 1) (z := pos ω' 1) (ω := ω') (i := 1) (j := M) (l := ⌊r⌋₊) a3 le_rfl (by omega) p1 p3 (by rw [mul_one]; exact Nat.lt_floor_add_one r)
  rw [Nat.sub_self, Nat.add_sub_cancel, e1] at e2
  have e3 : p * 2 ^ d + η / 4 < gam0 r 0 ω M (some (star d), φ) := hM
  have e4 := (a2.trans e3).le.trans e2
  rw [div_le_div_iff_of_pos_right (by positivity)] at e4
  classical
  have hfin : (↑(cube (0 : Site d) ⌊r⌋₊) ∩ rng t r ω : Set (Site d)).Finite := (Finset.finite_toSet _).inter_of_left _
  have e5 : (cube (pos ω' 1) ⌊r⌋₊ ∩ sites ω' 1 M).card ≤ (insert 0 hfin.toFinset).card := by
    refine Finset.card_le_card_of_injOn (fun x => x - pos ω' 1) (fun x hx => ?_) fun x _ y _ h => sub_left_injective h
    obtain ⟨c1, c2⟩ := Finset.mem_inter.1 hx
    simp only [sites, Finset.mem_image, Finset.mem_Icc] at c2
    obtain ⟨k, ⟨c3, c4⟩, rfl⟩ := c2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le c3
    have c5 : pos ω' (1 + m) - pos ω' 1 = pos ω m := by
      simp only [ω']; rw [pos_splice_add, pos_splice_le le_rfl, add_sub_cancel_left]
    beta_reduce
    rw [c5, Finset.mem_coe, Finset.mem_insert]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · left; rw [hm]; simp [pos]
    · right
      refine hfin.mem_toFinset.2 ⟨Finset.mem_coe.2 (mem_cube.2 fun i => ?_), m, hm, ?_, rfl⟩
      · have := mem_cube.1 c1 i
        rw [← c5]; simpa using this
      · refine le_trans ?_ (mul_le_mul_left hτt.le _)
        rw [← ENNReal.ofReal_mul hτ.le, ← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Nat.floor_le (by positivity)))
        exact_mod_cast (show m ≤ ⌊τ * r ^ d⌋₊ by omega)
  have e6 : ((cube (pos ω' 1) ⌊r⌋₊ ∩ sites ω' 1 M).card : ℝ) ≤ hfin.toFinset.card + 1 := by exact_mod_cast e5.trans (Finset.card_insert_le _ _)
  change p * (cube (0 : Site d) ⌊r⌋₊).card ≤ ((↑(cube (0 : Site d) ⌊r⌋₊) ∩ rng t r ω : Set (Site d)).ncard : ℝ)
  rw [ncard_eq_toFinset_card _ hfin, cube_card]; push_cast
  linarith

/-- **Formula (10).** The probability that at least the fraction `p` of the cube `[-r,r]^d` is visited by the times `1, …, ⌊t r^d⌋` has
logarithm `-(I_p(t) + o(1)) r^(d-2)`. For `t = ∞` all times count. The cost may be infinite. -/
theorem fixed_cube (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ℝ≥0∞) :
    Tendsto (fun r : ℝ => ENNReal.log (W d (CovEv p t r)) / ((r ^ (d - 2) : ℝ) : EReal)) atTop (𝓝 (-(Ip (d := d) p t : EReal))) := by
  have hpow : Tendsto (fun r : ℝ => r ^ (d - 2)) atTop atTop := tendsto_pow_atTop (by omega)
  have e : ∀ r, W d (CovEv p t r) = ENNReal.ofReal (Pr (CovEv (d := d) p t r)) := fun r => (ofReal_measureReal (measure_ne_top _ _)).symm
  have key : ∀ (c : ℝ) (r : ℝ), 0 < r → ENNReal.log (ENNReal.ofReal (Real.exp (-(c * r ^ (d - 2))))) / ((r ^ (d - 2) : ℝ) : EReal) = ((-c : ℝ) : EReal) := fun c r hr => by
    have h1 : 0 < r ^ (d - 2) := by positivity
    rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp, ← EReal.coe_div]; congr 1; field_simp
  have mono : ∀ (r : ℝ), 0 < r → ∀ {u v : ℝ}, u ≤ v → ENNReal.log (ENNReal.ofReal u) / ((r ^ (d - 2) : ℝ) : EReal) ≤ ENNReal.log (ENNReal.ofReal v) / ((r ^ (d - 2) : ℝ) : EReal) := fun r hr u v huv =>
    EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.2 (by positivity)) (ENNReal.log_monotone (ENNReal.ofReal_le_ofReal huv))
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have h3 : Ip (d := d) p t < ENNReal.ofReal (-q) := by
      have h4 : (Ip (d := d) p t : EReal) < ((-q : ℝ) : EReal) := by rw [EReal.coe_neg]; exact EReal.lt_neg_comm.1 h2
      have h5 : ((-q : ℝ) : EReal) ≤ (ENNReal.ofReal (-q) : EReal) := by rw [EReal.coe_ennreal_ofReal]; exact EReal.coe_le_coe_iff.2 (le_max_left _ _)
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.1 (h4.trans_le h5)
    filter_upwards [CovEv_lower hd hp hp1 h3, eventually_gt_atTop 0] with r a1 a2
    rw [e]
    refine h1.trans_le (le_trans (le_of_eq ?_) (mono r a2 a1))
    rw [key _ _ a2, neg_neg]
  · obtain ⟨q, h1, h2⟩ := EReal.lt_iff_exists_real_btwn.1 hc
    have h4 : ((-q : ℝ) : EReal) < (Ip (d := d) p t : EReal) := by rw [EReal.coe_neg]; exact EReal.neg_lt_comm.1 h1
    have h3 : ENNReal.ofReal (max (-q) 0) < Ip (d := d) p t := by
      refine EReal.coe_ennreal_lt_coe_ennreal_iff.1 ?_
      rw [EReal.coe_ennreal_ofReal, max_eq_left (le_max_right _ _)]
      rcases max_choice (-q) 0 with h | h <;> rw [h]
      · exact h4
      · exact EReal.coe_ennreal_pos.2 (Ip_pos hd hp hp1 t)
    obtain ⟨q', h5, h6⟩ := CovEv_upper hd hp (le_max_right _ _) h3
    filter_upwards [h6, eventually_gt_atTop 0] with r a1 a2
    rw [e]
    refine ((mono r a2 a1).trans (le_of_eq (key _ _ a2))).trans_lt (lt_of_le_of_lt ?_ h2)
    exact EReal.coe_le_coe_iff.2 (by linarith [le_max_left (-q) 0])

/-! ### The conditional profile -/

/-- Profiles of cost slightly above the minimum that cover the fraction `p` are close to the minimiser. -/
lemma near_min (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {I : ℝ} {h₀ : Eu d → ℝ} (H : Cvr p t I h₀)
    (hmin : ∀ (a : ℝ) (h' : Eu d → ℝ), Cvr p t a h' → I ≤ a) {U : Set (Stat d)} (hU : IsOpen U) (hh : prof h₀ ∈ U) :
    ∃ q > I, ∀ h : Eu d → ℝ, Cvr p t q h → prof h ∈ U := by
  by_contra hcon
  have hx : ∀ k : ℕ, ∃ h : Eu d → ℝ, Cvr p t (I + 1 / ((k : ℝ) + 1)) h ∧ prof h ∉ U := fun k => by
    by_contra hk
    push Not at hk
    exact hcon ⟨I + 1 / ((k : ℝ) + 1), by have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
                                          linarith, hk⟩
  choose u u1 u2 using hx
  have hyp : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have h3 : Tendsto (fun k : ℕ => I + 1 / ((k : ℝ) + 1)) atTop (𝓝 (I + 0)) := tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at h3
  obtain ⟨h', h1, h2⟩ := prof_limit hd (hyperfilter ℕ) (fun k => (u1 k).pr) (A := I) (b := t) (fun c hc => (h3.mono_left hyp).eventually_le_const hc) (H.pos hd hp).le
    (fun c hc => Eventually.of_forall fun _ => le_of_lt hc)
  have h4 : Cvr p t I h' := ⟨h1, ge_of_tendsto' (cov_lim (Eventually.of_forall fun k => (u1 k).pr.hom.meas) h1.hom.meas h2 one_pos) fun k => (u1 k).cv⟩
  have h5 : prof h' = prof h₀ := prof_congr ((min_unique hd hp h4 H hmin).mono fun x hx => by rw [hx])
  rw [h5] at h2
  obtain ⟨k, hk⟩ := (h2.eventually (hU.mem_nhds hh)).exists
  exact u2 k hk

/-- **Conditional limit.** Let `h` be the minimiser of the finite cost `I_p(t)` and `U` a neighbourhood of its statistics. Given the event of (10), the conditional
probability is exponentially small in `r^(d-2)` that the statistics up to time `⌊t r^d⌋` lie outside `U`. For `t = ∞` it is exponentially small that the
statistics up to time `N` lie outside `U` for infinitely many `N`. -/
theorem fixed_cube_profile (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} {I : ℝ} {h₀ : Eu d → ℝ} (H : Cvr p t I h₀)
    (hmin : ∀ (a : ℝ) (h' : Eu d → ℝ), Cvr p t a h' → I ≤ a) {U : Set (Stat d)} (hU : IsOpen U) (hh : prof h₀ ∈ U) :
    ∃ c > 0, ∀ᶠ r : ℝ in atTop, 0 < Pr (CovEv (d := d) p t r) ∧
      (t < ∞ → Pr (CovEv p t r ∩ {ω | gam r 0 ω 0 ⌊t.toReal * r ^ d⌋₊ ∉ U}) ≤ Real.exp (-(c * r ^ (d - 2))) * Pr (CovEv (d := d) p t r)) ∧
      (t = ∞ → Pr (CovEv p t r ∩ {ω | ∃ᶠ N in atTop, gam r 0 ω 0 N ∉ U}) ≤ Real.exp (-(c * r ^ (d - 2))) * Pr (CovEv (d := d) p t r)) := by
  have hI := H.pos hd hp
  obtain ⟨q, hq, h1⟩ := near_min hd hp H hmin hU hh
  obtain ⟨q', hq', h2⟩ := cov_upper hd (hI.trans hq).le hU h1
  have h3 := CovEv_lower hd hp hp1 (t := t) (q := q) (by rw [Ip_eq hd hp H hmin]; exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hI.le).2 hq)
  refine ⟨q' - q, sub_pos.2 hq', ?_⟩
  filter_upwards [h2, h3, eventually_gt_atTop 0] with r a1 a2 a3
  have key : ∀ A : Set (Steps d), (A ⊆ {ω | ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ≥0∞) ≤ t * ENNReal.ofReal (r ^ d) ∧
      p * (cube (0 : Site d) ⌊r⌋₊).card ≤ ((cube (0 : Site d) ⌊r⌋₊ ∩ sites ω 1 N).card : ℝ) ∧ gam r 0 ω 0 N ∉ U}) →
        Pr A ≤ Real.exp (-((q' - q) * r ^ (d - 2))) * Pr (CovEv (d := d) p t r) := fun A hA => by
    refine ((Pr_mono hA).trans a1).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left a2 (Real.exp_pos _).le))
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨(Real.exp_pos _).trans_le a2, fun ht => key _ ?_, fun ht => key _ ?_⟩
  · rintro ω ⟨h4, h5⟩
    obtain ⟨N₀, b1, b2, b3⟩ := CovEv.time hp h4
    have b4 : N₀ ≤ ⌊t.toReal * r ^ d⌋₊ := by
      refine Nat.le_floor ?_
      rw [← ENNReal.ofReal_toReal ht.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast] at b2
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 b2
    refine ⟨_, b1.trans b4, ?_, b3 _ b4, h5⟩
    rw [← ENNReal.ofReal_toReal ht.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast, ENNReal.ofReal_toReal ht.ne]
    exact ENNReal.ofReal_le_ofReal (Nat.floor_le (by positivity))
  · rintro ω ⟨h4, h5⟩
    obtain ⟨N₀, b1, b2, b3⟩ := CovEv.time hp h4
    obtain ⟨N, h6, h7⟩ := (h5.and_eventually (eventually_ge_atTop N₀)).exists
    refine ⟨N, b1.trans h7, ?_, b3 N h7, h6⟩
    rw [ht, ENNReal.top_mul (ENNReal.ofReal_pos.2 (pow_pos a3 d)).ne']; exact le_top

end PartialCubeProfiles
