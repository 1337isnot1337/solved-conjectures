import Conjectures.PartialCubeProfiles.Main
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The limit set of the statistics of all intervals -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The countably many mass allowances. -/
noncomputable def val : Option ℚ → ℝ≥0∞
  | none => ∞
  | some q => ENNReal.ofReal q

/-- Simultaneous blocks for all profiles. -/
theorem blocks_all [NeZero d] (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ (q : ℚ) (s : Option ℚ) (h : Eu d → ℝ) (m : ℕ), (q : ℝ) < 1 → 0 < val s →
    Prof h (2 * d * q) (val s) → ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ < val s ∧ ∀ᶠ k in atTop, ∃ t, 1 ≤ t ∧
      t + len d τ (dy d k) ≤ 2 ^ k ∧ ∀ i N, i + 1 ≤ t → t + len d τ (dy d k) ≤ i + 1 + N → ∀ j ≤ m,
        |gam (dy d k) (pos ω t) ω i N (none, tj d j) - prof h (none, tj d j)| ≤ 2 / ((m : ℝ) + 1) := by
  let ev : (Eu d → ℝ) → ℕ → ℝ := fun h j => prof h (none, tj d j)
  let S : ℚ → Option ℚ → Set (ℕ → ℝ) := fun q s => ev '' {h | Prof h (2 * d * q) (val s)}
  choose D hDS hDc hD using fun q s => (TopologicalSpace.IsSeparable.of_separableSpace (S q s)).exists_countable_dense_subset
  have h1 : ∀ᵐ ω ∂(W d), ∀ (q : ℚ) (s : Option ℚ), ∀ v ∈ D q s, ∀ m : ℕ, (q : ℝ) < 1 → 0 < val s →
      ∃ τ : ℝ, 0 < τ ∧ ENNReal.ofReal τ < val s ∧ ∀ᶠ k in atTop, ∃ t, 1 ≤ t ∧
        t + len d τ (dy d k) ≤ 2 ^ k ∧ ∀ i N, i + 1 ≤ t → t + len d τ (dy d k) ≤ i + 1 + N → ∀ j ≤ m,
          |gam (dy d k) (pos ω t) ω i N (none, tj d j) - v j| ≤ 1 / ((m : ℝ) + 1) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun s => (ae_ball_iff (hDc q s)).2 fun v hv => ae_all_iff.2 fun m => ?_
    by_cases hq : (q : ℝ) < 1
    · by_cases hs : 0 < val s
      · obtain ⟨h, hp, rfl⟩ := hDS q s hv
        obtain ⟨τ, a1, a2, a3⟩ := block hd hq hs hp m (show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity)
        filter_upwards [a3] with ω hω _ _ using ⟨τ, a1, a2, hω⟩
      · exact Eventually.of_forall fun _ _ h => absurd h hs
    · exact Eventually.of_forall fun _ h => absurd h hq
  filter_upwards [h1] with ω hω q s h m hq hs hp
  have hO : IsOpen (⋂ j ∈ Finset.range (m + 1), {w : ℕ → ℝ | |w j - ev h j| < 1 / ((m : ℝ) + 1)}) :=
    isOpen_biInter_finset fun j _ => isOpen_lt (by fun_prop) continuous_const
  obtain ⟨v, hvO, hvD⟩ := mem_closure_iff.1 (hD q s ⟨h, hp, rfl⟩) _ hO (mem_iInter₂.2 fun j _ => by
    simp only [mem_ofPred_eq, sub_self, abs_zero]; positivity)
  obtain ⟨τ, a1, a2, a3⟩ := hω q s v hvD m hq hs
  refine ⟨τ, a1, a2, a3.mono ?_⟩
  rintro k ⟨t, b1, b2, b3⟩
  refine ⟨t, b1, b2, fun i N c1 c2 j hj => ?_⟩
  have h2 : |v j - ev h j| < 1 / ((m : ℝ) + 1) := mem_iInter₂.1 hvO j (Finset.mem_range.2 (by omega))
  refine (abs_sub_le _ _ _).trans ((add_le_add (b3 i N c1 c2 j hj) h2.le).trans (le_of_eq ?_))
  ring

/-- The lower inclusion for a rule choosing an interval around each block. -/
theorem lower_rule [NeZero d] (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ (q : ℚ) (s : Option ℚ) (h : Eu d → ℝ), (q : ℝ) < 1 → 0 < val s →
    Prof h (2 * d * q) (val s) → ∀ F : ℕ → ℕ → ℕ × ℕ, (∀ τ : ℝ, 0 < τ → ENNReal.ofReal τ < val s → ∀ᶠ n in atTop, ∀ t, 1 ≤ t →
      t + len d τ (dy d (Nat.log 2 n)) ≤ 2 ^ Nat.log 2 n →
        (F n t).1 + 1 ≤ t ∧ t + len d τ (dy d (Nat.log 2 n)) ≤ (F n t).1 + 1 + (F n t).2 ∧ (F n t).1 + (F n t).2 ≤ n) →
      ∀ O : Set (Stat d), IsOpen O → prof h ∈ O → ∀ᶠ n in atTop, ∃ t, (F n t).1 + (F n t).2 ≤ n ∧
        gam (rad d n) (pos ω t) ω (F n t).1 (F n t).2 ∈ O := by
  filter_upwards [blocks_all hd, upper_all hd] with ω h1 h2 q s h hq hs hp F hF O hO hh
  by_contra hcon
  have hcon' : ∃ᶠ n in atTop, ∀ t, (F n t).1 + (F n t).2 ≤ n → gam (rad d n) (pos ω t) ω (F n t).1 (F n t).2 ∉ O :=
    (not_eventually.1 hcon).mono fun n hn t ht hO => hn ⟨t, ht, hO⟩
  have key : ∀ m : ℕ, ∃ n ≥ m, ∃ t, (F n t).1 + (F n t).2 ≤ n ∧ gam (rad d n) (pos ω t) ω (F n t).1 (F n t).2 ∉ O ∧ ∀ j ≤ m,
      |gam (dy d (Nat.log 2 n)) (pos ω t) ω (F n t).1 (F n t).2 (none, tj d j) - prof h (none, tj d j)| ≤ 2 / ((m : ℝ) + 1) := by
    intro m
    obtain ⟨τ, a1, a2, a3⟩ := h1 q s h m hq hs hp
    obtain ⟨n, b1, ⟨t, c1, c2, c3⟩, b3, b4⟩ := (hcon'.and_eventually ((log2_tendsto.eventually a3).and ((hF τ a1 a2).and (eventually_ge_atTop m)))).exists
    obtain ⟨d1, d2, d3⟩ := b3 t c1 c2
    exact ⟨n, b4, t, d3, b1 t d3, c3 _ _ d1 d2⟩
  choose n hn t ht hgO hj using key
  have hnt : Tendsto n (hyperfilter ℕ) atTop := (tendsto_atTop_mono hn tendsto_id).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨h', hp', hl⟩ := h2 ℕ (hyperfilter ℕ) n (fun m => pos ω (t m)) (fun m => (F (n m) (t m)).1) (fun m => (F (n m) (t m)).2) ∞ hnt
    (Eventually.of_forall ht) (by
      filter_upwards [(rad_tendsto hd).comp hnt |>.eventually_gt_atTop 0] with m hm
      change 0 < rad d (n m) at hm
      rw [ENNReal.top_mul (ENNReal.ofReal_pos.2 (pow_pos hm d)).ne']; exact le_top)
  have hl2 : Tendsto (fun m => gam (dy d (Nat.log 2 (n m))) (pos ω (t m)) ω (F (n m) (t m)).1 (F (n m) (t m)).2) (hyperfilter ℕ) (𝓝 (prof h')) := by
    simp only [gam_eq] at hl ⊢
    refine gam0_scale ((rad_tendsto hd).comp hnt |>.eventually_gt_atTop 0) ?_ hl
    have := ((rad_ratio hd).comp hnt).inv₀ one_ne_zero
    rw [inv_one] at this
    exact this.congr fun m => by simp
  have e : prof h' = prof h := prof_congr (sq_ext hd hp'.hom hp.hom fun j => by
    refine tendsto_nhds_unique (tendsto_pi_nhds.1 hl2 (none, tj d j)) ?_
    refine Tendsto.mono_left ?_ Nat.hyperfilter_le_atTop
    have h3 : Tendsto (fun m : ℕ => 2 / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul 2
      rw [mul_zero] at this
      exact this.congr fun m => by ring
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h3)
    filter_upwards [eventually_ge_atTop j] with m hm
    rw [Real.dist_eq]; exact hj m j hm)
  rw [e] at hl
  obtain ⟨m, hm⟩ := (hl.eventually (hO.mem_nhds hh)).exists
  exact hgO m hm

lemma rad_small (hd : 3 ≤ d) (C : ℝ) : ∀ᶠ n : ℕ in atTop, C * rad d n ^ d ≤ n := by
  have h1 := (Real.isLittleO_pow_log_id_atTop (n := d)).def (show (0 : ℝ) < 1 / (|C| + 1) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h1, log_nat_tendsto.eventually_ge_atTop 1] with n h2 h3
  have h0 : 0 ≤ rad d n := scl_nonneg (by linarith)
  have h4 : 0 ≤ Real.log n := by linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg h4 d), id, Real.norm_eq_abs, Nat.abs_cast, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by positivity)] at h2
  calc C * rad d n ^ d ≤ (|C| + 1) * Real.log n ^ d :=
        mul_le_mul (by linarith [le_abs_self C]) (pow_le_pow_left₀ h0 (scl_le hd h3) d) (by positivity) (by positivity)
    _ ≤ n := by linarith

/-- The length `⌊b (log n)^(d/(d-2))⌋` of the intervals for a finite allowance `b`. -/
noncomputable def lng (d : ℕ) (b : ℝ≥0∞) (n : ℕ) : ℕ := ⌊b.toReal * rad d n ^ d⌋₊

/-- **Every neighbourhood of every profile is met at all large horizons**, by intervals of the exact prescribed length
if the allowance is finite, and by the whole path if it is infinite. -/
theorem lower_all [NeZero d] (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ b : ℝ≥0∞, 0 < b → ∀ h, Prof h (2 * d) b → ∀ O : Set (Stat d), IsOpen O → prof h ∈ O →
    (b < ∞ → ∀ᶠ n in atTop, ∃ z i, i + lng d b n ≤ n ∧ gam (rad d n) z ω i (lng d b n) ∈ O) ∧
    (b = ∞ → ∀ᶠ n in atTop, ∃ z, gam (rad d n) z ω 0 n ∈ O) := by
  filter_upwards [lower_rule hd] with ω hω b hb h hp O hO hh
  have hd0 := d_pos (d := d)
  obtain ⟨c, hcO, hc1, hc0⟩ : ∃ c : ℝ, prof (fun x => c * h x) ∈ O ∧ c < 1 ∧ 0 < c := by
    have h1 := ((prof_amp hd hp).eventually (hO.mem_nhds hh)).filter_mono (nhdsWithin_le_nhds (s := Iio 1))
    have h5 : ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 := self_mem_nhdsWithin
    obtain ⟨c, h2, h3, h4⟩ := (h1.and (h5.and (eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num))))).exists
    exact ⟨c, h2, h3, h4⟩
  have hc2 : c ^ 2 < 1 := by nlinarith
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hc2
  have hp' := hp.const_mul hc0.le
  have hE : c ^ 2 * (2 * d) ≤ 2 * d * (q : ℝ) := by nlinarith
  refine ⟨fun hbt => ?_, fun hbt => ?_⟩
  · have hc2' : ENNReal.ofReal (c ^ 2) * b < b := by
      have := ENNReal.mul_lt_mul_left hb.ne' hbt.ne (ENNReal.ofReal_lt_one.2 hc2)
      rwa [one_mul] at this
    obtain ⟨q', e1, e2, e3⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hc2'
    have hbr : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hbt.ne
    have := hω q (some q') _ hq2 (bot_le.trans_lt e2) (hp'.mono hE e2.le) (fun n t => (min (t - 1) (n - lng d b n), lng d b n)) (by
      intro τ hτ hτs
      have hτb : τ < b.toReal := by
        have h1 : ENNReal.ofReal τ < ENNReal.ofReal b.toReal := by rw [hbr]; exact hτs.trans e3
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ.le).1 h1
      have h1 : Tendsto (fun n => (b.toReal - τ) * rad d n ^ d) atTop atTop :=
        ((tendsto_pow_atTop (by omega)).comp (rad_tendsto hd)).const_mul_atTop (sub_pos.2 hτb)
      filter_upwards [rad_small hd b.toReal, h1.eventually_ge_atTop 3, eventually_ge_atTop 1] with n a1 a2 a3 t t1 t2
      have b1 : lng d b n ≤ n := Nat.floor_le_of_le a1
      have b2 : len d τ (dy d (Nat.log 2 n)) ≤ lng d b n := by
        refine Nat.le_floor ?_
        have h3 : (0 : ℝ) < d - 2 := by
          have : (3 : ℝ) ≤ d := by exact_mod_cast hd
          linarith
        have h4 : dy d (Nat.log 2 n) ≤ rad d n := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
          rw [← Real.log_pow]
          exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.pow_log_le_self 2 (by omega))
        have h5 : 0 ≤ dy d (Nat.log 2 n) := scl_nonneg (by positivity)
        have h6 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h5 h4 d) hτ.le
        have h7 := (Nat.ceil_lt_add_one (a := τ * dy d (Nat.log 2 n) ^ d) (by positivity)).le
        rw [len]; push_cast; linarith
      have b3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      refine ⟨?_, ?_, ?_⟩ <;> omega) O hO hcO
    exact this.mono fun n ⟨t, h1, h2⟩ => ⟨_, _, h1, h2⟩
  · subst hbt
    have := hω q none _ hq2 ENNReal.zero_lt_top (hp'.mono hE le_top) (fun n t => (0, n)) (by
      intro τ hτ hτs
      filter_upwards [eventually_ge_atTop 1] with n a3 t t1 t2
      have b3 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
      refine ⟨?_, ?_, ?_⟩ <;> omega) O hO hcO
    exact this.mono fun n ⟨t, h1, h2⟩ => ⟨_, h2⟩

/-! ### The limit set -/

/-- The statistics at scale `R_n = (log n)^(1/(d-2))` of all intervals in `{1, …, n}` of length at most `b R_n^d`, seen from all
lattice points. -/
def stats (ω : Steps d) (b : ℝ≥0∞) (n : ℕ) : Set (Stat d) :=
  {S | ∃ (z : Site d) (i N : ℕ), i + N ≤ n ∧ (N : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d n ^ d) ∧ S = gam (rad d n) z ω i N}

/-- The same with the intervals of length exactly `⌊b R_n^d⌋`. -/
def statsLng (ω : Steps d) (b : ℝ≥0∞) (n : ℕ) : Set (Stat d) :=
  {S | ∃ (z : Site d) (i : ℕ), i + lng d b n ≤ n ∧ S = gam (rad d n) z ω i (lng d b n)}

/-- The same with the whole path `{1, …, n}`. -/
def statsPath (ω : Steps d) (n : ℕ) : Set (Stat d) := {S | ∃ z : Site d, S = gam (rad d n) z ω 0 n}

/-- `T` is the limit set of the sets `S n`. -/
structure LimitSet {X : Type*} [TopologicalSpace X] (S : ℕ → Set X) (T : Set X) : Prop where
  /-- The limit set is compact. -/
  cpt : IsCompact T
  /-- Every sequence of choices has a convergent subsequence and its limit belongs to `T`. -/
  sub : ∀ (n : ℕ → ℕ) (x : ℕ → X), Tendsto n atTop atTop → (∀ m, x m ∈ S (n m)) → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y ∈ T, Tendsto (x ∘ φ) atTop (𝓝 y)
  /-- All limits along the sequence belong to `T`. -/
  lim : ∀ (n : ℕ → ℕ) (x : ℕ → X), Tendsto n atTop atTop → (∀ m, x m ∈ S (n m)) → ∀ y, Tendsto x atTop (𝓝 y) → y ∈ T
  /-- Every neighbourhood of every point of `T` is met by `S n` for all large `n`. -/
  near : ∀ y ∈ T, ∀ O ∈ 𝓝 y, ∀ᶠ n in atTop, (O ∩ S n).Nonempty
  /-- Convergence in Hausdorff distance, in every metric space in which the relevant part of `X` is mapped continuously. -/
  haus : ∀ (Y : Type) [MetricSpace Y] (K : Set X) (f : X → Y), (∀ᶠ n in atTop, S n ⊆ K) → T ⊆ K → ContinuousOn f K →
    Tendsto (fun n => Metric.hausdorffDist (f '' S n) (f '' T)) atTop (𝓝 0)

lemma LimitSet.of_ultra [NeZero d] (hd : 3 ≤ d) {S : ℕ → Set (Stat d)} {b : ℝ≥0∞}
    (up : ∀ (L : Ultrafilter ℕ) (n : ℕ → ℕ) (x : ℕ → Stat d), Tendsto n L atTop → (∀ m, x m ∈ S (n m)) → ∃ y ∈ target d 1 b, Tendsto x L (𝓝 y))
    (low : ∀ y ∈ target d 1 b, ∀ O, IsOpen O → y ∈ O → ∀ᶠ n in atTop, (O ∩ S n).Nonempty) : LimitSet S (target d 1 b) := by
  have hT : IsCompact (target d 1 b) := target_compact hd zero_le_one
  have near : ∀ y ∈ target d 1 b, ∀ O ∈ 𝓝 y, ∀ᶠ n in atTop, (O ∩ S n).Nonempty := fun y hy O hO => by
    obtain ⟨U, h1, h2, h3⟩ := mem_nhds_iff.1 hO
    exact (low y hy U h2 h3).mono fun n hn => hn.mono (inter_subset_inter_left _ h1)
  have hyp : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  refine ⟨hT, fun n x hn hx => ?_, fun n x hn hx y hy => ?_, near, ?_⟩
  · obtain ⟨y, hyT, hy⟩ := up (hyperfilter ℕ) n x (hn.mono_left hyp) hx
    have h1 : Tendsto (fun m j => x m (none, tj d j)) (hyperfilter ℕ) (𝓝 fun j => y (none, tj d j)) :=
      tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.1 hy (none, tj d j)
    have h2 : MapClusterPt (fun j => y (none, tj d j)) atTop fun m j => x m (none, tj d j) := h1.mapClusterPt.mono hyp
    obtain ⟨φ, hφ, hl⟩ := h2.tendsto_subseq
    refine ⟨φ, hφ, y, hyT, (tendsto_iff_ultrafilter _ _ _).2 fun g hg => ?_⟩
    obtain ⟨y', hyT', hy'⟩ := up (g.map φ) n x (hn.comp (hφ.tendsto_atTop.mono_left hg)) hx
    have hy'' : Tendsto (x ∘ φ) g (𝓝 y') := hy'
    obtain ⟨h, hp, rfl⟩ := hyT
    obtain ⟨h', hp', rfl⟩ := hyT'
    have e : prof h' = prof h := prof_congr (sq_ext hd hp'.hom hp.hom fun j =>
      tendsto_nhds_unique (tendsto_pi_nhds.1 hy'' (none, tj d j)) ((tendsto_pi_nhds.1 hl j).mono_left hg))
    rw [← e]; exact hy''
  · obtain ⟨y', hyT, hy'⟩ := up (hyperfilter ℕ) n x (hn.mono_left hyp) hx
    rw [tendsto_nhds_unique (hy.mono_left hyp) hy']; exact hyT
  · intro Y _ K f hK hTK hf
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have a1 : ∀ᶠ n in atTop, ∀ x ∈ S n, ∃ y ∈ target d 1 b, dist (f x) (f y) < ε / 2 := by
      by_contra hcon
      have : ∀ m : ℕ, ∃ n ≥ m, ∃ x ∈ S n, S n ⊆ K ∧ ∀ y ∈ target d 1 b, ε / 2 ≤ dist (f x) (f y) := fun m => by
        obtain ⟨n, h1, h2, h3⟩ := ((not_eventually.1 hcon).and_eventually (hK.and (eventually_ge_atTop m))).exists
        push Not at h1
        obtain ⟨x, hx, h4⟩ := h1
        exact ⟨n, h3, x, hx, h2, h4⟩
      choose n hn x hx hxK hfar using this
      obtain ⟨y, hyT, hy⟩ := up (hyperfilter ℕ) n x ((tendsto_atTop_mono hn tendsto_id).mono_left hyp) hx
      have h5 := (hf y (hTK hyT)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall fun m => hxK m (hx m)⟩)
      obtain ⟨m, hm⟩ := (Metric.tendsto_nhds.1 h5 (ε / 2) (by positivity)).exists
      exact absurd hm (not_lt.2 (hfar m y hyT))
    have a2 : ∀ᶠ n in atTop, ∀ y ∈ target d 1 b, ∃ x ∈ S n, dist (f y) (f x) < ε / 2 := by
      by_contra hcon
      have : ∀ m : ℕ, ∃ n ≥ m, ∃ y ∈ target d 1 b, S n ⊆ K ∧ ∀ x ∈ S n, ε / 2 ≤ dist (f y) (f x) := fun m => by
        obtain ⟨n, h1, h2, h3⟩ := ((not_eventually.1 hcon).and_eventually (hK.and (eventually_ge_atTop m))).exists
        push Not at h1
        obtain ⟨x, hx, h4⟩ := h1
        exact ⟨n, h3, x, hx, h2, h4⟩
      choose n hn y hy hxK hfar using this
      obtain ⟨z, hzT, hz⟩ := hT.ultrafilter_le_nhds ((hyperfilter ℕ).map y) (by
        rw [le_principal_iff]
        change ∀ᶠ m in (hyperfilter ℕ : Filter ℕ), y m ∈ _
        exact Eventually.of_forall hy)
      have hz' : Tendsto y (hyperfilter ℕ) (𝓝 z) := hz
      obtain ⟨U, hU, hUK⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ((hf z (hTK hzT)) (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity)))
      have hnt : Tendsto n (hyperfilter ℕ) atTop := (tendsto_atTop_mono hn tendsto_id).mono_left hyp
      obtain ⟨m, hm1, x, hm2, hm3⟩ := ((hz'.eventually hU).and (hnt.eventually (near z hzT U hU))).exists
      have b1 : dist (f (y m)) (f z) < ε / 4 := hUK ⟨hm1, hTK (hy m)⟩
      have b2 : dist (f x) (f z) < ε / 4 := hUK ⟨hm2, hxK m hm3⟩
      have := hfar m x hm3
      have := dist_triangle_right (f (y m)) (f x) (f z)
      linarith
    filter_upwards [a1, a2] with n h1 h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
    refine lt_of_le_of_lt (Metric.hausdorffDist_le_of_mem_dist (show 0 ≤ ε / 2 by positivity) ?_ ?_) (by linarith)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, h3⟩ := h1 x hx
      exact ⟨f y, ⟨y, hy, rfl⟩, h3.le⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, h3⟩ := h2 y hy
      exact ⟨f x, ⟨x, hx, rfl⟩, h3.le⟩

/-- **Theorem 1.** Almost surely, simultaneously for all `0 < b ≤ ∞`, the statistics of the intervals in `{1, …, n}` of length at
most `b R_n^d` have as limit set the statistics of the profiles `h` with `(1/(2d)) ∫ |∇h|² ≤ 1` and `∫ h² ≤ b`. For finite `b` the
intervals of length exactly `⌊b R_n^d⌋` suffice, and for `b = ∞` the whole path suffices. -/
theorem limit_set [NeZero d] (hd : 3 ≤ d) : ∀ᵐ ω ∂(W d), ∀ b : ℝ≥0∞, 0 < b →
    LimitSet (stats ω b) (target d 1 b) ∧ (b < ∞ → LimitSet (statsLng ω b) (target d 1 b)) ∧
      (b = ∞ → LimitSet (statsPath ω) (target d 1 b)) := by
  filter_upwards [upper_all hd, lower_all hd] with ω h1 h2 b hb
  have up : ∀ (L : Ultrafilter ℕ) (n : ℕ → ℕ) (x : ℕ → Stat d), Tendsto n L atTop → (∀ᶠ m in L, x m ∈ stats ω b (n m)) →
      ∃ y ∈ target d 1 b, Tendsto x L (𝓝 y) := by
    intro L n x hn hx
    have : ∀ m, ∃ (z : Site d) (i N : ℕ), x m ∈ stats ω b (n m) → i + N ≤ n m ∧ (N : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d (n m) ^ d) ∧
        x m = gam (rad d (n m)) z ω i N := fun m => by
      by_cases h : x m ∈ stats ω b (n m)
      · obtain ⟨z, i, N, h⟩ := h; exact ⟨z, i, N, fun _ => h⟩
      · exact ⟨0, 0, 0, fun h' => absurd h' h⟩
    choose z i N hz using this
    obtain ⟨h, hp, hl⟩ := h1 ℕ L n z i N b hn (hx.mono fun m hm => (hz m hm).1) (hx.mono fun m hm => (hz m hm).2.1)
    exact ⟨prof h, ⟨h, by rwa [mul_one], rfl⟩, hl.congr' (hx.mono fun m hm => (hz m hm).2.2.symm)⟩
  have lng_le : ∀ n, b < ∞ → ((lng d b n : ℕ) : ℝ≥0∞) ≤ b * ENNReal.ofReal (rad d n ^ d) := fun n hbt => by
    have h0 : 0 ≤ rad d n := scl_nonneg (Real.log_natCast_nonneg _)
    rw [← ENNReal.ofReal_toReal hbt.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lng, ENNReal.ofReal_toReal hbt.ne]
    exact Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg (by positivity))
  have path_sub : b = ∞ → ∀ᶠ n in atTop, statsPath ω n ⊆ stats ω b n := fun hbt => by
    filter_upwards [(rad_tendsto hd).eventually_gt_atTop 0] with n hn
    rintro _ ⟨z, rfl⟩
    refine ⟨z, 0, n, by omega, ?_, rfl⟩
    rw [hbt, ENNReal.top_mul (ENNReal.ofReal_pos.2 (pow_pos hn d)).ne']; exact le_top
  have low1 : b < ∞ → ∀ y ∈ target d 1 b, ∀ O, IsOpen O → y ∈ O → ∀ᶠ n in atTop, (O ∩ statsLng ω b n).Nonempty := by
    rintro hbt _ ⟨h, hp, rfl⟩ O hO hy
    rw [mul_one] at hp
    exact ((h2 b hb h hp O hO hy).1 hbt).mono fun n ⟨z, i, h3, h4⟩ => ⟨_, h4, z, i, h3, rfl⟩
  have low2 : b = ∞ → ∀ y ∈ target d 1 b, ∀ O, IsOpen O → y ∈ O → ∀ᶠ n in atTop, (O ∩ statsPath ω n).Nonempty := by
    rintro hbt _ ⟨h, hp, rfl⟩ O hO hy
    rw [mul_one] at hp
    exact ((h2 b hb h hp O hO hy).2 hbt).mono fun n ⟨z, h4⟩ => ⟨_, h4, z, rfl⟩
  have lng_sub : b < ∞ → ∀ n, statsLng ω b n ⊆ stats ω b n := by
    rintro hbt n _ ⟨z, i, h3, rfl⟩; exact ⟨z, i, _, h3, lng_le n hbt, rfl⟩
  refine ⟨LimitSet.of_ultra hd (fun L n x hn hx => up L n x hn (Eventually.of_forall hx)) fun y hy O hO hyO => ?_,
    fun hbt => LimitSet.of_ultra hd (fun L n x hn hx => up L n x hn (Eventually.of_forall fun m => lng_sub hbt _ (hx m))) (low1 hbt),
    fun hbt => LimitSet.of_ultra hd (fun L n x hn hx => up L n x hn ((hn.eventually (path_sub hbt)).mono fun m hm => hm (hx m))) (low2 hbt)⟩
  rcases eq_or_ne b ∞ with hbt | hbt
  · filter_upwards [low2 hbt y hy O hO hyO, path_sub hbt] with n a1 a2 using a1.mono (inter_subset_inter_right _ a2)
  · filter_upwards [low1 hbt.lt_top y hy O hO hyO] with n a1 using a1.mono (inter_subset_inter_right _ (lng_sub hbt.lt_top n))

end PartialCubeProfiles
