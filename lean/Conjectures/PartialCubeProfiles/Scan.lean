import Conjectures.PartialCubeProfiles.Limit
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Constraints with small exceptional probability, and the scan over all centres and intervals -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- A constraint on the prefixes of a walk which depends on the visits to a bounded region at scale `r`,
and fails for some prefix with probability of order at most `exp(-q r^(d-2))`. -/
structure Good [NeZero d] (q : ℝ) (P : ℝ → Site d → Steps d → ℕ → Prop) : Prop where
  dep : ∀ r x N, Dep N fun ω => P r x ω N
  loc : ∃ H : ℝ, 0 ≤ H ∧ ∀ᶠ r : ℝ in atTop, ∀ x ω, P r x ω 0 ∧
    ∀ N, H * r < ‖emb x‖ → P r (x + pos ω 1) (shift 1 ω) N → P r x ω (N + 1)
  prob : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ r : ℝ in atTop, ∀ x,
    Pr {ω | ∃ N, ¬ P r x ω N} ≤ C * Real.exp (-(q * r ^ (d - 2)))

lemma occT_succ (r : ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (φ : Eu d → ℝ) :
    occT r x ω (N + 1) φ = occT r (x + pos ω 1) (shift 1 ω) N φ + φ (r⁻¹ • emb x) / r ^ d := by
  simp only [occT]
  rw [Finset.sum_range_succ', add_div]
  congr 2
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_comm k 1, pos_add, add_assoc]
  · simp [pos]

lemma occT_zero (r : ℝ) (x : Site d) (ω : Steps d) (φ : Eu d → ℝ) : occT r x ω 0 φ = 0 := by simp [occT]

lemma norm_scale {r : ℝ} (hr : 0 < r) (x : Site d) : ‖r⁻¹ • emb x‖ = ‖emb x‖ / r := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr]; ring

lemma occT_skip {r H : ℝ} (hr : 0 < r) {x : Site d} (hx : H * r < ‖emb x‖) (ω : Steps d) (N : ℕ) {φ : Eu d → ℝ}
    (hφ : ∀ y, H < ‖y‖ → φ y = 0) : occT r x ω (N + 1) φ = occT r (x + pos ω 1) (shift 1 ω) N φ := by
  rw [occT_succ, hφ, zero_div, add_zero]
  rwa [norm_scale hr, lt_div_iff₀ hr]

lemma dep_occT (r : ℝ) (x : Site d) (N : ℕ) (φ : Eu d → ℝ) : Dep N fun ω => occT r x ω N φ :=
  (Dep.sum (f := fun k ω => φ (r⁻¹ • emb (x + pos ω k))) fun _ hk =>
    (dep_pos (Finset.mem_range.1 hk).le).comp fun y => φ (r⁻¹ • emb (x + y))).comp fun t => t / r ^ d

lemma good_growth [NeZero d] (hd : 3 ≤ d) {q R : ℝ} (hq : 0 ≤ q) (hR : 1 ≤ R) (y : Eu d) :
    Good (d := d) q fun r x ω N => occT r x ω N (indicator (Metric.ball y R) 1) ≤ gC * q * R ^ 2 := by
  refine ⟨fun r x N => (dep_occT r x N _).comp fun t => t ≤ _, ⟨‖y‖ + R, by positivity, ?_⟩, 2, by norm_num, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with r hr x ω
    refine ⟨by rw [occT_zero]; unfold gC; positivity, fun N hx h => ?_⟩
    rw [occT_skip hr hx]
    · exact h
    · intro z hz
      refine indicator_of_notMem (fun h => ?_) _
      rw [mem_ball_iff_norm] at h
      have := norm_le_norm_add_norm_sub' z y; linarith
  · filter_upwards [eventually_ge_atTop (20000 : ℝ), eventually_ge_atTop (d : ℝ)] with r h1 h2 x
    simpa only [not_le] using growth_prob hd h1 h2 x y hq hR

/-- The correction in the constraint of a smooth test. -/
noncomputable def tC [NeZero d] (hd : 3 ≤ d) {φ : Eu d → ℝ} (h : Smooth φ) (hc : HasCompactSupport φ)
    {ρ : ℝ} (hρ : ∀ x ∈ tsupport φ, ‖x‖ < ρ) : ℝ := (test_prob hd h hc hρ).choose

lemma good_test [NeZero d] (hd : 3 ≤ d) {φ : Eu d → ℝ} (h : Smooth φ) (hc : HasCompactSupport φ)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ∀ x ∈ tsupport φ, ‖x‖ < ρ) {q : ℝ} (hq : 0 < q) :
    Good (d := d) q fun r x ω N => occT r x ω N (tst φ) / (2 * d) <
      q + tC hd h hc hρ / r * occT r x ω N (indicator (Metric.ball 0 ρ) 1) := by
  refine ⟨fun r x N => (dep_occT r x N _).comp2 (dep_occT r x N _) fun s t => s / (2 * d) < q + tC hd h hc hρ / r * t,
    ⟨ρ, hρ0.le, ?_⟩, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with r hr x ω
    refine ⟨by rw [occT_zero, occT_zero]; simpa using hq, fun N hx h => ?_⟩
    rw [occT_skip hr hx, occT_skip hr hx]
    · exact h
    · intro z hz
      exact indicator_of_notMem (fun h => by rw [mem_ball_zero_iff] at h; linarith) _
    · intro z hz
      exact tst_zero fun h => by have := hρ z h; linarith
  · obtain ⟨hC, hp⟩ := (test_prob hd h hc hρ).choose_spec
    refine ⟨_, hC, ?_⟩
    filter_upwards [hp] with r hr x
    have h1 := hr x q
    simp only [not_lt]; exact h1

lemma prodW_succ (w : Site d → ℝ) (x : Site d) (ω : Steps d) (N : ℕ) (z : Site d) :
    prodW w x ω (N + 1) z = prodW w (x + pos ω 1) (shift 1 ω) N z * w (x - z) := by
  simp only [prodW]
  rw [Finset.prod_range_succ']
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [add_comm k 1, pos_add, add_assoc]
  · simp [pos]

lemma prodW_zero (w : Site d → ℝ) (x : Site d) (ω : Steps d) (z : Site d) : prodW w x ω 0 z = 1 := by simp [prodW]

lemma disc_zero [NeZero d] (w : Site d → ℝ) (K : Finset (Site d)) (s : ℝ) (B : Finset (Site d)) (x : Site d) (ω : Steps d) :
    disc w K s B x ω 0 = 0 := by
  refine Finset.sum_eq_zero fun β _ => ?_
  simp [prodW_zero, vis, cnt]

lemma vis_skip {s : ℝ} {x β : Site d} (h : bx s x ≠ β) (ω : Steps d) (N : ℕ) :
    vis s x ω (N + 1) β = vis s (x + pos ω 1) (shift 1 ω) N β := by
  rw [add_comm N 1, vis_add]; simp [vis, pos, h]

/-- A radius containing a finite pattern. -/
noncomputable def patR (K : Finset (Site d)) : ℝ := ∑ u ∈ K, ‖emb u‖

lemma le_patR {K : Finset (Site d)} {u : Site d} (hu : u ∈ K) : ‖emb u‖ ≤ patR K :=
  Finset.single_le_sum (f := fun u => ‖emb u‖) (fun _ _ => norm_nonneg _) hu

lemma cell_norm {r δ H : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hH : 0 ≤ H) {β z : Site d} (hβ : β ∈ gridB d δ H)
    (hz : z ∈ cell (δ * r) β) : ‖emb z‖ ≤ (d * (H + 1) + 1) * r := by
  have h1 := gridU_sub hδ hδ1 hH (Box_sub hβ ((mem_cell_Box hr z β).1 hz))
  rw [mem_ball_zero_iff, norm_scale hr, div_lt_iff₀ hr] at h1; exact h1.le

lemma good_disc [NeZero d] {w : Site d → ℝ} {K : Finset (Site d)} (hw : IsPat w K) (hd : 3 ≤ d) {H lam q : ℝ}
    (hH : 0 < H) (hlam : 0 < lam) (hq : 0 < q) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      Good (d := d) q fun r x ω N => disc w K (δ * r) (gridB d δ H) x ω N ≤ lam * r ^ d := by
  obtain ⟨δ₀, h0, h1⟩ := hw.box_law hd hH hlam hq
  refine ⟨min δ₀ 1, by positivity, fun δ hδ hδ0 => ?_⟩
  have hδ1 := hδ0.trans (min_le_right _ _)
  refine ⟨fun r x N => ?_, ⟨(d * (H + 1) + 1) + patR K, ?_, ?_⟩, 1, zero_le_one, ?_⟩
  · refine Dep.comp (f := fun ω => disc w K (δ * r) (gridB d δ H) x ω N) ?_ fun t => t ≤ _
    refine Dep.sum (f := fun β ω => |∑ z ∈ cell (δ * r) β, prodW w x ω N z -
      cnt (δ * r) β * Real.exp (-(capW w K * (vis (δ * r) x ω N β / cnt (δ * r) β)))|) fun β _ => ?_
    exact (Dep.sum (f := fun z ω => prodW w x ω N z) fun z _ => dep_prodW w x z le_rfl).comp2 (dep_vis (δ * r) x β le_rfl)
      fun s t => |s - cnt (δ * r) β * Real.exp (-(capW w K * (t / cnt (δ * r) β)))|
  · have : 0 ≤ patR K := Finset.sum_nonneg fun _ _ => norm_nonneg _
    positivity
  · filter_upwards [eventually_ge_atTop 1] with r hr x ω
    have hr0 : 0 < r := by linarith
    have hpK : 0 ≤ patR K := Finset.sum_nonneg fun _ _ => norm_nonneg _
    refine ⟨by rw [disc_zero]; positivity, fun N hx h => ?_⟩
    refine le_trans (le_of_eq ?_) h
    refine Finset.sum_congr rfl fun β hβ => ?_
    have h2 : bx (δ * r) x ≠ β := fun h => by
      have := cell_norm hr0 hδ hδ1 hH.le hβ ((mem_cell (by positivity)).2 h)
      nlinarith
    rw [vis_skip h2]
    congr 2
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [prodW_succ, hw.off, mul_one]
    intro hK
    have h3 := cell_norm hr0 hδ hδ1 hH.le hβ hz
    have h4 := le_patR hK
    rw [emb_sub] at h4
    have h5 := norm_le_norm_add_norm_sub' (emb x) (emb z)
    nlinarith
  · filter_upwards [h1 δ hδ (hδ0.trans (min_le_left _ _)) _ fun β hβ => (mem_gridB hδ).1 hβ] with r hr x
    simpa only [not_le, one_mul] using hr x

/-- Borel–Cantelli for the walk. -/
lemma bc [NeZero d] {A : ℕ → Set (Steps d)} (h : Summable fun k => Pr (A k)) : ∀ᵐ ω ∂(W d), ∀ᶠ k in atTop, ω ∉ A k := by
  refine ae_eventually_notMem ?_
  have e : ∀ k, W d (A k) = ENNReal.ofReal (Pr (A k)) := fun k => (ofReal_measureReal (measure_ne_top _ _)).symm
  simp only [e]; exact h.tsum_ofReal_ne_top

/-- The scale `s^(1/(d-2))`. -/
noncomputable def scl (d : ℕ) (s : ℝ) : ℝ := s ^ (1 / ((d : ℝ) - 2))

lemma scl_pow (hd : 3 ≤ d) {s : ℝ} (hs : 0 ≤ s) : scl d s ^ (d - 2) = s := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  rw [scl, ← Real.rpow_natCast, ← Real.rpow_mul hs, Nat.cast_sub (by omega), Nat.cast_ofNat,
    one_div_mul_cancel (by linarith), Real.rpow_one]

lemma scl_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ scl d s := Real.rpow_nonneg hs _

lemma scl_le (hd : 3 ≤ d) {s : ℝ} (hs : 1 ≤ s) : scl d s ≤ s := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact (Real.rpow_le_rpow_of_exponent_le hs ((div_le_one (by linarith)).2 (by linarith))).trans (Real.rpow_one s).le

lemma scl_tendsto (hd : 3 ≤ d) : Tendsto (scl d) atTop atTop := by
  have h : (3 : ℝ) ≤ d := by exact_mod_cast hd
  exact tendsto_rpow_atTop (by rw [one_div]; exact inv_pos.2 (by linarith))

/-- The dyadic scales. -/
noncomputable def dy (d k : ℕ) : ℝ := scl d (k * Real.log 2)

lemma dy_tendsto (hd : 3 ≤ d) : Tendsto (dy d) atTop atTop :=
  (scl_tendsto hd).comp (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two))

lemma card_gridB (d : ℕ) {H : ℝ} (hH : 0 ≤ H) : ((gridB d 1 H).card : ℝ) ≤ (2 * H + 1) ^ d := by
  rw [gridB, Fintype.card_piFinset]; push_cast
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ d
  have h0 : 0 ≤ ⌊H / 1⌋ := Int.floor_nonneg.2 (by simpa using hH)
  have h1 := Int.floor_le (H / 1)
  rw [Int.card_Icc]
  have : (((⌊H / 1⌋ + 1 - -⌊H / 1⌋).toNat : ℤ) : ℝ) = 2 * (⌊H / 1⌋ : ℝ) + 1 := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  rw [Int.cast_natCast] at this
  rw [this, div_one] at *; linarith

lemma mem_gridB_one {H : ℝ} {y : Site d} (h : ‖emb y‖ ≤ H) : y ∈ gridB d 1 H := by
  rw [mem_gridB one_pos]; intro i
  have := (coord_le_norm (emb y) i).trans h
  simpa [emb] using this

/-- A constraint that holds at the entrance holds for all intervals. -/
lemma loc_scan {P : ℝ → Site d → Steps d → ℕ → Prop} {r H : ℝ}
    (hloc : ∀ x ω, P r x ω 0 ∧ ∀ N, H * r < ‖emb x‖ → P r (x + pos ω 1) (shift 1 ω) N → P r x ω (N + 1))
    {ω : Steps d} {m : ℕ} {z : Site d}
    (h : ∀ j < m, ‖emb (pos ω j - z)‖ ≤ H * r → ∀ N, P r (pos ω j - z) (shift j ω) N) :
    ∀ N i, i + N ≤ m → P r (pos ω i - z) (shift i ω) N := by
  intro N
  induction N with
  | zero => exact fun i _ => (hloc _ _).1
  | succ N ih =>
    intro i hi
    rcases le_or_gt ‖emb (pos ω i - z)‖ (H * r) with h1 | h1
    · exact h i (by omega) h1 _
    · refine (hloc _ _).2 N h1 ?_
      have h2 := ih (i + 1) (by omega)
      have e1 : pos ω i - z + pos (shift i ω) 1 = pos ω (i + 1) - z := by rw [pos_add]; abel
      have e2 : shift 1 (shift i ω) = shift (i + 1) ω := by funext n; simp only [shift]; congr 1; ring
      rwa [e1, e2]

/-- **The scan.** Constraints with small exceptional probability hold for all intervals. -/
theorem Good.scan [NeZero d] (hd : 3 ≤ d) {q τ C₀ : ℝ} {P : ℝ → Site d → Steps d → ℕ → Prop} (g : Good q P) (hτ : τ < q)
    (m : ℕ → ℕ) (A : ℕ → Set (Site d)) (hA : ∀ᶠ k in atTop, ∑ i ∈ Finset.range (m k), Pr {ω | pos ω i ∈ A k} ≤
      C₀ * Real.exp (τ * (k * Real.log 2))) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ᵐ ω ∂(W d), ∀ᶠ k in atTop, ∀ z : Site d,
      (∀ j < m k, ‖emb (pos ω j - z)‖ ≤ H * dy d k → pos ω j ∈ A k) →
      ∀ N i, i + N ≤ m k → P (dy d k) (pos ω i - z) (shift i ω) N := by
  obtain ⟨H, hH, hl⟩ := g.loc
  obtain ⟨C, hC, hp⟩ := g.prob
  refine ⟨H, hH, ?_⟩
  have hlog := Real.log_pos one_lt_two
  have hmeas : ∀ r x, MeasurableSet {ω | ∃ N, ¬ P r x ω N} := fun r x => by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun N => ((g.dep r x N).comp fun p => ¬ p).measurableSet
  let Bad : ℕ → Set (Steps d) := fun k => ⋃ i ∈ Finset.range (m k), ⋃ y ∈ gridB d 1 (H * dy d k),
    {ω | pos ω i ∈ A k} ∩ shift i ⁻¹' {ω | ∃ N, ¬ P (dy d k) y ω N}
  have hb : ∀ᶠ k in atTop, Pr (Bad k) ≤ (C₀ * (2 * H + 1) ^ d * C) * ((k * Real.log 2) ^ d * Real.exp (-((q - τ) * Real.log 2)) ^ k) := by
    filter_upwards [hA, (dy_tendsto hd).eventually hp, (tendsto_natCast_atTop_atTop.atTop_mul_const hlog).eventually_ge_atTop 1]
      with k h1 h2 h3
    have hk : 0 ≤ k * Real.log 2 := by positivity
    have hr0 : 0 ≤ dy d k := scl_nonneg hk
    set E := C * Real.exp (-(q * dy d k ^ (d - 2))) with hE
    have hE0 : 0 ≤ E := by positivity
    have hcard : ((gridB d 1 (H * dy d k)).card : ℝ) ≤ (2 * H + 1) ^ d * (k * Real.log 2) ^ d := by
      refine (card_gridB d (by positivity)).trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ d
      have : dy d k ≤ k * Real.log 2 := scl_le hd h3
      nlinarith
    calc _ ≤ ∑ i ∈ Finset.range (m k), ∑ y ∈ gridB d 1 (H * dy d k), Pr {ω | pos ω i ∈ A k} * E := by
          refine (Pr_biUnion _ _).trans (Finset.sum_le_sum fun i _ => (Pr_biUnion _ _).trans (Finset.sum_le_sum fun y _ => ?_))
          have hD : Dep i (· ∈ {ω : Steps d | pos ω i ∈ A k}) := (dep_pos le_rfl).comp fun y => y ∈ A k
          rw [Pr_indep hD (hmeas _ _)]
          exact mul_le_mul_of_nonneg_left (h2 y) (Pr_nonneg _)
      _ = (∑ i ∈ Finset.range (m k), Pr {ω | pos ω i ∈ A k}) * ((gridB d 1 (H * dy d k)).card * E) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C₀ * Real.exp (τ * (k * Real.log 2))) * (((2 * H + 1) ^ d * (k * Real.log 2) ^ d) * E) := by
          have h4 : 0 ≤ ∑ i ∈ Finset.range (m k), Pr {ω | pos ω i ∈ A k} := Finset.sum_nonneg fun _ _ => Pr_nonneg _
          exact mul_le_mul h1 (mul_le_mul_of_nonneg_right hcard hE0) (by positivity) (h4.trans h1)
      _ = _ := by
          rw [hE, dy, scl_pow hd hk, ← Real.exp_nat_mul]
          rw [show (k : ℝ) * (-((q - τ) * Real.log 2)) = τ * (k * Real.log 2) + -(q * (k * Real.log 2)) by ring, Real.exp_add]
          ring
  have hs : Summable fun k => Pr (Bad k) := by
    have h1 : Summable fun k : ℕ => (k : ℝ) ^ d * Real.exp (-((q - τ) * Real.log 2)) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one d (by
        rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_lt_one_iff]
        have := mul_pos (sub_pos.2 hτ) hlog; linarith)
    refine Summable.of_norm_bounded_eventually_nat ((h1.mul_left ((C₀ * (2 * H + 1) ^ d * C) * Real.log 2 ^ d))) ?_
    filter_upwards [hb] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (Pr_nonneg _)]
    exact hk.trans (le_of_eq (by rw [mul_pow]; ring))
  filter_upwards [bc hs] with ω hω
  filter_upwards [hω, (dy_tendsto hd).eventually hl] with k h1 h2 z h3
  refine loc_scan h2 fun j hj hjz N => ?_
  by_contra h4
  refine h1 (mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, mem_iUnion₂.2 ⟨pos ω j - z, mem_gridB_one hjz, h3 j hj hjz, N, h4⟩⟩)

end PartialCubeProfiles
