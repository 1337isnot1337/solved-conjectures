import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The set of centres with an absolutely convergent Taylor series

Definitions and elementary facts: disc automorphisms, Taylor coefficients at `0`, the set
`centers f` (called `W_f` in the text), its behaviour under a change of the centre (formula (5) of
the text) and the reduction from finite exceptional sets to one point.
-/

namespace TaylorSeriesCentre

open Set Metric Filter Topology ComplexConjugate
open scoped ENNReal

noncomputable section

/-- The open unit disc. -/
def disc : Set ℂ := {z | ‖z‖ < 1}

/-- The disc automorphism `φ_w(z) = (z - w) / (1 - conj w * z)`. -/
def mob (w z : ℂ) : ℂ := (z - w) / (1 - conj w * z)

/-- The set `W_f` of all `w` in the disc such that `f ∘ φ_w` has an absolutely summable Taylor
series. -/
def centers (f : ℂ → ℂ) : Set ℂ :=
  {w | w ∈ disc ∧ ∃ a : ℕ → ℂ, Summable (fun n => ‖a n‖) ∧
    ∀ z ∈ disc, HasSum (fun n => a n * z ^ n) (f (mob w z))}

/-- The `n`-th Taylor coefficient of `g` at `0`. -/
def tc (g : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n g 0 / n.factorial

/-- The sum of the absolute values of the Taylor coefficients of `g` at `0`. -/
def taylorNorm (g : ℂ → ℂ) : ℝ≥0∞ := ∑' n, ‖tc g n‖ₑ

/-! ### Disc automorphisms -/

lemma mem_disc {z : ℂ} : z ∈ disc ↔ ‖z‖ < 1 := Iff.rfl

lemma disc_eq : disc = ball (0 : ℂ) 1 := by ext z; simp [disc]

lemma isOpen_disc : IsOpen disc := disc_eq ▸ isOpen_ball

lemma zero_mem_disc : (0 : ℂ) ∈ disc := by simp [disc]

lemma neg_mem_disc {w : ℂ} (h : w ∈ disc) : -w ∈ disc := by simpa [disc] using h

lemma one_sub_ne_zero {w z : ℂ} (h : ‖w‖ * ‖z‖ < 1) : 1 - conj w * z ≠ 0 := by
  intro h0
  have : conj w * z = 1 := (sub_eq_zero.1 h0).symm
  have h1 : ‖conj w * z‖ = 1 := by rw [this]; simp
  rw [norm_mul, Complex.norm_conj] at h1
  linarith

lemma mul_lt_one {w z : ℂ} (hw : w ∈ disc) (hz : ‖z‖ ≤ 1) : ‖w‖ * ‖z‖ < 1 := by
  have := mem_disc.1 hw
  nlinarith [norm_nonneg w, norm_nonneg z]

lemma den_ne_zero {w z : ℂ} (hw : w ∈ disc) (hz : ‖z‖ ≤ 1) : 1 - conj w * z ≠ 0 :=
  one_sub_ne_zero (mul_lt_one hw hz)

lemma normSq_identity (w z : ℂ) :
    ‖1 - conj w * z‖ ^ 2 - ‖z - w‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma one_sub_norm_mob_sq {w z : ℂ} (h : 1 - conj w * z ≠ 0) :
    1 - ‖mob w z‖ ^ 2 = (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 := by
  have h' : ‖1 - conj w * z‖ ^ 2 ≠ 0 := by positivity
  rw [mob, norm_div, div_pow, ← normSq_identity, sub_div, div_self h']

lemma mob_mem_disc {w z : ℂ} (hw : w ∈ disc) (hz : z ∈ disc) : mob w z ∈ disc := by
  have h := den_ne_zero hw (le_of_lt hz)
  have h1 := one_sub_norm_mob_sq h
  have hw' := mem_disc.1 hw
  have hz' := mem_disc.1 hz
  have : 0 < (1 - ‖w‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj w * z‖ ^ 2 := by
    have a1 : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have a2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    positivity
  rw [mem_disc]
  nlinarith [norm_nonneg (mob w z)]

lemma norm_mob_of_norm_one {w z : ℂ} (hw : w ∈ disc) (hz : ‖z‖ = 1) : ‖mob w z‖ = 1 := by
  have h1 := one_sub_norm_mob_sq (den_ne_zero hw hz.le)
  rw [hz] at h1
  have h2 : ‖mob w z‖ ^ 2 = 1 := by
    simp only [one_pow, sub_self, mul_zero, zero_div] at h1; linarith
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

lemma mob_zero_left (z : ℂ) : mob 0 z = z := by simp [mob]

lemma mob_neg_mob {w z : ℂ} (hw : w ∈ disc) (hz : ‖z‖ ≤ 1) : mob (-w) (mob w z) = z := by
  have h := den_ne_zero hw hz
  have h2 : (1 - conj w * w : ℂ) ≠ 0 := den_ne_zero hw (le_of_lt hw)
  have e1 : (mob w z - -w) = z * (1 - conj w * w) / (1 - conj w * z) := by
    unfold mob
    rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]; ring
  have e2 : 1 - conj (-w) * mob w z = (1 - conj w * w) / (1 - conj w * z) := by
    unfold mob
    rw [map_neg, eq_div_iff h, sub_mul, mul_assoc, div_mul_cancel₀ _ h]; ring
  rw [mob, e1, e2, div_div_div_cancel_right₀ h, mul_div_assoc, div_self h2, mul_one]

lemma mob_mob_neg {w z : ℂ} (hw : w ∈ disc) (hz : ‖z‖ ≤ 1) : mob w (mob (-w) z) = z := by
  simpa using mob_neg_mob (neg_mem_disc hw) hz

lemma differentiableOn_mob {w : ℂ} (hw : w ∈ disc) : DifferentiableOn ℂ (mob w) disc := by
  intro z hz
  have h := den_ne_zero hw (le_of_lt hz)
  unfold mob
  apply DifferentiableAt.differentiableWithinAt
  fun_prop (disch := exact h)

/-- The composition of two disc automorphisms is a rotation followed by an automorphism. -/
lemma mob_comp {a w : ℂ} (ha : a ∈ disc) (hw : w ∈ disc) :
    ∃ τ : ℂ, ‖τ‖ = 1 ∧ ∀ z ∈ disc, mob a (mob w z) = mob (mob (-a) w) (τ * z) := by
  have hc : (1 + conj a * w) ≠ 0 := by
    have := den_ne_zero (neg_mem_disc ha) (le_of_lt hw)
    simpa using this
  have hc' : (1 + a * conj w) ≠ 0 := by
    have := (map_ne_zero (starRingEnd ℂ)).2 hc
    simpa using this
  refine ⟨(1 + a * conj w) / (1 + conj a * w), ?_, ?_⟩
  · have : ‖1 + a * conj w‖ = ‖1 + conj a * w‖ := by
      rw [← Complex.norm_conj]; simp
    rw [norm_div, this, div_self (by simpa using hc)]
  · intro z hz
    have h1 := den_ne_zero hw (le_of_lt hz)
    have h2 := den_ne_zero ha (le_of_lt (mob_mem_disc hw hz))
    have g1 : 1 - conj a * mob w z =
        (1 - conj w * z - conj a * (z - w)) / (1 - conj w * z) := by
      unfold mob
      rw [eq_div_iff h1, sub_mul, mul_assoc, div_mul_cancel₀ _ h1]; ring
    have g2 : mob w z - a = ((z - w) - a * (1 - conj w * z)) / (1 - conj w * z) := by
      unfold mob
      rw [eq_div_iff h1, sub_mul, div_mul_cancel₀ _ h1]
    have e1 : mob a (mob w z) = ((z - w) - a * (1 - conj w * z)) /
        (1 - conj w * z - conj a * (z - w)) := by
      rw [mob, g1, g2, div_div_div_cancel_right₀ h1]
    have m1 : mob (-a) w = (w + a) / (1 + conj a * w) := by
      simp [mob]
    have m2 : conj (mob (-a) w) = (conj w + conj a) / (1 + a * conj w) := by
      simp [m1]
    have e2 : 1 - conj (mob (-a) w) * ((1 + a * conj w) / (1 + conj a * w) * z)
        = (1 - conj w * z - conj a * (z - w)) / (1 + conj a * w) := by
      rw [m2, eq_div_iff hc]
      have : (conj w + conj a) / (1 + a * conj w) *
          ((1 + a * conj w) / (1 + conj a * w) * z) * (1 + conj a * w) =
          (conj w + conj a) * z * (((1 + a * conj w) / (1 + a * conj w)) *
            ((1 + conj a * w) / (1 + conj a * w))) := by ring
      rw [sub_mul, this, div_self hc, div_self hc']
      ring
    have e3 : (1 + a * conj w) / (1 + conj a * w) * z - mob (-a) w
        = ((z - w) - a * (1 - conj w * z)) / (1 + conj a * w) := by
      rw [m1]; ring
    rw [e1, mob, e2, e3, div_div_div_cancel_right₀ hc]

/-! ### Taylor coefficients -/

lemma hasSum_tc {g : ℂ → ℂ} {R : ℝ} (hg : DifferentiableOn ℂ g (ball 0 R)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) R) : HasSum (fun n => tc g n * z ^ n) (g z) := by
  have := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := R) (f := g) hg hz
  convert this using 2 with n
  simp only [tc, sub_zero, smul_eq_mul]
  ring

lemma hasFPowerSeriesOnBall_of_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => a n * z ^ n) (g z)) :
    HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 (ENNReal.ofReal r) := by
  refine ⟨?_, by simpa using hr, ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun s hs => ?_
    have hs' : (s : ℝ) < r := by
      have := (ENNReal.lt_ofReal_iff_toReal_lt (by simp)).1 hs
      simpa using this
    have hsum := (h (s : ℂ) (by simpa using hs')).summable
    apply FormalMultilinearSeries.le_radius_of_tendsto (l := 0)
    have := hsum.tendsto_atTop_zero.norm
    refine (this.congr fun n => ?_).trans (by simp)
    simp
  · intro y hy
    have hy' : y ∈ ball (0 : ℂ) r := by
      rw [Metric.eball_ofReal] at hy; exact hy
    have := h y hy'
    rw [zero_add]
    convert this using 2 with n
    simp [mul_comm]

/-- Uniqueness of the coefficients of a power series. -/
lemma tc_eq_of_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => a n * z ^ n) (g z)) (n : ℕ) : tc g n = a n := by
  have h1 := hasFPowerSeriesOnBall_of_hasSum hr h
  have h2 := h1.factorial_smul (1 : ℂ) n
  rw [tc, iteratedDeriv_eq_iteratedFDeriv, div_eq_iff (by exact_mod_cast n.factorial_ne_zero)]
  rw [← h2]
  simp [mul_comm]

lemma differentiableOn_of_hasSum {g : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ z ∈ ball (0 : ℂ) r, HasSum (fun n => a n * z ^ n) (g z)) :
    DifferentiableOn ℂ g (ball 0 r) := by
  have := (hasFPowerSeriesOnBall_of_hasSum hr h).differentiableOn
  rwa [Metric.eball_ofReal] at this

lemma norm_tc_le {g : ℂ → ℂ} {R r C : ℝ} (hr : 0 < r) (hR : r < R)
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hC : ∀ z, ‖z‖ = r → ‖g z‖ ≤ C) (n : ℕ) :
    ‖tc g n‖ ≤ C / r ^ n := by
  have h1 : DiffContOnCl ℂ g (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hg.mono (closedBall_subset_ball hR)
  have := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr h1
    (fun z hz => hC z (by simpa using hz))
  have hn : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [tc, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  exact this.trans_eq (by ring)

/-- A function that is analytic in a disc of radius larger than `1` has absolutely summable
coefficients. -/
lemma summable_tc {g : ℂ → ℂ} {R : ℝ} (hR : 1 < R) (hg : DifferentiableOn ℂ g (ball 0 R)) :
    Summable fun n => ‖tc g n‖ := by
  obtain ⟨r, hr1, hr2⟩ := exists_between hR
  have hr0 : 0 < r := by linarith
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hg.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball hr2)))
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => norm_tc_le hr0 hr2 hg (fun z hz => hC z (by simpa using hz)) n) ?_
  have : Summable fun n : ℕ => C * (r⁻¹) ^ n :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr1)).mul_left C
  simpa [div_eq_mul_inv] using this

lemma taylorNorm_ne_top_iff {g : ℂ → ℂ} : taylorNorm g ≠ ⊤ ↔ Summable fun n => ‖tc g n‖ := by
  have : taylorNorm g = ∑' n, ENNReal.ofReal ‖tc g n‖ := by simp [taylorNorm]
  rw [this]
  constructor
  · intro h
    have := ENNReal.summable_toReal h
    simpa using this
  · intro h
    exact h.tsum_ofReal_ne_top

/-- For `f` analytic in the disc, `w ∈ W_f` says that the Taylor norm of `f ∘ φ_w` is finite. -/
theorem mem_centers_iff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disc) {w : ℂ} (hw : w ∈ disc) :
    w ∈ centers f ↔ taylorNorm (fun z => f (mob w z)) ≠ ⊤ := by
  rw [taylorNorm_ne_top_iff]
  constructor
  · rintro ⟨-, a, ha, h⟩
    have : ∀ n, tc (fun z => f (mob w z)) n = a n :=
      tc_eq_of_hasSum one_pos (by rwa [← disc_eq])
    simpa [this] using ha
  · intro h
    refine ⟨hw, _, h, fun z hz => ?_⟩
    have hd : DifferentiableOn ℂ (fun z => f (mob w z)) (ball 0 1) := by
      rw [← disc_eq]
      exact hf.comp (differentiableOn_mob hw) fun z hz => mob_mem_disc hw hz
    exact hasSum_tc hd (by rwa [← disc_eq])

/-! ### Change of the centre and finite sums -/

/-- Formula (5) of the text. -/
theorem mem_centers_comp_mob {f : ℂ → ℂ} {a w : ℂ} (ha : a ∈ disc) (hw : w ∈ disc) :
    w ∈ centers (fun z => f (mob a z)) ↔ mob (-a) w ∈ centers f := by
  obtain ⟨τ, hτ, h⟩ := mob_comp ha hw
  have hτ0 : τ ≠ 0 := by rintro rfl; simp at hτ
  have hm := mob_mem_disc (neg_mem_disc ha) hw
  constructor
  · rintro ⟨-, c, hc, hs⟩
    refine ⟨hm, fun n => c n * τ⁻¹ ^ n, by simpa [hτ] using hc, fun z hz => ?_⟩
    have hz' : τ⁻¹ * z ∈ disc := by simpa [disc, hτ] using hz
    have := hs _ hz'
    simp only [h _ hz', mul_inv_cancel_left₀ hτ0] at this
    refine this.congr_fun fun n => ?_
    rw [mul_pow]; ring
  · rintro ⟨-, c, hc, hs⟩
    refine ⟨hw, fun n => c n * τ ^ n, by simpa [hτ] using hc, fun z hz => ?_⟩
    have hz' : τ * z ∈ disc := by simpa [disc, hτ] using hz
    have := hs _ hz'
    simp only [h _ hz]
    refine this.congr_fun fun n => ?_
    rw [mul_pow]; ring

/-- Formula (5) of the text as an equality of sets. -/
theorem centers_comp_mob {f : ℂ → ℂ} {a : ℂ} (ha : a ∈ disc) :
    centers (fun z => f (mob a z)) = mob a '' centers f := by
  ext w
  constructor
  · intro h
    exact ⟨_, (mem_centers_comp_mob ha h.1).1 h, mob_mob_neg ha (le_of_lt h.1)⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_centers_comp_mob ha (mob_mem_disc ha hu.1), mob_neg_mob ha (le_of_lt hu.1)]
    exact hu

lemma centers_add {f g : ℂ → ℂ} {w : ℂ} (hf : w ∈ centers f) (hg : w ∈ centers g) :
    w ∈ centers (fun z => f z + g z) := by
  obtain ⟨hw, a, ha, h⟩ := hf
  obtain ⟨-, b, hb, h'⟩ := hg
  refine ⟨hw, fun n => a n + b n,
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_add_le _ _) (ha.add hb),
    fun z hz => ?_⟩
  simpa [add_mul] using (h z hz).add (h' z hz)

lemma centers_neg {f : ℂ → ℂ} {w : ℂ} (hf : w ∈ centers f) : w ∈ centers (fun z => -f z) := by
  obtain ⟨hw, a, ha, h⟩ := hf
  exact ⟨hw, fun n => -a n, by simpa using ha, fun z hz => by simpa using (h z hz).neg⟩

/-- The passage from one exceptional point `0` to a nonempty finite set of exceptional points. -/
theorem finite_of_single
    (h0 : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ centers f = disc \ {0})
    (E : Finset ℂ) (hne : E.Nonempty) (hE : ∀ w ∈ E, w ∈ disc) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧ centers f = disc \ (↑E : Set ℂ) := by
  classical
  obtain ⟨f0, hf0, hc0⟩ := h0
  have single : ∀ v ∈ disc, ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧
      centers f = disc \ {v} := by
    intro v hv
    have hv' := neg_mem_disc hv
    refine ⟨fun z => f0 (mob (-v) z),
      hf0.comp (differentiableOn_mob hv') fun z hz => mob_mem_disc hv' hz, ?_⟩
    ext w
    by_cases hw : w ∈ disc
    · rw [mem_centers_comp_mob hv' hw, hc0, neg_neg]
      have : mob v w = 0 ↔ w = v := by
        rw [mob, div_eq_zero_iff, sub_eq_zero]
        simp [den_ne_zero hv (le_of_lt hw)]
      simp [mob_mem_disc hv hw, hw, this]
    · simp only [Set.mem_sdiff, hw, false_and, iff_false]
      exact fun h => hw h.1
  induction hne using Finset.Nonempty.cons_induction with
  | singleton v => simpa using single v (hE v (by simp))
  | cons v s hv hs ih =>
    obtain ⟨f, hf, hcf⟩ := ih fun w hw => hE w (by simp [hw])
    obtain ⟨g, hg, hcg⟩ := single v (hE v (by simp))
    refine ⟨fun z => f z + g z, hf.add hg, ?_⟩
    ext w
    by_cases hw : w ∈ disc
    · have key1 : w ∈ centers f ↔ w ∉ s := by rw [hcf]; simp [hw]
      have key2 : w ∈ centers g ↔ w ≠ v := by rw [hcg]; simp [hw]
      simp only [Finset.coe_cons, Set.mem_sdiff, hw, true_and, mem_insert_iff, Finset.mem_coe, not_or]
      constructor
      · intro h
        constructor
        · rintro rfl
          have h1 := centers_add h (centers_neg (key1.2 hv))
          simp only [add_neg_cancel_comm] at h1
          exact key2.1 h1 rfl
        · intro hws
          have h1 := centers_add h (centers_neg (key2.2 (by rintro rfl; exact hv hws)))
          simp only [add_neg_cancel_right] at h1
          exact key1.1 h1 hws
      · rintro ⟨h1, h2⟩
        exact centers_add (key1.2 h2) (key2.2 h1)
    · simp only [Set.mem_sdiff, hw, false_and, iff_false]
      exact fun h => hw h.1

end

end TaylorSeriesCentre
