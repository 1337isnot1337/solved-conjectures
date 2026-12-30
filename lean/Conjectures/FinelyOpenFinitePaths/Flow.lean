import Conjectures.FinelyOpenFinitePaths.Calc
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The gradient flow and its occupation measure

Let `U` be a smooth function of compact support whose Laplacian is `σ - κ` with `σ, κ ≥ 0`.  A point
with density `σ` that moves with velocity `∇U` and is killed at the rate `κ` spends in each set a
mean time of at most the volume of the set.
-/

open MeasureTheory Set Filter Metric Topology InnerProductSpace
open scoped ENNReal NNReal Laplacian

namespace FinelyOpenFinitePaths

variable {n : ℕ}

/-- `Φ z s` is the position at time `s` of the point that starts at `z` and moves with velocity
`X`. -/
structure IsFlow (X : Eu n → Eu n) (Φ : Eu n → ℝ → Eu n) : Prop where
  zero : ∀ z, Φ z 0 = z
  deriv : ∀ z s, HasDerivAt (Φ z) (X (Φ z s)) s

/-- A bounded Lipschitz vector field has a global flow. -/
lemma exists_isFlow {X : Eu n → Eu n} {K C : ℝ≥0} (hX : LipschitzWith K X) (hC : ∀ z, ‖X z‖ ≤ C) :
    ∃ Φ, IsFlow X Φ := by
  have h1 : ∀ (z : Eu n) (k : ℕ), ∃ α : ℝ → Eu n, α 0 = z ∧
      ∀ t ∈ Icc (-((k : ℝ) + 1)) (k + 1), HasDerivWithinAt α (X (α t))
        (Icc (-((k : ℝ) + 1)) (k + 1)) t := by
    intro z k
    have h0 : (0 : ℝ) ∈ Icc (-((k : ℝ) + 1)) (k + 1) := ⟨by linarith [k.cast_nonneg (α := ℝ)],
      by positivity⟩
    have hp : IsPicardLindelof (fun _ => X) (⟨0, h0⟩ : Icc (-((k : ℝ) + 1)) (k + 1)) z
        (C * (k + 1)) 0 C K :=
      ⟨fun _ _ => hX.lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ y _ => hC y, by simp⟩
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose α hα0 hα using h1
  have hαd : ∀ z (k : ℕ) (t : ℝ), t ∈ Ioo (-((k : ℝ) + 1)) (k + 1) → HasDerivAt (α z k) (X (α z k t)) t :=
    fun z k t ht => (hα z k t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hagree : ∀ z j k, j ≤ k → EqOn (α z j) (α z k) (Icc (-((j : ℝ) + 1)) (j + 1)) := by
    intro z j k hjk
    have hjk' : (j : ℝ) ≤ k := by exact_mod_cast hjk
    have hj0 : (0 : ℝ) ≤ j := j.cast_nonneg
    refine ODE_solution_unique_of_mem_Icc (v := fun _ => X) (s := fun _ => univ) (K := K) (t₀ := 0)
      (fun _ _ => hX.lipschitzOnWith) ⟨by linarith, by linarith⟩
      (fun t ht => (hα z j t ht).continuousWithinAt) (hαd z j) (fun _ _ => mem_univ _)
      (fun t ht => ?_) (fun t ht => hαd z k t ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (fun _ _ => mem_univ _) (by rw [hα0, hα0])
    exact (hα z k t ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousWithinAt.mono
      (Icc_subset_Icc (by linarith) (by linarith))
  refine ⟨fun z s => α z ⌈|s|⌉₊ s, fun z => by simp [hα0], fun z s => ?_⟩
  set k := ⌈|s|⌉₊ + 1 with hk
  have hs : |s| < (k : ℝ) := by
    rw [hk]; push_cast; linarith [Nat.le_ceil |s|]
  have hev : (fun s => α z ⌈|s|⌉₊ s) =ᶠ[𝓝 s] α z k := by
    filter_upwards [(continuous_abs.tendsto s).eventually_lt_const hs] with t ht
    have h2 : ⌈|t|⌉₊ ≤ k := Nat.ceil_le.2 ht.le
    refine hagree z _ _ h2 ?_
    have := abs_le.1 (Nat.le_ceil |t|)
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have h3 := hαd z k s ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
  have e : α z ⌈|s|⌉₊ s = α z k s := hev.eq_of_nhds
  rw [e]
  exact h3.congr_of_eventuallyEq hev

namespace IsFlow
variable {X : Eu n → Eu n} {K C : ℝ≥0} {Φ : Eu n → ℝ → Eu n}

lemma continuous_right (hΦ : IsFlow X Φ) (z : Eu n) : Continuous (Φ z) :=
  continuous_iff_continuousAt.2 fun s => (hΦ.deriv z s).continuousAt

lemma unique (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {β : ℝ → Eu n}
    (hβ : ∀ s, HasDerivAt β (X (β s)) s) {z : Eu n} {t : ℝ} (h : Φ z t = β t) : Φ z = β :=
  ODE_solution_unique_univ (v := fun _ => X) (s := fun _ => univ) (K := K)
    (fun _ => hX.lipschitzOnWith) (fun s => ⟨hΦ.deriv z s, mem_univ _⟩)
    (fun s => ⟨hβ s, mem_univ _⟩) h

lemma add (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z : Eu n) (s r : ℝ) :
    Φ (Φ z s) r = Φ z (s + r) := by
  have := hΦ.unique hX (z := Φ z s) (β := fun r => Φ z (s + r)) (t := 0)
    (fun r => by simpa using (hΦ.deriv z (s + r)).comp_const_add s r) (by simp [hΦ.zero])
  exact congrFun this r

/-- Points at which the field vanishes do not move, and they are not reached. -/
lemma const_of_zero (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {z : Eu n} {s : ℝ}
    (h : X (Φ z s) = 0) (r : ℝ) : Φ z r = Φ z s := by
  have := hΦ.unique hX (z := z) (β := fun _ => Φ z s) (t := s)
    (fun r => by simpa [h] using hasDerivAt_const r (Φ z s)) rfl
  exact congrFun this r

lemma lipschitz_right (hΦ : IsFlow X Φ) (hC : ∀ z, ‖X z‖ ≤ C) (z : Eu n) :
    LipschitzWith C (Φ z) :=
  lipschitzWith_of_nnnorm_deriv_le (fun s => (hΦ.deriv z s).differentiableAt) fun s => by
    rw [(hΦ.deriv z s).deriv]; exact hC _

lemma dist_le (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (z w : Eu n) {s : ℝ} (hs : 0 ≤ s) :
    dist (Φ z s) (Φ w s) ≤ dist z w * Real.exp (K * s) := by
  have := dist_le_of_trajectories_ODE (v := fun _ => X) (K := K) (a := 0) (b := s)
    (fun _ => hX) (hΦ.continuous_right z).continuousOn
    (fun t _ => (hΦ.deriv z t).hasDerivWithinAt) (hΦ.continuous_right w).continuousOn
    (fun t _ => (hΦ.deriv w t).hasDerivWithinAt) (δ := dist z w) (by simp [hΦ.zero]) s
    (right_mem_Icc.2 hs)
  simpa using this

/-- Joint continuity, for nonnegative times. -/
lemma continuous_joint (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hC : ∀ z, ‖X z‖ ≤ C) :
    Continuous fun q : Eu n × ℝ => Φ q.1 |q.2| := by
  rw [continuous_iff_continuousAt]
  rintro ⟨z, s⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hb : Tendsto (fun q : Eu n × ℝ => dist q.1 z * Real.exp (K * |q.2|) + C * dist |q.2| |s|)
      (𝓝 (z, s)) (𝓝 0) := by
    have : Continuous fun q : Eu n × ℝ => dist q.1 z * Real.exp (K * |q.2|) + C * dist |q.2| |s| := by
      fun_prop
    simpa using this.tendsto (z, s)
  refine squeeze_zero (fun _ => dist_nonneg) (fun q => ?_) hb
  exact (dist_triangle _ (Φ z |q.2|) _).trans (add_le_add (hΦ.dist_le hX q.1 z (abs_nonneg _))
    ((hΦ.lipschitz_right hC z).dist_le_mul _ _))

/-- Lipschitz functions along the flow. -/
lemma lipschitz_left (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {f : Eu n → ℝ} {D : ℝ≥0}
    (hf : LipschitzWith D f) (z w : Eu n) {s T : ℝ} (hs : 0 ≤ s) (hT : s ≤ T) :
    |f (Φ z s) - f (Φ w s)| ≤ D * Real.exp (K * T) * dist z w := by
  have h1 := hf.dist_le_mul (Φ z s) (Φ w s)
  rw [Real.dist_eq] at h1
  have h2 : Real.exp (K * s) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hT K.coe_nonneg)
  calc _ ≤ D * (dist z w * Real.exp (K * s)) :=
        h1.trans (mul_le_mul_of_nonneg_left (hΦ.dist_le hX z w hs) D.coe_nonneg)
    _ ≤ D * (dist z w * Real.exp (K * T)) := by gcongr
    _ = _ := by ring

end IsFlow

/-- The function `ψ` after time `s`, for a point that is killed at the rate `κ`. -/
noncomputable def killed (Φ : Eu n → ℝ → Eu n) (κ ψ : Eu n → ℝ) (s : ℝ) (z : Eu n) : ℝ :=
  ψ (Φ z s) * Real.exp (-∫ r in (0 : ℝ)..s, κ (Φ z r))

section killed
variable {X : Eu n → Eu n} {K C : ℝ≥0} {Φ : Eu n → ℝ → Eu n} {κ ψ : Eu n → ℝ} {D D' : ℝ≥0}

lemma killed_zero (hΦ : IsFlow X Φ) (z : Eu n) : killed Φ κ ψ 0 z = ψ z := by
  simp [killed, hΦ.zero]

lemma killed_nonneg (hψ : ∀ z, 0 ≤ ψ z) (s : ℝ) (z : Eu n) : 0 ≤ killed Φ κ ψ s z :=
  mul_nonneg (hψ _) (Real.exp_pos _).le

lemma killed_add (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hκ : Continuous κ) (s h : ℝ)
    (z : Eu n) : killed Φ κ ψ (h + s) z =
      killed Φ κ ψ s (Φ z h) * Real.exp (-∫ r in (0 : ℝ)..h, κ (Φ z r)) := by
  have hc : Continuous fun r => κ (Φ z r) := hκ.comp (hΦ.continuous_right z)
  rw [killed, killed, hΦ.add hX, mul_assoc, ← Real.exp_add]
  congr 2
  simp_rw [hΦ.add hX]
  rw [intervalIntegral.integral_comp_add_left (fun r => κ (Φ z r)) h, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 h)
      (hc.intervalIntegrable h (h + s))]
  ring

lemma exp_killed_le_one (hκ0 : ∀ z, 0 ≤ κ z) {s : ℝ} (hs : 0 ≤ s) (z : Eu n) :
    Real.exp (-∫ r in (0 : ℝ)..s, κ (Φ z r)) ≤ 1 := by
  rw [Real.exp_le_one_iff, neg_nonpos]
  exact intervalIntegral.integral_nonneg hs fun r _ => hκ0 _

lemma abs_killed_le (hκ0 : ∀ z, 0 ≤ κ z) {s M : ℝ} (hs : 0 ≤ s) (hM : ∀ z, |ψ z| ≤ M) (z : Eu n) :
    |killed Φ κ ψ s z| ≤ M := by
  rw [killed, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := exp_killed_le_one (Φ := Φ) hκ0 hs z
  nlinarith [hM (Φ z s), abs_nonneg (ψ (Φ z s)), Real.exp_pos (-∫ r in (0 : ℝ)..s, κ (Φ z r))]

lemma lipschitz_killed (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) (hκ : LipschitzWith D κ)
    (hψ : LipschitzWith D' ψ) (hκ0 : ∀ z, 0 ≤ κ z) {s M : ℝ} (hs : 0 ≤ s) (hM : ∀ z, |ψ z| ≤ M) :
    ∃ L : ℝ≥0, LipschitzWith L (killed Φ κ ψ s) := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set E := Real.exp (K * s)
  refine ⟨(D' * E + M * (s * (D * E))).toNNReal, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
  have hc : ∀ z, Continuous fun r => κ (Φ z r) := fun z => hκ.continuous.comp (hΦ.continuous_right z)
  set a := ∫ r in (0 : ℝ)..s, κ (Φ z r) with ha
  set b := ∫ r in (0 : ℝ)..s, κ (Φ w r) with hb
  have ha0 : 0 ≤ a := intervalIntegral.integral_nonneg hs fun r _ => hκ0 _
  have hb0 : 0 ≤ b := intervalIntegral.integral_nonneg hs fun r _ => hκ0 _
  have h1 : |a - b| ≤ s * (D * E) * dist z w := by
    rw [ha, hb, ← intervalIntegral.integral_sub ((hc z).intervalIntegrable _ _)
      ((hc w).intervalIntegrable _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := D * E * dist z w)
      fun r hr => ?_).trans (le_of_eq ?_)
    · rw [uIoc_of_le hs] at hr
      exact hΦ.lipschitz_left hX hκ z w hr.1.le hr.2
    · rw [sub_zero, abs_of_nonneg hs]; ring
  have h2 : |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
    have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b → |Real.exp (-a) - Real.exp (-b)| ≤ b - a := by
      intro a b ha hab
      rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (by linarith)))]
      have e1 := Real.add_one_le_exp (-(b - a))
      have e2 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
        rw [← Real.exp_add]; congr 1; ring
      have e3 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      rw [e2]
      nlinarith [Real.exp_pos (-a)]
    rcases le_total a b with h | h
    · rw [abs_of_nonpos (sub_nonpos.2 h)]; linarith [key a b ha0 h]
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]; exact key b a hb0 h
  have h3 := hΦ.lipschitz_left hX hψ z w hs le_rfl
  have h4 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  calc |killed Φ κ ψ s z - killed Φ κ ψ s w| =
        |(ψ (Φ z s) - ψ (Φ w s)) * Real.exp (-a) + ψ (Φ w s) * (Real.exp (-a) - Real.exp (-b))| := by
        rw [killed, killed]; congr 1; ring
    _ ≤ |ψ (Φ z s) - ψ (Φ w s)| * Real.exp (-a) +
        |ψ (Φ w s)| * |Real.exp (-a) - Real.exp (-b)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-a))]
    _ ≤ D' * E * dist z w * 1 + M * (s * (D * E) * dist z w) := by
        gcongr
        · exact hM _
        · exact h2.trans h1
    _ = _ := by ring

lemma killed_eq_zero (hΦ : IsFlow X Φ) (hX : LipschitzWith K X) {z : Eu n} (hz : X z = 0)
    (hψz : ψ z = 0) (s : ℝ) : killed Φ κ ψ s z = 0 := by
  have h := hΦ.const_of_zero hX (z := z) (s := 0) (by rw [hΦ.zero]; exact hz) s
  rw [killed, h, hΦ.zero, hψz, zero_mul]

lemma hasDerivAt_killed (hΦ : IsFlow X Φ) (hκ : Continuous κ) {g : Eu n → ℝ} {z : Eu n}
    (hg : DifferentiableAt ℝ g z) :
    HasDerivAt (fun h => g (Φ z h) * Real.exp (-∫ r in (0 : ℝ)..h, κ (Φ z r)))
      (fderiv ℝ g z (X z) - κ z * g z) 0 := by
  have hc : Continuous fun r => κ (Φ z r) := hκ.comp (hΦ.continuous_right z)
  have h1 : HasDerivAt (fun h => g (Φ z h)) (fderiv ℝ g z (X z)) 0 := by
    have h2 := hΦ.deriv z 0
    rw [hΦ.zero] at h2
    have h3 : HasFDerivAt g (fderiv ℝ g z) (Φ z 0) := by rw [hΦ.zero]; exact hg.hasFDerivAt
    exact h3.comp_hasDerivAt 0 h2
  have h2 : HasDerivAt (fun h => ∫ r in (0 : ℝ)..h, κ (Φ z r)) (κ z) 0 := by
    have := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 0)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    simpa [hΦ.zero] using this
  convert h1.mul h2.neg.exp using 1
  simp [hΦ.zero]
  ring

end killed

end FinelyOpenFinitePaths
