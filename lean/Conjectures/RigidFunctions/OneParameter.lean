import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Bases

/-!
# One-parameter subgroups of closed matrix groups

Let `Q` be a closed submonoid of a finite-dimensional real normed algebra and let `χ` be a
continuous function that is multiplicative on `Q`. If `χ` takes uncountably many values on the
invertible elements of `Q` (inverse in `Q`), then some one-parameter group `exp (t • X)` lies in `Q`
and `χ` is not constant on it. This replaces the closed subgroup theorem in the written proof.
-/

open Filter Topology NormedSpace

namespace RigidFunctions

/-- `a` lies in `Q` and has a two-sided inverse in `Q`. -/
def IsUnitIn {A : Type*} [Monoid A] (Q : Submonoid A) (a : A) : Prop :=
  a ∈ Q ∧ ∃ b ∈ Q, a * b = 1 ∧ b * a = 1

lemma IsUnitIn.mul {A : Type*} [Monoid A] {Q : Submonoid A} {a b : A}
    (ha : IsUnitIn Q a) (hb : IsUnitIn Q b) : IsUnitIn Q (a * b) := by
  obtain ⟨ha, a', ha', h1, h2⟩ := ha
  obtain ⟨hb, b', hb', h3, h4⟩ := hb
  refine ⟨Q.mul_mem ha hb, b' * a', Q.mul_mem hb' ha', ?_, ?_⟩
  · calc a * b * (b' * a') = a * (b * b') * a' := by simp only [mul_assoc]
      _ = 1 := by rw [h3, mul_one, h1]
  · calc b' * a' * (a * b) = b' * (a' * a) * b := by simp only [mul_assoc]
      _ = 1 := by rw [h2, mul_one, h4]

section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

omit [NormedAlgebra ℝ A] in
lemma norm_pow_le_of_le {a : A} {K : ℝ} (ha : ‖a‖ ≤ K) (n : ℕ) : ‖a ^ n‖ ≤ K ^ n :=
  (norm_pow_le a n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n)

omit [NormedAlgebra ℝ A] in
lemma norm_pow_sub_pow_le {a b : A} {K : ℝ} (hK : 1 ≤ K) (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * K ^ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0 : (0 : ℝ) ≤ K ^ n := by positivity
    have h : a ^ (n + 1) - b ^ (n + 1) = a ^ n * (a - b) + (a ^ n - b ^ n) * b := by
      rw [pow_succ, pow_succ]; noncomm_ring
    have h1 : ‖a ^ n * (a - b)‖ ≤ K ^ n * ‖a - b‖ :=
      (norm_mul_le _ _).trans (by gcongr; exact norm_pow_le_of_le ha n)
    have h2 : ‖(a ^ n - b ^ n) * b‖ ≤ (n * K ^ n * ‖a - b‖) * K :=
      (norm_mul_le _ _).trans (by gcongr)
    have h3 : K ^ n * ‖a - b‖ ≤ K ^ n * ‖a - b‖ * K := le_mul_of_one_le_right (by positivity) hK
    calc _ ≤ _ := h ▸ norm_add_le _ _
      _ ≤ K ^ n * ‖a - b‖ * K + (n * K ^ n * ‖a - b‖) * K := by linarith
      _ = _ := by push_cast; ring

variable [CompleteSpace A]

omit [CompleteSpace A] in
lemma norm_exp_le_exp (x : A) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  rw [Real.exp_eq_exp_ℝ, congrFun (exp_eq_tsum ℝ (𝔸 := A)) x, congrFun (exp_eq_tsum ℝ (𝔸 := ℝ)) ‖x‖]
  refine (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂 := ℝ) x)).trans ?_
  refine Summable.tsum_le_tsum (fun n => ?_) (norm_expSeries_summable' (𝕂 := ℝ) x)
    ((norm_expSeries_summable' (𝕂 := ℝ) ‖x‖).of_norm)
  rw [norm_smul, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact norm_pow_le x n

omit [NormOneClass A] in
lemma exp_add_smul (X : A) (s t : ℝ) : exp ((s + t) • X) = exp (s • X) * exp (t • X) := by
  let _ := NormedAlgebra.restrictScalars ℚ ℝ A
  rw [add_smul]
  exact exp_add_of_commute (((Commute.refl X).smul_left s).smul_right t)

omit [NormOneClass A] in
lemma exp_smul_mul_neg (X : A) (t : ℝ) : exp (t • X) * exp ((-t) • X) = 1 := by
  rw [← exp_add_smul]; simp

omit [NormOneClass A] in
lemma exp_neg_mul_smul (X : A) (t : ℝ) : exp ((-t) • X) * exp (t • X) = 1 := by
  rw [← exp_add_smul]; simp

omit [NormOneClass A] in
lemma exp_natCast_mul_smul (X : A) (t : ℝ) (n : ℕ) :
    exp (((n : ℝ) * t) • X) = exp (t • X) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← ih, ← exp_add_smul]; congr 2; push_cast; ring

omit [NormOneClass A] in
lemma continuous_exp_smul (X : A) : Continuous fun t : ℝ => exp (t • X) :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_smul_const X t).continuousAt

omit [NormOneClass A] in
/-- If `(g k - 1) / ε k → X` with `ε k → 0`, then `(g k - exp (ε k • X)) / ε k → 0`. -/
lemma tendsto_sub_exp_div {g : ℕ → A} {ε : ℕ → ℝ} {X : A} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hX : Tendsto (fun k => (ε k)⁻¹ • (g k - 1)) atTop (𝓝 X)) :
    Tendsto (fun k => (ε k)⁻¹ • (g k - exp (ε k • X))) atTop (𝓝 0) := by
  have h := hasDerivAt_iff_tendsto_slope_zero.1 (hasDerivAt_exp_smul_const X (0 : ℝ))
  have h1 : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, Eventually.of_forall fun k => (hε k).ne'⟩
  have h2 := hX.sub (h.comp h1)
  simp only [zero_smul, exp_zero, one_mul, sub_self] at h2
  refine h2.congr fun k => ?_
  simp only [Function.comp_apply, zero_add, ← smul_sub]
  congr 1; abel

/-- The powers `g k ^ ⌊t / ε k⌋` converge to `exp (t • X)` for `t ≥ 0`. -/
lemma tendsto_pow_floor {g : ℕ → A} {ε : ℕ → ℝ} {X : A} (hε : ∀ k, 0 < ε k)
    (hε0 : Tendsto ε atTop (𝓝 0)) (hg : ∀ k, ‖g k - 1‖ = ε k) (hXn : ‖X‖ = 1)
    (hX : Tendsto (fun k => (ε k)⁻¹ • (g k - 1)) atTop (𝓝 X)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun k => g k ^ ⌊t / ε k⌋₊) atTop (𝓝 (exp (t • X))) := by
  have h1 := tendsto_sub_exp_div hε hε0 hX
  have hn : ∀ k, (⌊t / ε k⌋₊ : ℝ) * ε k ≤ t := fun k => by
    have := Nat.floor_le (div_nonneg ht (hε k).le)
    calc _ ≤ t / ε k * ε k := by gcongr; exact (hε k).le
      _ = t := div_mul_cancel₀ _ (hε k).ne'
  have h2 : Tendsto (fun k => g k ^ ⌊t / ε k⌋₊ - exp (ε k • X) ^ ⌊t / ε k⌋₊) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => t * Real.exp t * ‖(ε k)⁻¹ • (g k - exp (ε k • X))‖)
      (fun k => ?_) (by simpa using h1.norm.const_mul (t * Real.exp t))
    have hK : 1 ≤ Real.exp (ε k) := Real.one_le_exp (hε k).le
    have ha : ‖g k‖ ≤ Real.exp (ε k) := by
      calc ‖g k‖ = ‖(g k - 1) + 1‖ := by simp
        _ ≤ ε k + 1 := (norm_add_le _ _).trans (by rw [hg, norm_one])
        _ ≤ _ := Real.add_one_le_exp _
    have hb : ‖exp (ε k • X)‖ ≤ Real.exp (ε k) := by
      refine (norm_exp_le_exp _).trans (le_of_eq ?_)
      rw [norm_smul, hXn, mul_one, Real.norm_of_nonneg (hε k).le]
    refine (norm_pow_sub_pow_le hK ha hb _).trans ?_
    have hp : Real.exp (ε k) ^ ⌊t / ε k⌋₊ ≤ Real.exp t := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (hn k)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hε k).le]
    calc _ ≤ (⌊t / ε k⌋₊ : ℝ) * Real.exp t * ‖g k - exp (ε k • X)‖ := by gcongr
      _ = ((⌊t / ε k⌋₊ : ℝ) * ε k) * (Real.exp t * ((ε k)⁻¹ * ‖g k - exp (ε k • X)‖)) := by
        have := (hε k).ne'
        field_simp
      _ ≤ t * (Real.exp t * ((ε k)⁻¹ * ‖g k - exp (ε k • X)‖)) := by
        have := (hε k).le
        gcongr; exact hn k
      _ = _ := by ring
  have h3 : Tendsto (fun k => (⌊t / ε k⌋₊ : ℝ) * ε k) atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => t - ε k) (h := fun _ => t)
      (by simpa using tendsto_const_nhds.sub hε0) tendsto_const_nhds (fun k => ?_) hn
    have := (Nat.lt_floor_add_one (t / ε k)).le
    rw [div_le_iff₀ (hε k)] at this
    simp only
    linarith
  have h4 := ((continuous_exp_smul X).tendsto t).comp h3
  have h5 := h2.add h4
  rw [zero_add] at h5
  refine h5.congr fun k => ?_
  simp only [Function.comp_apply, exp_natCast_mul_smul]; abel

/-- **One-parameter subgroups.** If `χ` is continuous, multiplicative on the closed submonoid `Q`,
and takes uncountably many values on the elements of `Q` that are invertible in `Q`, then `Q`
contains a one-parameter group on which `χ` is not constant. -/
theorem exists_oneParameter [FiniteDimensional ℝ A] (Q : Submonoid A) (hQ : IsClosed (Q : Set A))
    (χ : A → ℝ) (hχ : Continuous χ) (hmul : ∀ a ∈ Q, ∀ b ∈ Q, χ (a * b) = χ a * χ b)
    (hone : χ 1 = 1) (hunc : ¬ (χ '' {a | IsUnitIn Q a}).Countable) :
    ∃ X : A, (∀ t : ℝ, exp (t • X) ∈ Q) ∧ ∃ t : ℝ, χ (exp (t • X)) ≠ 1 := by
  have : ProperSpace A := FiniteDimensional.proper ℝ A
  -- elements near `1` with `χ ≠ 1`
  have near : ∀ δ > 0, ∃ g, IsUnitIn Q g ∧ ‖g - 1‖ < δ ∧ χ g ≠ 1 := by
    intro δ hδ
    by_contra! hcon
    apply hunc
    let S := {a | IsUnitIn Q a}
    have := Set.PairwiseDisjoint.countable_of_isOpen (α := S) (a := χ '' S)
      (s := fun y => {a : S | χ a = y})
      (fun y _ z _ hyz => Set.disjoint_left.2 fun a ha hb => hyz (ha.symm.trans hb))
      (by
        rintro _ -
        rw [isOpen_iff_mem_nhds]
        rintro ⟨a, ha⟩ rfl
        obtain ⟨haQ, b, hbQ, hab, hba⟩ := id ha
        have hc : Tendsto (fun x : S => ‖(x : A) * b - 1‖) (𝓝 ⟨a, ha⟩) (𝓝 0) := by
          have : Continuous fun x : S => ‖(x : A) * b - 1‖ := by fun_prop
          simpa [hab] using this.tendsto ⟨a, ha⟩
        filter_upwards [hc.eventually_lt_const hδ] with x hx
        have h1 := hcon (x * b) (x.2.mul ⟨hbQ, a, haQ, hba, hab⟩) hx
        have h2 : (x : A) = x * b * a := by rw [mul_assoc, hba, mul_one]
        change χ x = χ a
        rw [h2, hmul _ (Q.mul_mem x.2.1 hbQ) _ haQ, h1, one_mul])
      (by rintro _ ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩)
    exact this
  -- nearly shortest representatives
  have short : ∀ δ > 0, ∃ g, IsUnitIn Q g ∧ ‖g - 1‖ < δ ∧ χ g ≠ 1 ∧
      ∀ n, IsUnitIn Q n → χ n = 1 → ‖g - 1‖ ≤ 2 * ‖n * g - 1‖ := by
    intro δ hδ
    obtain ⟨g, hg, hgδ, hgχ⟩ := near δ hδ
    let T : Set ℝ := (fun n => ‖n * g - 1‖) '' {n | IsUnitIn Q n ∧ χ n = 1}
    have hone' : IsUnitIn Q (1 : A) := ⟨Q.one_mem, 1, Q.one_mem, by simp, by simp⟩
    have hTne : T.Nonempty := ⟨_, 1, ⟨hone', hone⟩, rfl⟩
    have hTb : BddBelow T := ⟨0, by rintro _ ⟨n, -, rfl⟩; exact norm_nonneg _⟩
    have hI0 : 0 ≤ sInf T := le_csInf hTne (by rintro _ ⟨n, -, rfl⟩; exact norm_nonneg _)
    have hIδ : sInf T < δ := lt_of_le_of_lt (csInf_le hTb ⟨1, ⟨hone', hone⟩, rfl⟩) (by simpa using hgδ)
    have hIpos : 0 < sInf T := by
      refine lt_of_le_of_ne hI0 fun h0 => hgχ ?_
      have hη : ∀ η > 0, |χ g - 1| ≤ η := by
        intro η hη
        obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 (hχ.continuousAt (x := 1)) η hη
        obtain ⟨_, ⟨n, ⟨hn, hn1⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hTne (h0 ▸ hρ : sInf T < ρ)
        have := hball (x := n * g) (by rw [dist_eq_norm]; exact hlt)
        rw [hmul n hn.1 g hg.1, hn1, one_mul, hone, Real.dist_eq] at this
        exact this.le
      have : |χ g - 1| ≤ 0 := le_of_forall_pos_le_add fun η h => by simpa using hη η h
      linarith [abs_nonpos_iff.1 this]
    obtain ⟨_, ⟨m, ⟨hm, hm1⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hTne
      (lt_min (by linarith : sInf T < 2 * sInf T) hIδ)
    refine ⟨m * g, hm.mul hg, hlt.trans_le (min_le_right _ _), ?_, fun n hn hn1 => ?_⟩
    · rwa [hmul m hm.1 g hg.1, hm1, one_mul]
    · refine (hlt.trans_le (min_le_left _ _)).le.trans ?_
      have : sInf T ≤ ‖n * (m * g) - 1‖ :=
        csInf_le hTb ⟨n * m, ⟨hn.mul hm, by rw [hmul n hn.1 m hm.1, hn1, hm1, one_mul]⟩,
          by simp only [mul_assoc]⟩
      linarith
  choose g hgU hgs hgχ hgmin using fun k : ℕ => short (1 / ((k : ℝ) + 1)) (by positivity)
  have hpos : ∀ k, 0 < ‖g k - 1‖ := fun k => norm_pos_iff.2 fun h => hgχ k (by
    rw [sub_eq_zero.1 h, hone])
  have h0 : Tendsto (fun k => ‖g k - 1‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (hgs k).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨X, hXs, φ, hφ, hlim⟩ := (isCompact_sphere (0 : A) 1).tendsto_subseq
    (x := fun k => ‖g k - 1‖⁻¹ • (g k - 1)) (fun k => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne'])
  have hXn : ‖X‖ = 1 := by simpa using hXs
  let ε : ℕ → ℝ := fun k => ‖g (φ k) - 1‖
  have hε : ∀ k, 0 < ε k := fun k => hpos _
  have hε0 : Tendsto ε atTop (𝓝 0) := h0.comp hφ.tendsto_atTop
  have hlim' : Tendsto (fun k => (ε k)⁻¹ • (g (φ k) - 1)) atTop (𝓝 X) := hlim
  have hpow : ∀ t : ℝ, 0 ≤ t →
      Tendsto (fun k => g (φ k) ^ ⌊t / ε k⌋₊) atTop (𝓝 (exp (t • X))) :=
    fun t ht => tendsto_pow_floor hε hε0 (fun _ => rfl) hXn hlim' ht
  have hmem : ∀ t : ℝ, 0 ≤ t → exp (t • X) ∈ Q := fun t ht =>
    hQ.mem_of_tendsto (hpow t ht) (Eventually.of_forall fun k => Q.pow_mem (hgU _).1 _)
  have hmemneg : ∀ t : ℝ, 0 ≤ t → exp ((-t) • X) ∈ Q := fun t ht => by
    choose b hbQ hb1 hb2 using fun k => (hgU k).2
    let u : Aˣ := ⟨exp (t • X), exp ((-t) • X), exp_smul_mul_neg X t, exp_neg_mul_smul X t⟩
    have h1 := (NormedRing.inverse_continuousAt u).tendsto.comp (hpow t ht)
    rw [Ring.inverse_unit] at h1
    refine hQ.mem_of_tendsto (h1.congr fun k => ?_)
      (Eventually.of_forall fun k => Q.pow_mem (hbQ (φ k)) ⌊t / ε k⌋₊)
    let v : Aˣ := ⟨g (φ k), b (φ k), hb1 _, hb2 _⟩
    change Ring.inverse ((v : A) ^ _) = _
    rw [← Units.val_pow_eq_pow_val, Ring.inverse_unit, ← inv_pow, Units.val_pow_eq_pow_val]
    rfl
  have hall : ∀ t : ℝ, exp (t • X) ∈ Q := fun t => by
    rcases le_total 0 t with h | h
    · exact hmem t h
    · simpa using hmemneg (-t) (by linarith)
  refine ⟨X, hall, ?_⟩
  by_contra! hcon
  have h1 := (tendsto_sub_exp_div hε hε0 hlim').norm
  have h2 : ∀ k, 1 ≤ 2 * (Real.exp (ε k) * ‖(ε k)⁻¹ • (g (φ k) - exp (ε k • X))‖) := fun k => by
    have h3 := hgmin (φ k) (exp ((-ε k) • X))
      ⟨hall _, _, hall (ε k), exp_neg_mul_smul X _, exp_smul_mul_neg X _⟩ (hcon _)
    have h4 : exp ((-ε k) • X) * g (φ k) - 1 = exp ((-ε k) • X) * (g (φ k) - exp (ε k • X)) := by
      rw [mul_sub, exp_neg_mul_smul]
    have h5 : ‖exp ((-ε k) • X)‖ ≤ Real.exp (ε k) := by
      refine (norm_exp_le_exp _).trans (le_of_eq ?_)
      rw [norm_smul, hXn, mul_one, norm_neg, Real.norm_of_nonneg (hε k).le]
    have h6 : ε k ≤ 2 * (Real.exp (ε k) * ‖g (φ k) - exp (ε k • X)‖) := by
      refine h3.trans ?_
      rw [h4]
      have := (norm_mul_le (exp ((-ε k) • X)) (g (φ k) - exp (ε k • X))).trans
        (mul_le_mul_of_nonneg_right h5 (norm_nonneg _))
      linarith
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hε k).le]
    calc (1 : ℝ) = (ε k)⁻¹ * ε k := (inv_mul_cancel₀ (hε k).ne').symm
      _ ≤ (ε k)⁻¹ * (2 * (Real.exp (ε k) * ‖g (φ k) - exp (ε k • X)‖)) :=
        mul_le_mul_of_nonneg_left h6 (inv_nonneg.2 (hε k).le)
      _ = _ := by ring
  have h7 : Tendsto (fun k => 2 * (Real.exp (ε k) * ‖(ε k)⁻¹ • (g (φ k) - exp (ε k • X))‖)) atTop
      (𝓝 0) := by
    have := (((Real.continuous_exp.tendsto 0).comp hε0).mul h1).const_mul 2
    simpa using this
  linarith [ge_of_tendsto' h7 h2]

end
end RigidFunctions
