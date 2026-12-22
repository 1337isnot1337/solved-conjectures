import Conjectures.SphereFiveTangent
import Conjectures.SphereFiveColour

/-!
# Three colours on almost every circle, at the tangent distance

For `m ^ 2 = 3` two sets cannot cover almost every point of the circles in a family of positive
measure. Such a circle would be split into two halves, and the second common point of two
circles contradicts the resulting orientation.
-/

open MeasureTheory Set Topology Filter
open scoped Quaternion

namespace SphereFive

variable {m : ℝ} {A : Fin 4 → Set ℍ[ℝ]}

theorem near_rel (hm : m^2 = 3) {x y ε t : ℝ} (h : 0 < 1+x*y) (he : (x-y)/(1+x*y) = ε^2)
    (ht : 0 < t) : Forb m (W m x (rt (ε, t))) (W m y t) := by
  rw [forb_W h.ne', show (y-x)/(1+x*y) = -ε^2 by rw [← he]; ring]
  exact forb_rt hm ε ht

theorem rt_contDiffAt {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 2 rt (0, t) := by
  unfold rt
  refine ContDiffAt.div ?_ (by fun_prop) (by positivity)
  refine ContDiffAt.add (by fun_prop) (ContDiffAt.mul (by fun_prop) (ContDiffAt.sqrt ?_ ?_))
  · unfold rad; fun_prop
  · exact (rad_pos (sq_nonneg _) ht).ne'

theorem rt_zero {t : ℝ} (ht : 0 < t) : rt (0, t) = -t⁻¹ := by
  unfold rt; field_simp; ring

theorem rt_sep {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun e => rt (e, t)-rt (-e, t)) (2*√(rad 0 t)/t^2) 0 := by
  have h : DifferentiableAt ℝ (fun e : ℝ => 2*√(rad (e^2) t)/(t^2*(1+(e^2)^2))) 0 := by
    refine DifferentiableAt.div (DifferentiableAt.const_mul (DifferentiableAt.sqrt ?_ ?_) _)
      (by fun_prop) (by positivity)
    · unfold rad; fun_prop
    · exact (rad_pos (sq_nonneg _) ht).ne'
  have h2 := (hasDerivAt_id (0:ℝ)).mul h.hasDerivAt
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)).congr_deriv ?_
  · simp only [rt, neg_sq, Pi.mul_apply, id]; ring
  · simp

/-- On a circle covered by two sets, next to other such circles, each set fills one half. -/
theorem tangent_half (hc : Col m A) (hm : m^2 = 3) {g : ℍ[ℝ]} {i j : Fin 4}
    (hij : i ≠ j) {τ : ℝ} (hτ : ∀ᵐ s, g*W m τ s ∈ A i ∪ A j) (hg : g ≠ 0)
    (hacc : ∀ δ > 0, ∃ y ∈ {t | ∀ᵐ s, g*W m t s ∈ A i ∪ A j}, τ-δ < y ∧ y < τ) :
    (∀ᵐ s, (s < 0 ∧ g*W m τ s ∈ A i) ∨ (0 < s ∧ g*W m τ s ∈ A j)) ∨
    (∀ᵐ s, (s < 0 ∧ g*W m τ s ∈ A j) ∨ (0 < s ∧ g*W m τ s ∈ A i)) := by
  obtain ⟨y, hy, hyt⟩ := left_seq hacc
  let H : ℝ → ℝ := fun s => sgn (A i) (g*W m τ s)
  have hH : Measurable H := (measurable_sgn (hc.meas i)).comp
    (continuous_const.mul (continuous_W_right m τ)).measurable
  have hH1 (s : ℝ) : H s = 1 ∨ H s = -1 := sgn_or _ _
  have e0 (n : ℕ) : 0 < (τ-y n)/(1+τ*y n) := div_pos (by linarith [(hy n).2.1]) (hy n).2.2
  let ε : ℕ → ℝ := fun n => √((τ-y n)/(1+τ*y n))
  have hε : Tendsto ε atTop (𝓝 0) := by simpa using hyt.sqrt
  have hε2 (n : ℕ) : (ε n)^2 = (τ-y n)/(1+τ*y n) := Real.sq_sqrt (e0 n).le
  have loc : ∀ t ∈ Ioi (0:ℝ), ∃ V ∈ 𝓝 t, ∃ σ, ∀ᵐ x, x ∈ V → H (-x⁻¹) = σ := by
    intro t (ht : 0 < t)
    have hQ : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => rt (-p.1, p.2)) (0, t) := by
      have : ContDiffAt ℝ 2 rt ((fun p : ℝ × ℝ => (-p.1, p.2)) (0, t)) := by
        simpa using rt_contDiffAt ht
      have h2 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (-p.1, p.2)) (0, t) := by fun_prop
      exact ContDiffAt.comp ((0:ℝ), t) this h2
    refine local_const hH hH1 (P := rt) (Q := fun p => rt (-p.1, p.2)) (M := fun x => -x⁻¹)
      (t₀ := t) (rt_contDiffAt ht) hQ ?_ ?_ (hasDerivAt_inv ht.ne').neg
      (by simpa using pow_pos ht 2)
      (rt_sep ht) ?_ hε (fun n => Real.sqrt_pos.mpr (e0 n)) hτ
      (W := univ ×ˢ Ioi 0) (prod_mem_nhds univ_mem (Ioi_mem_nhds ht)) fun n => ?_
    · filter_upwards [Ioi_mem_nhds ht] with x hx using rt_zero hx
    · filter_upwards [Ioi_mem_nhds ht] with x hx
      simpa using rt_zero hx
    · have := rad_pos (e := 0) le_rfl ht
      positivity
    · filter_upwards [(hy n).1] with x hx hW h1 h2
      have hx0 : 0 < x := hW.2
      have r1 := hc.opposite hij h1 hx
        ((forb_mul_left hg).mpr (near_rel hm (hy n).2.2 (hε2 n).symm hx0))
      have r2 := hc.opposite hij h2 hx
        ((forb_mul_left hg).mpr (near_rel hm (hy n).2.2 ((hε2 n).symm.trans (neg_sq _).symm) hx0))
      exact r1.trans r2.symm
  obtain ⟨σ, hσ⟩ := glue_const (f := fun x => H (-x⁻¹)) (fun x => hH1 _) isPreconnected_Ioi loc
  have neg : ∀ᵐ s, s < 0 → H s = σ := by
    filter_upwards [ae_neg_inv hσ] with s hs h0
    have := hs (by simpa using h0)
    simpa using this
  have pos : ∀ᵐ s, 0 < s → H s = -σ := by
    filter_upwards [hσ, hτ, ae_neg_inv hτ] with s h1 h2 h3 h0
    have h4 : Forb m (W m τ (-s⁻¹)) (W m τ s) := by
      rw [← rt_zero h0]
      exact near_rel hm (by nlinarith [mul_self_nonneg τ]) (by simp) h0
    have h5 := hc.opposite hij h3 h2 ((forb_mul_left hg).mpr h4)
    have h6 : H (-s⁻¹) = -H s := h5
    rw [h1 h0] at h6; linarith
  have hσ1 : σ = 1 ∨ σ = -1 := by
    by_contra h
    have : ∀ᵐ s : ℝ, ¬ s < 0 := by
      filter_upwards [neg] with s hs h0
      exact h (by rw [← hs h0]; exact hH1 s)
    rw [ae_iff] at this
    have h2 : volume (Ioo (-1:ℝ) 0) = 0 := measure_mono_null (fun s hs => not_not.mpr hs.2) this
    rw [Real.volume_Ioo] at h2; norm_num at h2
  have ne0 : ∀ᵐ s : ℝ, s ≠ 0 := by rw [ae_iff]; simp
  rcases hσ1 with h | h <;> rw [h] at neg pos
  · left
    filter_upwards [neg, pos, ne0, hτ] with s h1 h2 h3 h4
    rcases h3.lt_or_gt with h | h
    · exact Or.inl ⟨h, mem_of_sgn (h1 h)⟩
    · exact Or.inr ⟨h, h4.resolve_left (not_mem_of_sgn (h2 h))⟩
  · right
    filter_upwards [neg, pos, ne0, hτ] with s h1 h2 h3 h4
    rcases h3.lt_or_gt with h | h
    · exact Or.inl ⟨h, h4.resolve_left (not_mem_of_sgn (h1 h))⟩
    · exact Or.inr ⟨h, mem_of_sgn (by simpa using h2 h)⟩

/-- The centres whose circle is split in this way. -/
def Split (m : ℝ) (g : ℍ[ℝ]) (S T : Set ℍ[ℝ]) : Set ℝ :=
  {t | ∀ᵐ s, (s < 0 ∧ g*W m t s ∈ S) ∨ (0 < s ∧ g*W m t s ∈ T)}

theorem measurableSet_good (g : ℍ[ℝ]) {S T : Set ℍ[ℝ]} (hS : MeasurableSet S)
    (hT : MeasurableSet T) : MeasurableSet
      {p : ℝ × ℝ | (p.2 < 0 ∧ g*W m p.1 p.2 ∈ S) ∨ (0 < p.2 ∧ g*W m p.1 p.2 ∈ T)} := by
  have c : Measurable fun p : ℝ × ℝ => g*W m p.1 p.2 :=
    (continuous_const.mul (continuous_W m)).measurable
  exact ((measurableSet_lt measurable_snd measurable_const).inter (c hS)).union
    ((measurableSet_lt measurable_const measurable_snd).inter (c hT))

theorem measurableSet_split (g : ℍ[ℝ]) {S T : Set ℍ[ℝ]} (hS : MeasurableSet S)
    (hT : MeasurableSet T) : MeasurableSet (Split m g S T) := by
  have h := measurable_measure_prodMk_left (ν := (volume : Measure ℝ))
    (measurableSet_good (m := m) g hS hT).compl
  exact h (measurableSet_singleton 0)

theorem second_mem (hm : m^2 = 3) {S : Set ℍ[ℝ]} (hS : Inv S) {g : ℍ[ℝ]} {x y : ℝ}
    (h : 1+x*y ≠ 0) : g*W m x (-((y-x)/(1+x*y)/2)) ∈ S ↔ g*W m y ((y-x)/(1+x*y)/2) ∈ S := by
  have h2 : 1+x^2 ≠ 0 := by positivity
  have e : K x*(((1+x*y)/(1+x^2) : ℝ)*K ((y-x)/(1+x*y))) = K y := by
    have c1 : (1+x*y)/(1+x^2)*(1-x*((y-x)/(1+x*y))) = 1 := by field_simp; ring
    have c2 : (1+x*y)/(1+x^2)*(x+(y-x)/(1+x*y)) = y := by field_simp; ring
    generalize (1+x*y)/(1+x^2) = c at c1 c2 ⊢
    generalize (y-x)/(1+x*y) = r at c1 c2 ⊢
    apply Complex.ext
    · simp [K]; linear_combination c1
    · simp [K]; linear_combination c2
  have hc : ((1+x*y)/(1+x^2) : ℝ) ≠ 0 := div_ne_zero h h2
  generalize (1+x*y)/(1+x^2) = c at e hc
  generalize (y-x)/(1+x*y) = r at e ⊢
  have e2 : g*W m y (r/2) = g*W m x (-(r/2))*((K (-r)*(c:ℂ) : ℂ)) := by
    unfold W
    rw [← e, Quaternion.coeComplex_mul, Quaternion.coeComplex_mul, Quaternion.coeComplex_mul,
      Quaternion.coeComplex_coe]
    have h3 := second_point hm r
    calc g*(↑(K x)*((c:ℍ[ℝ])*↑(K r))*B m*↑(K (r/2))*B m)
        = g*(↑(K x)*((c:ℍ[ℝ])*(↑(K r)*B m*↑(K (r/2))*B m))) := by simp only [mul_assoc]
      _ = _ := by rw [← h3, Quaternion.coe_commutes]; simp only [mul_assoc]
  rw [e2, hS.mul_iff (mul_ne_zero (K_ne _) (by exact_mod_cast hc))]

theorem ae_diff_left {p : ℝ → Prop} (x : ℝ) (h : ∀ᵐ s, p s) :
    ∀ᵐ y : ℝ, p (-((y-x)/(1+x*y)/2)) := by
  have hU : IsOpen {y : ℝ | 1+x*y ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have hU0 : volume {y : ℝ | 1+x*y ≠ 0}ᶜ = 0 := by
    refine measure_mono_null (t := {-x⁻¹}) (fun y hy => ?_) (by simp)
    have h1 : 1+x*y = 0 := not_not.mp hy
    have h2 : x ≠ 0 := by rintro rfl; simp at h1
    rw [mem_singleton_iff]; field_simp; linarith
  refine ae_iff.mpr (null_preimage_real (f := fun y => -((y-x)/(1+x*y)/2))
    (f' := fun y => -((1*(1+x*y)-(y-x)*(x*1))/(1+x*y)^2/2)) hU hU0 (by fun_prop) (fun y hy => ?_)
    (fun y hy => ?_) (ae_iff.mp h))
  · have a : HasStrictDerivAt (fun y : ℝ => y-x) 1 y := (hasStrictDerivAt_id y).sub_const x
    have b : HasStrictDerivAt (fun y : ℝ => 1+x*y) (x*1) y :=
      ((hasStrictDerivAt_id y).const_mul x).const_add 1
    exact ((HasStrictDerivAt.div a b hy).div_const 2).neg
  · have h1 : 1+x*y ≠ 0 := hy
    have h2 : 1*(1+x*y)-(y-x)*(x*1) ≠ 0 := by nlinarith [sq_nonneg x]
    exact neg_ne_zero.mpr (div_ne_zero (div_ne_zero h2 (pow_ne_zero 2 h1)) two_ne_zero)

theorem ae_diff_right {p : ℝ → Prop} (y : ℝ) (h : ∀ᵐ s, p s) :
    ∀ᵐ x : ℝ, p ((y-x)/(1+x*y)/2) := by
  filter_upwards [ae_diff_left y h] with x hx
  convert hx using 1
  rw [mul_comm x y]; ring

theorem split_null (hc : Col m A) (hm : m^2 = 3) {g : ℍ[ℝ]} {i j : Fin 4} (hij : i ≠ j) :
    volume (Split m g (A i) (A j)) = 0 := by
  have key (T : Set ℝ) (hT : MeasurableSet T) (hT1 : ∀ x ∈ T, ∀ y ∈ T, 1+x*y ≠ 0) :
      volume (Split m g (A i) (A j) ∩ T) = 0 := by
    set F := Split m g (A i) (A j) ∩ T
    have hF : MeasurableSet F := (measurableSet_split g (hc.meas i) (hc.meas j)).inter hT
    set Z := {p : ℝ × ℝ | (p.2 < 0 ∧ g*W m p.1 p.2 ∈ A i) ∨ (0 < p.2 ∧ g*W m p.1 p.2 ∈ A j)}
    have hZ : MeasurableSet Z := measurableSet_good g (hc.meas i) (hc.meas j)
    let S₁ : Set (ℝ × ℝ) := {p | p.1 ∈ F ∧ (p.1, -((p.2-p.1)/(1+p.1*p.2)/2)) ∉ Z}
    let S₂ : Set (ℝ × ℝ) := {p | p.2 ∈ F ∧ (p.2, (p.2-p.1)/(1+p.1*p.2)/2) ∉ Z}
    have m1 : MeasurableSet S₁ := (measurable_fst hF).inter
      ((by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, -((p.2-p.1)/(1+p.1*p.2)/2))) hZ.compl)
    have m2 : MeasurableSet S₂ := (measurable_snd hF).inter
      ((by fun_prop : Measurable fun p : ℝ × ℝ => (p.2, (p.2-p.1)/(1+p.1*p.2)/2)) hZ.compl)
    have n1 : (volume : Measure ℝ).prod volume S₁ = 0 := by
      rw [Measure.measure_prod_null m1]
      refine Eventually.of_forall fun x => ?_
      by_cases hx : x ∈ F
      · have := ae_diff_left x (p := fun s => (x, s) ∈ Z) hx.1
        exact measure_mono_null (fun y hy => hy.2) (ae_iff.mp this)
      · exact measure_mono_null (fun y hy => absurd hy.1 hx) (measure_empty (μ := volume))
    have n2 : (volume : Measure ℝ).prod volume S₂ = 0 := by
      rw [Measure.prod_apply_symm m2, lintegral_eq_zero_iff (measurable_measure_prodMk_right m2)]
      refine Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ F
      · have := ae_diff_right y (p := fun s => (y, s) ∈ Z) hy.1
        exact measure_mono_null (fun x hx => hx.2) (ae_iff.mp this)
      · exact measure_mono_null (fun x hx => absurd hx.1 hy) (measure_empty (μ := volume))
    have hsub : F ×ˢ F ⊆ S₁ ∪ S₂ := by
      rintro ⟨x, y⟩ ⟨hx, hy⟩
      by_contra h
      rw [mem_union, not_or] at h
      have h1 : (x, -((y-x)/(1+x*y)/2)) ∈ Z := by_contra fun h2 => h.1 ⟨hx, h2⟩
      have h2 : (y, (y-x)/(1+x*y)/2) ∈ Z := by_contra fun h3 => h.2 ⟨hy, h3⟩
      have hxy := hT1 x hx.2 y hy.2
      have d := disjoint_left.mp (hc.disj i j hij)
      rcases h1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases h2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
        dsimp only at a1 a2 b1 b2
      · linarith
      · exact d ((second_mem hm (hc.inv i) hxy).mp a2) b2
      · exact d b2 ((second_mem hm (hc.inv j) hxy).mp a2)
      · linarith
    have h := measure_mono_null hsub (measure_union_null n1 n2)
    rw [Measure.prod_prod] at h
    exact mul_self_eq_zero.mp h
  have h1 := key (Ioi 0) measurableSet_Ioi fun x hx y hy => by
    have := mul_pos (show 0 < x from hx) (show 0 < y from hy); linarith
  have h2 := key (Iio 0) measurableSet_Iio fun x hx y hy => by
    have := mul_pos_of_neg_of_neg (show x < 0 from hx) (show y < 0 from hy); linarith
  refine measure_mono_null (fun x hx => ?_) (measure_union_null (measure_union_null h1 h2)
    (measure_singleton (μ := volume) (0:ℝ)))
  rcases lt_trichotomy x 0 with h | h | h
  · exact Or.inl (Or.inr ⟨hx, h⟩)
  · exact Or.inr h
  · exact Or.inl (Or.inl ⟨hx, h⟩)

/-- Almost every circle meets three of the four sets, at the tangent distance. -/
theorem three_tangent (hc : Col m A) (hm : m^2 = 3) {g : ℍ[ℝ]} (hg : g ≠ 0) {i j : Fin 4}
    (hij : i ≠ j) : ∀ᵐ t : ℝ, ¬ ∀ᵐ s, g*W m t s ∈ A i ∪ A j := by
  filter_upwards [ae_left {t | ∀ᵐ s, g*W m t s ∈ A i ∪ A j},
    measure_eq_zero_iff_ae_notMem.mp (split_null hc hm (g := g) hij),
    measure_eq_zero_iff_ae_notMem.mp (split_null hc hm (g := g) hij.symm)] with t h1 h2 h3 h4
  rcases tangent_half hc hm hij h4 hg (h1 h4) with h | h
  · exact h2 h
  · exact h3 h

end SphereFive
