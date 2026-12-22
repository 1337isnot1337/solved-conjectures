import Conjectures.SphereFiveNeighbour
import Conjectures.SphereFiveTangent
import Conjectures.SphereFiveColour
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Three colours on almost every circle, away from the tangent distance

For `m ^ 2 < 3` and `m ≠ 1` a circle covered by two sets, next to other such circles, would have
constant colour on a half circle. This contradicts the alternation of the colours under the
rotation between forbidden points.
-/

open MeasureTheory Set Topology Filter
open scoped Quaternion

namespace SphereFive

variable {m : ℝ} {A : Fin 4 → Set ℍ[ℝ]}

/-- Two steps from the point of `1`, with the second half-angle `x`. -/
noncomputable def V (m t x : ℝ) : ℍ[ℝ] := K t*B m*R x*B m

theorem R_eq_K {x : ℝ} (hx : Real.cos x ≠ 0) : R x = K (Real.tan x)*(Real.cos x : ℂ) := by
  apply Complex.ext
  · rw [Complex.mul_re]; simp only [R, K, Complex.ofReal_re, Complex.ofReal_im]; ring
  · rw [Complex.mul_im]; simp only [R, K, Complex.ofReal_re, Complex.ofReal_im]
    rw [Real.tan_mul_cos hx]; ring

theorem V_eq (m t : ℝ) {x : ℝ} (hx : Real.cos x ≠ 0) :
    V m t x = W m t (Real.tan x)*((Real.cos x : ℂ) : ℍ[ℝ]) := by
  unfold V W
  rw [R_eq_K hx, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe]
  calc _ = ↑(K t)*B m*↑(K (Real.tan x))*(((Real.cos x : ℝ) : ℍ[ℝ])*B m) := by
        simp only [mul_assoc]
    _ = _ := by rw [Quaternion.coe_commutes]; simp only [mul_assoc]

theorem ae_cos : ∀ᵐ x : ℝ, Real.cos x ≠ 0 := by
  rw [ae_iff]
  refine measure_mono_null (t := range fun k : ℤ => (2*k+1)*Real.pi/2) (fun x hx => ?_)
    ((countable_range _).measure_zero volume)
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp (not_not.mp hx)
  exact ⟨k, hk.symm⟩

theorem ae_tan {p : ℝ → Prop} (h : ∀ᵐ s, p s) : ∀ᵐ x : ℝ, p (Real.tan x) := by
  have hU : IsOpen {x : ℝ | Real.cos x ≠ 0} := isOpen_ne_fun Real.continuous_cos continuous_const
  have hU0 : volume {x : ℝ | Real.cos x ≠ 0}ᶜ = 0 := ae_iff.mp ae_cos
  have hm : Measurable Real.tan := by
    have : Real.tan = fun x => Real.sin x/Real.cos x := funext Real.tan_eq_sin_div_cos
    rw [this]; exact Real.measurable_sin.div Real.measurable_cos
  exact ae_iff.mpr (null_preimage_real hU hU0 hm (fun x hx => Real.hasStrictDerivAt_tan hx)
    (fun x hx => one_div_ne_zero (pow_ne_zero 2 hx)) (ae_iff.mp h))

theorem ae_V {S : Set ℍ[ℝ]} (hS : Inv S) {g : ℍ[ℝ]} {t : ℝ} (h : ∀ᵐ s, g*W m t s ∈ S) :
    ∀ᵐ x, g*V m t x ∈ S := by
  filter_upwards [ae_tan h, ae_cos] with x h1 h2
  rw [V_eq m t h2, ← mul_assoc]
  exact hS _ h1 _ (by exact_mod_cast h2)

theorem ae_shift {p : ℝ → Prop} (a : ℝ) (h : ∀ᵐ x, p x) : ∀ᵐ x : ℝ, p (x+a) :=
  (measurePreserving_add_right volume a).quasiMeasurePreserving.ae h

theorem forb_V {x y φ ψ : ℝ} (h : 1+x*y ≠ 0) : Forb m (V m x φ) (V m y ψ) ↔
    Forb m (B m*R φ*B m) (K ((y-x)/(1+x*y))*B m*R ψ*B m) := by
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
  have e2 : V m y ψ = K x*(K ((y-x)/(1+x*y))*B m*R ψ*B m*(((1+x*y)/(1+x^2) : ℝ) : ℂ)) := by
    unfold V
    rw [← e, Quaternion.coeComplex_mul, Quaternion.coeComplex_mul, Quaternion.coeComplex_coe,
      ← Quaternion.coe_commutes]
    simp only [mul_assoc]
  have e1 : V m x φ = K x*(B m*R φ*B m) := by unfold V; simp only [mul_assoc]
  rw [e1, e2, forb_mul_left (coe_ne (K_ne x)), forb_mul_right (by exact_mod_cast hc)]

theorem three_general_aux (hc : Col m A) (hm : 0 < m) (hm3 : m^2 < 3) (hm1 : m ≠ 1) {g : ℍ[ℝ]}
    (hg : g ≠ 0) {i j : Fin 4} (hij : i ≠ j) {τ : ℝ} (hτ : ∀ᵐ s, g*W m τ s ∈ A i ∪ A j)
    (hacc : ∀ δ > 0, ∃ y ∈ {t | ∀ᵐ s, g*W m t s ∈ A i ∪ A j}, τ-δ < y ∧ y < τ) : False := by
  obtain ⟨y, hy, hyt⟩ := left_seq hacc
  have hinv : Inv (A i ∪ A j) := by
    rintro x (hx | hx) z hz
    · exact Or.inl (hc.inv i x hx z hz)
    · exact Or.inr (hc.inv j x hx z hz)
  have hV := ae_V hinv hτ
  have hyV (n : ℕ) := ae_V hinv (hy n).1
  let H : ℝ → ℝ := fun x => sgn (A i) (g*V m τ x)
  have cR : Continuous fun x : ℝ => ((R x : ℂ) : ℍ[ℝ]) := continuous_coeC.comp R_contDiff.continuous
  have hH : Measurable H := by
    refine (measurable_sgn (hc.meas i)).comp (Continuous.measurable ?_)
    exact continuous_const.mul (((continuous_const.mul continuous_const).mul cR).mul
      continuous_const)
  have hH1 (x : ℝ) : H x = 1 ∨ H x = -1 := sgn_or _ _
  have e0 (n : ℕ) : 0 < (τ-y n)/(1+τ*y n) := div_pos (by linarith [(hy n).2.1]) (hy n).2.2
  let ε : ℕ → ℝ := fun n => (τ-y n)/(1+τ*y n)
  set ν := (1-m^2)/2
  have hν1 : -1 < ν := by simp only [ν]; linarith
  have hν2 : ν < 1 := by simp only [ν]; linarith [pow_pos hm 2]
  have hν0 : ν ≠ 0 := by
    intro h
    have : (1-m)*(1+m) = 0 := by simp only [ν] at h; linarith
    rcases mul_eq_zero.mp this with h | h
    · exact hm1 (by linarith)
    · linarith
  set w := Real.arccos ν/2
  have w0 : 0 < w := half_pos (Real.arccos_pos.mpr hν2)
  have w1 : w < Real.pi/2 := by
    have := Real.arccos_lt_pi.mpr hν1; simp only [w]; linarith
  have wz (x : ℝ) : wid m (0, x) = w := by rw [wid, cosw_zero hm]
  -- colours alternate under the rotation by `w`
  have alt : ∀ᵐ x, H (x+w) = -H x := by
    filter_upwards [hV, ae_shift w hV] with x h1 h2
    refine hc.opposite hij h2 h1 ((forb_mul_left hg).mpr ?_)
    rw [forb_V (by nlinarith [mul_self_nonneg τ])]
    have h3 := forb_neighbour (e := 0) (y := x) hm (Z₁_zero_ne m x) (Z₂_zero_ne hm x)
      (by rw [cosw_zero hm, abs_le]; exact ⟨hν1.le, hν2.le⟩) (σ := 1) (Or.inl rfl)
    rw [mid_zero hm, wz, one_mul, neg_zero] at h3
    simpa using h3
  let G : Set ℝ := {x | g*V m τ x ∈ A i ∪ A j ∧ g*V m τ (x-2*w) ∈ A i ∪ A j ∧
    H x = H (x-2*w)}
  have hG : ∀ᵐ x, x ∈ G := by
    filter_upwards [hV, ae_shift (-(2*w)) hV, ae_shift (-(2*w)) alt, ae_shift (-w) alt]
      with x h1 h2 h3 h4
    refine ⟨h1, h2, ?_⟩
    rw [show x+-w+w = x by ring] at h4
    rw [show x+-(2*w)+w = x+-w by ring] at h3
    rw [h4, h3, neg_neg, sub_eq_add_neg]
  have loc : ∀ t ∈ Ioo 0 (Real.pi/2), ∃ N ∈ 𝓝 t, ∃ σ, ∀ᵐ x, x ∈ N → H (x+w) = σ := by
    intro t ht
    have hcw : ContDiffAt ℝ 2 (wid m) (0, t) := by
      have h1 : ContDiffAt ℝ 2 Real.arccos (cosw m (0, t)) := by
        rw [cosw_zero hm]; exact Real.contDiffAt_arccos hν1.ne' hν2.ne
      exact (h1.comp ((0:ℝ), t) (cosw_contDiffAt hm t)).div_const 2
    have hmid := mid_contDiffAt hm t
    have hd : HasDerivAt (fun e => (mid m (e, t)+wid m (e, t))-(mid m (e, t)-wid m (e, t)+2*w))
        (-(1/√(1-ν^2))*(-(2*(1-m^2)*(Real.sin t*Real.cos t)))) 0 := by
      have h1 : HasDerivAt Real.arccos (-(1/√(1-ν^2))) (cosw m (0, t)) := by
        rw [cosw_zero hm]; exact Real.hasDerivAt_arccos hν1.ne' hν2.ne
      have h2 := (h1.comp (0:ℝ) (cosw_deriv hm t)).sub_const (2*w)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun e => ?_)
      simp only [wid, Function.comp_apply]; ring
    have hne : -(1/√(1-ν^2))*(-(2*(1-m^2)*(Real.sin t*Real.cos t))) ≠ 0 := by
      have a1 : 0 < Real.sin t :=
        Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos])
      have a2 : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have a3 : 0 < √(1-ν^2) := Real.sqrt_pos.mpr (by nlinarith)
      have a4 : 1-m^2 ≠ 0 := by intro h; exact hν0 (by simp only [ν, h]; simp)
      exact mul_ne_zero (neg_ne_zero.mpr (one_div_pos.mpr a3).ne')
        (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero a4) (mul_pos a1 a2).ne'))
    let N : Set (ℝ × ℝ) := {p | Z₁ m p.1 p.2 ≠ 0 ∧ Z₂ m p.1 p.2 ≠ 0 ∧ |cosw m p| < 1}
    have hN : N ∈ 𝓝 ((0:ℝ), t) := by
      refine inter_mem ?_ (inter_mem ?_ ?_)
      · exact (Z₁_contDiff m).continuous.continuousAt.eventually_ne (Z₁_zero_ne m t)
      · exact (Z₂_contDiff m).continuous.continuousAt.eventually_ne (Z₂_zero_ne hm t)
      · refine (cosw_contDiffAt hm t).continuousAt.abs.eventually_lt_const ?_
        change |cosw m (0, t)| < 1
        rw [cosw_zero hm, abs_lt]; exact ⟨hν1, hν2⟩
    refine local_const hH hH1 (P := fun p => mid m p+wid m p)
      (Q := fun p => mid m p-wid m p+2*w) (M := fun x => x+w) (hmid.add hcw)
      ((hmid.sub hcw).add contDiffAt_const) ?_ ?_ ((hasDerivAt_id t).add_const w) one_pos
      hd hne hyt e0 hG hN fun n => ?_
    · exact Eventually.of_forall fun x => by simp only [mid_zero hm, wz]
    · exact Eventually.of_forall fun x => by simp only [mid_zero hm, wz]; ring
    · filter_upwards [hyV n] with x hx hW h1 h2
      have hrel (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
          Forb m (g*V m τ (mid m (ε n, x)+σ*wid m (ε n, x))) (g*V m (y n) x) := by
        rw [forb_mul_left hg, forb_V (hy n).2.2.ne',
          show (y n-τ)/(1+τ*y n) = -ε n by simp only [ε]; ring]
        exact forb_neighbour hm hW.1 hW.2.1 hW.2.2.le hσ
      have r1 := hc.opposite hij (by rw [one_mul]; exact h1.1) hx (hrel 1 (Or.inl rfl))
      have h3 : mid m (ε n, x)-wid m (ε n, x)+2*w-2*w = mid m (ε n, x)+-1*wid m (ε n, x) := by ring
      have r2 := hc.opposite hij (by rw [← h3]; exact h2.2.1) hx (hrel (-1) (Or.inr rfl))
      rw [one_mul] at r1
      have r3 := h2.2.2
      rw [h3] at r3
      exact r1.trans (r2.symm.trans r3.symm)
  obtain ⟨σ, hσ⟩ := glue_const (f := fun x => H (x+w)) (fun x => hH1 _) isPreconnected_Ioo loc
  have bad : ∀ᵐ x : ℝ, x ∉ Ioo 0 (Real.pi/2-w) := by
    filter_upwards [hσ, ae_shift w hσ, ae_shift w alt] with x h1 h2 h3 hx
    have h4 := h1 ⟨hx.1, by linarith [hx.2]⟩
    have h5 := h2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [h5, h4] at h3
    rcases hH1 (x+w) with h | h <;> rw [h4] at h <;> rw [h] at h3 <;> norm_num at h3
  have h2 := measure_eq_zero_iff_ae_notMem.mpr bad
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
  linarith

/-- Almost every circle meets three of the four sets, away from the tangent distance. -/
theorem three_general (hc : Col m A) (hm : 0 < m) (hm3 : m^2 < 3) (hm1 : m ≠ 1) {g : ℍ[ℝ]}
    (hg : g ≠ 0) {i j : Fin 4} (hij : i ≠ j) : ∀ᵐ t : ℝ, ¬ ∀ᵐ s, g*W m t s ∈ A i ∪ A j := by
  filter_upwards [ae_left {t | ∀ᵐ s, g*W m t s ∈ A i ∪ A j}] with t h1 h2
  exact three_general_aux hc hm hm3 hm1 hg hij h2 (h1 h2)

end SphereFive
