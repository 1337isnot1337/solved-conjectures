import Conjectures.GrinshpanKoebeTransport
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Algebra.BigOperators.NatAntidiagonal

/-!
# Reciprocal transport from the inverse radial equation

Assume a normalized formal chain H(x) starting at X and a driving direction d(x)
of unit modulus almost everywhere. Each coefficient of H is absolutely continuous
on [0,1]. The chain equation below is the inverse radial equation of Section 1
of the linear-index proof, multiplied by 1-d(x)(1-x)X. In that notation d(x)
is λ at s = 1-x, and H(x)(v) is the inverse of wₛ at -sv with sign reversed.

The equation (1-J)H = X defines the reciprocal J. Its transport equation follows
by the product rule in the radial parameter and in the series variable. Comparing
with the constant direction gives the inverse and source estimates. Existence
of the chain for a given analytic function is outside this formal argument.
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries MeasureTheory Filter
open scoped Topology
noncomputable section

private abbrev Series := PowerSeries ℂ

/-- Coefficients of 1-X/H for a normalized series. -/
def recip (H : PowerSeries ℂ) (j : ℕ) : ℂ :=
  coeff (j+1) H - coeff j (1 : Series) -
    ∑ i : Fin j, recip H i * coeff (j-i.val+1) H
termination_by j

def J (H : PowerSeries ℂ) : PowerSeries ℂ := mk (recip H)

theorem coeff_J (H : Series) (j : ℕ) : coeff j (J H) = recip H j := coeff_mk _ _

theorem equation {H : Series} (h₀ : constantCoeff H = 0) (h₁ : coeff 1 H = 1) :
    (1-J H) * H = X := by
  let K : Series := mk fun i => coeff (i+1) H
  have hk : X * K = H := by
    ext j
    cases j with
    | zero => simp [h₀]
    | succ j => rw [coeff_succ_X_mul]; exact coeff_mk _ _
  have he : (1-J H) * K = 1 := by
    ext j
    rw [sub_mul,one_mul,map_sub,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ,← Fin.sum_univ_eq_sum_range]
    simp only [K,coeff_mk,coeff_J,Nat.sub_self,Nat.zero_add,h₁,mul_one]
    rw [recip.eq_1 H j]
    ring
  calc
    _ = (1-J H) * (X*K) := by rw [hk]
    _ = _ := by rw [mul_left_comm,he,mul_one]

theorem zero {H : Series} (h₁ : coeff 1 H = 1) : recip H 0 = 0 := by
  rw [recip.eq_1 H 0]
  simp [h₁]

private theorem ac_sum {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i, AbsolutelyContinuousOnInterval (f i) 0 1) :
    AbsolutelyContinuousOnInterval (fun x => ∑ i ∈ s, f i x) 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact (LipschitzWith.const (0:ℂ)).lipschitzOnWith.absolutelyContinuousOnInterval
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a).add ih

variable {H : ℝ → Series} {d : ℝ → ℂ}

theorem absolutelyContinuous
    (h : ∀ j, AbsolutelyContinuousOnInterval (fun x => coeff j (H x)) 0 1) (j : ℕ) :
    AbsolutelyContinuousOnInterval (fun x => recip (H x) j) 0 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    simp only [fun x => recip.eq_1 (H x) j]
    have hc := LipschitzWith.const (α := ℝ) (coeff j (1 : Series))
    refine ((h (j+1)).sub hc.lipschitzOnWith.absolutelyContinuousOnInterval).sub ?_
    apply ac_sum univ (fun i : Fin j => fun x => recip (H x) i * coeff (j-i.val+1) (H x))
    intro i
    exact (ih i i.isLt).smul (h _)

private theorem complex_ftc {f g : ℝ → ℂ} {x : ℝ}
    (ha : AbsolutelyContinuousOnInterval f 0 x)
    (hd : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 x → HasDerivAt f (g t) t) :
    (∫ t in (0:ℝ)..x, g t) = f x - f 0 := by
  have hr := Complex.reCLM.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have hi := Complex.imCLM.lipschitzWith.comp_absolutelyContinuousOnInterval ha
  have hl {v : ℝ → ℝ} (h : IntervalIntegrable v volume 0 x) :
      IntervalIntegrable (fun t => (v t : ℂ)) volume 0 x :=
    ⟨h.1.ofReal,h.2.ofReal⟩
  calc
    _ = ∫ t in (0:ℝ)..x, ((deriv (Complex.reCLM ∘ f) t : ℝ) : ℂ) +
        ((deriv (Complex.imCLM ∘ f) t : ℝ) : ℂ) * Complex.I := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [hd] with t ht htx
      rw [(Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (ht htx)).deriv,
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (ht htx)).deriv]
      exact (Complex.re_add_im _).symm
    _ = _ := by
      rw [intervalIntegral.integral_add (hl hr.intervalIntegrable_deriv)
        ((hl hi.intervalIntegrable_deriv).mul_const _),intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal,intervalIntegral.integral_ofReal,
        hr.integral_deriv_eq_sub,hi.integral_deriv_eq_sub]
      exact Complex.re_add_im (f x - f 0)

/-- Euler operator in the formal variable. -/
def euler (U : PowerSeries ℂ) : PowerSeries ℂ := mk fun j => (j:ℂ) * coeff j U

/-- Time derivative taken separately in each coefficient. -/
def velocity (F : ℝ → PowerSeries ℂ) (x : ℝ) : PowerSeries ℂ :=
  mk fun j => deriv (fun t => coeff j (F t)) x

/-- The equation after multiplying by its linear denominator. -/
structure Chain (H : ℝ → PowerSeries ℂ) (d : ℝ → ℂ) : Prop where
  initial : H 0 = X
  const : ∀ x ∈ Set.Icc (0:ℝ) 1, constantCoeff (H x) = 0
  linear : ∀ x ∈ Set.Icc (0:ℝ) 1, coeff 1 (H x) = 1
  ac : ∀ j, AbsolutelyContinuousOnInterval (fun x => coeff j (H x)) 0 1
  unit : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 → ‖d x‖ = 1
  pde : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 →
    (1-C (d x * ((1-x:ℝ):ℂ))*X) * velocity H x = X * C (2*d x) * euler (H x)

private theorem coeff_euler (U : Series) (j : ℕ) :
    coeff j (euler U) = (j:ℂ) * coeff j U := coeff_mk _ _

private theorem euler_mul (U V : Series) :
    euler (U*V) = euler U * V + U * euler V := by
  ext j
  rw [coeff_euler,coeff_mul,map_add,coeff_mul,coeff_mul,mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro ab hab
  have h : (ab.1:ℂ)+ab.2 = j := by exact_mod_cast mem_antidiagonal.mp hab
  rw [coeff_euler,coeff_euler,← h]
  ring

private theorem euler_X : euler X = X := by
  ext j
  rw [coeff_euler,coeff_X]
  split <;> simp_all

private theorem euler_diff (U : Series) : euler (1-U) = -euler U := by
  ext j
  rw [coeff_euler,map_neg,coeff_euler,map_sub,coeff_one]
  split <;> simp_all

private theorem regular {F : ℝ → Series}
    (ha : ∀ j, AbsolutelyContinuousOnInterval (fun x => coeff j (F x)) 0 1) :
    ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 → ∀ j,
      HasDerivAt (fun y => coeff j (F y)) (coeff j (velocity F x)) x := by
  have he : ∀ᵐ x ∂volume, ∀ j, x ∈ Set.uIcc (0:ℝ) 1 →
      DifferentiableAt ℝ (fun y => coeff j (F y)) x :=
    ae_all_iff.mpr fun j => (ha j).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [he] with x hx h j
  rw [velocity,coeff_mk]
  exact (hx j (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨h.1.le,h.2⟩)).hasDerivAt

private theorem time_identity {F : ℝ → Series} {x : ℝ}
    (he : ∀ᶠ y in 𝓝 x, (1-F y) * H y = X)
    (hf : ∀ j, HasDerivAt (fun y => coeff j (F y)) (coeff j (velocity F x)) x)
    (hh : ∀ j, HasDerivAt (fun y => coeff j (H y)) (coeff j (velocity H x)) x) :
    -velocity F x * H x + (1-F x) * velocity H x = 0 := by
  ext j
  have h : HasDerivAt (fun y => coeff j ((1-F y) * H y))
      (coeff j (-velocity F x * H x + (1-F x) * velocity H x)) x := by
    simp only [map_add,coeff_mul,map_neg,map_sub,← sum_add_distrib]
    exact HasDerivAt.fun_sum (fun ab _ =>
      ((hf ab.1).const_sub _).mul (hh ab.2))
  rw [map_zero]
  apply h.unique
  apply (hasDerivAt_const x (coeff j (X : Series))).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  rw [hy]

private theorem cancel {U V : Series} (hv : coeff 1 V = 1) (hu : U * V = 0) : U = 0 := by
  have hn : V ≠ 0 := by intro h; simp [h] at hv
  rw [← order_eq_top,order_mul] at hu
  exact order_eq_top.mp ((WithTop.add_eq_top.mp hu).resolve_right (order_eq_top.not.mpr hn))

private theorem transform {U V D T A B : Series} (hv : coeff 1 V = 1)
    (he : (1-U)*V = X) (ht : -D*V+(1-U)*T = 0)
    (hp : A*T = B*euler V) : A*D = B*(1-U+euler U) := by
  have h := congrArg euler he
  rw [euler_mul,euler_diff,euler_X] at h
  apply sub_eq_zero.mp
  apply cancel hv
  linear_combination -A * ht + (1-U) * hp + B * h - B * he

private theorem rate_next (q : ℕ → ℝ → ℂ) (d : ℝ → ℂ) (j : ℕ) (x : ℝ) :
    reciprocalRate q d (j+2) x =
      d x * ((1-x:ℝ):ℂ) * reciprocalRate q d (j+1) x +
        2 * d x * (j:ℂ) * q (j+1) x := by
  cases j with
  | zero =>
    simp [reciprocalRate]
    ring
  | succ j =>
    rw [reciprocalRate,reciprocalRate,sum_Ico_succ_top (by omega),← add_assoc]
    congr 1
    · rw [mul_add,mul_sum]
      congr 1
      · rw [show j.succ+2-1 = (j.succ+1-1)+1 by omega,pow_succ _ (j.succ+1-1),
          pow_succ (d x) (j.succ+1)]
        push_cast
        simp only [Nat.succ_eq_add_one]
        ring
      apply sum_congr rfl
      intro i hi
      have hl := (mem_Ico.mp hi).2
      rw [show j.succ+2-i-1 = j.succ+1-i-1+1 by omega,pow_succ _ (j.succ+1-i-1),
        show j.succ+2-i = j.succ+1-i+1 by omega,pow_succ (d x) (j.succ+1-i)]
      push_cast
      ring
    · simp
      ring_nf
      simp

private theorem identify {x : ℝ} {D : Series} {q : ℕ → ℝ → ℂ}
    (hq : q 0 x = 0)
    (h : (1-C (d x * ((1-x:ℝ):ℂ))*X) * D =
      X * C (2*d x) * (1-mk (fun j => q j x)+euler (mk (fun j => q j x))))
    (j : ℕ) : coeff (j+1) D = reciprocalRate q d (j+1) x := by
  have hz := congrArg (coeff 0) h
  simp only [sub_mul,one_mul,map_sub,mul_assoc,coeff_C_mul,coeff_zero_X_mul,
    mul_zero,sub_zero] at hz
  induction j with
  | zero =>
    have he := congrArg (coeff 1) h
    rw [sub_mul,one_mul,mul_assoc,mul_assoc,map_sub,coeff_C_mul,coeff_succ_X_mul,
      coeff_succ_X_mul,coeff_C_mul,map_add,map_sub,coeff_euler,coeff_mk,hz,hq] at he
    simpa [reciprocalRate] using he
  | succ j ih =>
    have he := congrArg (coeff (j+2)) h
    rw [sub_mul,one_mul,mul_assoc,mul_assoc,map_sub,coeff_C_mul,coeff_succ_X_mul,
      coeff_succ_X_mul,coeff_C_mul,map_add,map_sub,coeff_euler,coeff_mk,ih] at he
    rw [rate_next]
    simp only [coeff_one,ite_eq_right (Nat.succ_ne_zero _),Nat.cast_add,Nat.cast_one] at he
    linear_combination he

def q (H : ℝ → PowerSeries ℂ) (j : ℕ) (x : ℝ) := recip (H x) j

private theorem initial_recip (j : ℕ) : recip X j = 0 := by
  have he := equation (H := X) (by simp) (by simp)
  rw [sub_mul,one_mul] at he
  have hz : J X = 0 := cancel (V := X) (by simp) (by linear_combination -he)
  rw [← coeff_J,hz,map_zero]

theorem Chain.derivative (h : Chain H d) :
    ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 → ∀ j, 0 < j →
      HasDerivAt (q H j) (reciprocalRate (q H) d j x) x := by
  let F (y : ℝ) := J (H y)
  have hac : ∀ j, AbsolutelyContinuousOnInterval (fun x => coeff j (F x)) 0 1 := by
    intro j
    simp only [F,coeff_J]
    exact absolutelyContinuous h.ac j
  have hn : ∀ᵐ x ∂volume, x ≠ (1:ℝ) := by simp [ae_iff,measure_singleton]
  filter_upwards [h.pde,regular h.ac,regular hac,hn] with x hp hh hf hn hx j hj
  have he : ∀ᶠ y in 𝓝 x, (1-F y) * H y = X := by
    filter_upwards [Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hn)] with y hy
    exact equation (h.const y hy) (h.linear y hy)
  have hl := h.linear x ⟨hx.1.le,hx.2⟩
  have ht := time_identity he (hf hx) (hh hx)
  have hq := transform hl he.self_of_nhds ht (hp hx)
  cases j with
  | zero => omega
  | succ j =>
    have hid := identify (q := q H) (zero hl) hq j
    rw [← hid]
    unfold q
    simpa only [F,coeff_J] using hf hx (j+1)

theorem Chain.integral (h : Chain H d) (j : ℕ) (hj : 0 < j)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    q H j x = ∫ t in (0:ℝ)..x, reciprocalRate (q H) d j t := by
  have ha : AbsolutelyContinuousOnInterval (q H j) 0 x :=
    (absolutelyContinuous h.ac j).mono (by
      rw [Set.uIcc_of_le hx.1,Set.uIcc_of_le zero_le_one]
      exact Set.Icc_subset_Icc le_rfl hx.2)
  rw [complex_ftc ha (by
    rw [Set.uIoc_of_le hx.1]
    filter_upwards [h.derivative] with t ht htx
    exact ht ⟨htx.1,htx.2.trans hx.2⟩ j hj)]
  simp [q,h.initial,initial_recip]

/-- The coefficients after extracting the factor X from J. -/
def shifted (V : PowerSeries ℂ) : PowerSeries ℂ := mk fun j => recip V (j+1)

/-- The part beyond the constant term in the shifted series. -/
def tail (V : PowerSeries ℂ) := shifted V - C (coeff 2 V)

private theorem shifted_const {V : Series} (h : coeff 1 V = 1) :
    constantCoeff (shifted V) = coeff 2 V := by
  rw [shifted,constantCoeff_mk,Nat.zero_add,recip.eq_1 V 1]
  simp [zero h]

private theorem recover {V : Series} (h : coeff 1 V = 1) :
    X * shifted V = J V := by
  ext j
  rw [coeff_J]
  cases j with
  | zero => rw [zero h,coeff_zero_X_mul]
  | succ j => rw [coeff_succ_X_mul,shifted,coeff_mk]

private theorem split (V : Series) :
    C (2 * (coeff 2 V / 2)) + tail V = shifted V := by
  rw [show 2 * (coeff 2 V / 2) = coeff 2 V by ring,tail]
  abel

private theorem Chain.terminal (h : Chain H d) :
    H 1 = X + X * shifted (H 1) * H 1 := by
  have h₁ := h.linear 1 ⟨zero_le_one,le_rfl⟩
  have he := equation (h.const 1 ⟨zero_le_one,le_rfl⟩) h₁
  rw [sub_mul,one_mul] at he
  rw [recover h₁]
  exact sub_eq_iff_eq_add.mp he

/-- The reciprocal estimate of Section 1 of the linear argument. -/
theorem Chain.reciprocal (h : Chain H d) :
    ‖coeff 2 (H 1) / 2‖ ≤ 1 ∧ Major (tail (H 1)) positiveInverse := by
  apply KoebeTransport.reciprocal h.unit h.integral
  · simp [tail,shifted_const (h.linear 1 ⟨zero_le_one,le_rfl⟩)]
  intro j
  rw [split,shifted,coeff_mk]
  rfl

/-- The source inequality from the normalized inverse chain. -/
theorem Chain.source {p : ℕ} {l : ℂ} (h : Chain H d) (hp : 3 ≤ p) (hl : ‖l‖ = 1) :
    Source p l (sourceCoeff l (H 1) p) (coeff 2 (H 1) / 2) := by
  obtain ⟨ha,hm⟩ := h.reciprocal
  apply source_bound hp ha hl _ hm
  rw [split]
  exact h.terminal

/-- Every coefficient of the terminal inverse is bounded by its Koebe value.
For the inverse radial flow in the linear-index proof, H(1)(v) = -f⁻¹(-v). -/
theorem Chain.inverse (h : Chain H d) : Major (H 1) positiveInverse := by
  have hq : Major (shifted (H 1)) (C 2 + positiveInverse) := by
    intro j
    have he := (KoebeTransport.transport h.unit h.integral).compare (Nat.succ_pos j)
      (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
    rw [KoebeTransport.endpoint] at he
    rw [shifted,coeff_mk]
    exact he
  have hk : positiveInverse = X + X * (C 2 + positiveInverse) * positiveInverse := by
    have hc : 1 + positiveInverse = cat := by
      rw [positiveInverse,mul_comm,add_comm,cat_eq]
    calc
      _ = X * (1 + positiveInverse)^2 := by rw [hc]; rfl
      _ = _ := by rw [map_ofNat]; ring
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [h.const 1 ⟨zero_le_one,le_rfl⟩,positiveInverse]
    | succ n =>
      rw [h.terminal,hk,map_add,map_add,mul_assoc,mul_assoc X (C 2 + positiveInverse),
        coeff_succ_X_mul,coeff_succ_X_mul]
      refine (norm_add_le _ _).trans (add_le_add (major_X _) ?_)
      rw [coeff_mul,coeff_mul]
      refine norm_sum_le_of_le _ fun ij hij => ?_
      have := mem_antidiagonal.mp hij
      rw [norm_mul]
      exact mul_le_mul (hq _) (ih _ (by omega)) (norm_nonneg _) (hq.nn _)

end
end Grinshpan.Flow.Radial
