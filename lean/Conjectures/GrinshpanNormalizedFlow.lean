import Conjectures.GrinshpanEvolution

/-!
# Coefficient flow after removing powers of f/z

Work at a single logarithmic time. Divide the first column Nₚ by
z^(p-b) f^b using formal series, so that no pole at zero is introduced.
The direct radial equation then gives the coefficient recurrence in (7).
-/

namespace Grinshpan.Flow.Generating
open Finset PowerSeries Filter Radial
open scoped Topology
noncomputable section

variable {t : ℝ} {f : ℝ → Series} {l : ℂ} {p b : ℕ}

def quotient (F : Series) : Series := mk fun j => coeff (j+1) F

theorem X_quotient {F : Series} (h : constantCoeff F = 0) : X * quotient F = F := by
  ext j
  cases j with
  | zero => simp [h]
  | succ j => rw [coeff_succ_X_mul]; exact coeff_mk _ _

/-- Nₚ divided by z^p U^b for U = f/z. -/
def reducedFactor (f : ℝ → Series) (p b : ℕ) (x : ℝ) :=
  (1-J (f x))^b * (C ((p.centralBinom:ℂ)⁻¹) * factors (row (f x) (rev (f x))) p)

theorem factor_eq (h₀ : constantCoeff (f t) = 0) (h₁ : coeff 1 (f t) = 1) (hb : b ≤ p) :
    X^(p-b) * f t ^ b * reducedFactor f p b t = normalizedFactor f p t := by
  have h : f t ^ b * (1-J (f t))^b = X^b := by rw [← mul_pow,mul_comm,equation h₀ h₁]
  rw [reducedFactor,← mul_assoc, mul_assoc (X^(p-b)) (f t ^ b),h,
    ← pow_add,Nat.sub_add_cancel hb,normalizedFactor]
  ring

theorem Regular.reciprocal (hf : Regular f t) : Regular (fun x => J (f x)) t := by
  intro j
  simp only [coeff_J]
  induction j using Nat.strong_induction_on with
  | h j ih =>
    simp only [fun x => recip.eq_1 (f x) j]
    refine ((hf (j+1)).sub (differentiableAt_const _)).sub ?_
    exact DifferentiableAt.fun_sum fun i _ => (ih i i.isLt).mul (hf _)

theorem regular_reducedFactor (hf : Regular f t) (hr : Regular (normalizedFactor f p) t)
    (b : ℕ) : Regular (reducedFactor f p b) t := by
  refine (((Regular.const 1).sub hf.reciprocal).pow b).mul ?_
  intro j
  apply (hr (j+p)).congr_of_eventuallyEq
  filter_upwards with x
  rw [normalizedFactor,mul_left_comm,coeff_X_pow_mul]

private theorem evolve_X_pow (a : ℕ) :
    evolve l t (fun _ => X^a) = (1-C l*X) * C (a:ℂ) * X^a := by
  induction a with
  | zero =>
    have he := evolve_C (l := l) (t := t) 1
    simpa using he
  | succ a ih =>
    simp only [pow_succ]
    rw [evolve_mul (Regular.const _) (Regular.const _),ih,evolve_X,Nat.cast_succ,map_add,map_one]
    ring

private theorem cancel_prefactor {R S : Series} (h₀ : constantCoeff (f t) = 0)
    (h₁ : coeff 1 (f t) = 1) (a b : ℕ)
    (h : X^a * f t ^ b * R = X^a * f t ^ b * S) : R = S := by
  rw [mul_assoc,mul_assoc] at h
  have he := congrArg (fun y => (1-J (f t))^b * y) (X_pow_mul_cancel h)
  simp only [← mul_assoc,← mul_pow,equation h₀ h₁] at he
  exact X_pow_mul_cancel he

/-- Equation (4) after removing the prefactor z^(p-b) f^b. -/
theorem reduced_evolution (hf : Regular f t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hd : evolve l t f = (1+C l*X)*f t) (hb : b ≤ p) :
    Regular (reducedFactor f p b) t ∧
    evolve l t (reducedFactor f p b) +
      ((1-C l*X)*C ((p-b:ℕ):ℂ) + (1+C l*X)*C (b:ℂ)) * reducedFactor f p b t =
      C ((p:ℂ) * sourceCoeff l (reflectedInverse f t) p) * quotient (f t)^(p-b) := by
  obtain ⟨hr,he⟩ := direct_source hf hn hd p
  have hR := regular_reducedFactor hf hr b
  refine ⟨hR,?_⟩
  obtain ⟨h₀,h₁⟩ := hn.self_of_nhds
  have hv : evolve l t (fun x => X^(p-b) * f x ^ b * reducedFactor f p b x) =
      evolve l t (normalizedFactor f p) := by
    ext n
    apply evolve_low
    intro j _
    filter_upwards [hn] with x hx
    exact congrArg (coeff j) (factor_eq hx.1 hx.2 hb)
  rw [evolve_mul ((Regular.const _).mul (hf.pow b)) hR,
    evolve_mul (Regular.const _) (hf.pow b),evolve_X_pow,evolve_pow hf hd,he] at hv
  apply cancel_prefactor h₀ h₁ (p-b) b
  calc
    _ = _ := by exact (Eq.trans (by ring) hv)
    _ = _ := by
      have heq : X^(p-b) * quotient (f t)^(p-b) * f t ^ b = f t ^ p := by
        rw [← mul_pow,X_quotient h₀,← pow_add,Nat.sub_add_cancel hb]
      rw [← heq]
      ring

/-- The sequence R contains the coefficients before dividing by hⱼ,
D its logarithmic time derivatives and Y the forcing term. -/
structure CoefficientFlow (p b : ℕ) (l : ℂ) (R D Y : ℕ → ℂ) : Prop where
  first : p * R 0 + D 0 = Y 0
  step : ∀ j : ℕ, ((p:ℂ) + (j+1:ℕ)) * R (j+1) + D (j+1) =
    Y (j+1) + l * (((p:ℂ) - 2*b + j) * R j - D j)

private theorem extract {R D U : Series} {y : ℂ} (hb : b ≤ p)
    (h : (1+C l*X)*D + (1-C l*X)*euler R +
      ((1-C l*X)*C ((p-b:ℕ):ℂ) + (1+C l*X)*C (b:ℂ)) * R = C y * U) :
    CoefficientFlow p b l (fun j => coeff j R) (fun j => coeff j D)
      (fun j => y * coeff j U) := by
  have h' : D + euler R + C (p:ℂ) * R +
      X * (C l * (D - euler R - C ((p:ℂ) - 2*b) * R)) = C y * U := by
    rw [Nat.cast_sub hb,map_sub] at h
    rw [map_sub,map_mul,map_ofNat]
    linear_combination h
  constructor
  · have he := congrArg (coeff 0) h'
    simp only [map_add,coeff_zero_X_mul,coeff_C_mul,euler,coeff_mk,Nat.cast_zero] at he
    linear_combination he
  · intro j
    have he := congrArg (coeff (j+1)) h'
    simp only [map_add,coeff_succ_X_mul,coeff_C_mul,euler,coeff_mk] at he
    rw [map_sub,map_sub,coeff_C_mul,coeff_mk] at he
    linear_combination he

def forcing (f : ℝ → Series) (p b : ℕ) (l : ℂ) (t : ℝ) (j : ℕ) :=
  (p:ℂ) * sourceCoeff l (reflectedInverse f t) p * coeff j (quotient (f t)^(p-b))

theorem coefficient_flow (hf : Regular f t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hd : evolve l t f = (1+C l*X)*f t) (hb : b ≤ p) :
    Regular (reducedFactor f p b) t ∧
    CoefficientFlow p b l (fun j => coeff j (reducedFactor f p b t))
      (fun j => coeff j (velocity (reducedFactor f p b) t)) (forcing f p b l t) := by
  obtain ⟨hR,he⟩ := reduced_evolution hf hn hd hb
  exact ⟨hR,extract hb he⟩

def state (a : Parameters) (F : Series) (j : ℕ) := coeff j F / (a.h j : ℂ)

def speed (a : Parameters) (F : Series) (j : ℕ) :=
  coeff j F / ((a.d j : ℂ) * a.h j)

theorem state_deriv (a : Parameters) (hf : Regular f t) (j : ℕ) :
    HasDerivAt (fun x => state a (f x) j) (a.d j • speed a (velocity f t) j) t := by
  have hd := Complex.ofReal_ne_zero.mpr (a.dp j).ne'
  have hh := Complex.ofReal_ne_zero.mpr (a.hp j).ne'
  rw [Complex.real_smul,speed,show (a.d j:ℂ) *
    (coeff j (velocity f t) / ((a.d j:ℂ) * a.h j)) =
    coeff j (velocity f t) / (a.h j:ℂ) by field_simp]
  exact (hf.has j).div_const _

/-- Divide (7) by dⱼ hⱼ, using the two mass identities for the chosen weights. -/
theorem CoefficientFlow.recurs {R D : Series} {Y : ℕ → ℂ}
    (h : CoefficientFlow p b l (fun j => coeff j R) (fun j => coeff j D) Y)
    (hl : ‖l‖ = 1) (a : Parameters)
    (hd : ∀ j, (a.d j:ℂ) = p + (j:ℂ)) (he : ∀ j, (a.e j:ℂ) = p - 2*(b:ℂ) + j) :
    Recurs a (state a R) (speed a D) (fun j => Y j / (a.w j:ℂ)) l := by
  have scale (j : ℕ) : (a.d j:ℂ) * a.h j ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (a.dp j).ne')
      (Complex.ofReal_ne_zero.mpr (a.hp j).ne')
  have lhs (j : ℕ) : (a.d j:ℂ) * a.h j * (state a R j + speed a D j) =
      ((p:ℂ)+j) * coeff j R + coeff j D := by
    rw [state,speed,mul_add,mul_div_cancel₀ _ (scale j),mul_assoc,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (a.hp j).ne'),hd]
  have src (j : ℕ) : (a.d j:ℂ) * a.h j *
      ((1-a.q j) • (Y j / (a.w j:ℂ))) = Y j := by
    rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
      a.first,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (a.wp j).ne')]
  have prev (j : ℕ) : (a.d (j+1):ℂ) * a.h (j+1) *
      (a.q (j+1) • (l * (state a R j - (a.d j / a.e j) • speed a D j))) =
      l * (((p:ℂ)-2*b+j) * coeff j R - coeff j D) := by
    rw [Complex.real_smul,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
      a.second,Complex.ofReal_mul,Complex.real_smul,Complex.ofReal_div,state,speed,← he]
    have hd' := Complex.ofReal_ne_zero.mpr (a.dp j).ne'
    have he' := Complex.ofReal_ne_zero.mpr (a.ep j).ne'
    have hh' := Complex.ofReal_ne_zero.mpr (a.hp j).ne'
    field_simp
  refine ⟨hl,mul_left_cancel₀ (scale 0) ?_,fun j => mul_left_cancel₀ (scale (j+1)) ?_⟩
  · have h0 := src 0
    rw [a.q0,sub_zero,one_smul] at h0
    rw [lhs,Nat.cast_zero,add_zero,h0]
    exact h.first
  · rw [lhs,mul_add,src,prev]
    exact h.step j

/-- The normalized coefficients α of (f/z)^a. -/
def alphaCoeff (F : Series) (a j : ℕ) :=
  coeff j (quotient F ^ a) / (Root.B (2*a) j:ℂ)

theorem normal_power {c F : Series} (hp : 3 ≤ p) (hc : c^2 = quotient F) :
    Root.Normal c (2*p-3) (alphaCoeff F (p-1)) := by
  intro j
  have hn : 2*p-3+1 = 2*(p-1) := by omega
  have hb := Root.positive (by omega : 0 < 2*(p-1)) j
  rw [hn,pow_mul,hc,alphaCoeff,Complex.real_smul,
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hb.ne')]

def coefficients (a : Parameters) (f : ℝ → Series) (p b : ℕ) (x : ℝ) :=
  state a (reducedFactor f p b x)

def rates (a : Parameters) (f : ℝ → Series) (p b : ℕ) (x : ℝ) :=
  speed a (velocity (reducedFactor f p b) x)

def input (f : ℝ → Series) (p b : ℕ) (l : ℂ) (x : ℝ) (j : ℕ) :=
  sourceCoeff l (reflectedInverse f x) p * alphaCoeff (f x) (p-b) j

/-- The state derivatives and recurrence (8) at one logarithmic time. -/
theorem normalized_flow (a : Parameters) (hb : b < p)
    (had : ∀ j, (a.d j:ℂ) = p + (j:ℂ)) (hae : ∀ j, (a.e j:ℂ) = p - 2*(b:ℂ) + j)
    (haw : ∀ j, a.w j = p * Root.B (2*(p-b)) j)
    (hf : Regular f t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hd : evolve l t f = (1+C l*X)*f t) (hl : ‖l‖ = 1) :
    (∀ j, HasDerivAt (fun x => coefficients a f p b x j) (a.d j • rates a f p b t j) t) ∧
    Recurs a (coefficients a f p b t) (rates a f p b t) (input f p b l t) l := by
  obtain ⟨hR,he⟩ := coefficient_flow hf hn hd hb.le
  have hv : input f p b l t = fun j => forcing f p b l t j / (a.w j:ℂ) := by
    funext j
    have hp : (p:ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    have hB := Complex.ofReal_ne_zero.mpr (Root.positive (by omega : 0 < 2*(p-b)) j).ne'
    rw [input,forcing,alphaCoeff,haw,Complex.ofReal_mul,Complex.ofReal_natCast]
    field_simp
  rw [hv]
  exact ⟨state_deriv a hR,he.recurs hl a had hae⟩

/-- Specialize to the mass and correction used for removal of one power. -/
theorem one_power_flow (hp : 3 ≤ p) (hf : Regular f t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hd : evolve l t f = (1+C l*X)*f t) (hl : ‖l‖ = 1) :
    (∀ j, HasDerivAt (fun x => coefficients (data hp) f p 1 x j)
      ((data hp).d j • rates (data hp) f p 1 t j) t) ∧
    Recurs (data hp) (coefficients (data hp) f p 1 t) (rates (data hp) f p 1 t)
      (input f p 1 l t) l := by
  refine normalized_flow _ (by omega) ?_ ?_ ?_ hf hn hd hl
  · intro j
    simp [data,Scalar.d]
  · intro j
    simp [data,Scalar.e,Nat.cast_sub (by omega : 2 ≤ p)]
  · intro j
    rw [show 2*(p-1) = 2*(p-1)-1+1 by omega,Root.binomial]
    simp [data,Scalar.W,Scalar.mass,show p-1 ≠ 0 by omega,Scalar.rise_eq]

/-- The Koebe masses for b = 0. Here dⱼ = eⱼ and dⱼhⱼ = p·B(2p+1,j). -/
def directData (hp : 0 < p) : Parameters where
  d j := p + (j:ℝ)
  e j := p + (j:ℝ)
  h j := p * Root.B (2*p+1) j / ((p:ℝ)+j)
  w j := p * Root.B (2*p) j
  q j := 1 - Root.B (2*p) j / Root.B (2*p+1) j
  dp j := by positivity
  ep j := by positivity
  hp j := div_pos (mul_pos (by positivity) (Root.positive (by omega) j)) (by positivity)
  wp j := mul_pos (by positivity) (Root.positive (by omega) j)
  q0 := by
    have h : ∀ i, Root.B i 0 = 1 := by simp [Root.B,Root.L]
    simp [h]
  qp j := by
    apply sub_pos.mpr
    rw [div_lt_one (Root.positive (by omega) _),Root.bin_step]
    exact lt_add_of_pos_right _ (Root.positive (by omega) _)
  first j := by
    rw [mul_div_cancel₀ _ (by positivity : (p:ℝ)+j ≠ 0),sub_sub_cancel,mul_assoc,
      mul_div_cancel₀ _ (Root.positive (by omega) _).ne']
  second j := by
    rw [mul_div_cancel₀ _ (by positivity : (p:ℝ)+(↑(j+1:ℕ):ℝ) ≠ 0),
      div_mul_cancel₀ _ (by positivity : (p:ℝ)+j ≠ 0),mul_assoc,mul_sub,mul_one,
      mul_div_cancel₀ _ (Root.positive (by omega) _).ne',Root.bin_step,add_sub_cancel_left]

theorem direct_flow (hp : 0 < p) (hf : Regular f t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hd : evolve l t f = (1+C l*X)*f t) (hl : ‖l‖ = 1) :
    (∀ j, HasDerivAt (fun x => coefficients (directData hp) f p 0 x j)
      ((directData hp).d j • rates (directData hp) f p 0 t j) t) ∧
    Recurs (directData hp) (coefficients (directData hp) f p 0 t) (rates (directData hp) f p 0 t)
      (input f p 0 l t) l := by
  refine normalized_flow _ hp ?_ ?_ ?_ hf hn hd hl
  · intro j
    simp [directData]
  · intro j
    simp [directData]
  · intro j
    simp [directData]

end
end Grinshpan.Flow.Generating
