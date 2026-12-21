import Conjectures.GrinshpanGenerating

/-!
# Logarithmic evolution of the first column

The time variable here is log s. At a fixed time t, let λ denote the
driving direction. Write L for (1+λz)∂ₜ + (1−λz)z∂_z. The inputs are the
coefficientwise evolution equations of f and its reflected inverse H at
that time. Product rules recover the source in (4) without taking a
formal logarithm.
-/

namespace Grinshpan.Flow.Generating
open Finset PowerSeries Filter Radial
open scoped Topology
noncomputable section

/-- Differentiability at the given time in each coefficient. -/
def Regular (f : ℝ → Series) (t : ℝ) : Prop :=
  ∀ n, DifferentiableAt ℝ (fun x => coeff n (f x)) t

def evolve (l : ℂ) (t : ℝ) (f : ℝ → Series) :=
  (1+C l*X) * velocity f t + (1-C l*X) * euler (f t)

variable {t : ℝ} {f g : ℝ → Series} {l : ℂ}

theorem Regular.has (hf : Regular f t) (n : ℕ) :
    HasDerivAt (fun x => coeff n (f x)) (coeff n (velocity f t)) t := by
  rw [velocity,coeff_mk]
  exact (hf n).hasDerivAt

theorem Regular.const (a : Series) : Regular (fun _ => a) t :=
  fun _ => differentiableAt_const _

theorem Regular.add (hf : Regular f t) (hg : Regular g t) :
    Regular (fun x => f x + g x) t := by
  intro n
  simp only [map_add]
  exact (hf n).add (hg n)

theorem Regular.sub (hf : Regular f t) (hg : Regular g t) :
    Regular (fun x => f x - g x) t := by
  intro n
  simp only [map_sub]
  exact (hf n).sub (hg n)

private theorem dmul (hf : Regular f t) (hg : Regular g t) (n : ℕ) :
    HasDerivAt (fun x => coeff n (f x * g x))
      (coeff n (velocity f t * g t + f t * velocity g t)) t := by
  simp only [map_add,coeff_mul,← sum_add_distrib]
  exact HasDerivAt.fun_sum (fun ij _ => (hf.has ij.1).mul (hg.has ij.2))

theorem Regular.mul (hf : Regular f t) (hg : Regular g t) :
    Regular (fun x => f x * g x) t :=
  fun n => (dmul hf hg n).differentiableAt

theorem Regular.pow (hf : Regular f t) (k : ℕ) :
    Regular (fun x => f x ^ k) t := by
  induction k with
  | zero => simp only [pow_zero]; exact Regular.const _
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

theorem euler_product (u v : Series) :
    euler (u*v) = euler u * v + u * euler v := by
  ext j
  simp only [euler,coeff_mk,coeff_mul,map_add,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun ab hab => ?_
  have he : (ab.1:ℂ)+ab.2 = j := by exact_mod_cast mem_antidiagonal.mp hab
  rw [← he]
  ring

theorem evolve_mul (hf : Regular f t) (hg : Regular g t) :
    evolve l t (fun x => f x * g x) = evolve l t f * g t + f t * evolve l t g := by
  have he : velocity (fun x => f x * g x) t = velocity f t * g t + f t * velocity g t := by
    ext n
    rw [velocity,coeff_mk]
    exact (dmul hf hg n).deriv
  simp only [evolve,he,euler_product]
  ring

theorem evolve_add (hf : Regular f t) (hg : Regular g t) :
    evolve l t (fun x => f x + g x) = evolve l t f + evolve l t g := by
  have he : velocity (fun x => f x + g x) t = velocity f t + velocity g t := by
    ext n
    rw [velocity,coeff_mk,map_add]
    simp only [map_add]
    exact ((hf.has n).add (hg.has n)).deriv
  have hc : euler (f t + g t) = euler (f t) + euler (g t) := by
    ext n
    simp only [euler,coeff_mk,map_add,mul_add]
  simp only [evolve,he,hc]
  ring

theorem evolve_const (a : Series) :
    evolve l t (fun _ => a) = (1-C l*X) * euler a := by
  have hv : velocity (fun _ => a) t = 0 := by
    ext j
    simp [velocity]
  simp [evolve,hv]

theorem evolve_C (a : ℂ) : evolve l t (fun _ => C a) = 0 := by
  have he : euler (C a) = 0 := by
    ext j
    rw [euler,coeff_mk,coeff_C,map_zero]
    split <;> simp_all
  rw [evolve_const,he,mul_zero]

theorem evolve_pow (hf : Regular f t) (h : evolve l t f = (1+C l*X)*f t) (p : ℕ) :
    evolve l t (fun x => f x ^ p) = (1+C l*X)*C (p:ℂ)*f t ^ p := by
  induction p with
  | zero =>
    have he := evolve_C (l := l) (t := t) 1
    simpa using he
  | succ p ih =>
    simp only [pow_succ]
    rw [evolve_mul (hf.pow p) hf,ih,h,Nat.cast_succ,map_add,map_one]
    ring

theorem regular_sum {ι : Type} (s : Finset ι) (a : ι → ℝ → Series)
    (h : ∀ i ∈ s, Regular (a i) t) : Regular (fun x => ∑ i ∈ s, a i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Regular.const _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem evsum {ι : Type} (s : Finset ι) (a : ι → ℝ → Series)
    (h : ∀ i ∈ s, Regular (a i) t) :
    evolve l t (fun x => ∑ i ∈ s, a i x) = ∑ i ∈ s, evolve l t (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using evolve_C (l := l) (t := t) 0
  | @insert i s hi ih =>
    have hr := fun j hj => h j (mem_insert_of_mem hj : j ∈ insert i s)
    simp only [sum_insert hi]
    rw [evolve_add (h i (mem_insert_self _ _)) (regular_sum s a hr),ih hr]

private def Along (S : ℝ → Bivariate) (t : ℝ) :=
  ∀ p, Regular (fun x => coeff p (S x)) t

private def op (l : ℂ) (t : ℝ) (S : ℝ → Bivariate) : Bivariate :=
  mk fun p => evolve l t (fun x => coeff p (S x))

variable {S T : ℝ → Bivariate}

private theorem Along.const (a : Bivariate) : Along (fun _ => a) t :=
  fun _ => Regular.const _

private theorem op_add (hs : Along S t) (ht : Along T t) :
    op l t (fun x => S x + T x) = op l t S + op l t T := by
  ext p : 1
  simp only [op,coeff_mk,map_add]
  exact evolve_add (hs p) (ht p)

private theorem op_mul (hs : Along S t) (ht : Along T t) :
    op l t (fun x => S x * T x) = op l t S * T t + S t * op l t T := by
  ext p : 1
  simp only [op,coeff_mk,map_add,coeff_mul,← sum_add_distrib]
  rw [evsum _ (fun ij : ℕ × ℕ => fun x => coeff ij.1 (S x) * coeff ij.2 (T x))
    (fun ij _ => (hs _).mul (ht _))]
  exact sum_congr rfl fun ij _ => evolve_mul (hs _) (ht _)

private theorem op_outer (hs : Along S t) :
    op l t (fun x => outer (S x)) = outer (op l t S) := by
  ext p : 1
  simp only [op,coeff_mk,coeff_outer]
  rw [evolve_mul (Regular.const (p:Series)) (hs p)]
  have he : evolve l t (fun _ => (p:Series)) = 0 := by
    simpa only [map_natCast] using evolve_C (l := l) (t := t) p
  rw [he,zero_mul,zero_add]

theorem evolve_X :
    evolve l t (fun _ => X) = (1-C l*X)*X := by
  have he : euler X = X := by
    ext n
    rw [euler,coeff_mk,coeff_X]
    split <;> simp_all
  rw [evolve_const,he]

private theorem op_X :
    op l t (fun _ => C X) = C ((1-C l*X)*X) := by
  ext p : 1
  rw [op,coeff_mk]
  by_cases hp : p = 0
  · simpa only [coeff_C,ite_eq_left hp] using evolve_X (t:=t) (l:=l)
  simpa only [coeff_C,ite_eq_right hp,map_zero] using evolve_C (l := l) (t := t) 0

private theorem op_prefactor :
    op l t (fun _ => C X * (1+X)) = C ((1-C l*X)*X) * (1+X) := by
  have he : op l t (fun _ => 1+X) = 0 := by
    ext p : 1
    rw [op,coeff_mk,map_zero]
    have ha : ∃ a : ℂ, coeff p (1+X:Bivariate) = C a := by
      refine ⟨(if p=0 then 1 else 0)+(if p=1 then 1 else 0),?_⟩
      rw [map_add,coeff_one,coeff_X,map_add]
      split_ifs <;> simp
    obtain ⟨a,ha⟩ := ha
    rw [ha,evolve_C]
  rw [op_mul (Along.const (C X)) (Along.const (1+X)),op_X,he,mul_zero,add_zero]

private theorem euler_outer (U V : Bivariate) :
    outer (U*V) = outer U*V + U*outer V := by
  ext p : 1
  rw [coeff_outer,coeff_mul,map_add,coeff_mul,coeff_mul,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun ij hij => ?_
  have he : (ij.1:Series)+ij.2 = p := by
    rw [← Nat.cast_add,mem_antidiagonal.mp hij]
  rw [coeff_outer,coeff_outer,← he]
  ring

private theorem reg_C {H : ℝ → Series} (hh : Regular H t) (p : ℕ) :
    Regular (fun x => C (coeff p (H x))) t := by
  intro i
  by_cases hi : i = 0
  · simpa only [coeff_C,ite_eq_left hi] using hh p
  simp only [coeff_C,ite_eq_right hi]
  exact differentiableAt_const _

private theorem ev_C {H : ℝ → Series} (hh : Regular H t) (p : ℕ) :
    evolve l t (fun x => C (coeff p (H x))) =
      (1+C l*X)*C (coeff p (velocity H t)) := by
  have he : velocity (fun x => C (coeff p (H x))) t = C (coeff p (velocity H t)) := by
    ext i
    rw [velocity,coeff_mk]
    by_cases hi : i = 0
    · simpa only [coeff_C,ite_eq_left hi] using (hh.has p).deriv
    simp [coeff_C,hi]
  rw [evolve,he,← evolve_const (t:=t),evolve_C,add_zero]

private theorem op_arg {H : ℝ → Series} (hf : Regular f t) (hh : Regular H t)
    (h : evolve l t f = (1+C l*X)*f t) :
    op l t (fun x => argument (f x) (H x)) =
      C (1+C l*X) * argument (f t) (velocity H t + euler (H t)) := by
  ext p : 1
  simp only [op,coeff_mk,coeff_argument,coeff_C_mul]
  rw [evolve_mul (reg_C hh p) (hf.pow p),ev_C hh p,evolve_pow hf h,map_add,euler,coeff_mk,
    map_add,map_mul]
  ring

private theorem argument_add (f H K : Series) :
    argument f (H+K) = argument f H + argument f K := by
  ext p : 1
  simp only [coeff_argument,map_add,add_mul]

private theorem argument_sub (f H K : Series) :
    argument f (H-K) = argument f H - argument f K := by
  ext p : 1
  simp only [coeff_argument,map_sub,sub_mul]

private theorem argument_C (f : Series) (a : ℂ) : argument f (C a) = C (C a) := by
  ext p : 1
  rw [coeff_argument,coeff_C,coeff_C]
  split <;> simp_all

private theorem argument_one (f : Series) : argument f 1 = 1 := by
  simpa using argument_C f 1

private theorem op_y {H : ℝ → Series} (hf : Regular f t) (hh : Regular H t)
    (hd : evolve l t f = (1+C l*X)*f t)
    (hi : (1-C l*H t)*(velocity H t + euler (H t)) = H t*(1+C l*H t)) :
    let Y := fun x => argument (f x) (H x)
    (1-C (C l)*Y t)*op l t Y = (1+C (C l)*C X)*Y t*(1+C (C l)*Y t) := by
  have he := congrArg (argument (f t)) hi
  simp only [argument_mul,argument_sub,argument_add,argument_one,argument_C] at he
  dsimp only
  rw [op_arg hf hh hd,map_add,map_one,map_mul,mul_left_comm,argument_add,he,mul_assoc]

private theorem op_congr (h : S =ᶠ[𝓝 t] T) : op l t S = op l t T := by
  have he := h.self_of_nhds
  ext p : 1
  have hv : velocity (fun x => coeff p (S x)) t = velocity (fun x => coeff p (T x)) t := by
    ext j
    simp only [velocity,coeff_mk]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [h] with y hy
    rw [hy]
  simp only [op,coeff_mk,evolve,he,hv]

private theorem reg_first {Y : ℝ → Bivariate} (hy : Along Y t)
    (h : ∀ᶠ x in 𝓝 t, C X * ((1+X) * S x) = C X + Y x)
    (hs : ∀ x, coeff 0 (S x) = 1) : Along S t := by
  intro p
  induction p with
  | zero =>
    simp only [hs]
    exact Regular.const _
  | succ p ih =>
    intro j
    apply ((hy (p+1) (j+1)).sub (ih j)).congr_of_eventuallyEq
    filter_upwards [h] with y he
    have hv := congrArg (coeff (p+1)) he
    rw [coeff_C_mul,map_add,coeff_C,ite_eq_right (Nat.succ_ne_zero _),zero_add,
      add_mul,one_mul,map_add,coeff_succ_X_mul] at hv
    have ho := congrArg (coeff (j+1)) hv
    rw [coeff_succ_X_mul,map_add] at ho
    exact eq_sub_of_add_eq ho

private theorem reg_log (hs : Along S t) (h₀ : ∀ x, coeff 0 (S x) = 1)
    (h : ∀ x, outer (S x) = T x * S x) : Along T t := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    have hr := regular_sum (range p) (fun i => fun y => coeff i (T y) * coeff (p-i) (S y))
      (fun i hi => (ih i (mem_range.mp hi)).mul (hs _))
    have he : (fun x => coeff p (T x)) = fun x =>
        (p:Series) * coeff p (S x) - ∑ i ∈ range p, coeff i (T x) * coeff (p-i) (S x) := by
      funext x
      have ho := congrArg (coeff p) (h x)
      rw [coeff_outer,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        sum_range_succ,Nat.sub_self,h₀,mul_one] at ho
      rw [ho]
      abel
    rw [he]
    exact ((Regular.const _).mul (hs p)).sub hr

private theorem nozero (R : Type) [Semiring R] [NoZeroDivisors R] :
    NoZeroDivisors (PowerSeries R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    simp_rw [← order_eq_top,order_mul] at h ⊢
    exact WithTop.add_eq_top.mp h

private theorem solve {R : Type} [CommRing R] [NoZeroDivisors R]
    (z u a y s w dy ds : R) (hz : z ≠ 0) (hu : u ≠ 0) (hy : 1-a*y ≠ 0)
    (hs : z*u*s = z+y)
    (ht : (1-a*z)*z*u*s + z*u*ds = (1-a*z)*z + dy)
    (hd : (1-a*y)*dy = (1+a*z)*y*(1+a*y))
    (hw : (1-a*y)*w = a*y) : ds = 2*w*s := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hy hz) hu)
  linear_combination (1-a*y)*ht + hd - 2*z*u*s*hw - ((1-a*y)*(1-a*z)+2*a*y)*hs

private theorem evolve_first {Y : ℝ → Bivariate} {w : Bivariate}
    (hs : Along S t) (hy : Along Y t) (hz : constantCoeff (Y t) = 0)
    (hf : ∀ᶠ x in 𝓝 t, C X * ((1+X) * S x) = C X + Y x)
    (hd : (1-C (C l)*Y t)*op l t Y = (1+C (C l)*C X)*Y t*(1+C (C l)*Y t))
    (hw : (1-C (C l)*Y t)*w = C (C l)*Y t) :
    op l t S = 2*w*S t := by
  let : NoZeroDivisors Series := nozero ℂ
  let : NoZeroDivisors Bivariate := nozero Series
  have hh : (fun x => C X * (1+X) * S x) =ᶠ[𝓝 t] (fun x => C X + Y x) := by
    filter_upwards [hf] with x hx
    rw [mul_assoc,hx]
  have he := op_congr (l:=l) hh
  rw [op_mul (Along.const _) hs,op_prefactor,op_add (Along.const _) hy,op_X] at he
  simp only [map_mul,map_sub,map_one] at he
  refine solve (C X) (1+X) (C (C l)) (Y t) (S t) w (op l t Y) (op l t S)
    ?_ ?_ ?_ hh.self_of_nhds he hd hw
  · exact fun h => X_ne_zero (R:=ℂ) (by simpa using congrArg constantCoeff h)
  · intro h
    simpa using congrArg constantCoeff h
  · intro h
    simpa [hz] using congrArg constantCoeff h

private theorem evolve_log {w : Bivariate} (hs : Along S t)
    (h₀ : ∀ x, coeff 0 (S x) = 1) (h : ∀ x, outer (S x) = T x * S x)
    (he : op l t S = w * S t) : op l t T = outer w := by
  let : NoZeroDivisors Series := nozero ℂ
  let : NoZeroDivisors Bivariate := nozero Series
  have hn : S t ≠ 0 := by intro h; have := h₀ t; simp [h] at this
  have ht := reg_log hs h₀ h
  have hd := op_congr (l:=l) (t:=t) (S:=fun x => outer (S x)) (T:=fun x => T x * S x)
    (Eventually.of_forall h)
  rw [op_outer hs,op_mul ht hs,he,euler_outer,h] at hd
  apply mul_right_cancel₀ hn
  linear_combination -hd

/-- H(v) = -f⁻¹(-v), evaluated separately at each time. -/
def reflectedInverse (f : ℝ → Series) (t : ℝ) := reflect (rev (f t))

/-- Assumptions at a single time in the logarithmic parametrization.
The two equations have been multiplied by their denominators. -/
structure Equations (f : ℝ → Series) (t : ℝ) (l : ℂ) : Prop where
  normalized : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1
  regular : Regular f t
  direct : evolve l t f = (1+C l*X)*f t
  inverse : (1-C l*reflectedInverse f t) *
      (velocity (reflectedInverse f) t + euler (reflectedInverse f t)) =
    reflectedInverse f t * (1+C l*reflectedInverse f t)

private theorem regular_rev (hf : Regular f t)
    (h : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1) :
    Regular (fun x => rev (f x)) t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have ha : DifferentiableAt ℝ (fun x =>
          ∑ i ∈ range n, coeff i (rev (f x)) * coeff n (f x ^ i)) t := by
        exact DifferentiableAt.fun_sum fun i hi =>
          (ih i (mem_range.mp hi)).mul (hf.pow i n)
      apply ((differentiableAt_const (coeff n (X:Series))).sub ha).congr_of_eventuallyEq
      filter_upwards [h] with x hx
      exact (rev_coeff hx.1 hx.2 n).symm

private theorem Equations.regular_inverse (h : Equations f t l) :
    Regular (reflectedInverse f) t := by
  have hr := regular_rev h.regular h.normalized
  intro n
  simp only [reflectedInverse,coeff_reflect]
  exact ((differentiableAt_const _).mul (hr n)).neg

private def first (f : ℝ → Series) (t : ℝ) := restore (row (f t) (rev (f t)))

private def numerators (f : ℝ → Series) (t : ℝ) :=
  restore (factors (row (f t) (rev (f t))))

private theorem first_zero (f : ℝ → Series) (x : ℝ) : coeff 0 (first f x) = 1 := by
  rw [first,coeff_restore]
  simp [row]

private theorem log_first (f : ℝ → Series) (x : ℝ) :
    outer (first f x) = numerators f x * first f x :=
  logarithmic _ (by simp [row])

private theorem Equations.evolution (h : Equations f t l) :
    Along (numerators f) t ∧ op l t (numerators f) =
      outer (2*powers l (f t) (reflectedInverse f t)) := by
  let Y (x : ℝ) := argument (f x) (reflectedInverse f x)
  have hy : Along Y t := by
    intro p
    simp only [Y,coeff_argument]
    exact (reg_C h.regular_inverse p).mul (h.regular.pow p)
  have hf : ∀ᶠ x in 𝓝 t, C X * ((1+X) * first f x) = C X + Y x := by
    filter_upwards [h.normalized] with x hx
    exact first_column hx.1 hx.2
  have hs := reg_first hy hf (first_zero f)
  have hz : constantCoeff (reflectedInverse f t) = 0 := by
    rw [reflectedInverse,← coeff_zero_eq_constantCoeff_apply,coeff_reflect,
      coeff_zero_eq_constantCoeff_apply,rev_const]
    simp
  have hY : constantCoeff (Y t) = 0 := by
    unfold Y
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_argument,
      coeff_zero_eq_constantCoeff_apply,hz,map_zero,zero_mul]
  have hd := op_y h.regular h.regular_inverse h.direct h.inverse
  have he := evolve_first hs hy hY hf hd (powers_eq l _ _ hz)
  exact ⟨reg_log hs (first_zero f) (log_first f),
    evolve_log hs (first_zero f) (log_first f) he⟩

/-- The series Nₚ of (2), restoring degree p and dividing by the central
binomial coefficient after logarithmic differentiation in u. -/
def normalizedFactor (f : ℝ → Series) (p : ℕ) (x : ℝ) :=
  C ((p.centralBinom:ℂ)⁻¹) * (X^p * factors (row (f x) (rev (f x))) p)

/-- Equation (4), multiplied by 1+λz. The only time-dependent inputs are
the normalized direct series and the two equations in logarithmic time. -/
theorem source_evolution (h : Equations f t l) (p : ℕ) :
    evolve l t (normalizedFactor f p) =
      C ((p:ℂ) * sourceCoeff l (reflectedInverse f t) p) * f t ^ p := by
  obtain ⟨ha,he⟩ := h.evolution
  have hreg := ha p
  simp only [numerators,coeff_restore] at hreg
  have hp := congrArg (coeff p) he
  rw [source_coefficient] at hp
  simp only [op,coeff_mk,numerators,coeff_restore] at hp
  unfold normalizedFactor
  rw [evolve_mul (Regular.const _) hreg,evolve_C,zero_mul,zero_add,hp,← mul_assoc,← map_mul]
  have hn : (p.centralBinom:ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos p).ne'
  congr 2
  field_simp

private theorem truncated_evolution (hf : Regular f t) (hg : Regular g t)
    (hd : evolve l t f = (1+C l*X)*f t) (n : ℕ) :
    evolve l t (fun x => initial (f x) (g x) n) =
      (1+C l*X)*initial (f t) (velocity g t + euler (g t)) n := by
  simp only [initial]
  rw [evsum _ (fun i => fun x => C (coeff i (g x)) * f x ^ i)
    (fun i _ => (reg_C hg i).mul (hf.pow i)),mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have he := congrArg (coeff i) (op_arg hf hg hd)
  simpa only [op,coeff_mk,coeff_argument,coeff_C_mul] using he

private theorem low_mul {a b : Series} {n : ℕ}
    (h : ∀ j ≤ n, coeff j a = coeff j b) (c : Series) :
    coeff n (c*a) = coeff n (c*b) := by
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  rw [h ij.2 (by omega)]

theorem evolve_low {n : ℕ}
    (h : ∀ j ≤ n, ∀ᶠ x in 𝓝 t, coeff j (f x) = coeff j (g x)) :
    coeff n (evolve l t f) = coeff n (evolve l t g) := by
  rw [evolve,evolve,map_add,map_add]
  congr 1
  · refine low_mul (fun j hj => ?_) _
    rw [velocity,velocity,coeff_mk,coeff_mk]
    exact Filter.EventuallyEq.deriv_eq (h j hj)
  · refine low_mul (fun j hj => ?_) _
    rw [euler,euler,coeff_mk,coeff_mk,(h j hj).self_of_nhds]

private theorem evolution_subst (hf : Regular f t) (hg : Regular g t)
    (hd : evolve l t f = (1+C l*X)*f t)
    (h : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ (g x).subst (f x) = X) :
    (1+C l*X) * (velocity g t + euler (g t)).subst (f t) = (1-C l*X)*X := by
  ext n
  let q (x : ℝ) := initial (f x) (g x) n
  have he : ∀ j ≤ n, ∀ᶠ x in 𝓝 t, coeff j (q x) = coeff j (X:Series) := by
    intro j hj
    filter_upwards [h] with x hx
    unfold q
    rw [initial_low hx.1 hj,initial_subst hx.1,hx.2]
  have hv := evolve_low (l:=l) (g:=fun _ => X) (f:=q) he
  unfold q at hv
  rw [evolve_X,truncated_evolution hf hg hd] at hv
  refine Eq.trans (low_mul (fun j hj => ?_) _) hv
  rw [initial_low h.self_of_nhds.1 hj,initial_subst h.self_of_nhds.1]

private theorem inverse_equation {F G V : Series} (hg : constantCoeff G = 0)
    (hf : constantCoeff F = 0) (he : F.subst G = X)
    (h : (1+C l*X)*V.subst F = (1-C l*X)*X) :
    (1+C l*G)*V = (1-C l*G)*G := by
  have hs := HasSubst.of_constantCoeff_zero' hg
  have h₁ : (1:Series).subst G = 1 := by rw [← coe_substAlgHom hs,map_one]
  have hc : (C l).subst G = C l := subst_C _
  have hh := congrArg (PowerSeries.subst G) h
  simp only [subst_mul hs,subst_add hs,subst_sub hs,subst_X hs,h₁,hc] at hh
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf) hs,he,X_subst] at hh
  exact hh

private theorem velocity_reflect (hg : Regular g t) :
    velocity (fun x => reflect (g x)) t = reflect (velocity g t) := by
  ext j
  rw [velocity,coeff_mk,coeff_reflect]
  simp only [coeff_reflect]
  exact ((hg.has j).const_mul ((-1:ℂ)^j)).neg.deriv

private theorem euler_reflect (G : Series) : euler (reflect G) = reflect (euler G) := by
  ext j
  rw [euler,coeff_mk,coeff_reflect,coeff_reflect,euler,coeff_mk]
  ring

private theorem flip {a b c : Series} (h : (1+C l*a)*(b+c) = (1-C l*a)*a) :
    (1-C l*reflect a)*(reflect b+reflect c) = reflect a*(1+C l*reflect a) := by
  have hc : rescale (-1) (C l) = C l := by
    ext i
    rw [coeff_rescale,coeff_C]
    split <;> simp_all
  have he := congrArg (rescale (-1)) h
  simp only [map_mul,map_sub,map_add,map_one,hc] at he
  unfold reflect
  linear_combination -he

/-- The direct equation alone determines the evolution of the reflected
inverse. The inverse identity is differentiated only through finite degree. -/
theorem Equations.of_direct (hf : Regular f t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hd : evolve l t f = (1+C l*X)*f t) : Equations f t l := by
  refine ⟨hn,hf,hd,?_⟩
  have hg := regular_rev hf hn
  have ht := evolution_subst hf hg hd (by
    filter_upwards [hn] with y hy
    exact ⟨hy.1,rev_left hy.1 hy.2⟩)
  obtain ⟨hz,h₁⟩ := hn.self_of_nhds
  have he := inverse_equation (rev_const _) hz (rev_right hz h₁) ht
  unfold reflectedInverse
  rw [velocity_reflect hg,euler_reflect]
  exact flip he

/-- Pointwise form of (4) from (3) alone, for every coefficient index.
Here f is normalized in a neighborhood of t and differentiable coefficientwise
at t. No bound on the driving direction is needed for this identity. -/
theorem direct_source (hf : Regular f t)
    (hn : ∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1)
    (hd : evolve l t f = (1+C l*X)*f t) (p : ℕ) :
    Regular (normalizedFactor f p) t ∧
    evolve l t (normalizedFactor f p) =
      C ((p:ℂ) * sourceCoeff l (reflectedInverse f t) p) * f t ^ p := by
  have h := Equations.of_direct hf hn hd
  refine ⟨?_,source_evolution h p⟩
  have ha := h.evolution.1 p
  simp only [numerators,coeff_restore] at ha
  exact (Regular.const _).mul ha

end
end Grinshpan.Flow.Generating
