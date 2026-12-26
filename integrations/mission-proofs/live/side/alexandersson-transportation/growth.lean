import Mathlib
import Definitions.Def_Prove2MeAlexanderssonTransportation

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/Transportation*.lean (the 24-module closure of TransportationNonrealGrowth
and TransportationSeries), curated by OpenAI Codex and Cinna Davis. The question is Per
Alexandersson's real-rootedness conjecture for Ehrhart h*-polynomials of transportation polytopes;
the numerator formula is due to Xiaxia Guan and Xian'an Jin. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); for the platform's Lean v4.33.1 / Mathlib 0df444a,
`ite_eq_left/right` renamed to `if_pos/if_neg`, a space inserted in `≤m` and `<m`, and
`Fin.castAdd, Fin.castLE` added to two `norm_num` calls; new bridge namespace
`TransportationBridge` (table counts with Fin (m+1) columns equal the repository's `Table` counts;
coefficients of (1-X)^N; the platform's h*-polynomial equals the repository's `numerator` mapped
to ℂ); and the final theorem `solution`, which applies `TransportationEhrhart.eventual_nonreal_growth`.
-/

-- ===== from lean/Conjectures/TransportationLegendreODE.lean =====
section
/-! Rodrigues' polynomials and the Legendre differential equation. -/

namespace TransportationEhrhart

open Polynomial

noncomputable abbrev jet (n : ℕ) (p : ℝ[X]) := derivative^[n] p

theorem jet_succ (n : ℕ) (p : ℝ[X]) : jet (n+1) p=(jet n p).derivative :=
  Function.iterate_succ_apply' _ _ _

theorem jet_derivative (n : ℕ) (p : ℝ[X]) : jet n p.derivative=jet (n+1) p := rfl

theorem jet_mul_x (n : ℕ) (p : ℝ[X]) :
    jet (n+1) (X*p)=X*jet (n+1) p + ((n+1 : ℕ) : ℝ[X])*jet n p := by
  have h := iterate_derivative_mul_X (n := n+1) p
  simpa only [jet,Nat.add_one_sub_one,nsmul_eq_mul,mul_comm X] using h

theorem jet_sub (n : ℕ) (p q : ℝ[X]) : jet n (p-q)=jet n p-jet n q := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jet_succ,ih,map_sub,←jet_succ,←jet_succ]

theorem jet_mul_quadratic (n : ℕ) (p : ℝ[X]) :
    jet (n+2) ((X^2-1)*p)=(X^2-1)*jet (n+2) p+
      (2*(n+2 : ℕ) : ℝ[X])*X*jet (n+1) p+((n+2 : ℕ)*(n+1 : ℕ) : ℝ[X])*jet n p := by
  rw [show (X^2-1)*p=X*(X*p)-p by ring,jet_sub,jet_mul_x (n+1) (X*p),jet_mul_x (n+1) p,jet_mul_x n p]
  push_cast
  ring

noncomputable def rodriguesBase (n : ℕ) : ℝ[X] := (X^2-1)^n
noncomputable def legendre (n : ℕ) : ℝ[X] := C ((1/2 : ℝ)^n) * hasseDeriv n (rodriguesBase n)

theorem base_derivative (n : ℕ) :
    (X^2-1)*(rodriguesBase n).derivative=(2*n : ℝ[X])*(X*rodriguesBase n) := by
  cases n with
  | zero => simp [rodriguesBase]
  | succ n =>
    change (X^2-1)*derivative ((X^2-1)^(n+1))=_
    rw [derivative_pow,Nat.add_one_sub_one,map_sub,derivative_X_sq,derivative_one,sub_zero,C_ofNat,C_eq_natCast]
    simp only [rodriguesBase,pow_succ,Nat.cast_succ]
    ring

theorem jet_legendre_ode (n : ℕ) :
    let p:=jet n (rodriguesBase n)
    (X^2-1)*p.derivative.derivative+2*X*p.derivative=(n*(n+1) : ℝ[X])*p := by
  cases n with
  | zero => simp [jet,rodriguesBase]
  | succ n =>
    let g := rodriguesBase (n+1)
    have raw := congrArg (jet (n+2)) (base_derivative (n+1))
    change jet (n+2) ((X^2-1)*g.derivative)=jet (n+2) ((2*(n+1 : ℕ) : ℝ[X])*(X*g)) at raw
    rw [jet_mul_quadratic] at raw
    have scale : (2*(n+1 : ℕ) : ℝ[X])=((2*(n+1) : ℕ) : ℝ[X]) := by push_cast; rfl
    rw [scale,show jet (n+2) (((2*(n+1) : ℕ) : ℝ[X])*(X*g))=
      ((2*(n+1) : ℕ) : ℝ[X])*jet (n+2) (X*g) from iterate_derivative_natCast_mul,
      jet_mul_x (n+1)] at raw
    simp only [jet_derivative,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at raw
    change (X^2-1)*(jet (n+1) g).derivative.derivative+2*X*(jet (n+1) g).derivative=
      (((n+1 : ℕ) : ℝ[X])*(((n+1 : ℕ) : ℝ[X])+1))*jet (n+1) g
    simp only [←jet_succ,Nat.cast_succ]
    linear_combination raw

theorem legendre_as_jet (n : ℕ) :
    legendre n=C (((1/2 : ℝ)^n)/(n.factorial : ℝ))*jet n (rodriguesBase n) := by
  have fact := congrFun (factorial_smul_hasseDeriv (R := ℝ) (k := n)) (rodriguesBase n)
  change n.factorial • hasseDeriv n (rodriguesBase n)=jet n (rodriguesBase n) at fact
  rw [legendre,←fact,nsmul_eq_mul]
  have nz : (n.factorial : ℝ)≠0 := by positivity
  rw [←C_eq_natCast,←mul_assoc,←map_mul,div_mul_cancel₀ _ nz]

theorem legendre_ode (n : ℕ) :
    (X^2-1)*(legendre n).derivative.derivative+2*X*(legendre n).derivative=
      (n*(n+1) : ℝ[X])*(legendre n) := by
  rw [legendre_as_jet]
  simp only [derivative_C_mul]
  have h := jet_legendre_ode n
  dsimp only at h
  linear_combination C (((1/2 : ℝ)^n)/(n.factorial : ℝ))*h

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationLaguerre.lean =====
section
/-! The Laguerre inequality for every split real polynomial, including at its
roots. The product identity avoids any division by a polynomial value. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def laguerre (p : ℝ[X]) (x : ℝ) : ℝ :=
  p.derivative.eval x ^ 2 - p.eval x * p.derivative.derivative.eval x

theorem laguerre_mul (p q : ℝ[X]) (x : ℝ) :
    laguerre (p*q) x = laguerre p x * q.eval x ^ 2 + p.eval x ^ 2 * laguerre q x := by
  simp only [laguerre, derivative_mul, map_add, eval_add, eval_mul]
  ring

theorem splits_laguerre_nonneg {p : ℝ[X]} (split : p.Splits) (x : ℝ) : 0 ≤ laguerre p x := by
  have mul_nonneg' {f g : ℝ[X]} (hf : 0 ≤ laguerre f x) (hg : 0 ≤ laguerre g x) :
      0 ≤ laguerre (f*g) x := by
    rw [laguerre_mul]
    exact add_nonneg (mul_nonneg hf (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hg)
  have product (s : Multiset ℝ) : 0 ≤ laguerre (s.map (fun a => X-C a)).prod x := by
    induction s using Multiset.induction_on with
    | empty => simp [laguerre]
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact mul_nonneg' (by simp [laguerre]) ih
  obtain ⟨s,fac⟩ := splits_iff_exists_multiset.mp split
  exact fac ▸ mul_nonneg' (f := C p.leadingCoeff) (by simp [laguerre]) (product s)

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationPolynomial.lean =====
section
/-! The closed binomial numerator and the exact rational Laguerre certificate
for the full-support member with margins (1,1,12) and (2,1,...,1). -/

namespace TransportationEhrhart

open Polynomial

noncomputable def numerator (m : ℕ) : ℝ[X] :=
  (∑ j ∈ Finset.range (m+1), C ((m.choose j : ℝ)^2) * X^j) - C (m : ℝ) * X

theorem numerator_twelve : numerator 12 =
  1 + C 132 * X + C 4356 * X^2 + C 48400 * X^3 + C 245025 * X^4 + C 627264 * X^5 + C 853776 * X^6 + C 627264 * X^7 + C 245025 * X^8 + C 48400 * X^9 + C 4356 * X^10 + C 144 * X^11 + X^12 := by
  norm_num [numerator, Finset.sum_range_succ, Nat.choose, C_ofNat]
  ring

theorem certificate_values :
    5^12 * (numerator 12).eval (-1/5) = 41780056 ∧
    5^11 * (numerator 12).derivative.eval (-1/5) = -357481092 ∧
    5^10 * (numerator 12).derivative.derivative.eval (-1/5) = 12374409432 := by
  norm_num [numerator_twelve, map_add, derivative_C_mul_X_pow, derivative_C_mul_X,
    derivative_X_pow, derivative_C_mul, eval_add, eval_mul, eval_pow]

theorem certificate_negative :
    5^22 * laguerre (numerator 12) (-1/5) = -389210787898375728 := by
  obtain ⟨h,d,dd⟩ := certificate_values
  unfold laguerre
  norm_num at h d dd ⊢
  rw [show (numerator 12).eval (-(1/5)) = 41780056/244140625 by linarith,
      show (numerator 12).derivative.eval (-(1/5)) = -357481092/48828125 by linarith,
      show (numerator 12).derivative.derivative.eval (-(1/5)) = 12374409432/9765625 by linarith]
  norm_num

theorem twelve_not_real_rooted : ¬(numerator 12).Splits := by
  intro h
  have pos := splits_laguerre_nonneg h (-1/5)
  have neg := certificate_negative
  have : 0 ≤ (5:ℝ)^22 * laguerre (numerator 12) (-1/5) := mul_nonneg (by positivity) pos
  linarith only [this,neg]

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationLegendreExpansion.lean =====
section
/-! The Möbius substitution relating the binomial numerator to Rodrigues' polynomials. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def binomialSquare (m : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (m+1), C ((m.choose j : ℝ)^2) * X^j

theorem numerator_linear (m : ℕ) : numerator m=binomialSquare m-C (m : ℝ)*X := rfl

theorem taylor_rodrigues (m : ℕ) (x : ℝ) :
    taylor x (rodriguesBase m)=(X+C (x+1))^m*(X+C (x-1))^m := by
  rw [rodriguesBase,show (X^2-1 : ℝ[X])=(X+1)*(X-1) by ring,mul_pow,taylor_mul,taylor_pow,taylor_pow]
  simp only [map_add,map_sub,taylor_X,taylor_one,C_1]
  ring

theorem legendre_expansion (m : ℕ) (x : ℝ) :
    (legendre m).eval x=(1/2 : ℝ)^m*
      ∑ j ∈ Finset.range (m+1), (m.choose j : ℝ)^2*(x-1)^j*(x+1)^(m-j) := by
  rw [legendre,eval_mul,eval_C,←taylor_coeff,taylor_rodrigues,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤ m := by simpa using Finset.mem_range.mp hj
  simp only [coeff_X_add_C_pow,Nat.sub_sub_self le,Nat.choose_symm le]
  ring

noncomputable def legendreCoordinate (z : ℝ) := (1-z)/(1+z)

theorem binomialSquare_transform (m : ℕ) {z : ℝ} (hz : 0≤z) :
    (binomialSquare m).eval (-z)=(1+z)^m*(legendre m).eval (legendreCoordinate z) := by
  have nz : 1+z≠0 := by positivity
  let a := (1+z)*(1/2)
  have hm : a*(legendreCoordinate z-1) = -z := by
    dsimp [a,legendreCoordinate]
    field_simp
    ring
  have hp : a*(legendreCoordinate z+1) = 1 := by
    dsimp [a,legendreCoordinate]
    field_simp
    ring
  rw [legendre_expansion,←mul_assoc,←mul_pow,Finset.mul_sum]
  simp only [binomialSquare,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  apply Finset.sum_congr rfl
  intro j hj
  have le : j≤ m := by simpa using Finset.mem_range.mp hj
  change (m.choose j : ℝ)^2*(-z)^j=a^m*((m.choose j : ℝ)^2*
    (legendreCoordinate z-1)^j*(legendreCoordinate z+1)^(m-j))
  calc
    _ = (m.choose j : ℝ)^2*(a*(legendreCoordinate z-1))^j*
        (a*(legendreCoordinate z+1))^(m-j) := by rw [hm,hp,one_pow,mul_one]
    _ = _ := by
      rw [mul_pow a (legendreCoordinate z-1),mul_pow a (legendreCoordinate z+1),
        show a^m=a^j*a^(m-j) by rw [←pow_add,Nat.add_sub_of_le le]]
      ring

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationLegendreEnergy.lean =====
section
/-! A decreasing energy for the Legendre equation on the positive half of its interval. -/

namespace TransportationEhrhart

open Polynomial Set

noncomputable def legendreGap (x : ℝ) := 1-x^2
noncomputable def legendreMass (n : ℕ) := (n : ℝ)*(n+1)
noncomputable def legendreWeight (n : ℕ) := 4*legendreMass n+1
noncomputable def legendreDen (n : ℕ) (x : ℝ) := legendreWeight n*legendreGap x+1
noncomputable def legendreMomentum (n : ℕ) (x : ℝ) :=
  2*legendreGap x*(legendre n).derivative.eval x-x*(legendre n).eval x
noncomputable def legendreEnergy (n : ℕ) (x : ℝ) :=
  Real.sqrt (legendreGap x)*((legendre n).eval x^2+legendreMomentum n x^2/legendreDen n x)

theorem legendre_ode_eval (n : ℕ) (x : ℝ) :
    legendreGap x*(legendre n).derivative.derivative.eval x=
      2*x*(legendre n).derivative.eval x-legendreMass n*(legendre n).eval x := by
  have h := congrArg (eval x) (legendre_ode n)
  simp only [eval_add,eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_ofNat,eval_natCast] at h
  unfold legendreGap legendreMass
  linear_combination -h

theorem legendre_gap_deriv (x : ℝ) : HasDerivAt legendreGap (-2*x) x := by
  apply ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)).congr_deriv
  simp

theorem legendre_den_pos (n : ℕ) {x : ℝ} (h : 0≤legendreGap x) : 0<legendreDen n x := by
  unfold legendreDen legendreWeight legendreMass
  positivity

theorem legendre_den_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (legendreDen n) (-2*legendreWeight n*x) x := by
  apply (((legendre_gap_deriv x).const_mul (legendreWeight n)).add_const 1).congr_deriv
  ring

theorem legendre_momentum_deriv (n : ℕ) (x : ℝ) : HasDerivAt (legendreMomentum n)
    (-x*(legendre n).derivative.eval x-(2*legendreMass n+1)*(legendre n).eval x) x := by
  let p := legendre n
  have h := (((legendre_gap_deriv x).const_mul 2).mul (p.derivative.hasDerivAt x)).sub
    ((hasDerivAt_id x).mul (p.hasDerivAt x))
  apply h.congr_deriv
  dsimp [p]
  linear_combination 2*legendre_ode_eval n x

theorem legendre_energy_identity {x c y d r : ℝ} (hr : r^2=1-x^2) (nr : r≠0) :
    let s:=1-x^2
    let a:=4*c+1
    let w:=2*s*d-x*y
    let q:=a*s+1
    q≠0 → (-x/r)*(y^2+w^2/q)+r*(2*y*d+((2*w*(-x*d-(2*c+1)*y))*q-w^2*(-2*a*x))/q^2)=
      -2*x*w^2/(r*q^2) := by
  intro s a w q nq
  calc
    _ = ((-x)*(y^2*q^2+w^2*q)+r^2*(2*y*d*q^2+2*w*(-x*d-(2*c+1)*y)*q-w^2*(-2*a*x)))/
        (r*q^2) := by field_simp; ring
    _ = _ := by
      congr 1
      rw [hr]
      dsimp [s,a,w,q]
      ring

theorem legendre_energy_deriv (n : ℕ) {x : ℝ} (h : 0<legendreGap x) :
    HasDerivAt (legendreEnergy n)
      (-2*x*legendreMomentum n x^2/(Real.sqrt (legendreGap x)*legendreDen n x^2)) x := by
  let p:=legendre n
  let r:=Real.sqrt (legendreGap x)
  have hr : r^2=1-x^2 := Real.sq_sqrt h.le
  have nr : r≠0 := (Real.sqrt_pos.2 h).ne'
  have nq := (legendre_den_pos n h.le).ne'
  have root : HasDerivAt (fun z => Real.sqrt (legendreGap z)) (-x/r) x := by
    apply ((legendre_gap_deriv x).sqrt h.ne').congr_deriv
    change -2*x/(2*r) = -x/r
    field_simp
  have full := root.mul (((p.hasDerivAt x).pow 2).add
    (((legendre_momentum_deriv n x).pow 2).div (legendre_den_deriv n x) nq))
  apply full.congr_deriv
  simpa only [p,r,Pi.add_apply,Pi.div_apply,Pi.pow_apply,legendreMomentum,legendreDen,
    legendreWeight,legendreGap,Nat.cast_ofNat,Nat.reduceSub,pow_one] using
    legendre_energy_identity (c := legendreMass n) (y := (legendre n).eval x)
      (d := (legendre n).derivative.eval x) hr nr nq

theorem legendre_energy_le_center (n : ℕ) {x : ℝ} (hx : 0≤x) (h1 : x<1) :
    legendreEnergy n x≤legendreEnergy n 0 := by
  have hgap (z : ℝ) (hz : z∈Icc 0 x) : 0<legendreGap z := by
    have hz1:=hz.2.trans_lt h1
    unfold legendreGap
    nlinarith [mul_pos (sub_pos.mpr hz1) (by linarith [hz.1] : 0<1+z)]
  have cont : ContinuousOn (legendreEnergy n) (Icc 0 x) := fun z hz =>
    (legendre_energy_deriv n (hgap z hz)).continuousAt.continuousWithinAt
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x) cont _ _ (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  · exact fun z hz => (legendre_energy_deriv n (hgap z (interior_subset hz))).differentiableAt.differentiableWithinAt
  · intro z hz
    have hz0:= (interior_subset hz : z∈Icc 0 x)
    rw [(legendre_energy_deriv n (hgap z hz0)).deriv]
    have hz' := hz0.1
    apply div_nonpos_of_nonpos_of_nonneg
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    · positivity

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationLogWindow.lean =====
section
/-! Exact coordinates and inequalities for the logarithmic interval. -/

namespace TransportationEhrhart

open Set Polynomial

noncomputable def windowScale (n : ℕ) : ℝ := Real.log n/(32*n)

theorem window_scale (n : ℕ) (hn : 0<(n : ℝ)) (hl : 32≤Real.log n) :
    0<windowScale n ∧ windowScale n≤1/32 ∧ 1≤(n : ℝ)*windowScale n := by
  unfold windowScale
  have pos : 0<32*(n : ℝ) := by positivity
  refine ⟨div_pos (by linarith) pos, (div_le_iff₀ pos).2 ?_,?_⟩
  · linarith [Real.log_le_self hn.le]
  · field_simp
    linarith

theorem coordinate_nonneg {z : ℝ} (hz : 0≤z) (h1 : z≤1) : 0≤legendreCoordinate z :=
  div_nonneg (sub_nonneg.mpr h1) (by linarith)

theorem coordinate_lt_one {z : ℝ} (hz : 0<z) : legendreCoordinate z<1 := by
  unfold legendreCoordinate
  apply (div_lt_iff₀ (by linarith)).2
  linarith

theorem coordinate_antitone {a b : ℝ} (a0 : 0≤a) (ab : a≤b) :
    legendreCoordinate b≤legendreCoordinate a := by
  unfold legendreCoordinate
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  nlinarith

theorem coordinate_involutive {z : ℝ} (hz : 0≤z) : legendreCoordinate (legendreCoordinate z)=z := by
  unfold legendreCoordinate
  have den : 1+z≠0 := by positivity
  have num : 1+(1-z)/(1+z)≠0 := by
    intro eq
    field_simp at eq
    linarith
  field_simp
  ring

theorem coordinate_gap {z : ℝ} (hz : 0≤z) :
    legendreGap (legendreCoordinate z)=4*z/(1+z)^2 := by
  unfold legendreGap legendreCoordinate
  have den : 1+z≠0 := by positivity
  field_simp
  ring

theorem coordinate_gap_bounds {z : ℝ} (hz : 0≤z) (h1 : z≤1) :
    z≤legendreGap (legendreCoordinate z) ∧ legendreGap (legendreCoordinate z)≤4*z := by
  rw [coordinate_gap hz]
  have d : 0<(1+z)^2 := by positivity
  have dlow : 1≤(1+z)^2 := by nlinarith [sq_nonneg z]
  have dhigh : (1+z)^2≤4 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by linarith : 0≤3+z)]
  constructor
  · apply (le_div_iff₀ d).2
    nlinarith only [mul_le_mul_of_nonneg_left dhigh hz]
  · apply (div_le_iff₀ d).2
    nlinarith only [mul_le_mul_of_nonneg_left dlow hz]

theorem coordinate_window_width {t : ℝ} (ht : 0≤t) (small : 2*t≤1) :
    t/2≤legendreCoordinate t-legendreCoordinate (2*t) := by
  have den : 0<(1+t)*(1+2*t) := by positivity
  have cap : (1+t)*(1+2*t)≤4 := by
    calc
      (1+t)*(1+2*t) ≤ (2 : ℝ)*2 := mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      _ = _ := by norm_num
  have eq : legendreCoordinate t-legendreCoordinate (2*t)=2*t/((1+t)*(1+2*t)) := by
    unfold legendreCoordinate
    field_simp
    ring
  rw [eq,le_div_iff₀ den]
  nlinarith only [mul_le_mul_of_nonneg_left cap ht]

theorem coordinate_window_inverse {t x : ℝ} (ht : 0<t) (small : 2*t≤1)
    (hx : x∈Icc (legendreCoordinate (2*t)) (legendreCoordinate t)) :
    0≤x ∧ x<1 ∧ legendreCoordinate x∈Icc t (2*t) := by
  have h0 := (coordinate_nonneg (by linarith : 0≤2*t) small).trans hx.1
  have hl := coordinate_antitone h0 hx.2
  have hu := coordinate_antitone (coordinate_nonneg (by linarith : 0≤2*t) small) hx.1
  rw [coordinate_involutive ht.le] at hl
  rw [coordinate_involutive (by linarith : 0≤2*t)] at hu
  exact ⟨h0,hx.2.trans_lt (coordinate_lt_one ht),hl,hu⟩

theorem binomialSquare_coeff (n j : ℕ) (hj : j≤n) :
    (binomialSquare n).coeff j=(n.choose j : ℝ)^2 := by
  classical
  simp only [binomialSquare,finsetSum_coeff,coeff_C_mul_X_pow]
  simp [Finset.mem_range.mpr (Nat.lt_succ_of_le hj)]

theorem binomialSquare_ne_zero (n : ℕ) : binomialSquare n≠0 := by
  intro h
  simpa [h] using binomialSquare_coeff n 0 (Nat.zero_le n)

theorem numerator_degree_lower (n : ℕ) (hn : 2≤n) : 2≤(numerator n).natDegree := by
  apply hn.trans
  apply Polynomial.le_natDegree_of_ne_zero
  rw [numerator_linear,Polynomial.coeff_sub,binomialSquare_coeff n n le_rfl,Polynomial.coeff_C_mul_X]
  simp [show n≠1 by omega]

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationLegendreCenter.lean =====
section
/-! The two parity cases at the center of Rodrigues' polynomials and an elementary
bound for their normalized central binomial coefficients. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def centralAmplitude (k : ℕ) : ℝ := (1/4 : ℝ)^k*(k.centralBinom : ℝ)

theorem rodrigues_expand (n : ℕ) :
    rodriguesBase n=expand ℝ 2 ((X+C (-1 : ℝ))^n) := by
  simp [rodriguesBase,sub_eq_add_neg]

theorem rodrigues_even_coeff (n j : ℕ) :
    (rodriguesBase n).coeff (2*j)=(-1 : ℝ)^(n-j)*(n.choose j : ℝ) := by
  rw [rodrigues_expand,coeff_expand_mul' (by decide : 0<2),coeff_X_add_C_pow]

theorem rodrigues_odd_coeff (n j : ℕ) : (rodriguesBase n).coeff (2*j+1)=0 := by
  rw [rodrigues_expand,coeff_expand (by decide : 0<2),if_neg (by omega)]

theorem legendre_coeff (n j : ℕ) : (legendre n).coeff j=
    (1/2 : ℝ)^n*((j+n).choose n : ℝ)*(rodriguesBase n).coeff (j+n) := by
  simp only [legendre,coeff_C_mul,hasseDeriv_coeff,mul_assoc]

theorem even_center (k : ℕ) :
    (legendre (2*k)).eval 0=(-1 : ℝ)^k*centralAmplitude k ∧
      (legendre (2*k)).derivative.eval 0=0 := by
  simp only [←coeff_zero_eq_eval_zero,coeff_derivative,Nat.cast_one,mul_one,legendre_coeff,
    zero_add,Nat.choose_self,Nat.add_comm 1 (2*k),rodrigues_even_coeff,rodrigues_odd_coeff,
    mul_zero]
  simp only [centralAmplitude,Nat.centralBinom_eq_two_mul_choose,
    show 2*k-k=k by omega,pow_mul]
  norm_num
  ring

theorem odd_center (k : ℕ) :
    (legendre (2*k+1)).eval 0=0 ∧
      (legendre (2*k+1)).derivative.eval 0=(-1 : ℝ)^k*((2*k+1 : ℕ) : ℝ)*centralAmplitude k := by
  have sym := Nat.choose_symm (show k≤2*k+1 by omega)
  rw [show 2*k+1-k=k+1 by omega] at sym
  have mult := Nat.choose_mul_succ_eq (2*k) k
  rw [show 2*k+1-k=k+1 by omega] at mult
  have m : ((2*k+1).choose (k+1) : ℝ)*(k+1)=(2*k+1 : ℝ)*k.centralBinom := by
    rw [sym,Nat.centralBinom_eq_two_mul_choose,mul_comm (2*(k : ℝ)+1)]
    exact_mod_cast mult.symm
  simp only [←coeff_zero_eq_eval_zero,coeff_derivative,legendre_coeff,
    zero_add,rodrigues_odd_coeff,mul_zero,true_and]
  rw [show 1+(2*k+1)=(2*k+1)+1 by omega,Nat.choose_succ_self_right,
    show 2*k+1+1=2*(k+1) by omega,rodrigues_even_coeff,show 2*k+1-(k+1)=k by omega]
  simp only [centralAmplitude,pow_succ (1/2 : ℝ) (2*k),pow_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_ofNat]
  norm_num
  linear_combination (-1 : ℝ)^k*(1/4 : ℝ)^k*m

theorem central_step (k : ℕ) :
    (2*((k : ℝ)+1))*centralAmplitude (k+1)=(2*k+1)*centralAmplitude k := by
  have h : ((k : ℝ)+1)*((k+1).centralBinom : ℝ)=2*(2*k+1)*k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  simp only [centralAmplitude,pow_succ]
  linear_combination ((1/4 : ℝ)^k/2)*h

theorem central_square_bound (k : ℕ) : ((k : ℝ)+1)*(centralAmplitude k)^2≤1 := by
  induction k with
  | zero => norm_num [centralAmplitude]
  | succ k ih =>
    have pos : 0<2*((k : ℝ)+1) := by positivity
    have eq : centralAmplitude (k+1)=(2*k+1)*centralAmplitude k/(2*((k : ℝ)+1)) :=
      (eq_div_iff pos.ne').2 (by rw [mul_comm]; exact central_step k)
    have bound : ((k : ℝ)+2)*(2*k+1)^2≤((k : ℝ)+1)*(2*(k+1))^2 := by
      nlinarith [sq_nonneg (k : ℝ),Nat.cast_nonneg (α := ℝ) k]
    rw [Nat.cast_succ,eq]
    calc
      _ = (((k : ℝ)+2)*(2*k+1)^2)*(centralAmplitude k)^2/(2*(k+1))^2 := by field_simp; ring
      _ ≤ (((k : ℝ)+1)*(2*(k+1))^2)*(centralAmplitude k)^2/(2*(k+1))^2 := by gcongr
      _ = ((k : ℝ)+1)*(centralAmplitude k)^2 := by field_simp
      _ ≤ 1 := ih

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationLegendreBound.lean =====
section
/-! A uniform bound with endpoint dependence for the Legendre polynomials. -/

namespace TransportationEhrhart

theorem energy_zero (n : ℕ) : legendreEnergy n 0=(legendre n).eval 0^2+
    (2*(legendre n).derivative.eval 0)^2/(legendreWeight n+1) := by
  simp [legendreEnergy,legendreMomentum,legendreGap,legendreDen]

theorem energy_center_bound (n : ℕ) : legendreEnergy n 0≤2/((n : ℝ)+1) := by
  obtain ⟨k,h | h⟩ := Nat.even_or_odd' n
  · subst n
    obtain ⟨v,d⟩ := even_center k
    rw [energy_zero,v,d]
    have eq : ((-1 : ℝ)^k*centralAmplitude k)^2=(centralAmplitude k)^2 := by
      rcases neg_one_pow_eq_or ℝ k with s | s <;> simp [s]
    simp only [eq,mul_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,add_zero]
    apply (le_div_iff₀ (by positivity)).2
    push_cast
    nlinarith only [central_square_bound k,sq_nonneg (centralAmplitude k)]
  · subst n
    obtain ⟨v,d⟩ := odd_center k
    have eq : (2*((-1 : ℝ)^k*((2*k+1 : ℕ) : ℝ)*centralAmplitude k))^2=
        (2*(2*(k : ℝ)+1))^2*(centralAmplitude k)^2 := by
      rcases neg_one_pow_eq_or ℝ k with s | s <;> rw [s] <;> push_cast <;> ring
    rw [energy_zero,v,d,eq]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_add]
    have wn : 0<legendreWeight (2*k+1)+1 := by unfold legendreWeight legendreMass; positivity
    have co : (2*(2*(k : ℝ)+1))^2≤legendreWeight (2*k+1)+1 := by
      unfold legendreWeight legendreMass
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      _ ≤ (centralAmplitude k)^2 := (div_le_iff₀ wn).2 (by
        rw [mul_comm ((centralAmplitude k)^2)]
        exact mul_le_mul_of_nonneg_right co (sq_nonneg _))
      _ ≤ _ := by
        apply (le_div_iff₀ (by positivity)).2
        push_cast
        linarith [central_square_bound k]

theorem legendre_uniform_bound (n : ℕ) {x : ℝ} (hx : 0≤x) (h1 : x<1) :
    Real.sqrt (legendreGap x)*(legendre n).eval x^2≤2/((n : ℝ)+1) := by
  have s : 0≤legendreGap x := by
    unfold legendreGap
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (by linarith : 0≤1+x)]
  have wt := legendre_den_pos n s
  calc
    _ ≤ legendreEnergy n x := by
      unfold legendreEnergy
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) wt.le)
    _ ≤ legendreEnergy n 0 := legendre_energy_le_center n hx h1
    _ ≤ _ := energy_center_bound n

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationWindowSuppression.lean =====
section
/-! The linear perturbation clears the entire logarithmic interval. -/

namespace TransportationEhrhart

open Polynomial Set

theorem window_power_bound (n : ℕ) {z : ℝ} (hn : 0<(n : ℝ))
    (hz : 0≤z) (upper : z≤2*windowScale n) :
    ((1+z)^n)^8≤(n : ℝ) := by
  have scale : 32*(n : ℝ)*windowScale n=Real.log n := by
    unfold windowScale
    field_simp
  have hlog : 8*(n : ℝ)*z≤Real.log n := by
    have bound := mul_le_mul_of_nonneg_left upper (by positivity : 0≤(n : ℝ))
    nlinarith only [scale,bound,mul_nonneg hn.le hz]
  calc
    _ = (1+z)^(8*n) := by rw [←pow_mul,Nat.mul_comm]
    _ ≤ (Real.exp z)^(8*n) := pow_le_pow_left₀ (by linarith)
      (by simpa [add_comm] using Real.add_one_le_exp z) _
    _ = Real.exp (((8*n : ℕ) : ℝ)*z) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr (by push_cast; exact hlog)
    _ = _ := Real.exp_log hn

theorem window_binomial_small (n : ℕ) {z : ℝ} (hn : 16<(n : ℝ)) (hl : 32≤Real.log n)
    (hz : z∈Icc (windowScale n) (2*windowScale n)) :
    |(binomialSquare n).eval (-z)|<1 := by
  have hn0 : 0<(n : ℝ) := by linarith
  obtain ⟨t0,th,tm⟩ := window_scale n hn0 hl
  have z0 := t0.trans_le hz.1
  have z1 : z≤1 := by linarith [hz.2]
  let x:=legendreCoordinate z
  let s:=legendreGap x
  let r:=Real.sqrt s
  let y:=(legendre n).eval x
  let k:=(1+z)^n
  let A:=((n : ℝ)+1)^2*s
  have s0 : 0<s := z0.trans_le (coordinate_gap_bounds z0.le z1).1
  have hr : r^2=s := Real.sq_sqrt s0.le
  have kr : 0≤k := by dsimp [k]; positivity
  have q : (k^4)^2≤(n : ℝ) := by
    rw [←pow_mul]
    exact window_power_bound n hn0 z0.le hz.2
  have ksmall : 4*k^4<(n : ℝ) := by nlinarith only [q,hn,sq_nonneg (k^4-4)]
  have ns : 1≤(n : ℝ)*s := tm.trans (mul_le_mul_of_nonneg_left
    (hz.1.trans (coordinate_gap_bounds z0.le z1).1) hn0.le)
  have Ahi : (n : ℝ)≤A := by
    have step := mul_le_mul_of_nonneg_left ns hn0.le
    have scale := mul_le_mul_of_nonneg_right (show (n : ℝ)^2≤((n : ℝ)+1)^2 by nlinarith) s0.le
    dsimp [A]
    nlinarith only [step,scale]
  have kernel : r*y^2≤2/((n : ℝ)+1) :=
    legendre_uniform_bound n (coordinate_nonneg z0.le z1) (coordinate_lt_one z0)
  have basic : (r*y^2)*((n : ℝ)+1)≤2 := (le_div_iff₀ (by positivity)).1 kernel
  have square : A*y^4≤4 := by
    calc
      _ = ((r*y^2)*((n : ℝ)+1))^2 := by dsimp [A]; rw [←hr]; ring
      _ ≤ (2 : ℝ)^2 := pow_le_pow_left₀ (by dsimp [r]; positivity) basic _
      _ = _ := by norm_num
  rw [binomialSquare_transform n z0.le]
  change |k*y|<1
  by_contra! large
  have pow4 : 1≤(k*y)^4 := by
    have hpow := pow_le_pow_left₀ (by norm_num : 0≤(1 : ℝ)) large 4
    rwa [one_pow,←abs_pow,abs_of_nonneg (by positivity : 0≤(k*y)^4)] at hpow
  have cap : A≤4*k^4 := calc
    A ≤ A*(k*y)^4 := by simpa using mul_le_mul_of_nonneg_left pow4 (hn0.le.trans Ahi)
    _ = k^4*(A*y^4) := by ring
    _ ≤ k^4*4 := mul_le_mul_of_nonneg_left square (by positivity)
    _ = _ := by ring
  linarith

theorem numerator_positive_on_window (n : ℕ) {z : ℝ} (hn : 16<(n : ℝ)) (hl : 32≤Real.log n)
    (hz : z∈Icc (windowScale n) (2*windowScale n)) : 0<(numerator n).eval (-z) := by
  have h := (abs_lt.mp (window_binomial_small n hn hl hz)).1
  have scale := (window_scale n (by linarith) hl).2.2
  have lower := mul_le_mul_of_nonneg_left hz.1 (by positivity : 0≤(n : ℝ))
  rw [numerator_linear,eval_sub,eval_mul,eval_C,eval_X]
  linarith

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationSturmInterval.lean =====
section
/-! A one-interval Sturm comparison. A real solution of the oscillator
equation has a zero in every closed half-period of the slower sine wave. -/

namespace TransportationEhrhart

open Set

theorem oscillator_interval_zero {f d q : ℝ → ℝ} {a b ω : ℝ}
    (ab : a<b) (pos : 0<ω) (period : ω*(b-a)=Real.pi)
    (hf : ∀ x∈Icc a b,HasDerivAt f (d x) x)
    (hd : ∀ x∈Icc a b,HasDerivAt d (-q x*f x) x)
    (high : ∀ x∈Ioo a b,ω^2<q x) : ∃ x∈Icc a b,f x=0 := by
  by_contra! nz
  have ha := left_mem_Icc.mpr ab.le
  have hb := right_mem_Icc.mpr ab.le
  have cf : ContinuousOn f (Icc a b) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have same (x : ℝ) (hx : x∈Icc a b) : 0<f x*f a := by
    by_contra! h
    have cont : ContinuousOn (fun t => f t*f a) (Icc a x) :=
      (cf.mono (Icc_subset_Icc_right hx.2)).mul continuousOn_const
    obtain ⟨t,ht,zero⟩ := intermediate_value_Icc' hx.1 cont
      (show 0∈Icc (f x*f a) (f a*f a) from ⟨h,mul_self_nonneg _⟩)
    exact (mul_ne_zero (nz t ⟨ht.1,ht.2.trans hx.2⟩) (nz a ha)) zero
  let w (x : ℝ) := (d x*Real.sin (ω*(x-a))-ω*f x*Real.cos (ω*(x-a)))*f a
  have dw (x : ℝ) (hx : x∈Icc a b) :
      HasDerivAt w ((ω^2-q x)*(f x*f a)*Real.sin (ω*(x-a))) x := by
    have phase : HasDerivAt (fun t => ω*(t-a)) ω x := by
      simpa using (((hasDerivAt_id x).sub_const a).const_mul ω)
    have raw := (((hd x hx).mul phase.sin).sub (((hf x hx).const_mul ω).mul phase.cos)).mul_const (f a)
    apply raw.congr_deriv
    ring
  have strict : StrictAntiOn w (Icc a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc a b)
    · exact fun x hx => (dw x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(dw x ⟨hx.1.le,hx.2.le⟩).deriv]
      have hsin : 0<Real.sin (ω*(x-a)) := Real.sin_pos_of_pos_of_lt_pi
        (mul_pos pos (sub_pos.mpr hx.1)) (by rw [←period]; gcongr; exact hx.2)
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr (high x hx))
        (same x ⟨hx.1.le,hx.2.le⟩)) hsin
  have contradict := strict ha hb ab
  simp only [w,sub_self,mul_zero,Real.sin_zero,Real.cos_zero,mul_one,
    period,Real.sin_pi,Real.cos_pi,mul_neg,sub_neg_eq_add,zero_add,zero_sub,neg_mul] at contradict
  have l := mul_pos pos (same a ha)
  have r := mul_pos pos (same b hb)
  linarith only [contradict,l,r]

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationLegendreOscillator.lean =====
section
/-! Removal of the first-derivative term gives an oscillator with an explicit
potential. Sturm comparison then supplies a zero in each test interval. -/

namespace TransportationEhrhart

open Set

noncomputable def legendreOscillator (n : ℕ) (x : ℝ) :=
  Real.sqrt (legendreGap x)*(legendre n).eval x

noncomputable def oscillatorNumerator (n : ℕ) (x : ℝ) :=
  legendreGap x*(legendre n).derivative.eval x-x*(legendre n).eval x

noncomputable def oscillatorSlope (n : ℕ) (x : ℝ) :=
  oscillatorNumerator n x/Real.sqrt (legendreGap x)

noncomputable def legendrePotential (n : ℕ) (x : ℝ) :=
  legendreMass n/legendreGap x+1/legendreGap x^2

theorem sqrt_gap_deriv {x : ℝ} (h : 0<legendreGap x) :
    HasDerivAt (fun z => Real.sqrt (legendreGap z)) (-x/Real.sqrt (legendreGap x)) x := by
  apply ((legendre_gap_deriv x).sqrt h.ne').congr_deriv
  field_simp

theorem oscillator_deriv (n : ℕ) {x : ℝ} (h : 0<legendreGap x) :
    HasDerivAt (legendreOscillator n) (oscillatorSlope n x) x := by
  have nr := (Real.sqrt_pos.2 h).ne'
  apply ((sqrt_gap_deriv h).mul ((legendre n).hasDerivAt x)).congr_deriv
  unfold oscillatorSlope oscillatorNumerator
  rw [eq_div_iff nr]
  field_simp
  linear_combination (legendre n).derivative.eval x*(Real.sq_sqrt h.le)

theorem oscillator_numerator_deriv (n : ℕ) (x : ℝ) :
    HasDerivAt (oscillatorNumerator n)
      (-x*(legendre n).derivative.eval x-(legendreMass n+1)*(legendre n).eval x) x := by
  apply (((legendre_gap_deriv x).mul ((legendre n).derivative.hasDerivAt x)).sub
      ((hasDerivAt_id x).mul ((legendre n).hasDerivAt x))).congr_deriv
  dsimp
  linear_combination legendre_ode_eval n x

theorem oscillator_second_deriv (n : ℕ) {x : ℝ} (h : 0<legendreGap x) :
    HasDerivAt (oscillatorSlope n) (-legendrePotential n x*legendreOscillator n x) x := by
  let r:=Real.sqrt (legendreGap x)
  let s:=legendreGap x
  let c:=legendreMass n
  let y:=(legendre n).eval x
  let d:=(legendre n).derivative.eval x
  have nr : r≠0 := (Real.sqrt_pos.2 h).ne'
  have hr : r^2=s := Real.sq_sqrt h.le
  apply ((oscillator_numerator_deriv n x).div (sqrt_gap_deriv h) nr).congr_deriv
  change ((-x*d-(c+1)*y)*r-(s*d-x*y)*(-x/r))/r^2= -(c/s+1/s^2)*(r*y)
  calc
    _ = ((-x*d-(c+1)*y)*s+(s*d-x*y)*x)/(r*s) := by rw [←hr]; field_simp; ring
    _ = -(c*s+1)*y/(r*s) := by congr 1; dsimp [s,legendreGap]; ring
    _ = _ := by rw [←hr]; field_simp

theorem legendre_interval_zero (n : ℕ) {a b ω : ℝ}
    (ab : a<b) (pos : 0<ω) (period : ω*(b-a)=Real.pi)
    (gap : ∀ x∈Icc a b,0<legendreGap x)
    (high : ∀ x∈Ioo a b,ω^2<legendrePotential n x) :
    ∃ x∈Icc a b,(legendre n).eval x=0 := by
  obtain ⟨x,hx,h⟩ := oscillator_interval_zero ab pos period
    (fun x hx => oscillator_deriv n (gap x hx)) (fun x hx => oscillator_second_deriv n (gap x hx)) high
  exact ⟨x,hx,(mul_eq_zero.mp h).resolve_left (Real.sqrt_pos.2 (gap x hx)).ne'⟩

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationRolleWindow.lean =====
section
/-! A localized version of polynomial Rolle counting. Multiplicities at old
roots and the intervening derivative roots are counted separately. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def rootsIn (p : ℝ[X]) (s : Set ℝ) : Multiset ℝ := by
  classical exact p.roots.filter (·∈s)

theorem mem_rootsIn {p : ℝ[X]} {s : Set ℝ} {x : ℝ} : x∈rootsIn p s ↔ x∈p.roots ∧ x∈s := by
  classical exact Multiset.mem_filter

theorem count_rootsIn (p : ℝ[X]) (s : Set ℝ) (x : ℝ) (hx : x∈s) :
    (rootsIn p s).count x=p.rootMultiplicity x := by
  classical simp [rootsIn,hx,count_roots]

theorem counted_intervals {u v : Multiset ℝ}
    (old : ∀ x∈u,u.count x-1≤v.count x)
    (gaps : u.toFinset.card≤(v.toFinset \ u.toFinset).card+1) : u.card≤v.card+1 := by
  classical
  have addOne : u.card=(∑ x ∈ u.toFinset,(u.count x-1))+u.toFinset.card := by
    rw [←Multiset.toFinset_sum_count_eq u,Finset.card_eq_sum_ones,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hx)
    omega
  have each : (v.toFinset \ u.toFinset).card≤∑ x ∈ v.toFinset \ u.toFinset,v.count x := by
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_le_sum
    intro x hx
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1)
  have counted : (∑ x ∈ u.toFinset,v.count x)+(∑ x ∈ v.toFinset \ u.toFinset,v.count x)=v.card := by
    rw [←Finset.sum_union Finset.disjoint_sdiff,Multiset.sum_count_eq_card]
    intro x hx
    by_cases hu : x∈u.toFinset
    · exact Finset.mem_union_left _ hu
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Multiset.mem_toFinset.mpr hx,hu⟩)
  have older := Finset.sum_le_sum (s := u.toFinset) (f := fun x => u.count x-1) (g := fun x => v.count x)
    (fun x hx => old x (Multiset.mem_toFinset.mp hx))
  omega

theorem rolle_window (p : ℝ[X]) (s : Set ℝ) (connected : s.OrdConnected) :
    (rootsIn p s).card≤(rootsIn p.derivative s).card+1 := by
  classical
  by_cases zero : p.derivative=0
  · rw [eq_C_of_derivative_eq_zero zero]
    simp [rootsIn]
  have nz : p≠0 := by
    rintro rfl
    exact zero derivative_zero
  apply counted_intervals
  · intro x hx
    have ins := (mem_rootsIn.mp hx).2
    rw [count_rootsIn p s x ins,count_rootsIn p.derivative s x ins]
    exact rootMultiplicity_sub_one_le_derivative_rootMultiplicity _ _
  · apply Finset.card_le_sdiff_of_interleaved
    intro x hx y hy less _
    obtain ⟨rx,sx⟩ := mem_rootsIn.mp (Multiset.mem_toFinset.mp hx)
    obtain ⟨ry,sy⟩ := mem_rootsIn.mp (Multiset.mem_toFinset.mp hy)
    have eq : p.eval x=p.eval y := ((mem_roots nz).mp rx).trans ((mem_roots nz).mp ry).symm
    obtain ⟨z,hz,der⟩ := exists_deriv_eq_zero less p.continuousOn eq
    refine ⟨z,Multiset.mem_toFinset.mpr (mem_rootsIn.mpr ⟨?_,connected.out' sx sy ⟨hz.1.le,hz.2.le⟩⟩),hz⟩
    rw [mem_roots zero,IsRoot,←p.deriv]
    exact der

theorem rolle_window_twice (p : ℝ[X]) (s : Set ℝ) (connected : s.OrdConnected) :
    (rootsIn p s).card≤(rootsIn p.derivative.derivative s).card+2 := by
  have a := rolle_window p s connected
  have b := rolle_window p.derivative s connected
  omega

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationRootDeficit.lean =====
section
/-! If subtracting a linear term clears an interval containing many roots,
the perturbed polynomial loses almost as many real roots. Localized Rolle
counts on the two exterior rays handle all multiplicities and both tails. -/

namespace TransportationEhrhart

open Polynomial Set

theorem interval_partition (p : ℝ[X]) {a b : ℝ} (ab : a≤b) :
    (rootsIn p (Iio a)).card+(rootsIn p (Icc a b)).card+(rootsIn p (Ioi b)).card=p.roots.card := by
  classical
  have eq : rootsIn p (Iio a)+rootsIn p (Icc a b)+rootsIn p (Ioi b)=p.roots := by
    ext x
    simp only [rootsIn,Multiset.count_add,Multiset.count_filter,Set.mem_Iio,Set.mem_Icc,Set.mem_Ioi]
    rcases lt_or_ge x a with hx | hx
    · simp [hx,not_le_of_gt hx,not_lt_of_ge (hx.le.trans ab)]
    · rcases le_or_gt x b with hy | hy
      · simp [hx,hy,not_lt_of_ge hx,not_lt_of_ge hy]
      · simp [hx,hy,not_lt_of_ge hx,not_le_of_gt hy]
  simpa only [Multiset.card_add] using congrArg Multiset.card eq

theorem deficit_from_interval {p f : ℝ[X]} {a b : ℝ} (ab : a≤b)
    (same : p.derivative.derivative=f.derivative.derivative)
    (clear : ∀ x∈Icc a b,p.eval x≠0) (degree : 2≤p.natDegree) :
    p.roots.card+(rootsIn f (Icc a b)).card≤p.natDegree+4 := by
  classical
  have middle : rootsIn p (Icc a b)=0 := by
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    obtain ⟨root,inside⟩ := mem_rootsIn.mp hx
    exact clear x inside (isRoot_of_mem_roots root)
  have l := rolle_window_twice p (Iio a) inferInstance
  have r := rolle_window_twice p (Ioi b) inferInstance
  have ineq := rolle_window_twice f (Icc a b) inferInstance
  rw [←same] at ineq
  have outer := interval_partition p ab
  rw [middle,Multiset.card_zero,add_zero] at outer
  have total := interval_partition p.derivative.derivative ab
  have bound := p.derivative.derivative.card_roots'
  have d := natDegree_derivative_le p
  have dd := natDegree_derivative_le p.derivative
  omega

theorem deficit_linear {p f : ℝ[X]} {c : ℝ} {a b : ℝ} (ab : a≤b) (eq : p=f-C c*X)
    (clear : ∀ x∈Icc a b,p.eval x≠0) (degree : 2≤p.natDegree) :
    p.roots.card+(rootsIn f (Icc a b)).card≤p.natDegree+4 := by
  apply deficit_from_interval ab _ clear degree
  simp [eq]

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationWindowOscillation.lean =====
section
/-! Sturm intervals in Legendre coordinates yield distinct unperturbed
binomial roots in the logarithmic window. -/

namespace TransportationEhrhart

open Polynomial Set

noncomputable def windowFrequency (n : ℕ) := (n : ℝ)/(4*Real.sqrt (windowScale n))

theorem window_potential (n : ℕ) (hn : 0<(n : ℝ)) (hl : 32≤Real.log n) {x : ℝ}
    (hx : x∈Icc (legendreCoordinate (2*windowScale n)) (legendreCoordinate (windowScale n))) :
    0<legendreGap x ∧ windowFrequency n^2<legendrePotential n x := by
  obtain ⟨t0,th,_⟩ := window_scale n hn hl
  obtain ⟨x0,_,z⟩ := coordinate_window_inverse t0 (by linarith) hx
  have z0:=t0.trans_le z.1
  have bounds:=coordinate_gap_bounds z0.le (show legendreCoordinate x≤1 by linarith [z.2])
  rw [coordinate_involutive x0] at bounds
  have s0: 0<legendreGap x := z0.trans_le bounds.1
  have sup : legendreGap x≤8*windowScale n := by linarith [bounds.2,z.2]
  have eq : windowFrequency n^2=(n : ℝ)^2/(16*windowScale n) := by
    rw [windowFrequency,div_pow,mul_pow,Real.sq_sqrt t0.le]
    norm_num
  refine ⟨s0,?_⟩
  rw [eq,legendrePotential]
  apply lt_of_lt_of_le _ (le_add_of_nonneg_right (by positivity))
  apply (div_lt_div_iff₀ (by positivity) s0).2
  unfold legendreMass
  have up := mul_le_mul_of_nonneg_left sup (sq_nonneg (n : ℝ))
  have strict := mul_pos (sq_pos_of_pos hn) t0
  have extra := mul_pos hn t0
  nlinarith only [up,strict,extra]

theorem window_distinct_roots (n N : ℕ) (hn : 0<(n : ℝ)) (hl : 32≤Real.log n)
    (count : (N : ℝ)*4*Real.pi≤windowFrequency n*windowScale n) :
    N≤(rootsIn (binomialSquare n) (Icc (-(2*windowScale n)) (-windowScale n))).card := by
  classical
  obtain ⟨t0,th,_⟩ := window_scale n hn hl
  let t:=windowScale n
  let ω:=windowFrequency n
  let d:=Real.pi/ω
  let a:=legendreCoordinate (2*t)
  let b:=legendreCoordinate t
  have freq : 0<ω := div_pos hn (mul_pos (by norm_num) (Real.sqrt_pos.2 t0))
  have dpos : 0<d := div_pos Real.pi_pos freq
  have width : t/2≤b-a := coordinate_window_width t0.le (by dsimp [t]; linarith)
  have fit : 2*(N : ℝ)*d≤t/2 := by
    change 2*(N : ℝ)*(Real.pi/ω)≤t/2
    rw [←mul_div_assoc,div_le_iff₀ freq]
    dsimp [ω,t]
    nlinarith only [count]
  let lo (i : Fin N) := a+2*(i.val : ℝ)*d
  let hi (i : Fin N) := a+(2*(i.val : ℝ)+1)*d
  have sub (i : Fin N) : Icc (lo i) (hi i) ⊆ Icc a b := by
    have il : (i.val : ℝ)+1≤(N : ℝ) := by exact_mod_cast i.isLt
    apply Icc_subset_Icc
    · dsimp [lo]
      exact le_add_of_nonneg_right (by positivity)
    · dsimp [hi]
      have upper := mul_le_mul_of_nonneg_right il dpos.le
      nlinarith only [width,fit,upper,dpos]
  have each (i : Fin N) : ∃ x∈Icc (lo i) (hi i),(legendre n).eval x=0 := by
    apply legendre_interval_zero n (ω := ω)
    · dsimp [lo,hi]; linarith
    · exact freq
    · have period : ω*d=Real.pi := by dsimp [d]; field_simp
      dsimp [lo,hi]
      linear_combination period
    · exact fun x hx => (window_potential n hn hl (sub i hx)).1
    · exact fun x hx => (window_potential n hn hl (sub i ⟨hx.1.le,hx.2.le⟩)).2
  choose point inside root using each
  have strict : StrictMono point := by
    intro i j ij
    have sep : (i.val : ℝ)+1≤(j.val : ℝ) := by exact_mod_cast ij
    have scaled := mul_le_mul_of_nonneg_right sep dpos.le
    have l:=(inside i).2
    have r:=(inside j).1
    dsimp [lo,hi] at l r
    nlinarith only [l,r,scaled,dpos]
  have dom (i : Fin N) := coordinate_window_inverse t0 (by linarith) (sub i (inside i))
  let gr:=rootsIn (binomialSquare n) (Icc (-(2*t)) (-t))
  have mem (i : Fin N) : -legendreCoordinate (point i)∈gr := by
    have h:=(dom i).2.2
    apply mem_rootsIn.mpr
    refine ⟨(mem_roots (binomialSquare_ne_zero n)).2 ?_,neg_le_neg h.2,neg_le_neg h.1⟩
    change (binomialSquare n).eval (-legendreCoordinate (point i))=0
    rw [binomialSquare_transform n (t0.le.trans h.1),coordinate_involutive (dom i).1,root,mul_zero]
  let emb : Fin N → ↥gr.toFinset := fun i => ⟨_,Multiset.mem_toFinset.mpr (mem i)⟩
  have inj : Function.Injective emb := by
    intro i j h
    have eq : legendreCoordinate (point i)=legendreCoordinate (point j) := neg_injective (congrArg Subtype.val h)
    have forward := congrArg legendreCoordinate eq
    rw [coordinate_involutive (dom i).1,coordinate_involutive (dom j).1] at forward
    exact strict.injective forward
  exact (show N≤gr.toFinset.card by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective emb inj).trans gr.toFinset_card_le

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationRootCount.lean =====
section
/-! Two real-root counting lemmas for sign certificates. -/

namespace TransportationEhrhart

open Polynomial

theorem nonsplit_loses_two {p : ℝ[X]} (h : ¬p.Splits) : p.roots.card+2 ≤ p.natDegree := by
  classical
  have hp : p ≠ 0 := fun hp => h (hp ▸ Splits.zero)
  obtain ⟨q,fac⟩ := prod_multiset_X_sub_C_dvd p
  have nz : (p.roots.map (fun a => X-C a)).prod*q ≠ 0 := fac ▸ hp
  have deg := congrArg natDegree fac
  rw [natDegree_mul (left_ne_zero_of_mul nz) (right_ne_zero_of_mul nz),
    natDegree_multiset_prod_X_sub_C_eq_card] at deg
  have nonsmall : ¬q.natDegree ≤ 1 := by
    intro small
    apply h
    rw [fac]
    apply Splits.mul _ (Splits.of_natDegree_le_one small)
    apply Splits.multisetProd
    intro f hf
    obtain ⟨a,_,rfl⟩ := Multiset.mem_map.mp hf
    exact Splits.X_sub_C a
  omega

theorem root_in_sign_interval {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (signs : p.eval a * p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x=0 := by
  rcases mul_neg_iff.mp signs with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact intermediate_value_Ioo' hab.le p.continuous.continuousOn ⟨hb,ha⟩
  · exact intermediate_value_Ioo hab.le p.continuous.continuousOn ⟨ha,hb⟩

theorem count_sign_intervals {d : ℕ} {p : ℝ[X]} (hp : p ≠ 0) (a : Fin (d+1) → ℝ)
    (mono : StrictMono a) (flip : ∀ i : Fin d,p.eval (a i.castSucc) * p.eval (a i.succ) < 0) :
    d ≤ p.roots.toFinset.card := by
  classical
  have hex (i : Fin d) := root_in_sign_interval (mono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)) (flip i)
  choose w between root using hex
  have increasing : StrictMono w := by
    intro i j lt
    have order : i.succ ≤ j.castSucc := by change i.val+1 ≤ j.val; omega
    exact lt_trans ((between i).2.trans_le (mono.monotone order)) (between j).1
  let emb : Fin d → ↥p.roots.toFinset := fun i =>
    ⟨w i,Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (root i))⟩
  have inject : Function.Injective emb := fun _ _ eq => increasing.injective (congrArg Subtype.val eq)
  simpa using Fintype.card_le_of_injective emb inject

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationTwelveRoots.lean =====
section
/-! Ten disjoint rational sign intervals and the strict Laguerre obstruction
determine the exact number of real roots, with or without multiplicity. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def cut : Fin 11 → ℝ := ![-1000,-107,-19,-7,-3,-2,-1,-1/2,-1/3,-1/29,0]

theorem cut_increasing : StrictMono cut := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [cut, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE]

theorem cut_signs (i : Fin 10) :
    (numerator 12).eval (cut i.castSucc) * (numerator 12).eval (cut i.succ) < 0 := by
  fin_cases i <;> norm_num [cut, Fin.succ, Fin.castSucc, Fin.castAdd, Fin.castLE, numerator_twelve,
    eval_add, eval_mul, eval_pow]

theorem twelve_degree : (numerator 12).natDegree=12 := by
  rw [numerator_twelve]
  compute_degree!

theorem twelve_real_roots : (numerator 12).roots.card=10 ∧ (numerator 12).roots.toFinset.card=10 := by
  classical
  have nonzero : numerator 12 ≠ 0 := fun h => by simpa [h] using twelve_degree
  have lower := count_sign_intervals nonzero cut cut_increasing cut_signs
  have upper := nonsplit_loses_two twelve_not_real_rooted
  have distinct := (numerator 12).roots.toFinset_card_le
  rw [twelve_degree] at upper
  omega

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationComplexRoots.lean =====
section
/-! Count the complex roots whose imaginary part is nonzero, with multiplicity. -/

namespace TransportationEhrhart

open Polynomial

noncomputable def nonrealRoots (p : ℝ[X]) : Multiset ℂ := by
  classical exact (p.map Complex.ofRealHom).roots.filter (fun z => z.im ≠ 0)

theorem complex_root_accounting (p : ℝ[X]) : p.roots.card+(nonrealRoots p).card=p.natDegree := by
  classical
  let f := Complex.ofRealHom
  have range_eq (z : ℂ) : z ∈ f.range ↔ z.im=0 := by
    constructor
    · rintro ⟨x,rfl⟩
      rfl
    · intro h
      refine ⟨z.re,Complex.ext rfl ?_⟩
      exact h.symm
  have partition := congrArg Multiset.card (Multiset.filter_add_not (fun z : ℂ => z ∈ f.range) (p.map f).roots)
  rw [Multiset.card_add,filter_roots_map_range_eq_map_roots (f := f) Complex.ofReal_injective,
    Multiset.card_map] at partition
  simp only [range_eq] at partition
  have total := (IsAlgClosed.splits (p.map f)).natDegree_eq_card_roots
  rw [p.natDegree_map_eq_of_injective Complex.ofReal_injective] at total
  exact partition.trans total.symm

theorem twelve_nonreal_roots : (nonrealRoots (numerator 12)).card=2 := by
  have h := complex_root_accounting (numerator 12)
  rw [twelve_real_roots.1,twelve_degree] at h
  omega

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationNonrealGrowth.lean =====
section
/-! An explicit square-root-logarithmic lower bound on nonreal roots,
with multiplicity, for the actual transportation numerators. -/

namespace TransportationEhrhart

open Polynomial Set Filter
open scoped Topology

theorem window_nonreal_loss (n N : ℕ) (hn : 16<(n : ℝ)) (hl : 32≤Real.log n)
    (count : (N : ℝ)*4*Real.pi≤windowFrequency n*windowScale n) :
    N≤(nonrealRoots (numerator n)).card+4 := by
  have hn0 : 0<(n : ℝ) := by linarith
  have t0:=(window_scale n hn0 hl).1
  have degree : 2≤n := by exact_mod_cast (show (2 : ℝ)≤n by linarith)
  have control := deficit_linear (p := numerator n) (f := binomialSquare n)
    (show -(2*windowScale n)≤ -windowScale n by linarith) (numerator_linear n)
    (fun x hx => by
      have pos := numerator_positive_on_window n (z := -x) hn hl
        (show -x∈Icc (windowScale n) (2*windowScale n) from ⟨by linarith [hx.2],by linarith [hx.1]⟩)
      simpa using pos.ne') (numerator_degree_lower n degree)
  have zeros:=window_distinct_roots n N hn0 hl count
  have full:=complex_root_accounting (numerator n)
  omega

theorem window_sqrt_frequency (n : ℕ) (hn : 0<(n : ℝ)) (hl : 32≤Real.log n) :
    Real.sqrt ((n : ℝ)*Real.log n)≤24*windowFrequency n*windowScale n := by
  let t:=windowScale n
  let r:=Real.sqrt t
  have t0 := (window_scale n hn hl).1
  have r0 : 0<r := Real.sqrt_pos.2 t0
  have hr : r^2=t := Real.sq_sqrt t0.le
  have scale : 32*(n : ℝ)*t=Real.log n := by dsimp [t,windowScale];field_simp
  have prod : windowFrequency n*t=(n : ℝ)*r/4 := by
    change (n : ℝ)/(4*r)*t=(n : ℝ)*r/4
    rw [←hr]
    field_simp
  have sq : (n : ℝ)*Real.log n≤(6*n*r)^2 := by
    rw [←scale,mul_pow,hr]
    have pos:=mul_nonneg (sq_nonneg (n : ℝ)) t0.le
    nlinarith only [pos]
  have cmp:=Real.sqrt_le_sqrt sq
  rw [Real.sqrt_sq (by positivity)] at cmp
  change _≤24*windowFrequency n*t
  linarith only [cmp,prod]

theorem explicit_nonreal_bound (n : ℕ) (hn : 16<(n : ℝ)) (hl : 32≤Real.log n) :
    Real.sqrt ((n : ℝ)*Real.log n)≤96*Real.pi*((nonrealRoots (numerator n)).card+5) := by
  have hn0 : 0<(n : ℝ) := by linarith
  have ht:=(window_scale n hn0 hl).1
  have hf : 0<windowFrequency n := div_pos hn0 (mul_pos (by norm_num) (Real.sqrt_pos.2 ht))
  let a:=windowFrequency n*windowScale n/(4*Real.pi)
  let N:=⌊a⌋₊
  have a0 : 0≤a := div_nonneg (mul_nonneg hf.le ht.le) (by positivity)
  have upper : (N : ℝ)*4*Real.pi≤windowFrequency n*windowScale n := by
    rw [mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le a0)
  have natloss := window_nonreal_loss n N hn hl upper
  have loss : (N : ℝ)≤(nonrealRoots (numerator n)).card+4 := by exact_mod_cast natloss
  have lower : a<(N : ℝ)+1 := Nat.lt_floor_add_one a
  have cap : a≤(nonrealRoots (numerator n)).card+5 := by linarith
  have prod := (div_le_iff₀ (by positivity : 0<4*Real.pi)).mp cap
  nlinarith only [window_sqrt_frequency n hn0 hl,prod]

theorem eventual_nonreal_growth : ∃ c : ℝ,0<c ∧ ∀ᶠ n : ℕ in atTop,
    c*Real.sqrt ((n : ℝ)*Real.log n)≤((nonrealRoots (numerator n)).card : ℝ) := by
  refine ⟨1/(192*Real.pi),by positivity,?_⟩
  have natLimit : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have logLimit := Real.tendsto_log_atTop.comp natLimit
  filter_upwards [natLimit.eventually_ge_atTop 17,natLimit.eventually_ge_atTop ((960*Real.pi)^2),
    logLimit.eventually_ge_atTop 32] with n h17 hn hl
  change 32≤Real.log n at hl
  change (17 : ℝ)≤n at h17
  change (960*Real.pi)^2≤(n : ℝ) at hn
  have step : (n : ℝ)≤n*Real.log n := by
    have := mul_le_mul_of_nonneg_left (show 1≤Real.log n by linarith) (Nat.cast_nonneg (α := ℝ) n)
    simpa using this
  have large:=Real.sqrt_le_sqrt (hn.trans step)
  rw [Real.sqrt_sq (by positivity)] at large
  have h := explicit_nonreal_bound n (by linarith) hl
  rw [one_div,inv_mul_eq_div]
  apply (div_le_iff₀ (by positivity)).2
  nlinarith only [large,h]

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationRows.lean =====
section
/-! Weak compositions as actual arrays of nonnegative integers, with a slack
coordinate for an inequality on their total. -/

namespace TransportationEhrhart

abbrev Row (α : Type*) [Fintype α] (k : ℕ) := {v : α → ℕ // ∑ i,v i=k}
abbrev AtMost (α : Type*) [Fintype α] (k : ℕ) := {v : α → ℕ // ∑ i,v i≤k}

instance rowFinite (α : Type*) [Fintype α] (k : ℕ) : Finite (Row α k) :=
  by classical exact Finite.of_equiv _ (Sym.equivNatSumOfFintype α k)

theorem row_card (α : Type*) [Fintype α] (k : ℕ) :
    Nat.card (Row α k) = (Fintype.card α+k-1).choose k := by
  classical
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype α k), Nat.card_eq_fintype_card, Sym.card_sym_eq_choose]

def withSlack {α : Type*} [Fintype α] (k : ℕ) : AtMost α k ≃ Row (Option α) k where
  toFun v := ⟨fun i => i.elim (k-∑ j,v.val j) v.val,by
    rw [Fintype.sum_option]
    exact Nat.sub_add_cancel v.property⟩
  invFun v := ⟨fun j => v.val (some j),by
    have h := v.property
    rw [Fintype.sum_option] at h
    change (∑ j,v.val (some j)) ≤ k
    omega⟩
  left_inv _ := rfl
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      have h := v.property
      rw [Fintype.sum_option] at h
      change k - ∑ j,v.val (some j) = v.val none
      omega
    | some => rfl

theorem atMost_card (α : Type*) [Fintype α] (k : ℕ) :
    Nat.card (AtMost α k) = (Fintype.card α+k).choose k := by
  rw [Nat.card_congr (withSlack k),row_card,Fintype.card_option]
  congr 1
  omega

theorem entry_le {α : Type*} [Fintype α] {k : ℕ} (v : Row α k) (i : α) : v.val i ≤ k := by
  exact (Finset.single_le_sum (f := v.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq v.property

def insertAt {α : Type*} [DecidableEq α] (j : α) (value : ℕ)
    (rest : {x : α // x ≠ j} → ℕ) (i : α) : ℕ :=
  if h : i=j then value else rest ⟨i,h⟩

@[simp] theorem insertAt_self {α : Type*} [DecidableEq α] (j : α) (z : ℕ) (v) :
    insertAt j z v j=z := by simp [insertAt]

@[simp] theorem insertAt_other {α : Type*} [DecidableEq α] (j : α) (z : ℕ)
    (v : {x : α // x≠j} → ℕ) (i : {x : α // x≠j}) : insertAt j z v i=v i := by simp [insertAt, i.property]

theorem sum_away {α : Type*} [Fintype α] [DecidableEq α] (j : α) (f : α → ℕ) :
    ∑ i,f i=f j+∑ i : {x : α // x ≠ j},f i := by
  rw [Fintype.sum_eq_add_sum_compl j]
  congr 1
  exact Finset.sum_subtype _ (by simp) _

theorem sum_insertAt {α : Type*} [Fintype α] [DecidableEq α] (j : α) (z : ℕ) (v) :
    ∑ i,insertAt j z v i=z+∑ i,v i := by
  rw [sum_away j]
  simp

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationTables.lean =====
section
/-! Integral points in the three-row transportation family. The first column
has twice the usual capacity. The two top rows uniquely determine the third. -/

namespace TransportationEhrhart

abbrev Col (m : ℕ) := Option (Fin m)
abbrev RowPair (m k : ℕ) := Row (Col m) k × Row (Col m) k

def capacity {m : ℕ} (k : ℕ) : Col m → ℕ
  | none => 2*k
  | some _ => k

def rowMargin (m k : ℕ) : Fin 3 → ℕ := ![k,k,m*k]

abbrev Table (m k : ℕ) := {a : Fin 3 → Col m → ℕ //
  (∀ i,∑ j,a i j=rowMargin m k i) ∧ ∀ j,∑ i,a i j=capacity k j}

def Admissible {m k : ℕ} (p : RowPair m k) :=
  ∀ j : Fin m,p.1.val (some j)+p.2.val (some j) ≤ k

theorem all_capacities {m k : ℕ} {p : RowPair m k} (ok : Admissible p) (j : Col m) :
    p.1.val j+p.2.val j ≤ capacity k j := by
  cases j with
  | none =>
    have a := entry_le p.1 none
    have b := entry_le p.2 none
    change _ ≤ 2*k
    omega
  | some j => exact ok j

theorem total_capacity (m k : ℕ) : ∑ j : Col m,capacity k j=(m+2)*k := by
  rw [Fintype.sum_option]
  simp [capacity,add_mul]
  omega

def topRows {m k : ℕ} (t : Table m k) : RowPair m k :=
  (⟨t.val 0,t.property.1 0⟩,⟨t.val 1,t.property.1 1⟩)

theorem top_admissible {m k : ℕ} (t : Table m k) : Admissible (topRows t) := by
  intro j
  have c := t.property.2 (some j)
  rw [Fin.sum_univ_three] at c
  change t.val 0 (some j)+t.val 1 (some j) ≤ k
  change _ = k at c
  omega

def bottom {m k : ℕ} (p : RowPair m k) (j : Col m) : ℕ :=
  capacity k j-(p.1.val j+p.2.val j)

theorem full_column {m k : ℕ} {p : RowPair m k} (ok : Admissible p) (j : Col m) :
    p.1.val j+p.2.val j+bottom p j=capacity k j := Nat.add_sub_of_le (all_capacities ok j)

theorem bottom_total {m k : ℕ} {p : RowPair m k} (ok : Admissible p) : ∑ j,bottom p j=m*k := by
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => full_column ok j)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,p.1.property,p.2.property,total_capacity] at total
  rw [add_mul,two_mul] at total
  omega

def makeTable {m k : ℕ} (p : RowPair m k) (ok : Admissible p) : Table m k :=
  ⟨![p.1.val,p.2.val,bottom p],by
    constructor
    · intro i
      fin_cases i
      · exact p.1.property
      · exact p.2.property
      · exact bottom_total ok
    · intro j
      rw [Fin.sum_univ_three]
      exact full_column ok j⟩

def tableEquiv (m k : ℕ) : Table m k ≃ {p : RowPair m k // Admissible p} where
  toFun t := ⟨topRows t,top_admissible t⟩
  invFun p := makeTable p.val p.property
  left_inv t := by
    apply Subtype.ext
    funext i j
    fin_cases i
    · rfl
    · rfl
    · change capacity k j-(t.val 0 j+t.val 1 j)=t.val 2 j
      have h := t.property.2 j
      rw [Fin.sum_univ_three] at h
      omega
  right_inv _ := rfl

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationBadColumn.lean =====
section
/-! Counting the pairs of rows that overflow one specified column. -/

namespace TransportationEhrhart

variable {α : Type*} [Fintype α] [DecidableEq α]

abbrev Other (j : α) := {x : α // x ≠ j}
abbrev BadAt (j : α) (k : ℕ) :=
  {p : Row α k × Row α k // k < p.1.val j+p.2.val j}

def away (j : α) (v : α → ℕ) := ∑ i : Other j,v i

theorem row_split {k : ℕ} (j : α) (v : Row α k) : v.val j+away j v.val=k :=
  (sum_away j v.val).symm.trans v.property

def packOthers (j : α) (p : (α → ℕ) × (α → ℕ)) : Other j ⊕ Other j → ℕ :=
  Sum.elim (fun i => p.1 i) (fun i => p.2 i)

theorem packOthers_sum (j : α) (v w : α → ℕ) :
    ∑ i,packOthers j (v,w) i=away j v+away j w := by
  rw [Fintype.sum_sum_type]
  rfl

def restoreRow (j : α) (k : ℕ) (v : Other j → ℕ) (mass : ∑ i,v i ≤ k) : Row α k :=
  ⟨insertAt j (k-∑ i,v i) v,by rw [sum_insertAt,Nat.sub_add_cancel mass]⟩

@[simp] theorem restoreRow_at (j : α) (k : ℕ) (v : Other j → ℕ) (mass) :
    (restoreRow j k v mass).val j=k-∑ i,v i := insertAt_self _ _ _

@[simp] theorem restoreRow_other (j : α) (k : ℕ) (v : Other j → ℕ) (mass) (i : Other j) :
    (restoreRow j k v mass).val i=v i := insertAt_other _ _ _ _

def badToOthers (j : α) (k : ℕ) (p : BadAt j (k+1)) : AtMost (Other j ⊕ Other j) k :=
  ⟨packOthers j (p.val.1.val,p.val.2.val),by
    rw [packOthers_sum]
    have x := row_split j p.val.1
    have y := row_split j p.val.2
    have bad := p.property
    omega⟩

def othersToBad (j : α) (k : ℕ) (v : AtMost (Other j ⊕ Other j) k) : BadAt j (k+1) := by
  let a (i : Other j) := v.val (.inl i)
  let b (i : Other j) := v.val (.inr i)
  have h := v.property
  rw [Fintype.sum_sum_type] at h
  change (∑ i,a i)+(∑ i,b i)≤k at h
  refine ⟨(restoreRow j (k+1) a (by omega),restoreRow j (k+1) b (by omega)),?_⟩
  simp only [restoreRow_at]
  omega

theorem restore_from_row {k : ℕ} (j : α) (v : Row α k) (h : ∑ i : Other j,v.val i ≤ k) :
    restoreRow j k (fun i : Other j => v.val i) h=v := by
  apply Subtype.ext
  funext i
  by_cases eq : i=j
  · subst i
    rw [restoreRow_at]
    have s := row_split j v
    unfold away at s
    omega
  · exact restoreRow_other j k _ h ⟨i,eq⟩

def badEquiv (j : α) (k : ℕ) : BadAt j (k+1) ≃ AtMost (Other j ⊕ Other j) k where
  toFun := badToOthers j k
  invFun := othersToBad j k
  left_inv p := by
    apply Subtype.ext
    have bound (v : Row α (k+1)) : ∑ i : Other j,v.val i ≤ k+1 := by
      have h := row_split j v
      unfold away at h
      omega
    exact Prod.ext (restore_from_row j p.val.1 (bound _)) (restore_from_row j p.val.2 (bound _))
  right_inv v := by
    apply Subtype.ext
    funext i
    cases i with
    | inl i => simp [badToOthers, packOthers, othersToBad, restoreRow, insertAt, i.property]
    | inr i => simp [badToOthers, packOthers, othersToBad, restoreRow, insertAt, i.property]

theorem bad_card (j : α) (k : ℕ) :
    Nat.card (BadAt j (k+1))=(2*Fintype.card (Other j)+k).choose k := by
  rw [Nat.card_congr (badEquiv j k),atMost_card,Fintype.card_sum,two_mul]

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationEhrhartCount.lean =====
section
/-! An inadmissible pair of rows overflows exactly one small column. This
gives the Ehrhart count for every integer dilation, including dilation zero. -/

namespace TransportationEhrhart

theorem two_entries_le {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (r : Row α k) {i j : α}
    (different : i≠j) : r.val i+r.val j≤k := by
  have one := Finset.single_le_sum (f := fun t : Other i => r.val t.val)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j,different.symm⟩ : Other i))
  exact (Nat.add_le_add_left one _).trans_eq (row_split i r)

theorem overflow_unique {m k : ℕ} (p : RowPair m k) {i j : Fin m}
    (hi : k < p.1.val (some i)+p.2.val (some i))
    (hj : k < p.1.val (some j)+p.2.val (some j)) : i=j := by
  by_contra ne
  have diff : some i≠some j := fun h => ne (Option.some.inj h)
  have a := two_entries_le p.1 diff
  have b := two_entries_le p.2 diff
  omega

noncomputable def overflowingColumn {m k : ℕ} (p : {p : RowPair m k // ¬ Admissible p}) :
    Σ j : Fin m,BadAt (some j) k := by
  classical
  have h := p.property
  unfold Admissible at h
  push Not at h
  exact ⟨h.choose,p.val,h.choose_spec⟩

theorem bad_of_overflow {m k : ℕ} (j : Fin m) (p : BadAt (some j) k) : ¬ Admissible p.val :=
  fun h => (Nat.not_lt.mpr (h j)) p.property

noncomputable def overflowEquiv (m k : ℕ) :
    {p : RowPair m k // ¬ Admissible p} ≃ Σ j : Fin m,BadAt (some j) k where
  toFun := overflowingColumn
  invFun s := ⟨s.2.val,bad_of_overflow s.1 s.2⟩
  left_inv _ := rfl
  right_inv s := by
    obtain ⟨j,p⟩ := s
    have eq := overflow_unique p.val (overflowingColumn ⟨p.val,bad_of_overflow j p⟩).2.property p.property
    apply Sigma.ext eq
    exact (Subtype.heq_iff_coe_eq (fun x => by rw [eq])).mpr rfl

theorem other_card {m : ℕ} (j : Fin m) : Fintype.card (Other (some j))=m := by
  change Fintype.card {x : Col m // ¬x=some j}=m
  rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_option,Fintype.card_fin]
  omega

theorem total_pairs (m k : ℕ) : Nat.card (RowPair m k)=(k+m).choose m ^ 2 := by
  rw [Nat.card_prod,row_card,Fintype.card_option,Fintype.card_fin]
  have sz : m+1+k-1=k+m := by omega
  rw [sz,←sq]
  congr 1
  simpa using (Nat.choose_symm (n := k+m) (k := m) (by omega))

theorem good_bad_partition (m k : ℕ) : Nat.card (Table m k) +
    (∑ j : Fin m,Nat.card (BadAt (some j) k))=(k+m).choose m ^ 2 := by
  classical
  rw [Nat.card_congr (tableEquiv m k),←Nat.card_sigma,←Nat.card_congr (overflowEquiv m k),
    ←Nat.card_sum,Nat.card_congr (Equiv.sumCompl _),total_pairs]

theorem table_count_succ (m k : ℕ) : Nat.card (Table m (k+1))+
    m*(2*m+k).choose (2*m)=(k+1+m).choose m ^ 2 := by
  have p := good_bad_partition m (k+1)
  simp_rw [bad_card,other_card] at p
  have sym : (2*m+k).choose k=(2*m+k).choose (2*m) := by
    simpa using Nat.choose_symm (n := 2*m+k) (k := 2*m) (by omega)
  simpa [sym] using p

theorem table_count_zero (m : ℕ) : Nat.card (Table m 0)=1 := by
  have h := good_bad_partition m 0
  have empty (j : Fin m) : IsEmpty (BadAt (some j) 0) := ⟨fun p => by
    have a := entry_le p.val.1 (some j)
    have b := entry_le p.val.2 (some j)
    have bad := p.property
    omega⟩
  have z (j : Fin m) : Nat.card (BadAt (some j) 0)=0 := by
    let _ := empty j
    exact Nat.card_of_isEmpty
  simpa [z] using h

theorem table_count {m : ℕ} (hm : 0< m) (k : ℕ) :
    Nat.card (Table m k)=(k+m).choose m ^ 2-m*(k+2*m-1).choose (2*m) := by
  cases k with
  | zero =>
    have z : (2*m-1).choose (2*m)=0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [table_count_zero,z]
  | succ k =>
    have h := table_count_succ m k
    have e : k+1+2*m-1=2*m+k := by omega
    rw [e]
    omega

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationBinomial.lean =====
section
/-! The square of the stars-and-bars coefficient in the shifted binomial
basis. Both uses of Vandermonde are finite identities in the natural numbers. -/

namespace TransportationEhrhart

open Finset

theorem overlap_sum (h m : ℕ) : ∑ j ∈ range (m+1),m.choose j*h.choose j=(h+m).choose m := by
  rw [Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  rw [Nat.choose_symm (mem_range_succ_iff.mp hj),mul_comm]

theorem basis_split {m j : ℕ} (hj : j≤ m) (k : ℕ) :
    (k+2*m-j).choose (2*m)=∑ h ∈ range (m+1),(k+m).choose (m+h)*(m-j).choose (m-h) := by
  let t (s : ℕ) := (m-j).choose s*(k+m).choose (2*m-s)
  have split : k+2*m-j=(m-j)+(k+m) := by omega
  rw [split,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  change (∑ s ∈ range (2*m+1),t s)=_
  calc
    _ = ∑ s ∈ range (m+1),t s := by
      symm
      apply sum_subset (range_mono (by omega))
      intro s _ hs
      have big : m-j<s := by simp only [mem_range] at hs; omega
      simp [t,Nat.choose_eq_zero_of_lt big]
    _ = ∑ h ∈ range (m+1),t (m-h) := by simpa using (sum_range_reflect t (m+1)).symm
    _ = _ := by
      apply sum_congr rfl
      intro h hh
      have le := mem_range_succ_iff.mp hh
      have eq : 2*m-(m-h)=m+h := by omega
      unfold t
      rw [eq,mul_comm]

theorem choose_nested {m j h : ℕ} (hj : j≤ m) (hh : h≤ m) :
    m.choose j*(m-j).choose (m-h)=m.choose h*h.choose j := by
  by_cases le : j≤h
  · have rev := Nat.choose_symm (n := m-j) (k := h-j) (by omega)
    rw [show m-j-(h-j)=m-h by omega] at rev
    rw [rev,← Nat.choose_mul le]
  · have high : m-j< m-h := by omega
    rw [Nat.choose_eq_zero_of_lt high,Nat.choose_eq_zero_of_lt (show h<j by omega),mul_zero,mul_zero]

theorem inner_basis {m h : ℕ} (hh : h≤ m) :
    ∑ j ∈ range (m+1),m.choose j^2*(m-j).choose (m-h)=m.choose h*(h+m).choose m := by
  rw [←overlap_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro j hj
  have nested := choose_nested (mem_range_succ_iff.mp hj) hh
  calc
    _ = m.choose j*(m.choose j*(m-j).choose (m-h)) := by ring
    _ = _ := by rw [nested]; ring

theorem shifted_choose_product (k m h : ℕ) :
    (k+m).choose (m+h)*(h+m).choose m=(k+m).choose m*k.choose h := by
  have q := Nat.choose_mul (n := k+m) (k := m+h) (s := m) (by omega)
  simpa [Nat.add_comm h m] using q

theorem square_binomial_series (m k : ℕ) :
    ∑ j ∈ range (m+1),m.choose j^2*(k+2*m-j).choose (2*m)=(k+m).choose m^2 := by
  calc
    _ = ∑ j ∈ range (m+1),∑ h ∈ range (m+1),
        (k+m).choose (m+h)*(m.choose j^2*(m-j).choose (m-h)) := by
      apply sum_congr rfl
      intro j hj
      rw [basis_split (mem_range_succ_iff.mp hj),Finset.mul_sum]
      apply sum_congr rfl
      intro h _
      ring
    _ = ∑ h ∈ range (m+1),(k+m).choose (m+h)*(m.choose h*(h+m).choose m) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      rw [←Finset.mul_sum,inner_basis (mem_range_succ_iff.mp hh)]
    _ = (k+m).choose m*∑ h ∈ range (m+1),m.choose h*k.choose h := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro h _
      calc
        _ = m.choose h*((k+m).choose (m+h)*(h+m).choose m) := by ring
        _ = _ := by rw [shifted_choose_product]; ring
    _ = _ := by rw [overlap_sum,sq]

end TransportationEhrhart
end

-- ===== from lean/Conjectures/TransportationSeries.lean =====
section
/-! The ordinary generating series of genuine table counts. Multiplication by
(1-X)^(2m+1) recovers the real polynomial used in the root certificate. -/

namespace TransportationEhrhart

noncomputable def tableSeries (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => (Nat.card (Table m k) : ℝ)

noncomputable def binomialSeries (d : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ((d+n).choose d : ℝ)

theorem shifted_coefficient (d k j : ℕ) (hd : 0<d) :
    PowerSeries.coeff k (PowerSeries.X^j*binomialSeries d)=((k+d-j).choose d : ℝ) := by
  rw [mul_comm,PowerSeries.coeff_mul_X_pow']
  by_cases le : j≤k
  · rw [if_pos le,binomialSeries,PowerSeries.coeff_mk]
    congr 2
    omega
  · rw [if_neg le,Nat.choose_eq_zero_of_lt (show k+d-j<d by omega),Nat.cast_zero]

theorem count_add_correction {m : ℕ} (hm : 0< m) (k : ℕ) :
    Nat.card (Table m k)+m*(k+2*m-1).choose (2*m)=(k+m).choose m^2 := by
  cases k with
  | zero =>
    have small := Nat.choose_eq_zero_of_lt (show 2*m-1<2*m by omega)
    simp [table_count_zero,small]
  | succ k =>
    have eq : k+1+2*m-1=2*m+k := by omega
    simpa only [eq] using table_count_succ m k

theorem real_count_formula {m : ℕ} (hm : 0< m) (k : ℕ) :
    (Nat.card (Table m k) : ℝ) =
     (∑ j ∈ Finset.range (m+1),(m.choose j : ℝ)^2*((k+2*m-j).choose (2*m) : ℝ))-
      (m : ℝ)*((k+2*m-1).choose (2*m) : ℝ) := by
  have sqr : (∑ j ∈ Finset.range (m+1),(m.choose j : ℝ)^2*((k+2*m-j).choose (2*m) : ℝ)) =
      ((k+m).choose m : ℝ)^2 := by exact_mod_cast square_binomial_series m k
  rw [sqr,eq_sub_iff_add_eq]
  exact_mod_cast count_add_correction hm k

theorem series_identity {m : ℕ} (hm : 0< m) :
    tableSeries m = (numerator m : PowerSeries ℝ)*binomialSeries (2*m) := by
  ext k
  rw [tableSeries,PowerSeries.coeff_mk,real_count_formula hm]
  let f : Polynomial ℝ →+* PowerSeries ℝ := Polynomial.coeToPowerSeries.ringHom
  change _=PowerSeries.coeff k (f (numerator m)*_)
  simp only [numerator,map_sub,map_sum,map_mul,map_pow,sub_mul,Finset.sum_mul,map_sub,map_sum]
  have mappedC (a : ℝ) : f (Polynomial.C a)=PowerSeries.C a := Polynomial.coe_C a
  have mappedX : f Polynomial.X=PowerSeries.X := Polynomial.coe_X
  simp only [mappedC,mappedX,←map_pow PowerSeries.C]
  change _=(∑ j ∈ Finset.range (m+1),PowerSeries.coeff k
    (PowerSeries.C ((m.choose j : ℝ)^2)*PowerSeries.X^j*binomialSeries (2*m)))-
    PowerSeries.coeff k (PowerSeries.C (m : ℝ)*PowerSeries.X*binomialSeries (2*m))
  have pos : 0<2*m := by omega
  have last := shifted_coefficient (2*m) k 1 pos
  rw [pow_one] at last
  simp only [mul_assoc,PowerSeries.coeff_C_mul,shifted_coefficient _ _ _ pos,last]

theorem ehrhart_numerator {m : ℕ} (hm : 0< m) :
    tableSeries m*(1-PowerSeries.X)^(2*m+1)=(numerator m : PowerSeries ℝ) := by
  rw [series_identity hm,mul_assoc]
  have unit : binomialSeries (2*m)*(1-PowerSeries.X)^(2*m+1) = 1 :=
    PowerSeries.mk_add_choose_mul_one_sub_pow_eq_one ℝ (2*m)
  rw [unit,mul_one]

end TransportationEhrhart
end

open Prove2MeAlexanderssonTransportation

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

namespace TransportationBridge

open TransportationEhrhart

theorem dilationCount_eq (m k : ℕ) :
    Prove2MeAlexanderssonTransportation.dilationCount m k = Nat.card (Table m k) := by
  unfold Prove2MeAlexanderssonTransportation.dilationCount
  rw [← Nat.card_coe_set_eq]
  let e1 : Fin (m+1) ≃ Option (Fin m) := finSuccEquiv m
  let e : (Fin 3 → Fin (m+1) → ℕ) ≃ (Fin 3 → Col m → ℕ) :=
    Equiv.piCongrRight (fun _ => Equiv.arrowCongr e1 (Equiv.refl ℕ))
  refine Nat.card_congr (e.subtypeEquiv ?_)
  intro a
  have happ : ∀ i c, e a i c = a i (e1.symm c) := fun _ _ => rfl
  simp only [Prove2MeAlexanderssonTransportation.Margins, happ]
  have hrow : ∀ i : Fin 3, (∑ c : Col m, a i (e1.symm c)) = ∑ j, a i j :=
    fun i => Equiv.sum_comp e1.symm (a i)
  have hcol : ∀ c : Col m, (∑ i : Fin 3, a i (e1.symm c)) = ∑ i, a i (e1.symm c) := fun _ => rfl
  have hrm : ∀ i : Fin 3, (if i.val < 2 then k else m*k) = rowMargin m k i := by
    intro i
    fin_cases i <;> simp [rowMargin]
  have hcap : ∀ j : Fin (m+1), (if j.val = 0 then 2*k else k) = capacity k (e1 j) := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [e1, capacity]
    · simp [e1, capacity]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by rw [hrow, h1, hrm], fun c => ?_⟩
    have := h2 (e1.symm c)
    rw [hcap, Equiv.apply_symm_apply] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by rw [hrm, ← h1, hrow], fun j => ?_⟩
    have := h2 (e1 j)
    rw [Equiv.symm_apply_apply] at this
    rw [hcap, this]

theorem coeff_one_sub_X_pow (N b : ℕ) :
    PowerSeries.coeff b ((1 - PowerSeries.X : PowerSeries ℝ)^N) = (-1 : ℝ)^b * (N.choose b : ℝ) := by
  have h : (1 - PowerSeries.X : PowerSeries ℝ)^N =
      ∑ i ∈ Finset.range (N+1), PowerSeries.C ((-1 : ℝ)^i * (N.choose i : ℝ)) * PowerSeries.X^i := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [one_pow, mul_one, neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
    ring
  rw [h, map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hb
  · rfl
  · rw [Finset.mem_range] at hb
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

theorem numerator_coeff (m j : ℕ) (hm : 0 < m) :
    (numerator m).coeff j = ∑ r ∈ Finset.range (j+1),
      (-1 : ℝ)^r * ((2*m+1).choose r : ℝ) * (Nat.card (Table m (j-r)) : ℝ) := by
  have h := congrArg (PowerSeries.coeff j) (ehrhart_numerator hm)
  rw [Polynomial.coeff_coe] at h
  rw [← h, mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => PowerSeries.coeff a ((1 - PowerSeries.X : PowerSeries ℝ)^(2*m+1)) *
      PowerSeries.coeff b (tableSeries m))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [coeff_one_sub_X_pow, tableSeries, PowerSeries.coeff_mk]

theorem numerator_coeff_high (m j : ℕ) (hm : 0 < m) (hj : m < j) : (numerator m).coeff j = 0 := by
  unfold numerator
  rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
  rw [Finset.sum_eq_zero]
  · rw [if_neg (by omega), sub_zero]
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]

theorem hStar_eq (m : ℕ) (hm : 0 < m) :
    Prove2MeAlexanderssonTransportation.hStar m = (numerator m).map Complex.ofRealHom := by
  ext j
  rw [Polynomial.coeff_map]
  unfold Prove2MeAlexanderssonTransportation.hStar
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with hj
  · rw [numerator_coeff m j hm, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [dilationCount_eq]
    simp
  · rw [Finset.mem_range] at hj
    rw [numerator_coeff_high m j hm (by omega), map_zero]

end TransportationBridge

theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, 2 ≤ M ∧ ∀ m : ℕ, M ≤ m →
      c*Real.sqrt ((m : ℝ)*Real.log m) ≤ (nonrealMultiplicity (hStar m) : ℝ) := by
  obtain ⟨c, hc, h⟩ := TransportationEhrhart.eventual_nonreal_growth
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp h
  refine ⟨c, hc, max N 2, le_max_right _ _, fun m hm => ?_⟩
  have hm0 : 0 < m := by have := le_max_right N 2; omega
  have hb := hN m (le_trans (le_max_left _ _) hm)
  have heq : nonrealMultiplicity (hStar m) =
      (TransportationEhrhart.nonrealRoots (TransportationEhrhart.numerator m)).card := by
    rw [TransportationBridge.hStar_eq m hm0]
    unfold nonrealMultiplicity TransportationEhrhart.nonrealRoots
    congr 1
  rw [heq]
  exact hb
