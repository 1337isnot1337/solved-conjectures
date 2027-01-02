import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# An obstruction to local addition

For a polynomial `F` in three variables, `flatPoly F` is the polynomial whose vanishing on the
surface `F = 0` says that the three families of level curves of the coordinates form a flat web.
If the surface has a local additive parametrization, then `F` divides `flatPoly F`
(see the module `Flat`). The main result here, `not_dvd_flatPoly`, rules this out from one
formal parametrization of the surface in which two of the three Jacobian determinants are units and
the third one vanishes along the divisor `X = 0` without being zero.
-/

open MvPolynomial

namespace Erdos104UnitCircles

variable {𝕜 : Type*} [Field 𝕜]

/-- The derivative along the surface `F = 0` that fixes the last coordinate. -/
noncomputable def along2 (F h : MvPolynomial (Fin 3) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  pderiv 1 F * pderiv 0 h - pderiv 0 F * pderiv 1 h

/-- The derivative along the surface `F = 0` that fixes the first coordinate. -/
noncomputable def along0 (F h : MvPolynomial (Fin 3) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  pderiv 2 F * pderiv 1 h - pderiv 1 F * pderiv 2 h

/-- The product of the three partial derivatives. -/
noncomputable def gradProd (F : MvPolynomial (Fin 3) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  pderiv 0 F * pderiv 1 F * pderiv 2 F

/-- Numerator of the logarithmic derivative of `F₀ / F₂` along the surface. -/
noncomputable def logNum (F : MvPolynomial (Fin 3) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  pderiv 2 F * along2 F (pderiv 0 F) - pderiv 0 F * along2 F (pderiv 2 F)

/-- The flatness polynomial of `F`. -/
noncomputable def flatPoly (F : MvPolynomial (Fin 3) 𝕜) : MvPolynomial (Fin 3) 𝕜 :=
  along0 F (logNum F) * gradProd F - logNum F * along0 F (gradProd F)

/-- The chain rule for a polynomial in three variables. -/
lemma derivation_aeval {S : Type*} [CommRing S] [Algebra 𝕜 S] (d : Derivation 𝕜 S S)
    (t : Fin 3 → S) (h : MvPolynomial (Fin 3) 𝕜) :
    d (aeval t h) = aeval t (pderiv 0 h) * d (t 0) + aeval t (pderiv 1 h) * d (t 1)
      + aeval t (pderiv 2 h) * d (t 2) := by
  induction h using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add]
    fin_cases i <;> simp <;> ring

section domain

variable {S : Type*} [CommRing S] [Algebra 𝕜 S]

/-- The Jacobian determinant of two functions for a pair of derivations. -/
def jac (d e : Derivation 𝕜 S S) (x y : S) : S := d x * e y - d y * e x

/-- The combination of two derivations that annihilates `x`. -/
def ann (d e : Derivation 𝕜 S S) (x h : S) : S := e x * d h - d x * e h

lemma ann_mul (d e : Derivation 𝕜 S S) (x a b : S) :
    ann d e x (a * b) = a * ann d e x b + b * ann d e x a := by
  simp only [ann, Derivation.leibniz, smul_eq_mul]; ring

/-- Flatness written with the Jacobian determinants of a parametrization. -/
theorem flat_identity [IsDomain S] (F : MvPolynomial (Fin 3) 𝕜) (d e : Derivation 𝕜 S S) (t : Fin 3 → S)
    (hF : aeval t F = 0) (hg : ∀ i, aeval t (pderiv i F) ≠ 0)
    (hQ : aeval t (flatPoly F) = 0) (hJ : jac d e (t 0) (t 1) ≠ 0) :
    let J01 := jac d e (t 0) (t 1)
    let J12 := jac d e (t 1) (t 2)
    let J20 := jac d e (t 2) (t 0)
    let W := J01 * ann d e (t 2) J12 - J12 * ann d e (t 2) J01
    W * ann d e (t 0) (J01 * J12 * J20) = ann d e (t 0) W * (J01 * J12 * J20) := by
  intro J01 J12 J20 W
  have hd := derivation_aeval d t F
  have he := derivation_aeval e t F
  rw [hF, map_zero] at hd he
  have al2 : ∀ h, aeval t (along2 F h) * J01 = -aeval t (pderiv 2 F) * ann d e (t 2) (aeval t h) := by
    intro h
    simp only [along2, map_sub, map_mul, ann, derivation_aeval, J01, jac]
    linear_combination (aeval t (pderiv 1 h) * e (t 1) + aeval t (pderiv 0 h) * e (t 0)) * hd
      - (aeval t (pderiv 1 h) * d (t 1) + aeval t (pderiv 0 h) * d (t 0)) * he
  have al0 : ∀ h, aeval t (along0 F h) * J01 = -aeval t (pderiv 2 F) * ann d e (t 0) (aeval t h) := by
    intro h
    simp only [along0, map_sub, map_mul, ann, derivation_aeval, J01, jac]
    linear_combination -aeval t (pderiv 2 h) * e (t 0) * hd + aeval t (pderiv 2 h) * d (t 0) * he
  have r1 : aeval t (pderiv 0 F) * J01 = aeval t (pderiv 2 F) * J12 := by
    simp only [J01, J12, jac]; linear_combination -e (t 1) * hd + d (t 1) * he
  have r2 : aeval t (pderiv 1 F) * J01 = aeval t (pderiv 2 F) * J20 := by
    simp only [J01, J20, jac]; linear_combination e (t 0) * hd - d (t 0) * he
  set g0 := aeval t (pderiv 0 F) with hg0
  set g1 := aeval t (pderiv 1 F) with hg1
  set g2 := aeval t (pderiv 2 F) with hg2
  have n0 : g0 ≠ 0 := hg 0
  have n1 : g1 ≠ 0 := hg 1
  have n2 : g2 ≠ 0 := hg 2
  have dr1 := congrArg (ann d e (t 2)) r1
  rw [ann_mul, ann_mul] at dr1
  set n := aeval t (logNum F) with hn
  set s := g0 * g1 * g2 with hs
  have hsF : aeval t (gradProd F) = s := by simp [gradProd, hs, hg0, hg1, hg2]
  have a1 := al2 (pderiv 0 F)
  have a2 := al2 (pderiv 2 F)
  have hn' : n = g2 * aeval t (along2 F (pderiv 0 F)) - g0 * aeval t (along2 F (pderiv 2 F)) := by
    simp [hn, logNum, hg0, hg2]
  rw [← hg0] at a1
  rw [← hg2] at a2
  have hnJ : J01 ^ 3 * n = -g2 ^ 3 * W := by
    rw [hn']
    linear_combination J01 ^ 2 * g2 * a1 - J01 ^ 2 * g0 * a2 - J01 * g2 ^ 2 * dr1
      + (J01 * g2 * ann d e (t 2) g2 + g2 ^ 2 * ann d e (t 2) J01) * r1
  have hsJ : J01 ^ 2 * s = g2 ^ 3 * (J12 * J20) := by
    rw [hs]; linear_combination g1 * g2 * J01 * r1 + g2 ^ 2 * J12 * r2
  have hP : n * (J01 * J12 * J20) = -(W * s) := by
    have h3 : J01 ^ 3 ≠ 0 := pow_ne_zero _ hJ
    apply mul_left_cancel₀ h3
    linear_combination (J01 * J12 * J20) * hnJ + J01 * W * hsJ
  have hfl : ann d e (t 0) n * s = n * ann d e (t 0) s := by
    have h1 := al0 (logNum F)
    have h2 := al0 (gradProd F)
    rw [hsF] at h2
    rw [← hn] at h1
    have h3 : aeval t (along0 F (logNum F)) * s - n * aeval t (along0 F (gradProd F)) = 0 := by
      rw [← hsF, hn, ← map_mul, ← map_mul, ← map_sub]; exact hQ
    apply mul_left_cancel₀ n2
    linear_combination s * h1 - n * h2 - J01 * h3
  have hs0 : s ≠ 0 := mul_ne_zero (mul_ne_zero n0 n1) n2
  have dP := congrArg (ann d e (t 0)) hP
  have hneg : ann d e (t 0) (-(W * s)) = -(ann d e (t 0) (W * s)) := by
    simp only [ann, map_neg]; ring
  rw [hneg, ann_mul d e (t 0) n (J01 * J12 * J20), ann_mul d e (t 0) W s] at dP
  apply mul_left_cancel₀ (mul_ne_zero hs0 hs0)
  have key : n * ann d e (t 0) (J01 * J12 * J20) = -(ann d e (t 0) W * s) := by
    apply mul_left_cancel₀ hs0
    linear_combination s * dP - (J01 * J12 * J20) * hfl - ann d e (t 0) s * hP
  linear_combination s * ann d e (t 0) (J01 * J12 * J20) * hP - s * (J01 * J12 * J20) * key

end domain

open PowerSeries in
/-- A parametrization with a simple degeneration along `X = 0` prevents flatness. Here `d` is a
derivation killing `X` and `e` is differentiation in `X`. -/
theorem not_dvd_flatPoly {k : Type*} [Field k] [CharZero k] [Algebra 𝕜 k]
    (F : MvPolynomial (Fin 3) 𝕜) (d e : Derivation 𝕜 k⟦X⟧ k⟦X⟧)
    (hdX : d PowerSeries.X = 0) (heX : e PowerSeries.X = 1) (t : Fin 3 → k⟦X⟧)
    (hF : aeval t F = 0) (hg : ∀ i, aeval t (pderiv i F) ≠ 0)
    (hJ : jac d e (t 0) (t 1) ≠ 0)
    (hJ0 : constantCoeff (jac d e (t 0) (t 1)) = 0)
    (h12 : constantCoeff (jac d e (t 1) (t 2)) ≠ 0)
    (h20 : constantCoeff (jac d e (t 2) (t 0)) ≠ 0)
    (h0 : constantCoeff (d (t 0)) ≠ 0) (h2 : constantCoeff (d (t 2)) ≠ 0) :
    ¬ F ∣ flatPoly F := by
  rintro ⟨G, hG⟩
  have hQ : aeval t (flatPoly F) = 0 := by rw [hG, map_mul, hF, zero_mul]
  have key := flat_identity F d e t hF hg hQ hJ
  simp only at key
  set J01 := jac d e (t 0) (t 1)
  set J12 := jac d e (t 1) (t 2)
  set J20 := jac d e (t 2) (t 0)
  obtain ⟨U, hU⟩ := PowerSeries.X_pow_order_dvd (φ := J01)
  set m := J01.order.toNat with hm
  have hUc : constantCoeff U ≠ 0 := by
    intro hc
    obtain ⟨V, hV⟩ := PowerSeries.X_dvd_iff.mpr hc
    have hdvd : (PowerSeries.X : k⟦X⟧) ^ (m + 1) ∣ J01 := ⟨V, by rw [hU, hV]; ring⟩
    have := PowerSeries.X_pow_dvd_iff.mp hdvd m (Nat.lt_succ_self m)
    exact PowerSeries.coeff_order hJ this
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, pow_zero, one_mul] at hU
    rw [hU] at hJ0; exact hUc hJ0
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hdp : d (PowerSeries.X ^ m) = 0 := by simp [Derivation.leibniz_pow, hdX]
  have hep : PowerSeries.X * e (PowerSeries.X ^ m) = (m : k⟦X⟧) * PowerSeries.X ^ m := by
    rw [Derivation.leibniz_pow, heX, hr]; simp [pow_succ]; ring
  set X' : k⟦X⟧ := PowerSeries.X
  set E := X' * (U * ann d e (t 2) J12) - J12 * (X' * (e (t 2) * d U - d (t 2) * e U)
      - d (t 2) * (m * U)) with hE
  have hW : X' * (J01 * ann d e (t 2) J12 - J12 * ann d e (t 2) J01) = X' ^ m * E := by
    have : X' * ann d e (t 2) J01 = X' ^ m * (X' * (e (t 2) * d U - d (t 2) * e U)
        - d (t 2) * (m * U)) := by
      rw [hU]; simp only [ann, Derivation.leibniz, smul_eq_mul, hdp]
      linear_combination (- d (t 2) * U) * hep
    rw [hE]; linear_combination (-J12) * this + X' * ann d e (t 2) J12 * hU
  set V := U * J12 * J20 with hV
  have hPi : J01 * J12 * J20 = X' ^ m * V := by rw [hV]; linear_combination J12 * J20 * hU
  rw [hPi] at key
  set W := J01 * ann d e (t 2) J12 - J12 * ann d e (t 2) J01 with hWdef
  have hXX : ann d e (t 0) X' = -d (t 0) := by simp [ann, X', hdX, heX]
  have e1 := ann_mul d e (t 0) X' W
  rw [hW, ann_mul, hXX] at e1
  have e2 := ann_mul d e (t 0) (X' ^ m) V
  have hX0 : X' ≠ 0 := PowerSeries.X_ne_zero
  have e3 : X' * (E * ann d e (t 0) V - V * ann d e (t 0) E) = d (t 0) * E * V := by
    have hp : X' ^ m * X' ^ m ≠ 0 := mul_ne_zero (pow_ne_zero _ hX0) (pow_ne_zero _ hX0)
    apply mul_left_cancel₀ hp
    linear_combination X' * X' * key - X' * (X' ^ m * V) * e1
      - X' * X' * W * e2
      + (-X' * ann d e (t 0) (X' ^ m) * V - X' * X' ^ m * ann d e (t 0) V
        + d (t 0) * (X' ^ m * V)) * hW
  have e4 := congrArg PowerSeries.constantCoeff e3
  have hEc : constantCoeff E = constantCoeff J12 * constantCoeff (d (t 2)) * (m * constantCoeff U) := by
    simp [hE, X']; ring
  have hmk : (m : k) ≠ 0 := Nat.cast_ne_zero.mpr hm0
  rw [map_mul, map_mul, map_mul, hEc, hV, map_mul, map_mul] at e4
  simp only [X', PowerSeries.constantCoeff_X, zero_mul] at e4
  exact (mul_ne_zero (mul_ne_zero h0 (mul_ne_zero (mul_ne_zero h12 h2) (mul_ne_zero hmk hUc)))
    (mul_ne_zero (mul_ne_zero hUc h12) h20)) e4.symm

end Erdos104UnitCircles
