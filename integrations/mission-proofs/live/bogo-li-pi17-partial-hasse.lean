import Definitions.Def_Prove2MeHasseCoefficients

open scoped Classical
open Filter Topology
open Prove2MeHasseCoefficients

noncomputable section

variable {A : Type*} [CommRing A]

private lemma scale_pair (T U : A) (h : T * U = 1) (a b : A) :
    Polynomial.C T * Polynomial.X + Polynomial.C (a * T + b) =
      Polynomial.C T * (Polynomial.X + Polynomial.C (b * U + a)) := by
  have hscalar : T * (b * U + a) = a * T + b := by
    calc T * (b * U + a) = b * (T * U) + a * T := by ring
      _ = b * 1 + a * T := by rw [h]
      _ = a * T + b := by ring
  rw [mul_add, ← Polynomial.C_mul, hscalar]

private lemma scale_cubic (T U : A) (h : T * U = 1)
    (c d e f g : A) :
    let X1 : Polynomial A := Polynomial.C T * Polynomial.X
    X1 ^ 3 + Polynomial.C (c * (T + 1)) * X1 ^ 2 +
        Polynomial.C (d * (T + 1) ^ 2 + e * T) * X1 +
        Polynomial.C (f * (T + 1) ^ 3 + g * T * (T + 1)) =
      Polynomial.C (T ^ 3) *
        (Polynomial.X ^ 3 + Polynomial.C (c * (U + 1)) * Polynomial.X ^ 2 +
          Polynomial.C (d * (U + 1) ^ 2 + e * U) * Polynomial.X +
          Polynomial.C (f * (U + 1) ^ 3 + g * U * (U + 1))) := by
  intro X1
  have hTU : T * U = 1 := h
  have hT1 : T * (U + 1) = T + 1 := by
    calc T * (U + 1) = T * U + T := by ring
      _ = 1 + T := by rw [hTU]
      _ = T + 1 := by ring
  have hc : T ^ 2 * (c * (T + 1)) = T ^ 3 * (c * (U + 1)) := by
    calc T ^ 2 * (c * (T + 1)) = T ^ 2 * (c * (T * (U + 1))) := by rw [hT1]
      _ = T ^ 3 * (c * (U + 1)) := by ring
  have hd_eq : T * (e * U) = e := by
    calc T * (e * U) = e * (T * U) := by ring
      _ = e := by rw [hTU, mul_one]
  have hd : T * (d * (T + 1) ^ 2 + e * T) =
      T ^ 3 * (d * (U + 1) ^ 2 + e * U) := by
    calc T * (d * (T + 1) ^ 2 + e * T)
        = T * (d * (T * (U + 1)) ^ 2) + T * (T * e) := by rw [hT1]; ring
      _ = T * (d * (T * (U + 1)) ^ 2) + T * (T * (T * (e * U))) := by rw [hd_eq]
      _ = T ^ 3 * (d * (U + 1) ^ 2 + e * U) := by ring
  have hf : T ^ 3 * (f * (U + 1) ^ 3) = f * (T + 1) ^ 3 := by
    calc T ^ 3 * (f * (U + 1) ^ 3) = f * (T * (U + 1)) ^ 3 := by ring
      _ = f * (T + 1) ^ 3 := by rw [hT1]
  have hg : T ^ 3 * (g * U * (U + 1)) = g * T * (T + 1) := by
    calc T ^ 3 * (g * U * (U + 1))
        = g * T ^ 2 * (T * U) * (U + 1) := by ring
      _ = g * T ^ 2 * (U + 1) := by rw [hTU, mul_one]
      _ = g * T * (T * (U + 1)) := by ring
      _ = g * T * (T + 1) := by rw [hT1]
  have hfg : T ^ 3 * (f * (U + 1) ^ 3 + g * U * (U + 1)) =
      f * (T + 1) ^ 3 + g * T * (T + 1) := by
    rw [mul_add, hf, hg]
  have hX1 : X1 = Polynomial.C T * Polynomial.X := rfl
  have hX2 : X1 ^ 2 = Polynomial.C (T ^ 2) * Polynomial.X ^ 2 := by
    rw [hX1, mul_pow]
    rw [← map_pow Polynomial.C T 2]
  have hX3 : X1 ^ 3 = Polynomial.C (T ^ 3) * Polynomial.X ^ 3 := by
    rw [hX1, mul_pow]
    rw [← map_pow Polynomial.C T 3]
  have ht2 : Polynomial.C (c * (T + 1)) * X1 ^ 2 =
      Polynomial.C (T ^ 2 * (c * (T + 1))) * Polynomial.X ^ 2 := by
    rw [hX2, ← mul_assoc, ← Polynomial.C_mul]
    congr 1
    ring
  have ht1 : Polynomial.C (d * (T + 1) ^ 2 + e * T) * X1 =
      Polynomial.C (T * (d * (T + 1) ^ 2 + e * T)) * Polynomial.X := by
    rw [hX1, ← mul_assoc, ← Polynomial.C_mul]
    ring_nf
  have hL : X1 ^ 3 + Polynomial.C (c * (T + 1)) * X1 ^ 2 +
        Polynomial.C (d * (T + 1) ^ 2 + e * T) * X1 +
        Polynomial.C (f * (T + 1) ^ 3 + g * T * (T + 1)) =
      Polynomial.C (T ^ 3) * Polynomial.X ^ 3 +
        Polynomial.C (T ^ 3 * (c * (U + 1))) * Polynomial.X ^ 2 +
        Polynomial.C (T ^ 3 * (d * (U + 1) ^ 2 + e * U)) * Polynomial.X +
        Polynomial.C (T ^ 3 * (f * (U + 1) ^ 3 + g * U * (U + 1))) := by
    rw [hX3, ht2, ht1, hc, hd, hfg]
  rw [hL]
  have hfac1 : Polynomial.C (T ^ 3 * (c * (U + 1))) =
      Polynomial.C (T ^ 3) * Polynomial.C (c * (U + 1)) := by rw [Polynomial.C_mul]
  have hfac2 : Polynomial.C (T ^ 3 * (d * (U + 1) ^ 2 + e * U)) =
      Polynomial.C (T ^ 3) * Polynomial.C (d * (U + 1) ^ 2 + e * U) := by
    rw [Polynomial.C_mul]
  have hfac3 : Polynomial.C (T ^ 3 * (f * (U + 1) ^ 3 + g * U * (U + 1))) =
      Polynomial.C (T ^ 3) * Polynomial.C (f * (U + 1) ^ 3 + g * U * (U + 1)) := by
    rw [Polynomial.C_mul]
  rw [hfac1, hfac2, hfac3]
  conv_rhs => rw [mul_add, mul_add, mul_add]
  ring


variable {K : Type*} [Field K]

private abbrev L (K : Type*) [Field K] := LaurentPolynomial K

private def Te : L K := LaurentPolynomial.T 1

private def Ti : L K := LaurentPolynomial.T (-1)

private lemma hTeTi : Te (K := K) * Ti = 1 := by
  change LaurentPolynomial.T (1 : ℤ) * LaurentPolynomial.T (-1) = 1
  rw [← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

private def evalHom (T : L K) : Polynomial K →+* L K :=
  Polynomial.eval₂RingHom LaurentPolynomial.C T

private def mapEval (u : K) (T : L K) : Polynomial (L K) :=
  (family u).map (evalHom T)

private def polyAt (u : K) (T : L K) : Polynomial (L K) :=
  let a : L K := LaurentPolynomial.C (10 + 5 * u)
  let b : L K := LaurentPolynomial.C (-10 - 6 * u)
  let c : L K := LaurentPolynomial.C (3 + u)
  let d : L K := LaurentPolynomial.C (-(827 + 529 * u) / 4)
  let e : L K := LaurentPolynomial.C (816 + 544 * u)
  let f : L K := LaurentPolynomial.C (-(4597 + 2943 * u) / 2)
  let g : L K := LaurentPolynomial.C (9214 + 5882 * u)
  let Xo := Polynomial.X
  let CC : L K →+* Polynomial (L K) := Polynomial.C
  (Xo + CC (a * T + b)) * (Xo + CC (b * T + a)) *
    (Xo ^ 3 + CC (c * (T + 1)) * Xo ^ 2 + CC (d * (T + 1) ^ 2 + e * T) * Xo +
      CC (f * (T + 1) ^ 3 + g * T * (T + 1)))

private lemma mapEval_eq_polyAt (u : K) (T : L K) :
    mapEval u T = polyAt u T := by
  unfold mapEval polyAt family evalHom
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  simp only [Polynomial.coe_eval₂RingHom]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
    Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one]
  try ring
  trace_state
  try ring


private noncomputable def scaleX : Polynomial (L K) →+* Polynomial (L K) :=
  Polynomial.eval₂RingHom Polynomial.C (Polynomial.C Te * Polynomial.X)

private lemma scaleX_polyAt (u : K) :
    scaleX (polyAt u Te) = Polynomial.C (Te ^ 5) * polyAt u Ti := by
  unfold scaleX polyAt
  simp only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_add,
    Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X,
    Polynomial.eval₂_one]
  rw [scale_pair Te Ti hTeTi (LaurentPolynomial.C (10 + 5 * u))
    (LaurentPolynomial.C (-10 - 6 * u))]
  rw [scale_pair Te Ti hTeTi (LaurentPolynomial.C (-10 - 6 * u))
    (LaurentPolynomial.C (10 + 5 * u))]
  rw [scale_cubic Te Ti hTeTi
    (LaurentPolynomial.C (3 + u))
    (LaurentPolynomial.C (-(827 + 529 * u) / 4))
    (LaurentPolynomial.C (816 + 544 * u))
    (LaurentPolynomial.C (-(4597 + 2943 * u) / 2))
    (LaurentPolynomial.C (9214 + 5882 * u))]
  have hC5 : Polynomial.C ((Te : L K) ^ 5) =
      Polynomial.C (Te : L K) * Polynomial.C (Te : L K) *
        Polynomial.C ((Te : L K) ^ 3) := by
    rw [← Polynomial.C_mul, ← Polynomial.C_mul]
    congr 1
    ring
  rw [hC5]
  ring


private lemma coeff_T_mul (n : ℤ) (f : L K) (m : ℤ) :
    (LaurentPolynomial.T n * f).coeff m = f.coeff (m - n) := by
  rw [show m = n + (m - n) by omega,
    show n + (m - n) - n = m - n by omega]
  have hT : (LaurentPolynomial.T n : L K) = AddMonoidAlgebra.single n (1 : K) := rfl
  rw [hT, AddMonoidAlgebra.coeff_single_mul_add]
  simp

private lemma coeff_scaleX (F : Polynomial (L K)) (k : ℕ) :
    (scaleX F).coeff k = F.coeff k * Te ^ k := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq]
      ring
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hscale_C : scaleX (Polynomial.C a) = Polynomial.C a := by
        dsimp [scaleX]
        change Polynomial.eval₂ Polynomial.C (Polynomial.C (Te : L K) * Polynomial.X)
          (Polynomial.C a) = Polynomial.C a
        rw [Polynomial.eval₂_C]
      have hscale_Xpow : scaleX (Polynomial.X ^ n) =
          Polynomial.C ((Te : L K) ^ n) * Polynomial.X ^ n := by
        dsimp [scaleX]
        change Polynomial.eval₂ Polynomial.C (Polynomial.C (Te : L K) * Polynomial.X)
          (Polynomial.X ^ n) = Polynomial.C ((Te : L K) ^ n) * Polynomial.X ^ n
        rw [Polynomial.eval₂_pow, Polynomial.eval₂_X]
        rw [mul_pow, ← map_pow Polynomial.C (Te : L K) n]
      rw [map_mul, hscale_C, hscale_Xpow]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul_X_pow]
      by_cases hkn : k = n
      · subst hkn
        simp [Te]
      · have hne : n ≠ k := fun h => hkn h.symm
        simp [hkn, hne]


private lemma coeff_C_mul_T (a : K) (n m : ℤ) :
    (LaurentPolynomial.C a * LaurentPolynomial.T n).coeff m =
      if n = m then a else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  simp only [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_apply

private lemma coeff_toLaurent_nat (c : Polynomial K) (j : ℕ) :
    (Polynomial.toLaurent c).coeff (j : ℤ) = c.coeff j := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      have hT : Polynomial.toLaurent (Polynomial.X ^ n : Polynomial K) =
          LaurentPolynomial.T (n : ℤ) := Polynomial.toLaurent_X_pow (R := K) n
      rw [map_mul, Polynomial.toLaurent_C, hT]
      rw [Polynomial.coeff_C_mul_X_pow, coeff_C_mul_T]
      by_cases hnj : n = j
      · subst hnj
        simp
      · have hne_int : (n : ℤ) ≠ (j : ℤ) := by omega
        have hjn : j ≠ n := fun h => hnj h.symm
        simp [hjn, hne_int]

private lemma coeff_evalHom_Ti_neg (c : Polynomial K) (j : ℕ) :
    (evalHom Ti c).coeff (-(j : ℤ)) = c.coeff j := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, Polynomial.coeff_add]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      dsimp [evalHom]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hTin : (Ti : L K) ^ n = LaurentPolynomial.T (-(n : ℤ)) := by
        dsimp [Ti]
        rw [LaurentPolynomial.T_pow]
        norm_num
      rw [hTin]
      rw [Polynomial.coeff_C_mul_X_pow, coeff_C_mul_T]
      by_cases hnj : n = j
      · subst hnj
        simp
      · have hne_int : -(n : ℤ) ≠ -(j : ℤ) := by omega
        have hjn : j ≠ n := fun h => hnj h.symm
        simp [hjn, hne_int]

private lemma coeff_evalHom_Ti_pos (c : Polynomial K) {m : ℤ} (hm : 0 < m) :
    (evalHom Ti c).coeff m = 0 := by
  induction c using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, add_zero]
  | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      dsimp [evalHom]
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_pow,
        Polynomial.eval₂_C, Polynomial.eval₂_X]
      have hTin : (Ti : L K) ^ n = LaurentPolynomial.T (-(n : ℤ)) := by
        dsimp [Ti]
        rw [LaurentPolynomial.T_pow]
        norm_num
      rw [hTin, coeff_C_mul_T]
      have hmne : -(n : ℤ) ≠ m := by omega
      simp [hmne]


private lemma evalHom_Te_eq_toLaurent :
    evalHom (K := K) Te = (Polynomial.toLaurent : Polynomial K →+* L K) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [evalHom]
  · simp [evalHom, Te]

private lemma scale_identity_pow (u : K) (e : ℕ) :
    scaleX (mapEval u Te ^ e) =
      Polynomial.C ((Te : L K) ^ (5 * e)) * (mapEval u Ti ^ e) := by
  have hTe : mapEval u Te = polyAt u Te := mapEval_eq_polyAt u Te
  have hTi : mapEval u Ti = polyAt u Ti := mapEval_eq_polyAt u Ti
  rw [hTe, hTi]
  calc scaleX (polyAt u Te ^ e)
      = (scaleX (polyAt u Te)) ^ e := by rw [map_pow]
    _ = (Polynomial.C ((Te : L K) ^ 5) * polyAt u Ti) ^ e := by rw [scaleX_polyAt u]
    _ = (Polynomial.C ((Te : L K) ^ 5)) ^ e * (polyAt u Ti) ^ e := by rw [mul_pow]
    _ = Polynomial.C (((Te : L K) ^ 5) ^ e) * polyAt u Ti ^ e := by
        rw [← map_pow Polynomial.C ((Te : L K) ^ 5) e]
    _ = Polynomial.C ((Te : L K) ^ (5 * e)) * polyAt u Ti ^ e := by
        congr 2
        rw [← pow_mul]

private lemma T_pow_nat (n : ℕ) :
    (Te (K := K)) ^ n = LaurentPolynomial.T (n : ℤ) := by
  dsimp [Te]
  rw [LaurentPolynomial.T_pow]
  norm_num

private lemma hasse_target (u : K) (hu : u ^ 2 = u + 4)
    (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (k : ℕ) :
    let e := (p - 1) / 2
    let d := 5 * e
    let c := (family u ^ e).coeff k
    (∀ j : ℕ, d < j + k → c.coeff j = 0) ∧
      ∀ j : ℕ, j + k ≤ d → c.coeff j = c.coeff (d - k - j) := by
  intro e d c
  have hU : mapEval u Te ^ e = (family u ^ e).map Polynomial.toLaurent := by
    rw [mapEval, evalHom_Te_eq_toLaurent]
    rw [← Polynomial.map_pow]
  have hV : mapEval u Ti ^ e = (family u ^ e).map (evalHom Ti) := by
    rw [mapEval, ← Polynomial.map_pow]
  have hcU : (mapEval u Te ^ e).coeff k = Polynomial.toLaurent c := by
    dsimp [c]
    rw [hU, Polynomial.coeff_map]
  have hcV : (mapEval u Ti ^ e).coeff k = evalHom Ti c := by
    dsimp [c]
    rw [hV, Polynomial.coeff_map]
  have hrel : Polynomial.toLaurent c * Te ^ k =
      Te ^ (5 * e) * evalHom Ti c := by
    have h := congrArg (fun P : Polynomial (L K) => P.coeff k)
      (scale_identity_pow u e)
    rw [coeff_scaleX, hcU] at h
    rw [Polynomial.coeff_C_mul, hcV] at h
    exact h
  have hTk : (Te : L K) ^ k = LaurentPolynomial.T (k : ℤ) := T_pow_nat k
  have hTd : (Te : L K) ^ (5 * e) = LaurentPolynomial.T ((5 * e : ℕ) : ℤ) :=
    T_pow_nat (5 * e)
  rw [hTk, hTd] at hrel
  have hleft_eq : ∀ j : ℕ,
      ((j : ℤ) + (k : ℤ)) - (k : ℤ) = (j : ℤ) := by intro j; ring
  have hcoef_eq : ∀ j : ℕ,
      c.coeff j = (evalHom Ti c).coeff ((j : ℤ) + (k : ℤ) - ((5 * e : ℕ) : ℤ)) := by
    intro j
    have h := congrArg (fun f : L K => f.coeff ((j : ℤ) + (k : ℤ))) hrel
    rw [show Polynomial.toLaurent c * LaurentPolynomial.T (k : ℤ) =
          LaurentPolynomial.T (k : ℤ) * Polynomial.toLaurent c by
          rw [LaurentPolynomial.T_mul]] at h
    rw [coeff_T_mul, coeff_T_mul] at h
    rw [hleft_eq j, coeff_toLaurent_nat] at h
    exact h
  constructor
  · intro j hjk
    rw [hcoef_eq j]
    apply coeff_evalHom_Ti_pos
    have hnat : (5 * e : ℤ) < (j : ℤ) + (k : ℤ) := by
      exact_mod_cast hjk
    omega
  · intro j hjk
    rw [hcoef_eq j]
    let r : ℕ := d - k - j
    have hr : d = j + k + r := by dsimp [r, d]; omega
    have harg : (j : ℤ) + (k : ℤ) - ((5 * e : ℕ) : ℤ) = -(r : ℤ) := by
      have hdint : ((5 * e : ℕ) : ℤ) = (d : ℤ) := by rfl
      have hrint : (d : ℤ) = (j : ℤ) + (k : ℤ) + (r : ℤ) := by exact_mod_cast hr
      omega
    rw [harg]
    have := coeff_evalHom_Ti_neg c r
    rwa [show d - k - j = r by rfl]

theorem solution (p : ℕ) (hp : p.Prime)
    (h2 : p ≠ 2) (h17 : p ≠ 17) {K : Type*} [Field K] [CharP K p]
    (u : K) (hu : u^2 = u + 4) (k : ℕ) :
    let d := 5*((p-1)/2)
    let c := (family u ^ ((p-1)/2)).coeff k
    (∀ j : ℕ, d < j+k → c.coeff j = 0) ∧
    ∀ j : ℕ, j+k ≤ d → c.coeff j = c.coeff (d-k-j) := by
  exact hasse_target u hu p hp h2 k
