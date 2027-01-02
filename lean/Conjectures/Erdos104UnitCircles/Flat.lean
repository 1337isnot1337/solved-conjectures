import Conjectures.Erdos104UnitCircles.Obstruction
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Local additive relations

`LocalAddition F` is the second alternative in the theorem of Raz, Sharir and de Zeeuw: away from a
lower-dimensional part of the surface `F = 0`, the surface is locally the graph of addition after
analytic changes of the three coordinates. We show that it forces `F ∣ flatPoly F`.
-/

open MvPolynomial Filter Topology

namespace Erdos104UnitCircles

/-- The surface `F = 0` is locally given by `φ₀(x) + φ₁(y) + φ₂(z) = 0`, with one-to-one analytic
functions that have analytic inverses, near each of its points outside the zero set of a polynomial
`B` that is not a multiple of `F`. -/
def LocalAddition (F : MvPolynomial (Fin 3) ℂ) : Prop :=
  ∃ B : MvPolynomial (Fin 3) ℂ, ¬ F ∣ B ∧ ∀ v : Fin 3 → ℂ, eval v F = 0 → eval v B ≠ 0 →
    ∃ (D : Fin 3 → Set ℂ) (φ ψ : Fin 3 → ℂ → ℂ),
      (∀ i, IsOpen (D i) ∧ v i ∈ D i ∧ AnalyticOnNhd ℂ (φ i) (D i) ∧
        AnalyticOnNhd ℂ (ψ i) (φ i '' D i) ∧ ∀ x ∈ D i, ψ i (φ i x) = x) ∧
      ∀ x : Fin 3 → ℂ, (∀ i, x i ∈ D i) →
        (eval x F = 0 ↔ φ 0 (x 0) + φ 1 (x 1) + φ 2 (x 2) = 0)

lemma totalDegree_pderiv_lt {σ R : Type*} [CommRing R] (i : σ)
    (F : MvPolynomial σ R) (h : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  classical
  obtain ⟨m, hm, hmd⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun s : σ →₀ ℕ => s.sum fun _ e => e)
  have hlt : ∀ m ∈ (pderiv i F).support, m + Finsupp.single i 1 ∈ F.support := by
    intro m hm
    rw [mem_support_iff] at hm ⊢
    intro h0
    apply hm
    rw [coeff_pderiv, h0, zero_mul]
  have h1 := le_totalDegree (hlt m hm)
  have h2 : (pderiv i F).totalDegree = m.sum fun _ e => e := hmd
  rw [h2]
  rw [Finsupp.sum_add_index' (by simp) (by simp)] at h1
  simp at h1
  omega

lemma not_dvd_pderiv {σ R : Type*} [CommRing R] [IsDomain R] (i : σ)
    (F : MvPolynomial σ R) (h : pderiv i F ≠ 0) : ¬ F ∣ pderiv i F := by
  rintro ⟨G, hG⟩
  have h1 := totalDegree_pderiv_lt i F h
  have hF : F ≠ 0 := by rintro rfl; simp at h
  have hG0 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact h hG
  rw [hG, totalDegree_mul_of_isDomain hF hG0] at h1
  omega

/-- A nonzero polynomial function vanishing on an irreducible hypersurface is a multiple. -/
lemma dvd_of_vanish {σ K : Type*} [Finite σ] [Field K] [IsAlgClosed K] {F P : MvPolynomial σ K}
    (hF : Irreducible F) (h : ∀ v, eval v F = 0 → eval v P = 0) : F ∣ P := by
  have h1 : P ∈ vanishingIdeal K (zeroLocus K (Ideal.span {F})) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    rw [mem_zeroLocus_iff] at hx
    have := hx F (Ideal.mem_span_singleton_self F)
    rw [aeval_eq_eval] at this ⊢
    exact h x this
  have : (Ideal.span {F}).IsPrime :=
    (Ideal.span_singleton_prime hF.ne_zero).mpr hF.prime
  rw [IsPrime.vanishingIdeal_zeroLocus] at h1
  exact Ideal.mem_span_singleton.mp h1

/-- The chain rule along a curve. -/
lemma hasDerivAt_eval {c : ℂ → Fin 3 → ℂ} {c' : Fin 3 → ℂ} {s : ℂ}
    (hc : ∀ i, HasDerivAt (fun u => c u i) (c' i) s) (h : MvPolynomial (Fin 3) ℂ) :
    HasDerivAt (fun u => eval (c u) h) (eval (c s) (pderiv 0 h) * c' 0
      + eval (c s) (pderiv 1 h) * c' 1 + eval (c s) (pderiv 2 h) * c' 2) s := by
  induction h using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s a
  | add p q hp hq =>
    simp only [map_add]
    exact (hp.add hq).congr_deriv (by ring)
  | mul_X p i hp =>
    simp only [map_mul, eval_X]
    refine (hp.mul (hc i)).congr_deriv ?_
    simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, map_add, map_mul, eval_X]
    fin_cases i <;> simp <;> ring

/-- A local additive relation makes the flatness polynomial vanish at the point. -/
lemma flat_at_point (F : MvPolynomial (Fin 3) ℂ) (v : Fin 3 → ℂ) (hv : eval v F = 0)
    (hS : eval v (gradProd F) ≠ 0) (D : Fin 3 → Set ℂ) (φ ψ : Fin 3 → ℂ → ℂ)
    (hD : ∀ i, IsOpen (D i) ∧ v i ∈ D i ∧ AnalyticOnNhd ℂ (φ i) (D i) ∧
        AnalyticOnNhd ℂ (ψ i) (φ i '' D i) ∧ ∀ x ∈ D i, ψ i (φ i x) = x)
    (hrel : ∀ x : Fin 3 → ℂ, (∀ i, x i ∈ D i) →
        (eval x F = 0 ↔ φ 0 (x 0) + φ 1 (x 1) + φ 2 (x 2) = 0)) :
    eval v (flatPoly F) = 0 := by
  -- derivatives of the coordinate changes do not vanish
  have hφ : ∀ i, ∀ x ∈ D i, HasDerivAt (φ i) (deriv (φ i) x) x := fun i x hx =>
    ((hD i).2.2.1 x hx).differentiableAt.hasDerivAt
  have hφ2 : ∀ i, ∀ x ∈ D i, HasDerivAt (deriv (φ i)) (deriv (deriv (φ i)) x) x := fun i x hx =>
    ((hD i).2.2.1 x hx).deriv.differentiableAt.hasDerivAt
  have hinv : ∀ i, ∀ x ∈ D i, deriv (ψ i) (φ i x) * deriv (φ i) x = 1 := by
    intro i x hx
    have h1 : HasDerivAt (ψ i) (deriv (ψ i) (φ i x)) (φ i x) :=
      ((hD i).2.2.2.1 _ ⟨x, hx, rfl⟩).differentiableAt.hasDerivAt
    have h2 := h1.comp x (hφ i x hx)
    have h3 : (ψ i ∘ φ i) =ᶠ[𝓝 x] id :=
      (hD i).1.eventually_mem hx |>.mono fun y hy => (hD i).2.2.2.2 y hy
    exact h2.unique ((hasDerivAt_id x).congr_of_eventuallyEq h3)
  have hne : ∀ i, ∀ x ∈ D i, deriv (φ i) x ≠ 0 := fun i x hx h => by
    have := hinv i x hx; rw [h, mul_zero] at this; exact zero_ne_one this
  have himg : φ 2 '' D 2 ∈ 𝓝 (φ 2 (v 2)) := by
    have hs : HasStrictDerivAt (φ 2) (deriv (φ 2) (v 2)) (v 2) :=
      ((hD 2).2.2.1 _ (hD 2).2.1).hasStrictDerivAt
    have := hs.map_nhds_eq (hne 2 _ (hD 2).2.1)
    rw [← this]
    exact image_mem_map ((hD 2).1.mem_nhds (hD 2).2.1)
  have hv0 := (hrel v fun i => (hD i).2.1).mp hv
  set w : ℂ × ℂ → ℂ := fun p => -φ 0 p.1 - φ 1 p.2 with hw
  have hw0 : w (v 0, v 1) = φ 2 (v 2) := by simp only [hw]; linear_combination -hv0
  set X : ℂ × ℂ → Fin 3 → ℂ := fun p => ![p.1, p.2, ψ 2 (w p)] with hX
  have hXv : X (v 0, v 1) = v := by
    ext i; fin_cases i <;> simp only [hX]
    · rfl
    · rfl
    · change ψ 2 (w (v 0, v 1)) = v 2
      rw [hw0]; exact (hD 2).2.2.2.2 _ (hD 2).2.1
  have hwc : ContinuousAt w (v 0, v 1) := by
    apply ContinuousAt.sub
    · exact ((hφ 0 _ (hD 0).2.1).continuousAt.comp (x := (v 0, v 1)) continuousAt_fst).neg
    · exact (hφ 1 _ (hD 1).2.1).continuousAt.comp (x := (v 0, v 1)) continuousAt_snd
  have hXc : ContinuousAt X (v 0, v 1) := by
    refine continuousAt_pi.mpr fun i => ?_
    fin_cases i
    · exact continuousAt_fst
    · exact continuousAt_snd
    · refine ContinuousAt.comp (g := ψ 2) ?_ hwc
      rw [hw0]
      exact ((hD 2).2.2.2.1 _ ⟨_, (hD 2).2.1, rfl⟩).continuousAt
  have hSc : ∀ᶠ p in 𝓝 (v 0, v 1), eval (X p) (gradProd F) ≠ 0 := by
    have h1 : ContinuousAt (fun p => eval (X p) (gradProd F)) (v 0, v 1) :=
      (MvPolynomial.continuous_eval (gradProd F)).continuousAt.comp hXc
    apply h1.eventually_ne
    rw [hXv]; exact hS
  have hall : ∀ᶠ p in 𝓝 (v 0, v 1), p.1 ∈ D 0 ∧ p.2 ∈ D 1 ∧ w p ∈ φ 2 '' D 2 ∧
      eval (X p) (gradProd F) ≠ 0 := by
    have h0 : ∀ᶠ p in 𝓝 (v 0, v 1), p.1 ∈ D 0 :=
      continuousAt_fst.eventually ((hD 0).1.mem_nhds (hD 0).2.1)
    have h1 : ∀ᶠ p in 𝓝 (v 0, v 1), p.2 ∈ D 1 :=
      continuousAt_snd.eventually ((hD 1).1.mem_nhds (hD 1).2.1)
    have h2 : ∀ᶠ p in 𝓝 (v 0, v 1), w p ∈ φ 2 '' D 2 :=
      hwc.eventually (by rw [hw0]; exact himg)
    filter_upwards [h0, h1, h2, hSc] with p a b c d using ⟨a, b, c, d⟩
  rw [nhds_prod_eq] at hall
  obtain ⟨P0, hP0, P1, hP1, hPP⟩ := Filter.eventually_prod_iff.mp hall
  obtain ⟨U0, hU0, oU0, mU0⟩ := eventually_nhds_iff.mp hP0
  obtain ⟨U1, hU1, oU1, mU1⟩ := eventually_nhds_iff.mp hP1
  have hU : ∀ x ∈ U0, ∀ y ∈ U1, x ∈ D 0 ∧ y ∈ D 1 ∧ w (x, y) ∈ φ 2 '' D 2 ∧
      eval (X (x, y)) (gradProd F) ≠ 0 := fun x hx y hy => hPP (hU0 x hx) (hU1 y hy)
  have hG : ∀ x ∈ U0, ∀ y ∈ U1, ψ 2 (w (x, y)) ∈ D 2 ∧ φ 2 (ψ 2 (w (x, y))) = w (x, y) := by
    intro x hx y hy
    obtain ⟨z, hz, hzw⟩ := (hU x hx y hy).2.2.1
    rw [← hzw, (hD 2).2.2.2.2 z hz]; exact ⟨hz, rfl⟩
  have hFX : ∀ x ∈ U0, ∀ y ∈ U1, eval (X (x, y)) F = 0 := by
    intro x hx y hy
    refine (hrel _ ?_).mpr ?_
    · intro i; fin_cases i
      · exact (hU x hx y hy).1
      · exact (hU x hx y hy).2.1
      · exact (hG x hx y hy).1
    · change φ 0 x + φ 1 y + φ 2 (ψ 2 (w (x, y))) = 0
      rw [(hG x hx y hy).2]; simp only [hw]; ring
  -- partial derivatives of the graph
  have dX0 : ∀ x ∈ U0, ∀ y ∈ U1, ∀ i, HasDerivAt (fun u => X (u, y) i)
      ((![1, 0, -(deriv (ψ 2) (w (x, y)) * deriv (φ 0) x)] : Fin 3 → ℂ) i) x := by
    intro x hx y hy i
    fin_cases i
    · exact hasDerivAt_id x
    · exact hasDerivAt_const x y
    · have h1 : HasDerivAt (fun u => w (u, y)) (-deriv (φ 0) x) x :=
        ((hφ 0 x (hU x hx y hy).1).neg.sub_const (φ 1 y)).congr_of_eventuallyEq
          (Eventually.of_forall fun u => rfl)
      have h2 : HasDerivAt (ψ 2) (deriv (ψ 2) (w (x, y))) (w (x, y)) :=
        ((hD 2).2.2.2.1 _ (hU x hx y hy).2.2.1).differentiableAt.hasDerivAt
      exact (HasDerivAt.comp x h2 h1).congr_deriv (by simp)
  have dX1 : ∀ x ∈ U0, ∀ y ∈ U1, ∀ i, HasDerivAt (fun u => X (x, u) i)
      ((![0, 1, -(deriv (ψ 2) (w (x, y)) * deriv (φ 1) y)] : Fin 3 → ℂ) i) y := by
    intro x hx y hy i
    fin_cases i
    · exact hasDerivAt_const y x
    · exact hasDerivAt_id y
    · have h1 : HasDerivAt (fun u => w (x, u)) (-deriv (φ 1) y) y :=
        (hφ 1 y (hU x hx y hy).2.1).const_sub (-φ 0 x)
      have h2 : HasDerivAt (ψ 2) (deriv (ψ 2) (w (x, y))) (w (x, y)) :=
        ((hD 2).2.2.2.1 _ (hU x hx y hy).2.2.1).differentiableAt.hasDerivAt
      exact (HasDerivAt.comp y h2 h1).congr_deriv (by simp)
  have hψφ : ∀ x ∈ U0, ∀ y ∈ U1,
      deriv (ψ 2) (w (x, y)) * deriv (φ 2) (ψ 2 (w (x, y))) = 1 := by
    intro x hx y hy
    have := hinv 2 _ (hG x hx y hy).1
    rwa [(hG x hx y hy).2] at this
  have hE0 : ∀ x ∈ U0, ∀ y ∈ U1, eval (X (x, y)) (pderiv 0 F) * deriv (φ 2) (ψ 2 (w (x, y)))
      = eval (X (x, y)) (pderiv 2 F) * deriv (φ 0) x := by
    intro x hx y hy
    have h1 := hasDerivAt_eval (dX0 x hx y hy) F
    have h2 : (fun u => eval (X (u, y)) F) =ᶠ[𝓝 x] fun _ => 0 :=
      (oU0.eventually_mem hx).mono fun u hu => hFX u hu y hy
    have h3 := h1.unique ((hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq h2)
    simp at h3
    linear_combination deriv (φ 2) (ψ 2 (w (x, y))) * h3
      + eval (X (x, y)) (pderiv 2 F) * deriv (φ 0) x * hψφ x hx y hy
  have hE1 : ∀ x ∈ U0, ∀ y ∈ U1, eval (X (x, y)) (pderiv 1 F) * deriv (φ 2) (ψ 2 (w (x, y)))
      = eval (X (x, y)) (pderiv 2 F) * deriv (φ 1) y := by
    intro x hx y hy
    have h1 := hasDerivAt_eval (dX1 x hx y hy) F
    have h2 : (fun u => eval (X (x, u)) F) =ᶠ[𝓝 y] fun _ => 0 :=
      (oU1.eventually_mem hy).mono fun u hu => hFX x hx u hu
    have h3 := h1.unique ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq h2)
    simp at h3
    linear_combination deriv (φ 2) (ψ 2 (w (x, y))) * h3
      + eval (X (x, y)) (pderiv 2 F) * deriv (φ 1) y * hψφ x hx y hy
  -- the logarithmic derivative depends only on the first coordinate
  have hN : ∀ x ∈ U0, ∀ y ∈ U1, eval (X (x, y)) (logNum F) * deriv (φ 0) x
      = eval (X (x, y)) (gradProd F) * deriv (deriv (φ 0)) x := by
    intro x hx y hy
    have hz := (hG x hx y hy).1
    have q0 := hE0 x hx y hy
    have q1 := hE1 x hx y hy
    have hi := hψφ x hx y hy
    have d2x : HasDerivAt (fun u => deriv (φ 2) (ψ 2 (w (u, y)))) _ x :=
      HasDerivAt.comp x (hφ2 2 _ hz) (dX0 x hx y hy 2)
    have d2y : HasDerivAt (fun u => deriv (φ 2) (ψ 2 (w (x, u)))) _ y :=
      HasDerivAt.comp y (hφ2 2 _ hz) (dX1 x hx y hy 2)
    have l0 := (hasDerivAt_eval (dX0 x hx y hy) (pderiv 0 F)).mul d2x
    have r0 := (hasDerivAt_eval (dX0 x hx y hy) (pderiv 2 F)).mul (hφ2 0 x (hU x hx y hy).1)
    have l1 := (hasDerivAt_eval (dX1 x hx y hy) (pderiv 0 F)).mul d2y
    have r1 := (hasDerivAt_eval (dX1 x hx y hy) (pderiv 2 F)).mul_const (deriv (φ 0) x)
    have e0 := l0.unique (r0.congr_of_eventuallyEq
      ((oU0.eventually_mem hx).mono fun u hu => hE0 u hu y hy))
    have e1 := l1.unique (r1.congr_of_eventuallyEq
      ((oU1.eventually_mem hy).mono fun u hu => hE0 x hx u hu))
    simp at e0 e1
    have hp : deriv (φ 2) (ψ 2 (w (x, y))) ≠ 0 := hne 2 _ hz
    apply mul_right_cancel₀ hp
    simp only [logNum, along2, gradProd, map_mul, map_sub]
    set ψ' := deriv (ψ 2) (w (x, y))
    set p2 := deriv (φ 2) (ψ 2 (w (x, y)))
    set p0 := deriv (φ 0) x
    set p1 := deriv (φ 1) y
    set f0 := eval (X (x, y)) (pderiv 0 F)
    set f1 := eval (X (x, y)) (pderiv 1 F)
    set f2 := eval (X (x, y)) (pderiv 2 F)
    set p22 := deriv (deriv (φ 2)) (ψ 2 (w (x, y)))
    have hx0 : f1 * p0 - f0 * p1 = 0 := by
      linear_combination ψ' * (p0 * q1 - p1 * q0) - (f1 * p0 - f0 * p1) * hi
    linear_combination f2 * p0 * (f1 * e0 - f0 * e1)
      + f2 * p0 * ψ' * (eval (X (x, y)) (pderiv 2 (pderiv 0 F)) * p2 + f0 * p22
        - eval (X (x, y)) (pderiv 2 (pderiv 2 F)) * p0) * hx0
      - (p0 * (f1 * eval (X (x, y)) (pderiv 0 (pderiv 2 F))
        - f0 * eval (X (x, y)) (pderiv 1 (pderiv 2 F)))
        + f1 * f2 * deriv (deriv (φ 0)) x) * q0
  have hv0' : v 0 ∈ U0 := mU0
  have hv1' : v 1 ∈ U1 := mU1
  have d1 := (hasDerivAt_eval (dX1 _ hv0' _ hv1') (logNum F)).mul_const (deriv (φ 0) (v 0))
  have d2 := (hasDerivAt_eval (dX1 _ hv0' _ hv1') (gradProd F)).mul_const
    (deriv (deriv (φ 0)) (v 0))
  have e := d1.unique (d2.congr_of_eventuallyEq
    ((oU1.eventually_mem hv1').mono fun u hu => hN _ hv0' u hu))
  have hN0 := hN _ hv0' _ hv1'
  have q1 := hE1 _ hv0' _ hv1'
  have hi := hψφ _ hv0' _ hv1'
  rw [hXv] at e hN0 q1
  simp at e
  have hp0 : deriv (φ 0) (v 0) ≠ 0 := hne 0 _ (hD 0).2.1
  apply mul_right_cancel₀ hp0
  rw [zero_mul]
  simp only [flatPoly, along0, map_mul, map_sub]
  have hf : eval v (pderiv 2 F) * (deriv (ψ 2) (w (v 0, v 1)) * deriv (φ 1) (v 1))
      = eval v (pderiv 1 F) := by
    linear_combination -deriv (ψ 2) (w (v 0, v 1)) * q1 + eval v (pderiv 1 F) * hi
  linear_combination (eval v (gradProd F) * eval v (pderiv 2 F)) * e
    + (eval v (gradProd F) * (eval v (pderiv 2 (logNum F)) * deriv (φ 0) (v 0)
      - eval v (pderiv 2 (gradProd F)) * deriv (deriv (φ 0)) (v 0))) * hf
    - (eval v (pderiv 2 F) * eval v (pderiv 1 (gradProd F))
      - eval v (pderiv 1 F) * eval v (pderiv 2 (gradProd F))) * hN0

/-- A local additive relation forces divisibility of the flatness polynomial. -/
theorem LocalAddition.dvd {F : MvPolynomial (Fin 3) ℂ} (h : LocalAddition F)
    (hF : Irreducible F) (hd : ∀ i, pderiv i F ≠ 0) : F ∣ flatPoly F := by
  obtain ⟨B, hB, hloc⟩ := h
  have h1 : F ∣ flatPoly F * (gradProd F * B) := by
    refine dvd_of_vanish hF fun v hv => ?_
    simp only [map_mul (eval v)]
    by_cases hS : eval v (gradProd F) = 0
    · rw [hS]; ring
    by_cases hb : eval v B = 0
    · rw [hb]; ring
    obtain ⟨D, φ, ψ, hD, hrel⟩ := hloc v hv hb
    rw [flat_at_point F v hv hS D φ ψ hD hrel, zero_mul]
  have hp := hF.prime
  rcases hp.dvd_or_dvd h1 with h | h
  · exact h
  rcases hp.dvd_or_dvd h with h | h
  · exfalso
    rcases hp.dvd_or_dvd h with h | h
    · rcases hp.dvd_or_dvd h with h | h
      · exact not_dvd_pderiv 0 F (hd 0) h
      · exact not_dvd_pderiv 1 F (hd 1) h
    · exact not_dvd_pderiv 2 F (hd 2) h
  · exact absurd h hB

end Erdos104UnitCircles
