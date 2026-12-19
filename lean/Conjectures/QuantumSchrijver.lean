import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Quantum Schrijver and Bethe inequalities (`results/quantum-schrijver`)

* `mixedDisc A` is the coefficient of `z 0 ⋯ z (n-1)` in `det (∑ i, z i • A i)` (formal
  `MvPolynomial`), with the permutation expansion `mixedDisc_eq`.
* `betheM A` is `sup_{Q ∈ 𝒬_n} ∑ i, tr[Q_i log A_i + h(Q_i)]`, `h(x) = -x log x + (1-x) log (1-x)`,
  with matrix functions given by Mathlib's continuous functional calculus `cfc`.
* `problem83_counterexample`, `problem83_unbounded`: unconditional refutation of the proposed upper
  bound `D(A) ≤ 2^(n/2) exp M(A)` (Problem 8.3) for `n = 2` only.  This is the `n = 2` part of
  Theorem 3 without its trace-one normalization (the matrices `ceA ε` have trace `1 + ε`); the
  cases `n ≥ 3` and the trace-one version of Theorem 3 are not formalized.
* `quantum_schrijver_bounds_of_AOG`: Theorem 1 (Eriksson's Conjecture 1.1, (7) and (8)) for all
  `n`, conditional on the explicitly stated published Anari–Oveis Gharan inequality `AOGPairing`.
-/

namespace QuantumSchrijver
open Matrix Finset
open scoped ComplexOrder

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The pencil `∑ i, z i • A i` with formal variables `z i`. -/
noncomputable def pencil {n : ℕ} (A : Fin n → Mat n) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
  ∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) • (A i).map MvPolynomial.C

/-- The mixed discriminant: the coefficient of `z 0 * ⋯ * z (n-1)` in `det (∑ i, z i • A i)`. -/
noncomputable def mixedDisc {n : ℕ} (A : Fin n → Mat n) : ℂ :=
  (pencil A).det.coeff (∑ i : Fin n, Finsupp.single i 1)

/-- Column multilinearity of the determinant. -/
theorem det_of_sum_cols {R : Type*} [CommRing R] {m : ℕ} {ι : Type*} [DecidableEq ι]
    (S : Fin m → Finset ι) (F : Fin m → ι → Fin m → R) :
    det (Matrix.of fun r j => ∑ e ∈ S j, F j e r) =
      ∑ f ∈ Fintype.piFinset S, det (Matrix.of fun r j => F j (f j) r) := by
  simp_rw [det_apply', Matrix.of_apply]
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_single_eq_iff {m : ℕ} (h : Fin m → Fin m) :
    (∑ j, Finsupp.single (h j) (1 : ℕ)) = ∑ i, Finsupp.single i 1 ↔ Function.Bijective h := by
  constructor
  · intro hs
    have hsurj : Function.Surjective h := by
      intro i
      have := congrArg (fun s => s i) hs
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply] at this
      rw [Finset.sum_ite_eq'] at this
      simp only [Finset.mem_univ, ite_true] at this
      by_contra hne
      push Not at hne
      rw [Finset.sum_eq_zero (fun j _ => by simp [hne j])] at this
      exact zero_ne_one this
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  · intro hb
    exact Equiv.sum_comp (Equiv.ofBijective h hb) (fun i => Finsupp.single i 1)

theorem mixedDisc_eq {n : ℕ} (A : Fin n → Mat n) :
    mixedDisc A = ∑ σ : Equiv.Perm (Fin n), det (Matrix.of fun r j => A (σ j) r j) := by
  classical
  have hM : pencil A =
      Matrix.of fun r j => ∑ i ∈ (univ : Finset (Fin n)),
          (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) * MvPolynomial.C (A i r j) := by
    ext r j
    rw [pencil, Matrix.sum_apply]
    simp [Matrix.smul_apply]
  have hE := det_of_sum_cols (fun _ => (univ : Finset (Fin n)))
    (fun j i r => (MvPolynomial.X i : MvPolynomial (Fin n) ℂ) * MvPolynomial.C (A i r j))
  beta_reduce at hE
  unfold mixedDisc
  rw [hM, hE]
  have hterm : ∀ f : Fin n → Fin n,
      det (Matrix.of fun r j => (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℂ) *
        MvPolynomial.C (A (f j) r j)) =
      MvPolynomial.monomial (∑ j, Finsupp.single (f j) 1)
        (det (Matrix.of fun r j => A (f j) r j)) := by
    intro f
    have h1 := det_mul_row (fun j => (MvPolynomial.X (f j) : MvPolynomial (Fin n) ℂ))
      (Matrix.of fun r j => MvPolynomial.C (A (f j) r j))
    simp only [Matrix.of_apply] at h1
    rw [h1]
    rw [MvPolynomial.monomial_sum_index]
    have : (Matrix.of fun r j => (MvPolynomial.C (A (f j) r j) : MvPolynomial (Fin n) ℂ)) =
        (Matrix.of fun r j => A (f j) r j).map MvPolynomial.C := by ext; simp
    rw [this, show ((Matrix.of fun r j => A (f j) r j).map MvPolynomial.C).det =
      (MvPolynomial.C (Matrix.of fun r j => A (f j) r j).det : MvPolynomial (Fin n) ℂ) from by
        rw [RingHom.map_det]; rfl, mul_comm]
    rfl
  simp_rw [hterm]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial, sum_single_eq_iff]
  rw [← Finset.sum_filter]
  simp only [Fintype.piFinset_univ]
  symm
  refine Finset.sum_bij (fun σ _ => ⇑σ) (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.bijective⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h; exact Equiv.ext (congrFun h)
  · intro f hf
    simp only [Finset.mem_filter] at hf
    exact ⟨Equiv.ofBijective f hf.2, Finset.mem_univ _, rfl⟩


/-! ## The variational quantity `M` -/

/-- Density matrices: positive semidefinite with trace one. -/
def IsDensity {n : ℕ} (P : Mat n) : Prop := P.PosSemidef ∧ P.trace = 1

/-- `𝒬_n`: tuples of `n` density matrices summing to the identity. -/
def Qset (n : ℕ) : Set (Fin n → Mat n) := {Q | (∀ i, IsDensity (Q i)) ∧ ∑ i, Q i = 1}

/-- `h(x) = -x log x + (1-x) log (1-x)` (with Mathlib's `Real.log 0 = 0`, so `0 log 0 = 0`). -/
noncomputable def hEnt (x : ℝ) : ℝ := -(x * Real.log x) + (1 - x) * Real.log (1 - x)

/-- `f(X,P) = tr[P log X + h(P)]`, functional calculus throughout. -/
noncomputable def betheTerm {n : ℕ} (X P : Mat n) : ℝ :=
  (P * cfc Real.log X + cfc hEnt P).trace.re

/-- The quantum Bethe objective `∑ i, f(A i, Q i)`. -/
noncomputable def betheSum {n : ℕ} (A Q : Fin n → Mat n) : ℝ := ∑ i, betheTerm (A i) (Q i)

/-- `M(A) = max_{Q ∈ 𝒬_n} ∑ i, f(A i, Q i)` (as a supremum). -/
noncomputable def betheM {n : ℕ} (A : Fin n → Mat n) : ℝ := sSup (betheSum A '' Qset n)

lemma contOn {n : ℕ} (f : ℝ → ℝ) (X : Mat n) : ContinuousOn f (spectrum ℝ X) :=
  finite_real_spectrum.continuousOn f

lemma contOnImage {n : ℕ} (f g : ℝ → ℝ) (X : Mat n) : ContinuousOn f (g '' spectrum ℝ X) :=
  (finite_real_spectrum.image g).continuousOn f

lemma hEnt_one_sub (x : ℝ) : hEnt (1 - x) = -hEnt x := by
  unfold hEnt; rw [sub_sub_cancel]; ring

/-- Functional calculus for an idempotent self-adjoint 2×2 matrix. -/
lemma spectrum_idem {P : Mat 2} (hP : P * P = P) : spectrum ℝ P ⊆ {0, 1} := by
  intro x hx
  have h := spectrum.subset_polynomial_aeval P (Polynomial.X ^ 2 - Polynomial.X) ⟨x, hx, rfl⟩
  have h0 : Polynomial.aeval P (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℝ) = 0 := by
    simp [sq, hP]
  rw [h0, spectrum.zero_eq] at h
  have h' : x ^ 2 - x = 0 := by simpa using h
  have : x * (x - 1) = 0 := by rw [← h']; ring
  rcases mul_eq_zero.mp this with h0 | h1
  · left; exact h0
  · right; simp only [Set.mem_singleton_iff]; linarith

lemma cfc_proj (g : ℝ → ℝ) {P : Mat 2} (hsa : IsSelfAdjoint P) (hP : P * P = P) :
    cfc g P = algebraMap ℝ (Mat 2) (g 0) + (g 1 - g 0) • P := by
  have h1 : cfc g P = cfc (fun x => g 0 + (g 1 - g 0) * x) P := by
    apply cfc_congr
    intro x hx
    rcases spectrum_idem hP hx with h | h
    · subst h; simp
    · simp only [Set.mem_singleton_iff] at h; subst h; ring
  rw [h1, cfc_add (a := P) (f := fun _ => g 0) (g := fun x => (g 1 - g 0) * x),
    cfc_const (g 0) P, cfc_const_mul (g 1 - g 0) (fun x => x) P, cfc_id' ℝ P]

lemma cfc_affine_proj (g : ℝ → ℝ) (c d : ℝ) {P : Mat 2} (hsa : IsSelfAdjoint P)
    (hP : P * P = P) :
    cfc g (algebraMap ℝ (Mat 2) c + d • P) =
      algebraMap ℝ (Mat 2) (g c) + (g (c + d) - g c) • P := by
  have hA : algebraMap ℝ (Mat 2) c + d • P = cfc (fun x => c + d * x) P := by
    rw [cfc_proj _ hsa hP]; simp
  rw [hA, ← cfc_comp' g (fun x => c + d * x) P (contOnImage _ _ _) (contOn _ _) hsa,
    cfc_proj _ hsa hP]
  simp


lemma cfc_hEnt_one_sub {n : ℕ} (Q : Mat n) (hQ : IsSelfAdjoint Q) :
    cfc hEnt (1 - Q) = -cfc hEnt Q := by
  have h1 : (1 : Mat n) - Q = cfc (fun x : ℝ => 1 - x) Q := by
    rw [cfc_sub (a := Q) (f := fun _ => (1 : ℝ)) (g := fun x => x),
      cfc_const_one (R := ℝ) (a := Q), cfc_id' ℝ Q]
  rw [h1, ← cfc_comp' hEnt (fun x : ℝ => 1 - x) Q (contOnImage _ _ _) (contOn _ _) hQ]
  simp_rw [hEnt_one_sub]
  exact cfc_neg hEnt Q

/-! ## The explicit counterexample to Problem 8.3 -/

/-- `√3` as a complex number. -/
noncomputable def s3 : ℂ := (Real.sqrt 3 : ℂ)

lemma s3_mul : s3 * s3 = 3 := by
  unfold s3; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma star_s3 : star s3 = s3 := by unfold s3; simp

@[simp] lemma conj_s3 : (starRingEnd ℂ) s3 = s3 := star_s3

lemma s3_sq : s3 ^ 2 = 3 := by rw [sq, s3_mul]
lemma s3_cube : s3 ^ 3 = 3 * s3 := by rw [pow_succ, s3_sq]
lemma s3_four : s3 ^ 4 = 9 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, s3_sq]; norm_num

/-- Reduce a polynomial identity in `√3`. -/
macro "s3_ring" : tactic =>
  `(tactic| (ring_nf <;> (try simp only [s3_sq, s3_cube, s3_four]) <;> (try ring_nf)))

/-- The rank-one projector `x x*`. -/
noncomputable def proj {n : ℕ} (x : Fin n → ℂ) : Mat n := vecMulVec x (star x)

/-- `u = (1,0)`. -/
noncomputable def uvec : Fin 2 → ℂ := ![1, 0]
/-- `v = (√3/2, 1/2)`; the lines of `u` and `v` meet at angle `π/6`. -/
noncomputable def vvec : Fin 2 → ℂ := ![s3 / 2, 1 / 2]
/-- `w = (1/2, √3/2)`. -/
noncomputable def wvec : Fin 2 → ℂ := ![1 / 2, s3 / 2]
/-- `w' = (√3/2, -1/2)`, orthogonal to `w`. -/
noncomputable def wvec' : Fin 2 → ℂ := ![s3 / 2, -1 / 2]

/-- The two projectors `P = u u*` and `R = v v*`. -/
noncomputable def ceP : Fin 2 → Mat 2 := ![proj uvec, proj vvec]

/-- The counterexample family `A_i = P_i + ε (I - P_i)`. -/
noncomputable def ceA (ε : ℝ) : Fin 2 → Mat 2 := fun i => ceP i + ε • (1 - ceP i)

lemma proj_apply {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) : proj x i j = x i * star (x j) := by
  simp [proj, vecMulVec_apply]

lemma ceP_idem (i : Fin 2) : ceP i * ceP i = ceP i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [ceP, proj_apply, mul_apply, Fin.sum_univ_two, uvec, vvec, map_ofNat] <;>
    s3_ring

lemma ceP_sa (i : Fin 2) : IsSelfAdjoint (ceP i) := by
  fin_cases i <;> exact (posSemidef_vecMulVec_self_star _).isHermitian

lemma ceA_eq (ε : ℝ) (i : Fin 2) :
    ceA ε i = algebraMap ℝ (Mat 2) ε + (1 - ε) • ceP i := by
  simp only [ceA, Algebra.algebraMap_eq_smul_one, smul_sub, sub_smul, one_smul]
  abel

lemma ce_log (ε : ℝ) (i : Fin 2) :
    cfc Real.log (ceA ε i) = Real.log ε • (1 - ceP i) := by
  rw [ceA_eq, cfc_affine_proj _ _ _ (ceP_sa i) (ceP_idem i)]
  simp [Algebra.algebraMap_eq_smul_one, sub_eq_add_neg]

lemma trace_proj (x : Fin 2 → ℂ) (Q : Mat 2) :
    (Q * proj x).trace = star x ⬝ᵥ (Q *ᵥ x) := by
  simp [trace, mul_apply, proj_apply, dotProduct, mulVec, Fin.sum_univ_two]
  ring

lemma ceP_diff : ceP 1 - ceP 0 = proj wvec - (1 / 2 : ℝ) • (1 : Mat 2) := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [ceP, proj_apply, uvec, vvec, wvec] <;> try s3_ring

lemma trace_ceP1 : (ceP 1).trace = 1 := by
  simp [ceP, trace, proj_apply, vvec, Fin.sum_univ_two, map_ofNat]
  s3_ring

lemma ce_betheSum (ε : ℝ) (Q : Fin 2 → Mat 2) (hQ : Q ∈ Qset 2) :
    betheSum (ceA ε) Q = Real.log ε * (1 / 2 + (star wvec ⬝ᵥ (Q 0 *ᵥ wvec)).re) := by
  obtain ⟨hD, hS⟩ := hQ
  have hQ1 : Q 1 = 1 - Q 0 := by
    rw [Fin.sum_univ_two] at hS; rw [← hS]; abel
  unfold betheSum betheTerm
  rw [Fin.sum_univ_two, hQ1, ce_log ε, ce_log ε,
    cfc_hEnt_one_sub _ (hD 0).1.isHermitian, ← Complex.add_re, ← trace_add]
  have hM : Q 0 * (Real.log ε • (1 - ceP 0)) + cfc hEnt (Q 0) +
      ((1 - Q 0) * (Real.log ε • (1 - ceP 1)) + -cfc hEnt (Q 0)) =
      Real.log ε • (1 - ceP 1 + Q 0 * (ceP 1 - ceP 0)) := by
    simp only [mul_smul_comm, mul_sub, sub_mul, one_mul, mul_one, smul_sub, smul_add]
    abel
  rw [hM, trace_smul, Complex.real_smul, Complex.re_ofReal_mul, ceP_diff, mul_sub,
    trace_add, trace_sub, trace_sub, trace_proj, trace_one, trace_ceP1, mul_smul_comm, mul_one,
    trace_smul, (hD 0).2]
  congr 1
  simp only [Complex.add_re, Complex.sub_re, Fintype.card_fin]
  norm_num
  ring


lemma ce_betheSum_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (Q : Fin 2 → Mat 2) (hQ : Q ∈ Qset 2) :
    betheSum (ceA ε) Q ≤ (1 / 2) * Real.log ε := by
  rw [ce_betheSum ε Q hQ]
  have hlog : Real.log ε < 0 := Real.log_neg hε hε1
  have hnn : 0 ≤ (star wvec ⬝ᵥ (Q 0 *ᵥ wvec)).re :=
    (Complex.nonneg_iff.mp ((hQ.1 0).1.dotProduct_mulVec_nonneg wvec)).1
  nlinarith

/-- The maximizing tuple `Q* = (w' w'*, w w*)`. -/
noncomputable def ceQ : Fin 2 → Mat 2 := ![proj wvec', proj wvec]

lemma trace_proj_self (x : Fin 2 → ℂ) : (proj x).trace = star x ⬝ᵥ x := by
  simp [trace, proj_apply, dotProduct, Fin.sum_univ_two, mul_comm]

lemma ceQ_mem : ceQ ∈ Qset 2 := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i
    · refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
      simp [ceQ, trace_proj_self, wvec', dotProduct, Fin.sum_univ_two, map_ofNat]
      s3_ring
    · refine ⟨posSemidef_vecMulVec_self_star _, ?_⟩
      simp [ceQ, trace_proj_self, wvec, dotProduct, Fin.sum_univ_two, map_ofNat]
      s3_ring
  · rw [Fin.sum_univ_two]
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [ceQ, proj_apply, wvec, wvec'] <;> s3_ring

lemma ce_betheSum_ceQ (ε : ℝ) : betheSum (ceA ε) ceQ = (1 / 2) * Real.log ε := by
  rw [ce_betheSum ε ceQ ceQ_mem]
  have : star wvec ⬝ᵥ (ceQ 0 *ᵥ wvec) = 0 := by
    simp [ceQ, proj_apply, wvec, wvec', dotProduct, mulVec, Fin.sum_univ_two, map_ofNat]
    s3_ring
  rw [this]; simp; ring

theorem ce_betheM (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) :
    betheM (ceA ε) = (1 / 2) * Real.log ε := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨ceQ, ceQ_mem, ce_betheSum_ceQ ε⟩, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact ce_betheSum_le ε hε hε1 Q hQ

theorem ceA_posDef (ε : ℝ) (hε : 0 < ε) (hε1 : ε < 1) (i : Fin 2) : (ceA ε i).PosDef := by
  have hP : (ceP i).PosSemidef := by
    fin_cases i <;> exact posSemidef_vecMulVec_self_star _
  rw [ceA_eq, Algebra.algebraMap_eq_smul_one]
  exact (PosDef.one.smul hε).add_posSemidef (hP.smul (by linarith))

theorem ce_mixedDisc (ε : ℝ) :
    mixedDisc (ceA ε) = ((1 + 6 * ε + ε ^ 2) / 4 : ℝ) := by
  rw [mixedDisc_eq, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} by
    decide]
  rw [Finset.sum_pair (by decide)]
  simp [det_fin_two, ceA, ceP, proj_apply, uvec, vvec, Equiv.swap_apply_def]
  s3_ring

/-- **Explicit refutation of Problem 8.3 for `n = 2`** (part of Theorem 3; the matrices have
trace `1 + 1/256`, not `1`, so the trace-one statement of Theorem 3 is not covered).
Two positive definite `2 × 2` matrices with eigenvalues `1, 1/256` whose top eigenvectors
`u = (1,0)` and `v = (√3/2, 1/2)` meet at angle `π/6`: `D(A) = 67073/262144`, while
`M(A) = (1/2) log (1/256)`, so the proposed bound `2^(n/2) exp M(A) = 1/8` fails. -/
theorem problem83_counterexample :
    (∀ i, (ceA (1 / 256) i).PosDef) ∧
    mixedDisc (ceA (1 / 256)) = ((67073 / 262144 : ℝ) : ℂ) ∧
    betheM (ceA (1 / 256)) = (1 / 2) * Real.log (1 / 256) ∧
    (2 : ℝ) ^ ((2 : ℝ) / 2) * Real.exp (betheM (ceA (1 / 256))) = 1 / 8 ∧
    ¬ ((mixedDisc (ceA (1 / 256))).re ≤
        (2 : ℝ) ^ ((2 : ℝ) / 2) * Real.exp (betheM (ceA (1 / 256)))) := by
  have hD : mixedDisc (ceA (1 / 256)) = ((67073 / 262144 : ℝ) : ℂ) := by
    rw [ce_mixedDisc]; norm_num
  have hM := ce_betheM (1 / 256) (by norm_num) (by norm_num)
  have hexp : Real.exp (betheM (ceA (1 / 256))) = 1 / 16 := by
    rw [hM, show (1 / 256 : ℝ) = (1 / 16) ^ 2 by norm_num, Real.log_pow]
    rw [show (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * Real.log (1 / 16)) = Real.log (1 / 16) by
      push_cast; ring]
    exact Real.exp_log (by norm_num)
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 := by norm_num
  refine ⟨fun i => ceA_posDef _ (by norm_num) (by norm_num) i, hD, hM, ?_, ?_⟩
  · rw [h2, hexp]; norm_num
  · rw [h2, hexp, hD, Complex.ofReal_re]; norm_num

/-- **For `n = 2` the ratio `D(A) / exp M(A)` is unbounded** on pairs of positive definite
`2 × 2` matrices, so no constant (such as `2^(n/2)`) works.  This covers only the `n = 2` part of
Theorem 3 and without its trace-one normalization (the witnesses have trace `1 + ε`); the
cases `n ≥ 3` and the trace-one statement are not formalized. -/
theorem problem83_unbounded (C : ℝ) :
    ∃ A : Fin 2 → Mat 2, (∀ i, (A i).PosDef) ∧
      C * Real.exp (betheM A) < (mixedDisc A).re := by
  set t : ℝ := 1 / (4 * (|C| + 1)) with ht
  have hC : 0 < |C| + 1 := by positivity
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    rw [ht, div_lt_one (by positivity)]; linarith [abs_nonneg C]
  have hε0 : 0 < t ^ 2 := by positivity
  have hε1 : t ^ 2 < 1 := by nlinarith
  refine ⟨ceA (t ^ 2), ceA_posDef _ hε0 hε1, ?_⟩
  rw [ce_betheM _ hε0 hε1, Real.log_pow,
    show (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * Real.log t) = Real.log t by push_cast; ring,
    Real.exp_log ht0, ce_mixedDisc, Complex.ofReal_re]
  have hCt : C * t ≤ |C| * t := mul_le_mul_of_nonneg_right (le_abs_self C) ht0.le
  have hCt' : |C| * t < 1 / 4 := by
    rw [ht, mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  nlinarith [sq_nonneg t]

/-! ## The frame lemma (conditional on the Anari–Oveis Gharan pairing inequality) -/

section Frame

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- Evaluation of the multiaffine polynomial with coefficient function `c`
(`c T` is the coefficient of `∏ e ∈ T, z e`). -/
def evalMA {R : Type*} [CommSemiring R] (c : Finset E → R) (z : E → R) : R :=
  ∑ T, c T * ∏ e ∈ T, z e

/-- The matrix with columns `v (f 0), …, v (f (n-1))`. -/
def colMat (v : E → Fin n → ℂ) (f : Fin n → E) : Mat n := Matrix.of fun r j => v (f j) r

/-- `κ f = (∏ j, conj (v (f j) j)) · det V_f`. -/
noncomputable def kappa (v : E → Fin n → ℂ) (f : Fin n → E) : ℂ :=
  (∏ j, star (v (f j) j)) * (colMat v f).det

/-- The coefficients of `det (∑ e, z e • v e (v e)*)`. -/
noncomputable def cCoef (v : E → Fin n → ℂ) (T : Finset E) : ℂ :=
  ∑ f ∈ (Finset.univ : Finset (Fin n → E)).filter
    (fun f => Function.Injective f ∧ Finset.univ.image f = T), kappa v f

lemma det_sum_proj (v : E → Fin n → ℂ) (z : E → ℂ) :
    (∑ e, z e • proj (v e)).det = ∑ f : Fin n → E, (∏ j, z (f j)) * kappa v f := by
  have hM : (∑ e, z e • proj (v e)) =
      Matrix.of fun r j => ∑ e ∈ (Finset.univ : Finset E), (z e * star (v e j)) * v e r := by
    ext r j
    rw [Matrix.sum_apply]
    simp [proj_apply]
    exact Finset.sum_congr rfl fun e _ => by ring
  have hE := det_of_sum_cols (fun _ => (Finset.univ : Finset E))
    (fun j e r => (z e * star (v e j)) * v e r)
  beta_reduce at hE
  rw [hM, hE, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun f _ => ?_
  have h1 := det_mul_row (fun j => z (f j) * star (v (f j) j)) (colMat v f)
  simp only [colMat, Matrix.of_apply] at h1
  rw [h1, kappa, colMat, Finset.prod_mul_distrib]
  ring

omit [Fintype E] [DecidableEq E] in
lemma kappa_eq_zero (v : E → Fin n → ℂ) {f : Fin n → E} (hf : ¬ Function.Injective f) :
    kappa v f = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i, j, hij, hne⟩ := hf
  rw [kappa, det_zero_of_column_eq hne (fun k => by simp [colMat, hij]), mul_zero]

lemma evalMA_cCoef (v : E → Fin n → ℂ) (z : E → ℂ) :
    evalMA (cCoef v) z = (∑ e, z e • proj (v e)).det := by
  rw [det_sum_proj]
  unfold evalMA cCoef
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun f => ¬ Function.Injective f)
    (fun f hf => by rw [kappa_eq_zero v (Finset.mem_filter.mp hf).2, mul_zero]), add_zero]
  rw [← Finset.sum_fiberwise (Finset.univ.filter Function.Injective)
    (fun f => Finset.univ.image f)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_mul, Finset.filter_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
  rw [← hf.2, Finset.prod_image (fun a _ b _ h => hf.1 h)]
  ring

omit [Fintype E] [DecidableEq E] in
lemma colMat_comp_perm (v : E → Fin n → ℂ) (f : Fin n → E) (π : Equiv.Perm (Fin n)) :
    colMat v (f ∘ π) = (colMat v f).submatrix id π := by
  ext r j; simp [colMat]

omit [Fintype E] [DecidableEq E] in
lemma sum_kappa_perm (v : E → Fin n → ℂ) (f : Fin n → E) :
    ∑ π : Equiv.Perm (Fin n), kappa v (f ∘ π) =
      (colMat v f).det * star (colMat v f).det := by
  have h : ∀ π : Equiv.Perm (Fin n), kappa v (f ∘ π) =
      (colMat v f).det * ((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ j, star (colMat v f j (π j)) := by
    intro π
    rw [kappa, colMat_comp_perm, det_permute']
    simp only [Function.comp_apply, colMat, Matrix.of_apply]
    ring
  simp_rw [h, mul_assoc, ← Finset.mul_sum]
  congr 1
  rw [← det_transpose, det_apply', star_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [star_mul', star_prod]
  simp [transpose_apply]

/-- For `f0` injective, the coefficient of `∏ e ∈ image f0, z e` is `|det V_{f0}|²`. -/
lemma cCoef_image (v : E → Fin n → ℂ) {f0 : Fin n → E} (hf0 : Function.Injective f0) :
    cCoef v (Finset.univ.image f0) = (colMat v f0).det * star (colMat v f0).det := by
  rw [← sum_kappa_perm, cCoef]
  symm
  refine Finset.sum_bij (fun π _ => f0 ∘ π) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro π _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hf0.comp π.injective, ?_⟩
    ext e; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨j, hj⟩ => ⟨π j, hj⟩, fun ⟨j, hj⟩ => ⟨π.symm j, by simpa using hj⟩⟩
  · intro a _ b _ h
    exact Equiv.ext fun j => hf0 (congrFun h j)
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    obtain ⟨hinj, him⟩ := hf
    have hmem : ∀ j, ∃ i, f0 i = f j := by
      intro j
      have : f j ∈ Finset.univ.image f0 := by rw [← him]; simp
      simpa using this
    choose p hp using hmem
    have hpinj : Function.Injective p := fun a b h => hinj (by rw [← hp a, ← hp b, h])
    refine ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hpinj), Finset.mem_univ _, ?_⟩
    ext j; simp [hp]

/-- The (real) coefficients of `p(z) = det (∑ e, z e • v e (v e)*)`. -/
noncomputable def cR (v : E → Fin n → ℂ) (T : Finset E) : ℝ := (cCoef v T).re

lemma cCoef_eq_cR (v : E → Fin n → ℂ) (T : Finset E) :
    cCoef v T = (cR v T : ℂ) ∧ 0 ≤ cR v T := by
  by_cases h : ∃ f0 : Fin n → E, Function.Injective f0 ∧ Finset.univ.image f0 = T
  · obtain ⟨f0, hf0, rfl⟩ := h
    rw [cR, cCoef_image v hf0, Complex.star_def, Complex.mul_conj]
    simp [Complex.normSq_nonneg]
  · have : cCoef v T = 0 := by
      rw [cCoef]
      refine Finset.sum_eq_zero fun f hf => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
      exact absurd ⟨f, hf⟩ h
    rw [cR, this]; simp

/-- The coefficients of `q(z) = ∏ i, ∑_{g e = i} w e z e`. -/
noncomputable def dCoef (g : E → Fin n) (w : E → ℝ) (T : Finset E) : ℝ :=
  ∑ s ∈ (Finset.univ : Finset (Fin n → E)).filter
    (fun s => (∀ i, g (s i) = i) ∧ Finset.univ.image s = T), ∏ i, w (s i)

/-- Sections of `g`. -/
def secs (g : E → Fin n) : Finset (Fin n → E) :=
  (Finset.univ : Finset (Fin n → E)).filter (fun s => ∀ i, g (s i) = i)

omit [Fintype E] [DecidableEq E] in
lemma sec_injective {g : E → Fin n} {s : Fin n → E} (hs : ∀ i, g (s i) = i) :
    Function.Injective s := fun a b h => by rw [← hs a, ← hs b, h]

lemma evalMA_dCoef {S : Type*} [CommRing S] (φ : ℝ →+* S) (g : E → Fin n) (w : E → ℝ)
    (z : E → S) :
    evalMA (fun T => φ (dCoef g w T)) z =
      ∏ i, ∑ e ∈ Finset.univ.filter (fun e => g e = i), φ (w e) * z e := by
  rw [Finset.prod_univ_sum]
  have hpi : Fintype.piFinset (fun i => Finset.univ.filter (fun e => g e = i)) = secs g := by
    ext s; simp [secs, Fintype.mem_piFinset]
  rw [hpi, evalMA]
  simp_rw [dCoef, map_sum, Finset.sum_mul]
  rw [← Finset.sum_fiberwise (secs g) (fun s => Finset.univ.image s)]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [secs, Finset.filter_filter]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [← hs.2, Finset.prod_image (fun a _ b _ h => sec_injective hs.1 h), map_prod,
    Finset.prod_mul_distrib]

/-- `B_i = ∑_{g e = i} w e • v e (v e)*`. -/
noncomputable def frameTuple (g : E → Fin n) (v : E → Fin n → ℂ) (w : E → ℝ) : Fin n → Mat n :=
  fun i => ∑ e ∈ Finset.univ.filter (fun e => g e = i), (w e : ℂ) • proj (v e)

lemma mixedDisc_frameTuple (g : E → Fin n) (v : E → Fin n → ℂ) (w : E → ℝ) :
    mixedDisc (frameTuple g v w) = ∑ T, cCoef v T * (dCoef g w T : ℂ) := by
  rw [mixedDisc_eq]
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      det (Matrix.of fun r j => frameTuple g v w (σ j) r j) =
        ∑ s ∈ secs g, (∏ i, (w (s i) : ℂ)) * kappa v (s ∘ σ) := by
    intro σ
    have hM : (Matrix.of fun r j => frameTuple g v w (σ j) r j) =
        Matrix.of fun r j => ∑ e ∈ Finset.univ.filter (fun e => g e = σ j),
          ((w e : ℂ) * star (v e j)) * v e r := by
      ext r j
      simp only [Matrix.of_apply, frameTuple]
      rw [Matrix.sum_apply]
      simp [proj_apply]
      exact Finset.sum_congr rfl fun e _ => by ring
    have hE := det_of_sum_cols (fun j => Finset.univ.filter (fun e => g e = σ j))
      (fun j e r => ((w e : ℂ) * star (v e j)) * v e r)
    beta_reduce at hE
    rw [hM, hE]
    have hterm : ∀ f : Fin n → E,
        det (Matrix.of fun r j => ((w (f j) : ℂ) * star (v (f j) j)) * v (f j) r) =
          (∏ j, (w (f j) : ℂ)) * kappa v f := by
      intro f
      have h1 := det_mul_row (fun j => (w (f j) : ℂ) * star (v (f j) j)) (colMat v f)
      simp only [colMat, Matrix.of_apply] at h1
      rw [h1, kappa, colMat, Finset.prod_mul_distrib]
      ring
    simp_rw [hterm]
    refine Finset.sum_nbij' (fun f => f ∘ σ.symm) (fun s => s ∘ σ) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [secs, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
      intro i; rw [hf]; simp
    · intro s hs
      simp only [secs, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      simp [Fintype.mem_piFinset, hs]
    · intro f _; ext j; simp
    · intro s _; ext j; simp
    · intro f _
      congr 1
      · exact (Equiv.prod_comp σ.symm (fun i => (w (f i) : ℂ))).symm ▸ by
          simp
      · congr 1; ext j; simp
  simp_rw [hσ]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hR : ∑ T, cCoef v T * (dCoef g w T : ℂ) =
      ∑ s ∈ secs g, (∏ i, (w (s i) : ℂ)) * cCoef v (Finset.univ.image s) := by
    simp_rw [dCoef, Complex.ofReal_sum, Complex.ofReal_prod, Finset.mul_sum]
    rw [← Finset.sum_fiberwise (secs g) (fun s => Finset.univ.image s)]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [secs, Finset.filter_filter]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [← hs.2]; ring
  rw [hR]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [secs, Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [cCoef_image v (sec_injective hs), sum_kappa_perm]

omit [DecidableEq E] in
lemma sum_proj_mulVec (v : E → Fin n → ℂ) (c : E → ℂ) (x : Fin n → ℂ) :
    (∑ e, c e • proj (v e)) *ᵥ x = ∑ e, (c e * (star (v e) ⬝ᵥ x)) • v e := by
  ext i
  simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, proj_apply,
    Finset.sum_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq E] in
/-- Real stability of `det (∑ e, z e • v e (v e)*)` when the `v e` span. -/
lemma det_sum_proj_ne_zero (v : E → Fin n → ℂ) (a : E → ℝ)
    (hspan : ∑ e, (a e : ℂ) • proj (v e) = 1) (z : E → ℂ) (hz : ∀ e, 0 < (z e).im) :
    (∑ e, z e • proj (v e)).det ≠ 0 := by
  intro hdet
  obtain ⟨x, hx0, hx⟩ := exists_mulVec_eq_zero_iff.mpr hdet
  have h0 : star x ⬝ᵥ ((∑ e, z e • proj (v e)) *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [sum_proj_mulVec, dotProduct_sum] at h0
  have hterm : ∀ e, star x ⬝ᵥ ((z e * (star (v e) ⬝ᵥ x)) • v e) =
      z e * (Complex.normSq (star (v e) ⬝ᵥ x) : ℂ) := by
    intro e
    rw [dotProduct_smul, smul_eq_mul]
    have : star x ⬝ᵥ v e = star (star (v e) ⬝ᵥ x) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this, mul_assoc, Complex.star_def, Complex.mul_conj]
  have him := congrArg Complex.im h0
  simp_rw [hterm, Complex.im_sum, Complex.im_mul_ofReal, Complex.zero_im] at him
  have hnn : ∀ e ∈ Finset.univ, 0 ≤ (z e).im * Complex.normSq (star (v e) ⬝ᵥ x) :=
    fun e _ => mul_nonneg (hz e).le (Complex.normSq_nonneg _)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp him
  have hb0 : ∀ e, star (v e) ⬝ᵥ x = 0 := by
    intro e
    have := hall e (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (hz e).ne'
    · exact Complex.normSq_eq_zero.mp h
  apply hx0
  have : x = (∑ e, (a e : ℂ) • proj (v e)) *ᵥ x := by rw [hspan, one_mulVec]
  rw [this, sum_proj_mulVec]
  simp [hb0]

/-- Real stability of a multiaffine polynomial with real coefficients `c`: it has no zero
with all coordinates in the open upper half-plane. -/
def IsStableMA (c : Finset E → ℝ) : Prop :=
  ∀ z : E → ℂ, (∀ e, 0 < (z e).im) → evalMA (fun T => (c T : ℂ)) z ≠ 0

/-- The capacity `cap_α(p) = inf_{z > 0} p(z) / ∏ e, z e ^ α e`. -/
noncomputable def capMA (α : E → ℝ) (c : Finset E → ℝ) : ℝ :=
  ⨅ z : {z : E → ℝ // ∀ e, 0 < z e}, evalMA c z.1 / ∏ e, z.1 e ^ α e

lemma evalMA_cR_ofReal (v : E → Fin n → ℂ) (z : E → ℝ) :
    ((evalMA (cR v) z : ℝ) : ℂ) = (∑ e, (z e : ℂ) • proj (v e)).det := by
  rw [← evalMA_cCoef, evalMA, evalMA]
  push_cast
  exact Finset.sum_congr rfl fun T _ => by rw [(cCoef_eq_cR v T).1]

lemma evalMA_cR_complex (v : E → Fin n → ℂ) (z : E → ℂ) :
    evalMA (fun T => (cR v T : ℂ)) z = (∑ e, z e • proj (v e)).det := by
  rw [← evalMA_cCoef, evalMA, evalMA]
  exact Finset.sum_congr rfl fun T _ => by rw [(cCoef_eq_cR v T).1]

lemma evalMA_cR_alpha (v : E → Fin n → ℂ) (α : E → ℝ)
    (hspan : ∑ e, (α e : ℂ) • proj (v e) = 1) : evalMA (cR v) α = 1 := by
  have := evalMA_cR_ofReal v α
  rw [hspan, det_one] at this
  exact_mod_cast this

lemma evalMA_cR_update (v : E → Fin n → ℂ) (α : E → ℝ)
    (hunit : ∀ e, star (v e) ⬝ᵥ v e = 1)
    (hspan : ∑ e, (α e : ℂ) • proj (v e) = 1) (e : E) :
    evalMA (cR v) (Function.update α e 0) = 1 - α e := by
  have h := evalMA_cR_ofReal v (Function.update α e 0)
  have hsum : (∑ e', ((Function.update α e 0 e' : ℝ) : ℂ) • proj (v e')) =
      1 + replicateCol Unit (-(α e : ℂ) • v e) * replicateRow Unit (star (v e)) := by
    rw [← vecMulVec_eq, ← hspan]
    have : ∀ e', ((Function.update α e 0 e' : ℝ) : ℂ) • proj (v e') =
        (α e' : ℂ) • proj (v e') - if e' = e then (α e : ℂ) • proj (v e) else 0 := by
      intro e'
      by_cases he : e' = e
      · subst he; simp
      · simp [he]
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [sub_eq_add_neg]
    congr 1
    ext a b; simp [proj_apply, vecMulVec_apply]; ring
  rw [hsum, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hunit] at h
  have h' : ((evalMA (cR v) (Function.update α e 0) : ℝ) : ℂ) = ((1 - α e : ℝ) : ℂ) := by
    rw [h]; simp [sub_eq_add_neg]
  exact_mod_cast h'

lemma sum_mem_alpha (v : E → Fin n → ℂ) (α : E → ℝ)
    (hunit : ∀ e, star (v e) ⬝ᵥ v e = 1)
    (hspan : ∑ e, (α e : ℂ) • proj (v e) = 1) (e : E) :
    ∑ T ∈ Finset.univ.filter (fun T : Finset E => e ∈ T), cR v T * ∏ e' ∈ T, α e' = α e := by
  have h1 := evalMA_cR_alpha v α hspan
  have h2 := evalMA_cR_update v α hunit hspan e
  rw [evalMA, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun T => e ∈ T)] at h1 h2
  have h3 : ∑ T ∈ Finset.univ.filter (fun T : Finset E => e ∈ T),
      cR v T * ∏ e' ∈ T, Function.update α e 0 e' = 0 := by
    refine Finset.sum_eq_zero fun T hT => ?_
    rw [Finset.prod_eq_zero (Finset.mem_filter.mp hT).2 (by simp), mul_zero]
  have h4 : ∑ T ∈ Finset.univ.filter (fun T : Finset E => e ∉ T),
      cR v T * ∏ e' ∈ T, Function.update α e 0 e' =
      ∑ T ∈ Finset.univ.filter (fun T : Finset E => e ∉ T), cR v T * ∏ e' ∈ T, α e' := by
    refine Finset.sum_congr rfl fun T hT => ?_
    congr 1
    refine Finset.prod_congr rfl fun e' he' => ?_
    have : e' ≠ e := fun h => (Finset.mem_filter.mp hT).2 (h ▸ he')
    rw [Function.update_of_ne this]
  rw [h3, h4, zero_add] at h2
  linarith

omit [DecidableEq E] in
lemma mul_div_le (a z : ℝ) (hz : 0 ≤ z) : a * (z / a) ≤ z := by
  by_cases ha : a = 0
  · simp [ha, hz]
  · rw [mul_div_cancel₀ _ ha]

/-- AM–GM lower bound for a multiaffine polynomial normalized at `α`. -/
lemma evalMA_ge_of_normalized (c : Finset E → ℝ) (α : E → ℝ) (hc0 : ∀ T, 0 ≤ c T)
    (hα0 : ∀ e, 0 ≤ α e) (htot : evalMA c α = 1)
    (hmem : ∀ e, ∑ T ∈ Finset.univ.filter (fun T : Finset E => e ∈ T), c T * ∏ e' ∈ T, α e' = α e)
    (z : E → ℝ) (hz : ∀ e, 0 < z e) :
    ∏ e, (z e / α e) ^ α e ≤ evalMA c z := by
  set W : Finset E → ℝ := fun T => c T * ∏ e ∈ T, α e with hW
  set x : Finset E → ℝ := fun T => ∏ e ∈ T, (z e / α e) with hx
  have hW0 : ∀ T, 0 ≤ W T := fun T => mul_nonneg (hc0 T) (Finset.prod_nonneg fun e _ => hα0 e)
  have hx0 : ∀ T, 0 ≤ x T := fun T => Finset.prod_nonneg fun e _ => div_nonneg (hz e).le (hα0 e)
  have hamgm := Real.geom_mean_le_arith_mean_weighted Finset.univ W x (fun T _ => hW0 T)
    (by rw [← htot]; rfl) (fun T _ => hx0 T)
  have hle : ∑ T, W T * x T ≤ evalMA c z := by
    refine Finset.sum_le_sum fun T _ => ?_
    rw [hW, hx]; simp only
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun e _ => mul_nonneg (hα0 e) (div_nonneg (hz e).le (hα0 e)))
      (fun e _ => mul_div_le _ _ (hz e).le)) (hc0 T)
  refine le_trans (le_of_eq ?_) (hamgm.trans hle)
  have h1 : ∀ T, x T ^ W T = ∏ e ∈ T, (z e / α e) ^ W T := fun T =>
    (Real.finsetProd_rpow T _ (fun e _ => div_nonneg (hz e).le (hα0 e)) _).symm
  simp_rw [h1]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun e => Finset.univ.filter (fun T => e ∈ T))
    (by intro T e; simp)]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases hαe : α e = 0
  · rw [hαe, Real.rpow_zero]
    refine (Finset.prod_eq_one fun T hT => ?_).symm
    have : W T = 0 := by
      rw [hW]; simp only
      rw [Finset.prod_eq_zero (Finset.mem_filter.mp hT).2 hαe, mul_zero]
    rw [this, Real.rpow_zero]
  · have hpos : 0 < z e / α e := div_pos (hz e) (lt_of_le_of_ne (hα0 e) (Ne.symm hαe))
    rw [← Real.rpow_sum_of_pos hpos, ← hmem e]

omit [DecidableEq E] in
/-- AM–GM lower bound for `q(z) = ∏ i, ∑_{g e = i} w e z e`. -/
lemma prod_groups_ge (g : E → Fin n) (α w z : E → ℝ) (hα0 : ∀ e, 0 ≤ α e)
    (hgrp : ∀ i, ∑ e ∈ Finset.univ.filter (fun e => g e = i), α e = 1)
    (hw : ∀ e, 0 ≤ w e) (hz : ∀ e, 0 < z e) :
    ∏ e, (w e * z e / α e) ^ α e ≤
      ∏ i, ∑ e ∈ Finset.univ.filter (fun e => g e = i), w e * z e := by
  rw [← Finset.prod_fiberwise Finset.univ g]
  refine Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun e _ =>
    Real.rpow_nonneg (div_nonneg (mul_nonneg (hw e) (hz e).le) (hα0 e)) _) fun i _ => ?_
  have hpos : ∀ e, 0 ≤ w e * z e := fun e => mul_nonneg (hw e) (hz e).le
  refine (Real.geom_mean_le_arith_mean_weighted _ α (fun e => w e * z e / α e)
    (fun e _ => hα0 e) (hgrp i) (fun e _ => div_nonneg (hpos e) (hα0 e))).trans ?_
  exact Finset.sum_le_sum fun e _ => mul_div_le _ _ (hpos e)

omit [Fintype E] [DecidableEq E] in
lemma rpow_self_pos {a : ℝ} (ha : 0 ≤ a) : 0 < a ^ a := by
  rcases ha.lt_or_eq with h | h
  · exact Real.rpow_pos_of_pos h _
  · rw [← h, Real.rpow_zero]; exact one_pos

omit [DecidableEq E] in
lemma capMA_ge (α : E → ℝ) (c : Finset E → ℝ) (L : E → ℝ)
    (hL : ∀ z : E → ℝ, (∀ e, 0 < z e) → ∏ e, L e * z e ^ α e ≤ evalMA c z) :
    ∏ e, L e ≤ capMA α c := by
  have : Nonempty {z : E → ℝ // ∀ e, 0 < z e} := ⟨⟨fun _ => 1, fun _ => one_pos⟩⟩
  refine le_ciInf fun z => ?_
  have hpos : 0 < ∏ e, z.1 e ^ α e := Finset.prod_pos fun e _ => Real.rpow_pos_of_pos (z.2 e) _
  rw [le_div_iff₀ hpos, ← Finset.prod_mul_distrib]
  exact hL z.1 z.2

end Frame

/-- **Anari–Oveis Gharan, Theorem 1.1, inequality (4)** (arXiv:1702.02937), for multiaffine
("multilinear") real stable polynomials with nonnegative coefficients, at a fixed exponent vector
`α ∈ [0,1]^E`.  A multiaffine polynomial is encoded by its coefficient function on subsets
`c : Finset E → ℝ`; the coefficient pairing `q(∂)p(0)` is `∑ T, c T * d T`.  Here stability is the
(slightly stronger than needed) condition of having no zero in the product of open upper
half-planes, so the zero polynomial is excluded.  This published theorem is **not** formalized
here; it is an explicit hypothesis of the lower bounds below. -/
def AOGPairing : Prop :=
  ∀ (E : Type) [Fintype E] [DecidableEq E] (c d : Finset E → ℝ) (α : E → ℝ),
    (∀ T, 0 ≤ c T) → (∀ T, 0 ≤ d T) → IsStableMA c → IsStableMA d →
    (∀ e, 0 ≤ α e) → (∀ e, α e ≤ 1) →
    (∏ e, α e ^ α e * (1 - α e) ^ (1 - α e)) * capMA α c * capMA α d ≤ ∑ T, c T * d T

section Frame2

variable {n : ℕ} {E : Type} [Fintype E] [DecidableEq E]

/-- **Frame lemma** (multiplicative form), assuming the Anari–Oveis Gharan inequality.
For unit vectors `v e` in groups `g e`, weights `w e ≥ 0` and `α e ≥ 0` with
`∑_{g e = i} α e = 1` and `∑ e, α e v e (v e)* = I`, the mixed discriminant of
`B_i = ∑_{g e = i} w e v e (v e)*` is real and at least `∏ e, (1-α e)^(1-α e) (w e/α e)^(α e)`. -/
theorem frame_lemma (hAOG : AOGPairing) (g : E → Fin n) (v : E → Fin n → ℂ) (α w : E → ℝ)
    (hunit : ∀ e, star (v e) ⬝ᵥ v e = 1) (hα0 : ∀ e, 0 ≤ α e)
    (hgrp : ∀ i, ∑ e ∈ Finset.univ.filter (fun e => g e = i), α e = 1)
    (hspan : ∑ e, (α e : ℂ) • proj (v e) = 1) (hw : ∀ e, 0 ≤ w e) :
    ∃ r : ℝ, mixedDisc (frameTuple g v w) = r ∧
      ∏ e, (1 - α e) ^ (1 - α e) * (w e / α e) ^ α e ≤ r := by
  set r : ℝ := ∑ T, cR v T * dCoef g w T with hr
  have hd0 : ∀ T, 0 ≤ dCoef g w T := fun T =>
    Finset.sum_nonneg fun s _ => Finset.prod_nonneg fun i _ => hw _
  have hc0 : ∀ T, 0 ≤ cR v T := fun T => (cCoef_eq_cR v T).2
  have hr0 : 0 ≤ r := Finset.sum_nonneg fun T _ => mul_nonneg (hc0 T) (hd0 T)
  refine ⟨r, ?_, ?_⟩
  · rw [mixedDisc_frameTuple, hr]; push_cast
    exact Finset.sum_congr rfl fun T _ => by rw [(cCoef_eq_cR v T).1]
  have hα1 : ∀ e, α e ≤ 1 := by
    intro e
    rw [← hgrp (g e)]
    exact Finset.single_le_sum (fun e' _ => hα0 e') (by simp)
  by_cases hzero : ∃ e, 0 < α e ∧ w e = 0
  · obtain ⟨e, hαe, hwe⟩ := hzero
    rw [Finset.prod_eq_zero (Finset.mem_univ e) (by rw [hwe, zero_div,
      Real.zero_rpow hαe.ne', mul_zero])]
    exact hr0
  push Not at hzero
  -- stability of the two polynomials
  have hcs : IsStableMA (cR v) := fun z hz => by
    rw [evalMA_cR_complex]; exact det_sum_proj_ne_zero v α hspan z hz
  have hds : IsStableMA (dCoef g w) := by
    intro z hz
    have := evalMA_dCoef Complex.ofRealHom g w z
    simp only [Complex.ofRealHom_eq_coe] at this
    rw [this, Finset.prod_ne_zero_iff]
    intro i _ hzero'
    have him := congrArg Complex.im hzero'
    simp only [Complex.im_sum, Complex.zero_im] at him
    have hnn : ∀ e ∈ Finset.univ.filter (fun e => g e = i), 0 ≤ ((w e : ℂ) * z e).im := by
      intro e _; rw [Complex.im_ofReal_mul]
      exact mul_nonneg (hw e) (hz e).le
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp him
    obtain ⟨e, he, hαe⟩ : ∃ e ∈ Finset.univ.filter (fun e => g e = i), 0 < α e := by
      by_contra hcon
      push Not at hcon
      have : ∑ e ∈ Finset.univ.filter (fun e => g e = i), α e = 0 :=
        Finset.sum_eq_zero fun e he => le_antisymm (hcon e he) (hα0 e)
      rw [hgrp i] at this; exact one_ne_zero this
    have hwe : 0 < w e := lt_of_le_of_ne (hw e) (Ne.symm (hzero e hαe))
    have := hall e he
    rw [Complex.im_ofReal_mul] at this
    exact (mul_pos hwe (hz e)).ne' this
  have hAOG' := hAOG E (cR v) (dCoef g w) α hc0 hd0 hcs hds hα0 hα1
  -- capacity lower bounds
  have hcap_c : ∏ e, (α e ^ α e)⁻¹ ≤ capMA α (cR v) := by
    refine capMA_ge α (cR v) _ fun z hz => ?_
    refine le_trans (le_of_eq ?_) (evalMA_ge_of_normalized (cR v) α hc0 hα0
      (evalMA_cR_alpha v α hspan) (sum_mem_alpha v α hunit hspan) z hz)
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Real.div_rpow (hz e).le (hα0 e), div_eq_inv_mul]
  have hcap_d : ∏ e, w e ^ α e * (α e ^ α e)⁻¹ ≤ capMA α (dCoef g w) := by
    refine capMA_ge α (dCoef g w) _ fun z hz => ?_
    have h := evalMA_dCoef (RingHom.id ℝ) g w z
    simp only [RingHom.id_apply] at h
    rw [show (fun T => dCoef g w T) = dCoef g w from rfl] at h
    rw [h]
    refine le_trans (le_of_eq ?_) (prod_groups_ge g α w z hα0 hgrp hw hz)
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Real.div_rpow (mul_nonneg (hw e) (hz e).le) (hα0 e),
      Real.mul_rpow (hw e) (hz e).le, div_eq_mul_inv]
    ring
  have hK0 : 0 ≤ ∏ e, α e ^ α e * (1 - α e) ^ (1 - α e) := Finset.prod_nonneg fun e _ =>
    mul_nonneg (Real.rpow_nonneg (hα0 e) _) (Real.rpow_nonneg (by linarith [hα1 e]) _)
  have hLc0 : 0 ≤ ∏ e, (α e ^ α e)⁻¹ := Finset.prod_nonneg fun e _ =>
    inv_nonneg.mpr (Real.rpow_nonneg (hα0 e) _)
  have hLd0 : 0 ≤ ∏ e, w e ^ α e * (α e ^ α e)⁻¹ := Finset.prod_nonneg fun e _ =>
    mul_nonneg (Real.rpow_nonneg (hw e) _) (inv_nonneg.mpr (Real.rpow_nonneg (hα0 e) _))
  refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hcap_c hK0)
    hcap_d hLd0 (mul_nonneg hK0 (hLc0.trans hcap_c))) hAOG')
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hne : α e ^ α e ≠ 0 := (rpow_self_pos (hα0 e)).ne'
  rw [Real.div_rpow (hw e) (hα0 e)]
  field_simp

end Frame2

/-! ## Theorem 1 (Eriksson's Conjecture 1.1, (7) and (8)), assuming the AOG inequality -/

section Spectral

variable {n : ℕ} {A : Mat n}

/-- The `k`-th eigenvector (a column of the eigenvector unitary). -/
noncomputable def eigvec (hA : A.IsHermitian) (k : Fin n) : Fin n → ℂ :=
  fun r => (hA.eigenvectorUnitary : Mat n) r k

lemma cfc_eq_sum_proj (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = ∑ k, ((f (hA.eigenvalues k) : ℝ) : ℂ) • proj (eigvec hA k) := by
  rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  ext r s
  simp only [mul_apply, diagonal_apply, Function.comp_apply, Matrix.sum_apply, Matrix.smul_apply,
    proj_apply, eigvec, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp [star_apply]
  ring

lemma eigvec_unit (hA : A.IsHermitian) (k : Fin n) :
    star (eigvec hA k) ⬝ᵥ eigvec hA k = 1 := by
  have h := Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2
  have := congrFun (congrFun h k) k
  simpa [mul_apply, dotProduct, eigvec, star_apply] using this

lemma trace_proj_unit (x : Fin n → ℂ) (hx : star x ⬝ᵥ x = 1) : (proj x).trace = 1 := by
  rw [← hx]; simp [trace, proj_apply, dotProduct, mul_comm]

lemma trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ((∑ k, f (hA.eigenvalues k) : ℝ) : ℂ) := by
  rw [cfc_eq_sum_proj hA f, trace_sum]
  push_cast
  exact Finset.sum_congr rfl fun k _ => by
    rw [trace_smul, trace_proj_unit _ (eigvec_unit hA k), smul_eq_mul, mul_one]

lemma det_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).det = ((∏ k, f (hA.eigenvalues k) : ℝ) : ℂ) := by
  rw [hA.cfc_eq f, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, det_mul, det_mul, det_diagonal]
  have hU : (star (hA.eigenvectorUnitary : Mat n)).det * (hA.eigenvectorUnitary : Mat n).det = 1 := by
    rw [← det_mul, Unitary.star_mul_self_of_mem hA.eigenvectorUnitary.2, det_one]
  push_cast
  simp only [Function.comp_apply]
  linear_combination (∏ k, ((f (hA.eigenvalues k) : ℝ) : ℂ)) * hU

end Spectral

lemma sum_filter_fst {n : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin n × Fin n → M) (i : Fin n) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n => e.1 = i), F e = ∑ k, F (i, k) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma scalar7 (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (1 - a) ^ (1 - a) * (a * (1 - a) / a) ^ a = 1 - a := by
  rcases h0.lt_or_eq with ha | ha
  · rw [mul_div_cancel_left₀ _ ha.ne', ← Real.rpow_add' (by linarith) (by simp)]
    simp
  · subst ha; simp

lemma scalar8 (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (1 - a) ^ (1 - a) * (a / a) ^ a = Real.exp ((1 - a) * Real.log (1 - a)) := by
  have h2 : (a / a) ^ a = 1 := by
    rcases h0.lt_or_eq with ha | ha
    · rw [div_self ha.ne', Real.one_rpow]
    · subst ha; simp
  rw [h2, mul_one]
  rcases (sub_nonneg.mpr h1).lt_or_eq with hb | hb
  · rw [Real.rpow_def_of_pos hb, mul_comm]
  · rw [← hb]; simp

/-- **Theorem 1** (Eriksson, Conjecture 1.1, inequalities (7) and (8)), conditional on the
Anari–Oveis Gharan pairing inequality `AOGPairing`.  For every `n` and every tuple of `n`
complex positive semidefinite `n × n` matrices with traces one summing to `I`:
`D((A_i (I - A_i))_i) ≥ ∏ i, det (I - A_i)` and
`D(A) ≥ exp (∑ i, tr[(I - A_i) log (I - A_i)])`.  Both mixed discriminants are real; the
inequalities are in `ℂ` with its standard (`ComplexOrder`) partial order, so they assert this. -/
theorem quantum_schrijver_bounds_of_AOG (hAOG : AOGPairing) {n : ℕ} (A : Fin n → Mat n)
    (hpsd : ∀ i, (A i).PosSemidef) (htr : ∀ i, (A i).trace = 1) (hsum : ∑ i, A i = 1) :
    (∏ i, (1 - A i).det) ≤ mixedDisc (fun i => A i * (1 - A i)) ∧
    ((Real.exp (∑ i, ((1 - A i) * cfc Real.log (1 - A i)).trace.re) : ℝ) : ℂ) ≤
      mixedDisc A := by
  have hH : ∀ i, (A i).IsHermitian := fun i => (hpsd i).isHermitian
  have hS : ∀ i, IsSelfAdjoint (A i) := hH
  let g : Fin n × Fin n → Fin n := Prod.fst
  let v : Fin n × Fin n → Fin n → ℂ := fun e => eigvec (hH e.1) e.2
  let α : Fin n × Fin n → ℝ := fun e => (hH e.1).eigenvalues e.2
  have hunit : ∀ e, star (v e) ⬝ᵥ v e = 1 := fun e => eigvec_unit _ _
  have hα0 : ∀ e, 0 ≤ α e := fun e => (hpsd e.1).eigenvalues_nonneg e.2
  have hgrp : ∀ i, ∑ e ∈ Finset.univ.filter (fun e => g e = i), α e = 1 := by
    intro i
    rw [sum_filter_fst (fun e => α e) i]
    have := htr i
    rw [(hH i).trace_eq_sum_eigenvalues] at this
    show ∑ k, (hH i).eigenvalues k = 1
    have h2 := congrArg Complex.re this
    simpa using h2
  have hA_eq : ∀ i, A i = ∑ k, (((hH i).eigenvalues k : ℝ) : ℂ) • proj (eigvec (hH i) k) := by
    intro i
    have := cfc_eq_sum_proj (hH i) (fun x => x)
    rw [cfc_id' ℝ (A i) (hS i)] at this
    exact this
  have hspan : ∑ e, (α e : ℂ) • proj (v e) = 1 := by
    rw [Fintype.sum_prod_type, ← hsum]
    exact Finset.sum_congr rfl fun i _ => (hA_eq i).symm
  have hα1 : ∀ e, α e ≤ 1 := by
    intro e
    rw [← hgrp (g e)]
    exact Finset.single_le_sum (fun e' _ => hα0 e') (by simp [g])
  have hframe : ∀ φ : ℝ → ℝ, frameTuple g v (fun e => φ (α e)) = fun i => cfc φ (A i) := by
    intro φ
    funext i
    rw [frameTuple, sum_filter_fst (fun e => ((φ (α e) : ℝ) : ℂ) • proj (v e)) i,
      cfc_eq_sum_proj (hH i)]
  constructor
  · -- inequality (7)
    obtain ⟨r, hr, hle⟩ := frame_lemma hAOG g v α (fun e => α e * (1 - α e)) hunit hα0 hgrp hspan
      (fun e => mul_nonneg (hα0 e) (by linarith [hα1 e]))
    have hB : (fun i => A i * (1 - A i)) = frameTuple g v (fun e => α e * (1 - α e)) := by
      rw [hframe (fun x => x * (1 - x))]
      funext i
      rw [cfc_mul (fun x => x) (fun x => 1 - x) (A i), cfc_id' ℝ (A i) (hS i),
        cfc_sub (a := A i) (f := fun _ => (1 : ℝ)) (g := fun x => x),
        cfc_const_one (R := ℝ) (a := A i) (ha := hS i), cfc_id' ℝ (A i) (hS i)]
    rw [hB, hr]
    have hdet : ∏ i, (1 - A i).det = ((∏ e, (1 - α e) : ℝ) : ℂ) := by
      rw [Fintype.prod_prod_type]
      push_cast
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : (1 : Mat n) - A i = cfc (fun x : ℝ => 1 - x) (A i) := by
        rw [cfc_sub (a := A i) (f := fun _ => (1 : ℝ)) (g := fun x => x),
          cfc_const_one (R := ℝ) (a := A i) (ha := hS i), cfc_id' ℝ (A i) (hS i)]
      rw [h1, det_cfc (hH i)]
      push_cast; rfl
    rw [hdet, Complex.real_le_real]
    refine le_trans (le_of_eq ?_) hle
    exact Finset.prod_congr rfl fun e _ => (scalar7 _ (hα0 e) (hα1 e)).symm
  · -- inequality (8)
    obtain ⟨r, hr, hle⟩ := frame_lemma hAOG g v α (fun e => α e) hunit hα0 hgrp hspan hα0
    have hB : A = frameTuple g v (fun e => α e) := by
      rw [hframe (fun x => x)]
      funext i
      rw [cfc_id' ℝ (A i) (hS i)]
    conv_rhs => rw [hB]
    rw [hr, Complex.real_le_real]
    refine le_trans (le_of_eq ?_) hle
    have htr8 : ∀ i, ((1 - A i) * cfc Real.log (1 - A i)).trace.re =
        ∑ k, (1 - (hH i).eigenvalues k) * Real.log (1 - (hH i).eigenvalues k) := by
      intro i
      have h1 : (1 : Mat n) - A i = cfc (fun x : ℝ => 1 - x) (A i) := by
        rw [cfc_sub (a := A i) (f := fun _ => (1 : ℝ)) (g := fun x => x),
          cfc_const_one (R := ℝ) (a := A i) (ha := hS i), cfc_id' ℝ (A i) (hS i)]
      rw [h1, ← cfc_comp' Real.log (fun x : ℝ => 1 - x) (A i) (contOnImage _ _ _) (contOn _ _)
        (hS i), ← cfc_mul (fun x : ℝ => 1 - x) (fun x => Real.log (1 - x)) (A i) (contOn _ _) (contOn _ _),
        trace_cfc (hH i), Complex.ofReal_re]
    simp_rw [htr8]
    rw [← Fintype.sum_prod_type', Real.exp_sum]
    exact Finset.prod_congr rfl fun e _ => (scalar8 _ (hα0 e) (hα1 e)).symm

end QuantumSchrijver

#print axioms QuantumSchrijver.quantum_schrijver_bounds_of_AOG
#print axioms QuantumSchrijver.frame_lemma
#print axioms QuantumSchrijver.problem83_counterexample
#print axioms QuantumSchrijver.problem83_unbounded
#print axioms QuantumSchrijver.mixedDisc_eq
