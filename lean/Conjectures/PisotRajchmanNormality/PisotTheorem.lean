import Conjectures.PisotRajchmanNormality.Hankel
import Conjectures.PisotRajchmanNormality.Pisot
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

/-!
# Pisot's square-summability theorem

If `β > 1`, `lam ≠ 0` and the distances of `lam β ^ n` to the integers are square summable, then
`β` is a Pisot number.
-/

open Filter Topology Finset Polynomial

namespace PisotRajchmanNormality

/-- `Q (E) u` for the shift `E` of sequences. -/
def act {R : Type*} [Semiring R] (Q : R[X]) (u : ℕ → R) (j : ℕ) : R :=
  ∑ i ∈ range (Q.natDegree + 1), Q.coeff i * u (i + j)

lemma act_eq_sum {R : Type*} [Semiring R] (Q : R[X]) (u : ℕ → R) (j : ℕ) {n : ℕ}
    (hn : Q.natDegree < n) : act Q u j = ∑ i ∈ range n, Q.coeff i * u (i + j) := by
  refine sum_subset (range_subset_range.2 hn) fun i _ hi => ?_
  rw [mem_range, not_lt] at hi
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

lemma act_eq_polySum {R : Type*} [Semiring R] (Q : R[X]) (u : ℕ → R) (j : ℕ) :
    act Q u j = Q.sum fun i c => c * u (i + j) :=
  (sum_over_range (f := fun i c => c * u (i + j)) Q fun _ => zero_mul _).symm

lemma act_add {R : Type*} [Semiring R] (P Q : R[X]) (u : ℕ → R) (j : ℕ) :
    act (P + Q) u j = act P u j + act Q u j := by
  simp only [act_eq_polySum]
  exact sum_add_index _ _ _ (fun i => zero_mul _) fun i c d => add_mul _ _ _

lemma act_monomial_mul {R : Type*} [CommSemiring R] (n : ℕ) (c : R) (Q : R[X]) (u : ℕ → R)
    (j : ℕ) : act (monomial n c * Q) u j = c * act Q u (n + j) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [mul_add, act_add, act_add, hP, hQ, mul_add]
  | monomial k d =>
    simp only [monomial_mul_monomial, act_eq_polySum]
    rw [sum_monomial_index _ (fun i c => c * u (i + j)) (zero_mul _),
      sum_monomial_index _ (fun i c => c * u (i + (n + j))) (zero_mul _), mul_assoc,
      show n + k + j = k + (n + j) by omega]

lemma act_mul {R : Type*} [CommSemiring R] (P Q : R[X]) (u : ℕ → R) (j : ℕ) :
    act (P * Q) u j = act P (act Q u) j := by
  induction P using Polynomial.induction_on' generalizing j with
  | add P P' hP hP' => rw [add_mul, act_add, act_add, hP, hP']
  | monomial k d =>
    rw [act_monomial_mul, act_eq_polySum (monomial k d),
      sum_monomial_index _ (fun i c => c * act Q u (i + j)) (zero_mul _)]

lemma act_sub_seq (Q : ℂ[X]) (u v : ℕ → ℂ) (j : ℕ) :
    act Q (fun n => u n - v n) j = act Q u j - act Q v j := by
  simp only [act, mul_sub, sum_sub_distrib]

lemma act_geom (Q : ℂ[X]) (c z : ℂ) (j : ℕ) :
    act Q (fun n => c * z ^ n) j = c * Q.eval z * z ^ j := by
  rw [act, eval_eq_sum_range, mul_sum, sum_mul]
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

lemma tendsto_act (Q : ℂ[X]) {u : ℕ → ℂ} (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (act Q u) atTop (𝓝 0) := by
  have : Tendsto (act Q u) atTop (𝓝 (∑ i ∈ range (Q.natDegree + 1), Q.coeff i * 0)) := by
    refine tendsto_finsetSum _ fun i _ => Tendsto.const_mul _ (hu.comp ?_)
    exact tendsto_atTop_mono (fun n => Nat.le_add_left n i) tendsto_id
  simpa using this

lemma act_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (Q : R[X]) (u : ℕ → R)
    (j : ℕ) : act (Q.map f) (fun n => f (u n)) j = f (act Q u j) := by
  rw [act_eq_sum _ _ _ (Nat.lt_succ_of_le natDegree_map_le), act, map_sum]
  exact sum_congr rfl fun i _ => by rw [coeff_map, map_mul]

/-- **Fatou's lemma for recurrences.** An integer sequence satisfying a rational recurrence
satisfies a monic integral one. -/
lemma exists_monic_recurrence {a : ℕ → ℤ} {P : ℚ[X]} (hP : P ≠ 0)
    (h : ∀ j, act P (fun n => (a n : ℚ)) j = 0) :
    ∃ c : ℤ[X], c.Monic ∧ ∀ j, act c a j = 0 := by
  classical
  let E : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℤ) :=
    { toFun := fun u n => u (n + 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let V : Submodule ℤ (ℕ → ℤ) :=
    { carrier := {u | ∀ j, act P (fun n => (u n : ℚ)) j = 0}
      zero_mem' := fun j => sum_eq_zero fun i _ => by simp
      add_mem' := fun {u v} hu hv j => by
        have h1 := hu j
        have h2 := hv j
        simp only [act] at h1 h2 ⊢
        have h3 := congrArg₂ (· + ·) h1 h2
        simp only [← sum_add_distrib, add_zero] at h3
        rw [← h3]
        exact sum_congr rfl fun i _ => by simp [mul_add]
      smul_mem' := fun c u hu j => by
        have h1 := hu j
        simp only [act] at h1 ⊢
        rw [← mul_zero (c : ℚ), ← h1, mul_sum]
        exact sum_congr rfl fun i _ => by simp; ring }
  have hEV : ∀ u ∈ V, E u ∈ V := by
    intro u hu j
    have h1 := hu (j + 1)
    rw [← h1]
    exact sum_congr rfl fun i _ => rfl
  set d := P.natDegree with hd
  let π : V →ₗ[ℤ] (Fin d → ℤ) :=
    { toFun := fun u i => u.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hπ : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    refine Subtype.ext (funext fun n => ?_)
    change u.1 n = 0
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n < d
      · exact congrFun hu ⟨n, hn⟩
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hn)
        have h1 := u.2 j
        simp only [act] at h1
        rw [sum_range_succ, sum_eq_zero fun i hi => by
          rw [mem_range] at hi
          rw [ih (i + j) (by omega)]; simp, zero_add] at h1
        have h2 := (mul_eq_zero.1 h1).resolve_left (leadingCoeff_ne_zero.2 hP)
        exact_mod_cast h2
  have hfin : Module.Finite ℤ V := Module.Finite.of_injective π hπ
  let EV : V →ₗ[ℤ] V := E.restrict hEV
  obtain ⟨c, hc, hcE⟩ := LinearMap.exists_monic_and_aeval_eq_zero ℤ EV
  refine ⟨c, hc, fun j => ?_⟩
  have hpow : ∀ (i : ℕ) (u : V) (j : ℕ), ((EV ^ i) u).1 j = u.1 (i + j) := by
    intro i
    induction i with
    | zero => intro u j; simp
    | succ i ih =>
      intro u j
      rw [pow_succ, Module.End.mul_apply, ih]
      change u.1 (i + j + 1) = _
      rw [show i + 1 + j = i + j + 1 by omega]
  have h1 := congrFun (congrArg Subtype.val (LinearMap.congr_fun hcE ⟨a, h⟩)) j
  rw [aeval_eq_sum_range] at h1
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
    Finset.sum_apply, Pi.smul_apply, hpow, smul_eq_mul] at h1
  exact h1

/-- **Pisot's theorem.** -/
theorem isPisot_of_summable {β lam : ℝ} (hβ : 1 < β) (hlam : lam ≠ 0) {a : ℕ → ℤ}
    (h : Summable fun n => (lam * β ^ n - a n) ^ 2) : IsPisot β := by
  classical
  have hβ0 : 0 < β := by linarith
  have hlam' : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  obtain ⟨N, hN⟩ := hankel_det_eq_zero hβ h
  obtain ⟨P, hP0, hP⟩ := exists_recurrence (a := fun n => (a n : ℚ)) hN
  obtain ⟨c, hc, hca⟩ := exists_monic_recurrence hP0 hP
  -- the error sequence
  let ε : ℕ → ℂ := fun n => (lam : ℂ) * (β : ℂ) ^ n - a n
  have hε : Tendsto ε atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 := h.tendsto_atTop_zero.sqrt
    simp only [Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h1
    refine h1.congr fun n => ?_
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; simp [ε]
  let A : ℕ → ℂ := fun n => a n
  have hA : A = fun n => (lam : ℂ) * (β : ℂ) ^ n - ε n := by funext n; simp [A, ε]
  have hβn : ∀ s : ℂ, Tendsto (fun n : ℕ => s * (β : ℂ) ^ n) atTop (𝓝 0) → s = 0 := by
    intro s hs
    by_contra hs0
    have h1 := hs.norm
    rw [norm_zero] at h1
    obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (norm_pos_iff.2 hs0))).exists
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hβ0.le] at hn
    have h2 : 1 ≤ β ^ n := one_le_pow₀ hβ.le
    nlinarith [norm_pos_iff.2 hs0]
  -- a polynomial that kills the sequence vanishes at `β`
  have hroot : ∀ Q : ℂ[X], (∀ j, act Q A j = 0) → Q.eval (β : ℂ) = 0 := by
    intro Q hQ
    have h1 : ∀ j, lam * Q.eval (β : ℂ) * (β : ℂ) ^ j = act Q ε j := by
      intro j
      have h2 := hQ j
      rw [hA, act_sub_seq, act_geom, sub_eq_zero] at h2
      exact h2
    have h2 := hβn _ ((tendsto_act Q hε).congr fun j => (h1 j).symm)
    exact (mul_eq_zero.1 h2).resolve_left hlam'
  have hQact : ∀ Q : ℚ[X], ∀ j, act (Q.map (algebraMap ℚ ℂ)) A j
      = algebraMap ℚ ℂ (act Q (fun n => (a n : ℚ)) j) := by
    intro Q j
    rw [← act_map]; congr 1
  have hint : IsIntegral ℤ β := by
    refine ⟨c, hc, ?_⟩
    have h1 : ∀ j, act (c.map (algebraMap ℤ ℂ)) A j = 0 := by
      intro j
      have := act_map (algebraMap ℤ ℂ) c a j
      rw [hca j, map_zero] at this
      exact this
    have h2 := hroot _ h1
    have h3 : ((eval₂ (algebraMap ℤ ℝ) β c : ℝ) : ℂ) = 0 := by
      rw [← h2, eval_map, ← Complex.ofRealHom_eq_coe, ← Complex.ofRealHom_eq_coe, hom_eval₂]
      congr 1
    exact_mod_cast h3
  refine ⟨hint, hβ, fun z hz hzβ => ?_⟩
  -- a rational annihilator of least degree
  have hex : ∃ n, ∃ Q : ℚ[X], Q ≠ 0 ∧ Q.natDegree = n ∧ ∀ j, act Q (fun n => (a n : ℚ)) j = 0 :=
    ⟨_, P, hP0, rfl, hP⟩
  obtain ⟨P₀, hP₀0, hP₀d, hP₀⟩ := Nat.find_spec hex
  have hmin : ∀ Q : ℚ[X], Q ≠ 0 → (∀ j, act Q (fun n => (a n : ℚ)) j = 0) →
      P₀.natDegree ≤ Q.natDegree := fun Q hQ0 hQ => by
    rw [hP₀d]; exact Nat.find_min' hex ⟨Q, hQ0, rfl, hQ⟩
  set q := minpoly ℚ β with hq
  have hintQ : IsIntegral ℚ β := hint.tower_top
  have hq0 : q ≠ 0 := minpoly.ne_zero hintQ
  have hdvd : q ∣ P₀ := by
    refine minpoly.dvd ℚ β ?_
    have h1 := hroot _ fun j => by rw [hQact, hP₀, map_zero]
    have h3 : ((aeval β P₀ : ℝ) : ℂ) = 0 := by
      rw [← h1, eval_map_algebraMap]
      exact (aeval_algebraMap_apply ℂ β P₀).symm
    exact_mod_cast h3
  obtain ⟨g, hg⟩ := hdvd
  have hg0 : g ≠ 0 := fun h0 => hP₀0 (by rw [hg, h0, mul_zero])
  have hqd : 0 < q.natDegree := minpoly.natDegree_pos hintQ
  have hdeg : P₀.natDegree = q.natDegree + g.natDegree := by rw [hg, natDegree_mul hq0 hg0]
  -- the derived rational sequence
  let a' : ℕ → ℚ := act g fun n => (a n : ℚ)
  have hqa' : ∀ j, act q a' j = 0 := fun j => by rw [← act_mul, ← hg]; exact hP₀ j
  have hmin' : ∀ Q : ℚ[X], Q ≠ 0 → (∀ j, act Q a' j = 0) → q.natDegree ≤ Q.natDegree := by
    intro Q hQ0 hQ
    have := hmin (Q * g) (mul_ne_zero hQ0 hg0) fun j => by rw [act_mul]; exact hQ j
    rw [natDegree_mul hQ0 hg0, hdeg] at this
    omega
  -- split off the root `z`
  set qc := q.map (algebraMap ℚ ℂ) with hqc
  have hzr : qc.IsRoot z := by rw [IsRoot, hqc, eval_map_algebraMap]; exact hz
  set w := qc /ₘ (X - C z) with hw
  have hwq : (X - C z) * w = qc := mul_divByMonic_eq_iff_isRoot.2 hzr
  have hqcd : qc.natDegree = q.natDegree := natDegree_map _
  have hwd : w.natDegree = q.natDegree - 1 := by
    rw [hw, natDegree_divByMonic _ (monic_X_sub_C z), natDegree_X_sub_C, hqcd]
  have hwm : w.leadingCoeff = 1 := by
    have h1 : qc.leadingCoeff = 1 := ((minpoly.monic hintQ).map _).leadingCoeff
    rw [← hwq, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at h1
    exact h1
  have hwβ : w.eval (β : ℂ) = 0 := by
    have h1 : qc.eval (β : ℂ) = 0 := by
      rw [hqc, eval_map_algebraMap]
      have := aeval_algebraMap_apply ℂ β q
      rw [minpoly.aeval, map_zero] at this
      exact this
    rw [← hwq, eval_mul, eval_sub, eval_X, eval_C] at h1
    exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hzβ.symm)
  let A' : ℕ → ℂ := fun n => algebraMap ℚ ℂ (a' n)
  have hA'g : A' = act (g.map (algebraMap ℚ ℂ)) A := by
    funext j; exact (hQact g j).symm
  let y : ℕ → ℂ := act w A'
  -- `y` is geometric with ratio `z`
  have hy1 : ∀ j, y (j + 1) = z * y j := by
    intro j
    have h1 : act (X - C z) y j = 0 := by
      change act (X - C z) (act w A') j = 0
      rw [← act_mul, hwq, hqc]
      change act (q.map (algebraMap ℚ ℂ)) (fun n => algebraMap ℚ ℂ (a' n)) j = 0
      rw [act_map, hqa', map_zero]
    rw [act, natDegree_X_sub_C, sum_range_succ, sum_range_one] at h1
    simp only [coeff_sub, coeff_X_zero, coeff_C_zero, coeff_X_one, coeff_C_succ, zero_sub,
      sub_zero, one_mul, zero_add] at h1
    rw [add_comm j 1]
    linear_combination h1
  have hy2 : ∀ j, y j = y 0 * z ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [hy1, ih, pow_succ]; ring
  -- `y` tends to zero
  have hy3 : Tendsto y atTop (𝓝 0) := by
    have h1 : ∀ j, y j = 0 - act (w * g.map (algebraMap ℚ ℂ)) ε j := by
      intro j
      change act w A' j = _
      rw [hA'g, ← act_mul, hA, act_sub_seq, act_geom, eval_mul, hwβ]
      ring
    have h2 := (tendsto_act (w * g.map (algebraMap ℚ ℂ)) hε).const_sub 0
    rw [sub_zero] at h2
    exact h2.congr fun j => (h1 j).symm
  -- `y 0 ≠ 0`, by descending the coefficients of `w` to the rationals
  have hy0 : y 0 ≠ 0 := by
    intro h0
    have hy4 : ∀ j, y j = 0 := fun j => by rw [hy2, h0, zero_mul]
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℂ →ₗ[ℚ] ℚ, ψ 1 = 1 := by
      obtain ⟨ψ, hψ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
        (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
      exact ⟨ψ, by simpa using LinearMap.congr_fun hψ 1⟩
    set Q : ℚ[X] := ∑ i ∈ range (w.natDegree + 1), C (ψ (w.coeff i)) * X ^ i with hQ
    have hQc : ∀ i, i < w.natDegree + 1 → Q.coeff i = ψ (w.coeff i) := by
      intro i hi
      rw [hQ, finsetSum_coeff]
      simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_range.2 hi)]
    have hQd : Q.natDegree < w.natDegree + 1 := by
      refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := w.natDegree) _ _ fun i hi => ?_)
        (Nat.lt_succ_self _)
      exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 (mem_range.1 hi))
    have hQ0 : Q ≠ 0 := by
      intro h1
      have h2 := hQc w.natDegree (Nat.lt_succ_self _)
      rw [h1, coeff_zero, show w.coeff w.natDegree = 1 from hwm, hψ] at h2
      exact zero_ne_one h2
    have hQa : ∀ j, act Q a' j = 0 := by
      intro j
      rw [act_eq_sum _ _ _ hQd]
      have h1 := congrArg ψ (hy4 j)
      rw [map_zero] at h1
      change ψ (∑ i ∈ range (w.natDegree + 1), w.coeff i * A' (i + j)) = 0 at h1
      rw [map_sum] at h1
      rw [← h1]
      refine sum_congr rfl fun i hi => ?_
      rw [hQc i (mem_range.1 hi), mul_comm (w.coeff i)]
      change _ = ψ (algebraMap ℚ ℂ (a' (i + j)) * w.coeff i)
      rw [← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    have := hmin' Q hQ0 hQa
    omega
  -- conclusion
  by_contra hz1
  rw [not_lt] at hz1
  have h1 := hy3.norm
  rw [norm_zero] at h1
  obtain ⟨n, hn⟩ := (h1.eventually (gt_mem_nhds (norm_pos_iff.2 hy0))).exists
  rw [hy2, norm_mul, norm_pow] at hn
  have h2 : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hz1
  nlinarith [norm_pos_iff.2 hy0]

end PisotRajchmanNormality
