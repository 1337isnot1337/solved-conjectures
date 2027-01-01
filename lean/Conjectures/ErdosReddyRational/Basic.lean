import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Rational approximation on the ray: definitions and elementary reductions

`R n h` is the infimum, over complex polynomials `P, Q` of degree at most `n` with `Q`
zero free on `[0, ∞)`, of the supremum over `[0, ∞)` of `‖h x - P x / Q x‖`.
`IsRat S n r` says that the real function `r` agrees on `S` with a quotient of real
polynomials of degree at most `n` whose denominator has no zero on `S`.
-/

open Polynomial Set Filter Topology
open scoped ENNReal ComplexConjugate

namespace ErdosReddyRational

/-- `P/Q` is a competitor of degree `n`: both degrees are at most `n` and `Q` has no zero on
the ray `[0, ∞)`. -/
def Admissible (n : ℕ) (P Q : ℂ[X]) : Prop :=
  P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧ ∀ x : ℝ, 0 ≤ x → Q.eval (x : ℂ) ≠ 0

/-- The supremum norm on `[0, ∞)` of `h - P/Q`. -/
noncomputable def rayError (h : ℝ → ℝ) (P Q : ℂ[X]) : ℝ≥0∞ :=
  ⨆ x ∈ Ici (0 : ℝ), ‖(h x : ℂ) - P.eval (x : ℂ) / Q.eval (x : ℂ)‖ₑ

/-- The error of best rational approximation of degree `n` to `h` on `[0, ∞)`. -/
noncomputable def R (n : ℕ) (h : ℝ → ℝ) : ℝ≥0∞ :=
  ⨅ (P : ℂ[X]) (Q : ℂ[X]) (_ : Admissible n P Q), rayError h P Q

lemma R_le_rayError {n : ℕ} {h : ℝ → ℝ} {P Q : ℂ[X]} (hPQ : Admissible n P Q) :
    R n h ≤ rayError h P Q :=
  iInf_le_of_le P (iInf_le_of_le Q (iInf_le_of_le hPQ le_rfl))

lemma exists_of_R_lt {n : ℕ} {h : ℝ → ℝ} {e : ℝ} (he : R n h < ENNReal.ofReal e) :
    ∃ P Q : ℂ[X], Admissible n P Q ∧
      ∀ x : ℝ, 0 ≤ x → ‖(h x : ℂ) - P.eval (x : ℂ) / Q.eval (x : ℂ)‖ < e := by
  simp only [R, iInf_lt_iff] at he
  obtain ⟨P, Q, hPQ, hlt⟩ := he
  refine ⟨P, Q, hPQ, fun x hx => ?_⟩
  have h1 : ‖(h x : ℂ) - P.eval (x : ℂ) / Q.eval (x : ℂ)‖ₑ ≤ rayError h P Q :=
    le_iSup₂ (f := fun (x : ℝ) (_ : x ∈ Ici (0 : ℝ)) =>
      ‖(h x : ℂ) - P.eval (x : ℂ) / Q.eval (x : ℂ)‖ₑ) x hx
  have h2 := h1.trans_lt hlt
  rw [← ofReal_norm] at h2
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 h2).1

lemma R_le_of_admissible {n : ℕ} {h : ℝ → ℝ} {P Q : ℂ[X]} {e : ℝ} (hPQ : Admissible n P Q)
    (he : ∀ x : ℝ, 0 ≤ x → ‖(h x : ℂ) - P.eval (x : ℂ) / Q.eval (x : ℂ)‖ ≤ e) :
    R n h ≤ ENNReal.ofReal e := by
  refine (R_le_rayError hPQ).trans (iSup₂_le fun x hx => ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (he x hx)

lemma R_anti {n m : ℕ} (hnm : n ≤ m) (h : ℝ → ℝ) : R m h ≤ R n h := by
  refine le_iInf fun P => le_iInf fun Q => le_iInf fun hPQ => ?_
  exact R_le_rayError ⟨hPQ.1.trans hnm, hPQ.2.1.trans hnm, hPQ.2.2⟩

lemma R_congr {n : ℕ} {h g : ℝ → ℝ} (hg : ∀ x, 0 ≤ x → h x = g x) : R n h = R n g := by
  have : ∀ P Q : ℂ[X], rayError h P Q = rayError g P Q := fun P Q =>
    iSup_congr fun x => iSup_congr fun hx => by rw [hg x hx]
  simp only [R, this]

/-! ## Real rational functions -/

/-- `r` is, on the set `S`, a quotient of real polynomials of degree at most `n` whose
denominator does not vanish on `S`. -/
def IsRat (S : Set ℝ) (n : ℕ) (r : ℝ → ℝ) : Prop :=
  ∃ P Q : ℝ[X], P.natDegree ≤ n ∧ Q.natDegree ≤ n ∧
    ∀ x ∈ S, Q.eval x ≠ 0 ∧ r x = P.eval x / Q.eval x

namespace IsRat
variable {S T : Set ℝ} {n m : ℕ} {r s : ℝ → ℝ}

lemma mono (h : IsRat S n r) (hnm : n ≤ m) : IsRat S m r := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  exact ⟨P, Q, hP.trans hnm, hQ.trans hnm, h⟩

lemma mono_set (h : IsRat S n r) (hT : T ⊆ S) : IsRat T n r := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  exact ⟨P, Q, hP, hQ, fun x hx => h x (hT hx)⟩

lemma congr (h : IsRat S n r) (hs : ∀ x ∈ S, s x = r x) : IsRat S n s := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  exact ⟨P, Q, hP, hQ, fun x hx => ⟨(h x hx).1, (hs x hx).trans (h x hx).2⟩⟩

lemma poly (P : ℝ[X]) (hP : P.natDegree ≤ n) : IsRat S n (fun x => P.eval x) :=
  ⟨P, 1, hP, by simp, fun x _ => by simp⟩

lemma const (c : ℝ) : IsRat S n (fun _ => c) := by
  simpa using poly (S := S) (n := n) (C c) (by simp)

lemma id : IsRat S 1 (fun x => x) := by
  simpa using poly (S := S) (n := 1) X natDegree_X_le

lemma add (h : IsRat S n r) (h' : IsRat S m s) : IsRat S (n + m) (fun x => r x + s x) := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  obtain ⟨P', Q', hP', hQ', h'⟩ := h'
  refine ⟨P * Q' + P' * Q, Q * Q', ?_, ?_, fun x hx => ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by omega)
    · exact natDegree_mul_le.trans (by omega)
  · exact natDegree_mul_le.trans (by omega)
  · obtain ⟨h1, h2⟩ := h x hx
    obtain ⟨h3, h4⟩ := h' x hx
    refine ⟨by simpa using ⟨h1, h3⟩, ?_⟩
    simp only [h2, h4, eval_add, eval_mul]
    field_simp

lemma mul (h : IsRat S n r) (h' : IsRat S m s) : IsRat S (n + m) (fun x => r x * s x) := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  obtain ⟨P', Q', hP', hQ', h'⟩ := h'
  refine ⟨P * P', Q * Q', natDegree_mul_le.trans (by omega), natDegree_mul_le.trans (by omega),
    fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx
  obtain ⟨h3, h4⟩ := h' x hx
  refine ⟨by simpa using ⟨h1, h3⟩, ?_⟩
  simp only [h2, h4, eval_mul]
  field_simp

lemma const_mul (h : IsRat S n r) (c : ℝ) : IsRat S n (fun x => c * r x) := by
  simpa using (const (S := S) (n := 0) c).mul h

lemma sub_const (h : IsRat S n r) (c : ℝ) : IsRat S n (fun x => r x - c) := by
  simpa [sub_eq_add_neg] using h.add (const (S := S) (n := 0) (-c))

lemma neg (h : IsRat S n r) : IsRat S n (fun x => -r x) := by
  simpa using h.const_mul (-1)

lemma inv (h : IsRat S n r) (h0 : ∀ x ∈ S, r x ≠ 0) : IsRat S n (fun x => (r x)⁻¹) := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  refine ⟨Q, P, hQ, hP, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h x hx
  have h3 := h0 x hx
  rw [h2] at h3
  refine ⟨fun hP0 => h3 (by simp [hP0]), ?_⟩
  show (r x)⁻¹ = _
  rw [h2, inv_div]

lemma sum {ι : Type*} (t : Finset ι) {r : ι → ℝ → ℝ} {d : ι → ℕ}
    (h : ∀ i ∈ t, IsRat S (d i) (r i)) :
    IsRat S (∑ i ∈ t, d i) (fun x => ∑ i ∈ t, r i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using const (S := S) (n := 0) 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Precomposition with an affine map. -/
lemma comp_affine (h : IsRat T n r) (a b : ℝ) (hab : ∀ x ∈ S, a * x + b ∈ T) :
    IsRat S n (fun x => r (a * x + b)) := by
  obtain ⟨P, Q, hP, hQ, h⟩ := h
  have hd : ∀ U : ℝ[X], U.natDegree ≤ n → (U.comp (C a * X + C b)).natDegree ≤ n := by
    intro U hU
    refine natDegree_comp_le.trans ?_
    have : (C a * X + C b : ℝ[X]).natDegree ≤ 1 := natDegree_linear_le
    calc _ ≤ n * 1 := Nat.mul_le_mul hU this
      _ = n := mul_one n
  refine ⟨_, _, hd P hP, hd Q hQ, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := h _ (hab x hx)
  simpa [eval_comp] using ⟨h1, h2⟩

end IsRat

lemma eval_map_ofReal (P : ℝ[X]) (x : ℝ) :
    (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [show (x : ℂ) = algebraMap ℝ ℂ x from rfl, eval_map_apply]
  rfl

/-- A real rational function on the ray that is uniformly close to `h` bounds `R n h`. -/
lemma R_le_of_isRat {n : ℕ} {h r : ℝ → ℝ} {e : ℝ} (hr : IsRat (Ici 0) n r)
    (he : ∀ x : ℝ, 0 ≤ x → |h x - r x| ≤ e) : R n h ≤ ENNReal.ofReal e := by
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := hr
  refine R_le_of_admissible (P := P.map (algebraMap ℝ ℂ)) (Q := Q.map (algebraMap ℝ ℂ))
    ⟨natDegree_map_le.trans hP, natDegree_map_le.trans hQ, fun x hx => ?_⟩ fun x hx => ?_
  · rw [eval_map_ofReal]
    exact_mod_cast (hPQ x hx).1
  · rw [eval_map_ofReal, eval_map_ofReal, ← Complex.ofReal_div, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, ← (hPQ x hx).2]
    exact he x hx

/-- The polynomial formed by the real parts of the coefficients. -/
noncomputable def rePoly (A : ℂ[X]) : ℝ[X] :=
  ∑ i ∈ Finset.range (A.natDegree + 1), C (A.coeff i).re * X ^ i

lemma eval_rePoly (A : ℂ[X]) (x : ℝ) : (rePoly A).eval x = (A.eval (x : ℂ)).re := by
  rw [rePoly, eval_finsetSum, A.eval_eq_sum_range, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_pow, Complex.re_mul_ofReal]
  simp

lemma natDegree_rePoly_le (A : ℂ[X]) : (rePoly A).natDegree ≤ A.natDegree :=
  natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_C_mul_X_pow_le _ _).trans (by simpa using hi)

/-- The real part of a complex rational approximant of degree `n` is a real rational function
of degree at most `2 n` which approximates a real target at least as well. -/
lemma exists_real_of_R_lt {n : ℕ} {h : ℝ → ℝ} {e : ℝ} (he : R n h < ENNReal.ofReal e) :
    ∃ u, IsRat (Ici 0) (2 * n) u ∧ ∀ x : ℝ, 0 ≤ x → |h x - u x| < e := by
  obtain ⟨P, Q, ⟨hP, hQ, hQ0⟩, hlt⟩ := exists_of_R_lt he
  set Qb := Q.map (starRingEnd ℂ) with hQb
  have hQbd : Qb.natDegree ≤ n := natDegree_map_le.trans hQ
  have hQbe : ∀ x : ℝ, Qb.eval (x : ℂ) = conj (Q.eval (x : ℂ)) := by
    intro x
    rw [hQb]
    conv_lhs => rw [← Complex.conj_ofReal x]
    rw [eval_map_apply]
  refine ⟨fun x => (P.eval (x : ℂ) / Q.eval (x : ℂ)).re,
    ⟨rePoly (P * Qb), rePoly (Q * Qb), ?_, ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
  · exact (natDegree_rePoly_le _).trans (natDegree_mul_le.trans (by omega))
  · exact (natDegree_rePoly_le _).trans (natDegree_mul_le.trans (by omega))
  · have hq := hQ0 x hx
    have hN : (Q * Qb).eval (x : ℂ) = (Complex.normSq (Q.eval (x : ℂ)) : ℂ) := by
      rw [eval_mul, hQbe, Complex.mul_conj]
    have hpos : 0 < Complex.normSq (Q.eval (x : ℂ)) := Complex.normSq_pos.2 hq
    refine ⟨?_, ?_⟩
    · rw [eval_rePoly, hN, Complex.ofReal_re]
      exact hpos.ne'
    · rw [eval_rePoly, eval_rePoly, hN, Complex.ofReal_re, eval_mul, hQbe]
      show (P.eval (x : ℂ) / Q.eval (x : ℂ)).re = _
      rw [Complex.div_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
  · refine lt_of_le_of_lt ?_ (hlt x hx)
    have := Complex.abs_re_le_norm ((h x : ℂ) - P.eval (x : ℂ) / Q.eval (x : ℂ))
    simpa using this

/-! ## The reductions of Section 1 -/

/-- Errors tend to zero for a continuous function on the ray with a finite limit. -/
theorem tendsto_R_zero {h : ℝ → ℝ} {L : ℝ} (hc : ContinuousOn h (Ici 0))
    (hl : Tendsto h atTop (𝓝 L)) : Tendsto (fun n => R n h) atTop (𝓝 0) := by
  classical
  set g : ℝ → ℝ := fun t => if t < 1 then h (t / (1 - t)) else L with hg
  have hmaps : ∀ t ∈ Ico (0 : ℝ) 1, t / (1 - t) ∈ Ici (0 : ℝ) := fun t ht =>
    div_nonneg ht.1 (by linarith [ht.2])
  have hgc : ContinuousOn g (Icc 0 1) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h1 | h1
    · have hcont : ContinuousWithinAt (fun s => h (s / (1 - s))) (Ico 0 1) t := by
        refine (hc _ (hmaps t ⟨ht.1, h1⟩)).comp (f := fun s : ℝ => s / (1 - s)) ?_ hmaps
        exact (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
          (sub_ne_zero.2 h1.ne')).continuousWithinAt
      have hnhds : Ico (0 : ℝ) 1 ∈ 𝓝[Icc 0 1] t := by
        refine mem_nhdsWithin.2 ⟨Iio 1, isOpen_Iio, h1, fun s hs => ⟨hs.2.1, hs.1⟩⟩
      refine (hcont.mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq ?_ (ite_eq_left h1)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with s hs
      exact ite_eq_left hs
    · subst h1
      have hg1 : g 1 = L := by simp [hg]
      rw [ContinuousWithinAt, hg1]
      have hsplit : Icc (0 : ℝ) 1 ⊆ Ico 0 1 ∪ {1} := fun s hs => by
        rcases lt_or_eq_of_le hs.2 with h2 | h2
        · exact Or.inl ⟨hs.1, h2⟩
        · exact Or.inr h2
      refine Tendsto.mono_left ?_ (nhdsWithin_mono _ hsplit)
      rw [nhdsWithin_union]
      refine Tendsto.sup ?_ ?_
      · have htop : Tendsto (fun s : ℝ => s / (1 - s)) (𝓝[Ico 0 1] 1) atTop := by
          have h1 : Tendsto (fun s : ℝ => 1 - s) (𝓝[Ico 0 1] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have : Tendsto (fun s : ℝ => 1 - s) (𝓝 1) (𝓝 (1 - 1)) :=
                tendsto_const_nhds.sub tendsto_id
              rw [sub_self] at this
              exact this.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with s hs
              exact sub_pos.2 hs.2
          have h2 := h1.inv_tendsto_nhdsGT_zero
          have h3 : Tendsto (fun s : ℝ => s) (𝓝[Ico 0 1] 1) (𝓝 1) :=
            tendsto_id.mono_left nhdsWithin_le_nhds
          exact h3.pos_mul_atTop one_pos h2
        refine (hl.comp htop).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (ite_eq_left hs.2).symm
      · rw [nhdsWithin_singleton]
        exact hg1 ▸ tendsto_pure_nhds g 1
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨e, he0, heε⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
    rcases eq_or_ne ε ∞ with rfl | hfin
    · exact ⟨1, one_pos, le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hfin, ENNReal.ofReal_toReal_le⟩
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hgc e he0
  refine ⟨p.natDegree, fun n hn => le_trans (R_anti hn h) (le_trans ?_ heε)⟩
  have h1x : ∀ x ∈ Ici (0 : ℝ), 1 + x ≠ 0 := fun x hx => by
    have : (0 : ℝ) ≤ x := hx
    positivity
  have hq : IsRat (Ici 0) 1 (fun x => x / (1 + x)) := by
    refine ⟨X, 1 + X, natDegree_X_le, ?_, fun x hx => ⟨by simpa using h1x x hx, by simp⟩⟩
    exact (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
  have hrat : IsRat (Ici 0) p.natDegree (fun x => p.eval (x / (1 + x))) := by
    set N := p.natDegree
    refine ⟨∑ i ∈ Finset.range (N + 1), C (p.coeff i) * X ^ i * (1 + X) ^ (N - i),
      (1 + X) ^ N, ?_, ?_, fun x hx => ?_⟩
    · have h1 : (1 + X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
      refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have hi' : i ≤ N := by simpa using Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      refine natDegree_mul_le.trans ?_
      have h2 := natDegree_C_mul_X_pow_le (p.coeff i) i
      have h3 : ((1 + X : ℝ[X]) ^ (N - i)).natDegree ≤ (N - i) * 1 :=
        natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1)
      omega
    · have h1 : (1 + X : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) natDegree_X_le)
      exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ h1).trans (mul_one N).le)
    · have hx1 := h1x x hx
      refine ⟨by simpa using pow_ne_zero _ hx1, ?_⟩
      show p.eval (x / (1 + x)) = _
      rw [eq_div_iff (by simpa using pow_ne_zero _ hx1), p.eval_eq_sum_range, Finset.sum_mul,
        eval_finsetSum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
      rw [div_pow, ← pow_sub_mul_pow (1 + x) hi']
      field_simp
  refine R_le_of_isRat hrat fun x hx => ?_
  have hx0 : (0 : ℝ) < 1 + x := by linarith
  have ht : x / (1 + x) < 1 := (div_lt_one hx0).2 (by linarith)
  have htm : x / (1 + x) ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hx hx0.le, ht.le⟩
  have hgx : g (x / (1 + x)) = h x := by
    have h2 : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp; ring
    have : x / (1 + x) / (1 - x / (1 + x)) = x := by rw [h2]; field_simp
    simp only [hg, ite_eq_left ht, this]
  rw [← hgx, abs_sub_comm]
  exact (hp _ htm).le

/-- Reciprocals: if `m ≤ |h|` on the ray and `R n h < m/2`, the error for `1/h` is at most
`2 m⁻²` times a level `e` above `R n h`. This is (6). -/
lemma R_inv_le {n : ℕ} {h : ℝ → ℝ} {m e : ℝ} (hm : 0 < m) (hh : ∀ x, 0 ≤ x → m ≤ |h x|)
    (he : R n h < ENNReal.ofReal e) (hem : e ≤ m / 2) :
    R n (fun x => (h x)⁻¹) ≤ ENNReal.ofReal (2 / m ^ 2 * e) := by
  obtain ⟨P, Q, ⟨hP, hQ, hQ0⟩, hlt⟩ := exists_of_R_lt he
  have key : ∀ x : ℝ, 0 ≤ x → m / 2 ≤ ‖P.eval (x : ℂ) / Q.eval (x : ℂ)‖ := by
    intro x hx
    have h1 := hlt x hx
    have h2 := norm_sub_norm_le (h x : ℂ) (P.eval (x : ℂ) / Q.eval (x : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    linarith [hh x hx]
  have hP0 : ∀ x : ℝ, 0 ≤ x → P.eval (x : ℂ) ≠ 0 := by
    intro x hx h0
    have := key x hx
    rw [h0, zero_div, norm_zero] at this
    linarith
  refine R_le_of_admissible (P := Q) (Q := P) ⟨hQ, hP, hP0⟩ fun x hx => ?_
  set r := P.eval (x : ℂ) / Q.eval (x : ℂ) with hr
  have hr0 : r ≠ 0 := div_ne_zero (hP0 x hx) (hQ0 x hx)
  have hh0 : (h x : ℂ) ≠ 0 := by
    have : 0 < |h x| := lt_of_lt_of_le hm (hh x hx)
    exact_mod_cast abs_pos.1 this
  have h1 : Q.eval (x : ℂ) / P.eval (x : ℂ) = r⁻¹ := by rw [hr, inv_div]
  rw [h1, Complex.ofReal_inv, inv_sub_inv hh0 hr0, norm_div, norm_mul, norm_sub_rev,
    Complex.norm_real, Real.norm_eq_abs]
  have h2 := (hlt x hx).le
  have h3 := key x hx
  have h4 := hh x hx
  have he0 : 0 ≤ e := le_trans (norm_nonneg _) h2
  have h5 : m ^ 2 / 2 ≤ |h x| * ‖r‖ := by
    calc m ^ 2 / 2 = m * (m / 2) := by ring
      _ ≤ |h x| * ‖r‖ := mul_le_mul h4 h3 (by positivity) (abs_nonneg _)
  calc ‖(h x : ℂ) - r‖ / (|h x| * ‖r‖) ≤ e / (m ^ 2 / 2) :=
        div_le_div₀ he0 h2 (by positivity) h5
    _ = 2 / m ^ 2 * e := by ring

/-- `R n (c - h) = R n h`, so in particular for the reflection `h ↦ 3 - h`. -/
lemma R_const_sub (n : ℕ) (c : ℝ) (h : ℝ → ℝ) : R n (fun x => c - h x) = R n h := by
  have key : ∀ g : ℝ → ℝ, R n (fun x => c - g x) ≤ R n g := by
    intro g
    refine le_iInf fun P => le_iInf fun Q => le_iInf fun ⟨hP, hQ, hQ0⟩ => ?_
    have hPQ : Admissible n (C (c : ℂ) * Q - P) Q := by
      refine ⟨(natDegree_sub_le _ _).trans (max_le ?_ hP), hQ, hQ0⟩
      exact (natDegree_C_mul_le _ _).trans hQ
    refine (R_le_rayError hPQ).trans (le_of_eq ?_)
    refine iSup_congr fun x => iSup_congr fun hx => ?_
    have hq := hQ0 x hx
    have : ((c - g x : ℝ) : ℂ) - (C (c : ℂ) * Q - P).eval (x : ℂ) / Q.eval (x : ℂ)
        = -((g x : ℂ) - P.eval (x : ℂ) / Q.eval (x : ℂ)) := by
      simp only [eval_sub, eval_mul, eval_C]
      push_cast
      field_simp
      ring
    rw [this, enorm_neg]
  refine le_antisymm (key h) ?_
  refine le_trans (le_of_eq (R_congr fun x _ => ?_)) (key fun x => c - h x)
  ring

/-- Dilation of the variable does not change the errors. -/
lemma R_comp_mul (n : ℕ) {a : ℝ} (ha : 0 < a) (h : ℝ → ℝ) :
    R n (fun x => h (a * x)) = R n h := by
  have key : ∀ (b : ℝ), 0 < b → ∀ g : ℝ → ℝ, R n (fun x => g (b * x)) ≤ R n g := by
    intro b hb g
    refine le_iInf fun P => le_iInf fun Q => le_iInf fun ⟨hP, hQ, hQ0⟩ => ?_
    have hd : ∀ U : ℂ[X], U.natDegree ≤ n → (U.comp (C (b : ℂ) * X)).natDegree ≤ n := by
      intro U hU
      refine natDegree_comp_le.trans ?_
      have : (C (b : ℂ) * X : ℂ[X]).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans natDegree_X_le
      calc _ ≤ n * 1 := Nat.mul_le_mul hU this
        _ = n := mul_one n
    have he : ∀ (U : ℂ[X]) (x : ℝ), (U.comp (C (b : ℂ) * X)).eval (x : ℂ)
        = U.eval ((b * x : ℝ) : ℂ) := fun U x => by simp [eval_comp]
    have hPQ : Admissible n (P.comp (C (b : ℂ) * X)) (Q.comp (C (b : ℂ) * X)) :=
      ⟨hd P hP, hd Q hQ, fun x hx => by
        rw [he]; exact hQ0 _ (mul_nonneg hb.le hx)⟩
    refine (R_le_rayError hPQ).trans (iSup₂_le fun x hx => ?_)
    rw [he, he]
    exact le_iSup₂ (f := fun (y : ℝ) (_ : y ∈ Ici (0 : ℝ)) =>
      ‖(g y : ℂ) - P.eval (y : ℂ) / Q.eval (y : ℂ)‖ₑ) (b * x) (mul_nonneg hb.le hx)
  refine le_antisymm (key a ha h) ?_
  refine le_trans (le_of_eq (R_congr fun x _ => ?_)) (key a⁻¹ (inv_pos.2 ha) fun x => h (a * x))
  rw [mul_inv_cancel_left₀ ha.ne']

end ErdosReddyRational
