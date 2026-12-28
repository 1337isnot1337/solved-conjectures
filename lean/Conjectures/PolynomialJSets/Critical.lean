import Conjectures.PolynomialJSets.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bounding the variables of two matched polynomial values

This is the lemma of Section 3 of `SPLITTING.md`: if `P(Y)`, after a permutation of the variables,
and `Q(Z)` differ by a large integer, then `Y` and `Z` contain only variables that come from the
coefficients of `P` and `Q`. The written proof counts critical values over an algebraic closure. Here
all variables but one are replaced by complex numbers from a bounded region, chosen so that the
leading coefficients of `P` and `Q` stay away from zero, and the critical values are bounded with
Cauchy's root bound.
-/

namespace PolynomialJSets

open scoped NNReal

section Complex

open Polynomial

/-- If `P(A) - Q(B)` is a constant and one of `A, B` is not constant, the constant is a difference
of critical values. -/
theorem critical (P Q A B : ℂ[X]) (c : ℂ) (hP : 2 ≤ P.natDegree) (hQ : 2 ≤ Q.natDegree)
    (h : P.comp A - Q.comp B = C c) (hne : 0 < A.natDegree ∨ 0 < B.natDegree) :
    ∃ v w, P.derivative.eval v = 0 ∧ Q.derivative.eval w = 0 ∧ c = P.eval v - Q.eval w := by
  have hdeg : P.natDegree * A.natDegree = Q.natDegree * B.natDegree := by
    have e : P.comp A = Q.comp B + C c := by rw [← h]; ring
    rw [← natDegree_comp, ← natDegree_comp, e, natDegree_add_C]
  have hA : 0 < A.natDegree := by
    rcases hne with h | h
    · exact h
    · by_contra h0
      have h1 : A.natDegree = 0 := by omega
      rw [h1, mul_zero] at hdeg
      have := Nat.mul_pos (by omega : 0 < Q.natDegree) h
      omega
  have hB : 0 < B.natDegree := by
    by_contra h0
    have h1 : B.natDegree = 0 := by omega
    rw [h1, mul_zero] at hdeg
    have := Nat.mul_pos (by omega : 0 < P.natDegree) hA
    omega
  have hder : A.derivative * P.derivative.comp A = B.derivative * Q.derivative.comp B := by
    have := congrArg derivative h
    rw [derivative_sub, derivative_comp, derivative_comp, derivative_C] at this
    exact sub_eq_zero.1 this
  have dne : ∀ A : ℂ[X], 0 < A.natDegree → A.derivative ≠ 0 := by
    intro A hA h0
    have := derivative_eq_zero.1 h0
    omega
  have hcop : ¬ IsCoprime (P.derivative.comp A) (Q.derivative.comp B) := by
    intro hco
    have h1 : P.derivative.comp A ∣ B.derivative :=
      hco.dvd_of_dvd_mul_right ⟨A.derivative, by rw [← hder, mul_comm]⟩
    have h2 : Q.derivative.comp B ∣ A.derivative :=
      hco.symm.dvd_of_dvd_mul_right ⟨B.derivative, by rw [hder, mul_comm]⟩
    have h3 := natDegree_le_of_dvd h1 (dne B hB)
    have h4 := natDegree_le_of_dvd h2 (dne A hA)
    rw [natDegree_comp, natDegree_derivative, natDegree_derivative] at h3 h4
    have h5 : 1 * A.natDegree ≤ (P.natDegree - 1) * A.natDegree := Nat.mul_le_mul_right _ (by omega)
    have h6 : 1 * B.natDegree ≤ (Q.natDegree - 1) * B.natDegree := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨z, h1, h2⟩ : ∃ z, (P.derivative.comp A).eval z = 0 ∧ (Q.derivative.comp B).eval z = 0 := by
    by_contra hno
    apply hcop
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro a
    by_contra hh
    push Not at hh
    exact hno ⟨a, by simpa using hh.1, by simpa using hh.2⟩
  refine ⟨A.eval z, B.eval z, by rwa [eval_comp] at h1, by rwa [eval_comp] at h2, ?_⟩
  have := congrArg (eval z) h
  simpa [eval_comp] using this.symm

/-- Critical values are bounded in terms of the degree, a bound for the coefficients, and a lower
bound for the leading coefficient. -/
theorem critical_value_bound (n : ℕ) (hn : 2 ≤ n) (b : ℝ≥0) : ∃ R : ℝ, ∀ P : ℂ[X],
    P.natDegree = n → (∀ i, ‖P.coeff i‖₊ ≤ b) → 1 ≤ 2 * ‖P.leadingCoeff‖₊ →
    ∀ v, P.derivative.eval v = 0 → ‖P.eval v‖ ≤ R := by
  let r : ℝ≥0 := 2 * (b * n) + 1
  refine ⟨∑ i ∈ Finset.range (n + 1), (b : ℝ) * (r : ℝ) ^ i, fun P hP hb hl v hv => ?_⟩
  have hdeg : P.derivative.natDegree = n - 1 := by rw [natDegree_derivative, hP]
  have hlead : P.derivative.leadingCoeff = P.leadingCoeff * n := by
    rw [leadingCoeff, hdeg, coeff_derivative, leadingCoeff, hP, show n - 1 + 1 = n by omega]
    congr 1
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hl' : 1 ≤ 2 * ‖P.derivative.leadingCoeff‖₊ := by
    rw [hlead, nnnorm_mul, ← mul_assoc]
    refine hl.trans (le_mul_of_one_le_right (zero_le) ?_)
    rw [Complex.nnnorm_natCast]
    exact_mod_cast (by omega : 1 ≤ n)
  have hne : P.derivative ≠ 0 := by
    rintro h0; rw [h0] at hl'; simp at hl'
  have h1 := IsRoot.norm_lt_cauchyBound hne hv
  have h2 : cauchyBound P.derivative ≤ r := by
    rw [cauchyBound]
    refine add_le_add_left ?_ 1
    have h3 : (Finset.range P.derivative.natDegree).sup (‖P.derivative.coeff ·‖₊) ≤ b * n := by
      refine Finset.sup_le fun i hi => ?_
      rw [hdeg, Finset.mem_range] at hi
      rw [coeff_derivative, nnnorm_mul]
      refine mul_le_mul' (hb _) ?_
      have : ((i : ℂ) + 1) = ((i + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, Complex.nnnorm_natCast]
      exact_mod_cast (by omega : i + 1 ≤ n)
    have hpos : 0 < ‖P.derivative.leadingCoeff‖₊ :=
      nnnorm_pos.2 (leadingCoeff_ne_zero.2 hne)
    rw [div_le_iff₀ hpos]
    calc _ ≤ b * n := h3
      _ = (b * n) * 1 := by ring
      _ ≤ (b * n) * (2 * ‖P.derivative.leadingCoeff‖₊) := by gcongr
      _ = _ := by ring
  have h4 : ‖v‖ ≤ r := by exact_mod_cast (h1.trans_le h2).le
  rw [eval_eq_sum_range, hP]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, norm_pow]
  have : ‖P.coeff i‖ ≤ b := by exact_mod_cast hb i
  gcongr

end Complex

section Rename

open MvPolynomial

variable {κ : Type*}

/-- Evaluation at a complex point. -/
noncomputable def ev (ψ : κ → ℂ) : MvPolynomial κ ℤ →+* ℂ := eval₂Hom (Int.castRingHom ℂ) ψ

theorem ev_rename (ψ : κ → ℂ) (e : κ → κ) (q : MvPolynomial κ ℤ) :
    ev ψ (rename e q) = ev (ψ ∘ e) q := by
  rw [ev, ev, eval₂Hom_rename]

theorem ev_eq (ψ : κ → ℂ) (q : MvPolynomial κ ℤ) :
    ev ψ q = eval ψ (map (Int.castRingHom ℂ) q) := by
  rw [ev, eval_map]; rfl

theorem ev_natCast (ψ : κ → ℕ) (q : MvPolynomial κ ℤ) :
    ev (fun i => (ψ i : ℂ)) q = ((eval (fun i => (ψ i : ℤ)) q : ℤ) : ℂ) := by
  have : ev (fun i => (ψ i : ℂ)) =
      (Int.castRingHom ℂ).comp (eval fun i => (ψ i : ℤ)) := by
    ext i
    · simp [ev]
    · simp [ev]
  rw [this]; rfl

/-- A nonzero polynomial of degree at most `N` does not vanish on the grid `{0, …, N}`. -/
theorem exists_grid (N : ℕ) (q : MvPolynomial κ ℤ) (hq : q ≠ 0) (hN : q.totalDegree ≤ N) :
    ∃ ψ : κ → ℕ, (∀ i, ψ i ≤ N) ∧ eval (fun i => (ψ i : ℤ)) q ≠ 0 := by
  classical
  obtain ⟨s, p, rfl⟩ := exists_finset_rename q
  by_contra hno
  push Not at hno
  apply hq
  have hp : p = 0 := by
    refine eq_zero_of_eval_zero_at_prod_finset p
      (fun _ => (Finset.range (N + 1)).image (fun n : ℕ => (n : ℤ))) (fun i => ?_) fun x hx => ?_
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      have h1 := degreeOf_le_totalDegree (rename ((↑) : {x // x ∈ s} → κ) p) i
      rw [degreeOf_rename_of_injective Subtype.val_injective] at h1
      omega
    · have hx' : ∀ i, 0 ≤ x i ∧ x i ≤ N := by
        intro i
        obtain ⟨n, hn, h⟩ := Finset.mem_image.1 (hx i)
        have := Finset.mem_range.1 hn
        rw [← h]
        omega
      have := hno (fun i => if h : i ∈ s then (x ⟨i, h⟩).toNat else 0) (by
        intro i
        by_cases h : i ∈ s
        · have := hx' ⟨i, h⟩; simp only [h, dite_true]; omega
        · simp [h])
      rw [eval_rename] at this
      rw [← this]
      congr 2
      funext i
      simp only [Function.comp_apply, i.2, dite_true]
      exact (Int.toNat_of_nonneg (hx' i).1).symm
  rw [hp, map_zero]

/-- On points with coordinates in `{0, …, N}` a polynomial is bounded. -/
theorem exists_grid_bound (N : ℕ) (q : MvPolynomial κ ℤ) :
    ∃ b : ℝ≥0, ∀ ψ : κ → ℕ, (∀ i, ψ i ≤ N) → ‖ev (fun i => (ψ i : ℂ)) q‖₊ ≤ b := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨‖(a : ℂ)‖₊, fun ψ _ => by simp [ev]⟩
  | add p q hp hq =>
    obtain ⟨b, hb⟩ := hp
    obtain ⟨c, hc⟩ := hq
    exact ⟨b + c, fun ψ hψ => by
      rw [map_add]; exact (nnnorm_add_le _ _).trans (add_le_add (hb ψ hψ) (hc ψ hψ))⟩
  | mul_X p i hp =>
    obtain ⟨b, hb⟩ := hp
    refine ⟨b * N, fun ψ hψ => ?_⟩
    rw [map_mul, nnnorm_mul]
    refine mul_le_mul' (hb ψ hψ) ?_
    simp only [ev, coe_eval₂Hom, eval₂_X, Complex.nnnorm_natCast]
    exact_mod_cast hψ i

/-- There is a bound `b` such that for every permutation `e` and every nonzero `g` some complex point
is a non-root of `g`, all coefficients of `P` (with variables permuted by `e`) and of `Q` are
bounded by `b` there, and the leading coefficients have absolute value at least `1 / 2`. -/
theorem exists_good_point (P Q : Polynomial (MvPolynomial κ ℤ)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    ∃ b : ℝ≥0, ∀ (e : κ ≃ κ) (g : MvPolynomial κ ℤ), g ≠ 0 → ∃ ψ : κ → ℂ,
      (∀ i, ‖ev (ψ ∘ e) (P.coeff i)‖₊ ≤ b) ∧ (∀ i, ‖ev ψ (Q.coeff i)‖₊ ≤ b) ∧
      1 ≤ 2 * ‖ev (ψ ∘ e) P.leadingCoeff‖₊ ∧ 1 ≤ 2 * ‖ev ψ Q.leadingCoeff‖₊ ∧ ev ψ g ≠ 0 := by
  classical
  let N := P.leadingCoeff.totalDegree + Q.leadingCoeff.totalDegree
  choose bd hbd using exists_grid_bound (κ := κ) N
  let b₀ := (∑ i ∈ P.support, bd (P.coeff i)) + ∑ i ∈ Q.support, bd (Q.coeff i)
  refine ⟨b₀ + 1, fun e g hg => ?_⟩
  have hlP := Polynomial.leadingCoeff_ne_zero.2 hP
  have hlQ := Polynomial.leadingCoeff_ne_zero.2 hQ
  have hlPe : rename e P.leadingCoeff ≠ 0 := fun h =>
    hlP (rename_injective e e.injective (by rw [h, map_zero]))
  obtain ⟨ψ₀, hψ₀, hne⟩ := exists_grid N (rename e P.leadingCoeff * Q.leadingCoeff)
    (mul_ne_zero hlPe hlQ) ((totalDegree_mul _ _).trans
      (Nat.add_le_add_right (totalDegree_rename_le _ _) _))
  rw [map_mul] at hne
  let w : κ → ℂ := fun i => (ψ₀ i : ℂ)
  have hg' : map (Int.castRingHom ℂ) g ≠ 0 := fun h =>
    hg (map_injective _ Int.cast_injective (by rw [h, map_zero]))
  obtain ⟨u, hu⟩ : ∃ u, eval u (map (Int.castRingHom ℂ) g) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hg' (MvPolynomial.funext fun u => by rw [hno u, map_zero])
  have line : ∀ q : MvPolynomial κ ℤ, ∃ p : Polynomial ℂ, ∀ s, p.eval s = ev (w + s • (u - w)) q := by
    intro q
    obtain ⟨p, hp⟩ := exists_line w (u - w) (map (Int.castRingHom ℂ) q)
    exact ⟨p, fun s => by rw [hp, ev_eq]⟩
  have cont : ∀ q : MvPolynomial κ ℤ, Continuous fun s : ℂ => ‖ev (w + s • (u - w)) q‖₊ := by
    intro q
    obtain ⟨p, hp⟩ := line q
    simp only [← hp]
    exact p.continuous.nnnorm
  have at0 : ∀ q, ev (w + (0 : ℂ) • (u - w)) q = ev w q := fun q => by rw [zero_smul, add_zero]
  have small : ∀ q b, ‖ev w q‖₊ ≤ b →
      ∀ᶠ s in nhds (0 : ℂ), ‖ev (w + s • (u - w)) q‖₊ < b + 1 := by
    intro q b hb
    refine (cont q).continuousAt.eventually_lt continuousAt_const ?_
    rw [at0]
    exact hb.trans_lt (lt_add_one b)
  have large : ∀ q : MvPolynomial κ ℤ, eval (fun i => (ψ₀ i : ℤ)) q ≠ 0 →
      ∀ᶠ s in nhds (0 : ℂ), 1 < 2 * ‖ev (w + s • (u - w)) q‖₊ := by
    intro q hq
    refine continuousAt_const.eventually_lt (continuousAt_const.mul (cont q).continuousAt) ?_
    rw [at0, ev_natCast]
    have : (1 : ℝ≥0) ≤ ‖((eval (fun i => (ψ₀ i : ℤ)) q : ℤ) : ℂ)‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, Complex.norm_intCast]
      have : (1 : ℤ) ≤ |eval (fun i => (ψ₀ i : ℤ)) q| := Int.one_le_abs hq
      calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by simp
        _ ≤ _ := by rw [← Int.cast_abs]; exact Int.cast_le.2 this
    calc (1 : ℝ≥0) < 2 * 1 := by norm_num
      _ ≤ _ := by gcongr
  have smallP : ∀ i ∈ P.support, ‖ev w (rename e (P.coeff i))‖₊ ≤ b₀ := by
    intro i hi
    rw [ev_rename]
    refine (hbd _ (ψ₀ ∘ e) fun i => hψ₀ _).trans (le_trans ?_ le_self_add)
    exact Finset.single_le_sum (f := fun i => bd (P.coeff i)) (fun _ _ => zero_le) hi
  have smallQ : ∀ i ∈ Q.support, ‖ev w (Q.coeff i)‖₊ ≤ b₀ := by
    intro i hi
    refine (hbd _ ψ₀ hψ₀).trans (le_trans ?_ le_add_self)
    exact Finset.single_le_sum (f := fun i => bd (Q.coeff i)) (fun _ _ => zero_le) hi
  obtain ⟨pg, hpg⟩ := line g
  have hpg0 : pg ≠ 0 := by
    rintro rfl
    have := hpg 1
    rw [one_smul, add_sub_cancel, ev_eq, Polynomial.eval_zero] at this
    exact hu this.symm
  have ev1 := (((Filter.eventually_all_finset P.support).2 fun i hi => small _ _ (smallP i hi)).and
    ((Filter.eventually_all_finset Q.support).2 fun i hi => small _ _ (smallQ i hi))).and
    ((large _ (left_ne_zero_of_mul hne)).and (large _ (right_ne_zero_of_mul hne)))
  have hinf := infinite_of_mem_nhds (0 : ℂ) ev1
  obtain ⟨s, ⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ :=
    (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hpg0)).nonempty
  refine ⟨w + s • (u - w), fun i => ?_, fun i => ?_, ?_, h4.le, ?_⟩
  · by_cases hi : i ∈ P.support
    · rw [← ev_rename]; exact (h1 i hi).le
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, nnnorm_zero]; exact zero_le
  · by_cases hi : i ∈ Q.support
    · exact (h2 i hi).le
    · rw [Polynomial.notMem_support_iff.1 hi, map_zero, nnnorm_zero]; exact zero_le
  · rw [← ev_rename]; exact h3.le
  · rw [← hpg]; exact h5

/-- Substituting zero for a variable that occurs changes the polynomial. -/
theorem subst_zero_ne [DecidableEq κ] (x : κ) (Z : MvPolynomial κ ℤ) (hx : x ∈ Z.vars) :
    Z - bind₁ (fun i => if i = x then 0 else X i) Z ≠ 0 := by
  intro h
  have h1 := sub_eq_zero.1 h
  rw [h1] at hx
  obtain ⟨i, -, hi⟩ := mem_vars_bind₁ _ _ hx
  split_ifs at hi with h2
  · simp at hi
  · rw [vars_X, Finset.mem_singleton] at hi
    exact h2 hi.symm

/-- **The lemma of Section 3 of `SPLITTING.md`.** Let `P, Q` have degree at least two. If
`P(Y)`, with variables permuted by `e`, differs from `Q(Z)` by an integer larger than a bound
depending only on `P, Q`, then every variable of `Y` or of `Z` comes from a coefficient of `P` or
of `Q`, up to the identification `e`. -/
theorem rename_bound (P Q : Polynomial (MvPolynomial κ ℤ)) (hP : 2 ≤ P.natDegree)
    (hQ : 2 ≤ Q.natDegree) (VP VQ : Finset κ) (hVP : ∀ i, (P.coeff i).vars ⊆ VP)
    (hVQ : ∀ i, (Q.coeff i).vars ⊆ VQ) :
    ∃ b : ℕ, ∀ (e : κ ≃ κ) (Y Z : MvPolynomial κ ℤ) (c : ℤ),
      rename e (P.eval Y) - Q.eval Z = C c → (b : ℤ) < |c| →
      (∀ x ∈ Y.vars, x ∈ VP ∨ e x ∈ VQ) ∧ ∀ x ∈ Z.vars, x ∈ VQ ∨ e.symm x ∈ VP := by
  classical
  have hP0 : P ≠ 0 := by rintro rfl; simp at hP
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  obtain ⟨b, hb⟩ := exists_good_point P Q hP0 hQ0
  obtain ⟨R₁, hR₁⟩ := critical_value_bound _ hP b
  obtain ⟨R₂, hR₂⟩ := critical_value_bound _ hQ b
  obtain ⟨m, hm⟩ := exists_nat_ge (R₁ + R₂)
  refine ⟨m, fun e Y Z c hc hbig => ?_⟩
  -- no variable outside the coefficients can occur
  have key : ∀ x, x ∉ VQ → e.symm x ∉ VP → x ∉ (rename e Y).vars ∧ x ∉ Z.vars := by
    intro x hxQ hxP
    by_contra hno
    obtain ⟨g, hg0, hg⟩ : ∃ g : MvPolynomial κ ℤ, g ≠ 0 ∧ (g = rename e Y -
        bind₁ (fun i => if i = x then 0 else X i) (rename e Y) ∨
        g = Z - bind₁ (fun i => if i = x then 0 else X i) Z) := by
      by_cases h : x ∈ (rename e Y).vars
      · exact ⟨_, subst_zero_ne x _ h, Or.inl rfl⟩
      · exact ⟨_, subst_zero_ne x Z (by by_contra h'; exact hno ⟨h, h'⟩), Or.inr rfl⟩
    obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := hb e g hg0
    let Φ : MvPolynomial κ ℤ →+* Polynomial ℂ := eval₂Hom (Int.castRingHom (Polynomial ℂ))
      (fun i => if i = x then Polynomial.X else Polynomial.C (ψ i))
    have hΦ : ∀ q, x ∉ q.vars → Φ q = Polynomial.C (ev ψ q) := by
      intro q hq
      refine hom_congr_vars (f₁ := Φ) (f₂ := (Polynomial.C).comp (ev ψ)) ?_ ?_ rfl
      · exact RingHom.ext_int _ _
      · intro i hi _
        have : i ≠ x := fun h => hq (h ▸ hi)
        simp [Φ, ev, this]
    let P' : Polynomial ℂ := P.map (ev (ψ ∘ e))
    let Q' : Polynomial ℂ := Q.map (ev ψ)
    have leadne : ∀ z : ℂ, 1 ≤ 2 * ‖z‖₊ → z ≠ 0 := by rintro z hz rfl; simp at hz
    have dP : P'.natDegree = P.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (leadne _ h3)
    have dQ : Q'.natDegree = Q.natDegree := Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ (leadne _ h4)
    have comp : ∀ (θ : MvPolynomial κ ℤ →+* Polynomial ℂ) (η : MvPolynomial κ ℤ →+* ℂ)
        (R : Polynomial (MvPolynomial κ ℤ)) (Y : MvPolynomial κ ℤ),
        (∀ i, θ (R.coeff i) = Polynomial.C (η (R.coeff i))) →
        θ (R.eval Y) = (R.map η).comp (θ Y) := by
      intro θ η R Y h
      rw [Polynomial.comp, Polynomial.eval₂_map, ← Polynomial.eval₂_at_apply,
        Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h i, RingHom.comp_apply]
    have compP : Φ (rename e (P.eval Y)) = P'.comp (Φ (rename e Y)) := by
      refine comp (Φ.comp (rename e).toRingHom) (ev (ψ ∘ e)) P Y fun i => ?_
      change Φ (rename e (P.coeff i)) = _
      rw [hΦ, ev_rename]
      intro hx
      obtain ⟨y, hy, rfl⟩ := mem_vars_rename _ _ hx
      exact hxP (by rw [Equiv.symm_apply_apply]; exact hVP i hy)
    have compQ : Φ (Q.eval Z) = Q'.comp (Φ Z) :=
      comp Φ (ev ψ) Q Z fun i => hΦ _ fun hx => hxQ (hVQ i hx)
    have hcc : P'.comp (Φ (rename e Y)) - Q'.comp (Φ Z) = Polynomial.C (c : ℂ) := by
      rw [← compP, ← compQ, ← map_sub, hc]
      simp [Φ]
    -- one of the two inputs is not constant
    have nonconst : ∀ q : MvPolynomial κ ℤ,
        ev ψ (q - bind₁ (fun i => if i = x then 0 else X i) q) ≠ 0 → 0 < (Φ q).natDegree := by
      intro q hq
      by_contra h0
      have h0 : (Φ q).natDegree = 0 := by omega
      apply hq
      have e1 : ev ψ q = (Φ q).eval (ψ x) := by
        have : (Polynomial.evalRingHom (ψ x)).comp Φ = ev ψ := by
          refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
          by_cases hi : i = x <;> simp [Φ, ev, hi]
        rw [← this]; rfl
      have e2 : ev ψ (bind₁ (fun i => if i = x then 0 else X i) q) = (Φ q).eval 0 := by
        have : (Polynomial.evalRingHom 0).comp Φ =
            (ev ψ).comp (bind₁ (fun i => if i = x then 0 else X i)).toRingHom := by
          refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
          by_cases hi : i = x <;> simp [Φ, ev, hi]
        exact (congrArg (fun g => g q) this).symm
      rw [map_sub, e1, e2, Polynomial.eq_C_of_natDegree_eq_zero h0]
      simp
    have hne : 0 < (Φ (rename e Y)).natDegree ∨ 0 < (Φ Z).natDegree := by
      rcases hg with rfl | rfl
      · exact Or.inl (nonconst _ h5)
      · exact Or.inr (nonconst _ h5)
    obtain ⟨v, w, hv, hw, hcv⟩ := critical P' Q' _ _ _ (dP ▸ hP) (dQ ▸ hQ) hcc hne
    have lP : P'.leadingCoeff = ev (ψ ∘ e) P.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (leadne _ h3)
    have lQ : Q'.leadingCoeff = ev ψ Q.leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ (leadne _ h4)
    have b1 := hR₁ P' dP (fun i => by rw [Polynomial.coeff_map]; exact h1 i) (lP ▸ h3) v hv
    have b2 := hR₂ Q' dQ (fun i => by rw [Polynomial.coeff_map]; exact h2 i) (lQ ▸ h4) w hw
    have b3 : ‖(c : ℂ)‖ ≤ m := by
      rw [hcv]
      exact (norm_sub_le _ _).trans ((add_le_add b1 b2).trans hm)
    rw [Complex.norm_intCast, ← Int.cast_abs] at b3
    have : |c| ≤ (m : ℤ) := by exact_mod_cast b3
    omega
  constructor
  · intro x hx
    by_contra hno
    push Not at hno
    refine (key (e x) hno.2 (by rw [Equiv.symm_apply_apply]; exact hno.1)).1 ?_
    by_contra h
    -- renaming by a permutation keeps the variables
    have h1 : Y = rename e.symm (rename e Y) := by
      rw [rename_rename, Equiv.symm_comp_self, rename_id_apply]
    rw [h1] at hx
    obtain ⟨y, hy, hyx⟩ := mem_vars_rename _ _ hx
    rw [← hyx, Equiv.apply_symm_apply] at h
    exact h hy
  · intro x hx
    by_contra hno
    push Not at hno
    exact (key x hno.1 hno.2).2 hx

end Rename

end PolynomialJSets
