import Conjectures.PolynomialJSets.Defs
import Conjectures.UnavoidableEquationsJSets.Avoid
import Conjectures.UnavoidableEquationsJSets.Gaps

/-!
# Unavoidable polynomial equations in J-sets

The results of `results/unavoidable-equations-j-sets/PROOF.md`. An equation
`R (x₁ - x₀, …, x_s - x₀) = 0` has a solution, with not all entries equal, in every set that
satisfies `J(d)` exactly when `R` vanishes identically on a polynomial curve through zero of degree
at most `d`. The J-sets are the case `d = 1`, and the polynomial J-sets and the PP-rich sets both
have the criterion with `d = ⊤`. The answers to Questions 20, 21 and 22 of Goswami, Luperi Baglini
and Patra are `questions_20_21` and `question_22`.
-/

namespace UnavoidableEquationsJSets

open Polynomial JSetsPrescribedDifferences

variable {s : ℕ} {R : MvPolynomial (Fin s) ℤ}

/-! ### The criterion -/

/-- **The criterion.** For `1 ≤ d ≤ ∞`, every set of positive integers that satisfies `J(d)`
contains a solution if and only if `R` vanishes on a polynomial curve of degree at most `d`. -/
theorem criterion (R : MvPolynomial (Fin s) ℤ) {d : ℕ∞} (hd : 1 ≤ d) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsJd d A → Solves R A) ↔ Curve R d := by
  refine ⟨fun h => ?_, fun h A _ hA => h.solves hA⟩
  by_contra hR
  obtain ⟨A, hA, hsol, hess⟩ := exists_avoiding hd hR
  exact hsol (h A hA (essential_self hess).isJdZero.isJd)

/-- The criterion with the zero polynomial allowed in the tests. -/
theorem criterion_zero (R : MvPolynomial (Fin s) ℤ) {d : ℕ∞} (hd : 1 ≤ d) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsJdZero d A → Solves R A) ↔ Curve R d := by
  refine ⟨fun h => ?_, fun h A _ hA => h.solves hA.isJd⟩
  by_contra hR
  obtain ⟨A, hA, hsol, hess⟩ := exists_avoiding hd hR
  exact hsol (h A hA (essential_self hess).isJdZero)

/-- The criterion for J-sets. -/
theorem criterion_isJSet (R : MvPolynomial (Fin s) ℤ) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsJSet A → Solves R A) ↔ Curve R 1 := by
  simpa only [isJd_one_iff] using criterion R le_rfl

/-- The criterion for PP-rich sets. -/
theorem criterion_isPPRich (R : MvPolynomial (Fin s) ℤ) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsPPRich A → Solves R A) ↔ Curve R ⊤ := by
  refine ⟨fun h => ?_, fun h A _ hA => h.solves_of_isPPRich hA⟩
  by_contra hR
  obtain ⟨A, hA, hsol, hess⟩ := exists_avoiding le_top hR
  exact hsol (h A hA (essential_self hess).isJdZero.isPPRichZero.isPPRich)

/-- The criterion for PP-rich sets with the zero polynomial allowed in the tests. -/
theorem criterion_isPPRichZero (R : MvPolynomial (Fin s) ℤ) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsPPRichZero A → Solves R A) ↔ Curve R ⊤ := by
  refine ⟨fun h => ?_, fun h A _ hA => h.solves_of_isPPRich hA.isPPRich⟩
  by_contra hR
  obtain ⟨A, hA, hsol, hess⟩ := exists_avoiding le_top hR
  exact hsol (h A hA (essential_self hess).isJdZero.isPPRichZero)

/-- A curve of degree at most one is a rational line through the origin on which `R` vanishes. -/
theorem curve_one_iff (R : MvPolynomial (Fin s) ℤ) :
    Curve R 1 ↔ ∃ v : Fin s → ℚ, v ≠ 0 ∧ ∀ t : ℚ, MvPolynomial.aeval (t • v) R = 0 := by
  have key : ∀ (p : Fin s → ℚ[X]) (v : Fin s → ℚ) (t : ℚ), (∀ i, (p i).eval t = t * v i) →
      (MvPolynomial.aeval p R).eval t = MvPolynomial.aeval (t • v) R := by
    intro p v t h
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← coe_evalRingHom, MvPolynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext_int _ _
    · funext i
      simpa using h i
  constructor
  · rintro ⟨p, ⟨i, hi⟩, hp, hR⟩
    have hpe : ∀ i t, (p i).eval t = t * (p i).coeff 1 := fun i t => by
      rw [eval_of_natDegree_le_one (hp i).1 (by exact_mod_cast (hp i).2), mul_comm]
    refine ⟨fun i => (p i).coeff 1, fun h => hi ?_, fun t => ?_⟩
    · refine Polynomial.funext fun t => ?_
      rw [hpe, show (p i).coeff 1 = 0 from congrFun h i, mul_zero, eval_zero]
    · rw [← key p _ t fun i => hpe i t, hR, eval_zero]
  · rintro ⟨v, hv, hR⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
    refine ⟨fun i => C (v i) * X, ⟨i, mul_ne_zero (C_ne_zero.2 hi) X_ne_zero⟩,
      fun i => ⟨by rw [eval_mul, eval_X, mul_zero], ?_⟩, ?_⟩
    · exact_mod_cast (natDegree_C_mul_le _ _).trans natDegree_X_le
    · refine Polynomial.funext fun t => ?_
      rw [key _ v t fun i => by rw [eval_mul, eval_C, eval_X, mul_comm], hR,
        eval_zero]

/-! ### Finite systems -/

theorem sum_sq_eval_eq_zero {r : ℕ} (R : Fin r → MvPolynomial (Fin s) ℤ) {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (v : Fin s → K) :
    MvPolynomial.aeval v (∑ j, R j ^ 2) = 0 ↔ ∀ j, MvPolynomial.aeval v (R j) = 0 := by
  rw [map_sum, Finset.sum_eq_zero_iff_of_nonneg fun j _ => by rw [map_pow]; positivity]
  simp

/-- **Finite systems.** The same criterion holds for the common solutions of finitely many
equations, with curves on which all the polynomials vanish. -/
theorem criterion_system {r : ℕ} (R : Fin r → MvPolynomial (Fin s) ℤ) {d : ℕ∞} (hd : 1 ≤ d) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsJd d A → ∃ x₀ ∈ A, ∃ x : Fin s → ℕ, (∀ i, x i ∈ A) ∧
      (∃ i, x i ≠ x₀) ∧ ∀ j, Rel (R j) x₀ fun i => x i) ↔
    ∃ p : Fin s → ℚ[X], (∃ i, p i ≠ 0) ∧ (∀ i, (p i).eval 0 = 0 ∧ ((p i).natDegree : ℕ∞) ≤ d) ∧
      ∀ j, MvPolynomial.aeval p (R j) = 0 := by
  have h1 : ∀ (x₀ : ℤ) (x : Fin s → ℤ), Rel (∑ j, R j ^ 2) x₀ x ↔ ∀ j, Rel (R j) x₀ x := by
    intro x₀ x
    have key : ∀ Q : MvPolynomial (Fin s) ℤ, Rel Q x₀ x ↔
        MvPolynomial.aeval (fun i => ((x i - x₀ : ℤ) : ℚ)) Q = 0 := fun Q => by
      rw [Rel, ← cast_mvEval, Int.cast_eq_zero]
    simp only [key, sum_sq_eval_eq_zero]
  have h2 : ∀ p : Fin s → ℚ[X], MvPolynomial.aeval p (∑ j, R j ^ 2) = 0 ↔
      ∀ j, MvPolynomial.aeval p (R j) = 0 := by
    intro p
    have key : ∀ (Q : MvPolynomial (Fin s) ℤ), MvPolynomial.aeval p Q = 0 ↔
        ∀ t : ℚ, MvPolynomial.aeval (fun i => (p i).eval t) Q = 0 := fun Q => by
      have : ∀ t : ℚ, (MvPolynomial.aeval p Q).eval t =
          MvPolynomial.aeval (fun i => (p i).eval t) Q := fun t => by
        rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← coe_evalRingHom,
          MvPolynomial.hom_eval₂]
        congr 1
        exact RingHom.ext_int _ _
      simp only [← this]
      exact ⟨fun h t => by rw [h, eval_zero], fun h => Polynomial.funext fun t => by
        rw [h t, eval_zero]⟩
    simp only [key, sum_sq_eval_eq_zero]
    exact forall_comm
  have := criterion (∑ j, R j ^ 2) hd
  simpa only [Solves, Curve, h1, h2] using this

/-! ### The equation `y = xⁿ` and the hierarchy of degrees -/

/-- The polynomial `Y₂ - Y₁ⁿ`. -/
noncomputable def powEq (n : ℕ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 1 - MvPolynomial.X 0 ^ n

/-- `Y₂ - Y₁ⁿ` vanishes on a polynomial curve of degree at most `d` exactly when `n ≤ d`. -/
theorem curve_powEq_iff {n : ℕ} (hn : 1 ≤ n) (d : ℕ∞) : Curve (powEq n) d ↔ (n : ℕ∞) ≤ d := by
  constructor
  · rintro ⟨p, ⟨i, hi⟩, hp, hR⟩
    have h1 : p 1 = p 0 ^ n := by simpa [powEq, sub_eq_zero] using hR
    have h0 : p 0 ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega)] at h1
      fin_cases i
      · exact hi h0
      · exact hi h1
    have h2 : 1 ≤ (p 0).natDegree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h
      obtain ⟨x, hx⟩ := natDegree_eq_zero.1 h
      have h3 := (hp 0).1
      rw [← hx, eval_C] at h3
      exact h0 (by rw [← hx, h3, C_0])
    refine le_trans (Nat.cast_le.2 ?_) (hp 1).2
    rw [h1, natDegree_pow]
    exact Nat.le_mul_of_pos_right _ h2
  · intro h
    refine ⟨![X, X ^ n], ⟨0, X_ne_zero⟩, ?_, by simp [powEq]⟩
    refine Fin.forall_fin_two.2 ⟨⟨by simp, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa using (Nat.one_le_cast.2 hn).trans h
    · simp [show n ≠ 0 by omega]
    · simpa using h

theorem solves_powEq {n b t : ℕ} {A : Set ℕ} (ht : 1 ≤ t) (hb : b ∈ A) (h1 : b + t ∈ A)
    (h2 : b + t ^ n ∈ A) : Solves (powEq n) A := by
  refine ⟨b, hb, ![b + t, b + t ^ n], Fin.forall_fin_two.2 ⟨h1, h2⟩, ⟨0, ?_⟩, ?_⟩
  · simp only [Matrix.cons_val_zero]
    omega
  · simp [Rel, powEq]

/-- The successive degree conditions differ: for each `d ≥ 1` some set of positive integers belongs
to an idempotent ultrafilter all of whose members satisfy `U(d)`, but fails `J(d + 1)`. -/
theorem exists_isUd_not_isJd_succ {d : ℕ} (hd : 1 ≤ d) : ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
    Essential (IsUd d) A ∧ ¬ IsJd (d + 1 : ℕ) A := by
  obtain ⟨A, hA, hsol, hess⟩ := exists_avoiding (d := d) (Nat.one_le_cast.2 hd)
    (R := powEq (d + 1)) (by
      rw [curve_powEq_iff (by omega), Nat.cast_le]
      omega)
  exact ⟨A, hA, hess, fun h => hsol (((curve_powEq_iff (by omega) _).2 le_rfl).solves h)⟩

/-! ### The three questions -/

/-- A polynomial C-set is a C-set. -/
theorem IsPolyCSet.isCSet {A : Set ℕ} (h : IsPolyCSet A) : IsCSet A :=
  essential_imp (fun _ hB => hB.isJSet le_top) h

/-- The PP-rich test `X, 2X, X + X²`. -/
def ParabolaTest (A : Set ℕ) : Prop :=
  ∃ a x : ℕ, 0 < a ∧ 0 < x ∧ a + x ∈ A ∧ a + 2 * x ∈ A ∧ a + (x + x ^ 2) ∈ A

theorem IsPPRich.parabolaTest {A : Set ℕ} (h : IsPPRich A) : ParabolaTest A := by
  classical
  have h2 : (2 : ℕ[X]) * X ≠ 0 := fun h => by simpa using congrArg (eval 1) h
  have h3 : (X + X ^ 2 : ℕ[X]) ≠ 0 := fun h => by simpa using congrArg (eval 1) h
  obtain ⟨a, x, ha, hx, h1⟩ := h {X, 2 * X, X + X ^ 2} (Finset.insert_nonempty _ _) (by
    intro P hP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hP
    rcases hP with rfl | rfl | rfl
    · exact ⟨X_ne_zero, by simp⟩
    · exact ⟨h2, by simp⟩
    · exact ⟨h3, by simp⟩)
  have e1 := h1 X (by simp)
  have e2 := h1 (2 * X) (by simp)
  have e3 := h1 (X + X ^ 2) (by simp)
  rw [eval_X] at e1
  rw [eval_mul, eval_X, eval_ofNat] at e2
  rw [eval_add, eval_pow, eval_X] at e3
  exact ⟨a, x, ha, hx, e1, e2, e3⟩

/-- **Questions 20 and 21.** There is a set `A` of positive integers that contains no `b`, `b + t`,
`b + t²` with `t ≥ 1`. It is a J-set, combinatorially rich, and a C-set; it even belongs to an
idempotent ultrafilter of combinatorially rich sets. It fails the test `X, 2X, X + X²`, so it is
neither PP-rich nor a polynomial J-set, and it is not a polynomial C-set. -/
theorem questions_20_21 : ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧
    (∀ b t : ℕ, 1 ≤ t → ¬ (b ∈ A ∧ b + t ∈ A ∧ b + t ^ 2 ∈ A)) ∧
    IsJSet A ∧ IsCR A ∧ IsCSet A ∧ IsEssentialCR A ∧
    ¬ ParabolaTest A ∧ ¬ IsPPRich A ∧ ¬ IsJd ⊤ A ∧ ¬ IsPolyCSet A := by
  obtain ⟨A, hA, hsol, hess⟩ := exists_avoiding (d := 1) (R := powEq 2) le_rfl (by
    rw [curve_powEq_iff (by omega)]
    exact_mod_cast (by omega : ¬ 2 ≤ 1))
  have hno : ∀ b t : ℕ, 1 ≤ t → ¬ (b ∈ A ∧ b + t ∈ A ∧ b + t ^ 2 ∈ A) := fun b t ht h =>
    hsol (solves_powEq ht h.1 h.2.1 h.2.2)
  have hCR : IsEssentialCR A := essential_imp (fun B hB => hB.isCR le_rfl) hess
  have hC : IsCSet A := essential_imp (fun B hB => hB.isJSet) hCR
  have hpar : ¬ ParabolaTest A := fun ⟨a, x, _, hx, h1, h2, h3⟩ =>
    hno (a + x) x hx ⟨h1, by rwa [add_assoc, ← two_mul], by rwa [add_assoc]⟩
  have hPP : ¬ IsPPRich A := fun h => hpar h.parabolaTest
  have hJp : ¬ IsJd ⊤ A := fun h => hPP h.isPPRich
  exact ⟨A, hA, hno, essential_self hC, essential_self hCR, hC, hCR, hpar, hPP, hJp,
    fun h => hJp (essential_self h)⟩

/-- **Question 22.** There is a PP-rich set `A` of positive integers, in an idempotent ultrafilter
of PP-rich sets, and an infinite sequence `x` of positive integers such that no nonempty finite
subsum of `x` is a difference of two elements of `A`. No index set works in `A` for the two
sequences `1` and `1 + x`, so `A` is not a J-set. -/
theorem question_22 : ∃ (A : Set ℕ) (x : ℕ → ℕ), (∀ a ∈ A, 0 < a) ∧ (∀ i, 0 < x i) ∧
    IsPPRich A ∧ Essential IsPPRich A ∧
    (∀ I : Finset ℕ, I.Nonempty → ∑ i ∈ I, x i ∉ diff A) ∧
    (∀ H, ¬ Passes A (twoColumns x) H) ∧ ¬ IsJSet A := by
  obtain ⟨A, hA, hess, hdiff⟩ := exists_isPPRich_gap
  have hx : ∀ i, 0 < bigM i := fun i => by have := lt_bigM i; omega
  refine ⟨A, bigM, hA, hx, essential_self hess, hess, hdiff, not_passes_twoColumns hx hdiff,
    fun h => ?_⟩
  obtain ⟨H, hH⟩ := h 2 (twoColumns bigM) (Fin.forall_fin_two.2
    ⟨fun _ => by simp [twoColumns], fun t => by simp [twoColumns]⟩)
  exact not_passes_twoColumns hx hdiff H hH

/-- The condition `J(∞)` with zero allowed is the notion `IsJpNat` of the module
`PolynomialJSets`. -/
theorem isJdZero_top_iff (A : Set ℕ) : IsJdZero ⊤ A ↔ PolynomialJSets.IsJpNat A := by
  classical
  constructor
  · intro h F Q hF hQ hf hP
    obtain ⟨a, ha, H, hH, h1⟩ := h F.card (fun i => (F.equivFin.symm i).1) Q hF.card_pos hQ
      (fun i => hf _ (F.equivFin.symm i).2) fun P hP' => ⟨hP P hP', le_top⟩
    exact ⟨a, ha, H, hH, fun P hP' f hf' => by simpa using h1 (F.equivFin ⟨f, hf'⟩) P hP'⟩
  · intro h k f T hk hT hf hP
    obtain ⟨a, ha, H, hH, h1⟩ := h (Finset.univ.image f) T
      (Finset.Nonempty.image ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f) hT (by
        intro g hg
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
        exact hf i) fun P hP' => (hP P hP').1
    exact ⟨a, ha, H, hH, fun i P hP' => h1 P hP' _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩

/-! ### The older example -/

/-- The set of Hindman and Johnson: the numbers `2 ^ (2 n) + m 2 ^ n + 1` with `1 ≤ m < n`. -/
def olderSet : Set ℕ := {x | ∃ n m : ℕ, 1 ≤ m ∧ m < n ∧ x = 2 ^ (2 * n) + m * 2 ^ n + 1}

/-- The block with index `n` lies above `4 ^ n` and at most at `3 / 2 * 4 ^ n`. -/
theorem olderSet_block {n m : ℕ} (h : m < n) : 2 * (m * 2 ^ n + 1) ≤ 2 ^ (2 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h1 : m + 1 ≤ 2 ^ k := (by omega : m + 1 ≤ k + 1).trans Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * (k + 1)) = 2 * (2 ^ k * 2 ^ (k + 1)) := by ring
  have h3 := Nat.mul_le_mul_right (2 ^ (k + 1)) h1
  have h4 : 0 < 2 ^ (k + 1) := by positivity
  rw [h2]
  nlinarith

/-- Three terms in progression in `olderSet` have the same block index; stated for the first two. -/
theorem olderSet_progression {b t : ℕ} (hb : b ∈ olderSet) (h1 : b + t ∈ olderSet)
    (h2 : b + 2 * t ∈ olderSet) : ∃ n m m' : ℕ, m < n ∧ m' < n ∧
      b = 2 ^ (2 * n) + m * 2 ^ n + 1 ∧ b + t = 2 ^ (2 * n) + m' * 2 ^ n + 1 := by
  obtain ⟨k, m, -, hm, hb⟩ := hb
  obtain ⟨n, m', -, hm', h1⟩ := h1
  obtain ⟨l, m'', -, hm'', h2⟩ := h2
  have hk := olderSet_block hm
  have hn := olderSet_block hm'
  have hl := olderSet_block hm''
  have step : ∀ {i j : ℕ}, i < j → 4 * 2 ^ (2 * i) ≤ 2 ^ (2 * j) := fun {i j} h => by
    calc 4 * 2 ^ (2 * i) = 2 ^ (2 * i + 2) := by ring
      _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rcases lt_trichotomy k n with h | rfl | h
  · have := step h
    rcases lt_trichotomy l n with h' | rfl | h'
    · have := step h'; omega
    · omega
    · have := step h'; omega
  · exact ⟨k, m, m', hm, hm', hb, h1⟩
  · have := step h; omega

/-- The older example contains arbitrarily long arithmetic progressions. -/
theorem olderSet_long_progressions (L : ℕ) :
    ∃ b t : ℕ, 0 < t ∧ ∀ i < L, b + i * t ∈ olderSet :=
  ⟨2 ^ (2 * (L + 1)) + 2 ^ (L + 1) + 1, 2 ^ (L + 1), by positivity, fun i hi =>
    ⟨L + 1, i + 1, by omega, by omega, by ring⟩⟩

/-- The older example is not PP-rich: it fails the test `X, 2X, 3X, X + X², X + 2X²`. -/
theorem not_isPPRich_olderSet : ¬ IsPPRich olderSet := by
  classical
  intro h
  have ne : ∀ P : ℕ[X], P.eval 1 ≠ 0 → P ≠ 0 := fun P hP h => hP (by rw [h, eval_zero])
  obtain ⟨a, t, -, ht, h1⟩ := h {X, 2 * X, 3 * X, X + X ^ 2, X + 2 * X ^ 2}
    (Finset.insert_nonempty _ _) (by
      intro P hP
      simp only [Finset.mem_insert, Finset.mem_singleton] at hP
      rcases hP with rfl | rfl | rfl | rfl | rfl <;> exact ⟨ne _ (by simp), by simp⟩)
  have e1 := h1 X (by simp)
  have e2 := h1 (2 * X) (by simp)
  have e3 := h1 (3 * X) (by simp)
  have e4 := h1 (X + X ^ 2) (by simp)
  have e5 := h1 (X + 2 * X ^ 2) (by simp)
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at e1 e2 e3 e4 e5
  obtain ⟨n, m, m', hm, hm', h2, h3⟩ := olderSet_progression (t := t) e1
    (by convert e2 using 1; ring) (by convert e3 using 1; ring)
  obtain ⟨n', l, l', hl, hl', h4, h5⟩ := olderSet_progression (t := t ^ 2) e1
    (by convert e4 using 1; ring) (by convert e5 using 1; ring)
  have b1 := olderSet_block hm
  have b2 := olderSet_block hl
  have b3 := olderSet_block hl'
  have step : ∀ {i j : ℕ}, i < j → 4 * 2 ^ (2 * i) ≤ 2 ^ (2 * j) := fun {i j} h => by
    calc 4 * 2 ^ (2 * i) = 2 ^ (2 * i + 2) := by ring
      _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain rfl : n = n' := by
    rcases lt_trichotomy n n' with h | h | h
    · have := step h; omega
    · exact h
    · have := step h; omega
  have h6 : m < m' := by
    by_contra hc
    have := Nat.mul_le_mul_right (2 ^ n) (not_lt.1 hc)
    omega
  have h7 : 2 ^ n ≤ t := by
    have := Nat.mul_le_mul_right (2 ^ n) (Nat.succ_le_of_lt h6)
    rw [Nat.succ_mul] at this
    omega
  have h8 : 2 ^ (2 * n) ≤ t ^ 2 := by
    rw [mul_comm, pow_mul]
    exact Nat.pow_le_pow_left h7 2
  have : 0 < 2 ^ (2 * n) := by positivity
  omega

/-! ### Shifts that may be zero -/

/-- The condition `J(d)` with the shift `a = 0` allowed, as in the arXiv version of the source. -/
def IsJdShiftZero (d : ℕ∞) (A : Set ℕ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → ℕ → ℕ) (T : Finset ℕ[X]), 0 < k → T.Nonempty → (∀ i t, 0 < f i t) →
    (∀ P ∈ T, P ≠ 0 ∧ P.eval 0 = 0 ∧ (P.natDegree : ℕ∞) ≤ d) →
    ∃ a, ∃ H : Finset ℕ, H.Nonempty ∧ ∀ i, ∀ P ∈ T, a + P.eval (∑ h ∈ H, f i h) ∈ A

theorem IsJd.isJdShiftZero {d : ℕ∞} {A : Set ℕ} (h : IsJd d A) : IsJdShiftZero d A :=
  fun k f T hk hT hf hP => let ⟨a, _, h⟩ := h k f T hk hT hf hP; ⟨a, h⟩

/-- The criterion is the same when the shift zero is allowed. -/
theorem criterion_shiftZero (R : MvPolynomial (Fin s) ℤ) {d : ℕ∞} (hd : 1 ≤ d) :
    (∀ A : Set ℕ, (∀ a ∈ A, 0 < a) → IsJdShiftZero d A → Solves R A) ↔ Curve R d := by
  refine ⟨fun h => (criterion R hd).1 fun A hA hJ => h A hA hJ.isJdShiftZero, fun h A _ hA => ?_⟩
  obtain ⟨T, hT, hP, h1⟩ := h.exists_family
  obtain ⟨a, H, hH, h2⟩ := hA 1 (fun _ _ => 1) T one_pos hT (fun _ _ => one_pos) hP
  exact h1 A a _ (by simpa using hH) (h2 0)

end UnavoidableEquationsJSets
