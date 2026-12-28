import Conjectures.PolynomialJSets.Sparse
import Mathlib.Tactic.FieldSimp

/-!
# Polynomials in one linear form

`bicoeff` extracts coefficients from an identity
`R (γ s + δ t) = R' (γ' s + δ' t) + F s + G t + c P(s) Q(t)`.
`no_plane` and `proportional_of_triple` replace Lemma 3 of `PROOF.md`, and `step_poly` says that the
step of a triple is a polynomial in either of its first two forms.
-/

namespace PolynomialJSets

open Polynomial

section Plane

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem coeff_linear (γ δ : K) (R : K[X]) (a b : ℕ) :
    (((R.map ((C : K[X] →+* K[X][X]).comp C)).eval (C (C γ * X) + C (C δ) * X)).coeff b).coeff a =
      R.coeff (a + b) * ((a + b).choose a : K) * γ ^ a * δ ^ b := by
  induction R using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, eval_add, coeff_add, hp, hq]; ring
  | monomial n c =>
    rw [map_monomial, eval_monomial, add_pow, Finset.mul_sum]
    have h : ∀ m ∈ Finset.range (n + 1),
        ((C : K[X] →+* K[X][X]).comp C) c *
          ((C (C γ * X)) ^ m * (C (C δ) * X) ^ (n - m) * ((n.choose m : ℕ) : K[X][X])) =
        C (C (c * γ ^ m * δ ^ (n - m) * (n.choose m : K)) * X ^ m) * X ^ (n - m) := by
      intro m _
      rw [RingHom.comp_apply, mul_pow, ← C_pow, ← C_pow, mul_pow, ← C_pow, ← C_pow,
        show ((n.choose m : ℕ) : K[X][X]) = C (C ((n.choose m : ℕ) : K)) by simp]
      simp only [C_mul]
      ring
    rw [Finset.sum_congr rfl h, finsetSum_coeff, finsetSum_coeff]
    simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    simp only [apply_ite (fun p : K[X] => p.coeff a), coeff_C_mul, coeff_X_pow, coeff_zero,
      mul_ite, mul_one, mul_zero, coeff_monomial]
    by_cases hn : n = a + b
    · subst hn
      rw [Finset.sum_eq_single a]
      · simp; ring
      · intro m _ hma
        rw [ite_eq_right (show ¬ a = m from fun h => hma h.symm)]; simp
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · rw [ite_eq_right hn, Finset.sum_eq_zero]
      · simp
      · intro m hm
        have := Finset.mem_range.1 hm
        split_ifs with h1 h2
        · omega
        · rfl
        · rfl

/-- Coefficient comparison in two independent variables. -/
theorem bicoeff (R R' F G P Q : K[X]) (γ δ γ' δ' c : K)
    (h : ∀ s t, R.eval (γ * s + δ * t) = R'.eval (γ' * s + δ' * t) + F.eval s + G.eval t + c * (P.eval s * Q.eval t))
    (a b : ℕ) :
    R.coeff (a + b) * ((a + b).choose a : K) * γ ^ a * δ ^ b =
      R'.coeff (a + b) * ((a + b).choose a : K) * γ' ^ a * δ' ^ b + (if b = 0 then F.coeff a else 0) + (if a = 0 then G.coeff b else 0) +
        c * (P.coeff a * Q.coeff b) := by
  have e : (R.map ((C : K[X] →+* K[X][X]).comp C)).eval (C (C γ * X) + C (C δ) * X) =
      (R'.map ((C : K[X] →+* K[X][X]).comp C)).eval (C (C γ' * X) + C (C δ') * X) +
        C F + G.map C + C (C c * P) * Q.map C := by
    apply Polynomial.funext
    intro q
    apply Polynomial.funext
    intro s
    have h1 : ∀ R : K[X], ∀ q : K[X][X], ∀ u : K[X],
        ((R.map ((C : K[X] →+* K[X][X]).comp C)).eval q).eval u = (R.map C).eval (q.eval u) := by
      intro R q u
      induction R using Polynomial.induction_on' with
      | add p r hp hq => simp only [Polynomial.map_add, eval_add, hp, hq]
      | monomial n c => simp [map_monomial, eval_monomial]
    have h2 : ∀ R : K[X], ∀ q : K[X], ∀ u : K, ((R.map C).eval q).eval u = R.eval (q.eval u) := by
      intro R q u
      induction R using Polynomial.induction_on' with
      | add p r hp hq => simp only [Polynomial.map_add, eval_add, hp, hq]
      | monomial n c => simp [map_monomial, eval_monomial]
    simp only [eval_add, h1]
    simp only [eval_add, eval_mul, eval_C, eval_X, h2]
    rw [h]
    ring
  have e2 := congrArg (fun p : K[X][X] => (p.coeff b).coeff a) e
  simp only [coeff_linear, coeff_add, coeff_C_mul, coeff_map] at e2
  rw [e2, coeff_C]
  congr 1
  · congr 1
    · congr 1
      split_ifs <;> simp
    · rw [coeff_C]
  · rw [coeff_mul_C, coeff_C_mul]; ring

/-- The identity behind a triple is impossible for two independent forms. -/
theorem no_plane (P Q R : K[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (hP0 : P.eval 0 = 0)
    (hQ0 : Q.eval 0 = 0) (γ δ : K)
    (h : ∀ s t, R.eval (γ * s + δ * t) = P.eval s + (Q.eval t - P.eval s) ^ 2) : False := by
  have key := bicoeff R 0 (P + P ^ 2) (Q ^ 2) P Q γ δ 0 0 (-2) (fun s t => by
    rw [h]; simp only [eval_add, eval_pow, eval_zero]; ring)
  simp only [coeff_zero, zero_mul, zero_add] at key
  rw [← coeff_zero_eq_eval_zero] at hP0 hQ0
  have degpos : ∀ P : K[X], P ≠ 0 → P.coeff 0 = 0 → 1 ≤ P.natDegree := by
    intro P hP h0
    by_contra hd
    have h1 : P.natDegree = 0 := by omega
    apply hP
    rw [eq_C_of_natDegree_eq_zero h1, h0, C_0]
  have dP := degpos P hP hP0
  have dQ := degpos Q hQ hQ0
  have hsq : ∀ P : K[X], (P ^ 2).coeff (2 * P.natDegree) = P.leadingCoeff ^ 2 := by
    intro P
    rw [two_mul, sq, sq, coeff_mul_degree_add_degree]
  have k1 := key (2 * P.natDegree) 0
  have k2 := key 0 (2 * Q.natDegree)
  rw [ite_eq_left rfl, ite_eq_right (by omega), hQ0, coeff_add, hsq,
    coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 2 * P.natDegree)] at k1
  rw [ite_eq_right (by omega), ite_eq_left rfl, hP0, hsq] at k2
  simp only [add_zero, zero_add, Nat.choose_self, Nat.choose_zero_right, Nat.cast_one, mul_one,
    pow_zero, mul_zero, zero_mul] at k1 k2
  have lP : P.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.2 hP)
  have lQ : Q.leadingCoeff ^ 2 ≠ 0 := pow_ne_zero _ (leadingCoeff_ne_zero.2 hQ)
  have r1 : R.coeff (2 * P.natDegree) ≠ 0 := left_ne_zero_of_mul (k1 ▸ lP)
  have r2 : R.coeff (2 * Q.natDegree) ≠ 0 := left_ne_zero_of_mul (k2 ▸ lQ)
  have g : γ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero] at k1
    exact lP k1.symm
  have d : δ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), mul_zero] at k2
    exact lQ k2.symm
  have r3 : ∀ m, 1 ≤ m → R.coeff (2 * m) ≠ 0 → P.coeff (2 * m - 1) ≠ 0 ∧ Q.coeff 1 ≠ 0 := by
    intro m hm hr
    have k3 := key (2 * m - 1) 1
    rw [ite_eq_right (by omega), ite_eq_right (by omega), show 2 * m - 1 + 1 = 2 * m by omega] at k3
    have : R.coeff (2 * m) * ((2 * m).choose (2 * m - 1) : K) * γ ^ (2 * m - 1) * δ ^ 1 ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hr ?_) (pow_ne_zero _ g)) (pow_ne_zero _ d)
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    rw [k3] at this
    constructor <;> rintro h0 <;> simp [h0] at this
  have a1 := le_natDegree_of_ne_zero (r3 _ dP r1).1
  have a2 := le_natDegree_of_ne_zero (r3 _ dQ r2).1
  have p1 : P.natDegree = 1 := by omega
  have k4 := key 1 0
  have k5 := key 0 1
  have c1 : (P ^ 2).coeff 1 = 0 := by
    rw [sq, coeff_mul, Finset.Nat.antidiagonal_succ]; simp [hP0]
  have c2 : (Q ^ 2).coeff 1 = 0 := by
    rw [sq, coeff_mul, Finset.Nat.antidiagonal_succ]; simp [hQ0]
  simp only [coeff_add, c1, c2, hP0, hQ0] at k4 k5
  norm_num at k4 k5
  rcases k5 with k5 | k5
  · rw [k5, zero_mul] at k4
    exact (r3 _ dP r1).1 (by rw [p1]; exact k4.symm)
  · exact d k5

omit [CharZero K] in
/-- The case distinction behind `plane_split`. -/
theorem cross {p q α β γ δ : K} {m : ℕ} (h1 : p * α ^ (m + 2) * β = q * γ ^ (m + 2) * δ)
    (h2 : p * α ^ (m + 1) * β ^ 2 = q * γ ^ (m + 1) * δ ^ 2)
    (h3 : p * α ^ (m + 3) ≠ q * γ ^ (m + 3)) :
    (p ≠ 0 ∧ α ≠ 0 ∧ β = 0) ∨ (q ≠ 0 ∧ γ ≠ 0 ∧ δ = 0) := by
  by_cases hz : p * α ^ (m + 2) * β = 0
  · have hz' : q * γ ^ (m + 2) * δ = 0 := h1 ▸ hz
    by_cases hp : p * α ^ (m + 3) = 0
    · right
      have hq : q * γ ^ (m + 3) ≠ 0 := fun h => h3 (hp.trans h.symm)
      have a1 := left_ne_zero_of_mul hq
      have a2 : γ ≠ 0 := fun h => hq (by rw [h, zero_pow (by omega), mul_zero])
      exact ⟨a1, a2, (mul_eq_zero.1 hz').resolve_left (mul_ne_zero a1 (pow_ne_zero _ a2))⟩
    · left
      have a1 := left_ne_zero_of_mul hp
      have a2 : α ≠ 0 := fun h => hp (by rw [h, zero_pow (by omega), mul_zero])
      exact ⟨a1, a2, (mul_eq_zero.1 hz).resolve_left (mul_ne_zero a1 (pow_ne_zero _ a2))⟩
  · exfalso
    have hz' : q * γ ^ (m + 2) * δ ≠ 0 := h1 ▸ hz
    have b0 : β ≠ 0 := right_ne_zero_of_mul hz
    have d0 : δ ≠ 0 := right_ne_zero_of_mul hz'
    have p0 : p ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
    have q0 : q ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz')
    have a0 : α ≠ 0 := fun h => hz (by rw [h, zero_pow (by omega)]; ring)
    have g0 : γ ≠ 0 := fun h => hz' (by rw [h, zero_pow (by omega)]; ring)
    have e : α * δ = γ * β := by
      have : p * α ^ (m + 1) * β * (q * γ ^ (m + 1) * δ) * (α * δ) =
          p * α ^ (m + 1) * β * (q * γ ^ (m + 1) * δ) * (γ * β) := by
        linear_combination (q * γ ^ (m + 1) * δ ^ 2) * h1 - (q * γ ^ (m + 2) * δ) * h2
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero
        (mul_ne_zero p0 (pow_ne_zero _ a0)) b0) (mul_ne_zero (mul_ne_zero q0 (pow_ne_zero _ g0)) d0)) this
    apply h3
    apply mul_left_cancel₀ b0
    linear_combination α * h1 + q * γ ^ (m + 2) * e

/-- If `P(α s + β t) - Q(γ s + δ t) = F(s) - G(t)` with `F, G` of degree at least three, then the two
linear forms are multiples of the two variables, in one of the two orders. -/
theorem plane_split (P Q F G : K[X]) (hF : 3 ≤ F.natDegree) (hG : 3 ≤ G.natDegree) (α β γ δ : K)
    (h : ∀ s t, P.eval (α * s + β * t) - F.eval s = Q.eval (γ * s + δ * t) - G.eval t) :
    (α ≠ 0 ∧ β = 0 ∧ γ = 0 ∧ δ ≠ 0) ∨ (α = 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ δ = 0) := by
  have key := bicoeff P Q F (-G) 0 0 α β γ δ 0 (fun s t => by
    rw [eval_neg]; linear_combination h s t)
  simp only [zero_mul, add_zero] at key
  have mid : ∀ a b, a ≠ 0 → b ≠ 0 →
      P.coeff (a + b) * α ^ a * β ^ b = Q.coeff (a + b) * γ ^ a * δ ^ b := by
    intro a b ha hb
    have k := key a b
    rw [ite_eq_right hb, ite_eq_right ha, add_zero, add_zero] at k
    have hc : (((a + b).choose a : ℕ) : K) ≠ 0 := by
      exact_mod_cast (Nat.choose_pos (by omega)).ne'
    apply mul_left_cancel₀ hc
    linear_combination k
  have lead : ∀ F : K[X], 3 ≤ F.natDegree → F.coeff F.natDegree ≠ 0 := by
    intro F hF h0
    have : F = 0 := leadingCoeff_eq_zero.1 h0
    rw [this] at hF; simp at hF
  have c1 : (P.coeff F.natDegree ≠ 0 ∧ α ≠ 0 ∧ β = 0) ∨
      (Q.coeff F.natDegree ≠ 0 ∧ γ ≠ 0 ∧ δ = 0) := by
    obtain ⟨m, hm⟩ : ∃ m, F.natDegree = m + 3 := ⟨F.natDegree - 3, by omega⟩
    have l := lead F hF
    rw [hm] at l ⊢
    refine cross (p := P.coeff (m + 3)) (q := Q.coeff (m + 3)) (α := α) (β := β) (γ := γ) (δ := δ)
      (m := m) ?_ ?_ ?_
    · simpa using mid (m + 2) 1 (by omega) (by omega)
    · exact mid (m + 1) 2 (by omega) (by omega)
    · intro h0
      have k := key (m + 3) 0
      rw [ite_eq_left rfl, ite_eq_right (by omega)] at k
      simp only [add_zero, Nat.choose_self, Nat.cast_one, mul_one, pow_zero] at k
      exact l (by linear_combination h0 - k)
  have c2 : (P.coeff G.natDegree ≠ 0 ∧ β ≠ 0 ∧ α = 0) ∨
      (Q.coeff G.natDegree ≠ 0 ∧ δ ≠ 0 ∧ γ = 0) := by
    obtain ⟨m, hm⟩ : ∃ m, G.natDegree = m + 3 := ⟨G.natDegree - 3, by omega⟩
    have l := lead G hG
    rw [hm] at l ⊢
    refine cross (p := P.coeff (m + 3)) (q := Q.coeff (m + 3)) (α := β) (β := α) (γ := δ) (δ := γ)
      (m := m) ?_ ?_ ?_
    · have := mid 1 (m + 2) (by omega) (by omega)
      rw [show 1 + (m + 2) = m + 3 by omega] at this
      linear_combination this
    · have := mid 2 (m + 1) (by omega) (by omega)
      rw [show 2 + (m + 1) = m + 3 by omega] at this
      linear_combination this
    · intro h0
      have k := key 0 (m + 3)
      rw [ite_eq_left rfl, ite_eq_right (by omega)] at k
      simp only [zero_add, add_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero,
        coeff_neg] at k
      exact l (by linear_combination k - h0)
  rcases c1 with ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ <;> rcases c2 with ⟨-, b1, b2⟩ | ⟨-, b1, b2⟩
  · exact absurd a2 b1
  · exact Or.inl ⟨a1, a2, b2, b1⟩
  · exact Or.inr ⟨b2, b1, a1, a2⟩
  · exact absurd a2 b1

end Plane

section Forms

variable {σ : Type*} {K : Type*} [Field K] [CharZero K]

variable (W : Submodule K (σ → K))

/-- Equal nonzero polynomials of two forms have proportional forms. -/
theorem proportional_of_eq {i j : σ} {P Q : K[X]} (hP : P ≠ 0) (hQ0 : Q.eval 0 = 0)
    (h : ∀ w ∈ W, P.eval (w i) = Q.eval (w j)) : ∃ a : K, ∀ w ∈ W, w i = a * w j := by
  rcases separated_or_proportional W i j with ⟨w, hw, h1, h2⟩ | h1
  · exfalso
    apply hP
    apply Polynomial.funext
    intro s
    have := h (s • w) (W.smul_mem s hw)
    simpa [h1, h2, hQ0] using this
  · exact h1

/-- The first two forms of a triple are proportional when both polynomials are nonzero. -/
theorem proportional_of_triple {i j k : σ} {P Q R : K[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hP0 : P.eval 0 = 0) (hQ0 : Q.eval 0 = 0) (hj : ∃ w ∈ W, w j ≠ 0)
    (h : ∀ w ∈ W, R.eval (w k) = P.eval (w i) + (Q.eval (w j) - P.eval (w i)) ^ 2) :
    ∃ a : K, ∀ w ∈ W, w i = a * w j := by
  rcases separated_or_proportional W i j with ⟨w1, hw1, h1, h2⟩ | h1
  · rcases separated_or_proportional W j i with ⟨w2, hw2, h3, h4⟩ | ⟨a, ha⟩
    · exfalso
      refine no_plane P Q R hP hQ hP0 hQ0 (w1 k) (w2 k) fun s t => ?_
      have := h (s • w1 + t • w2) (W.add_mem (W.smul_mem _ hw1) (W.smul_mem _ hw2))
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4, mul_one, mul_zero,
        add_zero, zero_add] at this
      rw [← this]; congr 1; ring
    · obtain ⟨w, hw, hwj⟩ := hj
      have ha0 : a ≠ 0 := by rintro rfl; exact hwj (by rw [ha w hw, zero_mul])
      exact ⟨a⁻¹, fun w hw => by rw [ha w hw, inv_mul_cancel_left₀ ha0]⟩
  · exact h1

omit [CharZero K] in
theorem proportional_symm {i j : σ} (hi : ∃ w ∈ W, w i ≠ 0)
    (h : ∃ a : K, ∀ w ∈ W, w i = a * w j) : ∃ a : K, ∀ w ∈ W, w j = a * w i := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨w, hw, hwi⟩ := hi
  have ha0 : a ≠ 0 := by rintro rfl; exact hwi (by rw [ha w hw, zero_mul])
  exact ⟨a⁻¹, fun w hw => by rw [ha w hw, inv_mul_cancel_left₀ ha0]⟩

/-- In a triple, both first values are polynomials in the form of either nonzero one of them. -/
theorem step_poly (P : σ → K[X]) (hP0 : ∀ i, (P i).eval 0 = 0) (hne : ∀ i, ∃ w ∈ W, w i ≠ 0)
    {i j k m : σ} (hm : m = i ∨ m = j) (hPm : P m ≠ 0)
    (h : ∀ w ∈ W, (P k).eval (w k) =
      (P i).eval (w i) + ((P j).eval (w j) - (P i).eval (w i)) ^ 2) :
    ∃ p q : K[X], p.eval 0 = 0 ∧ q.eval 0 = 0 ∧
      ∀ w ∈ W, (P i).eval (w i) = p.eval (w m) ∧ (P j).eval (w j) = q.eval (w m) := by
  have comp0 : ∀ (R : K[X]) (a : K), R.eval 0 = 0 → (R.comp (C a * X)).eval 0 = 0 := by
    intro R a hR; simp [eval_comp, hR]
  have compw : ∀ (R : K[X]) (a s : K), (R.comp (C a * X)).eval s = R.eval (a * s) := by
    intro R a s; simp [eval_comp]
  rcases hm with rfl | rfl
  · by_cases hQ : P j = 0
    · exact ⟨P m, 0, hP0 m, by simp, fun w _ => ⟨rfl, by simp [hQ]⟩⟩
    · obtain ⟨a, ha⟩ := proportional_symm W (hne m)
        (proportional_of_triple W hPm hQ (hP0 m) (hP0 j) (hne j) h)
      exact ⟨P m, (P j).comp (C a * X), hP0 m, comp0 _ _ (hP0 j),
        fun w hw => ⟨rfl, by rw [compw, ha w hw]⟩⟩
  · by_cases hQ : P i = 0
    · exact ⟨0, P m, by simp, hP0 m, fun w _ => ⟨by simp [hQ], rfl⟩⟩
    · obtain ⟨a, ha⟩ := proportional_of_triple W hQ hPm (hP0 i) (hP0 m) (hne m) h
      exact ⟨(P i).comp (C a * X), P m, comp0 _ _ (hP0 i), hP0 m,
        fun w hw => ⟨by rw [compw, ha w hw], rfl⟩⟩

end Forms

end PolynomialJSets
