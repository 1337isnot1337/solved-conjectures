import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# A zero estimate for exponential polynomials

For rational numbers `κ i` and rational polynomials `f i` of degree at most `N`, the functions
`exp (-κ i z) f i (z)` have a Wronskian which is an exponential times the polynomial `wdet κ f`.
We show that this polynomial is nonzero when, for each frequency, the polynomials with that
frequency are linearly independent, and bound its orders of vanishing at `0` and `1`.
-/

namespace HarmonicOvershoots

open Polynomial

/-- The operator `D - κ`. It describes differentiation of `exp (-κ z) f(z)`. -/
noncomputable def tw (κ : ℚ) (f : ℚ[X]) : ℚ[X] := derivative f - C κ * f

lemma tw_natDegree_le (κ : ℚ) {f : ℚ[X]} {N : ℕ} (h : f.natDegree ≤ N) :
    (tw κ f).natDegree ≤ N := by
  unfold tw
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_derivative_le f).trans (by omega)
  · exact (natDegree_C_mul_le _ _).trans h

lemma tw_iterate_natDegree_le (κ : ℚ) {f : ℚ[X]} {N : ℕ} (h : f.natDegree ≤ N) (j : ℕ) :
    ((tw κ)^[j] f).natDegree ≤ N := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply']; exact tw_natDegree_le κ ih

/-- The matrix of twisted derivatives. -/
noncomputable def wmat {m : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X]) : Matrix (Fin m) (Fin m) ℚ[X] :=
  fun i j => (tw (κ i))^[(j : ℕ)] (f i)

/-- The polynomial factor of the Wronskian of the functions `exp (-κ i z) f i (z)`. -/
noncomputable def wdet {m : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X]) : ℚ[X] := (wmat κ f).det

/-- For each frequency, the polynomials with this frequency are linearly independent. -/
def BlockIndep {m : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X]) : Prop :=
  ∀ c : Fin m → ℚ, (∀ t : ℚ, ∑ i, (if κ i = t then c i else 0) • f i = 0) → c = 0

/-- The logarithmic derivative equation `A' B - A B' = t A B` has only trivial solutions. -/
lemma log_deriv_eq {A B : ℚ[X]} (hB : B ≠ 0) {t : ℚ}
    (h : derivative A * B - A * derivative B = C t * A * B) :
    A = 0 ∨ (t = 0 ∧ ∃ c : ℚ, A = C c * B) := by
  by_cases hA : A = 0
  · exact Or.inl hA
  right
  have key : ∀ A : ℚ[X], A ≠ 0 → (derivative A * B - A * derivative B = C t * A * B) →
      t = 0 ∧ A.natDegree = B.natDegree := by
    intro A hA h
    have h1 := congrArg (fun p => coeff p (A.natDegree + B.natDegree)) h
    have hl : (derivative A * B).coeff (A.natDegree + B.natDegree) = 0 := by
      by_cases hd : A.natDegree = 0
      · rw [natDegree_eq_zero] at hd
        obtain ⟨x, rfl⟩ := hd
        simp
      · apply coeff_eq_zero_of_natDegree_lt
        have := natDegree_derivative_lt hd
        exact lt_of_le_of_lt natDegree_mul_le (by omega)
    have hr : (A * derivative B).coeff (A.natDegree + B.natDegree) = 0 := by
      by_cases hd : B.natDegree = 0
      · rw [natDegree_eq_zero] at hd
        obtain ⟨x, rfl⟩ := hd
        simp
      · apply coeff_eq_zero_of_natDegree_lt
        have := natDegree_derivative_lt hd
        exact lt_of_le_of_lt natDegree_mul_le (by omega)
    have hlc : (A * B).coeff (A.natDegree + B.natDegree) ≠ 0 := by
      rw [coeff_mul_degree_add_degree]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hA) (leadingCoeff_ne_zero.2 hB)
    simp only [coeff_sub, hl, hr, sub_zero, mul_assoc, coeff_C_mul] at h1
    have ht : t = 0 := by
      rcases mul_eq_zero.1 h1.symm with h | h
      · exact h
      · exact absurd h hlc
    refine ⟨ht, ?_⟩
    subst ht
    have h2 : derivative A * B = A * derivative B := by
      have : derivative A * B - A * derivative B = 0 := by rw [h]; simp
      exact sub_eq_zero.1 this
    by_contra hne
    have hlA := leadingCoeff_ne_zero.2 hA
    have hlB := leadingCoeff_ne_zero.2 hB
    -- compare coefficients through `X * derivative`
    have h3 : (X * derivative A) * B = A * (X * derivative B) := by
      linear_combination X * h2
    have e : ∀ P : ℚ[X], (X * derivative P).natDegree ≤ P.natDegree := by
      intro P
      by_cases hd : P.natDegree = 0
      · rw [natDegree_eq_zero] at hd
        obtain ⟨x, rfl⟩ := hd
        simp
      · have := natDegree_derivative_lt hd
        exact natDegree_mul_le.trans (by rw [natDegree_X]; omega)
    have e2 : ∀ P : ℚ[X], (X * derivative P).coeff P.natDegree
        = P.natDegree * P.leadingCoeff := by
      intro P
      cases hP : P.natDegree with
      | zero => simp
      | succ d =>
        rw [coeff_X_mul, coeff_derivative, leadingCoeff, hP]; push_cast; ring
    have h4 := congrArg (fun p => coeff p (A.natDegree + B.natDegree)) h3
    rw [coeff_mul_add_eq_of_natDegree_le (e A) le_rfl,
      coeff_mul_add_eq_of_natDegree_le le_rfl (e B), e2, e2] at h4
    have h5 : ((A.natDegree : ℚ) - B.natDegree) * (A.leadingCoeff * B.leadingCoeff) = 0 := by
      simp only [leadingCoeff] at h4 ⊢
      linear_combination h4
    rcases mul_eq_zero.1 h5 with h6 | h6
    · exact hne (by exact_mod_cast sub_eq_zero.1 h6)
    · exact mul_ne_zero hlA hlB h6
  obtain ⟨ht, hdeg⟩ := key A hA h
  refine ⟨ht, A.leadingCoeff / B.leadingCoeff, ?_⟩
  have hlB := leadingCoeff_ne_zero.2 hB
  by_contra hne
  set c := A.leadingCoeff / B.leadingCoeff with hc
  have hA' : A - C c * B ≠ 0 := sub_ne_zero.2 hne
  have := (key (A - C c * B) hA' (by
    simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    rw [ht, C_0] at h ⊢
    linear_combination h)).2
  have hz : (A - C c * B).coeff B.natDegree = 0 := by
    rw [coeff_sub, coeff_C_mul]
    have : A.coeff B.natDegree = A.leadingCoeff := by rw [← hdeg]; rfl
    rw [this, hc]
    change _ - _ * B.leadingCoeff = 0
    field_simp
    ring
  rw [← this] at hz
  exact hA' (leadingCoeff_eq_zero.1 hz)

lemma derivative_eq_tw (κ : ℚ) (f : ℚ[X]) : derivative f = tw κ f + C κ * f := by
  unfold tw; ring

lemma derivative_iterate_tw (κ : ℚ) (f : ℚ[X]) (j : ℕ) :
    derivative ((tw κ)^[j] f) = (tw κ)^[j + 1] f + C κ * (tw κ)^[j] f := by
  rw [Function.iterate_succ_apply', ← derivative_eq_tw]

/-- Nonvanishing of the Wronskian polynomial. -/
theorem wdet_ne_zero : ∀ {m : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X]), BlockIndep κ f →
    wdet κ f ≠ 0 := by
  intro m
  induction m with
  | zero => intro κ f _; simp [wdet]
  | succ m ih =>
    intro κ f hind h0
    have hsub : BlockIndep (fun i : Fin m => κ i.castSucc) (fun i => f i.castSucc) := by
      intro c hc
      have := hind (Fin.snoc c 0) (by
        intro t
        rw [Fin.sum_univ_castSucc]
        simpa using hc t)
      funext i
      have h := congrFun this i.castSucc
      simpa using h
    have h1 := ih _ _ hsub
    obtain ⟨A, hA0, hA⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    have rel : ∀ j : ℕ, j ≤ m → ∑ i, A i * (tw (κ i))^[j] (f i) = 0 := by
      intro j hj
      have := congrFun hA ⟨j, by omega⟩
      simpa [Matrix.vecMul, dotProduct, wmat] using this
    have small : ∀ c : Fin m → ℚ[X],
        (∀ j < m, ∑ i : Fin m, c i * (tw (κ i.castSucc))^[j] (f i.castSucc) = 0) → c = 0 := by
      intro c hc
      by_contra hne
      refine h1 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨c, hne, ?_⟩)
      funext j
      simpa [Matrix.vecMul, dotProduct, wmat] using hc j j.2
    set L := A (Fin.last m) with hL
    have hL0 : L ≠ 0 := by
      intro hz
      apply hA0
      have : (fun i : Fin m => A i.castSucc) = 0 := by
        apply small
        intro j hj
        have := rel j hj.le
        rw [Fin.sum_univ_castSucc, ← hL, hz] at this
        simpa using this
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · exact hz
      · exact congrFun this i
    have rel2 : ∀ j < m, ∑ i, (derivative (A i) + C (κ i) * A i) * (tw (κ i))^[j] (f i) = 0 := by
      intro j hj
      have h2 := congrArg derivative (rel j hj.le)
      rw [derivative_sum, derivative_zero] at h2
      have h3 := rel (j + 1) hj
      rw [← h2, eq_comm, ← sub_eq_zero, ← Finset.sum_sub_distrib]
      rw [← h3]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [derivative_mul, derivative_iterate_tw]; ring
    have eqs : (fun i : Fin m => L * (derivative (A i.castSucc) + C (κ i.castSucc) * A i.castSucc)
        - (derivative L + C (κ (Fin.last m)) * L) * A i.castSucc) = 0 := by
      apply small
      intro j hj
      have h2 := rel2 j hj
      have h3 := rel j hj.le
      rw [Fin.sum_univ_castSucc, ← hL] at h2 h3
      have : ∀ i : Fin m, (L * (derivative (A i.castSucc) + C (κ i.castSucc) * A i.castSucc)
        - (derivative L + C (κ (Fin.last m)) * L) * A i.castSucc) *
          (tw (κ i.castSucc))^[j] (f i.castSucc) =
          L * ((derivative (A i.castSucc) + C (κ i.castSucc) * A i.castSucc) *
            (tw (κ i.castSucc))^[j] (f i.castSucc)) -
          (derivative L + C (κ (Fin.last m)) * L) *
            (A i.castSucc * (tw (κ i.castSucc))^[j] (f i.castSucc)) := by
        intro i; ring
      simp_rw [this]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linear_combination L * h2 - (derivative L + C (κ (Fin.last m)) * L) * h3
    have sol : ∀ i : Fin m, ∃ c : ℚ, A i.castSucc = C c * L ∧
        (κ i.castSucc ≠ κ (Fin.last m) → c = 0) := by
      intro i
      have h2 := congrFun eqs i
      simp only [Pi.zero_apply] at h2
      rcases log_deriv_eq hL0 (A := A i.castSucc) (t := κ (Fin.last m) - κ i.castSucc)
        (by rw [C_sub]; linear_combination h2) with h | ⟨h, c, hc⟩
      · exact ⟨0, by simp [h], fun _ => rfl⟩
      · exact ⟨c, hc, fun hne => absurd (sub_eq_zero.1 h).symm hne⟩
    choose c hc hc0 using sol
    have h2 := rel 0 (Nat.zero_le _)
    rw [Fin.sum_univ_castSucc, ← hL] at h2
    simp only [Function.iterate_zero, id] at h2
    have h3 : ∑ i : Fin m, c i • f i.castSucc + f (Fin.last m) = 0 := by
      apply mul_left_cancel₀ hL0
      rw [mul_zero, ← h2, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc i, smul_eq_C_mul]; ring
    have := hind (Fin.snoc c 1) (by
      intro t
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      by_cases ht : κ (Fin.last m) = t
      · rw [ite_eq_left ht, one_smul, ← h3]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rfl
        · rw [hc0 i (by rw [ht]; exact h)]
      · rw [ite_eq_right ht, zero_smul, add_zero]
        refine Finset.sum_eq_zero fun i _ => ?_
        split_ifs with h
        · rw [hc0 i (by rw [h]; exact fun h' => ht h'.symm), zero_smul]
        · rw [zero_smul])
    have h := congrFun this (Fin.last m)
    simp at h

lemma wdet_natDegree_le {m : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X]) {N : ℕ}
    (h : ∀ i, (f i).natDegree ≤ N) : (wdet κ f).natDegree ≤ m * N := by
  unfold wdet
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ N fun i _ => ?_).trans (by simp)
  exact tw_iterate_natDegree_le _ (h _) _

/-! ### Orders of vanishing -/

/-- The power series of `exp (-κ z)`. -/
noncomputable def expS (κ : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (-κ) ^ n / (n.factorial : ℚ)

lemma constantCoeff_expS (κ : ℚ) : PowerSeries.constantCoeff (expS κ) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [expS]

lemma derivative_expS (κ : ℚ) :
    PowerSeries.derivative (R := ℚ) (expS κ) = -(PowerSeries.C κ) * expS κ := by
  ext n
  rw [PowerSeries.coeff_derivative, neg_mul, map_neg, PowerSeries.coeff_C_mul]
  simp only [expS, PowerSeries.coeff_mk, Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h2 : (n : ℚ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

lemma derivative_expS_mul (κ : ℚ) (f : ℚ[X]) :
    PowerSeries.derivative (R := ℚ) (expS κ * (f : PowerSeries ℚ))
      = expS κ * ((tw κ f : ℚ[X]) : PowerSeries ℚ) := by
  rw [Derivation.leibniz, derivative_expS, PowerSeries.derivative_coe]
  simp only [tw, coe_sub, coe_mul, coe_C, smul_eq_mul]
  ring

lemma derivative_iterate_expS_mul (κ : ℚ) (f : ℚ[X]) (j : ℕ) :
    (PowerSeries.derivative (R := ℚ))^[j] (expS κ * (f : PowerSeries ℚ))
      = expS κ * (((tw κ)^[j] f : ℚ[X]) : PowerSeries ℚ) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, derivative_expS_mul,
      Function.iterate_succ_apply']

lemma X_pow_dvd_derivative {G : PowerSeries ℚ} {h : ℕ} (hG : (PowerSeries.X) ^ h ∣ G) :
    (PowerSeries.X) ^ (h - 1) ∣ PowerSeries.derivative (R := ℚ) G := by
  rw [PowerSeries.X_pow_dvd_iff] at hG ⊢
  intro n hn
  rw [PowerSeries.coeff_derivative, hG _ (by omega), zero_mul]

lemma X_pow_dvd_derivative_iterate {G : PowerSeries ℚ} {h : ℕ} (hG : (PowerSeries.X) ^ h ∣ G)
    (j : ℕ) : (PowerSeries.X) ^ (h - j) ∣ (PowerSeries.derivative (R := ℚ))^[j] G := by
  induction j with
  | zero => simpa using hG
  | succ j ih =>
    rw [Function.iterate_succ_apply', ← Nat.sub_sub]
    exact X_pow_dvd_derivative ih

lemma powerSeries_iterate_derivative_sum {ι : Type*} (s : Finset ι)
    (g : ι → PowerSeries ℚ) (c : ι → ℚ)
    (j : ℕ) : (PowerSeries.derivative (R := ℚ))^[j] (∑ i ∈ s, c i • g i)
      = ∑ i ∈ s, c i • (PowerSeries.derivative (R := ℚ))^[j] (g i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply', ih, map_sum, Derivation.map_smul]

/-- If independent combinations of the functions `exp (-κ i z) f i (z)` vanish at zero to orders
`h r`, the Wronskian polynomial is divisible by the corresponding power of `X`. -/
theorem X_pow_dvd_wdet {m : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X])
    (A : Matrix (Fin m) (Fin m) ℚ) (hA : A.det ≠ 0) (h : Fin m → ℕ)
    (H : ∀ r, ∀ j < h r, ∑ i, A r i * ((tw (κ i))^[j] (f i)).eval 0 = 0) :
    (X : ℚ[X]) ^ (∑ r, (h r - m)) ∣ wdet κ f := by
  classical
  let G : Fin m → PowerSeries ℚ := fun r => ∑ i, A r i • (expS (κ i) * (f i : PowerSeries ℚ))
  have hder : ∀ r j, (PowerSeries.derivative (R := ℚ))^[j] (G r)
      = ∑ i, A r i • (expS (κ i) * (((tw (κ i))^[j] (f i) : ℚ[X]) : PowerSeries ℚ)) := by
    intro r j
    simp only [G, powerSeries_iterate_derivative_sum, derivative_iterate_expS_mul]
  have hG : ∀ r, (PowerSeries.X) ^ (h r) ∣ G r := by
    intro r
    rw [PowerSeries.X_pow_dvd_iff]
    intro j hj
    have h1 := PowerSeries.constantCoeff_iterate_derivative (G r) j
    rw [hder] at h1
    have h2 : PowerSeries.constantCoeff (∑ i, A r i • (expS (κ i) *
        (((tw (κ i))^[j] (f i) : ℚ[X]) : PowerSeries ℚ))) = 0 := by
      rw [map_sum, ← H r j hj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [PowerSeries.smul_eq_C_mul, map_mul, map_mul, constantCoeff_expS,
        PowerSeries.constantCoeff_C, one_mul, Polynomial.constantCoeff_coe,
        coeff_zero_eq_eval_zero]
    rw [h2] at h1
    have hf : (j.factorial : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    simpa [hf] using h1.symm
  have hdet : (Matrix.of fun r (j : Fin m) => (PowerSeries.derivative (R := ℚ))^[(j : ℕ)] (G r)).det
      = PowerSeries.C A.det * ((∏ i, expS (κ i)) * ((wdet κ f : ℚ[X]) : PowerSeries ℚ)) := by
    have e1 : (Matrix.of fun r (j : Fin m) => (PowerSeries.derivative (R := ℚ))^[(j : ℕ)] (G r))
        = (A.map PowerSeries.C) * (Matrix.of fun i j => expS (κ i) *
          ((wmat κ f).map fun p : ℚ[X] => (p : PowerSeries ℚ)) i j) := by
      ext1 r j
      simp only [Matrix.of_apply, hder, Matrix.mul_apply, Matrix.map_apply, wmat,
        PowerSeries.smul_eq_C_mul]
    have e2 : ((wmat κ f).map fun p : ℚ[X] => (p : PowerSeries ℚ)).det
        = ((wdet κ f : ℚ[X]) : PowerSeries ℚ) := by
      rw [wdet]
      exact ((coeToPowerSeries.ringHom (R := ℚ)).map_det (wmat κ f)).symm
    rw [e1, Matrix.det_mul, ← e2, Matrix.det_mul_column]
    congr 1
    exact ((PowerSeries.C (R := ℚ)).map_det A).symm
  have hdvd : (PowerSeries.X) ^ (∑ r, (h r - m)) ∣
      (Matrix.of fun r (j : Fin m) => (PowerSeries.derivative (R := ℚ))^[(j : ℕ)] (G r)).det := by
    rw [Matrix.det_apply]
    refine Finset.dvd_sum fun σ _ => ?_
    refine Dvd.dvd.mul_left ?_ _ |>.trans (dvd_of_eq (Units.smul_def _ _ |>.trans
      (zsmul_eq_mul _ _)).symm)
    rw [← Equiv.sum_comp σ, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    exact (pow_dvd_pow _ (by have := i.2; omega)).trans
      (X_pow_dvd_derivative_iterate (hG (σ i)) i)
  rw [hdet, ← mul_assoc] at hdvd
  have hu : IsUnit (PowerSeries.C A.det * ∏ i, expS (κ i)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [map_prod, constantCoeff_expS, hA]
  rw [hu.dvd_mul_left, PowerSeries.X_pow_dvd_iff] at hdvd
  rw [Polynomial.X_pow_dvd_iff]
  intro d hd
  simpa using hdvd d hd

lemma tw_comp (κ : ℚ) (f : ℚ[X]) (a : ℚ) : tw κ (f.comp (X + C a)) = (tw κ f).comp (X + C a) := by
  simp [tw, derivative_comp]

lemma tw_iterate_comp (κ : ℚ) (f : ℚ[X]) (a : ℚ) (j : ℕ) :
    (tw κ)^[j] (f.comp (X + C a)) = ((tw κ)^[j] f).comp (X + C a) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, tw_comp, Function.iterate_succ_apply']

lemma wdet_comp {m : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X]) (a : ℚ) :
    wdet κ (fun i => (f i).comp (X + C a)) = (wdet κ f).comp (X + C a) := by
  have := (compRingHom (X + C a) : ℚ[X] →+* ℚ[X]).map_det (wmat κ f)
  rw [coe_compRingHom_apply] at this
  rw [wdet, wdet, this]
  congr 1
  ext1 i j
  simp [wmat, tw_iterate_comp]

/-- The zero estimate. The rows of `A` give independent combinations with vanishing orders `h r`
at `0`. The nonzero vector `c` gives a combination that vanishes to order `g` at `1`. -/
theorem zero_estimate {m N : ℕ} (κ : Fin m → ℚ) (f : Fin m → ℚ[X]) (hind : BlockIndep κ f)
    (hN : ∀ i, (f i).natDegree ≤ N)
    (A : Matrix (Fin m) (Fin m) ℚ) (hA : A.det ≠ 0) (h : Fin m → ℕ)
    (H : ∀ r, ∀ j < h r, ∑ i, A r i * ((tw (κ i))^[j] (f i)).eval 0 = 0)
    (c : Fin m → ℚ) (hc : c ≠ 0) (g : ℕ)
    (Hc : ∀ j < g, ∑ i, c i * ((tw (κ i))^[j] (f i)).eval 1 = 0) :
    (∑ r, (h r - m)) + (g - m) ≤ m * N := by
  classical
  have h1 := X_pow_dvd_wdet κ f A hA h H
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hc
  have h2 := X_pow_dvd_wdet κ (fun i => (f i).comp (X + C 1))
    ((1 : Matrix (Fin m) (Fin m) ℚ).updateRow i0 c)
    (by
      have := Matrix.det_updateRow_sum (1 : Matrix (Fin m) (Fin m) ℚ) i0 c
      have hs : ∑ k, c k • (1 : Matrix (Fin m) (Fin m) ℚ) k = c := by
        ext j
        simp [Finset.sum_apply, Matrix.one_apply]
      rw [hs] at this
      simpa [this] using hi0)
    (Function.update 0 i0 g) (by
      intro r j hj
      by_cases hr : r = i0
      · subst hr
        rw [Function.update_self] at hj
        refine Eq.trans ?_ (Hc j hj)
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [tw_iterate_comp, eval_comp, Matrix.updateRow_self]
        simp
      · rw [Function.update_of_ne hr] at hj
        simp at hj)
  have h3 : (∑ r, (Function.update (0 : Fin m → ℕ) i0 g r - m)) = g - m := by
    rw [Finset.sum_eq_single i0]
    · simp
    · intro b _ hb
      simp [Function.update_of_ne hb]
    · simp
  rw [h3, wdet_comp] at h2
  have h4 : (X - C 1 : ℚ[X]) ^ (g - m) ∣ wdet κ f := by
    have := (compRingHom (X - C 1 : ℚ[X])).map_dvd h2
    simpa [comp_assoc] using this
  have hco : IsCoprime ((X : ℚ[X]) ^ (∑ r, (h r - m))) ((X - C 1 : ℚ[X]) ^ (g - m)) :=
    IsCoprime.pow ⟨1, -1, by simp⟩
  have hd := natDegree_le_of_dvd (hco.mul_dvd h1 h4) (wdet_ne_zero κ f hind)
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) (pow_ne_zero _ (X_sub_C_ne_zero 1)),
    natDegree_pow, natDegree_pow, natDegree_X, natDegree_X_sub_C, mul_one, mul_one] at hd
  exact hd.trans (wdet_natDegree_le κ f hN)

end HarmonicOvershoots
