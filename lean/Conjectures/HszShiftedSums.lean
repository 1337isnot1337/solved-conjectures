import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Pi.Interval

/-!
# Shifted sums of pure O-sequences

Conjecture 3.1 of Hà, Stokes and Zanello, *Pure O-sequences and matroid h-vectors*
(arXiv:1006.0325v2), fails in every socle degree `e ≥ 5`, even when each input is the h-vector
of the divisors of one monomial.

A monomial in `n` variables is its exponent vector `Fin n → ℕ`, divisibility is the pointwise
order, and an order ideal is a finite nonempty lower set. Sequences are functions `ℕ → ℕ`,
zero beyond the socle degree.

Main results:

* `shiftedSum_family_not_pure`, `conjecture31_false`: the counterexamples for every `e ≥ 5`.
* `degree_four_cubic`, `principal_four`: in socle degree four the conclusion holds when the second
  input is the divisors of one cubic monomial.
* `least_principal_failure`: assuming the published Theorem 3.9 (socle degrees at most three,
  not proved here), `5` is the least socle degree where the conjecture fails with a principal
  second input.
* `family_differentiable`, `family_unimodal`: each counterexample sum is unimodal and
  differentiable for as long as it is nondecreasing.
-/

namespace HszShiftedSums

open Finset Polynomial

/-- A monomial in `n` variables, recorded by its exponents. -/
abbrev Mono (n : ℕ) := Fin n → ℕ

variable {n : ℕ}

/-- The degree of a monomial. -/
def deg (u : Mono n) : ℕ := ∑ i, u i

/-- The number of monomials of degree `i` in `S`. -/
def count (S : Finset (Mono n)) (i : ℕ) : ℕ := #{u ∈ S | deg u = i}

/-- A (monomial) order ideal: a finite nonempty set of monomials closed under divisors. -/
def IsOrderIdeal (S : Finset (Mono n)) : Prop := S.Nonempty ∧ IsLowerSet (S : Set (Mono n))

/-- A pure order ideal: all maximal monomials have the same degree. -/
def IsPureOrderIdeal (S : Finset (Mono n)) : Prop :=
  IsOrderIdeal S ∧ ∃ d, ∀ M, Maximal (· ∈ S) M → deg M = d

/-- An O-sequence: the h-vector of an order ideal. -/
def IsOSequence (h : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ) (S : Finset (Mono n)), IsOrderIdeal S ∧ ∀ i, count S i = h i

/-- A pure O-sequence: the h-vector of a pure order ideal. -/
def IsPureOSequence (h : ℕ → ℕ) : Prop :=
  ∃ (n : ℕ) (S : Finset (Mono n)), IsPureOrderIdeal S ∧ ∀ i, count S i = h i

/-- `e` is the socle degree of `h`: the last degree with a nonzero entry. -/
def HasSocleDegree (h : ℕ → ℕ) (e : ℕ) : Prop := h e ≠ 0 ∧ ∀ i, e < i → h i = 0

/-- The first difference `(h 0, h 1 - h 0, h 2 - h 1, …)`. -/
def firstDiff (h : ℕ → ℕ) : ℕ → ℤ
  | 0 => h 0
  | i + 1 => (h (i + 1) : ℤ) - h i

/-- The shifted sum `(h 0, h 1 + h' 0, h 2 + h' 1, …)`. -/
def shiftedSum (h h' : ℕ → ℕ) : ℕ → ℕ
  | 0 => h 0
  | i + 1 => h (i + 1) + h' i

/-- The numerical hypotheses of Conjecture 3.1 in socle degree `e`; `(e + 1) / 2 = ⌈e/2⌉`. -/
def Dominated (e : ℕ) (h h' : ℕ → ℕ) : Prop :=
  (∀ i ≤ (e + 1) / 2, firstDiff h' i ≤ firstDiff h i) ∧ ∀ i ≤ e - 1, h' i ≤ h i

/-- Hà–Stokes–Zanello, Conjecture 3.1, in socle degree `e`. -/
def Conjecture31 (e : ℕ) : Prop :=
  ∀ h h' : ℕ → ℕ, IsPureOSequence h → HasSocleDegree h e → IsPureOSequence h' →
    HasSocleDegree h' (e - 1) → Dominated e h h' → IsPureOSequence (shiftedSum h h')

/-- Conjecture 3.1 restricted to a second input consisting of the divisors of one monomial. -/
def Principal31 (e : ℕ) : Prop :=
  ∀ h : ℕ → ℕ, IsPureOSequence h → HasSocleDegree h e →
    ∀ (m : ℕ) (w : Mono m), deg w = e - 1 → Dominated e h (count (Iic w)) →
      IsPureOSequence (shiftedSum h (count (Iic w)))

/-! ## Generating polynomials -/

/-- The h-polynomial of a set of monomials. -/
noncomputable def gen (S : Finset (Mono n)) : ℕ[X] := ∑ u ∈ S, X ^ deg u

lemma coeff_gen (S : Finset (Mono n)) (i : ℕ) : (gen S).coeff i = count S i := by
  simp [gen, count, finsetSum_coeff, coeff_X_pow, Finset.sum_boole, eq_comm]

/-- `[a] = 1 + t + ⋯ + t^(a-1)`. -/
noncomputable def qint (a : ℕ) : ℕ[X] := ∑ j ∈ range a, X ^ j

lemma gen_Iic (u : Mono n) : gen (Iic u) = ∏ i, qint (u i + 1) := by
  have h : Iic u = Fintype.piFinset fun i => range (u i + 1) := by
    ext v; simp [Pi.le_def]
  simp only [gen, deg, qint, h, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_univ_sum]

lemma eval_qint (a : ℕ) : (qint a).eval 1 = a := by simp [qint, eval_finsetSum]

lemma eval_gen (S : Finset (Mono n)) : (gen S).eval 1 = #S := by simp [gen, eval_finsetSum]

lemma card_Iic_mono (u : Mono n) : #(Iic u) = ∏ i, (u i + 1) := by
  rw [← eval_gen, gen_Iic, eval_prod]; simp [eval_qint]

/-! ## Order ideals -/

lemma deg_mono {u v : Mono n} (h : u ≤ v) : deg u ≤ deg v := Finset.sum_le_sum fun i _ => h i

lemma eq_of_le_of_deg {u v : Mono n} (h : u ≤ v) (hd : deg v ≤ deg u) : u = v := by
  funext i
  by_contra hi
  have : deg u < deg v :=
    Finset.sum_lt_sum (fun j _ => h j) ⟨i, mem_univ _, lt_of_le_of_ne (h i) hi⟩
  omega

lemma orderIdeal_Iic (u : Mono n) : IsOrderIdeal (Iic u) :=
  ⟨⟨u, mem_Iic.2 le_rfl⟩, by rw [coe_Iic]; exact isLowerSet_Iic u⟩

lemma pure_Iic (u : Mono n) : IsPureOrderIdeal (Iic u) := by
  refine ⟨orderIdeal_Iic u, deg u, fun M hM => ?_⟩
  have h : M ≤ u := mem_Iic.1 hM.prop
  rw [le_antisymm h (hM.le_of_ge (mem_Iic.2 le_rfl) h)]

/-- Every member of a finite set divides a maximal member. -/
lemma exists_maximal_above {S : Finset (Mono n)} {u : Mono n} (hu : u ∈ S) :
    ∃ M, u ≤ M ∧ Maximal (· ∈ S) M :=
  S.finite_toSet.exists_le_maximal hu

/-- A pure order ideal whose h-vector has socle degree `e` has all maximal monomials in
degree `e`, so every monomial of it divides one of degree `e`. -/
lemma pure_socle {S : Finset (Mono n)} (hS : IsPureOrderIdeal S) {e : ℕ} (he : count S e ≠ 0)
    (htop : ∀ i, e < i → count S i = 0) :
    (∀ u ∈ S, deg u ≤ e) ∧ ∀ u ∈ S, ∃ M ∈ S, u ≤ M ∧ deg M = e := by
  obtain ⟨_, d, hd⟩ := hS
  have hle : ∀ u ∈ S, deg u ≤ e := by
    intro u hu
    by_contra h
    have h0 := htop (deg u) (by omega)
    rw [count, card_eq_zero, filter_eq_empty_iff] at h0
    exact h0 hu rfl
  obtain ⟨u, hu⟩ := card_ne_zero.1 he
  rw [mem_filter] at hu
  obtain ⟨M, huM, hM⟩ := exists_maximal_above hu.1
  have hde : d = e := by
    have h1 := deg_mono huM
    have h2 := hle M hM.prop
    have h3 := hd M hM
    omega
  refine ⟨hle, fun v hv => ?_⟩
  obtain ⟨M', hv', hM'⟩ := exists_maximal_above hv
  exact ⟨M', hM'.prop, hv', hde ▸ hd M' hM'⟩

/-- A lower set in which every monomial divides one of top degree `d` is pure. -/
lemma pure_of {S : Finset (Mono n)} (hS : IsOrderIdeal S) (d : ℕ)
    (hup : ∀ u ∈ S, ∃ M ∈ S, u ≤ M ∧ deg M = d) : IsPureOrderIdeal S := by
  refine ⟨hS, d, fun M hM => ?_⟩
  obtain ⟨N, hN, hMN, hd⟩ := hup M hM.prop
  have := hM.le_of_ge hN hMN
  rw [le_antisymm hMN this, hd]

lemma deg_single (i : Fin n) (a : ℕ) : deg (Pi.single i a : Mono n) = a := by
  simp [deg, Finset.sum_pi_single']

/-- The linear coefficient counts the variables occurring in `S`. -/
lemma count_one (S : Finset (Mono n)) : count S 1 = #{p | (Pi.single p 1 : Mono n) ∈ S} := by
  have h : {u ∈ S | deg u = 1}
      = ({p | (Pi.single p 1 : Mono n) ∈ S} : Finset (Fin n)).image
          fun p => (Pi.single p 1 : Mono n) := by
    ext u
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hu, hd⟩
      obtain ⟨p, hp⟩ : ∃ p, u p ≠ 0 := by
        by_contra h
        push Not at h
        simp [deg, h] at hd
      have hle : (Pi.single p 1 : Mono n) ≤ u := by
        intro i
        rcases eq_or_ne i p with rfl | hi
        · rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 hp
        · simp [hi]
      have := eq_of_le_of_deg hle (by rw [deg_single, hd])
      exact ⟨p, this ▸ hu, this⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨hp, deg_single _ _⟩
  rw [count, h, card_image_of_injective]
  intro p q hpq
  by_contra hne
  have := congrFun hpq p
  simp [hne] at this

/-! ## The counterexample family -/

/-- The squarefree monomial of degree `e`. -/
def uP (e : ℕ) : Mono e := fun _ => 1

/-- `x² y²` times a squarefree monomial in `k` further variables. -/
def uQ (k : ℕ) : Mono (k + 2) := Fin.cons 2 (Fin.cons 2 fun _ => 1)

lemma deg_uQ (k : ℕ) : deg (uQ k) = k + 4 := by
  simp [deg, uQ, Fin.sum_univ_succ]; omega

lemma gen_uP (e : ℕ) : gen (Iic (uP e)) = (1 + X) ^ e := by
  simp [gen_Iic, uP, qint, sum_range_succ]

lemma gen_uQ (k : ℕ) : gen (Iic (uQ k)) = (1 + X + X ^ 2) ^ 2 * (1 + X) ^ k := by
  simp [gen_Iic, uQ, qint, Fin.prod_univ_succ, sum_range_succ]
  ring

/-- The first input `P = [2]^e`, here with `e = k + 5`. -/
noncomputable def famP (k : ℕ) : ℕ → ℕ := count (Iic (uP (k + 5)))

/-- The second input `Q = [3]^2 [2]^(e-5)`. -/
noncomputable def famQ (k : ℕ) : ℕ → ℕ := count (Iic (uQ k))

/-- The shifted sum `H = P + tQ`. -/
noncomputable def famH (k : ℕ) : ℕ → ℕ := shiftedSum (famP k) (famQ k)

lemma famP_eq (k i : ℕ) : famP k i = ((1 + X : ℕ[X]) ^ (k + 5)).coeff i := by
  rw [famP, ← coeff_gen, gen_uP]

lemma famQ_eq (k i : ℕ) : famQ k i = ((1 + X + X ^ 2 : ℕ[X]) ^ 2 * (1 + X) ^ k).coeff i := by
  rw [famQ, ← coeff_gen, gen_uQ]

/-- The h-polynomial of the sum. -/
noncomputable def polyH (k : ℕ) : ℕ[X] :=
  (1 + X) ^ (k + 5) + X * ((1 + X + X ^ 2) ^ 2 * (1 + X) ^ k)

lemma famH_eq (k i : ℕ) : famH k i = (polyH k).coeff i := by
  cases i with
  | zero => simp [famH, shiftedSum, famP_eq, polyH, mul_coeff_zero]
  | succ i => simp [famH, shiftedSum, famP_eq, famQ_eq, polyH, coeff_X_mul]

/-! ## The two numerical hypotheses -/

/-- `P - Q = [2]^(e-5) (3t[4] + 4t²[2] + t³[3])`. -/
lemma P_sub_Q (k : ℕ) : ((1 + X : ℕ[X]) ^ (k + 5)) =
    (1 + X + X ^ 2) ^ 2 * (1 + X) ^ k +
      (3 * X * qint 4 * (1 + X) ^ k + 4 * X ^ 2 * qint 2 * (1 + X) ^ k
        + X ^ 3 * qint 3 * (1 + X) ^ k) := by
  simp only [qint, sum_range_succ, sum_range_zero]
  ring

/-- `f` is symmetric about `c/2`, vanishes beyond `c`, and increases up to the middle. -/
structure SymUni (f : ℕ[X]) (c : ℕ) : Prop where
  symm : ∀ i ≤ c, f.coeff i = f.coeff (c - i)
  zero : ∀ i, c < i → f.coeff i = 0
  mono : ∀ i, 2 * i + 1 ≤ c → f.coeff i ≤ f.coeff (i + 1)

lemma coeff_mul_one_add_X_succ (f : ℕ[X]) (i : ℕ) :
    (f * (1 + X)).coeff (i + 1) = f.coeff (i + 1) + f.coeff i := by
  rw [mul_add, mul_one, coeff_add, coeff_mul_X]

lemma coeff_mul_one_add_X_zero (f : ℕ[X]) : (f * (1 + X)).coeff 0 = f.coeff 0 := by
  simp [mul_coeff_zero]

lemma SymUni.mul_one_add_X {f : ℕ[X]} {c : ℕ} (h : SymUni f c) : SymUni (f * (1 + X)) (c + 1) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · have key : ∀ j, j ≤ c →
        (f * (1 + X)).coeff (j + 1) = (f * (1 + X)).coeff (c + 1 - (j + 1)) := by
      intro j hj
      rcases hj.lt_or_eq with hj | rfl
      · obtain ⟨d, hd⟩ : ∃ d, c + 1 - (j + 1) = d + 1 := ⟨c - j - 1, by omega⟩
        rw [hd, coeff_mul_one_add_X_succ, coeff_mul_one_add_X_succ, h.symm j hj.le,
          h.symm (j + 1) (by omega), show c - j = d + 1 by omega, show c - (j + 1) = d by omega,
          add_comm]
      · rw [Nat.sub_self, coeff_mul_one_add_X_succ, coeff_mul_one_add_X_zero,
          h.zero _ (Nat.lt_succ_self _), zero_add, h.symm j le_rfl, Nat.sub_self]
    cases i with
    | zero =>
      have := key c le_rfl
      rw [Nat.sub_self] at this
      rw [Nat.sub_zero, this]
    | succ j => exact key j (by omega)
  · cases i with
    | zero => omega
    | succ i => rw [coeff_mul_one_add_X_succ, h.zero _ (by omega), h.zero _ (by omega)]
  · cases i with
    | zero => rw [coeff_mul_one_add_X_zero, coeff_mul_one_add_X_succ]; exact Nat.le_add_left _ _
    | succ i =>
      rw [coeff_mul_one_add_X_succ, coeff_mul_one_add_X_succ]
      rcases (show 2 * (i + 1) + 1 ≤ c ∨ c = 2 * (i + 1) by omega) with hc | hc
      · have h1 := h.mono (i + 1) hc
        have h2 := h.mono i (by omega)
        omega
      · have hs := h.symm (i + 2) (by omega)
        rw [show c - (i + 2) = i by omega] at hs
        rw [show i + 1 + 1 = i + 2 from rfl]
        omega

lemma SymUni.mul_pow {f : ℕ[X]} {c : ℕ} (h : SymUni f c) (k : ℕ) :
    SymUni (f * (1 + X) ^ k) (c + k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [pow_succ, ← mul_assoc]; exact ih.mul_one_add_X

lemma coeff_base (i : ℕ) :
    (3 * X * qint 4 : ℕ[X]).coeff i = (if 1 ≤ i ∧ i ≤ 4 then 3 else 0) ∧
    (4 * X ^ 2 * qint 2 : ℕ[X]).coeff i = (if 2 ≤ i ∧ i ≤ 3 then 4 else 0) ∧
    (X ^ 3 * qint 3 : ℕ[X]).coeff i = (if 3 ≤ i ∧ i ≤ 5 then 1 else 0) := by
  have h1 : (3 * X * qint 4 : ℕ[X]) = C 3 * X ^ 1 + C 3 * X ^ 2 + C 3 * X ^ 3 + C 3 * X ^ 4 := by
    simp only [qint, sum_range_succ, sum_range_zero, map_ofNat]; ring
  have h2 : (4 * X ^ 2 * qint 2 : ℕ[X]) = C 4 * X ^ 2 + C 4 * X ^ 3 := by
    simp only [qint, sum_range_succ, sum_range_zero, map_ofNat]; ring
  have h3 : (X ^ 3 * qint 3 : ℕ[X]) = X ^ 3 + X ^ 4 + X ^ 5 := by
    simp only [qint, sum_range_succ, sum_range_zero]; ring
  rw [h1, h2, h3]
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow]
  refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> omega

lemma symUni_base :
    SymUni (3 * X * qint 4) 5 ∧ SymUni (4 * X ^ 2 * qint 2) 5 ∧ SymUni (X ^ 3 * qint 3) 8 := by
  refine ⟨⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩,
    ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩⟩
  all_goals simp only [(coeff_base _).1, (coeff_base _).2.1, (coeff_base _).2.2]
  all_goals split_ifs <;> omega

/-- The family satisfies both hypotheses of Conjecture 3.1 in socle degree `k + 5`. -/
lemma family_dominated (k : ℕ) : Dominated (k + 5) (famP k) (famQ k) := by
  set D : ℕ[X] := 3 * X * qint 4 * (1 + X) ^ k + 4 * X ^ 2 * qint 2 * (1 + X) ^ k
    + X ^ 3 * qint 3 * (1 + X) ^ k with hD
  have hsum : ∀ i, famP k i = famQ k i + D.coeff i := by
    intro i
    rw [famP_eq, famQ_eq, P_sub_Q, coeff_add]
  have hmono : ∀ i, i + 1 ≤ (k + 5 + 1) / 2 → D.coeff i ≤ D.coeff (i + 1) := by
    intro i hi
    have h1 := (symUni_base.1.mul_pow k).mono i (by omega)
    have h2 := (symUni_base.2.1.mul_pow k).mono i (by omega)
    have h3 := (symUni_base.2.2.mul_pow k).mono i (by omega)
    simp only [hD, coeff_add]
    omega
  refine ⟨fun i hi => ?_, fun i _ => by rw [hsum i]; omega⟩
  cases i with
  | zero => simp only [firstDiff, hsum 0]; omega
  | succ i =>
    have := hmono i hi
    simp only [firstDiff, hsum i, hsum (i + 1)]
    omega

lemma coeff_one_add_X_pow' (n i : ℕ) : ((1 + X : ℕ[X]) ^ n).coeff i = n.choose i := by
  rw [coeff_one_add_X_pow]; simp

lemma coeff_Q_zero (f : ℕ[X]) (k : ℕ) (h0 : f.coeff 0 = 1) : (f * (1 + X) ^ k).coeff 0 = 1 := by
  rw [mul_coeff_zero, h0, coeff_one_add_X_pow']; simp

/-- The top and next coefficients of `Q`, of socle degree `k + 4`. -/
lemma famQ_top (k : ℕ) : famQ k (k + 4) = 1 ∧ famQ k (k + 3) = k + 2 ∧
    ∀ i, k + 4 < i → famQ k i = 0 := by
  have base : ∀ k, famQ (k + 1) = fun i => ((1 + X + X ^ 2 : ℕ[X]) ^ 2 * (1 + X) ^ k
      * (1 + X)).coeff i := by
    intro k; funext i; rw [famQ_eq, pow_succ (1 + X : ℕ[X]) k, mul_assoc]
  induction k with
  | zero =>
    have hq : ((1 + X + X ^ 2 : ℕ[X]) ^ 2 * (1 + X) ^ 0)
        = 1 + C 2 * X ^ 1 + C 3 * X ^ 2 + C 2 * X ^ 3 + X ^ 4 := by
      simp only [map_ofNat]; ring
    refine ⟨?_, ?_, fun i hi => ?_⟩ <;>
      rw [famQ_eq, hq] <;> simp only [coeff_add, coeff_C_mul_X_pow, coeff_X_pow, coeff_one]
    · simp
    · simp
    · split_ifs <;> omega
  | succ k ih =>
    obtain ⟨h4, h3, h0⟩ := ih
    have e : ∀ i, famQ (k + 1) (i + 1) = famQ k (i + 1) + famQ k i := by
      intro i
      rw [base k]
      simp only [coeff_mul_one_add_X_succ, ← famQ_eq]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · rw [e, h0 _ (by omega), h4]
    · rw [e, h4, h3]; omega
    · cases i with
      | zero => omega
      | succ i => rw [e, h0 _ (by omega), h0 _ (by omega)]

lemma famP_socle (k : ℕ) : HasSocleDegree (famP k) (k + 5) := by
  refine ⟨?_, fun i hi => ?_⟩
  · simp [famP_eq, coeff_one_add_X_pow']
  · rw [famP_eq, coeff_one_add_X_pow', Nat.choose_eq_zero_of_lt hi]

lemma famQ_socle (k : ℕ) : HasSocleDegree (famQ k) (k + 5 - 1) :=
  ⟨by rw [show k + 5 - 1 = k + 4 from rfl, (famQ_top k).1]; exact one_ne_zero,
    fun i hi => (famQ_top k).2.2 i (by omega)⟩

lemma famP_pure (k : ℕ) : IsPureOSequence (famP k) := ⟨_, _, pure_Iic _, fun _ => rfl⟩

lemma famQ_pure (k : ℕ) : IsPureOSequence (famQ k) := ⟨_, _, pure_Iic _, fun _ => rfl⟩

/-! ## The sum is not pure -/

/-- The variables occurring in a monomial. -/
def supp (u : Mono n) : Finset (Fin n) := {i | u i ≠ 0}

@[simp] lemma mem_supp {u : Mono n} {i : Fin n} : i ∈ supp u ↔ u i ≠ 0 := by simp [supp]

/-- Support size plus excess is the degree. -/
lemma card_supp_add_excess (u : Mono n) : #(supp u) + ∑ i ∈ supp u, (u i - 1) = deg u := by
  have h : deg u = ∑ i ∈ supp u, u i := by
    rw [deg, supp, sum_filter_ne_zero]
  rw [h, card_eq_sum_ones, ← sum_add_distrib]
  exact sum_congr rfl fun i hi => by have := mem_supp.1 hi; omega

lemma card_Iic_supp (u : Mono n) : #(Iic u) = ∏ i ∈ supp u, (u i + 1) := by
  rw [card_Iic_mono]
  refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
  simp only [mem_supp, not_not] at hi
  omega

lemma two_pow_le_card_Iic (u : Mono n) : 2 ^ #(supp u) ≤ #(Iic u) := by
  rw [card_Iic_supp, ← prod_const]
  exact prod_le_prod fun i hi => by have := mem_supp.1 hi; omega

lemma step_bound : ∀ a, 1 ≤ a → (a + 1) * 2 ^ (a - 1) ≤ 2 * 3 ^ (a - 1) := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ] at ih ⊢
    nlinarith [Nat.zero_le (b * 2 ^ b), Nat.zero_le (2 ^ b)]

/-- A monomial with support size `s` and excess `d` has at most `2^s (3/2)^d` divisors. -/
lemma card_Iic_le (u : Mono n) :
    #(Iic u) * 2 ^ (∑ i ∈ supp u, (u i - 1)) ≤ 2 ^ #(supp u) * 3 ^ (∑ i ∈ supp u, (u i - 1)) := by
  rw [card_Iic_supp, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_const,
    ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_le_prod fun i hi => step_bound _ (Nat.one_le_iff_ne_zero.2 (mem_supp.1 hi))

/-- The immediate divisors of `U`. -/
lemma card_divisors_pred (U : Mono n) {e : ℕ} (hU : deg U = e) (he : 1 ≤ e) :
    #{w ∈ Iic U | deg w = e - 1} = #(supp U) := by
  have hsub : ∀ i ∈ supp U, (Pi.single i 1 : Mono n) ≤ U := by
    intro i hi j
    rcases eq_or_ne j i with rfl | h
    · rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 (mem_supp.1 hi)
    · simp [h]
  have hdeg : ∀ i ∈ supp U, deg (U - Pi.single i 1 : Mono n) = e - 1 := by
    intro i hi
    have h1 : deg (U - Pi.single i 1 : Mono n) + deg (Pi.single i 1 : Mono n) = deg U := by
      simp only [deg]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hsub i hi j)
    rw [deg_single] at h1
    omega
  have himg : {w ∈ Iic U | deg w = e - 1} = (supp U).image fun i => U - Pi.single i 1 := by
    ext w
    simp only [mem_filter, mem_Iic, mem_image]
    constructor
    · rintro ⟨hw, hd⟩
      obtain ⟨i, hi⟩ : ∃ i, w i < U i := by
        by_contra h
        push Not at h
        have := deg_mono (show U ≤ w from h)
        omega
      have hiU : i ∈ supp U := by rw [mem_supp]; omega
      refine ⟨i, hiU, (eq_of_le_of_deg (fun j => ?_) (by rw [hdeg i hiU, hd])).symm⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [Pi.sub_apply, Pi.single_eq_same]; omega
      · simpa [h] using hw j
    · rintro ⟨i, hi, rfl⟩
      exact ⟨fun j => Nat.sub_le _ _, hdeg i hi⟩
  rw [himg, card_image_of_injOn]
  intro i hi j _ h
  by_contra hne
  have h1 := congrFun h i
  have h2 := mem_supp.1 (mem_coe.1 hi)
  simp [hne] at h1
  omega

lemma supp_inf (U V : Mono n) : supp (U ⊓ V) = supp U ∩ supp V := by
  ext i; simp only [mem_supp, mem_inter, Pi.inf_apply]; omega

lemma Iic_inter (U V : Mono n) : Iic U ∩ Iic V = Iic (U ⊓ V) := by
  ext w; simp [le_inf_iff]

/-- The arithmetic obstruction once the excess of `U` is at most that of `V`. -/
lemma excess_impossible (k : ℕ) (U V : Mono n) (hU : deg U = k + 5) (hV : deg V = k + 5)
    (hsum : #(supp U) + #(supp V) = 2 * k + 7) (hC : #(supp (U ⊓ V)) = k + 1)
    (hle : #(supp V) ≤ #(supp U))
    (htot : #(Iic U) + #(Iic V) = 41 * 2 ^ k + #(Iic (U ⊓ V))) : False := by
  have eU := card_supp_add_excess U
  have eV := card_supp_add_excess V
  have hC2 := two_pow_le_card_Iic (U ⊓ V)
  rw [hC, pow_succ] at hC2
  have hk : 0 < 2 ^ k := by positivity
  have bU := card_Iic_le U
  have bV := card_Iic_le V
  rcases (show ∑ i ∈ supp U, (U i - 1) = 0 ∨ ∑ i ∈ supp U, (U i - 1) = 1 by omega) with h0 | h1
  · have hsU : #(supp U) = k + 5 := by omega
    have hsV : #(supp V) = k + 2 := by omega
    have hsq : ∀ i, U i ≤ 1 := by
      intro i
      by_cases hi : i ∈ supp U
      · have := (sum_eq_zero_iff.1 h0) i hi; omega
      · rw [mem_supp, not_not] at hi; omega
    have cU : #(Iic U) = 2 ^ (k + 5) := by
      refine le_antisymm ?_ (hsU ▸ two_pow_le_card_Iic U)
      simpa [h0, hsU] using bU
    have cC : #(Iic (U ⊓ V)) = 2 ^ (k + 1) := by
      rw [card_Iic_supp, ← hC, ← prod_const]
      refine prod_congr rfl fun i hi => ?_
      have h1 : (U ⊓ V) i ≤ U i := inf_le_left (a := U) (b := V) i
      have h2 := hsq i
      have h3 := mem_supp.1 hi
      omega
    have cV : #(Iic V) = 11 * 2 ^ k := by
      rw [cU, cC, pow_add, pow_add] at htot
      omega
    have h11 : Nat.Prime 11 := by norm_num
    have hdvd : 11 ∣ ∏ i ∈ supp V, (V i + 1) := by
      rw [← card_Iic_supp, cV]; exact dvd_mul_right _ _
    obtain ⟨i, hi, hd⟩ := (Prime.dvd_finsetProd_iff h11.prime _).1 hdvd
    have h1 : V i - 1 ≤ ∑ j ∈ supp V, (V j - 1) :=
      single_le_sum (f := fun j => V j - 1) (fun _ _ => Nat.zero_le _) hi
    have h2 := Nat.le_of_dvd (Nat.succ_pos _) hd
    omega
  · have hsU : #(supp U) = k + 4 := by omega
    have hsV : #(supp V) = k + 3 := by omega
    have dV : ∑ i ∈ supp V, (V i - 1) = 2 := by omega
    rw [h1, hsU, pow_add] at bU
    rw [dV, hsV, pow_add] at bV
    omega

/-- The arithmetic obstruction: no two degree-`k+5` monomials give the counts of the sum. -/
lemma two_monomials_impossible (k : ℕ) (U V : Mono n) (hU : deg U = k + 5) (hV : deg V = k + 5)
    (hUV : U ≠ V) (h1 : #(supp U ∪ supp V) = k + 6)
    (hpred : #{w ∈ Iic U ∪ Iic V | deg w = k + 4} = 2 * k + 7)
    (htot : #(Iic U ∪ Iic V) = 41 * 2 ^ k) : False := by
  have hunion := card_union_add_card_inter (supp U) (supp V)
  rw [h1, ← supp_inf] at hunion
  have htot' := card_union_add_card_inter (Iic U) (Iic V)
  rw [htot, Iic_inter] at htot'
  have hp := card_union_add_card_inter {w ∈ Iic U | deg w = k + 4} {w ∈ Iic V | deg w = k + 4}
  rw [← filter_union, ← filter_inter_distrib, Iic_inter, hpred,
    show k + 4 = k + 5 - 1 from rfl, card_divisors_pred U hU (by omega),
    card_divisors_pred V hV (by omega)] at hp
  rcases {w ∈ Iic (U ⊓ V) | deg w = k + 5 - 1}.eq_empty_or_nonempty with h | ⟨w, hw⟩
  · rw [h, card_empty] at hp
    have hC : #(supp (U ⊓ V)) = k + 1 := by omega
    rcases le_total (#(supp V)) (#(supp U)) with hle | hle
    · exact excess_impossible k U V hU hV (by omega) hC hle htot'.symm
    · exact excess_impossible k V U hV hU (by omega) (by rwa [inf_comm]) hle
        (by rw [inf_comm, add_comm]; exact htot'.symm)
  · rw [mem_filter, mem_Iic] at hw
    have hlow : k + 4 ≤ deg (U ⊓ V) := by
      have := deg_mono hw.1
      omega
    have hCU : U ⊓ V ≤ U := inf_le_left
    have hCV : U ⊓ V ≤ V := inf_le_right
    have hC : deg (U ⊓ V) = k + 4 := by
      have h5 := deg_mono hCU
      rcases (show deg (U ⊓ V) = k + 4 ∨ deg (U ⊓ V) = k + 5 by omega) with h | h
      · exact h
      · exact absurd ((eq_of_le_of_deg hCU (by omega)).symm.trans
          (eq_of_le_of_deg hCV (by omega))) hUV
    have hone : #{w ∈ Iic (U ⊓ V) | deg w = k + 5 - 1} ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      rw [mem_filter, mem_Iic] at ha hb
      rw [eq_of_le_of_deg ha.1 (by omega), eq_of_le_of_deg hb.1 (by omega)]
    have hstep : ∀ W : Mono n, deg W = k + 5 → U ⊓ V ≤ W → #(supp W) ≤ #(supp (U ⊓ V)) + 1 := by
      intro W hW hle
      have hd : deg (W - (U ⊓ V)) + deg (U ⊓ V) = deg W := by
        simp only [deg]
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => Nat.sub_add_cancel (hle j)
      have hs : #(supp (W - (U ⊓ V))) ≤ 1 := by
        have := card_supp_add_excess (W - (U ⊓ V))
        omega
      refine (card_le_card (fun i hi => ?_)).trans
        ((card_union_le (supp (U ⊓ V)) (supp (W - (U ⊓ V)))).trans (by omega))
      have h1 := mem_supp.1 hi
      rw [mem_union, mem_supp, mem_supp, Pi.sub_apply]
      omega
    have a := hstep U hU hCU
    have b := hstep V hV hCV
    omega

/-- No pure order ideal has h-vector `H`. -/
theorem shiftedSum_family_not_pure (k : ℕ) : ¬ IsPureOSequence (famH k) := by
  rintro ⟨n, S, hS, hcount⟩
  have hPtop : famP k (k + 5) = 1 := by simp [famP_eq, coeff_one_add_X_pow']
  have htopH : famH k (k + 5) = 2 := by
    show famP k (k + 5) + famQ k (k + 4) = 2
    rw [hPtop, (famQ_top k).1]
  have hzero : ∀ i, k + 5 < i → famH k i = 0 := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    show famP k (j + 1) + famQ k j = 0
    rw [(famP_socle k).2 _ hi, (famQ_top k).2.2 j (by omega)]
  obtain ⟨hle, hup⟩ := pure_socle hS (e := k + 5) (by rw [hcount, htopH]; omega)
    (fun i hi => by rw [hcount, hzero i hi])
  have htwo : #{u ∈ S | deg u = k + 5} = 2 := by
    rw [← count, hcount, htopH]
  obtain ⟨U, V, hUV, hpair⟩ := card_eq_two.1 htwo
  have hU : U ∈ S ∧ deg U = k + 5 := by
    have : U ∈ ({U, V} : Finset (Mono n)) := by simp
    rwa [← hpair, mem_filter] at this
  have hV : V ∈ S ∧ deg V = k + 5 := by
    have : V ∈ ({U, V} : Finset (Mono n)) := by simp
    rwa [← hpair, mem_filter] at this
  have hSeq : S = Iic U ∪ Iic V := by
    ext w
    rw [mem_union, mem_Iic, mem_Iic]
    constructor
    · intro hw
      obtain ⟨M, hM, hwM, hMd⟩ := hup w hw
      have : M ∈ ({U, V} : Finset (Mono n)) := by rw [← hpair, mem_filter]; exact ⟨hM, hMd⟩
      rw [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact Or.inl hwM
      · exact Or.inr hwM
    · rintro (h | h)
      · exact hS.1.2 h hU.1
      · exact hS.1.2 h hV.1
  refine two_monomials_impossible k U V hU.2 hV.2 hUV ?_ ?_ ?_
  · have h1 : count S 1 = k + 6 := by
      rw [hcount]
      show famP k 1 + famQ k 0 = k + 6
      rw [famP_eq, famQ_eq, coeff_one_add_X_pow', Nat.choose_one_right,
        coeff_Q_zero _ _ (by simp [mul_coeff_zero, pow_two])]
    rw [← h1, count_one]
    congr 1
    ext p
    have hs : ∀ M : Mono n, (Pi.single p 1 : Mono n) ≤ M ↔ M p ≠ 0 := by
      intro M
      constructor
      · intro h; have := h p; rw [Pi.single_eq_same] at this; exact Nat.one_le_iff_ne_zero.1 this
      · intro h j
        rcases eq_or_ne j p with rfl | hj
        · rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 h
        · simp [hj]
    simp [hSeq, hs]
  · have h2 : count S (k + 4) = 2 * k + 7 := by
      rw [hcount]
      show famP k (k + 4) + famQ k (k + 3) = 2 * k + 7
      rw [famP_eq, coeff_one_add_X_pow', (famQ_top k).2.1,
        Nat.choose_succ_self_right]
      omega
    rw [← hSeq]; exact h2
  · rw [← hSeq, ← eval_gen]
    have hg : gen S = polyH k := by
      ext i; rw [coeff_gen, hcount, famH_eq]
    rw [hg, polyH]
    simp [eval_add, eval_mul, eval_pow]
    ring

/-- The counterexample in socle degree `k + 5`. -/
theorem counterexample (k : ℕ) :
    IsPureOSequence (famP k) ∧ HasSocleDegree (famP k) (k + 5) ∧
    IsPureOSequence (famQ k) ∧ HasSocleDegree (famQ k) (k + 5 - 1) ∧
    Dominated (k + 5) (famP k) (famQ k) ∧ ¬ IsPureOSequence (shiftedSum (famP k) (famQ k)) :=
  ⟨famP_pure k, famP_socle k, famQ_pure k, famQ_socle k, family_dominated k,
    shiftedSum_family_not_pure k⟩

/-- Conjecture 3.1 fails in every socle degree at least five. -/
theorem conjecture31_false (e : ℕ) (he : 5 ≤ e) : ¬ Conjecture31 e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 5 := ⟨e - 5, by omega⟩
  intro h
  obtain ⟨hP, sP, hQ, sQ, hd, hn⟩ := counterexample k
  exact hn (h _ _ hP sP hQ sQ hd)

/-- The same failure with a second input consisting of the divisors of one monomial. -/
theorem principal31_false (e : ℕ) (he : 5 ≤ e) : ¬ Principal31 e := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 5 := ⟨e - 5, by omega⟩
  intro h
  exact shiftedSum_family_not_pure k
    (h _ (famP_pure k) (famP_socle k) _ (uQ k) (by rw [deg_uQ]; rfl) (family_dominated k))

/-- The degree-five example `(1,5,10,10,5,1) + (0,1,2,3,2,1) = (1,6,12,13,7,2)`. -/
theorem example_five :
    (List.range 7).map (famP 0) = [1, 5, 10, 10, 5, 1, 0] ∧
    (List.range 6).map (famQ 0) = [1, 2, 3, 2, 1, 0] ∧
    (List.range 7).map (famH 0) = [1, 6, 12, 13, 7, 2, 0] := by
  have hP : famP 0 = fun i => #{u ∈ Iic (uP 5) | deg u = i} := rfl
  have hQ : famQ 0 = fun i => #{u ∈ Iic (uQ 0) | deg u = i} := rfl
  unfold famH
  rw [hP, hQ]
  decide

/-! ## Degree four with one maximal cubic -/

/-- Every monomial of `S` divides one of degree `d` belonging to `S`. -/
def Tops (S : Finset (Mono n)) (d : ℕ) : Prop := ∀ u ∈ S, ∃ M ∈ S, u ≤ M ∧ deg M = d

lemma deg_cons (a : ℕ) (u : Mono n) : deg (Fin.cons a u : Mono (n + 1)) = a + deg u := by
  simp [deg, Fin.sum_univ_succ]

/-- The monomials `z^j u` with `j ∈ J` and `u ∈ T`, where `z` is a new first variable. -/
def lift (T : Finset (Mono n)) (J : Finset ℕ) : Finset (Mono (n + 1)) :=
  (J ×ˢ T).image fun p => Fin.cons p.1 p.2

lemma mem_lift {T : Finset (Mono n)} {J : Finset ℕ} {w : Mono (n + 1)} :
    w ∈ lift T J ↔ w 0 ∈ J ∧ Fin.tail w ∈ T := by
  simp only [lift, mem_image, mem_product, Prod.exists]
  constructor
  · rintro ⟨a, u, ⟨ha, hu⟩, rfl⟩
    simpa using ⟨ha, hu⟩
  · rintro ⟨h0, ht⟩
    exact ⟨_, _, ⟨h0, ht⟩, Fin.cons_self_tail w⟩

lemma gen_lift (T : Finset (Mono n)) (J : Finset ℕ) :
    gen (lift T J) = (∑ j ∈ J, X ^ j) * gen T := by
  rw [gen, lift, sum_image (fun a _ b _ h => by
    obtain ⟨h1, h2⟩ := Fin.cons_inj.1 h; exact Prod.ext h1 h2), sum_mul, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [gen, mul_sum]
  exact sum_congr rfl fun u _ => by rw [deg_cons, pow_add]

lemma tail_le {u w : Mono (n + 1)} (h : u ≤ w) : Fin.tail u ≤ Fin.tail w := fun i => h i.succ

/-- Adjoin the divisors of `v z^(b+1)` for a monomial `v` of `S` and a new variable `z`. -/
lemma glue {S : Finset (Mono n)} (hS : IsOrderIdeal S) {d : ℕ} (ht : Tops S d) {v : Mono n}
    (hv : v ∈ S) (b : ℕ) (hd : deg v + b + 1 = d) :
    ∃ Y : Finset (Mono (n + 1)), IsOrderIdeal Y ∧ Tops Y d ∧
      gen Y = gen S + X * qint (b + 1) * gen (Iic v) := by
  set Y := lift S {0} ∪ lift (Iic v) (Ico 1 (b + 2)) with hY
  have mem : ∀ w, w ∈ Y ↔ (w 0 = 0 ∧ Fin.tail w ∈ S) ∨
      ((1 ≤ w 0 ∧ w 0 < b + 2) ∧ Fin.tail w ≤ v) := by
    intro w; rw [hY, mem_union, mem_lift, mem_lift, mem_singleton, mem_Ico, mem_Iic]
  have hdisj : Disjoint (lift S {0}) (lift (Iic v) (Ico 1 (b + 2))) := by
    rw [disjoint_left]
    intro w h1 h2
    rw [mem_lift, mem_singleton] at h1
    rw [mem_lift, mem_Ico] at h2
    omega
  refine ⟨Y, ⟨?_, ?_⟩, ?_, ?_⟩
  · refine ⟨Fin.cons 0 v, (mem _).2 (Or.inl ?_)⟩
    simpa using hv
  · intro w u huw hw
    rw [mem_coe, mem] at hw ⊢
    have h0 : u 0 ≤ w 0 := huw 0
    have ht' := tail_le huw
    rcases hw with ⟨hw0, hwS⟩ | ⟨⟨_, hw2⟩, hwv⟩
    · exact Or.inl ⟨by omega, hS.2 ht' hwS⟩
    · rcases Nat.eq_zero_or_pos (u 0) with hu | hu
      · exact Or.inl ⟨hu, hS.2 (ht'.trans hwv) hv⟩
      · exact Or.inr ⟨⟨hu, by omega⟩, ht'.trans hwv⟩
  · intro w hw
    rw [mem] at hw
    rcases hw with ⟨hw0, hwS⟩ | ⟨⟨_, hw2⟩, hwv⟩
    · obtain ⟨M, hM, hle, hMd⟩ := ht _ hwS
      refine ⟨Fin.cons 0 M, (mem _).2 (Or.inl (by simpa using hM)), ?_, ?_⟩
      · rw [Fin.le_cons]; exact ⟨hw0.le, hle⟩
      · rw [deg_cons, hMd, zero_add]
    · refine ⟨Fin.cons (b + 1) v, (mem _).2 (Or.inr ?_), ?_, ?_⟩
      · simp
      · rw [Fin.le_cons]; exact ⟨by omega, hwv⟩
      · rw [deg_cons]; omega
  · have hI : (∑ j ∈ Ico 1 (b + 2), X ^ j : ℕ[X]) = X * qint (b + 1) := by
      rw [sum_Ico_eq_sum_range, qint, mul_sum]
      exact sum_congr rfl fun j _ => by rw [pow_add, pow_one]
    rw [gen, hY, sum_union hdisj]
    change gen (lift S {0}) + gen (lift (Iic v) (Ico 1 (b + 2))) = _
    rw [gen_lift, gen_lift, sum_singleton, pow_zero, one_mul, hI]

/-- The divisors of `x⁴`, `y⁴` and `x² y z`. -/
def base4 : Finset (Mono 3) := Iic ![4, 0, 0] ∪ Iic ![0, 4, 0] ∪ Iic ![2, 1, 1]

/-- `base4` has h-vector `(1, 3, 5, 5, 3)`. -/
lemma gen_base4 : gen base4 = 1 + 3 * X + 5 * X ^ 2 + 5 * X ^ 3 + 3 * X ^ 4 := by
  have hab : (![4, 0, 0] ⊓ ![0, 4, 0] : Mono 3) = ![0, 0, 0] := by decide
  have hac : (![4, 0, 0] ⊓ ![2, 1, 1] : Mono 3) = ![2, 0, 0] := by decide
  have hbc : (![0, 4, 0] ⊓ ![2, 1, 1] : Mono 3) = ![0, 1, 0] := by decide
  have h0 : (![2, 0, 0] ⊓ ![0, 1, 0] : Mono 3) = ![0, 0, 0] := by decide
  have u : ∀ A B : Finset (Mono 3), gen (A ∪ B) + gen (A ∩ B) = gen A + gen B :=
    fun A B => sum_union_inter
  have h1 := u (Iic ![4, 0, 0] ∪ Iic ![0, 4, 0]) (Iic ![2, 1, 1])
  have h2 := u (Iic ![4, 0, 0]) (Iic ![0, 4, 0])
  have h3 := u (Iic ![2, 0, 0]) (Iic ![0, 1, 0])
  rw [union_inter_distrib_right, Iic_inter, Iic_inter, hac, hbc] at h1
  rw [Iic_inter, hab] at h2
  rw [Iic_inter, h0] at h3
  simp only [gen_Iic, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, qint, sum_range_succ,
    sum_range_zero] at h1 h2 h3
  rw [base4]
  ring_nf at h1 h2 h3 ⊢
  set A := gen (Iic ![4, 0, 0] ∪ Iic ![0, 4, 0] ∪ Iic ![2, 1, 1] : Finset (Mono 3))
  set B := gen (Iic ![4, 0, 0] ∪ Iic ![0, 4, 0] : Finset (Mono 3))
  set D := gen (Iic ![2, 0, 0] ∪ Iic ![0, 1, 0] : Finset (Mono 3))
  ext i
  have e1 := congrArg (coeff · i) h1
  have e2 := congrArg (coeff · i) h2
  have e3 := congrArg (coeff · i) h3
  simp only [coeff_add, coeff_mul_ofNat, coeff_X_pow, coeff_X, coeff_one] at e1 e2 e3 ⊢
  omega

lemma tops_base4 : IsOrderIdeal base4 ∧ Tops base4 4 := by
  have tops : ∀ c : Mono 3, deg c = 4 → c ∈ base4 → ∀ u ≤ c, ∃ M ∈ base4, u ≤ M ∧ deg M = 4 :=
    fun c hc hm u hu => ⟨c, hm, hu, hc⟩
  refine ⟨⟨⟨![4, 0, 0], by simp [base4]⟩, ?_⟩, fun u hu => ?_⟩
  · unfold base4
    push_cast
    exact ((isLowerSet_Iic _).union (isLowerSet_Iic _)).union (isLowerSet_Iic _)
  · have hu' := hu
    simp only [base4, mem_union, mem_Iic] at hu'
    rcases hu' with (h | h) | h
    · exact tops _ (by simp [deg, Fin.sum_univ_three]) (by simp [base4]) u h
    · exact tops _ (by simp [deg, Fin.sum_univ_three]) (by simp [base4]) u h
    · exact tops _ (by simp [deg, Fin.sum_univ_three]) (by simp [base4]) u h

/-- `base4` together with `t` further fourth powers, each in a new variable. -/
lemma fourth_powers (t : ℕ) : ∃ (n : ℕ) (Y : Finset (Mono n)), IsOrderIdeal Y ∧ Tops Y 4 ∧
    gen Y = gen base4 + (t : ℕ[X]) * (X * qint 4) := by
  induction t with
  | zero => exact ⟨3, base4, tops_base4.1, tops_base4.2, by simp⟩
  | succ t ih =>
    obtain ⟨n, Y, hY, ht, hg⟩ := ih
    have h0 : (0 : Mono n) ∈ Y := by
      obtain ⟨u, hu⟩ := hY.1
      exact hY.2 (show (0 : Mono n) ≤ u from fun _ => Nat.zero_le _) hu
    obtain ⟨Z, hZ, htZ, hgZ⟩ := glue hY ht h0 3 (by simp [deg])
    have h1 : gen (Iic (0 : Mono n)) = 1 := by simp [gen_Iic, qint]
    exact ⟨n + 1, Z, hZ, htZ, by rw [hgZ, hg, h1]; push_cast; ring⟩

lemma gen_Iic_supp (w : Mono n) : gen (Iic w) = ∏ i ∈ supp w, qint (w i + 1) := by
  rw [gen_Iic]
  refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
  simp only [mem_supp, not_not] at hi
  simp [hi, qint]

lemma gen_Iic_single (p : Fin n) (a : ℕ) : gen (Iic (Pi.single p a : Mono n)) = qint (a + 1) := by
  rw [gen_Iic, prod_eq_single p]
  · simp
  · intro i _ hi; simp [hi, qint]
  · simp

/-- If no product of two distinct variables lies in the ideal, its maximal monomials are fourth
powers and its h-vector is `(1, a, a, a, a)`. -/
lemma gen_no_quadric {S : Finset (Mono n)} (hS : IsOrderIdeal S) (ht : Tops S 4)
    (hq : ∀ p q : Fin n, p ≠ q → (Pi.single p 1 + Pi.single q 1 : Mono n) ∉ S) :
    gen S = 1 + (count S 1 : ℕ[X]) * (X * qint 4) := by
  set V : Finset (Fin n) := {p | (Pi.single p 1 : Mono n) ∈ S} with hV
  set f : Fin n × ℕ → Mono n := fun a => Pi.single a.1 (a.2 + 1) with hf
  have hinj : Set.InjOn f (V ×ˢ range 4) := by
    rintro ⟨p, a⟩ _ ⟨q, b⟩ _ h
    have h1 := congrFun h p
    rcases eq_or_ne p q with rfl | hpq
    · simp [hf] at h1; rw [h1]
    · simp [hf, hpq] at h1
  have h0 : (0 : Mono n) ∈ S := by
    obtain ⟨u, hu⟩ := hS.1
    exact hS.2 (show (0 : Mono n) ≤ u from fun _ => Nat.zero_le _) hu
  have h0f : (0 : Mono n) ∉ (V ×ˢ range 4).image f := by
    rw [mem_image]
    rintro ⟨⟨p, a⟩, _, h⟩
    have := congrFun h p
    simp [hf] at this
  have hSeq : S = insert 0 ((V ×ˢ range 4).image f) := by
    ext u
    rw [mem_insert, mem_image]
    constructor
    · intro hu
      rcases eq_or_ne u 0 with h | h
      · exact Or.inl h
      right
      obtain ⟨p, hp⟩ : ∃ p, u p ≠ 0 := Function.ne_iff.1 h
      obtain ⟨M, hM, huM, hMd⟩ := ht u hu
      have hMp : 1 ≤ M p := (Nat.one_le_iff_ne_zero.2 hp).trans (huM p)
      have hM0 : ∀ q, q ≠ p → M q = 0 := by
        intro q hqp
        by_contra hMq
        refine hq p q hqp.symm (hS.2 (fun i => ?_) hM)
        rcases eq_or_ne i p with rfl | hi
        · simpa [hqp.symm] using hMp
        rcases eq_or_ne i q with rfl | hi'
        · simpa [hi] using Nat.one_le_iff_ne_zero.2 hMq
        · simp [hi, hi']
      have hMs : M = Pi.single p 4 := by
        have hMs : M = Pi.single p (M p) := by
          funext i
          rcases eq_or_ne i p with rfl | hi
          · simp
          · simp [hi, hM0 i hi]
        rw [hMs, deg_single] at hMd
        rwa [hMd] at hMs
      have hus : u = Pi.single p (u p) := by
        funext i
        rcases eq_or_ne i p with rfl | hi
        · simp
        · have := huM i
          rw [hM0 i hi] at this
          simp only [Pi.single_eq_of_ne hi]; exact Nat.le_zero.1 this
      have hup4 : u p ≤ 4 := by simpa [hMs] using huM p
      have hup1 : 1 ≤ u p := Nat.one_le_iff_ne_zero.2 hp
      refine ⟨(p, u p - 1), ?_, ?_⟩
      · rw [mem_product, mem_range]
        refine ⟨?_, by omega⟩
        rw [hV, mem_filter]
        refine ⟨mem_univ _, hS.2 (fun i => ?_) hu⟩
        rcases eq_or_ne i p with rfl | hi
        · simpa using hup1
        · simp [hi]
      · simp only [hf]
        rw [Nat.sub_add_cancel hup1, ← hus]
    · rintro (rfl | ⟨⟨p, a⟩, ha, rfl⟩)
      · exact h0
      rw [mem_product, mem_range, hV, mem_filter] at ha
      obtain ⟨M, hM, hle, hMd⟩ := ht _ ha.1.2
      have hMp : 1 ≤ M p := by simpa using hle p
      have hM4 : (Pi.single p 4 : Mono n) ∈ S := by
        have hMs : M = Pi.single p (M p) := by
          funext i
          rcases eq_or_ne i p with rfl | hi
          · simp
          rw [Pi.single_eq_of_ne hi]
          by_contra hMi
          refine hq p i hi.symm (hS.2 (fun j => ?_) hM)
          rcases eq_or_ne j p with rfl | hj
          · simpa [hi.symm] using hMp
          rcases eq_or_ne j i with rfl | hj'
          · simpa [hj] using Nat.one_le_iff_ne_zero.2 hMi
          · simp [hj, hj']
        have h4 : M p = 4 := by rw [hMs, deg_single] at hMd; exact hMd
        rw [h4] at hMs
        rw [← hMs]; exact hM
      refine hS.2 (fun i => ?_) hM4
      rcases eq_or_ne i p with rfl | hi
      · simp [hf]; omega
      · simp [hf, hi]
  have hs : gen S = 1 + ∑ a ∈ V ×ˢ range 4, (X : ℕ[X]) ^ (a.2 + 1) := by
    conv_lhs => rw [hSeq]
    rw [gen, sum_insert h0f, sum_image (by rw [coe_product]; exact hinj)]
    simp only [hf, deg_single]
    simp [deg]
  rw [hs, sum_product]
  dsimp only
  rw [sum_const, nsmul_eq_mul, count_one, ← hV]
  congr 2
  rw [qint, mul_sum]
  exact sum_congr rfl fun j _ => by rw [pow_succ']

/-- A pure quartic order ideal and a cubic monomial using no more variables than it has give a
pure shifted sum. -/
lemma cubic_realisation {S : Finset (Mono n)} (hS : IsOrderIdeal S) (ht : Tops S 4)
    {m : ℕ} (w : Mono m) (hw : deg w = 3) (hc : #(supp w) ≤ count S 1) :
    ∃ (k : ℕ) (Y : Finset (Mono k)), IsOrderIdeal Y ∧ Tops Y 4 ∧
      gen Y = gen S + X * gen (Iic w) := by
  have h0 : (0 : Mono n) ∈ S := by
    obtain ⟨u, hu⟩ := hS.1
    exact hS.2 (show (0 : Mono n) ≤ u from fun _ => Nat.zero_le _) hu
  have finish : ∀ v ∈ S, ∀ b, deg v + b + 1 = 4 → gen (Iic w) = qint (b + 1) * gen (Iic v) →
      ∃ (k : ℕ) (Y : Finset (Mono k)), IsOrderIdeal Y ∧ Tops Y 4 ∧
        gen Y = gen S + X * gen (Iic w) := by
    intro v hv b hd hg
    obtain ⟨Y, hY, htY, hgY⟩ := glue hS ht hv b hd
    exact ⟨_, Y, hY, htY, by rw [hgY, hg, mul_assoc]⟩
  have hex := card_supp_add_excess w
  rw [hw] at hex
  have hpos : #(supp w) ≠ 0 := by
    intro h
    rw [card_eq_zero] at h
    rw [h] at hex
    simp at hex
  have hsum : ∑ i ∈ supp w, w i = 3 := by rw [supp, sum_filter_ne_zero]; exact hw
  have hmem : ∀ i ∈ supp w, 1 ≤ w i := fun i hi => Nat.one_le_iff_ne_zero.2 (mem_supp.1 hi)
  have hcard := count_one S
  rcases (show #(supp w) = 1 ∨ #(supp w) = 2 ∨ #(supp w) = 3 by omega) with h | h | h
  · obtain ⟨i, hi⟩ := card_eq_one.1 h
    rw [hi, sum_singleton] at hsum
    refine finish 0 h0 3 (by simp [deg]) ?_
    rw [gen_Iic_supp, hi, prod_singleton, hsum]
    simp [gen_Iic, qint]
  · obtain ⟨p, hp⟩ : ({p | (Pi.single p 1 : Mono n) ∈ S} : Finset (Fin n)).Nonempty := by
      rw [← card_pos]; omega
    rw [mem_filter] at hp
    refine finish _ hp.2 2 (by rw [deg_single]) ?_
    obtain ⟨i, j, hij, hs⟩ := card_eq_two.1 h
    have a := hmem i (by simp [hs])
    have b := hmem j (by simp [hs])
    rw [hs, sum_pair hij] at hsum
    rw [gen_Iic_supp, hs, prod_pair hij, gen_Iic_single]
    rcases (show w i = 1 ∧ w j = 2 ∨ w i = 2 ∧ w j = 1 by omega) with ⟨x, y⟩ | ⟨x, y⟩
    · rw [x, y, mul_comm]
    · rw [x, y]
  · obtain ⟨i, j, l, hij, hil, hjl, hs⟩ := card_eq_three.1 h
    have a := hmem i (by simp [hs])
    have b := hmem j (by simp [hs])
    have c := hmem l (by simp [hs])
    have hi' : i ∉ ({j, l} : Finset (Fin m)) := by simp [hij, hil]
    rw [hs, sum_insert hi', sum_pair hjl] at hsum
    have hg : gen (Iic w) = qint 2 ^ 3 := by
      rw [gen_Iic_supp, hs, prod_insert hi', prod_pair hjl, show w i = 1 by omega,
        show w j = 1 by omega, show w l = 1 by omega]
      ring
    by_cases hq : ∃ p q : Fin n, p ≠ q ∧ (Pi.single p 1 + Pi.single q 1 : Mono n) ∈ S
    · obtain ⟨p, q, hpq, hm⟩ := hq
      refine finish _ hm 1 ?_ ?_
      · have : deg (Pi.single p 1 + Pi.single q 1 : Mono n) = 2 := by
          simp [deg, sum_add_distrib]
        rw [this]
      · have hgv : gen (Iic (Pi.single p 1 + Pi.single q 1 : Mono n)) = qint 2 ^ 2 := by
          have hsv : supp (Pi.single p 1 + Pi.single q 1 : Mono n) = {p, q} := by
            ext x
            rcases eq_or_ne x p with rfl | hx
            · simp
            rcases eq_or_ne x q with rfl | hx'
            · simp
            · simp [hx, hx']
          rw [gen_Iic_supp, hsv, prod_pair hpq, sq]
          simp [hpq, hpq.symm]
        rw [hg, hgv, ← pow_succ']
    · push Not at hq
      obtain ⟨k, Y, hY, htY, hgY⟩ := fourth_powers (count S 1 - 2)
      refine ⟨k, Y, hY, htY, ?_⟩
      obtain ⟨t, ht'⟩ : ∃ t, count S 1 = t + 2 := ⟨count S 1 - 2, by omega⟩
      rw [hgY, gen_no_quadric hS ht hq, gen_base4, hg, ht', Nat.add_sub_cancel]
      simp only [qint, sum_range_succ, sum_range_zero]
      push_cast
      ring

lemma count_Iic_one (w : Mono n) : count (Iic w) 1 = #(supp w) := by
  rw [count_one]
  congr 1
  ext p
  simp only [mem_filter, mem_univ, true_and, mem_Iic, mem_supp]
  constructor
  · intro h; have := h p; rw [Pi.single_eq_same] at this; exact Nat.one_le_iff_ne_zero.1 this
  · intro h j
    rcases eq_or_ne j p with rfl | hj
    · rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 h
    · simp [hj]

/-- Socle degree four: if the second input is the divisors of one cubic, the shifted sum is pure.
Only the domination of the linear coefficients is used. -/
theorem degree_four_cubic (h : ℕ → ℕ) (hh : IsPureOSequence h) (hs : HasSocleDegree h 4)
    {m : ℕ} (w : Mono m) (hw : deg w = 3) (h1 : count (Iic w) 1 ≤ h 1) :
    IsPureOSequence (shiftedSum h (count (Iic w))) := by
  obtain ⟨n, S, hS, hc⟩ := hh
  obtain ⟨_, ht⟩ := pure_socle hS (e := 4) (by rw [hc]; exact hs.1)
    (fun i hi => by rw [hc, hs.2 i hi])
  obtain ⟨k, Y, hY, htY, hg⟩ := cubic_realisation hS.1 ht w hw (by rwa [hc, ← count_Iic_one])
  refine ⟨k, Y, pure_of hY 4 htY, fun i => ?_⟩
  rw [← coeff_gen, hg, coeff_add]
  cases i with
  | zero => simp [shiftedSum, coeff_gen, hc]
  | succ i => simp [shiftedSum, coeff_gen, hc, coeff_X_mul]

theorem principal_four : Principal31 4 := fun h hh hs _ w hw hd =>
  degree_four_cubic h hh hs w hw (hd.2 1 (by omega))

lemma socle_Iic (w : Mono n) : HasSocleDegree (count (Iic w)) (deg w) := by
  refine ⟨card_ne_zero.2 ⟨w, mem_filter.2 ⟨mem_Iic.2 le_rfl, rfl⟩⟩, fun i hi => ?_⟩
  rw [count, card_eq_zero, filter_eq_empty_iff]
  intro u hu
  have := deg_mono (mem_Iic.1 hu)
  omega

lemma principal_of_conjecture {e : ℕ} (h : Conjecture31 e) : Principal31 e :=
  fun a ha sa _ w hw hd => h a _ ha sa ⟨_, _, pure_Iic w, fun _ => rfl⟩ (hw ▸ socle_Iic w) hd

/-- Assuming Theorem 3.9 of Hà–Stokes–Zanello (Conjecture 3.1 in socle degrees at most three,
a published result not proved here), the first socle degree where the conjecture fails with a
principal second input is five. -/
theorem least_principal_failure (thm39 : ∀ e, 1 ≤ e → e ≤ 3 → Conjecture31 e) :
    IsLeast {e | 1 ≤ e ∧ ¬ Principal31 e} 5 := by
  refine ⟨⟨by omega, principal31_false 5 le_rfl⟩, fun e ⟨he, hn⟩ => ?_⟩
  by_contra h
  rcases (show e ≤ 3 ∨ e = 4 by omega) with h3 | rfl
  · exact hn (principal_of_conjecture (thm39 e he h3))
  · exact hn principal_four

/-! ## Differentiability of the family -/

/-- The first difference as a natural number (exact where the sequence does not decrease). -/
def diffNat (h : ℕ → ℕ) (i : ℕ) : ℕ := (firstDiff h i).toNat

lemma diffNat_zero (h : ℕ → ℕ) : diffNat h 0 = h 0 := by simp [diffNat, firstDiff]

lemma diffNat_succ (h : ℕ → ℕ) (i : ℕ) : diffNat h (i + 1) = h (i + 1) - h i := by
  simp only [diffNat, firstDiff]; omega

/-- `h` increases weakly up to `m`, decreases weakly after it, and its first differences up to `m`
are the h-vector of an order ideal. -/
def Good (h : ℕ → ℕ) (m : ℕ) : Prop :=
  (∀ i < m, h i ≤ h (i + 1)) ∧ (∀ i, m ≤ i → h (i + 1) ≤ h i) ∧
    IsOSequence fun i => if i ≤ m then diffNat h i else 0

lemma truncate {S : Finset (Mono n)} (hS : IsOrderIdeal S) (m : ℕ) :
    IsOrderIdeal {u ∈ S | deg u ≤ m} ∧
      ∀ i, count {u ∈ S | deg u ≤ m} i = if i ≤ m then count S i else 0 := by
  refine ⟨⟨?_, ?_⟩, fun i => ?_⟩
  · obtain ⟨u, hu⟩ := hS.1
    refine ⟨0, mem_filter.2 ⟨hS.2 (show (0 : Mono n) ≤ u from fun _ => Nat.zero_le _) hu, ?_⟩⟩
    simp [deg]
  · intro a b hab ha
    rw [mem_coe, mem_filter] at ha ⊢
    exact ⟨hS.2 hab ha.1, (deg_mono hab).trans ha.2⟩
  · unfold count
    rw [filter_filter]
    split_ifs with h
    · exact congrArg card (filter_congr fun u _ => by omega)
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro u _
      omega

/-- Add `t` monomials of degree `m + 1` from `T` to the monomials of `T` of degree at most `m`. -/
lemma add_layer {T : Finset (Mono n)} (hT : IsOrderIdeal T) (m t : ℕ) (ht : t ≤ count T (m + 1)) :
    ∃ Y : Finset (Mono n), IsOrderIdeal Y ∧
      ∀ i, count Y i = if i ≤ m then count T i else if i = m + 1 then t else 0 := by
  obtain ⟨L, hL, hcard⟩ := exists_subset_card_eq ht
  have hLd : ∀ u ∈ L, u ∈ T ∧ deg u = m + 1 := fun u hu => mem_filter.1 (hL hu)
  obtain ⟨hA, hcA⟩ := truncate hT m
  refine ⟨{u ∈ T | deg u ≤ m} ∪ L, ⟨hA.1.mono subset_union_left, ?_⟩, fun i => ?_⟩
  · intro a b hab ha
    rw [mem_coe, mem_union] at ha ⊢
    rcases ha with ha | ha
    · exact Or.inl (hA.2 hab ha)
    · rcases eq_or_ne b a with rfl | hne
      · exact Or.inr ha
      refine Or.inl (mem_filter.2 ⟨hT.2 hab (hLd a ha).1, ?_⟩)
      have h1 := deg_mono hab
      have h2 := (hLd a ha).2
      by_contra h
      exact hne (eq_of_le_of_deg hab (by omega))
  · rw [count, filter_union]
    split_ifs with h h'
    · have : {u ∈ L | deg u = i} = ∅ := by
        rw [filter_eq_empty_iff]
        intro u hu
        have := (hLd u hu).2
        omega
      rw [this, union_empty, ← count, hcA, ite_eq_left h]
    · have h1 : {u ∈ {u ∈ T | deg u ≤ m} | deg u = i} = ∅ := by
        rw [← card_eq_zero, ← count, hcA, ite_eq_right h]
      have h2 : {u ∈ L | deg u = i} = L := by
        rw [filter_eq_self]
        intro u hu
        rw [(hLd u hu).2, h']
      rw [h1, h2, empty_union, hcard]
    · have h1 : {u ∈ {u ∈ T | deg u ≤ m} | deg u = i} = ∅ := by
        rw [← card_eq_zero, ← count, hcA, ite_eq_right h]
      have h2 : {u ∈ L | deg u = i} = ∅ := by
        rw [filter_eq_empty_iff]
        intro u hu
        rw [(hLd u hu).2]
        omega
      rw [h1, h2, empty_union, card_empty]

/-- The property `Good` is preserved by multiplication of the h-polynomial by `1 + t`. -/
lemma Good.step {h g : ℕ → ℕ} {m : ℕ} (hg : Good h m) (g0 : g 0 = h 0)
    (gs : ∀ i, g (i + 1) = h (i + 1) + h i) : ∃ m', Good g m' := by
  obtain ⟨up, down, n, S, hS, hc'⟩ := hg
  have hc : ∀ i, count S i = if i ≤ m then diffNat h i else 0 := hc'
  set T : Finset (Mono (n + 1)) := lift S (range 2) with hTdef
  have hT : IsOrderIdeal T := by
    refine ⟨?_, fun a b hab ha => ?_⟩
    · obtain ⟨u, hu⟩ := hS.1
      exact ⟨Fin.cons 0 u, by simpa [hTdef, mem_lift] using hu⟩
    · rw [mem_coe, hTdef, mem_lift, mem_range] at ha ⊢
      exact ⟨lt_of_le_of_lt (hab 0) ha.1, hS.2 (tail_le hab) ha.2⟩
  have hgen : gen T = gen S * (1 + X) := by
    rw [hTdef, gen_lift, sum_range_succ, sum_range_one]; ring
  have cT0 : count T 0 = count S 0 := by
    rw [← coeff_gen, hgen, coeff_mul_one_add_X_zero, coeff_gen]
  have cT : ∀ i, count T (i + 1) = count S (i + 1) + count S i := by
    intro i
    rw [← coeff_gen, hgen, coeff_mul_one_add_X_succ, coeff_gen, coeff_gen]
  have low : ∀ i ≤ m, count T i = diffNat g i := by
    intro i hi
    cases i with
    | zero => rw [cT0, hc, ite_eq_left hi, diffNat_zero, diffNat_zero, g0]
    | succ j =>
      rw [cT, hc, hc, ite_eq_left hi, ite_eq_left (show j ≤ m by omega),
        diffNat_succ, diffNat_succ, gs]
      cases j with
      | zero =>
        have := up 0 (by omega)
        rw [diffNat_zero, g0]; omega
      | succ l =>
        have := up l (by omega)
        have := up (l + 1) (by omega)
        rw [diffNat_succ, gs]; omega
  have top : count T (m + 1) = diffNat h m := by
    rw [cT, hc, hc, ite_eq_right (by omega), ite_eq_left le_rfl, zero_add]
  have gup : ∀ i < m, g i ≤ g (i + 1) := by
    intro i hi
    cases i with
    | zero => rw [g0, gs]; omega
    | succ j =>
      rw [gs, gs]
      have := up j (by omega)
      have := up (j + 1) hi
      omega
  have gdown : ∀ i, m + 1 ≤ i → g (i + 1) ≤ g i := by
    intro i hi
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [gs, gs]
    have := down j (by omega)
    have := down (j + 1) (by omega)
    omega
  by_cases hcase : g m ≤ g (m + 1)
  · have ht : diffNat g (m + 1) ≤ count T (m + 1) := by
      rw [top, diffNat_succ]
      cases m with
      | zero => rw [diffNat_zero, gs, g0]; have := down 0 le_rfl; omega
      | succ l =>
        have := down (l + 1) le_rfl
        have := up l (by omega)
        rw [diffNat_succ, gs, gs]; omega
    obtain ⟨Y, hY, cY⟩ := add_layer hT m _ ht
    refine ⟨m + 1, fun i hi => ?_, gdown, n + 1, Y, hY, fun i => ?_⟩
    · rcases (show i < m ∨ i = m by omega) with hi | rfl
      exacts [gup i hi, hcase]
    · dsimp only
      rw [cY]
      by_cases h1 : i ≤ m
      · rw [ite_eq_left h1, ite_eq_left (by omega), low i h1]
      rw [ite_eq_right h1]
      by_cases h2 : i = m + 1
      · rw [ite_eq_left h2, ite_eq_left (by omega), h2]
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  · obtain ⟨hA, cA⟩ := truncate hT m
    refine ⟨m, gup, fun i hi => ?_, n + 1, _, hA, fun i => ?_⟩
    · rcases hi.eq_or_lt with rfl | hi
      exacts [by omega, gdown i hi]
    · dsimp only
      rw [cA]
      split_ifs with h1
      exacts [low i h1, rfl]

/-- The divisors of `x₁³`, `x₁x₂`, `x₂²`, `x₃²`, `x₄²`, `x₅²`. -/
def base5 : Finset (Mono 5) :=
  Iic ![3, 0, 0, 0, 0] ∪ Iic ![1, 1, 0, 0, 0] ∪ Iic ![0, 2, 0, 0, 0] ∪ Iic ![0, 0, 2, 0, 0] ∪
    Iic ![0, 0, 0, 2, 0] ∪ Iic ![0, 0, 0, 0, 2]

lemma good_base : Good (famH 0) 3 := by
  have hH : ∀ i, famH 0 i = [1, 6, 12, 13, 7, 2].getD i 0 := by
    intro i
    have h := example_five.2.2
    rcases (show i < 7 ∨ 7 ≤ i by omega) with hi | hi
    · have h' := congrArg (fun l => l.getD i 0) h
      interval_cases i <;> simpa using h'
    · have h1 : famP 0 i = 0 := (famP_socle 0).2 i (by omega)
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have h2 : famQ 0 j = 0 := (famQ_top 0).2.2 j (by omega)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
      show famP 0 (j + 1) + famQ 0 j = 0
      omega
  have low : IsOrderIdeal base5 := by
    refine ⟨⟨![3, 0, 0, 0, 0], by simp [base5]⟩, ?_⟩
    unfold base5
    push_cast
    exact (((((isLowerSet_Iic _).union (isLowerSet_Iic _)).union (isLowerSet_Iic _)).union
      (isLowerSet_Iic _)).union (isLowerSet_Iic _)).union (isLowerSet_Iic _)
  have hdeg : ∀ u ∈ base5, deg u < 4 := by unfold deg; decide
  have hcount : ∀ i < 4, count base5 i = [1, 5, 6, 1].getD i 0 := by unfold count deg; decide
  refine ⟨fun i hi => ?_, fun i hi => ?_, 5, base5, low, fun i => ?_⟩
  · rw [hH, hH]; interval_cases i <;> decide
  · rw [hH, hH]
    rcases (show i = 3 ∨ i = 4 ∨ i = 5 ∨ 6 ≤ i by omega) with rfl | rfl | rfl | h
    · decide
    · decide
    · decide
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega), Option.getD_none]
      exact Nat.zero_le _
  · dsimp only
    split_ifs with h
    · rw [hcount i (by omega)]
      interval_cases i <;> simp [diffNat_zero, diffNat_succ, hH]
    · rw [count, card_eq_zero, filter_eq_empty_iff]
      intro u hu
      have := hdeg u hu
      omega

lemma good_family (k : ℕ) : ∃ m, Good (famH k) m := by
  induction k with
  | zero => exact ⟨3, good_base⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    have hp : polyH (k + 1) = polyH k * (1 + X) := by
      simp only [polyH]; ring
    refine hm.step ?_ fun i => ?_
    · rw [famH_eq, hp, coeff_mul_one_add_X_zero, famH_eq]
    · rw [famH_eq, hp, coeff_mul_one_add_X_succ, famH_eq, famH_eq]

/-- Each counterexample sum is unimodal. -/
theorem family_unimodal (k : ℕ) : ∃ m, (∀ i < m, famH k i ≤ famH k (i + 1)) ∧
    ∀ i, m ≤ i → famH k (i + 1) ≤ famH k i := by
  obtain ⟨m, h1, h2, _⟩ := good_family k
  exact ⟨m, h1, h2⟩

/-- Each counterexample sum is differentiable for as long as it is nondecreasing: whenever `H`
does not decrease up to degree `m`, its first difference cut off at `m` is an O-sequence. -/
theorem family_differentiable (k m : ℕ) (hm : ∀ i < m, famH k i ≤ famH k (i + 1)) :
    ∃ d : ℕ → ℕ, IsOSequence d ∧ ∀ i, (d i : ℤ) = if i ≤ m then firstDiff (famH k) i else 0 := by
  refine ⟨fun i => if i ≤ m then diffNat (famH k) i else 0, ?_, fun i => ?_⟩
  swap
  · dsimp only
    split_ifs with h
    · refine Int.toNat_of_nonneg ?_
      cases i with
      | zero => exact Int.natCast_nonneg _
      | succ j =>
        have := hm j (by omega)
        simp only [firstDiff]; omega
    · rfl
  obtain ⟨m₀, _, down, n, S, hS, hc'⟩ := good_family k
  have hc : ∀ i, count S i = if i ≤ m₀ then diffNat (famH k) i else 0 := hc'
  rcases le_or_gt m m₀ with h | h
  · obtain ⟨hA, cA⟩ := truncate hS m
    refine ⟨n, _, hA, fun i => ?_⟩
    dsimp only
    rw [cA, hc]
    split_ifs <;> first | rfl | omega
  · refine ⟨n, S, hS, fun i => ?_⟩
    dsimp only
    rw [hc]
    split_ifs with h1 h2
    · rfl
    · omega
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have a := down j (by omega)
      rw [diffNat_succ]; omega
    · rfl

/-! ## The earlier example on assumption (b) -/

/-- No two inputs dominated as above give a shifted sum beginning `1, 3, 6`. -/
theorem no_dominated_inputs_136 (h h' : ℕ → ℕ) (hh : IsOSequence h) (h'0 : h' 0 = 1)
    (dom : h' 1 ≤ h 1) : ¬ (shiftedSum h h' 1 = 3 ∧ shiftedSum h h' 2 = 6) := by
  rintro ⟨e1, e2⟩
  change h 1 + h' 0 = 3 at e1
  change h 2 + h' 1 = 6 at e2
  obtain ⟨n, S, hS, hc⟩ := hh
  have h1 : h 1 = 2 := by omega
  have key : count S 2 ≤ 3 := by
    obtain ⟨p, q, hpq, hV⟩ := card_eq_two.1 (show
      #({p | (Pi.single p 1 : Mono n) ∈ S} : Finset (Fin n)) = 2 by rw [← count_one, hc, h1])
    have sub : {u ∈ S | deg u = 2} ⊆
        (range 3).image fun a => (Pi.single p a + Pi.single q (2 - a) : Mono n) := by
      intro u hu
      rw [mem_filter] at hu
      have supp0 : ∀ i, i ≠ p → i ≠ q → u i = 0 := by
        intro i hip hiq
        by_contra hi
        have : i ∈ ({p | (Pi.single p 1 : Mono n) ∈ S} : Finset (Fin n)) := by
          rw [mem_filter]
          refine ⟨mem_univ _, hS.2 (fun j => ?_) hu.1⟩
          rcases eq_or_ne j i with rfl | hj
          · rw [Pi.single_eq_same]; exact Nat.one_le_iff_ne_zero.2 hi
          · simp [hj]
        rw [hV, mem_insert, mem_singleton] at this
        exact this.elim hip hiq
      have hsum : u p + u q = 2 := by
        rw [← hu.2, deg, ← sum_pair hpq]
        refine sum_subset (subset_univ _) fun i _ hi => ?_
        rw [mem_insert, mem_singleton, not_or] at hi
        exact supp0 i hi.1 hi.2
      rw [mem_image]
      refine ⟨u p, mem_range.2 (by omega), funext fun i => ?_⟩
      rcases eq_or_ne i p with rfl | hip
      · simp [hpq]
      rcases eq_or_ne i q with rfl | hiq
      · simp [hip]; omega
      · simp [hip, hiq, supp0 i hip hiq]
    exact (card_le_card sub).trans (card_image_le.trans_eq (card_range 3))
  rw [hc] at key
  omega

end HszShiftedSums

