import Conjectures.BbkNonnegativeNumerators.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.LinearCombination

/-!
# A checker with packed coefficients

A certificate for the pair `(a, b)` lists, for `d = 5, 7, …, 2a+1`, the coefficients of a
polynomial `v_d`. The checker computes the remaining numerator `w_3` from
`P_{a,b} = w_3 / (1 - q ^ 3) + ∑_d q ^ s v_d / (1 - q ^ d)` with one division of integers at
`q = 2 ^ K`. Coefficient bounds below `2 ^ K` turn the identity of integers into an identity of
polynomials.
-/

namespace BbkNonnegativeNumerators

open Polynomial

/-- The polynomial with a given list of natural coefficients. -/
noncomputable def polyL : List ℕ → ℤ[X]
  | [] => 0
  | c :: l => C (c : ℤ) + X * polyL l

/-- The value of a coefficient list at `B`. -/
def valL (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: l => c + B * valL B l

/-- The largest entry of a list. -/
def supL : List ℕ → ℕ
  | [] => 0
  | c :: l => max c (supL l)

theorem polyL_nonneg : ∀ (l : List ℕ) (i : ℕ), 0 ≤ (polyL l).coeff i
  | [], i => by simp [polyL]
  | c :: l, 0 => by simp [polyL]
  | c :: l, i + 1 => by simpa [polyL, coeff_C] using polyL_nonneg l i

theorem eval_polyL (B : ℕ) : ∀ l : List ℕ, (polyL l).eval (B : ℤ) = valL B l
  | [] => by simp [polyL, valL]
  | c :: l => by simp [polyL, valL, eval_polyL B l]

/-- All coefficients have absolute value at most `c`. -/
def Bdd (f : ℤ[X]) (c : ℕ) : Prop := ∀ i, |f.coeff i| ≤ c

theorem bdd_polyL : ∀ l : List ℕ, Bdd (polyL l) (supL l)
  | [], i => by simp [polyL, supL]
  | c :: l, 0 => by simp [polyL, supL]
  | c :: l, i + 1 => by
    have := bdd_polyL l i
    simp only [polyL, coeff_add, coeff_C, coeff_X_mul, supL]
    rw [ite_eq_right (Nat.succ_ne_zero i), zero_add]
    exact this.trans (Nat.cast_le.2 (le_max_right _ _))

theorem Bdd.add {f g : ℤ[X]} {c d : ℕ} (hf : Bdd f c) (hg : Bdd g d) : Bdd (f + g) (c + d) := by
  intro i
  rw [coeff_add, Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hf i) (hg i))

theorem Bdd.neg {f : ℤ[X]} {c : ℕ} (hf : Bdd f c) : Bdd (-f) c := by
  intro i
  rw [coeff_neg, abs_neg]
  exact hf i

theorem Bdd.shift {f : ℤ[X]} {c : ℕ} (hf : Bdd f c) (n : ℕ) : Bdd (X ^ n * f) c := by
  intro i
  rw [coeff_X_pow_mul']
  split_ifs
  · exact hf _
  · simp

theorem Bdd.mul_one_sub {f : ℤ[X]} {c : ℕ} (hf : Bdd f c) (n : ℕ) :
    Bdd ((1 - X ^ n) * f) (2 * c) := by
  have h := hf.add (hf.shift n).neg
  rw [two_mul]
  convert h using 1
  ring

/-- A polynomial with small coefficients and a zero at `B` vanishes. -/
theorem eq_zero_of_eval {B : ℕ} : ∀ (n : ℕ) (f : ℤ[X]), f.natDegree ≤ n → Bdd f (B - 1) →
    f.eval (B : ℤ) = 0 → f = 0 := by
  intro n
  induction n with
  | zero =>
    intro f hf _ h0
    rw [eq_C_of_natDegree_le_zero hf, eval_C] at h0
    rw [eq_C_of_natDegree_le_zero hf, h0, C_0]
  | succ n ih =>
    intro f hf hb h0
    have hdiv := divX_mul_X_add f
    have h1 : f.divX.eval (B : ℤ) * B + f.coeff 0 = 0 := by
      have := congrArg (eval (B : ℤ)) hdiv
      rw [h0] at this
      simpa using this
    have hB : (B : ℤ) ∣ f.coeff 0 := ⟨-f.divX.eval (B : ℤ), by linear_combination h1⟩
    have h2 : f.coeff 0 = 0 := by
      by_contra hne
      have h3 := Int.le_of_dvd (abs_pos.2 hne) ((dvd_abs _ _).2 hB)
      have h4 := hb 0
      have h5 := abs_pos.2 hne
      omega
    have h5 : f.divX = 0 := by
      rcases Nat.eq_zero_or_pos B with rfl | hpos
      · ext i
        have := hb (i + 1)
        rw [coeff_divX]
        simpa using this
      · refine ih _ ?_ (fun i => ?_) ?_
        · rw [natDegree_divX_eq_natDegree_tsub_one]
          omega
        · rw [coeff_divX]
          exact hb _
        · rw [h2, add_zero] at h1
          exact (mul_eq_zero.1 h1).resolve_right (by exact_mod_cast hpos.ne')
    rw [← hdiv, h5, h2]
    simp

/-- `∏ (1 - q ^ d)`. -/
noncomputable def prodP : List ℕ → ℤ[X]
  | [] => 1
  | d :: l => (1 - X ^ d) * prodP l

/-- The value of `prodP` at `B`. -/
def prodV (B : ℕ) : List ℕ → ℤ
  | [] => 1
  | d :: l => (1 - (B : ℤ) ^ d) * prodV B l

theorem eval_prodP (B : ℕ) : ∀ l, (prodP l).eval (B : ℤ) = prodV B l
  | [] => by simp [prodP, prodV]
  | d :: l => by simp [prodP, prodV, eval_prodP B l]

theorem Bdd.mul_prodP {f : ℤ[X]} {c : ℕ} (hf : Bdd f c) :
    ∀ l : List ℕ, Bdd (f * prodP l) (c * 2 ^ l.length)
  | [] => by simpa [prodP] using hf
  | d :: l => by
    have h := (hf.mul_prodP l).mul_one_sub d
    convert h using 1
    · rw [prodP]
      ring
    · rw [List.length_cons]
      ring

/-- `∑ v_d ∏_{e ≠ d} (1 - q ^ e)`. -/
noncomputable def sumP : List (ℕ × List ℕ) → ℤ[X]
  | [] => 0
  | (d, v) :: l => (1 - X ^ d) * sumP l + polyL v * prodP (l.map Prod.fst)

/-- The value of `sumP` at `B`. -/
def sumV (B : ℕ) : List (ℕ × List ℕ) → ℤ
  | [] => 0
  | (d, v) :: l => (1 - (B : ℤ) ^ d) * sumV B l + (valL B v : ℤ) * prodV B (l.map Prod.fst)

/-- A coefficient bound for `sumP`. -/
def sumB : List (ℕ × List ℕ) → ℕ
  | [] => 0
  | (_, v) :: l => 2 * sumB l + supL v * 2 ^ l.length

theorem eval_sumP (B : ℕ) : ∀ l, (sumP l).eval (B : ℤ) = sumV B l
  | [] => by simp [sumP, sumV]
  | (d, v) :: l => by simp [sumP, sumV, eval_sumP B l, eval_prodP, eval_polyL]

theorem bdd_sumP : ∀ l, Bdd (sumP l) (sumB l)
  | [] => fun i => by simp [sumP, sumB]
  | (d, v) :: l => by
    have h := ((bdd_sumP l).mul_one_sub d).add ((bdd_polyL v).mul_prodP (l.map Prod.fst))
    rwa [List.length_map] at h

/-- The first `n` digits of `Q` in base `B`. -/
def unpack (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, Q => Q % B :: unpack B n (Q / B)

theorem valL_unpack (B : ℕ) : ∀ n Q, Q < B ^ n → valL B (unpack B n Q) = Q
  | 0, Q, h => by
    rw [pow_zero, Nat.lt_one_iff] at h
    rw [h]
    rfl
  | n + 1, Q, h => by
    rw [unpack, valL, valL_unpack B n _ (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at h))]
    exact Nat.mod_add_div Q B

/-- The numerator exponents `2b+3, …, 2b+2a-1`. -/
def topExps (a b : ℕ) : List ℕ := (List.range (a - 1)).map fun j => 2 * b + 1 + 2 * (1 + j)

/-- The denominator exponents `5, …, 2a+1`. -/
def botExps (a : ℕ) : List ℕ := (List.range (a - 1)).map fun j => 2 * j + 5

/-- The number with `n` digits `2 ^ K - 2 ^ t` in base `2 ^ K`. -/
def mask (K t n : ℕ) : ℕ := (2 ^ K - 2 ^ t) * ((2 ^ (K * n) - 1) / (2 ^ K - 1))

theorem mask_succ {K t : ℕ} (hK : K ≠ 0) (n : ℕ) :
    mask K t (n + 1) = (2 ^ K - 2 ^ t) + 2 ^ K * mask K t n := by
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hK)
  rw [mask, mask, pow_mul, pow_mul, ← Nat.geomSum_eq h2, ← Nat.geomSum_eq h2,
    Finset.sum_range_succ']
  simp only [pow_succ, ← Finset.sum_mul, pow_zero]
  ring

/-- If `Q` has no common binary digit with the mask, its digits in base `2 ^ K` are less than
`2 ^ t`. -/
theorem supL_unpack_le {K t : ℕ} (hK : K ≠ 0) (htK : t ≤ K) : ∀ n Q, Q &&& mask K t n = 0 →
    supL (unpack (2 ^ K) n Q) ≤ 2 ^ t
  | 0, _, _ => Nat.zero_le _
  | n + 1, Q, h => by
    have hlt : 2 ^ K - 2 ^ t < 2 ^ K := Nat.sub_lt (by positivity) (by positivity)
    have h1 : mask K t (n + 1) % 2 ^ K = 2 ^ K - 2 ^ t := by
      rw [mask_succ hK, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    have h2 : mask K t (n + 1) / 2 ^ K = mask K t n := by
      rw [mask_succ hK, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlt, zero_add]
    have h3 := Nat.and_div_two_pow (a := Q) (b := mask K t (n + 1)) (n := K)
    have h4 := Nat.and_mod_two_pow (a := Q) (b := mask K t (n + 1)) (n := K)
    rw [h, h2, Nat.zero_div] at h3
    rw [h, h1, Nat.zero_mod] at h4
    refine max_le ?_ (supL_unpack_le hK htK n _ h3.symm)
    have h5 := Nat.and_div_two_pow (a := Q % 2 ^ K) (b := 2 ^ K - 2 ^ t) (n := t)
    have h6 : (2 ^ K - 2 ^ t) / 2 ^ t = 2 ^ (K - t) - 1 := by
      have : 2 ^ K - 2 ^ t = 2 ^ t * (2 ^ (K - t) - 1) := by
        rw [Nat.mul_sub, ← pow_add, Nat.add_sub_cancel' htK, mul_one]
      rw [this, Nat.mul_div_cancel_left _ (by positivity)]
    have h7 : Q % 2 ^ K / 2 ^ t < 2 ^ (K - t) := by
      refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add, Nat.add_sub_cancel' htK]
      exact Nat.mod_lt _ (by positivity)
    rw [← h4, h6, Nat.zero_div, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h7] at h5
    exact ((Nat.div_eq_zero_iff_lt (by positivity)).1 h5.symm).le

/-- The final comparisons, for the computed integer `Q = w_3(2 ^ K)`. -/
def finalCheck (K t n a : ℕ) (V R : ℤ) (c Q : ℕ) : Bool :=
  decide (Q < 2 ^ (K * n)) && decide (V = Q * R) && decide (Q &&& mask K t n = 0) &&
    decide (2 ^ (a - 1) + 2 ^ t * 2 ^ (a - 1) + 2 * c < 2 ^ K)

/-- The check with base `2 ^ K`, shift `s` and at most `n` coefficients of `w_3`, all of them
less than `2 ^ t`. -/
def packedCheck (K t s n a b : ℕ) (v : List (List ℕ)) : Bool :=
  let cs := (botExps a).zip v
  let V := prodV (2 ^ K) (topExps a b) -
    (1 - ((2 ^ K : ℕ) : ℤ) ^ 3) * (((2 ^ K : ℕ) : ℤ) ^ s * sumV (2 ^ K) cs)
  decide (v.length = a - 1) && decide (K ≠ 0) && decide (t ≤ K) &&
    finalCheck K t n a V (prodV (2 ^ K) (botExps a)) (sumB cs)
      (V / prodV (2 ^ K) (botExps a)).toNat

theorem prodP_eq_prod : ∀ l : List ℕ, (prodP l : PowerSeries ℤ) =
    (l.map fun d => (1 - PowerSeries.X ^ d : PowerSeries ℤ)).prod
  | [] => by simp [prodP]
  | d :: l => by simp [prodP, prodP_eq_prod l]

theorem prodP_mul_geom : ∀ l : List ℕ, (∀ d ∈ l, d ≠ 0) →
    (prodP l : PowerSeries ℤ) * (l.map geom).prod = 1
  | [], _ => by simp [prodP]
  | d :: l, h => by
    have h1 := one_sub_mul_geom (h d List.mem_cons_self)
    have h2 := prodP_mul_geom l fun e he => h e (List.mem_cons_of_mem _ he)
    rw [prodP, List.map_cons, List.prod_cons, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X, mul_mul_mul_comm, h1, h2, one_mul]

theorem splitOn_sumP {S : Finset ℕ} : ∀ l : List (ℕ × List ℕ), (∀ d ∈ l.map Prod.fst, d ≠ 0) →
    (∀ d ∈ l.map Prod.fst, d ∈ S) →
      SplitOn S ((sumP l : PowerSeries ℤ) * ((l.map Prod.fst).map geom).prod)
  | [], _, _ => by
    simpa [sumP] using SplitOn.zero S
  | (d, v) :: l, h0, hS => by
    rw [List.map_cons] at h0 hS
    have h1 := one_sub_mul_geom (h0 d List.mem_cons_self)
    have h2 := prodP_mul_geom (l.map Prod.fst) fun e he => h0 e (List.mem_cons_of_mem _ he)
    have h3 := splitOn_sumP l (fun e he => h0 e (List.mem_cons_of_mem _ he))
      fun e he => hS e (List.mem_cons_of_mem _ he)
    have h4 := (SplitOn.geom (hS d List.mem_cons_self)).poly_mul (polyL_nonneg v)
    convert h3.add h4 using 1
    rw [List.map_cons, List.map_cons, List.prod_cons, sumP]
    simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_pow, Polynomial.coe_X]
    linear_combination (sumP l : PowerSeries ℤ) * ((l.map Prod.fst).map geom).prod * h1 +
      (polyL v : PowerSeries ℤ) * geom d * h2

theorem prod_range_map {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).prod = ∏ j ∈ Finset.range n, f j := by
  rw [Finset.prod_eq_multiset_prod]
  rfl

theorem P_eq_packed {a b : ℕ} (ha : 1 ≤ a) : P a b =
    (prodP (topExps a b) : PowerSeries ℤ) * (geom 3 * ((botExps a).map geom).prod) := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rw [P, prodP_eq_prod, topExps, botExps, List.map_map, List.map_map, Nat.add_sub_cancel,
    prod_range_map, prod_range_map, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    Finset.prod_range_succ', mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Function.comp_apply, show 2 * (1 + (j + 1)) + 1 = 2 * j + 5 by ring]

/-- Soundness of the packed check. -/
theorem split_of_packed {a b : ℕ} (K t s n : ℕ) (v : List (List ℕ)) (ha : 1 ≤ a)
    (h : packedCheck K t s n a b v = true) : Split a (P a b) := by
  simp only [packedCheck, finalCheck, Bool.and_eq_true, decide_eq_true_iff] at h
  obtain ⟨⟨⟨hlen, hK⟩, htK⟩, ⟨⟨hQ, hV⟩, hmask⟩, hB⟩ := h
  set cs := (botExps a).zip v
  set B := 2 ^ K with hBdef
  set Q := ((prodV B (topExps a b) - (1 - (B : ℤ) ^ 3) * ((B : ℤ) ^ s * sumV B cs)) /
    prodV B (botExps a)).toNat
  set q := unpack B n Q
  rw [pow_mul] at hQ
  have hsup : supL q * 2 ^ (a - 1) ≤ 2 ^ t * 2 ^ (a - 1) :=
    Nat.mul_le_mul_right _ (supL_unpack_le hK htK n Q hmask)
  have hbot : (botExps a).length = a - 1 := by simp [botExps]
  have hcs : cs.map Prod.fst = botExps a := List.map_fst_zip (by omega)
  have hval : valL B q = Q := valL_unpack B n Q hQ
  have hid : prodP (topExps a b) - (1 - X ^ 3) * (X ^ s * sumP cs) -
      polyL q * prodP (botExps a) = 0 := by
    refine eq_zero_of_eval (B := B) _ _ le_rfl (fun i => ?_) ?_
    · have h1 : Bdd (1 : ℤ[X]) 1 := by
        intro i
        rw [coeff_one]
        split_ifs <;> simp
      have h2 := h1.mul_prodP (topExps a b)
      have h3 := ((bdd_sumP cs).shift s).mul_one_sub 3
      have h4 := (bdd_polyL q).mul_prodP (botExps a)
      have h5 := ((h2.add h3.neg).add h4.neg) i
      rw [one_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, hbot,
        show (topExps a b).length = a - 1 by simp [topExps]] at h5
      refine h5.trans (Nat.cast_le.2 ?_)
      omega
    · simp only [eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_prodP, eval_sumP, eval_polyL,
        hval]
      linear_combination hV
  rw [split_iff_splitOn, P_eq_packed ha]
  have h3 : (3 : ℕ) ∈ Delta a := mem_Delta.2 ⟨⟨1, rfl⟩, le_rfl, by omega⟩
  have hbot0 : ∀ d ∈ botExps a, d ≠ 0 ∧ d ∈ Delta a := by
    intro d hd
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hd
    rw [List.mem_range] at hj
    exact ⟨by omega, mem_Delta.2 ⟨⟨j + 2, by ring⟩, by omega, by omega⟩⟩
  have h4 := splitOn_sumP (S := Delta a) cs (by rw [hcs]; exact fun d hd => (hbot0 d hd).1)
    (by rw [hcs]; exact fun d hd => (hbot0 d hd).2)
  rw [hcs] at h4
  have hX : ∀ i, 0 ≤ (X ^ s : ℤ[X]).coeff i := by
    intro i
    rw [coeff_X_pow]
    split_ifs <;> simp
  convert ((SplitOn.geom h3).poly_mul (polyL_nonneg q)).add (h4.poly_mul hX) using 1
  have h5 := prodP_mul_geom (botExps a) fun d hd => (hbot0 d hd).1
  have h6 := one_sub_mul_geom three_ne_zero
  have h7 := congrArg (fun f : ℤ[X] => (f : PowerSeries ℤ)) hid
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X, Polynomial.coe_zero] at h7 ⊢
  linear_combination geom 3 * ((botExps a).map geom).prod * h7 +
    (polyL q : PowerSeries ℤ) * geom 3 * h5 +
    PowerSeries.X ^ s * (sumP cs : PowerSeries ℤ) * ((botExps a).map geom).prod * h6

/-- The packed check for consecutive values of `b`, with one entry `(K, t, v)` for each. The
shift is `(a - 1) (b - 1) - 2`, and `w_3` has at most `2 (a - 1) (b - 1) + 1` coefficients. -/
def checkFrom (a : ℕ) : ℕ → List (ℕ × ℕ × List (List ℕ)) → Bool
  | _, [] => true
  | b, (K, t, v) :: cs =>
    packedCheck K t ((a - 1) * (b - 1) - 2) (2 * ((a - 1) * (b - 1)) + 1) a b v &&
      checkFrom a (b + 1) cs

theorem split_of_checkFrom {a : ℕ} (ha : 1 ≤ a) : ∀ (cs : List (ℕ × ℕ × List (List ℕ))) (b₀ : ℕ),
    checkFrom a b₀ cs = true → ∀ b, b₀ ≤ b → b < b₀ + cs.length → Split a (P a b)
  | [], b₀, _, b, h1, h2 => by
    rw [List.length_nil] at h2
    omega
  | (K, t, v) :: cs, b₀, h, b, h1, h2 => by
    rw [checkFrom, Bool.and_eq_true] at h
    rw [List.length_cons] at h2
    rcases h1.eq_or_lt with rfl | h3
    · exact split_of_packed _ _ _ _ v ha h.1
    · exact split_of_checkFrom ha cs (b₀ + 1) h.2 b h3 (by omega)

end BbkNonnegativeNumerators
