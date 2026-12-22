import Conjectures.EdgePolytopeEhrhart.Checker
import Conjectures.EdgePolytopeEhrhart.Coefficient

/-!
# Correctness of the kernel-evaluated checker

A polynomial with natural coefficients below `B` is recovered from its single value at `B` by
reading base-`B` digits. This turns the exact alternating sum for the linear coefficient into a
short sequence of natural-number operations. The checker is proved correct before it is run.
-/

namespace EdgePolytopeEhrhart

open Polynomial

/-- The digit of `N` at position `i` in base `B`. -/
def dg (B N i : ℕ) : ℕ := N / B ^ i % B

theorem dg_eval {B : ℕ} (hB : 0 < B) (i : ℕ) : ∀ p : ℕ[X], (∀ i, p.coeff i < B) →
    dg B (p.eval B) i = p.coeff i := by
  induction i with
  | zero =>
    intro p hp
    rw [dg, pow_zero, Nat.div_one]
    conv_lhs => rw [← divX_mul_X_add p]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (hp 0)]
  | succ i ih =>
    intro p hp
    have h := ih p.divX fun i => by rw [coeff_divX]; exact hp _
    rw [coeff_divX] at h
    rw [← h, dg, dg, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 2
    conv_lhs => rw [← divX_mul_X_add p]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    rw [add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt (hp 0), zero_add]

theorem dg_div {B : ℕ} (N k i : ℕ) : dg B (N / B ^ k) i = dg B N (k + i) := by
  rw [dg, dg, pow_add, Nat.div_div_eq_div_mul]

theorem dg_mod {B : ℕ} (N : ℕ) {k i : ℕ} (h : i < k) : dg B (N % B ^ k) i = dg B N i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = i + (m + 1) := ⟨k - i - 1, by omega⟩
  rw [dg, dg, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mul_right_mod]

theorem fac_eq (n : ℕ) : fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fac, ih, Nat.factorial_succ]

theorem facHarm_eq (n : ℕ) : (facHarm n : ℚ) = n.factorial * harmonic n := by
  induction n with
  | zero => simp [facHarm]
  | succ n ih =>
    have : (n + 1 : ℚ) ≠ 0 := by positivity
    rw [facHarm, fac_eq, harmonic_succ, Nat.factorial_succ]
    push_cast; rw [ih]; field_simp

/-- The integer weight `j! (d-1-j)!`. -/
def iwt (d j : ℕ) : ℕ := j.factorial * (d - (j + 1)).factorial

theorem iwt_succ {d j : ℕ} (h : j + 1 < d) : iwt d j * (j + 1) / (d - (j + 1)) = iwt d (j + 1) := by
  apply Nat.div_eq_of_eq_mul_left (by omega)
  obtain ⟨m, hm⟩ : ∃ m, d - (j + 1) = m + 1 := ⟨d - (j + 1) - 1, by omega⟩
  rw [iwt, iwt, hm, show d - (j + 1 + 1) = m by omega, Nat.factorial_succ, Nat.factorial_succ]
  ring

theorem digitLoop_spec {B d : ℕ} : ∀ f j N W : ℕ, j + f ≤ d → (f ≠ 0 → W = iwt d j) →
    (((digitLoop B (B ^ 2) d f j N W).1 : ℤ) - (digitLoop B (B ^ 2) d f j N W).2) =
      ∑ i ∈ Finset.range f, (-1) ^ i * (dg B N (2 * i) : ℤ) * iwt d (j + i) := by
  intro f
  induction f with
  | zero => intro j N W _ _; simp [digitLoop]
  | succ f ih =>
    intro j N W hj hW
    have h := ih (j + 1) (N / B ^ 2) (W * (j + 1) / (d - (j + 1))) (by omega) fun hf => by
      rw [hW (by omega)]; exact iwt_succ (by omega)
    rw [Finset.sum_range_succ', digitLoop]
    simp only [Nat.mul_zero, pow_zero, one_mul, add_zero]
    have e : ∑ i ∈ Finset.range f, (-1 : ℤ) ^ (i + 1) * (dg B N (2 * (i + 1)) : ℤ) *
        iwt d (j + (i + 1)) = -∑ i ∈ Finset.range f, (-1) ^ i * (dg B (N / B ^ 2) (2 * i) : ℤ) *
          iwt d (j + 1 + i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dg_div, show 2 * (i + 1) = 2 + 2 * i by ring, show j + (i + 1) = j + 1 + i by ring]
      ring
    rw [e, ← h, hW (by omega)]
    simp only [dg, pow_zero, Nat.div_one]
    push_cast; ring

theorem digitBlocks_spec {B d : ℕ} : ∀ n j N : ℕ, j + 32 * n ≤ d →
    (((digitBlocks B (B ^ 2) (B ^ 64) d n j N).1 : ℤ) -
      (digitBlocks B (B ^ 2) (B ^ 64) d n j N).2) =
      ∑ i ∈ Finset.range (32 * n), (-1) ^ i * (dg B N (2 * i) : ℤ) * iwt d (j + i) := by
  intro n
  induction n with
  | zero => intro j N _; simp [digitBlocks]
  | succ n ih =>
    intro j N hj
    have h1 := digitLoop_spec (B := B) (d := d) 32 j (N % B ^ 64) (fac j * fac (d - (j + 1)))
      (by omega) fun _ => by rw [fac_eq, fac_eq, iwt]
    have h2 := ih (j + 32) (N / B ^ 64) (by omega)
    rw [show 32 * (n + 1) = 32 + 32 * n by ring, Finset.sum_range_add, digitBlocks]
    have e1 : ∑ i ∈ Finset.range 32, (-1 : ℤ) ^ i * (dg B N (2 * i) : ℤ) * iwt d (j + i) =
        ∑ i ∈ Finset.range 32, (-1) ^ i * (dg B (N % B ^ 64) (2 * i) : ℤ) * iwt d (j + i) :=
      Finset.sum_congr rfl fun i hi => by
        rw [dg_mod _ (by have := Finset.mem_range.1 hi; omega)]
    have e2 : ∑ i ∈ Finset.range (32 * n), (-1 : ℤ) ^ (32 + i) * (dg B N (2 * (32 + i)) : ℤ) *
        iwt d (j + (32 + i)) = ∑ i ∈ Finset.range (32 * n), (-1) ^ i *
          (dg B (N / B ^ 64) (2 * i) : ℤ) * iwt d (j + 32 + i) :=
      Finset.sum_congr rfl fun i _ => by
        rw [dg_div, pow_add, show 2 * (32 + i) = 64 + 2 * i by ring, add_assoc]; norm_num
    rw [e1, e2, ← h1, ← h2]
    push_cast; ring

theorem coeff_lt_of_eval_one {p : ℕ[X]} {m : ℕ} (hp : p.eval 1 < m) (i : ℕ) : p.coeff i < m := by
  refine lt_of_le_of_lt ?_ hp
  by_cases hi : i ∈ p.support
  · rw [eval_eq_sum, Polynomial.sum]
    simpa using Finset.single_le_sum (f := fun i => p.coeff i) (fun _ _ => Nat.zero_le _) hi
  · rw [notMem_support_iff.1 hi]; exact Nat.zero_le _

/-- The digit sum computes `d! · lin d p`. -/
theorem digitBlocks_lin {d n K : ℕ} (hd : 32 * n ≤ d) (p : ℕ[X]) (hp : p.eval 1 < 2 ^ K)
    (hdeg : p.natDegree < 2 * (32 * n + 1)) :
    ((digitBlocks (2 ^ K) ((2 ^ K) ^ 2) ((2 ^ K) ^ 64) d n 0 (p.eval (2 ^ K) / (2 ^ K) ^ 2)).1 : ℚ) -
      (digitBlocks (2 ^ K) ((2 ^ K) ^ 2) ((2 ^ K) ^ 64) d n 0 (p.eval (2 ^ K) / (2 ^ K) ^ 2)).2 =
      d.factorial * lin d (p.map (Nat.castRingHom ℚ)) := by
  have hcoeff := coeff_lt_of_eval_one hp
  have h := digitBlocks_spec (B := 2 ^ K) (d := d) n 0 (p.eval (2 ^ K) / (2 ^ K) ^ 2) (by omega)
  have h' := congrArg (Int.cast (R := ℚ)) h
  push_cast at h'
  rw [h', lin, Finset.mul_sum]
  have hz : ∀ i, 32 * n ≤ i → p.coeff (2 * (i + 1)) = 0 := fun i hi =>
    coeff_eq_zero_of_natDegree_lt (by omega)
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hd) (fun i _ hi => by
    rw [coeff_map, hz i (by simpa using hi)]; simp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hf : (d.factorial : ℚ) ≠ 0 := by positivity
  have hdg := dg_eval (B := 2 ^ K) (by positivity) (2 * (i + 1)) p hcoeff
  rw [dg_div, show 2 + 2 * i = 2 * (i + 1) by ring]
  rw [hdg, coeff_map, wt, iwt, zero_add]
  simp only [eq_natCast]
  field_simp

theorem exists_sub {p r : ℕ[X]} (h : ∀ i, r.coeff i ≤ p.coeff i) : ∃ q : ℕ[X], q + r = p := by
  refine ⟨∑ i ∈ p.support, monomial i (p.coeff i - r.coeff i), ?_⟩
  ext i
  rw [coeff_add, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  have := h i
  split_ifs with hi
  · omega
  · rw [notMem_support_iff] at hi; omega

theorem exists_qPoly {a b : ℕ} (ha : 3 ≤ a) (hb : b ≤ a) : ∃ q : ℕ[X], (∀ B, q.eval B = qVal a b B) ∧
    q.eval 1 ≤ 2 ^ a ∧ q.natDegree ≤ a ∧
    q.map (Nat.castRingHom ℚ) = (1 + X) ^ a - X * (C (a : ℚ) + C (b : ℚ) * X) := by
  obtain ⟨q, hq⟩ := exists_sub (p := (1 + X : ℕ[X]) ^ a) (r := C a * X + C b * X ^ 2) (by
    intro i
    rw [coeff_one_add_X_pow]
    simp only [coeff_add, coeff_C_mul, coeff_X, coeff_X_pow]
    by_cases h1 : i = 1
    · subst h1; simp
    · by_cases h2 : i = 2
      · subst h2
        have : a * 2 ≤ a * (a - 1) := Nat.mul_le_mul_left _ (by omega)
        simp only [Nat.cast_id, Nat.choose_two_right]
        simp; omega
      · simp [h2, Ne.symm h1])
  have he : ∀ B, q.eval B + (a * B + b * B ^ 2) = (1 + B) ^ a := fun B => by
    have := congrArg (eval B) hq
    simpa using this
  refine ⟨q, fun B => by rw [qVal, ← he B]; omega, by have := he 1; norm_num at this; omega, ?_, ?_⟩
  · have h1 : ((1 + X : ℕ[X]) ^ a).natDegree ≤ a * 1 :=
      natDegree_pow_le_of_le _ (by compute_degree)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have h2 := congrArg (fun p => coeff p i) hq
    simp only [coeff_add] at h2
    rw [coeff_eq_zero_of_natDegree_lt (p := (1 + X : ℕ[X]) ^ a) (by omega)] at h2
    omega
  · have := congrArg (map (Nat.castRingHom ℚ)) hq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, map_X,
      Polynomial.map_one, eq_natCast] at this
    simp only [C_eq_natCast]
    linear_combination this

theorem exists_rPoly (b : ℕ) : ∃ q : ℕ[X], (∀ B, q.eval B = rVal b B) ∧
    q.eval 1 ≤ 2 ^ b ∧ q.natDegree ≤ b ∧
    q.map (Nat.castRingHom ℚ) = (1 + X) ^ b - C (b : ℚ) * X := by
  obtain ⟨q, hq⟩ := exists_sub (p := (1 + X : ℕ[X]) ^ b) (r := C b * X) (by
    intro i
    rw [coeff_one_add_X_pow]
    simp only [coeff_C_mul, coeff_X]
    by_cases h1 : i = 1
    · subst h1; simp
    · simp [Ne.symm h1])
  have he : ∀ B, q.eval B + b * B = (1 + B) ^ b := fun B => by
    have := congrArg (eval B) hq
    simpa using this
  refine ⟨q, fun B => by rw [rVal, ← he B]; omega, by have := he 1; norm_num at this; omega, ?_, ?_⟩
  · have h1 : ((1 + X : ℕ[X]) ^ b).natDegree ≤ b * 1 :=
      natDegree_pow_le_of_le _ (by compute_degree)
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have h2 := congrArg (fun p => coeff p i) hq
    simp only [coeff_add] at h2
    rw [coeff_eq_zero_of_natDegree_lt (p := (1 + X : ℕ[X]) ^ b) (by omega)] at h2
    omega
  · have := congrArg (map (Nat.castRingHom ℚ)) hq
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, map_X,
      Polynomial.map_one, eq_natCast] at this
    simp only [C_eq_natCast]
    linear_combination this

/-- The numerator for disjoint cliques of sizes `a i`. -/
noncomputable def numD {ι : Type} [Fintype ι] (a : ι → ℕ) : ℚ[X] :=
  ∏ i, ((1 + X) ^ a i - X * (C (a i : ℚ) + C (a i : ℚ) * X))

/-- The numerator for the hub-clique graph with cliques of sizes `a i`. -/
noncomputable def numC {ι : Type} [Fintype ι] (a : ι → ℕ) : ℚ[X] :=
  (1 + X) * (∏ i, ((1 + X) ^ a i - X * (C (a i : ℚ) + C ((a i - 1 : ℕ) : ℚ) * X)) -
    X * ∏ i, ((1 + X) ^ (a i - 1) - C ((a i - 1 : ℕ) : ℚ) * X))

theorem natDegree_mul_le_of_le' {p q : ℕ[X]} {m n : ℕ} (hp : p.natDegree ≤ m)
    (hq : q.natDegree ≤ n) : (p * q).natDegree ≤ m + n :=
  natDegree_mul_le.trans (add_le_add hp hq)

/-- A natural-coefficient form of the disjoint-clique numerator. -/
theorem exists_numD {a : Fin 4 → ℕ} (ha : ∀ i, 3 ≤ a i) : ∃ p : ℕ[X],
    p.map (Nat.castRingHom ℚ) = numD a ∧ p.eval 1 < 2 ^ (a 0 + a 1 + a 2 + a 3 + 8) ∧
    p.natDegree ≤ a 0 + a 1 + a 2 + a 3 ∧ ∀ B, p.eval B =
      qVal (a 0) (a 0) B * qVal (a 1) (a 1) B * (qVal (a 2) (a 2) B * qVal (a 3) (a 3) B) := by
  choose q h1 h2 h3 h4 using fun i => exists_qPoly (ha i) le_rfl
  refine ⟨q 0 * q 1 * (q 2 * q 3), ?_, ?_, ?_, fun B => by simp only [eval_mul, h1]⟩
  · simp only [Polynomial.map_mul, h4, numD, Fin.prod_univ_four]; ring
  · simp only [eval_mul]
    calc _ ≤ 2 ^ a 0 * 2 ^ a 1 * (2 ^ a 2 * 2 ^ a 3) := by
          have := h2 0; have := h2 1; have := h2 2; have := h2 3
          gcongr
      _ = 2 ^ (a 0 + a 1 + a 2 + a 3) := by ring
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have := natDegree_mul_le_of_le' (natDegree_mul_le_of_le' (h3 0) (h3 1))
      (natDegree_mul_le_of_le' (h3 2) (h3 3))
    omega

/-- The hub numerator as a difference of two natural-coefficient polynomials. -/
theorem exists_numC {a : Fin 4 → ℕ} (ha : ∀ i, 3 ≤ a i) : ∃ p r : ℕ[X],
    numC a + r.map (Nat.castRingHom ℚ) = p.map (Nat.castRingHom ℚ) ∧
    p.eval 1 < 2 ^ (a 0 + a 1 + a 2 + a 3 + 8) ∧ r.eval 1 < 2 ^ (a 0 + a 1 + a 2 + a 3 + 8) ∧
    p.natDegree ≤ a 0 + a 1 + a 2 + a 3 + 1 ∧ r.natDegree ≤ a 0 + a 1 + a 2 + a 3 + 1 ∧
    (∀ B, p.eval B = (1 + B) * (qVal (a 0) (a 0 - 1) B * qVal (a 1) (a 1 - 1) B *
      (qVal (a 2) (a 2 - 1) B * qVal (a 3) (a 3 - 1) B))) ∧
    ∀ B, r.eval B = B * ((1 + B) * (rVal (a 0 - 1) B * rVal (a 1 - 1) B *
      (rVal (a 2 - 1) B * rVal (a 3 - 1) B))) := by
  choose q h1 h2 h3 h4 using fun i => exists_qPoly (ha i) (Nat.sub_le (a i) 1)
  choose r g1 g2 g3 g4 using fun i => exists_rPoly (a i - 1)
  have hX : (1 + X : ℕ[X]).natDegree ≤ 1 := by compute_degree
  have hX' : (X : ℕ[X]).natDegree ≤ 1 := natDegree_X_le
  refine ⟨(1 + X) * (q 0 * q 1 * (q 2 * q 3)), X * ((1 + X) * (r 0 * r 1 * (r 2 * r 3))),
    ?_, ?_, ?_, ?_, ?_, fun B => by simp only [eval_mul, eval_add, eval_one, eval_X, h1],
    fun B => by simp only [eval_mul, eval_add, eval_one, eval_X, g1]⟩
  · simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one, map_X, h4, g4, numC,
      Fin.prod_univ_four]
    ring
  · simp only [eval_mul, eval_add, eval_one, eval_X]
    calc _ ≤ 2 * (2 ^ a 0 * 2 ^ a 1 * (2 ^ a 2 * 2 ^ a 3)) := by
          have := h2 0; have := h2 1; have := h2 2; have := h2 3
          norm_num only
          gcongr
      _ = 2 ^ (a 0 + a 1 + a 2 + a 3 + 1) := by ring
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  · simp only [eval_mul, eval_add, eval_one, eval_X]
    calc _ ≤ 1 * (2 * (2 ^ (a 0 - 1) * 2 ^ (a 1 - 1) * (2 ^ (a 2 - 1) * 2 ^ (a 3 - 1)))) := by
          have := g2 0; have := g2 1; have := g2 2; have := g2 3
          norm_num only
          gcongr
      _ = 2 ^ (a 0 - 1 + (a 1 - 1) + (a 2 - 1) + (a 3 - 1) + 1) := by ring
      _ < _ := Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have := natDegree_mul_le_of_le' hX (natDegree_mul_le_of_le'
      (natDegree_mul_le_of_le' (h3 0) (h3 1)) (natDegree_mul_le_of_le' (h3 2) (h3 3)))
    omega
  · have := natDegree_mul_le_of_le' hX' (natDegree_mul_le_of_le' hX (natDegree_mul_le_of_le'
      (natDegree_mul_le_of_le' (g3 0) (g3 1)) (natDegree_mul_le_of_le' (g3 2) (g3 3))))
    have := ha 0; have := ha 1; have := ha 2; have := ha 3
    omega

theorem linD_spec {a : Fin 4 → ℕ} (ha : ∀ i, 3 ≤ a i)
    (hn : 32 * ((a 0 + a 1 + a 2 + a 3 + 63) / 64) ≤ a 0 + a 1 + a 2 + a 3 - 1) :
    ((linD (a 0) (a 1) (a 2) (a 3)).1 : ℚ) - (linD (a 0) (a 1) (a 2) (a 3)).2 =
      (a 0 + a 1 + a 2 + a 3 - 1).factorial * (harmonic (a 0 + a 1 + a 2 + a 3 - 1) +
        lin (a 0 + a 1 + a 2 + a 3 - 1) (numD a)) := by
  obtain ⟨p, h1, h2, h3, h4⟩ := exists_numD ha
  have h5 := digitBlocks_lin hn p h2 (by omega)
  rw [h1, h4] at h5
  rw [mul_add, ← facHarm_eq, ← h5, linD]
  push_cast; ring

theorem linC_spec {a : Fin 4 → ℕ} (ha : ∀ i, 3 ≤ a i)
    (hn : 32 * ((a 0 + a 1 + a 2 + a 3 + 63) / 64) ≤ a 0 + a 1 + a 2 + a 3) :
    ((linC (a 0) (a 1) (a 2) (a 3)).1 : ℚ) - (linC (a 0) (a 1) (a 2) (a 3)).2 =
      (a 0 + a 1 + a 2 + a 3).factorial * (harmonic (a 0 + a 1 + a 2 + a 3) +
        lin (a 0 + a 1 + a 2 + a 3) (numC a)) := by
  obtain ⟨p, r, h1, h2, g2, h3, g3, h4, g4⟩ := exists_numC ha
  have h5 := digitBlocks_lin hn p h2 (by omega)
  have g5 := digitBlocks_lin hn r g2 (by omega)
  rw [← h1, lin_add, h4] at h5
  rw [g4] at g5
  rw [mul_add, ← facHarm_eq, linC]
  push_cast at h5 g5 ⊢
  linear_combination h5 - g5

theorem checkRange_spec {f : ℕ → Bool} : ∀ {n a : ℕ}, checkRange f n a = true →
    ∀ b, a ≤ b → b < a + n → f b = true := by
  intro n
  induction n with
  | zero => intro a _ b h1 h2; omega
  | succ n ih =>
    intro a h b h1 h2
    rw [checkRange, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h1
    · exact h.1
    · exact ih h.2 b h1 (by omega)

theorem neg_of_checkD {a : ℕ} (ha : 3 ≤ a) (h : checkD a = true) :
    harmonic (4 * a - 1) + lin (4 * a - 1) (numD fun _ : Fin 4 => a) < 0 := by
  rw [checkD, Bool.and_eq_true] at h
  have h1 := linD_spec (a := fun _ : Fin 4 => a) (fun _ => ha) (Nat.le_of_ble_eq_true h.1)
  have h2 : (linD a a a a).1 < (linD a a a a).2 := by simpa using h.2
  have h2 : ((linD a a a a).1 : ℚ) < (linD a a a a).2 := by exact_mod_cast h2
  rw [show 4 * a - 1 = a + a + a + a - 1 by omega]
  have h3 : (0 : ℚ) < (a + a + a + a - 1).factorial := by positivity
  by_contra hc
  have := mul_nonneg h3.le (not_lt.1 hc)
  linarith

theorem neg_of_checkC {a : ℕ} (ha : 3 ≤ a) (h : checkC a = true) :
    harmonic (4 * a) + lin (4 * a) (numC fun _ : Fin 4 => a) < 0 := by
  rw [checkC, Bool.and_eq_true] at h
  have h1 := linC_spec (a := fun _ : Fin 4 => a) (fun _ => ha) (Nat.le_of_ble_eq_true h.1)
  have h2 : (linC a a a a).1 < (linC a a a a).2 := by simpa using h.2
  have h2 : ((linC a a a a).1 : ℚ) < (linC a a a a).2 := by exact_mod_cast h2
  rw [show 4 * a = a + a + a + a by omega]
  have h3 : (0 : ℚ) < (a + a + a + a).factorial := by positivity
  by_contra hc
  have := mul_nonneg h3.le (not_lt.1 hc)
  linarith

end EdgePolytopeEhrhart
