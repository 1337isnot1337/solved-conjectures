import Conjectures.GyiresRankTwo.Gram
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Probability estimates for sums of independent Bernoulli variables

The central probability at an integer mean and the largest binomial atom.
-/

namespace GyiresRankTwo

open Real Finset Polynomial
open scoped Nat

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Moving two coordinates -/

/-- All coordinates in the open unit interval are equal. -/
def Reduced (p : ι → ℝ) : Prop :=
  ∀ i j, p i ∈ Set.Ioo (0 : ℝ) 1 → p j ∈ Set.Ioo (0 : ℝ) 1 → p i = p j

/-- Replace the coordinates `a` and `b`. -/
def pair (p : ι → ℝ) (a b : ι) (u v : ℝ) : ι → ℝ :=
  Function.update (Function.update p a u) b v

omit [Fintype ι] in
lemma pair_a {p : ι → ℝ} {a b : ι} (ab : a ≠ b) (u v : ℝ) : pair p a b u v a = u := by
  rw [pair, Function.update_of_ne ab, Function.update_self]

omit [Fintype ι] in
lemma pair_b (p : ι → ℝ) (a b : ι) (u v : ℝ) : pair p a b u v b = v := by
  rw [pair, Function.update_self]

omit [Fintype ι] in
lemma pair_other (p : ι → ℝ) {a b i : ι} (ia : i ≠ a) (ib : i ≠ b) (u v : ℝ) :
    pair p a b u v i = p i := by
  rw [pair, Function.update_of_ne ib, Function.update_of_ne ia]

omit [Fintype ι] in
lemma pair_self (p : ι → ℝ) (a b : ι) : pair p a b (p a) (p b) = p := by
  rw [pair, Function.update_eq_self, Function.update_eq_self]

omit [DecidableEq ι] in
lemma mem_pair_compl [DecidableEq ι] {a b i : ι} (hi : i ∈ ({a, b} : Finset ι)ᶜ) :
    i ≠ a ∧ i ≠ b := by
  simpa [not_or] using hi

lemma prod_pair {M : Type*} [CommMonoid M] (p : ι → ℝ) {a b : ι} (ab : a ≠ b) (u v : ℝ)
    (f : ℝ → M) : ∏ i, f (pair p a b u v i)
      = f u * f v * ∏ i ∈ ({a, b} : Finset ι)ᶜ, f (p i) := by
  rw [← prod_mul_prod_compl {a, b}, Finset.prod_pair ab, pair_a ab, pair_b]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [pair_other p (mem_pair_compl hi).1 (mem_pair_compl hi).2]

lemma sum_pair_eq (p : ι → ℝ) {a b : ι} (ab : a ≠ b) (u v : ℝ) (f : ℝ → ℝ) :
    ∑ i, f (pair p a b u v i) = f u + f v + ∑ i ∈ ({a, b} : Finset ι)ᶜ, f (p i) := by
  rw [← sum_add_sum_compl {a, b}, sum_pair ab, pair_a ab, pair_b]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [pair_other p (mem_pair_compl hi).1 (mem_pair_compl hi).2]

lemma sum_split (p : ι → ℝ) {a b : ι} (ab : a ≠ b) (f : ℝ → ℝ) :
    ∑ i, f (p i) = f (p a) + f (p b) + ∑ i ∈ ({a, b} : Finset ι)ᶜ, f (p i) := by
  have := sum_pair_eq p ab (p a) (p b) f
  rwa [pair_self] at this

omit [Fintype ι] in
/-- Two unequal interior coordinates are the midpoint, in their product, of two other choices
with the same sum. -/
lemma pair_move {a b : ι} (ab : a ≠ b) {p : ι → ℝ} (cube : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (ha : p a ∈ Set.Ioo (0 : ℝ) 1) (hb : p b ∈ Set.Ioo (0 : ℝ) 1) (ne : p a ≠ p b) :
    ∃ u v u' v' : ℝ, u + v = p a + p b ∧ u' + v' = p a + p b ∧
      u * v + u' * v' = 2 * (p a * p b) ∧ u * v ≠ u' * v' ∧
      (∀ i, pair p a b u v i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i, pair p a b u' v' i ∈ Set.Icc (0 : ℝ) 1) := by
  set m := (p a + p b) / 2 with hm
  set h := (p a - p b) / 2 with hh
  set H := min m (1 - m) with hH
  have h0 : 0 < h ^ 2 := by
    refine sq_pos_of_ne_zero fun c => ne ?_
    rw [hh] at c
    linarith
  have hlt : h ^ 2 < H ^ 2 := by
    refine sq_lt_sq.mpr ?_
    have H0 : 0 < H :=
      lt_min (by rw [hm]; linarith [ha.1, hb.1]) (by rw [hm]; linarith [ha.2, hb.2])
    rw [abs_of_pos H0, abs_lt, hH, hm, hh]
    constructor
    · rw [neg_lt]
      refine lt_min ?_ ?_ <;> linarith [ha.1, ha.2, hb.1, hb.2]
    · refine lt_min ?_ ?_ <;> linarith [ha.1, ha.2, hb.1, hb.2]
  set d := min (h ^ 2) (H ^ 2 - h ^ 2) with hd
  have d0 : 0 < d := lt_min h0 (by linarith)
  have d1 : d ≤ h ^ 2 := min_le_left _ _
  have d2 : d ≤ H ^ 2 - h ^ 2 := min_le_right _ _
  have feas : ∀ w : ℝ, 0 ≤ w → w ≤ H ^ 2 → (m + √w) ∈ Set.Icc (0 : ℝ) 1
      ∧ (m - √w) ∈ Set.Icc (0 : ℝ) 1 := by
    intro w w0 wH
    have H0 : 0 ≤ H :=
      le_min (by rw [hm]; linarith [ha.1, hb.1]) (by rw [hm]; linarith [ha.2, hb.2])
    have s : √w ≤ H := (sqrt_le_left H0).mpr wH
    have := min_le_left m (1 - m)
    have := min_le_right m (1 - m)
    have := sqrt_nonneg w
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have mem : ∀ u v : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 →
      ∀ i, pair p a b u v i ∈ Set.Icc (0 : ℝ) 1 := by
    intro u v hu hv i
    by_cases ib : i = b
    · rw [ib, pair_b]; exact hv
    by_cases ia : i = a
    · rw [ia, pair_a ab]; exact hu
    rw [pair_other p ia ib]
    exact cube i
  have lo : 0 ≤ h ^ 2 - d := by linarith
  have hi : 0 ≤ h ^ 2 + d := by positivity
  have e1 := feas (h ^ 2 - d) lo (by linarith)
  have e2 := feas (h ^ 2 + d) hi (by linarith)
  have prod : ∀ w : ℝ, 0 ≤ w → (m + √w) * (m - √w) = m ^ 2 - w := by
    intro w w0
    rw [← sq_sub_sq, sq_sqrt w0]
  have base : p a * p b = m ^ 2 - h ^ 2 := by
    rw [hm, hh]
    ring
  refine ⟨m + √(h ^ 2 - d), m - √(h ^ 2 - d), m + √(h ^ 2 + d), m - √(h ^ 2 + d),
    by rw [hm]; ring, by rw [hm]; ring, ?_, ?_, mem _ _ e1.1 e1.2, mem _ _ e2.1 e2.2⟩
  · rw [prod _ lo, prod _ hi, base]
    ring
  · rw [prod _ lo, prod _ hi]
    intro c
    linarith

/-! ## The generating polynomial of the law -/

/-- The generating polynomial `∏ (pᵢ X + 1 - pᵢ)`. -/
noncomputable def lawPoly (p : ι → ℝ) : ℝ[X] := ∏ i, (C (p i) * X + C (1 - p i))

lemma coeff_lawPoly (p : ι → ℝ) (j : ℕ) : (lawPoly p).coeff j = law p j := by
  have e : lawPoly p = ∑ S : Finset ι, C (wt p S) * X ^ S.card := by
    rw [lawPoly, prod_add, powerset_univ]
    refine sum_congr rfl fun S _ => ?_
    rw [prod_mul_distrib, prod_const, wt, compl_eq_univ_sdiff, map_mul, map_prod, map_prod]
    ring
  rw [e, finsetSum_coeff, law]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext S
  simp [mem_powersetCard, eq_comm]

/-- With a fixed sum, the law is affine in the product of two parameters. -/
lemma law_pair (p : ι → ℝ) {a b : ι} (ab : a ≠ b) (s : ℝ) (j : ℕ) :
    ∃ α β : ℝ, ∀ u v : ℝ, u + v = s → law (pair p a b u v) j = α + β * (u * v) := by
  set R : ℝ[X] := ∏ i ∈ ({a, b} : Finset ι)ᶜ, (C (p i) * X + C (1 - p i)) with hR
  refine ⟨R.coeff j + s * ((X - 1) * R).coeff j, ((X - 1) ^ 2 * R).coeff j, fun u v huv => ?_⟩
  have e : lawPoly (pair p a b u v)
      = R + C s * ((X - 1) * R) + C (u * v) * ((X - 1) ^ 2 * R) := by
    rw [lawPoly, prod_pair p ab u v fun q => C q * X + C (1 - q), ← hR, ← huv]
    simp only [map_sub, map_add, map_mul, map_one]
    ring
  rw [← coeff_lawPoly, e]
  simp only [coeff_add, coeff_C_mul]
  ring

/-- The law at an integer mean is positive. -/
lemma law_mean_pos {p : ι → ℝ} (cube : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {m : ℕ}
    (hm : ∑ i, p i = m) : 0 < law p m := by
  set U := univ.filter fun i => p i = 1 with hU
  set W := univ.filter fun i => 0 < p i with hW
  have UW : U ⊆ W := fun i hi => by
    rw [hW, mem_filter]
    rw [hU, mem_filter] at hi
    exact ⟨mem_univ _, by rw [hi.2]; exact one_pos⟩
  have Um : U.card ≤ m := by
    have : (U.card : ℝ) ≤ m := by
      rw [← hm]
      calc (U.card : ℝ) = ∑ i ∈ U, p i := by
            rw [sum_congr rfl fun i hi => (mem_filter.mp hi).2, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ ∑ i, p i := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => (cube i).1
    exact_mod_cast this
  have mW : m ≤ W.card := by
    have : (m : ℝ) ≤ W.card := by
      rw [← hm, ← sum_filter_of_ne (p := fun i => 0 < p i)
        fun i _ h => lt_of_le_of_ne (cube i).1 h.symm]
      calc ∑ i ∈ W, p i ≤ ∑ i ∈ W, (1 : ℝ) := sum_le_sum fun i _ => (cube i).2
        _ = W.card := by simp
    exact_mod_cast this
  obtain ⟨S, US, SW, Sc⟩ := exists_subsuperset_card_eq UW Um mW
  have pos : 0 < wt p S := by
    refine mul_pos (prod_pos fun i hi => (mem_filter.mp (SW hi)).2) (prod_pos fun i hi => ?_)
    refine sub_pos.mpr (lt_of_le_of_ne (cube i).2 fun c => ?_)
    exact mem_compl.mp hi (US (mem_filter.mpr ⟨mem_univ _, c⟩))
  exact lt_of_lt_of_le pos (single_le_sum (f := wt p) (fun T _ => wt_nonneg cube T)
    (mem_powersetCard.mpr ⟨subset_univ _, Sc⟩))

/-! ## The law of a reduced vector -/

lemma coeff_binomial (q : ℝ) (r m : ℕ) :
    ((C q * X + C (1 - q)) ^ r).coeff m = r.choose m * q ^ m * (1 - q) ^ (r - m) := by
  rw [add_pow, finsetSum_coeff]
  have : ∀ k ∈ range (r + 1),
      ((C q * X) ^ k * C (1 - q) ^ (r - k) * (r.choose k : ℝ[X])).coeff m
        = if k = m then (r.choose m : ℝ) * q ^ m * (1 - q) ^ (r - m) else 0 := by
    intro k _
    have e : (C q * X) ^ k * C (1 - q) ^ (r - k) * (r.choose k : ℝ[X])
        = C ((r.choose k : ℝ) * q ^ k * (1 - q) ^ (r - k)) * X ^ k := by
      rw [mul_pow, map_mul, map_mul, map_pow, map_pow, map_natCast]
      ring
    rw [e, coeff_C_mul_X_pow]
    by_cases h : m = k
    · subst h
      simp
    · simp [h, Ne.symm h]
  rw [sum_congr rfl this, sum_ite_eq']
  split
  · rfl
  · next h =>
    rw [Nat.choose_eq_zero_of_lt (by simpa using h)]
    simp

/-- A reduced vector has `k` ones, `l` zeros and `r` coordinates equal to `q`. -/
structure Shape (p : ι → ℝ) (k l r : ℕ) (q : ℝ) : Prop where
  card : k + l + r = Fintype.card ι
  ones : (univ.filter fun i => p i = 1).card = k
  zeros : (univ.filter fun i => p i = 0).card = l
  rest : ∀ i, p i ≠ 1 → p i ≠ 0 → p i = q
  q01 : r ≠ 0 → q ∈ Set.Ioo (0 : ℝ) 1

lemma exists_shape {p : ι → ℝ} (cube : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (red : Reduced p) :
    ∃ k l r q, Shape p k l r q := by
  set U := univ.filter fun i => p i = 1 with hU
  set Z := univ.filter fun i => p i = 0 with hZ
  have disj : Disjoint U Z := by
    refine disjoint_left.mpr fun i hi hj => ?_
    rw [hU, mem_filter] at hi
    rw [hZ, mem_filter] at hj
    rw [hi.2] at hj
    exact one_ne_zero hj.2
  have le : U.card + Z.card ≤ Fintype.card ι := by
    rw [← card_union_of_disjoint disj]
    exact card_le_univ _
  have interior : ∀ i, p i ≠ 1 → p i ≠ 0 → p i ∈ Set.Ioo (0 : ℝ) 1 := fun i a b =>
    ⟨lt_of_le_of_ne (cube i).1 b.symm, lt_of_le_of_ne (cube i).2 a⟩
  by_cases h : ∃ i, p i ≠ 1 ∧ p i ≠ 0
  · obtain ⟨i, a, b⟩ := h
    refine ⟨U.card, Z.card, Fintype.card ι - U.card - Z.card, p i,
      by omega, rfl, rfl, fun j c d => ?_, fun _ => interior i a b⟩
    exact red j i (interior j c d) (interior i a b)
  · refine ⟨U.card, Z.card, 0, 0, ?_, rfl, rfl, fun j c d => (h ⟨j, c, d⟩).elim,
      fun c => (c rfl).elim⟩
    have all : U ∪ Z = univ := by
      refine eq_univ_of_forall fun i => mem_union.mpr ?_
      by_cases c : p i = 1
      · exact .inl (mem_filter.mpr ⟨mem_univ _, c⟩)
      · exact .inr (mem_filter.mpr ⟨mem_univ _, by_contra fun d => h ⟨i, c, d⟩⟩)
    rw [add_zero, ← card_union_of_disjoint disj, all, card_univ]

namespace Shape

variable {p : ι → ℝ} {k l r : ℕ} {q : ℝ}

lemma prod_eq {M : Type*} [CommMonoid M] (h : Shape p k l r q) (f : ℝ → M) :
    ∏ i, f (p i) = f 1 ^ k * f 0 ^ l * f q ^ r := by
  set U := univ.filter fun i => p i = 1 with hU
  set Z := univ.filter fun i => p i = 0 with hZ
  have disj : Disjoint U Z := by
    refine disjoint_left.mpr fun i hi hj => ?_
    rw [hU, mem_filter] at hi
    rw [hZ, mem_filter] at hj
    rw [hi.2] at hj
    exact one_ne_zero hj.2
  have rc : (U ∪ Z)ᶜ.card = r := by
    have := h.card
    rw [card_compl, card_union_of_disjoint disj, h.ones, h.zeros]
    omega
  rw [← prod_mul_prod_compl (U ∪ Z), prod_union disj]
  congr 1
  · congr 1
    · rw [prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], prod_const, h.ones]
    · rw [prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], prod_const, h.zeros]
  · rw [← rc, ← prod_const]
    refine prod_congr rfl fun i hi => ?_
    have nm := mem_compl.mp hi
    rw [mem_union, not_or] at nm
    rw [h.rest i (fun c => nm.1 (mem_filter.mpr ⟨mem_univ _, c⟩))
      (fun c => nm.2 (mem_filter.mpr ⟨mem_univ _, c⟩))]

lemma sum_eq (h : Shape p k l r q) (f : ℝ → ℝ) :
    ∑ i, f (p i) = k * f 1 + l * f 0 + r * f q := by
  have := h.prod_eq fun x => Multiplicative.ofAdd (f x)
  rw [← ofAdd_sum, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_nsmul, ← ofAdd_add,
    ← ofAdd_add] at this
  simpa only [nsmul_eq_mul] using Multiplicative.ofAdd.injective this

lemma sum (h : Shape p k l r q) : ∑ i, p i = k + r * q := by
  have := h.sum_eq id
  simpa using this

lemma lawPoly_eq (h : Shape p k l r q) :
    lawPoly p = X ^ k * (C q * X + C (1 - q)) ^ r := by
  rw [lawPoly, h.prod_eq fun x => C x * X + C (1 - x)]
  simp

lemma law_eq (h : Shape p k l r q) (j : ℕ) :
    law p j = if k ≤ j then r.choose (j - k) * q ^ (j - k) * (1 - q) ^ (r - (j - k)) else 0 := by
  rw [← coeff_lawPoly, h.lawPoly_eq, coeff_X_pow_mul']
  split
  · rw [coeff_binomial]
  · rfl

end Shape

/-! ## The binomial atom at its mean -/

/-- Stirling's formula for the binomial atom at its mean. -/
lemma binom_mean {n k l : ℕ} (nkl : n = k + l) (k0 : k ≠ 0) (l0 : l ≠ 0) :
    (n.choose k : ℝ) * (k / n : ℝ) ^ k * (l / n : ℝ) ^ l
      = (√(2 * π * (k * l / n)))⁻¹ * exp (stir n - stir k - stir l) := by
  have n0 : n ≠ 0 := by omega
  have kR : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
  have lR : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero l0
  have nR : (n : ℝ) = k + l := by exact_mod_cast nkl
  have np : (0 : ℝ) < n := by rw [nR]; positivity
  have ch : (n.choose k : ℝ) = n ! / (k ! * l !) := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ n by omega)
    rw [mul_assoc, show n - k = l by omega] at this
    rw [eq_div_iff (by positivity)]
    exact_mod_cast this
  have root : √(2 * π * n) / (√(2 * π * k) * √(2 * π * l)) = (√(2 * π * (k * l / n)))⁻¹ := by
    have x : 0 ≤ 2 * π * (k : ℝ) := by have := pi_pos; positivity
    rw [← sqrt_mul x, ← sqrt_div (by have := pi_pos; positivity), ← sqrt_inv]
    congr 1
    have := pi_pos
    field_simp
  have pw : (n : ℝ) ^ n = n ^ k * n ^ l := by rw [← pow_add, ← nkl]
  have ee : exp 1 ^ n = exp 1 ^ k * exp 1 ^ l := by rw [← pow_add, ← nkl]
  rw [ch, factorial_eq n0, factorial_eq k0, factorial_eq l0, exp_sub, exp_sub, ← root]
  have r1 : √(2 * π * k) ≠ 0 := by
    have := pi_pos
    exact (sqrt_pos.mpr (by positivity)).ne'
  have r2 : √(2 * π * l) ≠ 0 := by
    have := pi_pos
    exact (sqrt_pos.mpr (by positivity)).ne'
  simp only [div_pow]
  rw [pw, ee]
  field_simp

lemma stir_one : stir 1 = 1 - log (2 * π) / 2 := by
  have := pi_pos
  rw [stir, Stirling.stirlingSeq_one, log_div (exp_pos _).ne' (by positivity), log_exp,
    log_sqrt (by norm_num), log_sqrt pi_pos.le, log_mul (by norm_num) pi_pos.ne']
  ring

lemma exp_small : exp (166 / 1000) ≤ 13 / 11 := by
  have := exp_bound' (x := 166 / 1000) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  refine this.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  norm_num

lemma stir_one_le : stir 1 ≤ 83 / 1000 := by
  have h : 2 - 166 / 1000 ≤ log (2 * π) := by
    rw [le_log_iff_exp_le (by have := pi_pos; positivity), exp_sub,
      div_le_iff₀ (exp_pos _)]
    have a : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have b := exp_one_lt_d9
    have c := pi_gt_d4
    have d : 1 + 166 / 1000 + (166 / 1000) ^ 2 / 2 + (166 / 1000) ^ 3 / 6
        ≤ exp (166 / 1000) := by
      refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    rw [a]
    calc exp 1 * exp 1 ≤ 2.7182818286 * 2.7182818286 :=
          mul_le_mul b.le b.le (exp_pos _).le (by norm_num)
      _ ≤ 2 * 3.1415 * (1 + 166 / 1000 + (166 / 1000) ^ 2 / 2 + (166 / 1000) ^ 3 / 6) := by
          norm_num
      _ ≤ 2 * π * exp (166 / 1000) := by
          have := pi_pos
          gcongr
  rw [stir_one]
  linarith

/-- The central probability of a reduced vector with integer mean. -/
lemma central_shape {p : ι → ℝ} {k l r : ℕ} {q : ℝ} (h : Shape p k l r q) {m : ℕ}
    (hm : ∑ i, p i = m) :
    1 ≤ law p m * √(2 * π * (∑ i, p i * (1 - p i) + 2 / 11)) := by
  have var : ∑ i, p i * (1 - p i) = r * (q * (1 - q)) := by
    rw [h.sum_eq fun x => x * (1 - x)]
    ring
  have mean : (k : ℝ) + r * q = m := by rw [← h.sum]; exact hm
  rw [var, h.law_eq]
  have two : (1 : ℝ) ≤ 2 * π * (2 / 11) := by
    have := pi_gt_three
    linarith
  rcases Nat.eq_zero_or_pos r with r0 | r0
  · subst r0
    rw [Nat.cast_zero, zero_mul, add_zero] at mean
    have km : k = m := by exact_mod_cast mean
    rw [km]
    simpa using two
  have rR : (0 : ℝ) < r := by exact_mod_cast r0
  obtain ⟨q0, q1⟩ := h.q01 r0.ne'
  have km : k < m := by
    have : (k : ℝ) < m := by
      have := mul_pos rR q0
      linarith
    exact_mod_cast this
  have mr : m < k + r := by
    have : (m : ℝ) < k + r := by
      have := mul_lt_mul_of_pos_left q1 rR
      linarith
    exact_mod_cast this
  rw [ite_eq_left km.le]
  set a := m - k with ha
  set b := r - a with hb
  have a0 : a ≠ 0 := by omega
  have b0 : b ≠ 0 := by omega
  have rab : r = a + b := by omega
  have aR : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero a0
  have bR : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero b0
  have rR' : (r : ℝ) = a + b := by exact_mod_cast rab
  have qa : q = a / r := by
    have : (a : ℝ) = r * q := by
      rw [ha, Nat.cast_sub km.le]
      linarith
    rw [this]
    field_simp
  have qb : 1 - q = b / r := by
    rw [qa, eq_div_iff rR.ne', sub_mul, one_mul, div_mul_cancel₀ _ rR.ne', rR']
    ring
  set s : ℝ := a * b / r with hs
  have s0 : 0 < s := by positivity
  have sv : (r : ℝ) * (q * (1 - q)) = s := by
    rw [qb, qa, hs]
    field_simp
  rw [sv, qb]
  nth_rw 1 [qa]
  rw [binom_mean rab a0 b0, ← hs]
  have key : exp (2 * (stir a + stir b - stir r)) ≤ 1 + 2 / (11 * s) := by
    rcases le_or_gt 1 s with s1 | s1
    · have e : 1 / (12 * (a : ℝ)) + 1 / (12 * b) = 1 / (12 * s) := by
        rw [hs, rR']
        field_simp
        ring
      have le : 2 * (stir a + stir b - stir r) ≤ 1 / s * (1 / 6) := by
        have x := stir_le a0
        have y := stir_le b0
        have z := stir_nonneg (show r ≠ 0 by omega)
        have : 1 / s * (1 / 6) = 2 * (1 / (12 * s)) := by field_simp; ring
        rw [this, ← e]
        linarith
      have t1 : 1 / s ≤ 1 := by rw [div_le_one s0]; exact s1
      have t0 : 0 ≤ 1 / s := by positivity
      have cvx := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 / 6 : ℝ))
        (sub_nonneg.mpr t1) t0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at cvx
      have six : exp (1 / 6) ≤ 13 / 11 := by
        have := exp_bound' (x := 1 / 6) (by norm_num) (by norm_num) (n := 5) (by norm_num)
        refine this.trans ?_
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
      have : 2 / (11 * s) = 1 / s * (13 / 11 - 1) := by field_simp; ring
      rw [this]
      calc exp (2 * (stir a + stir b - stir r)) ≤ exp (1 / s * (1 / 6)) := exp_le_exp.mpr le
        _ ≤ 1 - 1 / s + 1 / s * exp (1 / 6) := cvx
        _ ≤ 1 - 1 / s + 1 / s * (13 / 11) := by gcongr
        _ = 1 + 1 / s * (13 / 11 - 1) := by ring
    · have one : a = 1 ∨ b = 1 := by
        by_contra c
        have a2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
        have b2 : (2 : ℝ) ≤ b := by exact_mod_cast (show 2 ≤ b by omega)
        have : 1 ≤ s := by
          rw [hs, le_div_iff₀ rR, rR']
          nlinarith
        linarith
      have side : ∀ c : ℕ, c ≠ 0 → s = c / (c + 1) →
          exp (2 * (stir 1 + stir c - stir (c + 1))) ≤ 1 + 2 / (11 * s) := by
        intro c c0 sc
        have cR : (1 : ℝ) ≤ c := by exact_mod_cast Nat.pos_of_ne_zero c0
        set u : ℝ := 1 / c with hu
        have u0 : 0 ≤ u := by positivity
        have u1 : u ≤ 1 := by rw [hu, div_le_one (by positivity)]; exact cR
        have rhs : 1 + 2 / (11 * s) = (1 - u) * (13 / 11) + u * (15 / 11) := by
          rw [sc, hu]
          field_simp
          ring
        have chord := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (by norm_num :
          (0 : ℝ) < 13 / 11)) (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 15 / 11))
          (sub_nonneg.mpr u1) u0 (by ring)
        simp only [smul_eq_mul] at chord
        have pos : 0 < 1 + 2 / (11 * s) := by positivity
        rw [← le_log_iff_exp_le pos, rhs]
        refine le_trans ?_ chord
        have d := stir_sub_le c
        have l1 : (166 : ℝ) / 1000 ≤ log (13 / 11) :=
          (le_log_iff_exp_le (by norm_num)).mpr exp_small
        have l2 : (1 : ℝ) / 12 ≤ log (15 / 11) - log (13 / 11) := by
          rw [← log_div (by norm_num) (by norm_num)]
          have := one_sub_inv_le_log_of_pos (x := 15 / 11 / (13 / 11)) (by norm_num)
          norm_num at this ⊢
          linarith
        have small : 1 / (12 * (c : ℝ) * (c + 1)) ≤ u / 24 := by
          rw [hu, div_div]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        have := stir_one_le
        have := mul_le_mul_of_nonneg_left l2 u0
        linarith
      have sab : s = a * b / (a + b) := by rw [hs, rR']
      rcases one with c | c
      · have := side b b0 (by rw [sab, c]; push_cast; ring)
        rwa [rab, c, add_comm 1 b]
      · have := side a a0 (by rw [sab, c]; push_cast; ring)
        rwa [rab, c, add_comm (stir a)]
  have rr : (r : ℝ) = a + b := rR'
  have pos : 0 ≤ 1 + 2 / (11 * s) := by positivity
  have root : √(2 * π * (s + 2 / 11)) = √(2 * π * s) * √(1 + 2 / (11 * s)) := by
    rw [← sqrt_mul (by have := pi_pos; positivity)]
    congr 1
    field_simp
  have e2 : exp (stir a + stir b - stir r) ≤ √(1 + 2 / (11 * s)) := by
    refine le_sqrt_of_sq_le ?_
    rw [← exp_nat_mul]
    exact_mod_cast key
  have q0' : √(2 * π * s) ≠ 0 := by
    have := pi_pos
    exact (sqrt_pos.mpr (by positivity)).ne'
  have inv : exp (stir r - stir a - stir b) = (exp (stir a + stir b - stir r))⁻¹ := by
    rw [← exp_neg]
    congr 1
    ring
  rw [root, inv, show ∀ x y z : ℝ, x⁻¹ * y⁻¹ * (x * z) = (x * x⁻¹) * (y⁻¹ * z) by
    intros; ring, mul_inv_cancel₀ q0', one_mul, le_inv_mul_iff₀ (exp_pos _), mul_one]
  exact e2

/-- `L √w` cannot be minimal at the midpoint of two choices with different `w`. -/
lemma false_of_midpoint {L L1 L2 w w1 w2 : ℝ} (hL : L = (L1 + L2) / 2) (hw : w = (w1 + w2) / 2)
    (ne : w1 ≠ w2) (L0 : 0 < L) (w0 : 0 < w) (w10 : 0 ≤ w1) (w20 : 0 ≤ w2)
    (m1 : L * √(2 * π * w) ≤ L1 * √(2 * π * w1))
    (m2 : L * √(2 * π * w) ≤ L2 * √(2 * π * w2)) : False := by
  have tp : (0 : ℝ) < 2 * π := by have := pi_pos; positivity
  have g : 0 < L * √(2 * π * w) := mul_pos L0 (sqrt_pos.mpr (mul_pos tp w0))
  have a1 : 0 < L1 := pos_of_mul_pos_left (lt_of_lt_of_le g m1) (sqrt_nonneg _)
  have a2 : 0 < L2 := pos_of_mul_pos_left (lt_of_lt_of_le g m2) (sqrt_nonneg _)
  have sq : ∀ A z : ℝ, 0 ≤ z → (A * √(2 * π * z)) ^ 2 = 2 * π * (A ^ 2 * z) := by
    intro A z z0
    rw [mul_pow, sq_sqrt (mul_nonneg tp.le z0)]
    ring
  have s1 := pow_le_pow_left₀ g.le m1 2
  have s2 := pow_le_pow_left₀ g.le m2 2
  rw [sq _ _ w0.le, sq _ _ w10] at s1
  rw [sq _ _ w0.le, sq _ _ w20] at s2
  have t1 : L ^ 2 * w ≤ L1 ^ 2 * w1 := le_of_mul_le_mul_left s1 tp
  have t2 : L ^ 2 * w ≤ L2 ^ 2 * w2 := le_of_mul_le_mul_left s2 tp
  have b0 : 0 ≤ L ^ 2 * w := mul_nonneg (sq_nonneg _) w0.le
  have prod : (L ^ 2 * w) * (L ^ 2 * w) ≤ (L1 ^ 2 * w1) * (L2 ^ 2 * w2) :=
    mul_le_mul t1 t2 b0 (le_trans b0 t1)
  have am : L1 * L2 ≤ L ^ 2 := by
    rw [hL]
    nlinarith [sq_nonneg (L1 - L2)]
  have wm : w1 * w2 < w ^ 2 := by
    rw [hw]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
  have p : 0 < (L1 * L2) ^ 2 := pow_pos (mul_pos a1 a2) 2
  have strict : (L1 * L2) ^ 2 * (w1 * w2) < (L ^ 2) ^ 2 * w ^ 2 :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left wm p) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_pos a1 a2).le am 2) (sq_nonneg _))
  have e1 : (L ^ 2 * w) * (L ^ 2 * w) = (L ^ 2) ^ 2 * w ^ 2 := by ring
  have e2 : (L1 ^ 2 * w1) * (L2 ^ 2 * w2) = (L1 * L2) ^ 2 * (w1 * w2) := by ring
  rw [e1, e2] at prod
  exact absurd prod (not_le.mpr strict)

/-- **The central probability.** -/
theorem central {p : ι → ℝ} (cube : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {m : ℕ}
    (hm : ∑ i, p i = m) :
    1 ≤ law p m * √(2 * π * (∑ i, p i * (1 - p i) + 2 / 11)) := by
  set K : Set (ι → ℝ) := {q | (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) ∧ ∑ i, q i = m} with hK
  set f : (ι → ℝ) → ℝ := fun q => law q m * √(2 * π * (∑ i, q i * (1 - q i) + 2 / 11)) with hf
  have Kc : IsCompact K := by
    have e : K = (Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1) ∩ {q | ∑ i, q i = (m : ℝ)} := by
      ext q
      simp only [Set.mem_inter_iff, Set.mem_univ_pi]
      rfl
    rw [e]
    exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
      (isClosed_eq (f := fun q : ι → ℝ => ∑ i, q i) (by fun_prop) continuous_const)
  have fc : Continuous f := by
    have : Continuous fun q : ι → ℝ => law q m := by
      unfold law wt
      fun_prop
    rw [hf]
    fun_prop
  obtain ⟨x, hx, xm⟩ := Kc.exists_isMinOn ⟨p, cube, hm⟩ fc.continuousOn
  refine le_trans ?_ (xm (show p ∈ K from ⟨cube, hm⟩))
  have red : Reduced x := by
    intro a b ha hb
    by_contra ne
    have ab : a ≠ b := fun c => ne (by rw [c])
    obtain ⟨u, v, u', v', s1, s2, mid, dif, c1, c2⟩ := pair_move ab hx.1 ha hb ne
    have feas : ∀ c d : ℝ, c + d = x a + x b → (∀ i, pair x a b c d i ∈ Set.Icc (0 : ℝ) 1) →
        pair x a b c d ∈ K := by
      intro c d cd cube'
      refine ⟨cube', ?_⟩
      have a1 := sum_pair_eq x ab c d id
      have a2 := sum_split x ab id
      simp only [id] at a1 a2
      rw [a1, cd, ← a2]
      exact hx.2
    obtain ⟨α, β, law_eq⟩ := law_pair x ab (x a + x b) m
    set V := ∑ i ∈ ({a, b} : Finset ι)ᶜ, x i * (1 - x i) with hV
    set c := x a + x b - (x a + x b) ^ 2 + V + 2 / 11 with hc
    have varP : ∀ c' d : ℝ, c' + d = x a + x b →
        ∑ i, pair x a b c' d i * (1 - pair x a b c' d i) + 2 / 11 = c + 2 * (c' * d) := by
      intro c' d cd
      rw [sum_pair_eq x ab c' d fun z => z * (1 - z), ← hV, hc, ← cd]
      ring
    have lawx : law x m = α + β * (x a * x b) := by
      have := law_eq (x a) (x b) rfl
      rwa [pair_self] at this
    have varx : ∑ i, x i * (1 - x i) + 2 / 11 = c + 2 * (x a * x b) := by
      have := varP (x a) (x b) rfl
      rwa [pair_self] at this
    have m1 := xm (feas u v s1 c1)
    have m2 := xm (feas u' v' s2 c2)
    have L0 : 0 < law x m := law_mean_pos hx.1 hx.2
    have Wpos : ∀ q : ι → ℝ, (∀ i, q i ∈ Set.Icc (0 : ℝ) 1) →
        0 < ∑ i, q i * (1 - q i) + 2 / 11 := by
      intro q cq
      have : 0 ≤ ∑ i, q i * (1 - q i) := sum_nonneg fun i _ =>
        mul_nonneg (cq i).1 (sub_nonneg.mpr (cq i).2)
      linarith
    have w0 := Wpos x hx.1
    have w1 := Wpos _ c1
    have w2 := Wpos _ c2
    have l1 := law_nonneg c1 m
    have l2 := law_nonneg c2 m
    change f x ≤ f (pair x a b u v) at m1
    change f x ≤ f (pair x a b u' v') at m2
    simp only [hf] at m1 m2
    rw [law_eq u v s1, varx, varP u v s1] at m1
    rw [law_eq u' v' s2, varx, varP u' v' s2] at m2
    rw [lawx] at L0 m1 m2
    rw [law_eq u v s1] at l1
    rw [law_eq u' v' s2] at l2
    rw [varx] at w0
    rw [varP u v s1] at w1
    rw [varP u' v' s2] at w2
    refine false_of_midpoint (L := α + β * (x a * x b)) (L1 := α + β * (u * v))
      (L2 := α + β * (u' * v')) (w := c + 2 * (x a * x b)) (w1 := c + 2 * (u * v))
      (w2 := c + 2 * (u' * v')) (by linear_combination (-β / 2) * mid)
      (by linear_combination -mid) (fun e => dif (by linarith)) L0 w0 w1.le w2.le m1 m2
  obtain ⟨k, l, r, q, h⟩ := exists_shape hx.1 red
  exact central_shape h hx.2

/-! ## The largest binomial atom -/

/-- Robbins' lower bound for the Stirling remainder. -/
lemma stir_ge {m : ℕ} (hm : m ≠ 0) : 1 / (12 * (m : ℝ) + 1) ≤ stir m := by
  set f : ℕ → ℝ := fun k => stir (k + 1) - 1 / (12 * ((k : ℝ) + 1) + 1) with hf
  have anti : Antitone f := by
    refine antitone_nat_of_succ_le fun k => ?_
    have hs := Stirling.log_stirlingSeq_sdiff_hasSum k
    have first := hs.summable.le_tsum 0 fun j _ => by positivity
    rw [hs.tsum_eq] at first
    have d : stir (k + 1) - stir (k + 2)
        = log (Stirling.stirlingSeq (k + 1)) - log (Stirling.stirlingSeq (k + 2)) := by
      unfold stir
      ring
    rw [← d] at first
    norm_num at first
    have c : 1 / (12 * ((k : ℝ) + 1) + 1) - 1 / (12 * (((k + 1 : ℕ) : ℝ) + 1) + 1)
        ≤ ((2 * ((k : ℝ) + 1) + 1) ^ 2)⁻¹ / 3 := by
      push_cast
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      rw [div_sub_div _ _ (by positivity) (by positivity), inv_eq_one_div, div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have : 1 / (3 : ℝ) * ((2 * ((k : ℝ) + 1) + 1) ^ 2)⁻¹
        = ((2 * ((k : ℝ) + 1) + 1) ^ 2)⁻¹ / 3 := by ring
    simp only [hf]
    have : ((2 * ((k : ℝ) + 1) + 1) ^ 2)⁻¹ / 3 ≤ stir (k + 1) - stir (k + 2) := by
      refine le_trans (le_of_eq ?_) first
      ring
    rw [show k + 1 + 1 = k + 2 from rfl]
    linarith
  have lim : Filter.Tendsto f Filter.atTop (nhds 0) := by
    have a := tendsto_stir.comp (Filter.tendsto_add_atTop_nat 1)
    have b : Filter.Tendsto (fun k : ℕ => 1 / (12 * ((k : ℝ) + 1) + 1)) Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => by positivity) (fun k => ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have := a.sub b
    rwa [sub_zero] at this
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have := anti.le_of_tendsto lim k
  simp only [hf] at this
  push_cast
  linarith

lemma stir_one_ge : 79 / 1000 ≤ stir 1 := by
  have h : log (2 * π) ≤ 2 - 158 / 1000 := by
    rw [log_le_iff_le_exp (by have := pi_pos; positivity), exp_sub,
      le_div_iff₀ (exp_pos _)]
    have a : exp 2 = exp 1 * exp 1 := by rw [← exp_add]; norm_num
    have b := exp_one_gt_d9
    have c := pi_lt_d4
    have d : exp (158 / 1000) ≤ 11712 / 10000 := by
      have := exp_bound' (x := 158 / 1000) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      refine this.trans ?_
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      norm_num
    rw [a]
    calc 2 * π * exp (158 / 1000) ≤ 2 * 3.1416 * (11712 / 10000) :=
          mul_le_mul (by linarith) d (exp_pos _).le (by norm_num)
      _ ≤ 2.7182818283 * 2.7182818283 := by norm_num
      _ ≤ exp 1 * exp 1 := mul_le_mul b.le b.le (by norm_num) (exp_pos _).le
  rw [stir_one]
  linarith

/-- `(m + 1/2) log (1 + 1/(2m))` is at most `1/2 + 1/(8m)`. -/
lemma half_log_le {x : ℝ} (x1 : 1 ≤ x) :
    (x + 1 / 2) * log (1 + 1 / (2 * x)) ≤ 1 / 2 + 1 / (8 * x) := by
  have x0 : 0 < x := by linarith
  set z := 1 / (2 * x) with hz
  have z0 : 0 ≤ z := by positivity
  have l : log (1 + z) ≤ z - z ^ 2 / (2 * (1 + z)) := by
    have := self_le_sinh_iff.mpr (log_nonneg (by linarith : (1 : ℝ) ≤ 1 + z))
    rw [sinh_log (by linarith)] at this
    refine this.trans (le_of_eq ?_)
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left l (by linarith)).trans (le_of_eq ?_)
  rw [hz]
  field_simp
  ring

end GyiresRankTwo
