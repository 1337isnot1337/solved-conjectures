import Conjectures.GyiresRankTwo.Counts

/-!
# The largest binomial atom and the two count estimates
-/

namespace GyiresRankTwo

open Real Finset Polynomial
open scoped Nat

/-- The binomial atom `C(n,j) p^j (1-p)^(n-j)`. -/
noncomputable def bin (n : ℕ) (p : ℝ) (j : ℕ) : ℝ := n.choose j * p ^ j * (1 - p) ^ (n - j)

lemma bin_pos {n j : ℕ} {p : ℝ} (p0 : 0 < p) (p1 : p < 1) (j_le : j ≤ n) : 0 < bin n p j := by
  have := Nat.choose_pos j_le
  have : 0 < 1 - p := by linarith
  unfold bin
  positivity

/-- The interior case of the peak estimate. -/
lemma peak_inner {n k l : ℕ} (nkl : n = k + l) (n16 : 16 ≤ n) (k1 : 1 ≤ k) (kl : k ≤ l)
    {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) (pq : p + q = 1) :
    (n.choose k : ℝ) * p ^ k * q ^ l * √(2 * π * (n * p * q)) ≤ 103 / 100 := by
  have l1 : 1 ≤ l := le_trans k1 kl
  have kR : (1 : ℝ) ≤ k := by exact_mod_cast k1
  have lR : (1 : ℝ) ≤ l := by exact_mod_cast l1
  have nR : (n : ℝ) = k + l := by exact_mod_cast nkl
  have nR16 : (16 : ℝ) ≤ n := by exact_mod_cast n16
  have k0 : (0 : ℝ) < k := by linarith
  have l0 : (0 : ℝ) < l := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  set A : ℝ := k + 1 / 2 with hA
  set B : ℝ := l + 1 / 2 with hB
  set ph : ℝ := k / n with hph
  set qh : ℝ := l / n with hqh
  have ph0 : 0 < ph := by positivity
  have qh0 : 0 < qh := by positivity
  set u := p / ph with hu
  set v := q / qh with hv
  have u0 : 0 < u := by positivity
  have v0 : 0 < v := by positivity
  have rewrite : (n.choose k : ℝ) * p ^ k * q ^ l * √(2 * π * (n * p * q))
      = exp (stir n - stir k - stir l + A * log u + B * log v) := by
    have pe : p = ph * u := by rw [hu]; field_simp
    have qe : q = qh * v := by rw [hv]; field_simp
    have bm := binom_mean nkl (k := k) (l := l) (by omega) (by omega)
    rw [← hph, ← hqh] at bm
    have var : (n : ℝ) * p * q = (k * l / n) * (u * v) := by
      rw [pe, qe, hph, hqh]
      field_simp
    have half : ∀ w : ℝ, 0 < w → ∀ m : ℕ, w ^ m * √w = exp ((m + 1 / 2) * log w) := by
      intro w w0 m
      rw [add_mul, exp_add, exp_nat_mul, exp_log w0, sqrt_eq_rpow, rpow_def_of_pos w0,
        mul_comm (log w)]
    have tp : (0 : ℝ) ≤ 2 * π * (k * l / n) := by have := pi_pos; positivity
    have root : √(2 * π * (n * p * q)) = √(2 * π * (k * l / n)) * (√u * √v) := by
      rw [var, ← mul_assoc, sqrt_mul tp, sqrt_mul u0.le]
    have ne : √(2 * π * (k * l / n)) ≠ 0 := by
      have := pi_pos
      exact (sqrt_pos.mpr (by positivity)).ne'
    have eA : u ^ k * √u = exp (A * log u) := half u u0 k
    have eB : v ^ l * √v = exp (B * log v) := half v v0 l
    rw [root, exp_add, exp_add, ← eA, ← eB]
    nth_rw 1 [pe]
    nth_rw 1 [qe]
    rw [mul_pow, mul_pow]
    have : (n.choose k : ℝ) * (ph ^ k * u ^ k) * (qh ^ l * v ^ l)
        * (√(2 * π * (k * l / n)) * (√u * √v))
        = (n.choose k * ph ^ k * qh ^ l) * √(2 * π * (k * l / n))
          * (u ^ k * √u) * (v ^ l * √v) := by ring
    rw [this, bm]
    field_simp
  rw [rewrite]
  -- the maximum over `p`
  set ps : ℝ := A / (n + 1) with hps
  set qs : ℝ := B / (n + 1) with hqs
  have ps0 : 0 < ps := by positivity
  have qs0 : 0 < qs := by positivity
  have AB : A + B = n + 1 := by rw [hA, hB, nR]; ring
  have tangent : A * log u + B * log v ≤ A * log (ps / ph) + B * log (qs / qh) := by
    have one : ∀ w ws wh : ℝ, 0 < w → 0 < ws → 0 < wh →
        log (w / wh) ≤ log (ws / wh) + (w / ws - 1) := by
      intro w ws wh w0 ws0 wh0
      have := log_le_sub_one_of_pos (div_pos w0 ws0)
      rw [log_div w0.ne' ws0.ne'] at this
      rw [log_div w0.ne' wh0.ne', log_div ws0.ne' wh0.ne']
      linarith
    have a := mul_le_mul_of_nonneg_left (one p ps ph p0 ps0 ph0) (show 0 ≤ A by positivity)
    have b := mul_le_mul_of_nonneg_left (one q qs qh q0 qs0 qh0) (show 0 ≤ B by positivity)
    have z : A * (p / ps - 1) + B * (q / qs - 1) = 0 := by
      have e1 : A * (p / ps) = p * (n + 1) := by
        rw [hps]
        have : A ≠ 0 := by positivity
        field_simp
      have e2 : B * (q / qs) = q * (n + 1) := by
        rw [hqs]
        have : B ≠ 0 := by positivity
        field_simp
      linear_combination e1 + e2 + (n + 1 : ℝ) * pq - AB
    rw [← hu] at a
    rw [← hv] at b
    linarith
  have ratio : A * log (ps / ph) + B * log (qs / qh)
      = A * log (1 + 1 / (2 * k)) + B * log (1 + 1 / (2 * l)) - (n + 1) * log (1 + 1 / n) := by
    have e1 : ps / ph = (1 + 1 / (2 * k)) / (1 + 1 / n) := by
      rw [hps, hph, hA]
      field_simp
    have e2 : qs / qh = (1 + 1 / (2 * l)) / (1 + 1 / n) := by
      rw [hqs, hqh, hB]
      field_simp
    rw [e1, e2, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
      ← AB]
    ring
  have den : 1 + 1 / (2 * (n : ℝ) + 1) ≤ (n + 1) * log (1 + 1 / n) := by
    have := le_log_one_add_of_nonneg (x := 1 / (n : ℝ)) (by positivity)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (by positivity))
    have : (1 : ℝ) + 2 * n ≠ 0 := by positivity
    have : (2 : ℝ) * n + 1 ≠ 0 := by positivity
    field_simp
    ring
  have large : B * log (1 + 1 / (2 * l)) - 1 / 2 - stir l
      ≤ 1 / (2 * (n : ℝ) + 1) - 1 / (12 * n) := by
    have a := half_log_le lR
    rw [← hB] at a
    have b := stir_ge (show l ≠ 0 by omega)
    have half : (n : ℝ) ≤ 2 * l := by
      have : n ≤ 2 * l := by omega
      exact_mod_cast this
    have c : 1 / (8 * (l : ℝ)) - 1 / (12 * l + 1) ≤ 10 / 104 / n := by
      have d : 1 / (13 * (l : ℝ)) ≤ 1 / (12 * l + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have e : 1 / (8 * (l : ℝ)) - 1 / (13 * l) = 5 / 104 / l := by field_simp; ring
      have f : 5 / 104 / (l : ℝ) ≤ 10 / 104 / n := by
        rw [div_le_div_iff₀ l0 n0]
        linarith
      linarith
    have d : 10 / 104 / (n : ℝ) ≤ 1 / (2 * n + 1) - 1 / (12 * n) := by
      have e : 16 / 33 / (n : ℝ) ≤ 1 / (2 * n + 1) := by
        rw [div_le_div_iff₀ n0 (by positivity)]
        linarith
      have f : 1 / (12 * (n : ℝ)) = 1 / 12 / n := by field_simp
      have g : 10 / 104 / (n : ℝ) ≤ 16 / 33 / n - 1 / 12 / n := by
        rw [← sub_div]
        exact div_le_div_of_nonneg_right (by norm_num) n0.le
      linarith
    linarith
  have small : A * log (1 + 1 / (2 * k)) - 1 / 2 - stir k ≤ 2925 / 100000 := by
    rcases (show k = 1 ∨ 2 ≤ k by omega) with h | h
    · have A1 : A = 3 / 2 := by rw [hA, h]; norm_num
      have L : log (1 + 1 / (2 * (k : ℝ))) ≤ 4055 / 10000 := by
        rw [h, log_le_iff_le_exp (by norm_num)]
        refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 7)
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
      have := stir_one_ge
      rw [A1, h]
      rw [h] at L
      linarith
    · have a := half_log_le kR
      rw [← hA] at a
      have b := stir_ge (show k ≠ 0 by omega)
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast h
      have c : 1 / (8 * (k : ℝ)) - 1 / (12 * k + 1) ≤ 225 / 10000 := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  have rn := stir_le (show n ≠ 0 by omega)
  have fin : exp (2925 / 100000) ≤ 103 / 100 := by
    have := exp_bound' (x := 2925 / 100000) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    norm_num
  refine le_trans (exp_le_exp.mpr ?_) fin
  linarith

/-- The endpoint `j = 0`. -/
lemma peak_end {n : ℕ} {t p : ℝ} (t0 : 427 / 500 ≤ t) (tn : t = n * p) (p0 : 0 ≤ p)
    (p1 : p ≤ 1) : (1 - p) ^ n * √(2 * π * (n * p * (1 - p))) ≤ 103 / 100 := by
  have tpos : 0 < t := by linarith
  have a : (1 - p) ^ n ≤ exp (-t) := by
    have : 1 - p ≤ exp (-p) := by
      have := add_one_le_exp (-p)
      linarith
    refine (pow_le_pow_left₀ (by linarith) this n).trans_eq ?_
    rw [← exp_nat_mul, tn]
    ring_nf
  have b : √(2 * π * (n * p * (1 - p))) ≤ √(2 * π * t) := by
    refine sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by have := pi_pos; positivity))
    rw [tn]
    exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) p0) (by linarith)
  have c : exp (-t) * √(2 * π * t) ≤ 103 / 100 := by
    have sq : (exp (-t) * √(2 * π * t)) ^ 2 ≤ (103 / 100) ^ 2 := by
      rw [mul_pow, sq_sqrt (by have := pi_pos; positivity), ← exp_nat_mul,
        show ((2 : ℕ) : ℝ) * -t = -(2 * t) by push_cast; ring, exp_neg,
        inv_mul_le_iff₀ (exp_pos _)]
      have e1 : (55 : ℝ) / 10 ≤ exp (1708 / 1000) := by
        have x : exp (1708 / 1000) = exp 1 * exp (708 / 1000) := by rw [← exp_add]; norm_num
        have y : (2025 : ℝ) / 1000 ≤ exp (708 / 1000) := by
          refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
          norm_num
        have z := exp_one_gt_d9
        rw [x]
        calc (55 : ℝ) / 10 ≤ 2.7182818283 * (2025 / 1000) := by norm_num
          _ ≤ exp 1 * exp (708 / 1000) := mul_le_mul z.le y (by norm_num) (exp_pos _).le
      have e2 : (55 : ℝ) / 10 * (1 + (2 * t - 1708 / 1000)) ≤ exp (2 * t) := by
        have x : exp (2 * t) = exp (1708 / 1000) * exp (2 * t - 1708 / 1000) := by
          rw [← exp_add]
          ring_nf
        have y := add_one_le_exp (2 * t - 1708 / 1000)
        rw [x]
        exact mul_le_mul e1 (by linarith) (by linarith) (exp_pos _).le
      have := pi_lt_d4
      have := mul_le_mul_of_nonneg_right this.le tpos.le
      nlinarith
    exact (sq_le_sq₀ (mul_nonneg (exp_pos _).le (sqrt_nonneg _)) (by norm_num)).mp sq
  exact le_trans (mul_le_mul a b (sqrt_nonneg _) (exp_pos _).le) c

/-- **The binomial peak.** -/
theorem peak {n : ℕ} (n16 : 16 ≤ n) {t p : ℝ} (t0 : 427 / 500 ≤ t) (tn : t = n * p)
    (p1 : p ≤ 1 / 2) {j : ℕ} (jn : j ≤ n) :
    bin n p j * √(2 * π * (n * p * (1 - p))) ≤ 103 / 100 := by
  have n0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have p0 : 0 < p := by
    have : 0 < n * p := by rw [← tn]; linarith
    exact pos_of_mul_pos_right this n0.le
  have q0 : 0 < 1 - p := by linarith
  unfold bin
  rcases (show j = 0 ∨ j = n ∨ (1 ≤ j ∧ j < n) by omega) with h | h | ⟨h1, h2⟩
  · rw [h, Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, one_mul, Nat.sub_zero]
    exact peak_end t0 tn p0.le (by linarith)
  · rw [h, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, one_mul, mul_one]
    refine le_trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ p0.le (by linarith : p ≤ 1 - p) n) (sqrt_nonneg _)) ?_
    exact peak_end t0 tn p0.le (by linarith)
  rcases le_or_gt j (n - j) with le | lt
  · exact peak_inner (k := j) (l := n - j) (by omega) n16 h1 le p0 q0 (by ring)
  · have := peak_inner (k := n - j) (l := j) (by omega) n16 (by omega) lt.le q0 p0 (by ring)
    rw [Nat.choose_symm jn] at this
    rw [show (n : ℝ) * p * (1 - p) = n * (1 - p) * p by ring]
    linarith

/-! ## Moments of the counts -/

section Moments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_wt_subset (p : ι → ℝ) (T : Finset ι) :
    ∑ S : Finset ι, wt p S * (if T ⊆ S then 1 else 0) = ∏ i ∈ T, p i := by
  set g : ι → ℝ := fun i => if i ∈ T then 0 else 1 - p i with hg
  have total : ∏ i, (p i + g i) = ∏ i ∈ T, p i := by
    have : ∀ i, p i + g i = if i ∈ T then p i else 1 := by
      intro i
      simp only [hg]
      split <;> ring
    simp_rw [this]
    rw [prod_ite_mem, univ_inter]
  rw [← total, prod_add, powerset_univ]
  refine sum_congr rfl fun S _ => ?_
  rw [wt, ← compl_eq_univ_sdiff]
  split
  · next h =>
    rw [mul_one]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    simp only [hg]
    rw [ite_eq_right fun c => mem_compl.mp hi (h c)]
  · next h =>
    obtain ⟨i, iT, iS⟩ := not_subset.mp h
    have z : ∏ i ∈ Sᶜ, g i = 0 :=
      prod_eq_zero (mem_compl.mpr iS) (by simp only [hg]; rw [ite_eq_left iT])
    rw [z, mul_zero, mul_zero]

/-- The second moment of the count about `c`. -/
lemma moment_two (p : ι → ℝ) (c : ℝ) :
    ∑ S : Finset ι, wt p S * ((S.card : ℝ) - c) ^ 2
      = ∑ i, p i * (1 - p i) + (∑ i, p i - c) ^ 2 := by
  have card : ∀ S : Finset ι, (S.card : ℝ) = ∑ i, if {i} ⊆ S then (1 : ℝ) else 0 := by
    intro S
    simp only [singleton_subset_iff]
    rw [sum_ite_mem, univ_inter]
    simp
  have first : ∑ S : Finset ι, wt p S * (S.card : ℝ) = ∑ i, p i := by
    simp_rw [card, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_wt_subset, prod_singleton]
  have pairs : ∀ i j : ι, ∑ S : Finset ι,
      wt p S * ((if {i} ⊆ S then (1 : ℝ) else 0) * (if {j} ⊆ S then 1 else 0))
        = p i * p j + if i = j then p i * (1 - p i) else 0 := by
    intro i j
    have e : ∀ S : Finset ι, (if {i} ⊆ S then (1 : ℝ) else 0) * (if {j} ⊆ S then 1 else 0)
        = if {i, j} ⊆ S then 1 else 0 := by
      intro S
      simp only [singleton_subset_iff, insert_subset_iff, ite_and]
      split <;> simp
    simp_rw [e, sum_wt_subset]
    by_cases h : i = j
    · subst h
      rw [ite_eq_left rfl, pair_eq_singleton, prod_singleton]
      ring
    · rw [ite_eq_right h, Finset.prod_pair h, add_zero]
  have second : ∑ S : Finset ι, wt p S * (S.card : ℝ) ^ 2
      = (∑ i, p i) ^ 2 + ∑ i, p i * (1 - p i) := by
    have : ∀ S : Finset ι, wt p S * (S.card : ℝ) ^ 2 = ∑ i, ∑ j,
        wt p S * ((if {i} ⊆ S then (1 : ℝ) else 0) * (if {j} ⊆ S then 1 else 0)) := by
      intro S
      rw [card S, pow_two, sum_mul_sum, mul_sum]
      simp_rw [mul_sum]
    simp_rw [this]
    rw [sum_comm, pow_two, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    simp_rw [pairs]
    rw [sum_add_distrib, sum_ite_eq]
    simp
  have e : ∀ S : Finset ι, wt p S * ((S.card : ℝ) - c) ^ 2
      = wt p S * (S.card : ℝ) ^ 2 - 2 * c * (wt p S * S.card) + c ^ 2 * wt p S := by
    intro S
    ring
  simp_rw [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, first, second, sum_powerset_wt]
  ring

/-- Missing the integer `j` costs at most the second moment about `j`. -/
lemma law_ge {p : ι → ℝ} (cube : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    1 - (∑ i, p i * (1 - p i) + (∑ i, p i - j) ^ 2) ≤ law p j := by
  have e : law p j = ∑ S : Finset ι, wt p S * (if S.card = j then 1 else 0) := by
    rw [law]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext S
    simp [mem_powersetCard]
  rw [← moment_two, sub_le_iff_le_add, e, ← sum_add_distrib]
  nth_rw 1 [← sum_powerset_wt p]
  refine sum_le_sum fun S _ => ?_
  have w := wt_nonneg cube S
  split
  · next h =>
    have := mul_nonneg w (sq_nonneg ((S.card : ℝ) - j))
    linarith
  · next h =>
    have : 1 ≤ ((S.card : ℝ) - j) ^ 2 := by
      rcases Nat.lt_or_gt_of_ne h with c | c
      · have : (S.card : ℝ) + 1 ≤ j := by exact_mod_cast c
        nlinarith
      · have : (j : ℝ) + 1 ≤ S.card := by exact_mod_cast c
        nlinarith
    have := mul_le_mul_of_nonneg_left this w
    linarith

/-- An integer valued variable with mean between `f` and `f+1` has some variance. -/
lemma var_ge {p : ι → ℝ} (cube : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (f : ℕ) :
    (∑ i, p i - f) * (1 - (∑ i, p i - f)) ≤ ∑ i, p i * (1 - p i) := by
  have nn : 0 ≤ ∑ S : Finset ι, wt p S * (((S.card : ℝ) - f) * ((S.card : ℝ) - (f + 1))) := by
    refine sum_nonneg fun S _ => mul_nonneg (wt_nonneg cube S) ?_
    rcases le_or_gt S.card f with h | h
    · have : (S.card : ℝ) ≤ f := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (f : ℝ) + 1 ≤ S.card := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  have e : ∀ S : Finset ι, wt p S * (((S.card : ℝ) - f) * ((S.card : ℝ) - (f + 1)))
      = wt p S * ((S.card : ℝ) - (f + 1 / 2)) ^ 2 - 1 / 4 * wt p S := by
    intro S
    ring
  simp_rw [e] at nn
  rw [sum_sub_distrib, moment_two, ← mul_sum, sum_powerset_wt] at nn
  nlinarith

/-- The other count `n - |S|` for the complementary parameters. -/
lemma law_compl (p : ι → ℝ) {m : ℕ} (hm : m ≤ Fintype.card ι) :
    law (fun i => 1 - p i) (Fintype.card ι - m) = law p m := by
  unfold law
  refine sum_nbij' compl compl (fun S hS => ?_) (fun S hS => ?_) (fun S _ => compl_compl S)
    (fun S _ => compl_compl S) fun S _ => ?_
  · rw [mem_powersetCard] at *
    refine ⟨subset_univ _, ?_⟩
    rw [card_compl, hS.2]
    omega
  · rw [mem_powersetCard] at *
    refine ⟨subset_univ _, ?_⟩
    rw [card_compl, hS.2]
  · unfold wt
    rw [compl_compl, mul_comm]
    simp only [sub_sub_cancel]

/-- The two counts agree with at least the central probability of `X + n - Y`. -/
lemma agree_ge {x y : ι → ℝ} (cx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1)
    (cy : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1) (xy : ∑ i, x i = ∑ i, y i) :
    1 ≤ (∑ j ∈ range (Fintype.card ι + 1), law x j * law y j)
      * √(2 * π * (∑ i, x i * (1 - x i) + ∑ i, y i * (1 - y i) + 2 / 11)) := by
  set z : ι ⊕ ι → ℝ := Sum.elim x fun i => 1 - y i with hz
  have cube : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := by
    rintro (i | i)
    · exact cx i
    · exact ⟨sub_nonneg.mpr (cy i).2, sub_le_self _ (cy i).1⟩
  have mean : ∑ i, z i = (Fintype.card ι : ℕ) := by
    rw [Fintype.sum_sum_type]
    simp only [hz, Sum.elim_inl, Sum.elim_inr]
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, xy]
    ring
  have var : ∑ i, z i * (1 - z i) = ∑ i, x i * (1 - x i) + ∑ i, y i * (1 - y i) := by
    rw [Fintype.sum_sum_type]
    simp only [hz, Sum.elim_inl, Sum.elim_inr, sub_sub_cancel, mul_comm (1 - y _)]
  have atom : law z (Fintype.card ι)
      = ∑ j ∈ range (Fintype.card ι + 1), law x j * law y j := by
    have prod : lawPoly z = lawPoly x * lawPoly fun i => 1 - y i := by
      unfold lawPoly
      rw [Fintype.prod_sum_type]
      rfl
    rw [← coeff_lawPoly, prod, coeff_mul,
      Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [coeff_lawPoly, coeff_lawPoly, law_compl y (by omega)]
  have := central cube mean
  rwa [atom, var] at this

end Moments

/-! ## The ratio of a reduced law to the binomial law -/

lemma bin_succ {n i : ℕ} (p : ℝ) (h : i < n) :
    bin n p (i + 1) * ((i + 1) * (1 - p)) = bin n p i * ((n - i : ℕ) * p) := by
  have c : (n.choose (i + 1) : ℝ) * (i + 1) = n.choose i * (n - i : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq n i
  unfold bin
  have e : n - i = (n - (i + 1)) + 1 := by omega
  rw [pow_succ, show (1 - p) ^ (n - i) = (1 - p) ^ (n - (i + 1)) * (1 - p) by
    rw [← pow_succ, ← e]]
  linear_combination (p ^ i * p * (1 - p) ^ (n - (i + 1)) * (1 - p)) * c

section Ratio

variable {n k l r : ℕ} {q t p : ℝ} {x : Fin n → ℝ}

lemma law_step (h : Shape x k l r q) {m : ℕ} (hm : m < r) :
    law x (k + m + 1) * ((m + 1) * (1 - q)) = law x (k + m) * ((r - m : ℕ) * q) := by
  have c : (r.choose (m + 1) : ℝ) * (m + 1) = r.choose m * (r - m : ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq r m
  rw [h.law_eq, h.law_eq, ite_eq_left (by omega), ite_eq_left (by omega),
    show k + m + 1 - k = m + 1 by omega, show k + m - k = m by omega]
  have e : r - m = (r - (m + 1)) + 1 := by omega
  rw [pow_succ, show (1 - q) ^ (r - m) = (1 - q) ^ (r - (m + 1)) * (1 - q) by
    rw [← pow_succ, ← e]]
  linear_combination (q ^ m * q * (1 - q) ^ (r - (m + 1)) * (1 - q)) * c

lemma law_out (h : Shape x k l r q) {i : ℕ} (hi : i < k ∨ k + r < i) : law x i = 0 := by
  rw [h.law_eq]
  rcases hi with c | c
  · rw [ite_eq_right (by omega)]
  · rw [ite_eq_left (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

variable (h : Shape x k l r q) (cube : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) (ht : ∑ i, x i = t)
  (tp : t = n * p) (p0 : 0 < p) (p1 : p < 1)

include h cube ht tp p0 p1

/-- The ratio of the law to the binomial law decreases after the mean and increases before. -/
lemma ratio_mono {i : ℕ} (hin : i < n) :
    (t ≤ i → law x (i + 1) * bin n p i ≤ law x i * bin n p (i + 1)) ∧
      ((i : ℝ) + 1 ≤ t → law x i * bin n p (i + 1) ≤ law x (i + 1) * bin n p i) := by
  have Ln : ∀ j, 0 ≤ law x j := law_nonneg cube
  have Bp : ∀ j, j ≤ n → 0 < bin n p j := fun j hj => bin_pos p0 p1 hj
  have tq : t = k + r * q := by rw [← ht, h.sum]
  have nkl : k + l + r = n := by simpa using h.card
  have q01 : r ≠ 0 → 0 < q ∧ q < 1 := fun c => h.q01 c
  have n0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have t0 : 0 < t := by rw [tp]; positivity
  have tn : t < n := by
    rw [tp]
    exact mul_lt_of_lt_one_right n0 p1
  have rq0 : 0 ≤ (r : ℝ) * q := by
    rcases Nat.eq_zero_or_pos r with c | c
    · simp [c]
    · exact mul_nonneg (Nat.cast_nonneg _) (q01 c.ne').1.le
  have rq1 : (r : ℝ) * q ≤ r := by
    rcases Nat.eq_zero_or_pos r with c | c
    · simp [c]
    · exact mul_le_of_le_one_right (Nat.cast_nonneg _) (q01 c.ne').2.le
  have kt : (k : ℝ) ≤ t := by linarith
  have tkr : t ≤ k + r := by linarith
  have bs := bin_succ (n := n) (i := i) p hin
  have nil : ((n - i : ℕ) : ℝ) = n - i := by rw [Nat.cast_sub hin.le]
  rw [nil] at bs
  have pn : p = t / n := by rw [tp]; field_simp
  -- one step of each law, as identities in the deviations from the mean
  have main : ∀ m : ℕ, i = k + m → m < r →
      (law x (i + 1) * ((m + 1) * (r - r * q)) = law x i * ((r - m) * (r * q))) ∧
      (bin n p (i + 1) * ((i + 1) * (n - t)) = bin n p i * ((n - i) * t)) := by
    intro m im mr
    have ls := law_step h mr
    rw [← im, Nat.cast_sub mr.le] at ls
    refine ⟨by linear_combination (r : ℝ) * ls, ?_⟩
    have e1 : (n : ℝ) - t = n * (1 - p) := by rw [tp]; ring
    rw [e1, tp]
    linear_combination (n : ℝ) * bs
  have pos : ∀ m : ℕ, i = k + m → m < r →
      0 < (m + 1 : ℝ) * (r - r * q) ∧ 0 < ((i : ℝ) + 1) * (n - t) := by
    intro m _ mr
    have r0 : r ≠ 0 := by omega
    have rR : (0 : ℝ) < r := by exact_mod_cast Nat.pos_of_ne_zero r0
    have : 0 < (r : ℝ) - r * q := by
      have := mul_lt_mul_of_pos_left (q01 r0).2 rR
      linarith
    exact ⟨by positivity, mul_pos (by positivity) (by linarith)⟩
  -- compare after clearing the two denominators
  have finish : ∀ L L' B B' c d e f : ℝ, L' * c = L * d → B' * e = B * f → 0 < c → 0 < e →
      0 ≤ L → 0 ≤ B → (d * e ≤ f * c → L' * B ≤ L * B') ∧ (f * c ≤ d * e → L * B' ≤ L' * B) := by
    intro L L' B B' c d e f h1 h2 c0 e0 L0 B0
    have A : L' * B * (c * e) = L * B * (d * e) := by linear_combination (B * e) * h1
    have Z : L * B' * (c * e) = L * B * (f * c) := by linear_combination (L * c) * h2
    have LB := mul_nonneg L0 B0
    constructor
    · intro le
      refine le_of_mul_le_mul_right ?_ (mul_pos c0 e0)
      rw [A, Z]
      exact mul_le_mul_of_nonneg_left le LB
    · intro le
      refine le_of_mul_le_mul_right ?_ (mul_pos c0 e0)
      rw [A, Z]
      exact mul_le_mul_of_nonneg_left le LB
  set a : ℝ := r * q with ha
  set b : ℝ := r - a with hb
  have at' : a ≤ t := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    linarith
  have bn : b ≤ n - t := by
    have : (k : ℝ) + r ≤ n := by
      have : k + r ≤ n := by omega
      exact_mod_cast this
    linarith
  constructor
  · intro ti
    have ki : k ≤ i := by exact_mod_cast kt.trans ti
    by_cases out : k + r < i + 1
    · rw [law_out h (.inr out), zero_mul]
      exact mul_nonneg (Ln _) (Bp _ (by omega)).le
    obtain ⟨m, im⟩ : ∃ m, i = k + m := ⟨i - k, by omega⟩
    have mr : m < r := by omega
    obtain ⟨l1, b1⟩ := main m im mr
    obtain ⟨c0, e0⟩ := pos m im mr
    refine (finish _ _ _ _ _ _ _ _ l1 b1 c0 e0 (Ln _) (Bp _ hin.le).le).1 ?_
    set d : ℝ := i - t with hd
    have d0 : 0 ≤ d := by linarith
    have iR : (i : ℝ) = k + m := by exact_mod_cast im
    have mR : (m : ℝ) + 1 ≤ r := by exact_mod_cast mr
    have e1 : (r : ℝ) - m = b - d := by rw [hb, hd, iR]; linarith
    have e2 : (m : ℝ) + 1 = a + d + 1 := by rw [hd, iR]; linarith
    have e3 : (i : ℝ) + 1 = t + d + 1 := by rw [hd]; ring
    have e4 : (n : ℝ) - i = (n - t) - d := by rw [hd]; ring
    have bd : 0 ≤ b - d := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have a0 : 0 ≤ a := rq0
    rw [e1, e2, e3, e4]
    have u : (b - d) * (n - t) ≤ b * ((n - t) - d) := by
      have := mul_le_mul_of_nonneg_left bn d0
      linear_combination this
    have v : a * (t + d + 1) ≤ t * (a + d + 1) := by
      have := mul_le_mul_of_nonneg_right at' (show 0 ≤ d + 1 by linarith)
      linear_combination this
    have w := mul_le_mul u v (mul_nonneg a0 (by linarith))
      (mul_nonneg (show 0 ≤ b by linarith) (by linarith))
    calc (b - d) * a * ((t + d + 1) * (n - t))
        = (b - d) * (n - t) * (a * (t + d + 1)) := by ring
      _ ≤ b * ((n - t) - d) * (t * (a + d + 1)) := w
      _ = ((n - t) - d) * t * ((a + d + 1) * b) := by ring
  · intro it
    by_cases out : i < k
    · rw [law_out h (.inl out), zero_mul]
      exact mul_nonneg (Ln _) (Bp _ hin.le).le
    obtain ⟨m, im⟩ : ∃ m, i = k + m := ⟨i - k, by omega⟩
    have iR : (i : ℝ) = k + m := by exact_mod_cast im
    have mr : m < r := by
      have : (m : ℝ) < r := by linarith
      exact_mod_cast this
    obtain ⟨l1, b1⟩ := main m im mr
    obtain ⟨c0, e0⟩ := pos m im mr
    refine (finish _ _ _ _ _ _ _ _ l1 b1 c0 e0 (Ln _) (Bp _ hin.le).le).2 ?_
    set d : ℝ := t - i - 1 with hd
    have d0 : 0 ≤ d := by linarith
    have e1 : (r : ℝ) - m = b + d + 1 := by rw [hb, hd, iR]; linarith
    have e2 : (m : ℝ) + 1 = a - d := by rw [hd, iR]; linarith
    have e3 : (i : ℝ) + 1 = t - d := by rw [hd]; ring
    have e4 : (n : ℝ) - i = (n - t) + d + 1 := by rw [hd]; ring
    have ad : 0 ≤ a - d := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have b0 : 0 ≤ b := by linarith
    rw [e1, e2, e3, e4]
    have u : ((n - t) + d + 1) * b ≤ (b + d + 1) * (n - t) := by
      have := mul_le_mul_of_nonneg_right bn (show 0 ≤ d + 1 by linarith)
      linear_combination this
    have v : t * (a - d) ≤ a * (t - d) := by
      have := mul_le_mul_of_nonneg_left at' d0
      linear_combination this
    have w := mul_le_mul u v (mul_nonneg t0.le ad)
      (mul_nonneg (show 0 ≤ b + d + 1 by linarith) (by linarith))
    calc ((n - t) + d + 1) * t * ((a - d) * b)
        = ((n - t) + d + 1) * b * (t * (a - d)) := by ring
      _ ≤ (b + d + 1) * (n - t) * (a * (t - d)) := w
      _ = (b + d + 1) * a * ((t - d) * (n - t)) := by ring

/-- A bound at the two integers next to the mean holds everywhere. -/
lemma ratio_le {f : ℕ} (ft : (f : ℝ) ≤ t) (tf : t < f + 1) (fn : f < n) {R : ℝ}
    (low : law x f ≤ R * bin n p f) (high : law x (f + 1) ≤ R * bin n p (f + 1))
    {i : ℕ} (hi : i ≤ n) : law x i ≤ R * bin n p i := by
  have Bp : ∀ j, j ≤ n → 0 < bin n p j := fun j hj => bin_pos p0 p1 hj
  have step : ∀ a b : ℕ, a ≤ n → b ≤ n → law x a ≤ R * bin n p a →
      law x b * bin n p a ≤ law x a * bin n p b → law x b ≤ R * bin n p b := by
    intro a b ha hb la le
    refine le_of_mul_le_mul_right ?_ (Bp a ha)
    refine le.trans ?_
    calc law x a * bin n p b ≤ R * bin n p a * bin n p b :=
          mul_le_mul_of_nonneg_right la (Bp b hb).le
      _ = R * bin n p b * bin n p a := by ring
  rcases le_or_gt i f with c | c
  · have down : ∀ d, d ≤ f → law x (f - d) ≤ R * bin n p (f - d) := by
      intro d
      induction d with
      | zero => intro _; exact low
      | succ d ih =>
        intro hd
        have e : f - d = (f - (d + 1)) + 1 := by omega
        have le : ((f - (d + 1) : ℕ) : ℝ) + 1 ≤ t := by
          have : ((f - (d + 1) : ℕ) : ℝ) + 1 ≤ f := by
            exact_mod_cast (show f - (d + 1) + 1 ≤ f by omega)
          linarith
        have m := (ratio_mono h cube ht tp p0 p1 (i := f - (d + 1)) (by omega)).2 le
        rw [← e] at m
        exact step (f - d) (f - (d + 1)) (by omega) (by omega) (ih (by omega)) m
    have := down (f - i) (by omega)
    rwa [show f - (f - i) = i by omega] at this
  · have up : ∀ j, f + 1 ≤ j → j ≤ n → law x j ≤ R * bin n p j := by
      intro j hj
      induction hj with
      | refl => intro _; exact high
      | @step m hm ih =>
        intro mn
        have mn' : m < n := by omega
        have tm : t ≤ m := by
          have : ((f + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast (show f + 1 ≤ m from hm)
          push_cast at this
          linarith
        have mm := (ratio_mono h cube ht tp p0 p1 (i := m) mn').1 tm
        exact step m (m + 1) mn'.le mn (ih mn'.le) mm
    exact up i (by omega) hi

end Ratio

end GyiresRankTwo
