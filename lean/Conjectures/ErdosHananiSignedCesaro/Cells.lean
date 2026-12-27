import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ZetaValues
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Small errors in all cells simultaneously (§6)

There are `A ∈ [1, 2]` and `B ∈ [2, 3]` with `∑_cells min_{u, q} ‖q (A - B u / M)‖` small.  The
indicator of a bad cell is bounded by the square of a centred sum of triangle functions, which is
averaged over `A` by orthogonality and over `B` by periodicity.
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology Real MeasureTheory intervalIntegral

/-! ### A bound for the number of divisors -/

/-- For every `K` the `K`-th power of the number of divisors of `n` is `O(n)`. -/
lemma card_divisors_pow_le (K : ℕ) : ∃ P : ℕ, 0 < P ∧ ∀ n : ℕ, n ≠ 0 → n.divisors.card ^ K ≤ P * n := by
  obtain ⟨B, hB, h⟩ : ∃ B : ℕ, 1 ≤ B ∧ ∀ k : ℕ, (k + 1) ^ K ≤ B * 2 ^ k := by
    have hh := (tendsto_pow_const_div_const_pow_of_one_lt K (by norm_num : (1 : ℝ) < 2)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hh
    refine ⟨(N + 1) ^ K + 2, by omega, fun k => ?_⟩
    by_cases h : N ≤ k + 1
    · have ht : ((k + 1 : ℕ) : ℝ) ^ K / 2 ^ (k + 1) < 1 := hN _ h
      have hk : (k + 1) ^ K ≤ (2 : ℕ) ^ (k + 1) := by
        have hc := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (k + 1))).mp ht
        rw [one_mul] at hc
        exact_mod_cast hc.le
      rw [pow_succ (2 : ℕ) k, mul_comm (2 ^ k : ℕ)] at hk
      exact hk.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · refine le_trans ?_ (Nat.le_mul_of_pos_right _ (by positivity))
      exact (Nat.pow_le_pow_left (by omega : k + 1 ≤ N + 1) K).trans (Nat.le_add_right _ _)
  have large : ∀ p k : ℕ, 2 ^ K ≤ p → (k + 1) ^ K ≤ p ^ k := by
    intro p k hp
    have h : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    exact (Nat.pow_le_pow_left h K).trans (by
      rw [← pow_mul, mul_comm k, pow_mul]
      exact Nat.pow_le_pow_left hp k)
  refine ⟨B ^ (2 ^ K : ℕ), pow_pos (by omega) _, fun n hn => ?_⟩
  let F (p : ℕ) := if p < 2 ^ K then B else 1
  have hF : (∏ p ∈ n.primeFactors, F p) ≤ B ^ (2 ^ K : ℕ) := by
    unfold F
    rw [← prod_filter, prod_const]
    apply Nat.pow_le_pow_right hB
    exact (card_le_card (show (n.primeFactors.filter fun p => p < 2 ^ K) ⊆ range (2 ^ K) from
      fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  rw [Nat.card_divisors hn, ← prod_pow]
  calc
    _ ≤ ∏ p ∈ n.primeFactors, F p * p ^ (n.factorization p) := by
      refine Finset.prod_le_prod fun p hp => ?_
      by_cases ht : p < 2 ^ K
      · rw [show F p = B from ite_eq_left ht]
        exact (h _).trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
      · rw [show F p = 1 from ite_eq_right ht, one_mul]
        exact large _ _ (le_of_not_gt ht)
    _ ≤ _ := by
      rw [prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn]
      exact Nat.mul_le_mul_right _ hF

/-! ### The triangle function and its cosine series -/

/-- The distance from `x` to the nearest integer. -/
noncomputable def dist1 (x : ℝ) : ℝ := |x - round x|

lemma dist1_nonneg (x : ℝ) : 0 ≤ dist1 x := abs_nonneg _

lemma continuous_dist1 : Continuous dist1 := by
  have e : dist1 = fun x : ℝ => ‖(x : UnitAddCircle)‖ := by
    funext x; rw [UnitAddCircle.norm_eq]; rfl
  rw [e]
  exact continuous_norm.comp (AddCircle.continuous_mk' 1)

/-- The triangle of height `1` and half-width `s` around every integer. -/
noncomputable def tri (s x : ℝ) : ℝ := max 0 (1 - dist1 x / s)

lemma continuous_tri (s : ℝ) : Continuous (tri s) :=
  continuous_const.max (continuous_const.sub (continuous_dist1.div_const s))

/-- The cosine coefficient of `tri s` at frequency `n`. -/
noncomputable def coef (s : ℝ) (n : ℕ) : ℝ := 2 * sin (π * n * s) ^ 2 / (s * π ^ 2 * n ^ 2)

lemma coef_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 ≤ coef s n := by
  unfold coef; positivity

lemma hasSum_cos_div_sq (x : ℝ) :
    HasSum (fun n : ℕ => 1 / (n : ℝ) ^ 2 * cos (2 * π * n * x))
      (π ^ 2 * (Int.fract x ^ 2 - Int.fract x + 1 / 6)) := by
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero
    (x := Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hb : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract x)
      = Int.fract x ^ 2 - Int.fract x + 1 / 6 := by
    rw [one_div]; exact bernoulliFun_two _
  rw [hb] at h
  have e : (fun n : ℕ => 1 / (n : ℝ) ^ (2 * 1) * cos (2 * π * n * Int.fract x))
      = fun n : ℕ => 1 / (n : ℝ) ^ 2 * cos (2 * π * n * x) := by
    funext n
    have : 2 * π * n * Int.fract x = 2 * π * n * x - ((n * ⌊x⌋ : ℤ) : ℝ) * (2 * π) := by
      rw [Int.fract]; push_cast; ring
    rw [mul_one, this, cos_sub_int_mul_two_pi]
  rw [e] at h
  have v : (-1 : ℝ) ^ (1 + 1) * (2 * π) ^ (2 * 1) / 2 / (Nat.factorial (2 * 1)) = π ^ 2 := by
    norm_num [Nat.factorial]; ring
  rwa [v] at h

lemma hasSum_tri {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (x : ℝ) :
    HasSum (fun n : ℕ => coef s n * cos (2 * π * n * x)) (tri s x - s) := by
  set g : ℝ → ℝ := fun y => Int.fract y ^ 2 - Int.fract y + 1 / 6 with hg
  have h := ((hasSum_cos_div_sq x).mul_left 2).sub
    ((hasSum_cos_div_sq (x + s)).add (hasSum_cos_div_sq (x - s)))
  have h' := h.mul_left (1 / (2 * s * π ^ 2))
  have e : (fun n : ℕ => 1 / (2 * s * π ^ 2) * (2 * (1 / (n : ℝ) ^ 2 * cos (2 * π * n * x))
      - (1 / (n : ℝ) ^ 2 * cos (2 * π * n * (x + s))
        + 1 / (n : ℝ) ^ 2 * cos (2 * π * n * (x - s))))) 
      = fun n : ℕ => coef s n * cos (2 * π * n * x) := by
    funext n
    have h1 : cos (2 * π * n * (x + s)) + cos (2 * π * n * (x - s))
        = 2 * cos (2 * π * n * x) * cos (2 * (π * n * s)) := by
      rw [show 2 * π * n * (x + s) = 2 * π * n * x + 2 * (π * n * s) by ring,
        show 2 * π * n * (x - s) = 2 * π * n * x - 2 * (π * n * s) by ring,
        cos_add, cos_sub]
      ring
    rw [← mul_add, h1, cos_two_mul', cos_sq']
    unfold coef
    rcases eq_or_ne (n : ℝ) 0 with hn | hn
    · simp [hn]
    · field_simp
      ring
  rw [e] at h'
  have v : 1 / (2 * s * π ^ 2) * (2 * (π ^ 2 * g x) - (π ^ 2 * g (x + s) + π ^ 2 * g (x - s)))
      = tri s x - s := by
    have v' : 1 / (2 * s * π ^ 2) * (2 * (π ^ 2 * g x) - (π ^ 2 * g (x + s) + π ^ 2 * g (x - s)))
        = (2 * g x - g (x + s) - g (x - s)) / (2 * s) := by
      field_simp
      ring
    rw [v']
    set y := Int.fract x with hy
    have hy0 : 0 ≤ y := Int.fract_nonneg x
    have hy1 : y < 1 := Int.fract_lt_one x
    have hfr : ∀ z : ℝ, ∀ m : ℤ, 0 ≤ z - x + y + m → z - x + y + m < 1 →
        Int.fract z = z - x + y + m := by
      intro z m h1 h2
      refine Int.fract_eq_iff.mpr ⟨h1, h2, ⌊x⌋ - m, ?_⟩
      rw [hy, Int.fract]; push_cast; ring
    have htri : tri s x = max 0 (1 - min y (1 - y) / s) := by
      unfold tri dist1
      rw [abs_sub_round_eq_min]
    have hgx : g x = y ^ 2 - y + 1 / 6 := rfl
    rcases lt_or_ge y s with h1 | h1
    · have hp : Int.fract (x + s) = y + s := by
        rw [hfr (x + s) 0 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
      have hm : Int.fract (x - s) = y - s + 1 := by
        rw [hfr (x - s) 1 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
      have hmin : min y (1 - y) = y := min_eq_left (by linarith)
      have : y / s ≤ 1 := (div_le_one hs).mpr h1.le
      rw [htri, hmin, max_eq_right (by linarith), hgx]
      simp only [hg, hp, hm]
      field_simp
      ring
    rcases le_or_gt y (1 - s) with h2 | h2
    · have hm : Int.fract (x - s) = y - s := by
        rw [hfr (x - s) 0 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
      have hmin : s ≤ min y (1 - y) := le_min h1 (by linarith)
      have : 1 ≤ min y (1 - y) / s := (one_le_div hs).mpr hmin
      rw [htri, max_eq_left (by linarith), hgx]
      rcases h2.lt_or_eq with h3 | h3
      · have hp : Int.fract (x + s) = y + s := by
          rw [hfr (x + s) 0 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
        simp only [hg, hp, hm]
        field_simp
        ring
      · have hp : Int.fract (x + s) = 0 := by
          rw [hfr (x + s) (-1) (by push_cast; linarith) (by push_cast; linarith)]; push_cast; linarith
        simp only [hg, hp, hm]
        rw [show y = 1 - s by linarith]
        field_simp
        ring
    · have hp : Int.fract (x + s) = y + s - 1 := by
        rw [hfr (x + s) (-1) (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
      have hm : Int.fract (x - s) = y - s := by
        rw [hfr (x - s) 0 (by push_cast; linarith) (by push_cast; linarith)]; push_cast; ring
      have hmin : min y (1 - y) = 1 - y := min_eq_right (by linarith)
      have : (1 - y) / s ≤ 1 := (div_le_one hs).mpr (by linarith)
      rw [htri, hmin, max_eq_right (by linarith), hgx]
      simp only [hg, hp, hm]
      field_simp
      ring
  rw [v] at h'
  exact h'

/-! ### The centred sum over `q ≤ Q` -/

/-- `∑_{q = 1}^Q (tri s (q x) - s)`. -/
noncomputable def ctri (Q : ℕ) (s x : ℝ) : ℝ := ∑ q ∈ Icc 1 Q, (tri s (q * x) - s)

lemma continuous_ctri (Q : ℕ) (s : ℝ) : Continuous (ctri Q s) :=
  continuous_finsetSum _ fun _ _ =>
    ((continuous_tri s).comp (continuous_const.mul continuous_id)).sub continuous_const

/-- The cosine coefficients of `ctri Q s`. -/
noncomputable def dcoef (Q : ℕ) (s : ℝ) (m : ℕ) : ℝ :=
  ∑ q ∈ Icc 1 Q, if q ∣ m then coef s (m / q) else 0

lemma dcoef_nonneg (Q : ℕ) {s : ℝ} (hs : 0 < s) (m : ℕ) : 0 ≤ dcoef Q s m :=
  sum_nonneg fun q _ => by
    split_ifs
    exacts [coef_nonneg hs _, le_rfl]

lemma dcoef_zero (Q : ℕ) (s : ℝ) : dcoef Q s 0 = 0 :=
  sum_eq_zero fun q _ => by simp [coef]

lemma hasSum_ctri (Q : ℕ) {s : ℝ} (hs : 0 < s) (hs2 : s ≤ 1 / 2) (x : ℝ) :
    HasSum (fun m : ℕ => dcoef Q s m * cos (2 * π * m * x)) (ctri Q s x) := by
  have h : ∀ q ∈ Icc 1 Q, HasSum
      (fun m : ℕ => (if q ∣ m then coef s (m / q) else 0) * cos (2 * π * m * x))
      (tri s (q * x) - s) := by
    intro q hq
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hinj : Function.Injective fun n : ℕ => q * n := fun a b h => Nat.eq_of_mul_eq_mul_left hq0 h
    refine (hinj.hasSum_iff fun m hm => ?_).mp ?_
    · rw [ite_eq_right, zero_mul]
      rintro ⟨n, rfl⟩
      exact hm ⟨n, rfl⟩
    · refine (hasSum_tri hs hs2 (q * x)).congr_fun fun n => ?_
      simp only [Function.comp_apply, dvd_mul_right, ite_true, Nat.mul_div_cancel_left n hq0]
      congr 2
      push_cast; ring
  refine (hasSum_sum h).congr_fun fun m => ?_
  rw [dcoef, sum_mul]

/-- `dcoef Q s m` is at most the number of divisors of `m` times `min (2 s) (Q² / (s m²))`. -/
lemma dcoef_le (Q : ℕ) {s : ℝ} (hs : 0 < s) {m : ℕ} (hm : 0 < m) :
    dcoef Q s m ≤ m.divisors.card * min (2 * s) ((Q : ℝ) ^ 2 / (s * m ^ 2)) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hb : ∀ q ∈ Icc 1 Q, q ∣ m →
      coef s (m / q) ≤ min (2 * s) ((Q : ℝ) ^ 2 / (s * m ^ 2)) := by
    intro q hq hd
    have hq0 : 0 < q := (mem_Icc.mp hq).1
    have hqQ : (q : ℝ) ≤ Q := by exact_mod_cast (mem_Icc.mp hq).2
    set n := m / q with hn
    have hn0 : 0 < n := Nat.div_pos (Nat.le_of_dvd hm hd) hq0
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    have hmn : (m : ℝ) = q * n := by exact_mod_cast (Nat.mul_div_cancel' hd).symm
    unfold coef
    refine le_min ?_ ?_
    · rw [div_le_iff₀ (by positivity)]
      have h1 : |sin (π * n * s)| ≤ |π * n * s| := abs_sin_le_abs
      have h2 := sq_le_sq.mpr h1
      linear_combination 2 * h2
    · have hpi : (2 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
      have h1 : 2 * sin (π * n * s) ^ 2 / (s * π ^ 2 * n ^ 2) ≤ 1 / (s * n ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h2 : 2 * sin (π * n * s) ^ 2 ≤ π ^ 2 := by
          have := sin_sq_le_one (π * n * s)
          have h4 : (4 : ℝ) ≤ π ^ 2 := by nlinarith [pi_gt_three]
          linarith
        have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ s * n ^ 2 by positivity)
        linear_combination this
      refine h1.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, hmn]
      have h3 : (q : ℝ) ^ 2 ≤ (Q : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hqQ 2
      have := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ s * n ^ 2 by positivity)
      linear_combination this
  unfold dcoef
  rw [← sum_filter]
  refine (sum_le_card_nsmul _ _ (min (2 * s) ((Q : ℝ) ^ 2 / (s * m ^ 2))) fun q hq => ?_).trans ?_
  · rw [mem_filter] at hq
    exact hb q hq.1 hq.2
  · rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (le_min (by positivity) (by positivity))
    exact_mod_cast card_le_card fun q hq => by
      rw [mem_filter] at hq
      exact Nat.mem_divisors.mpr ⟨hq.2, hm.ne'⟩

/-- The two weighted square sums of the coefficients. -/
lemma dcoef_sq_sum (K : ℕ) (hK : 4 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) (s M : ℝ), 0 < s → 1 ≤ (Q : ℝ) / s → 0 ≤ M →
      Summable (fun m : ℕ => dcoef Q s m ^ 2 * (1 + M / m)) ∧
      ∑' m : ℕ, dcoef Q s m ^ 2 * (1 + M / m)
        ≤ C * s ^ 2 * ((Q : ℝ) / s) ^ (4 / (K : ℝ)) * ((Q : ℝ) / s + M) := by
  obtain ⟨P, hP, hdiv⟩ := card_divisors_pow_le K
  set e : ℝ := 2 / K with he
  have hKR : (4 : ℝ) ≤ K := by exact_mod_cast hK
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 / 2 := by
    rw [he, div_le_iff₀ (by positivity)]; linarith
  have hsum : Summable fun m : ℕ => (m : ℝ) ^ (-(1 + e)) :=
    summable_nat_rpow.mpr (by linarith)
  set Z := ∑' m : ℕ, (m : ℝ) ^ (-(1 + e)) with hZ
  have hZ0 : 0 ≤ Z := tsum_nonneg fun m => rpow_nonneg (Nat.cast_nonneg _) _
  refine ⟨4 * (P : ℝ) ^ e * Z, by positivity, fun Q s M hs hX hM => ?_⟩
  set X : ℝ := (Q : ℝ) / s with hXdef
  have hX0 : 0 < X := lt_of_lt_of_le one_pos hX
  have hterm : ∀ m : ℕ, dcoef Q s m ^ 2 * (1 + M / m)
      ≤ 4 * (P : ℝ) ^ e * s ^ 2 * X ^ (2 * e) * (X + M) * (m : ℝ) ^ (-(1 + e)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [dcoef_zero, Nat.cast_zero, zero_rpow (by linarith)]
      simp
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    set τ : ℝ := (m.divisors.card : ℝ) with hτ
    have hτ2 : τ ^ 2 ≤ (P : ℝ) ^ e * (m : ℝ) ^ e := by
      have h1 : τ ^ K ≤ (P : ℝ) * m := by
        rw [hτ]; exact_mod_cast hdiv m hm.ne'
      have h2 := rpow_le_rpow (by positivity) h1 he0.le
      rw [mul_rpow (by positivity) (by positivity), ← rpow_natCast, ← rpow_mul (by positivity)]
        at h2
      have h3 : (K : ℝ) * e = 2 := by rw [he]; field_simp
      rwa [h3, rpow_two] at h2
    -- `min (2 s) (Q² / (s m²)) ^ 2 ≤ 4 s² (X / m) ^ a` for `0 ≤ a ≤ 4`
    have hmin : ∀ a : ℝ, 0 ≤ a → a ≤ 4 →
        min (2 * s) ((Q : ℝ) ^ 2 / (s * m ^ 2)) ^ 2 ≤ 4 * s ^ 2 * (X / m) ^ a := by
      intro a ha0 ha4
      have hmin0 : 0 ≤ min (2 * s) ((Q : ℝ) ^ 2 / (s * m ^ 2)) := le_min (by positivity) (by positivity)
      have hXm : 0 < X / m := div_pos hX0 hmR
      rcases le_total 1 (X / m) with h | h
      · refine (pow_le_pow_left₀ hmin0 (min_le_left _ _) 2).trans ?_
        have h1 := one_le_rpow h ha0
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 4 * s ^ 2 by positivity)
        linear_combination h2
      · refine (pow_le_pow_left₀ hmin0 (min_le_right _ _) 2).trans ?_
        have e1 : ((Q : ℝ) ^ 2 / (s * m ^ 2)) ^ 2 = s ^ 2 * (X / m) ^ (4 : ℕ) := by
          rw [hXdef]; field_simp
        have h1 : (X / m) ^ (4 : ℕ) ≤ (X / m) ^ a := by
          rw [← rpow_natCast]
          exact rpow_le_rpow_of_exponent_ge hXm h (by exact_mod_cast ha4)
        rw [e1]
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
        have h3 : 0 ≤ s ^ 2 * (X / m) ^ a := by positivity
        linarith
    have hd : ∀ a : ℝ, 0 ≤ a → a ≤ 4 →
        dcoef Q s m ^ 2 ≤ (P : ℝ) ^ e * (m : ℝ) ^ e * (4 * s ^ 2 * (X / m) ^ a) := by
      intro a ha0 ha4
      refine (pow_le_pow_left₀ (dcoef_nonneg Q hs m) (dcoef_le Q hs hm) 2).trans ?_
      rw [mul_pow]
      exact mul_le_mul hτ2 (hmin a ha0 ha4) (sq_nonneg _) (by positivity)
    have key : ∀ b : ℝ, (m : ℝ) ^ e * (X / m) ^ (b + 2 * e) * (m : ℝ) ^ b
        = X ^ (b + 2 * e) * (m : ℝ) ^ (-e) := by
      intro b
      have h1 : (m : ℝ) ^ (-e) * (m : ℝ) ^ (b + 2 * e) = (m : ℝ) ^ e * (m : ℝ) ^ b := by
        rw [← rpow_add hmR, ← rpow_add hmR]
        congr 1; ring
      have h2 : (m : ℝ) ^ (b + 2 * e) ≠ 0 := (rpow_pos_of_pos hmR _).ne'
      rw [div_rpow hX0.le hmR.le]
      field_simp
      linear_combination -h1
    have hm1 : (m : ℝ) ^ (-(1 + e)) = (m : ℝ) ^ (-e) / m := by
      rw [show -(1 + e) = -e - 1 by ring, rpow_sub hmR, rpow_one]
    have h1 : dcoef Q s m ^ 2
        ≤ 4 * (P : ℝ) ^ e * s ^ 2 * X ^ (1 + 2 * e) * (m : ℝ) ^ (-(1 + e)) := by
      refine (hd (1 + 2 * e) (by positivity) (by linarith)).trans_eq ?_
      have k := key 1
      rw [rpow_one] at k
      rw [hm1]
      field_simp
      linear_combination k
    have h2 : dcoef Q s m ^ 2 / m
        ≤ 4 * (P : ℝ) ^ e * s ^ 2 * X ^ (2 * e) * (m : ℝ) ^ (-(1 + e)) := by
      refine (div_le_div_of_nonneg_right (hd (2 * e) (by positivity) (by linarith)) hmR.le).trans_eq ?_
      have k := key 0
      rw [zero_add, rpow_zero, mul_one] at k
      rw [hm1]
      linear_combination (4 * (P : ℝ) ^ e * s ^ 2 / m) * k
    have h3 : X ^ (1 + 2 * e) = X ^ (2 * e) * X := by
      rw [add_comm, rpow_add hX0, rpow_one]
    rw [h3] at h1
    have h4 := mul_le_mul_of_nonneg_left h2 hM
    have e2 : dcoef Q s m ^ 2 * (1 + M / m) = dcoef Q s m ^ 2 + M * (dcoef Q s m ^ 2 / m) := by
      ring
    rw [e2]
    refine (add_le_add h1 h4).trans_eq ?_
    ring
  have hs' : Summable fun m : ℕ =>
      4 * (P : ℝ) ^ e * s ^ 2 * X ^ (2 * e) * (X + M) * (m : ℝ) ^ (-(1 + e)) := hsum.mul_left _
  have hf : Summable fun m : ℕ => dcoef Q s m ^ 2 * (1 + M / m) :=
    hs'.of_nonneg_of_le (fun m => by positivity) hterm
  refine ⟨hf, (hf.tsum_le_tsum hterm hs').trans_eq ?_⟩
  rw [tsum_mul_left, ← hZ, show 4 / (K : ℝ) = 2 * e by rw [he]; ring]
  ring

/-! ### Orthogonality in `A` -/

lemma integral_char {n : ℤ} (hn : n ≠ 0) (a : ℤ) :
    ∫ A in (a : ℝ)..(a + 1), Complex.exp (2 * π * n * Complex.I * A) = 0 := by
  have hc : (2 * π * n * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, hn, Complex.I_ne_zero]
  rw [integral_exp_mul_complex hc]
  have h : ∀ k : ℤ, Complex.exp (2 * π * n * Complex.I * (k : ℂ)) = 1 := by
    intro k
    rw [show (2 * π * n * Complex.I * (k : ℂ)) = ((n * k : ℤ) : ℂ) * (2 * π * Complex.I) by
      push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _
  have h2 := h (a + 1)
  have h1 := h a
  push_cast at h1 h2 ⊢
  rw [h2, h1, sub_self, zero_div]

/-- The real trigonometric term with complex coefficient `z` at frequency `m`. -/
noncomputable def wave (z : ℂ) (m : ℕ) (A : ℝ) : ℝ := (z * Complex.exp (2 * π * m * Complex.I * A)).re

lemma continuous_wave (z : ℂ) (m : ℕ) : Continuous (wave z m) := by
  unfold wave; fun_prop

lemma norm_char (m : ℕ) (A : ℝ) : ‖Complex.exp (2 * π * m * Complex.I * A)‖ = 1 := by
  rw [show (2 * π * m * Complex.I * A : ℂ) = ((2 * π * m * A : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma abs_wave_le (z : ℂ) (m : ℕ) (A : ℝ) : |wave z m A| ≤ ‖z‖ := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_char, mul_one]

lemma integral_wave_mul (z w : ℂ) {m k : ℕ} (hm : 0 < m) (hk : 0 < k) :
    ∫ A in (1 : ℝ)..2, wave z m A * wave w k A
      = if m = k then (z * (starRingEnd ℂ) w).re / 2 else 0 := by
  set E : ℤ → ℝ → ℂ := fun n A => Complex.exp (2 * π * n * Complex.I * A) with hE
  have hEc : ∀ n, Continuous (E n) := fun n => by simp only [hE]; fun_prop
  have hpt : ∀ A : ℝ, wave z m A * wave w k A
      = ((z * w * E (m + k) A + z * (starRingEnd ℂ) w * E (m - k) A).re) / 2 := by
    intro A
    have h1 : E (m + k) A = E m A * E k A := by
      simp only [hE]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : E (m - k) A = E m A * (starRingEnd ℂ) (E k A) := by
      simp only [hE]
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      push_cast; ring
    have h3 : wave z m A = (z * E m A).re := by simp [wave, hE]
    have h4 : wave w k A = (w * E k A).re := by simp [wave, hE]
    rw [h1, h2, h3, h4]
    have h5 : z * w * (E m A * E k A) + z * (starRingEnd ℂ) w * (E m A * (starRingEnd ℂ) (E k A))
        = (z * E m A) * (w * E k A + (starRingEnd ℂ) (w * E k A)) := by
      rw [map_mul]; ring
    rw [h5, Complex.add_conj, Complex.re_mul_ofReal]
    ring
  simp only [hpt]
  have hi : ∀ (c : ℂ) n, IntervalIntegrable (fun A => c * E n A) volume (1 : ℝ) 2 :=
    fun c n => (continuous_const.mul (hEc n)).intervalIntegrable _ _
  have hre : ∫ A in (1 : ℝ)..2, (z * w * E (m + k) A + z * (starRingEnd ℂ) w * E (m - k) A).re
      = (∫ A in (1 : ℝ)..2, (z * w * E (m + k) A + z * (starRingEnd ℂ) w * E (m - k) A)).re :=
    Complex.reCLM.intervalIntegral_comp_comm ((hi _ _).add (hi _ _))
  rw [intervalIntegral.integral_div, hre, integral_add (hi _ _) (hi _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hchar : ∀ n : ℤ, n ≠ 0 → ∫ A in (1 : ℝ)..2, E n A = 0 := by
    intro n hn
    have h := integral_char hn 1
    rwa [Int.cast_one, one_add_one_eq_two] at h
  have h1 : ∫ A in (1 : ℝ)..2, E (m + k) A = 0 := hchar _ (by omega)
  rw [h1, mul_zero, zero_add]
  split_ifs with h
  · subst h
    have h2 : E ((m : ℤ) - m) = fun _ => 1 := by
      funext A; simp [hE]
    rw [h2, intervalIntegral.integral_const]
    norm_num
  · have h2 : ∫ A in (1 : ℝ)..2, E (m - k) A = 0 := hchar _ (by omega)
    rw [h2, mul_zero, Complex.zero_re, zero_div]

/-- Bessel's inequality for an absolutely convergent series of waves. -/
lemma integral_sq_le (z : ℕ → ℂ) (hz0 : z 0 = 0) (hz : Summable fun m => ‖z m‖)
    (hz2 : Summable fun m => ‖z m‖ ^ 2) (F : ℝ → ℝ)
    (hF : ∀ A, HasSum (fun m => wave (z m) m A) (F A)) :
    ∫ A in (1 : ℝ)..2, F A ^ 2 ≤ (∑' m, ‖z m‖ ^ 2) / 2 := by
  set G : ℕ → ℝ → ℝ := fun n A => ∑ m ∈ range n, wave (z m) m A with hG
  have hGc : ∀ n, Continuous (G n) := fun n =>
    continuous_finsetSum _ fun m _ => continuous_wave _ _
  have hGb : ∀ n A, |G n A| ≤ ∑' m, ‖z m‖ := fun n A =>
    (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ => abs_wave_le _ _ _).trans
      (hz.sum_le_tsum _ fun m _ => norm_nonneg _))
  have hlim : Tendsto (fun n => ∫ A in (1 : ℝ)..2, G n A ^ 2) atTop (𝓝 (∫ A in (1 : ℝ)..2, F A ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (∑' m, ‖z m‖) ^ 2)
      (Eventually.of_forall fun n => ((hGc n).pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun A _ => ?_)
      intervalIntegrable_const (Eventually.of_forall fun A _ => ((hF A).tendsto_sum_nat).pow 2)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hGb n A) 2
  refine le_of_tendsto' hlim fun n => ?_
  have hint : ∀ m k, IntervalIntegrable (fun A => wave (z m) m A * wave (z k) k A) volume (1 : ℝ) 2 :=
    fun m k => ((continuous_wave _ _).mul (continuous_wave _ _)).intervalIntegrable _ _
  have e : ∫ A in (1 : ℝ)..2, G n A ^ 2 = ∑ m ∈ range n, ‖z m‖ ^ 2 / 2 := by
    have h1 : (fun A => G n A ^ 2)
        = fun A => ∑ m ∈ range n, ∑ k ∈ range n, wave (z m) m A * wave (z k) k A := by
      funext A
      rw [sq, hG]
      exact sum_mul_sum _ _ _ _
    rw [h1, integral_finsetSum fun m _ => by
      simpa only [Finset.sum_fn] using IntervalIntegrable.sum (range n) fun k _ => hint m k]
    refine sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum fun k _ => hint m k]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [wave, hz0]
    rw [sum_eq_single m]
    · rw [integral_wave_mul _ _ hm0 hm0, ite_eq_left rfl, Complex.mul_conj, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    · intro k _ hk
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [wave, hz0]
      rw [integral_wave_mul _ _ hm0 hk0, ite_eq_right (Ne.symm hk)]
    · exact fun h => absurd hm h
  rw [e, ← sum_div]
  exact div_le_div_of_nonneg_right (hz2.sum_le_tsum _ fun m _ => sq_nonneg _) two_pos.le

/-! ### Periodicity in `B` -/

/-- The exponential sum `∑_{v < G} e(θ v)`. -/
noncomputable def expSum (G : ℕ) (θ : ℝ) : ℂ := ∑ v ∈ range G, Complex.exp (2 * π * v * Complex.I * θ)

lemma continuous_expSum (G : ℕ) : Continuous (expSum G) := by
  unfold expSum; fun_prop

lemma periodic_expSum (G : ℕ) : Function.Periodic (fun θ => ‖expSum G θ‖ ^ 2) 1 := by
  intro θ
  have : expSum G (θ + 1) = expSum G θ := by
    unfold expSum
    refine sum_congr rfl fun v _ => ?_
    rw [show (2 * π * v * Complex.I * ((θ + 1 : ℝ) : ℂ))
        = 2 * π * v * Complex.I * θ + (v : ℤ) * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [this]

lemma integral_expSum_period (G : ℕ) : ∫ θ in (0 : ℝ)..1, ‖expSum G θ‖ ^ 2 = G := by
  have hc : ∀ n : ℤ, Continuous fun θ : ℝ => Complex.exp (2 * π * n * Complex.I * θ) :=
    fun n => by fun_prop
  have e : ∀ θ : ℝ, ((‖expSum G θ‖ ^ 2 : ℝ) : ℂ)
      = ∑ v ∈ range G, ∑ w ∈ range G, Complex.exp (2 * π * ((v : ℤ) - w : ℤ) * Complex.I * θ) := by
    intro θ
    rw [Complex.ofReal_pow, ← Complex.mul_conj', expSum, map_sum, sum_mul_sum]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
    push_cast; ring
  have h : ((∫ θ in (0 : ℝ)..1, ‖expSum G θ‖ ^ 2 : ℝ) : ℂ) = (G : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    simp only [e]
    rw [integral_finsetSum fun v _ => by
      refine Continuous.intervalIntegrable ?_ _ _
      exact continuous_finsetSum _ fun w _ => hc _]
    have h1 : ∀ v ∈ range G, (∫ θ in (0 : ℝ)..1, ∑ w ∈ range G,
        Complex.exp (2 * π * ((v : ℤ) - w : ℤ) * Complex.I * θ)) = 1 := by
      intro v hv
      rw [integral_finsetSum fun w _ => (hc _).intervalIntegrable _ _, sum_eq_single v]
      · simp
      · intro w _ hw
        have h := integral_char (n := (v : ℤ) - w) (by omega) 0
        rwa [Int.cast_zero, zero_add] at h
      · exact fun h => absurd hv h
    rw [sum_congr rfl h1, sum_const, card_range, nsmul_one]
  exact_mod_cast h

lemma integral_expSum_le (G : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ B in (2 : ℝ)..3, ‖expSum G (c * B)‖ ^ 2 ≤ G * (1 + 1 / c) := by
  set g : ℝ → ℝ := fun θ => ‖expSum G θ‖ ^ 2 with hg
  have hgc : Continuous g := (continuous_expSum G).norm.pow 2
  have hper : Function.Periodic g 1 := periodic_expSum G
  set n := ⌈c⌉₊ with hn
  have hnc : c ≤ n := Nat.le_ceil c
  have hn1 : (n : ℝ) ≤ c + 1 := (Nat.ceil_lt_add_one hc.le).le
  have h1 : ∫ B in (2 : ℝ)..3, g (c * B) = c⁻¹ * ∫ θ in (c * 2)..(c * 3), g θ := by
    rw [intervalIntegral.integral_comp_mul_left _ hc.ne', smul_eq_mul]
  have h2 : ∫ θ in (c * 2)..(c * 3), g θ ≤ ∫ θ in (c * 2)..(c * 2 + n), g θ :=
    integral_mono_interval le_rfl (by linarith) (by linarith)
      (Eventually.of_forall fun θ => sq_nonneg _) (hgc.intervalIntegrable _ _)
  have h3 : ∫ θ in (c * 2)..(c * 2 + n), g θ = n * G := by
    have h := hper.intervalIntegral_add_zsmul_eq (n : ℤ) (c * 2)
      (fun _ _ => hgc.intervalIntegrable _ _)
    simp only [zsmul_eq_mul, Int.cast_natCast, mul_one] at h
    have h' := hper.intervalIntegral_add_eq (c * 2) 0
    rw [zero_add] at h'
    rw [h, h', integral_expSum_period]
  change ∫ B in (2 : ℝ)..3, g (c * B) ≤ _
  rw [h1]
  refine (mul_le_mul_of_nonneg_left (h2.trans_eq h3) (by positivity)).trans ?_
  have h4 := mul_le_mul_of_nonneg_right hn1 (Nat.cast_nonneg (α := ℝ) G)
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
  field_simp

/-! ### The average over the square, and the choice of `A` and `B` -/

/-- The centred sum over one cell. -/
noncomputable def cellSum (Q G M : ℕ) (s : ℝ) (cell : ℕ) (A B : ℝ) : ℝ :=
  ∑ v ∈ range G, ctri Q s (A - B * (cell * G + v : ℕ) / M)

lemma continuous_cellSum (Q G M : ℕ) (s : ℝ) (cell : ℕ) :
    Continuous fun p : ℝ × ℝ => cellSum Q G M s cell p.1 p.2 :=
  continuous_finsetSum _ fun v _ => (continuous_ctri Q s).comp (by fun_prop)

lemma integral_cellSum_le (K : ℕ) (hK : 4 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q G M cell : ℕ) (s : ℝ), 0 < s → s ≤ 1 / 2 → 0 < M →
      1 ≤ (Q : ℝ) / s →
      ∫ B in (2 : ℝ)..3, ∫ A in (1 : ℝ)..2, cellSum Q G M s cell A B ^ 2
        ≤ G * (C * s ^ 2 * ((Q : ℝ) / s) ^ (4 / (K : ℝ)) * ((Q : ℝ) / s + M)) := by
  obtain ⟨C, hC, h⟩ := dcoef_sq_sum K hK
  refine ⟨C, hC, fun Q G M cell s hs hs2 hM hX => ?_⟩
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hsumm, hbound⟩ := h Q s M hs hX hMR.le
  have hdsq : Summable fun m => dcoef Q s m ^ 2 :=
    hsumm.of_nonneg_of_le (fun m => sq_nonneg _) fun m =>
      le_mul_of_one_le_right (sq_nonneg _) (le_add_of_nonneg_right (by positivity))
  have hd : Summable fun m => dcoef Q s m := by
    refine (hasSum_ctri Q hs hs2 0).summable.congr fun m => ?_
    simp
  -- the coefficients of the cell sum
  set z : ℕ → ℝ → ℂ := fun m B => (dcoef Q s m : ℂ) *
    ∑ v ∈ range G, Complex.exp (-(2 * π * m * Complex.I * ((B * (cell * G + v : ℕ) / M : ℝ) : ℂ)))
    with hz
  have hznorm : ∀ m B, ‖z m B‖ = dcoef Q s m * ‖expSum G ((m : ℝ) / M * B)‖ := by
    intro m B
    have e : ∑ v ∈ range G,
          Complex.exp (-(2 * π * m * Complex.I * ((B * (cell * G + v : ℕ) / M : ℝ) : ℂ)))
        = Complex.exp (-(2 * π * m * Complex.I * ((B * (cell * G : ℕ) / M : ℝ) : ℂ)))
          * (starRingEnd ℂ) (expSum G ((m : ℝ) / M * B)) := by
      rw [expSum, map_sum, mul_sum]
      refine sum_congr rfl fun v _ => ?_
      rw [← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_natCast]
      push_cast; ring
    have h1 : ‖Complex.exp (-(2 * π * m * Complex.I * ((B * (cell * G : ℕ) / M : ℝ) : ℂ)))‖ = 1 := by
      have := norm_char m (-(B * (cell * G : ℕ) / M))
      rwa [Complex.ofReal_neg, mul_neg] at this
    simp only [hz]
    rw [e, norm_mul, norm_mul, h1, one_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (dcoef_nonneg Q hs m)]
  have hzle : ∀ m B, ‖z m B‖ ≤ dcoef Q s m * G := by
    intro m B
    rw [hznorm]
    refine mul_le_mul_of_nonneg_left ?_ (dcoef_nonneg Q hs m)
    refine (norm_sum_le _ _).trans ?_
    have : ∀ v ∈ range G, ‖Complex.exp (2 * π * v * Complex.I * (((m : ℝ) / M * B : ℝ) : ℂ))‖ = 1 :=
      fun v _ => norm_char v _
    rw [sum_congr rfl this, sum_const, card_range, nsmul_one]
  have hz1 : ∀ B, Summable fun m => ‖z m B‖ := fun B =>
    (hd.mul_right (G : ℝ)).of_nonneg_of_le (fun m => norm_nonneg _) fun m => hzle m B
  have hz2 : ∀ B, Summable fun m => ‖z m B‖ ^ 2 := fun B =>
    (hdsq.mul_right ((G : ℝ) ^ 2)).of_nonneg_of_le (fun m => sq_nonneg _) fun m =>
      (pow_le_pow_left₀ (norm_nonneg _) (hzle m B) 2).trans_eq (mul_pow _ _ _)
  have hF : ∀ B A, HasSum (fun m => wave (z m B) m A) (cellSum Q G M s cell A B) := by
    intro B A
    have h1 : HasSum (fun m : ℕ => ∑ v ∈ range G,
        dcoef Q s m * cos (2 * π * m * (A - B * (cell * G + v : ℕ) / M)))
        (cellSum Q G M s cell A B) :=
      hasSum_sum fun v _ => hasSum_ctri Q hs hs2 _
    refine h1.congr_fun fun m => ?_
    simp only [wave, hz]
    rw [mul_assoc, sum_mul, Complex.re_ofReal_mul, Complex.re_sum, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← Complex.exp_add]
    congr 1
    rw [show -(2 * π * m * Complex.I * ((B * (cell * G + v : ℕ) / M : ℝ) : ℂ))
          + 2 * π * m * Complex.I * (A : ℂ)
        = ((2 * π * m * (A - B * (cell * G + v : ℕ) / M) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hA : ∀ B, ∫ A in (1 : ℝ)..2, cellSum Q G M s cell A B ^ 2 ≤ (∑' m, ‖z m B‖ ^ 2) / 2 :=
    fun B => integral_sq_le (fun m => z m B) (by simp [hz, dcoef_zero]) (hz1 B) (hz2 B) _ (hF B)
  have hzc : ∀ m, Continuous fun B => ‖z m B‖ ^ 2 := by
    intro m
    have : Continuous (z m) := by simp only [hz]; fun_prop
    exact this.norm.pow 2
  -- integrate over `B`
  set W : ℕ → ℝ := fun m => dcoef Q s m ^ 2 * (G * (1 + M / m)) with hW
  have hWs : Summable W := (hsumm.mul_left (G : ℝ)).congr fun m => by simp only [hW]; ring
  have hterm : ∀ m, ∫ B in (2 : ℝ)..3, ‖z m B‖ ^ 2 ≤ W m := by
    intro m
    have e : ∀ B, ‖z m B‖ ^ 2 = dcoef Q s m ^ 2 * ‖expSum G ((m : ℝ) / M * B)‖ ^ 2 :=
      fun B => by rw [hznorm, mul_pow]
    simp only [e, intervalIntegral.integral_const_mul, hW]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [dcoef_zero]
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have := integral_expSum_le G (c := (m : ℝ) / M) (div_pos hmR hMR)
    rwa [one_div_div] at this
  have hswap : HasSum (fun m => ∫ B in (2 : ℝ)..3, ‖z m B‖ ^ 2)
      (∫ B in (2 : ℝ)..3, ∑' m, ‖z m B‖ ^ 2) := by
    refine hasSum_integral_of_dominated_convergence (fun m _ => (dcoef Q s m * G) ^ 2)
      (fun m => (hzc m).aestronglyMeasurable) (fun m => Eventually.of_forall fun B _ => ?_)
      (Eventually.of_forall fun B _ => (hdsq.mul_right ((G : ℝ) ^ 2)).congr
        fun m => (mul_pow _ _ _).symm)
      intervalIntegrable_const (Eventually.of_forall fun B _ => (hz2 B).hasSum)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hzle m B) 2
  have htot : ∫ B in (2 : ℝ)..3, ∑' m, ‖z m B‖ ^ 2 ≤ ∑' m, W m := by
    rw [← hswap.tsum_eq]
    exact hswap.summable.tsum_le_tsum hterm hWs
  have hcont : Continuous fun B => ∫ A in (1 : ℝ)..2, cellSum Q G M s cell A B ^ 2 := by
    refine continuous_parametric_intervalIntegral_of_continuous' ?_ 1 2
    exact ((continuous_cellSum Q G M s cell).comp continuous_swap).pow 2
  have hcont2 : IntervalIntegrable (fun B => (∑' m, ‖z m B‖ ^ 2) / 2) volume 2 3 := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine (continuous_tsum hzc (hdsq.mul_right ((G : ℝ) ^ 2)) fun m B => ?_).div_const _
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hzle m B) 2
  have hW0 : 0 ≤ ∑' m, W m := tsum_nonneg fun m => by simp only [hW]; positivity
  refine (integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _) hcont2
    fun B _ => hA B).trans ?_
  rw [intervalIntegral.integral_div]
  refine (div_le_div_of_nonneg_right htot two_pos.le).trans ((half_le_self hW0).trans ?_)
  have e : ∑' m, W m = G * ∑' m : ℕ, dcoef Q s m ^ 2 * (1 + M / m) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m => by simp only [hW]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)

end ErdosHananiSignedCesaro
