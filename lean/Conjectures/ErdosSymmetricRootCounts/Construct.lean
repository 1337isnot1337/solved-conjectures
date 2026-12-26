import Conjectures.ErdosSymmetricRootCounts.Basic

/-!
# Tools for the examples

The examples are given by finite sets of simple roots in `(-1,1)`.
-/

namespace ErdosSymmetricRootCounts

open Polynomial Real
open scoped Classical

/-- `∏ |x - s|` over the roots. -/
noncomputable def prodDist (S : Finset ℝ) (x : ℝ) : ℝ := ∏ s ∈ S, |x - s|

/-- The monic polynomial with these simple roots. -/
noncomputable def rootPoly (S : Finset ℝ) : ℂ[X] := ∏ s ∈ S, (X - C (s : ℂ))

/-- The value at zero is at least `c` times every value on `[-1,1]`. -/
def Good (S : Finset ℝ) (c : ℝ) : Prop :=
  ∀ x ∈ Set.Icc (-1 : ℝ) 1, c * prodDist S x ≤ prodDist S 0

/-- All roots lie in `(-1,1)`. -/
def Inside (S : Finset ℝ) : Prop := ∀ s ∈ S, s ∈ Set.Ioo (-1 : ℝ) 1

/-- `K` distinct roots, the `k`-th at scaled angular distance less than `k / κ`
(less than `t₁` for `k = 0`). -/
def Ladder (S : Finset ℝ) (n : ℕ) (κ t₁ : ℝ) (K : ℕ) : Prop :=
  ∃ ρ : ℕ → ℝ, Set.InjOn ρ (Set.Iio K) ∧ (∀ k < K, ρ k ∈ S) ∧
    (0 < K → (n : ℝ) * arcsin |ρ 0| < t₁) ∧ ∀ k, 1 ≤ k → k < K → (n : ℝ) * arcsin |ρ k| < k / κ

/-- An admissible example of degree `n` with central value at least `c` times the norm. -/
def Example (n : ℕ) (κ t₁ : ℝ) (K : ℕ) (c : ℝ) : Prop :=
  ∃ S : Finset ℝ, S.card = n ∧ Inside S ∧ Ladder S n κ t₁ K ∧ Good S c

lemma prodDist_nonneg (S : Finset ℝ) (x : ℝ) : 0 ≤ prodDist S x :=
  Finset.prod_nonneg fun _ _ => abs_nonneg _

lemma norm_eval_rootPoly (S : Finset ℝ) (x : ℝ) :
    ‖(rootPoly S).eval (x : ℂ)‖ = prodDist S x := by
  rw [rootPoly, eval_prod, norm_prod]
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [eval_sub, eval_X, eval_C, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma rootPoly_monic (S : Finset ℝ) : (rootPoly S).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma rootPoly_natDegree (S : Finset ℝ) : (rootPoly S).natDegree = S.card := by
  rw [rootPoly, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

lemma rootPoly_roots (S : Finset ℝ) : (rootPoly S).roots = S.val.map fun s : ℝ => (s : ℂ) := by
  have h : rootPoly S = ((S.val.map fun s : ℝ => (s : ℂ)).map fun a => X - C a).prod := by
    rw [rootPoly, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  rw [h, roots_multiset_prod_X_sub_C]

/-- A ladder gives the count strictly inside every window centred at `π/2`. -/
lemma strict_count_of_ladder {S : Finset ℝ} {n : ℕ} {d t₁ R : ℝ} (hS : Inside S) (hd : 0 < d)
    (ht₁ : 0 < t₁) (hRn : R ≤ n) (hL : Ladder S n (2 * d / π) t₁ ⌈2 * d / π * R⌉₊) :
    ∀ t, t₁ < t → t < R →
      2 * d * t / π < ((S.filter fun s => |s| < Real.sin (t / n)).card : ℝ) := by
  intro t ht htR
  obtain ⟨ρ, hinj, hmem, h0, hk⟩ := hL
  have hpi := pi_pos
  set κ := 2 * d / π with hκ
  have hκ0 : 0 < κ := by positivity
  have ht0 : 0 < t := ht₁.trans ht
  have hn0 : (0 : ℝ) < n := ht0.trans (htR.trans_le hRn)
  have htn : t / n ≤ π / 2 := by
    have : t / n ≤ 1 := (div_le_one hn0).2 (htR.le.trans hRn)
    linarith [Real.two_le_pi]
  have htn0 : 0 ≤ t / n := by positivity
  set m := ⌊κ * t⌋₊ with hm
  have hmK : m < ⌈κ * R⌉₊ := by
    rw [hm, Nat.floor_lt (by positivity), ]
    exact (mul_lt_mul_of_pos_left htR hκ0).trans_le (Nat.le_ceil _)
  have hsub : (Finset.range (m + 1)).image ρ ⊆ S.filter fun s => |s| < Real.sin (t / n) := by
    intro s hs
    obtain ⟨k, hkm, rfl⟩ := Finset.mem_image.1 hs
    have hkm' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hkm)
    have hkK : k < ⌈κ * R⌉₊ := hkm'.trans_lt hmK
    refine Finset.mem_filter.2 ⟨hmem k hkK, ?_⟩
    have harc : (n : ℝ) * arcsin |ρ k| < t := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact (h0 (by omega)).trans ht
      · refine (hk k hk1 hkK).trans_le ?_
        rw [div_le_iff₀ hκ0, mul_comm]
        exact le_trans (by exact_mod_cast hkm') (Nat.floor_le (by positivity))
    have h1 : arcsin |ρ k| < t / n := by
      rw [lt_div_iff₀ hn0, mul_comm]
      exact harc
    have h2 : |ρ k| ≤ 1 := by
      have := hS _ (hmem k hkK)
      exact abs_le.2 ⟨this.1.le, this.2.le⟩
    have h3 := Real.sin_lt_sin_of_lt_of_le_pi_div_two
      (le_trans (by linarith) (Real.arcsin_nonneg.2 (abs_nonneg (ρ k)))) htn h1
    rwa [Real.sin_arcsin (le_trans (by norm_num) (abs_nonneg _)) h2] at h3
  have hcard : m + 1 ≤ (S.filter fun s => |s| < Real.sin (t / n)).card := by
    refine le_trans ?_ (Finset.card_le_card hsub)
    rw [Finset.card_image_of_injOn, Finset.card_range]
    refine hinj.mono fun k hk => ?_
    exact (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_coe.1 hk))).trans_lt hmK
  have h2 : 2 * d * t / π = κ * t := by
    rw [hκ]
    ring
  rw [h2]
  refine lt_of_lt_of_le (Nat.lt_floor_add_one _) ?_
  exact_mod_cast hcard

/-- The roots of `rootPoly S` in the window centred at `π/2`. -/
lemma windowCount_rootPoly (S : Finset ℝ) {n : ℕ} {t : ℝ} (ht : 0 ≤ t / n)
    (htn : t / n ≤ π / 2) :
    windowCount (rootPoly S) n (π / 2) t = (S.filter fun s => |s| ≤ Real.sin (t / n)).card := by
  have hpi := pi_pos
  have hsin : 0 ≤ Real.sin (t / n) := Real.sin_nonneg_of_nonneg_of_le_pi ht (by linarith)
  rw [windowCount, rootPoly_roots, Multiset.filter_map, Multiset.card_map, Finset.card_def,
    Finset.filter_val]
  refine congrArg _ (Multiset.filter_congr fun s _ => ?_)
  simp only [Function.comp_apply, Complex.ofReal_im, Complex.ofReal_re, true_and,
    Real.cos_pi_div_two_sub, add_comm (π / 2), Real.cos_add_pi_div_two]
  rw [Set.uIcc_of_ge (by linarith), Set.mem_Icc, abs_le]

/-- A ladder gives the combined count for the window centred at `π/2`. -/
lemma count_of_ladder {S : Finset ℝ} {n : ℕ} {d t₁ R : ℝ} (hS : Inside S) (hd : 0 < d)
    (ht₁ : 0 < t₁) (hRn : R ≤ n) (hL : Ladder S n (2 * d / π) t₁ ⌈2 * d / π * R⌉₊) :
    HasCombinedCount (rootPoly S) n (π / 2) d t₁ R := by
  intro t ht htR
  have ht0 : 0 < t := ht₁.trans ht
  have hn0 : (0 : ℝ) < n := ht0.trans (htR.trans_le hRn)
  have htn : t / n ≤ π / 2 := by
    have : t / n ≤ 1 := (div_le_one hn0).2 (htR.le.trans hRn)
    linarith [Real.two_le_pi]
  rw [windowCount_rootPoly S (by positivity) htn]
  refine (strict_count_of_ladder hS hd ht₁ hRn hL t ht htR).trans_le ?_
  exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right S fun _ _ h => le_of_lt h)

lemma intervalNorm_rootPoly_le {S : Finset ℝ} {c : ℝ} (hc : 0 < c) (h : Good S c) :
    c * intervalNorm (rootPoly S) ≤ ‖(rootPoly S).eval 0‖ := by
  have h0 : ‖(rootPoly S).eval 0‖ = prodDist S 0 := by
    rw [← norm_eval_rootPoly, Complex.ofReal_zero]
  rw [h0, ← le_div_iff₀' hc]
  refine intervalNorm_le _ fun x hx => ?_
  rw [norm_eval_rootPoly, le_div_iff₀' hc]
  exact h x hx

/-- Extra factors which cost at most three in the norm. -/
lemma exists_padding (S : Finset ℝ) (k : ℕ) : ∃ T : Finset ℝ, Disjoint S T ∧ T.card = k ∧
    Inside T ∧ ∀ x ∈ Set.Icc (-1 : ℝ) 1, prodDist T x ≤ 3 * prodDist T 0 := by
  have pairs : ∀ j : ℕ, ∃ T : Finset ℝ, Disjoint S T ∧ T.card = 2 * j ∧ Inside T ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, prodDist T x ≤ prodDist T 0 := by
    intro j
    induction j with
    | zero => exact ⟨∅, by simp, by simp, by simp [Inside], by simp [prodDist]⟩
    | succ j ih =>
      obtain ⟨T, hd, hc, hi, hb⟩ := ih
      obtain ⟨y, hy, hyn⟩ := (Set.Ioo_infinite (by norm_num : (3 / 4 : ℝ) < 1)).exists_notMem_finset
        ((S ∪ T) ∪ (S ∪ T).image Neg.neg)
      rw [Finset.mem_union, not_or] at hyn
      have hy1 : y ∉ S ∪ T := hyn.1
      have hy2 : -y ∉ S ∪ T := fun h => hyn.2 (Finset.mem_image.2 ⟨-y, h, neg_neg y⟩)
      rw [Finset.mem_union, not_or] at hy1 hy2
      have hne : y ≠ -y := by
        have := hy.1
        intro h
        linarith
      have h1 : y ∉ insert (-y) T := by
        rw [Finset.mem_insert, not_or]
        exact ⟨hne, hy1.2⟩
      have hp : ∀ x, prodDist (insert y (insert (-y) T)) x = |x ^ 2 - y ^ 2| * prodDist T x := by
        intro x
        rw [prodDist, Finset.prod_insert h1, Finset.prod_insert hy2.2, ← mul_assoc, ← abs_mul,
          prodDist]
        ring_nf
      refine ⟨insert y (insert (-y) T), ?_, ?_, ?_, fun x hx => ?_⟩
      · rw [Finset.disjoint_insert_right, Finset.disjoint_insert_right]
        exact ⟨hy1.1, hy2.1, hd⟩
      · rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem hy2.2, hc]
        ring
      · intro s hs
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact ⟨by linarith [hy.1], hy.2⟩
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
        exact hi s hs
      · rw [hp, hp]
        refine mul_le_mul ?_ (hb x hx) (prodDist_nonneg _ _) (abs_nonneg _)
        have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
        have hy3 : (9 / 16 : ℝ) ≤ y ^ 2 := by nlinarith [hy.1]
        rw [zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg y)]
        exact abs_le.2 ⟨by nlinarith [sq_nonneg x], by linarith⟩
  obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' k
  · obtain ⟨T, hd, hc, hi, hb⟩ := pairs j
    exact ⟨T, hd, by omega, hi, fun x hx => (hb x hx).trans
      (le_mul_of_one_le_left (prodDist_nonneg _ _) (by norm_num))⟩
  · obtain ⟨T, hd, hc, hi, hb⟩ := pairs j
    obtain ⟨y, hy, hyn⟩ := (Set.Ioo_infinite (by norm_num : (1 / 2 : ℝ) < 1)).exists_notMem_finset
      (S ∪ T)
    rw [Finset.mem_union, not_or] at hyn
    have hp : ∀ x, prodDist (insert y T) x = |x - y| * prodDist T x := by
      intro x
      rw [prodDist, Finset.prod_insert hyn.2, prodDist]
    refine ⟨insert y T, ?_, ?_, ?_, fun x hx => ?_⟩
    · rw [Finset.disjoint_insert_right]
      exact ⟨hyn.1, hd⟩
    · rw [Finset.card_insert_of_notMem hyn.2]
      omega
    · intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact ⟨by linarith [hy.1], hy.2⟩
      exact hi s hs
    · rw [hp, hp, ← mul_assoc]
      refine mul_le_mul ?_ (hb x hx) (prodDist_nonneg _ _)
        (mul_nonneg (by norm_num) (abs_nonneg _))
      have hy0 : (0 : ℝ) ≤ y := by linarith [hy.1]
      rw [zero_sub, abs_neg, abs_of_nonneg hy0]
      exact abs_le.2 ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.1]⟩

/-- Padding an example up to degree `n`. -/
lemma example_of_le {S : Finset ℝ} {n K : ℕ} {κ t₁ c : ℝ} (hn : S.card ≤ n) (hS : Inside S)
    (hL : Ladder S n κ t₁ K) (h : Good S c) : Example n κ t₁ K (c / 3) := by
  obtain ⟨T, hd, hcard, hi, hb⟩ := exists_padding S (n - S.card)
  have hp : ∀ x, prodDist (S ∪ T) x = prodDist S x * prodDist T x := fun x => by
    rw [prodDist, Finset.prod_union hd]
    rfl
  refine ⟨S ∪ T, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.card_union_of_disjoint hd, hcard]
    omega
  · intro s hs
    rcases Finset.mem_union.1 hs with hs | hs
    exacts [hS s hs, hi s hs]
  · obtain ⟨ρ, h1, h2, h3, h4⟩ := hL
    exact ⟨ρ, h1, fun k hk => Finset.mem_union_left _ (h2 k hk), h3, h4⟩
  · rw [hp, hp]
    have := mul_le_mul (h x hx) (hb x hx) (prodDist_nonneg _ _) (prodDist_nonneg _ _)
    calc c / 3 * (prodDist S x * prodDist T x) = c * prodDist S x * prodDist T x / 3 := by ring
      _ ≤ prodDist S 0 * (3 * prodDist T 0) / 3 := by
        exact div_le_div_of_nonneg_right this (by norm_num)
      _ = prodDist S 0 * prodDist T 0 := by ring

/-! ### Chebyshev polynomials -/

/-- A set of `N` zeros of `T_N` gives its factorization. -/
lemma abs_chebyshev_eq {N : ℕ} {S : Finset ℝ} (hc : S.card = N)
    (hS : ∀ s ∈ S, ∃ k < N, s = cos ((2 * k + 1) * π / (2 * N))) (x : ℝ) :
    |(Chebyshev.T ℝ N).eval x| = 2 ^ (N - 1) * prodDist S x := by
  have hsub : S ⊆ (Finset.range N).image fun k : ℕ => cos ((2 * k + 1) * π / (2 * N)) := by
    intro s hs
    obtain ⟨k, hk, rfl⟩ := hS s hs
    exact Finset.mem_image.2 ⟨k, Finset.mem_range.2 hk, rfl⟩
  have heq : S = (Finset.range N).image fun k : ℕ => cos ((2 * k + 1) * π / (2 * N)) :=
    Finset.eq_of_subset_of_card_le hsub (hc ▸ Finset.card_image_le.trans (by simp))
  have hroots : (Chebyshev.T ℝ N).roots = S.val := by
    rw [Chebyshev.roots_T_real, ← heq]
  have hdeg : (Chebyshev.T ℝ N).natDegree = N := by
    rw [Chebyshev.natDegree_T, Int.natAbs_natCast]
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Chebyshev.T ℝ N)
    (by rw [hroots, hdeg, ← Finset.card_def, hc])
  rw [hroots, Chebyshev.leadingCoeff_T, Int.natAbs_natCast] at h
  conv_lhs => rw [← h]
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (N - 1))]
  congr 1
  rw [prodDist, ← Finset.abs_prod, Finset.prod_eq_multiset_prod]
  congr 2
  exact Multiset.map_congr rfl fun s _ => by simp

/-- The positive zeros of an even Chebyshev polynomial. -/
noncomputable def evenZero (H j : ℕ) : ℝ := sin ((j + 1 / 2) * π / (2 * H))

/-- The positive zeros of an odd Chebyshev polynomial. -/
noncomputable def oddZero (h j : ℕ) : ℝ := sin ((j + 1) * π / (2 * h + 1))

lemma card_symm (H : ℕ) (f : ℕ → ℝ) (hf : Set.InjOn f (Set.Iio H))
    (hpos : ∀ j < H, 0 < f j) :
    ((Finset.range H).image f ∪ (Finset.range H).image fun j => -f j).card = 2 * H ∧
      (0 : ℝ) ∉ (Finset.range H).image f ∪ (Finset.range H).image fun j => -f j := by
  have h1 : Set.InjOn f (Finset.range H) := by
    rwa [Finset.coe_range]
  have h2 : Set.InjOn (fun j => -f j) (Finset.range H) := fun a ha b hb h =>
    h1 ha hb (neg_inj.1 h)
  have hd : Disjoint ((Finset.range H).image f) ((Finset.range H).image fun j => -f j) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨j, hj, h⟩ := Finset.mem_image.1 hb
    linarith [hpos i (Finset.mem_range.1 hi), hpos j (Finset.mem_range.1 hj)]
  refine ⟨?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn h1,
      Finset.card_image_of_injOn h2, Finset.card_range]
    ring
  · rw [Finset.mem_union, not_or]
    constructor
    · intro h
      obtain ⟨i, hi, h'⟩ := Finset.mem_image.1 h
      linarith [hpos i (Finset.mem_range.1 hi)]
    · intro h
      obtain ⟨i, hi, h'⟩ := Finset.mem_image.1 h
      linarith [hpos i (Finset.mem_range.1 hi)]

lemma angle_injOn {H : ℕ} {a D : ℝ} (hD : 0 < D) (ha : 0 < a) (hH : (H - 1 + a) / D < 1 / 2) :
    Set.InjOn (fun j : ℕ => sin ((j + a) * π / D)) (Set.Iio H) ∧
      ∀ j < H, 0 < sin ((j + a) * π / D) := by
  have hpi := pi_pos
  have key : ∀ j < H, (j + a) * π / D ∈ Set.Ioo 0 (π / 2) := by
    intro j hj
    have h1 : (j : ℝ) + 1 ≤ H := by exact_mod_cast hj
    refine ⟨by positivity, ?_⟩
    have h2 : (j + a) / D < 1 / 2 :=
      lt_of_le_of_lt (div_le_div_of_nonneg_right (by linarith) hD.le) hH
    have := mul_lt_mul_of_pos_right h2 hpi
    rw [div_mul_eq_mul_div] at this
    linarith
  refine ⟨fun i hi j hj h => ?_, fun j hj => ?_⟩
  · have h1 := key i hi
    have h2 := key j hj
    have := Real.injOn_sin ⟨by linarith [h1.1], h1.2.le⟩ ⟨by linarith [h2.1], h2.2.le⟩ h
    rw [div_left_inj' hD.ne', mul_left_inj' hpi.ne', add_left_inj] at this
    exact_mod_cast this
  · exact Real.sin_pos_of_pos_of_lt_pi (key j hj).1 (by linarith [(key j hj).2])

lemma evenZero_facts {H : ℕ} (hH : 0 < H) :
    Set.InjOn (evenZero H) (Set.Iio H) ∧ ∀ j < H, 0 < evenZero H j := by
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  refine angle_injOn (D := 2 * H) (a := 1 / 2) (by positivity) (by norm_num) ?_
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma oddZero_facts (h : ℕ) :
    Set.InjOn (oddZero h) (Set.Iio h) ∧ ∀ j < h, 0 < oddZero h j := by
  refine angle_injOn (D := 2 * h + 1) (a := 1) (by positivity) one_pos ?_
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma evenZero_mem (H j : ℕ) (hj : j < H) :
    (∃ k < 2 * H, evenZero H j = cos ((2 * k + 1) * π / (2 * (2 * H : ℕ)))) ∧
      ∃ k < 2 * H, -evenZero H j = cos ((2 * k + 1) * π / (2 * (2 * H : ℕ))) := by
  have hH : (H : ℝ) ≠ 0 := by
    have : H ≠ 0 := by omega
    exact_mod_cast this
  refine ⟨⟨H - 1 - j, by omega, ?_⟩, ⟨H + j, by omega, ?_⟩⟩
  · rw [evenZero, ← Real.cos_pi_div_two_sub]
    congr 1
    have : ((H - 1 - j : ℕ) : ℝ) = H - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [this]
    push_cast
    field_simp
    ring
  · rw [evenZero, ← Real.sin_neg, ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    field_simp
    ring

/-- The zeros of `T_{2H}`. -/
noncomputable def evenZeros (H : ℕ) : Finset ℝ :=
  (Finset.range H).image (evenZero H) ∪ (Finset.range H).image fun j => -evenZero H j

lemma abs_chebyshev_even {H : ℕ} (hH : 0 < H) (x : ℝ) :
    |(Chebyshev.T ℝ (2 * H : ℕ)).eval x| = 2 ^ (2 * H - 1) * prodDist (evenZeros H) x := by
  refine abs_chebyshev_eq (N := 2 * H)
    (card_symm H _ (evenZero_facts hH).1 (evenZero_facts hH).2).1 (fun s hs => ?_) x
  rcases Finset.mem_union.1 hs with hs | hs <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs
  · exact (evenZero_mem H j (Finset.mem_range.1 hj)).1
  · exact (evenZero_mem H j (Finset.mem_range.1 hj)).2

/-- The nonzero zeros of `T_{2h+1}`. -/
noncomputable def oddZeros (h : ℕ) : Finset ℝ :=
  (Finset.range h).image (oddZero h) ∪ (Finset.range h).image fun j => -oddZero h j

lemma abs_chebyshev_odd (h : ℕ) (x : ℝ) :
    |(Chebyshev.T ℝ (2 * h + 1 : ℕ)).eval x| = 2 ^ (2 * h) * (|x| * prodDist (oddZeros h) x) := by
  have hf := oddZero_facts h
  have hc := card_symm h _ hf.1 hf.2
  have h2 : (2 : ℝ) * h + 1 ≠ 0 := by positivity
  have := abs_chebyshev_eq (N := 2 * h + 1) (S := insert 0 (oddZeros h))
    (by rw [Finset.card_insert_of_notMem (show (0 : ℝ) ∉ oddZeros h from hc.2),
      show (oddZeros h).card = 2 * h from hc.1]) (fun s hs => ?_) x
  · rw [this, Nat.add_sub_cancel, prodDist,
      Finset.prod_insert (show (0 : ℝ) ∉ oddZeros h from hc.2), sub_zero, prodDist]
  have zero : ∃ k < 2 * h + 1, (0 : ℝ) = cos ((2 * k + 1) * π / (2 * (2 * h + 1 : ℕ))) := by
    refine ⟨h, by omega, ?_⟩
    rw [← Real.cos_pi_div_two]
    congr 1
    push_cast
    field_simp
  rcases Finset.mem_insert.1 hs with rfl | hs
  · exact zero
  rcases Finset.mem_union.1 hs with hs | hs <;> obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hs <;>
    have hj := Finset.mem_range.1 hj
  · refine ⟨h - 1 - j, by omega, ?_⟩
    rw [oddZero, ← Real.cos_pi_div_two_sub]
    congr 1
    have : ((h - 1 - j : ℕ) : ℝ) = h - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [this]
    push_cast
    field_simp
    ring
  · refine ⟨h + 1 + j, by omega, ?_⟩
    rw [oddZero, ← Real.sin_neg, ← Real.cos_pi_div_two_sub]
    congr 1
    push_cast
    field_simp
    ring

end ErdosSymmetricRootCounts
