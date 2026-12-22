import Conjectures.ErdosMinimumOverlapMoments
import Conjectures.ErdosMinimumOverlapMoments.MixtureCheck
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions

/-!
# The two-prefix exclusion for the published step profiles

Soundness of the integer checks in `MixtureCheck.lean`, and the resulting exclusion: no reweighting
of the 262 listed profiles, with optional color exchanges, that keeps every averaged native tent
overlap at or below `0.382` has the prefix Gram matrix of a single measurable density.
-/

set_option autoImplicit false

open MeasureTheory Set Finset
open scoped BigOperators

namespace ErdosMinimumOverlapMoments

/-! ## Reading correlations from a packed product -/

section Packing
open Polynomial

/-- The polynomial with the listed coefficients. -/
noncomputable def toPoly : List ℕ → ℕ[X]
  | [] => 0
  | a :: l => C a + X * toPoly l

lemma eval_toPoly (B : ℕ) (l : List ℕ) : (toPoly l).eval B = pack B l := by
  induction l with
  | nil => simp [toPoly, pack]
  | cons a l ih => simp [toPoly, pack, ih]

lemma coeff_toPoly (l : List ℕ) (k : ℕ) : (toPoly l).coeff k = l.getD k 0 := by
  induction l generalizing k with
  | nil => simp [toPoly]
  | cons a l ih =>
    cases k with
    | zero => simp [toPoly]
    | succ k => simp [toPoly, ih]

lemma pack_one (l : List ℕ) : pack 1 l = l.sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [pack, ih]

lemma coeff_le_eval_one (p : ℕ[X]) (e : ℕ) : p.coeff e ≤ p.eval 1 := by
  rw [eval_eq_sum_range]
  simp only [one_pow, mul_one]
  by_cases h : e ≤ p.natDegree
  · exact Finset.single_le_sum (f := fun i => p.coeff i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact Nat.zero_le _

lemma digit_eval {B : ℕ} (hB : 0 < B) (e : ℕ) : ∀ p : ℕ[X], (∀ i, p.coeff i < B) →
    p.eval B / B ^ e % B = p.coeff e := by
  induction e with
  | zero =>
    intro p hp
    conv_lhs => rw [← divX_mul_X_add p]
    simp only [eval_add, eval_mul, eval_X, eval_C, pow_zero, Nat.div_one]
    rw [Nat.mul_add_mod', Nat.mod_eq_of_lt (hp 0)]
  | succ e ih =>
    intro p hp
    have h := ih (divX p) (fun i => by rw [coeff_divX]; exact hp _)
    rw [coeff_divX] at h
    conv_lhs => rw [← divX_mul_X_add p]
    simp only [eval_add, eval_mul, eval_X, eval_C]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_comm _ B,
      Nat.mul_add_div hB, Nat.div_eq_of_lt (hp 0), add_zero]
    exact h

end Packing

/-- The correlation at lag `j` of two lists of 192 heights. -/
def corr (a b : List ℕ) (j : ℕ) : ℕ := ∑ k ∈ Finset.range 192, a.getD k 0 * b.getD (k + j) 0

set_option exponentiation.threshold 300 in
lemma packBase_pos : 0 < packBase := Nat.two_pow_pos 288

lemma getD_out {l : List ℕ} {m : ℕ} (h : l.length ≤ m) : l.getD m 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

lemma getD_reverse_eq {b : List ℕ} (hb : b.length = 192) {m : ℕ} (hm : m ≤ 191) :
    b.reverse.getD m 0 = b.getD (191 - m) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega), hb]

lemma coeff_product {a b : List ℕ} (hb : b.length = 192) {j : ℕ} (hj : j ≤ 191) :
    (toPoly a * toPoly b.reverse).coeff (191 - j) = corr a b j := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_toPoly]
  unfold corr
  refine Finset.sum_subset_zero_on_sdiff (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_
  · rw [Finset.mem_range] at hk ⊢; omega
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
    rw [getD_out (l := b) (by omega), mul_zero]
  · rw [Finset.mem_range] at hk
    rw [getD_reverse_eq hb (by omega)]
    congr 2; omega

lemma packed_multDot {a b l : List ℕ} (hb : b.length = 192) (hl : l.length ≤ 150)
    (hlt : a.sum * b.sum * (l.sum * 6) < packBase) :
    multDot (pack packBase a * pack packBase b.reverse) l =
      ∑ i ∈ Finset.range 150, l.getD i 0 * (corr a b i + 4 * corr a b (i + 1) + corr a b (i + 2)) := by
  set P := toPoly a * toPoly b.reverse with hP
  set T := toPoly [1, 4, 1] with hT
  have h1 : pack packBase a * pack packBase b.reverse * (pack packBase l * pack packBase [1, 4, 1]) =
      (P * (toPoly l * T)).eval packBase := by
    simp only [hP, hT, Polynomial.eval_mul, eval_toPoly]
  have hc : ∀ i, (P * (toPoly l * T)).coeff i < packBase := fun i => by
    refine (coeff_le_eval_one _ i).trans_lt ?_
    simp only [hP, hT, Polynomial.eval_mul, eval_toPoly, pack_one, List.sum_reverse]
    simpa using hlt
  unfold multDot
  rw [h1, digit_eval packBase_pos 191 _ hc,
    show P * (toPoly l * T) = toPoly l * (T * P) by ring, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_toPoly]
  symm
  refine Finset.sum_subset_zero_on_sdiff (fun k hk => ?_) (fun k hk => ?_) fun k hk => ?_
  · rw [Finset.mem_range] at hk ⊢; omega
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
    rw [getD_out (l := l) (by omega), zero_mul]
  · rw [Finset.mem_range] at hk
    refine congrArg (l.getD k 0 * ·) ?_
    obtain ⟨e, he⟩ : ∃ e, 191 - k = e + 2 := ⟨189 - k, by omega⟩
    have hTP : (T * P).coeff (e + 2) = P.coeff (e + 2) + 4 * P.coeff (e + 1) + P.coeff e := by
      have : T * P = P + Polynomial.X * (Polynomial.C 4 * P) + Polynomial.X * (Polynomial.X * P) := by
        simp only [hT, toPoly, Polynomial.C_1]; ring
      rw [this]
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    rw [he, hTP, ← coeff_product hb (show k ≤ 191 by omega),
      ← coeff_product hb (show k + 1 ≤ 191 by omega), ← coeff_product hb (show k + 2 ≤ 191 by omega),
      show 191 - k = e + 2 by omega, show 191 - (k + 1) = e + 1 by omega,
      show 191 - (k + 2) = e by omega]

/-! ## Step profiles on the native grid -/

noncomputable section

/-- The density with spin `z k` on the native cell `[2k/n, 2(k+1)/n)`. -/
def stepDensity (n : ℕ) (z : ℕ → ℝ) (x : ℝ) : ℝ := (1 + z ⌊x / (2 / n)⌋₊) / 2

/-- Heights of the two colors on the native cells, extended by zero. -/
def cellVal (n : ℕ) (z : ℕ → ℝ) (c : Bool) (k : ℤ) : ℝ :=
  if 0 ≤ k ∧ k < n then (1 + (if c then z k.toNat else -z k.toNat)) / 2 else 0

lemma stepDensity_isDensity (n : ℕ) {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) :
    IsDensity (stepDensity n z) where
  measurable := ((measurable_const.add ((measurable_of_countable z).comp
    (Nat.measurable_floor.comp (measurable_id.div_const _)))).div_const 2)
  mem_unit x _ := by
    have := abs_le.1 (hz ⌊x / (2 / n)⌋₊)
    unfold stepDensity
    constructor <;> linarith

lemma meshColor_step {n : ℕ} (hn : 0 < n) (z : ℕ → ℝ) (c : Bool) (k : ℤ) {x : ℝ}
    (hx : x ∈ Set.Ioo (k : ℝ) (k + 1)) :
    meshColor (stepDensity n z) n c x = cellVal n z c k := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold cellVal
  split_ifs with hk hc
  iterate 2
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk.1
    have hm : m < n := by exact_mod_cast hk.2
    have hm' : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
    rw [Int.cast_natCast] at hx
    have hmem : 2 / (n : ℝ) * x ∈ Set.Icc (0 : ℝ) 2 :=
      (mesh_mem hn).2 ⟨(Nat.cast_nonneg m).trans hx.1.le, hx.2.le.trans hm'⟩
    have hfl : ⌊2 / (n : ℝ) * x / (2 / n)⌋₊ = m := by
      rw [mul_div_cancel_left₀ _ (by positivity : (2 / (n : ℝ)) ≠ 0)]
      exact (Nat.floor_eq_iff ((Nat.cast_nonneg m).trans hx.1.le)).2 ⟨hx.1.le, hx.2⟩
    cases c <;>
      simp only [meshColor, color, Set.indicator_of_mem hmem, stepDensity, hfl,
        Int.toNat_natCast] at hc ⊢ <;> first | contradiction | ring
  · refine meshColor_eq_zero hn c fun h => hk ?_
    have h1 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [h.1, hx.2]
    have h2 : (k : ℝ) < ((n : ℤ) : ℝ) := by push_cast; linarith [h.2, hx.1]
    have h1' : -1 < k := by exact_mod_cast h1
    have h2' : k < n := by exact_mod_cast h2
    exact ⟨by omega, h2'⟩

lemma cellMass_step {n : ℕ} (hn : 0 < n) {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) (c : Bool) (i : ℤ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    cellMass (stepDensity n z) n c i u = u * cellVal n z c (i - 1) + (1 - u) * cellVal n z c i := by
  have hU := (stepDensity_isDensity n hz).unitFun n c
  have e1 : ∫ x in ((i : ℝ) - u)..i, meshColor (stepDensity n z) n c x =
      ∫ x in ((i : ℝ) - u)..i, cellVal n z c (i - 1) :=
    intervalIntegral.integral_congr_Ioo_of_le (by linarith [hu.1]) fun x hx =>
      meshColor_step hn z c _ ⟨by push_cast; linarith [hx.1, hu.2], by push_cast; linarith [hx.2]⟩
  have e2 : ∫ x in (i : ℝ)..(i + 1 - u), meshColor (stepDensity n z) n c x =
      ∫ x in (i : ℝ)..(i + 1 - u), cellVal n z c i :=
    intervalIntegral.integral_congr_Ioo_of_le (by linarith [hu.2]) fun x hx =>
      meshColor_step hn z c _ ⟨hx.1, by linarith [hx.2, hu.1]⟩
  rw [cellMass, slide, ← intervalIntegral.integral_add_adjacent_intervals
    (hU.intervalIntegrable _ (i : ℝ)) (hU.intervalIntegrable (i : ℝ) _), e1, e2,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

/-- Native correlation of the two colors at lag `j`. -/
def nativeCorr (n : ℕ) (z : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, cellVal n z true k * cellVal n z false ((k + j : ℕ) : ℤ)

lemma sum_Icc_cast (n : ℕ) (φ : ℤ → ℝ) :
    ∑ i ∈ Finset.Icc (0 : ℤ) n, φ i = ∑ k ∈ Finset.range (n + 1), φ k := by
  refine Finset.sum_nbij' (fun i : ℤ => i.toNat) (fun k : ℕ => (k : ℤ)) ?_ ?_ ?_ ?_ ?_
  all_goals intro a ha; simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Int.toNat_of_nonneg ha.1]

lemma integral_affine_mul (a a' b b' : ℝ) :
    ∫ u in (0 : ℝ)..1, (u * a' + (1 - u) * a) * (u * b' + (1 - u) * b) =
      (2 * (a' * b') + a' * b + a * b' + 2 * (a * b)) / 6 := by
  have hid : ∫ u in (0 : ℝ)..1, u = 1 / 2 := by rw [integral_id]; norm_num
  have hid2 : ∫ u in (0 : ℝ)..1, u ^ 2 = 1 / 3 := by rw [integral_pow]; norm_num
  rw [intervalIntegral.integral_congr
    (g := fun u => (a' - a) * (b' - b) * u ^ 2 + (a * (b' - b) + b * (a' - a)) * u + a * b)
    (fun u _ => by simp only; ring),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _) (by simp),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hid, hid2]
  simp; ring

lemma cellVal_out (n : ℕ) (z : ℕ → ℝ) (c : Bool) {k : ℤ} (hk : ¬ (0 ≤ k ∧ k < n)) :
    cellVal n z c k = 0 := ite_eq_right hk

/-- The tent averages at positive knots, by integrating the piecewise linear overlap. -/
theorem tentOverlap_step {n : ℕ} (hn : 0 < n) {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) (j : ℕ) :
    tentOverlap (stepDensity n z) n ((j + 1 : ℕ) : ℤ) =
      2 / n * ((nativeCorr n z j + 4 * nativeCorr n z (j + 1) + nativeCorr n z (j + 2)) / 6) := by
  rw [← lag_eq_tentOverlap (stepDensity_isDensity n hz) hn]
  congr 1
  let a : ℤ → ℝ := cellVal n z true
  let b : ℤ → ℝ := cellVal n z false
  have h1 : ∀ i : ℤ, ∫ u in (0 : ℝ)..1, cellMass (stepDensity n z) n true i u *
      cellMass (stepDensity n z) n false (i + ((j + 1 : ℕ) : ℤ)) u =
      (2 * (a (i - 1) * b (i + j)) + a (i - 1) * b (i + j + 1) + a i * b (i + j) +
        2 * (a i * b (i + j + 1))) / 6 := fun i => by
    rw [← integral_affine_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [cellMass_step hn hz _ _ hu, a, b]
    push_cast
    rw [show i + ((j : ℤ) + 1) - 1 = i + j by ring, show i + ((j : ℤ) + 1) = i + j + 1 by ring]
  simp only [h1]
  have s1 : ∀ m : ℕ, ∑ k ∈ Finset.range (n + 1), a ((k : ℤ) - 1) * b (k + m) =
      nativeCorr n z (m + 1) := fun m => by
    rw [Finset.sum_range_succ']
    have h0 : a (((0 : ℕ) : ℤ) - 1) = 0 := cellVal_out n z true (by simp)
    rw [h0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 + m = k + (m + 1) by ring]
  have s2 : ∀ m : ℕ, ∑ k ∈ Finset.range (n + 1), a (k : ℤ) * b (k + m) = nativeCorr n z m :=
    fun m => by
    rw [Finset.sum_range_succ]
    have h0 : a ((n : ℕ) : ℤ) = 0 := cellVal_out n z true (by simp)
    rw [h0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; rfl
  have r1 := s1 j
  have r2 := s1 (j + 1)
  have r3 := s2 j
  have r4 := s2 (j + 1)
  push_cast at r1 r2 r3 r4
  simp only [← add_assoc] at r1 r2 r3 r4
  rw [sum_Icc_cast, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, r1, r2, r3, r4]
  ring

/-- The prefix masses of a step profile are affine in the offset. -/
theorem prefixMass_step {n : ℕ} (hn : 0 < n) {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) {k : ℕ} (hk : k < n)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    prefixMass (stepDensity n z) n (k + 1) u = ∑ i ∈ Finset.range k, z i + (1 - u) * z k := by
  have hs : ∀ i : ℕ, i < n → cellVal n z true i - cellVal n z false i = z i := fun i hi => by
    have : (0 : ℤ) ≤ i ∧ (i : ℤ) < n := ⟨by omega, by omega⟩
    simp only [cellVal, this, and_self, ite_true, Int.toNat_natCast]
    simp; ring
  have hcell : ∀ i : ℤ, signedCell (stepDensity n z) n i u =
      u * (cellVal n z true (i - 1) - cellVal n z false (i - 1)) +
        (1 - u) * (cellVal n z true i - cellVal n z false i) := fun i => by
    rw [signedCell_eq_sub (stepDensity_isDensity n hz) hn, cellMass_step hn hz _ _ hu,
      cellMass_step hn hz _ _ hu]; ring
  induction k with
  | zero =>
    have h0 := hs 0 hn
    simp only [prefixMass, zero_add, Finset.sum_range_one, Finset.sum_range_zero, hcell]
    rw [h0, cellVal_out n z true (by simp), cellVal_out n z false (by simp)]; ring
  | succ k ih =>
    have h := ih (by omega)
    simp only [prefixMass] at h ⊢
    rw [Finset.sum_range_succ, h, hcell, hs (k + 1) hk, Finset.sum_range_succ]
    rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) by push_cast; ring, hs k (by omega)]
    ring

lemma integral_affine_sq (p q : ℝ) :
    ∫ u in (0 : ℝ)..1, (p + (1 - u) * q) ^ 2 = p ^ 2 + p * q + q ^ 2 / 3 := by
  have h := integral_affine_mul (p + q) p (p + q) p
  rw [intervalIntegral.integral_congr (g := fun u => (u * p + (1 - u) * (p + q)) *
    (u * p + (1 - u) * (p + q))) (fun u _ => by simp only; ring), h]
  ring

end

/-! ## Soundness of the finite checks -/

noncomputable section

/-- Spins of a listed profile on the 192 native cells, with the colors exchanged when `s = true`. -/
def Atom.spin (A : Atom) (s : Bool) (k : ℕ) : ℝ := ((A.spins s).getD k 0 : ℤ) / (A.den : ℝ)

/-- The listed even step profile, with the colors exchanged when `s = true`. -/
def Atom.profile (A : Atom) (s : Bool) : ℝ → ℝ := stepDensity 192 (A.spin s)

lemma getD_map_neg (L : List ℤ) (k : ℕ) : (L.map fun x => -x).getD k 0 = -L.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases L[k]? <;> simp

/-- The Boolean flag exchanges the two colors. -/
theorem Atom.profile_true (A : Atom) (x : ℝ) : A.profile true x = 1 - A.profile false x := by
  unfold Atom.profile stepDensity Atom.spin Atom.spins
  simp only [ite_true, Bool.false_eq_true, ite_false, getD_map_neg]
  push_cast; ring

/-- The projected second moment of the two prefix masses at knots 33 and 66. -/
def prefixMoment (f : ℝ → ℝ) (v₁ v₂ : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (v₁ * prefixMass f 192 33 u + v₂ * prefixMass f 192 66 u) ^ 2

/-- The real form of a certified direction interval. -/
def BranchHolds (f : ℝ → ℝ) (b : Branch) : Prop :=
  ∀ t : ℝ, (b.k : ℝ) ≤ t * 2 ^ b.d → t * 2 ^ b.d ≤ (b.k : ℝ) + 1 →
    11 / 125 < prefixMoment f t ((if b.sign then 1 else -1) * (1 - t)) +
      ∑ i ∈ Finset.range 150, (b.mult.getD i 0 : ℝ) / 1024 *
        (tentOverlap f 192 ((i + 1 : ℕ) : ℤ) - 191 / 500)

lemma quadPos_sound {a b c k : ℤ} (ha : 0 ≤ a) (h : quadPos a b c k = true) {s : ℝ}
    (h1 : (k : ℝ) ≤ s) (h2 : s ≤ k + 1) : 0 < (a : ℝ) * s ^ 2 + b * s + c := by
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  simp only [quadPos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | ⟨h3, h4⟩) | ⟨h3, h4⟩
  · have h' : (b : ℝ) * b < 4 * a * c := by exact_mod_cast h
    have h5 : 0 < 4 * (a : ℝ) * (a * s ^ 2 + b * s + c) := by nlinarith [sq_nonneg (2 * a * s + b)]
    by_contra hn
    push Not at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ha') hn]
  · have h3' : (0 : ℝ) ≤ 2 * a * k + b := by exact_mod_cast h3
    have h4' : (0 : ℝ) < a * k * k + b * k + c := by exact_mod_cast h4
    nlinarith [mul_nonneg (sub_nonneg.2 h1) h3', mul_nonneg ha' (sq_nonneg (s - k))]
  · have h3' : 2 * (a : ℝ) * (k + 1) + b ≤ 0 := by exact_mod_cast h3
    have h4' : (0 : ℝ) < a * (k + 1) * (k + 1) + b * (k + 1) + c := by exact_mod_cast h4
    nlinarith [mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 h3'), mul_nonneg ha' (sq_nonneg (s - (k + 1)))]

lemma moment_form_nonneg (x y : ℤ) : 0 ≤ 3 * x * x + 3 * x * y + y * y := by
  nlinarith [sq_nonneg (3 * x + 2 * y), sq_nonneg x]

lemma sum_take_eq (L : List ℤ) (m : ℕ) :
    (L.take m).sum = ∑ i ∈ Finset.range m, L.getD i 0 := by
  induction L generalizing m with
  | nil => simp
  | cons a L ih =>
    cases m with
    | zero => simp
    | succ m => rw [Finset.sum_range_succ', List.take_succ_cons, List.sum_cons, ih]; simp [add_comm]

lemma natSum_eq (l : List ℕ) {N : ℕ} (h : l.length ≤ N) :
    l.sum = ∑ i ∈ Finset.range N, l.getD i 0 := by
  induction l generalizing N with
  | nil => simp
  | cons a l ih =>
    cases N with
    | zero => simp at h
    | succ N =>
      rw [Finset.sum_range_succ', List.sum_cons, ih (by simpa using h)]; simp [add_comm]

lemma getD_heights (L : List ℤ) (g : ℤ → ℕ) (k : ℕ) :
    (L.map g).getD k 0 = if k < L.length then g (L.getD k 0) else 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  split_ifs with h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

lemma sum_map_le (L : List ℤ) (g : ℤ → ℕ) (K : ℕ) (h : ∀ x ∈ L, g x ≤ K) :
    (L.map g).sum ≤ L.length * K := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have h1 := h a (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

/-- A list passing the finite checks satisfies every certified branch inequality. -/
theorem orientedCheck_sound {D : ℕ} {L : List ℤ} (h : orientedCheck D L = true) :
    (∀ k, |((L.getD k 0 : ℤ) : ℝ) / D| ≤ 1) ∧
      ∀ b ∈ coverBranches, BranchHolds (stepDensity 192 fun k => ((L.getD k 0 : ℤ) : ℝ) / D) b := by
  simp only [orientedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hD, hbase⟩, hlen⟩, hbd⟩, hmult⟩, hbr⟩ := h
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hbk : ∀ k, -(D : ℤ) ≤ L.getD k 0 ∧ L.getD k 0 ≤ D := fun k => by
    rw [List.getD_eq_getElem?_getD]
    by_cases hk : k < L.length
    · rw [List.getElem?_eq_getElem hk]; exact hbd _ (List.getElem_mem hk)
    · rw [List.getElem?_eq_none (by omega)]; simp
  set z : ℕ → ℝ := fun k => ((L.getD k 0 : ℤ) : ℝ) / D with hzdef
  have hz : ∀ k, |z k| ≤ 1 := fun k => by
    rw [hzdef]; simp only
    rw [abs_div, abs_of_pos hD', div_le_one hD', abs_le]
    exact ⟨by exact_mod_cast (hbk k).1, by exact_mod_cast (hbk k).2⟩
  refine ⟨hz, fun b hb t ht1 ht2 => ?_⟩
  obtain ⟨hms, hml⟩ := hmult b hb
  have hcheck := hbr b hb
  -- correlations
  have hAl : ∀ k < 192, (((heightsA D L).getD k 0 : ℕ) : ℝ) = 2 * D * cellVal 192 z true k :=
    fun k hk => by
    rw [heightsA, getD_heights, ite_eq_left (by omega)]
    have h1 : (((D : ℤ) + L.getD k 0).toNat : ℤ) = D + L.getD k 0 :=
      Int.toNat_of_nonneg (by linarith [(hbk k).1])
    have h2 : ((((D : ℤ) + L.getD k 0).toNat : ℕ) : ℝ) = D + ((L.getD k 0 : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ k ∧ (k : ℤ) < (192 : ℕ) := ⟨by omega, by omega⟩
    rw [h2, cellVal, ite_eq_left h3]
    simp only [ite_true, Int.toNat_natCast, hzdef]
    field_simp
  have hBl : ∀ k, (((heightsB D L).getD k 0 : ℕ) : ℝ) = 2 * D * cellVal 192 z false k := fun k => by
    rw [heightsB, getD_heights]
    by_cases hk : k < 192
    · rw [ite_eq_left (by omega)]
      have h1 : (((D : ℤ) - L.getD k 0).toNat : ℤ) = D - L.getD k 0 :=
        Int.toNat_of_nonneg (by linarith [(hbk k).2])
      have h2 : ((((D : ℤ) - L.getD k 0).toNat : ℕ) : ℝ) = D - ((L.getD k 0 : ℤ) : ℝ) := by
        exact_mod_cast h1
      have h3 : (0 : ℤ) ≤ k ∧ (k : ℤ) < (192 : ℕ) := ⟨by omega, by omega⟩
      rw [h2, cellVal, ite_eq_left h3]
      simp only [Bool.false_eq_true, ite_false, Int.toNat_natCast, hzdef]
      field_simp; ring
    · rw [ite_eq_right (by omega), cellVal_out _ _ _ (by push_cast; omega)]; simp
  have hcorr : ∀ j, ((corr (heightsA D L) (heightsB D L) j : ℕ) : ℝ) =
      4 * D ^ 2 * nativeCorr 192 z j := fun j => by
    unfold corr nativeCorr
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hAl k (Finset.mem_range.1 hk), hBl]
    push_cast; ring
  have hdot : multDot (packedProduct D L) b.mult = ∑ i ∈ Finset.range 150, b.mult.getD i 0 *
      (corr (heightsA D L) (heightsB D L) i + 4 * corr (heightsA D L) (heightsB D L) (i + 1) +
        corr (heightsA D L) (heightsB D L) (i + 2)) := by
    refine packed_multDot (by simp [heightsB, hlen]) hml (lt_of_le_of_lt ?_ hbase)
    have hsA : (heightsA D L).sum ≤ 384 * D := by
      refine (sum_map_le L _ (2 * D) fun x hx => ?_).trans (by rw [hlen]; omega)
      have := hbd x hx; omega
    have hsB : (heightsB D L).sum ≤ 384 * D := by
      refine (sum_map_le L _ (2 * D) fun x hx => ?_).trans (by rw [hlen]; omega)
      have := hbd x hx; omega
    refine Nat.mul_le_mul (Nat.mul_le_mul hsA hsB) ?_
    rw [mul_comm]; exact Nat.mul_le_mul_left 6 hms
  set F : ℝ := ∑ i ∈ Finset.range 150, (b.mult.getD i 0 : ℝ) *
    (nativeCorr 192 z i + 4 * nativeCorr 192 z (i + 1) + nativeCorr 192 z (i + 2)) with hF
  have hdotR : ((multDot (packedProduct D L) b.mult : ℕ) : ℝ) = 4 * D ^ 2 * F := by
    rw [hdot, hF, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcorr, hcorr, hcorr]; ring
  have hlagsum : ∑ i ∈ Finset.range 150, (b.mult.getD i 0 : ℝ) / 1024 *
      (tentOverlap (stepDensity 192 z) 192 ((i + 1 : ℕ) : ℤ) - 191 / 500) =
      F / (1024 * 576) - 191 / 512000 * (b.mult.sum : ℕ) := by
    rw [hF, natSum_eq b.mult hml]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := tentOverlap_step (n := 192) (by norm_num) hz i
    push_cast at this
    rw [this]; ring
  -- prefix masses
  set σ : ℝ := if b.sign then 1 else -1 with hσ
  set p₁ : ℤ := (L.take 32).sum with hp1
  set p₂ : ℤ := (L.take 65).sum with hp2
  set z₁ : ℤ := L.getD 32 0 with hz1
  set z₂ : ℤ := L.getD 65 0 with hz2
  have hP1 : ∑ i ∈ Finset.range 32, z i = p₁ / D := by
    rw [hp1, sum_take_eq, ← Finset.sum_div]; push_cast; rfl
  have hP2 : ∑ i ∈ Finset.range 65, z i = p₂ / D := by
    rw [hp2, sum_take_eq, ← Finset.sum_div]; push_cast; rfl
  have hmom : prefixMoment (stepDensity 192 z) t (σ * (1 - t)) =
      ((t * p₁ + σ * (1 - t) * p₂) ^ 2 + (t * p₁ + σ * (1 - t) * p₂) * (t * z₁ + σ * (1 - t) * z₂) +
        (t * z₁ + σ * (1 - t) * z₂) ^ 2 / 3) / D ^ 2 := by
    unfold prefixMoment
    rw [intervalIntegral.integral_congr (g := fun u =>
      ((t * p₁ + σ * (1 - t) * p₂) / D + (1 - u) * ((t * z₁ + σ * (1 - t) * z₂) / D)) ^ 2)
      (fun u hu => by
        rw [Set.uIcc_of_le zero_le_one] at hu
        simp only
        rw [show prefixMass (stepDensity 192 z) 192 33 u = _ from
            prefixMass_step (k := 32) (by norm_num) hz (by norm_num) hu,
          show prefixMass (stepDensity 192 z) 192 66 u = _ from
            prefixMass_step (k := 65) (by norm_num) hz (by norm_num) hu, hP1, hP2]
        simp only [hzdef, ← hz1, ← hz2]
        ring), integral_affine_sq]
    field_simp
  -- the integer inequality
  have hsgn : (((if b.sign then 1 else -1 : ℤ)) : ℝ) = σ := by
    rw [hσ]; split_ifs <;> simp
  unfold branchCheck at hcheck
  simp only at hcheck
  set σi : ℤ := if b.sign then 1 else -1 with hσi
  have hcheck' := quadPos_sound (s := t * 2 ^ b.d) (mul_nonneg (by norm_num) (moment_form_nonneg _ _))
    hcheck ht1 ht2
  obtain ⟨M, hM⟩ : ∃ M, M = b.mult.sum := ⟨_, rfl⟩
  rw [← hM] at hcheck' hlagsum
  push_cast at hcheck'
  rw [hsgn, hdotR] at hcheck'
  rw [hmom, hlagsum]
  have h4 : (4 : ℝ) ^ b.d = (2 ^ b.d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4] at hcheck'
  have hpow : (0 : ℝ) < (2 ^ b.d) ^ 2 := by positivity
  set X : ℝ := t * p₁ + σ * (1 - t) * p₂ with hX
  set Y : ℝ := t * z₁ + σ * (1 - t) * z₂ with hY
  set lam : ℝ := (M : ℝ) with hlam
  have hfac : 0 < (2 ^ b.d) ^ 2 * (98304000 * (3 * X ^ 2 + 3 * X * Y + Y ^ 2) +
      (125 * (4 * D ^ 2 * F) - (110016 * lam + 25952256) * D * D)) := by
    refine lt_of_lt_of_eq hcheck' ?_
    rw [hX, hY]; ring
  have hpos := (mul_pos_iff_of_pos_left hpow).1 hfac
  have hD2 : (0 : ℝ) < D ^ 2 := by positivity
  rw [← sub_pos]
  have : (X ^ 2 + X * Y + Y ^ 2 / 3) / (D : ℝ) ^ 2 +
      (F / (1024 * 576) - 191 / 512000 * lam) - 11 / 125 =
      (98304000 * (3 * X ^ 2 + 3 * X * Y + Y ^ 2) +
      (125 * (4 * D ^ 2 * F) - (110016 * lam + 25952256) * D * D)) / (294912000 * D ^ 2) := by
    field_simp; ring
  rw [this]
  positivity

lemma prefixMoment_neg (f : ℝ → ℝ) (v₁ v₂ : ℝ) :
    prefixMoment f (-v₁) (-v₂) = prefixMoment f v₁ v₂ := by
  unfold prefixMoment
  refine intervalIntegral.integral_congr fun u _ => ?_
  ring

lemma exists_branch_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ b ∈ coverBranches, b.sign = true ∧ (b.k : ℝ) ≤ t * 2 ^ b.d ∧ t * 2 ^ b.d ≤ (b.k : ℝ) + 1 :=
  ⟨_, List.mem_cons_self, rfl, by simpa using h0, by simpa using h1⟩

/-- The listed direction intervals cover the negative side. -/
lemma exists_branch_neg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ b ∈ coverBranches, b.sign = false ∧ (b.k : ℝ) ≤ t * 2 ^ b.d ∧
      t * 2 ^ b.d ≤ (b.k : ℝ) + 1 := by
  have key : ∀ i : ℕ, ∀ hi : i < coverBranches.length, coverBranches[i].sign = false →
      (coverBranches[i].k : ℝ) ≤ t * 2 ^ coverBranches[i].d →
      t * 2 ^ coverBranches[i].d ≤ (coverBranches[i].k : ℝ) + 1 →
      ∃ b ∈ coverBranches, b.sign = false ∧ (b.k : ℝ) ≤ t * 2 ^ b.d ∧
        t * 2 ^ b.d ≤ (b.k : ℝ) + 1 :=
    fun i hi a b c => ⟨_, List.getElem_mem hi, a, b, c⟩
  by_cases c1 : t ≤ 1 / 4
  · exact key 1 (by decide) rfl (by change ((0 : ℕ) : ℝ) ≤ t * 2 ^ 2; push_cast; linarith)
      (by change t * 2 ^ 2 ≤ ((0 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c2 : t ≤ 3 / 8
  · exact key 2 (by decide) rfl (by change ((2 : ℕ) : ℝ) ≤ t * 2 ^ 3; push_cast; linarith)
      (by change t * 2 ^ 3 ≤ ((2 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c3 : t ≤ 7 / 16
  · exact key 3 (by decide) rfl (by change ((6 : ℕ) : ℝ) ≤ t * 2 ^ 4; push_cast; linarith)
      (by change t * 2 ^ 4 ≤ ((6 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c4 : t ≤ 1 / 2
  · exact key 4 (by decide) rfl (by change ((7 : ℕ) : ℝ) ≤ t * 2 ^ 4; push_cast; linarith)
      (by change t * 2 ^ 4 ≤ ((7 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c5 : t ≤ 65 / 128
  · exact key 5 (by decide) rfl (by change ((64 : ℕ) : ℝ) ≤ t * 2 ^ 7; push_cast; linarith)
      (by change t * 2 ^ 7 ≤ ((64 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c6 : t ≤ 33 / 64
  · exact key 6 (by decide) rfl (by change ((65 : ℕ) : ℝ) ≤ t * 2 ^ 7; push_cast; linarith)
      (by change t * 2 ^ 7 ≤ ((65 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c7 : t ≤ 17 / 32
  · exact key 7 (by decide) rfl (by change ((33 : ℕ) : ℝ) ≤ t * 2 ^ 6; push_cast; linarith)
      (by change t * 2 ^ 6 ≤ ((33 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c8 : t ≤ 9 / 16
  · exact key 8 (by decide) rfl (by change ((17 : ℕ) : ℝ) ≤ t * 2 ^ 5; push_cast; linarith)
      (by change t * 2 ^ 5 ≤ ((17 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c9 : t ≤ 5 / 8
  · exact key 9 (by decide) rfl (by change ((9 : ℕ) : ℝ) ≤ t * 2 ^ 4; push_cast; linarith)
      (by change t * 2 ^ 4 ≤ ((9 : ℕ) : ℝ) + 1; push_cast; linarith)
  by_cases c10 : t ≤ 3 / 4
  · exact key 10 (by decide) rfl (by change ((5 : ℕ) : ℝ) ≤ t * 2 ^ 3; push_cast; linarith)
      (by change t * 2 ^ 3 ≤ ((5 : ℕ) : ℝ) + 1; push_cast; linarith)
  · exact key 11 (by decide) rfl (by change ((3 : ℕ) : ℝ) ≤ t * 2 ^ 2; push_cast; linarith)
      (by change t * 2 ^ 2 ≤ ((3 : ℕ) : ℝ) + 1; push_cast; linarith)

/-- Averaging a certified branch over a mixture that meets the cap. -/
lemma mixture_moment_gt {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {w : ι → ℝ} (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1) (hcov : ∀ a, ∀ b ∈ coverBranches, BranchHolds (F a) b)
    (hcap : ∀ j : ℤ, ∑ a, w a * tentOverlap (F a) 192 j ≤ 191 / 500) {v₁ v₂ : ℝ}
    (hv : |v₁| + |v₂| = 1) : 11 / 125 < ∑ a, w a * prefixMoment (F a) v₁ v₂ := by
  wlog hv1 : 0 ≤ v₁ generalizing v₁ v₂
  · have h := this (v₁ := -v₁) (v₂ := -v₂) (by rwa [abs_neg, abs_neg]) (by linarith)
    simpa only [prefixMoment_neg] using h
  rw [abs_of_nonneg hv1] at hv
  have ht1 : v₁ ≤ 1 := by linarith [abs_nonneg v₂]
  obtain ⟨b, hb, hk1, hk2, hv2⟩ : ∃ b ∈ coverBranches, (b.k : ℝ) ≤ v₁ * 2 ^ b.d ∧
      v₁ * 2 ^ b.d ≤ (b.k : ℝ) + 1 ∧ v₂ = (if b.sign then 1 else -1) * (1 - v₁) := by
    rcases le_total 0 v₂ with h | h
    · obtain ⟨b, hb, hs, h1, h2⟩ := exists_branch_pos hv1 ht1
      refine ⟨b, hb, h1, h2, ?_⟩
      rw [abs_of_nonneg h] at hv; rw [hs]; simp; linarith
    · obtain ⟨b, hb, hs, h1, h2⟩ := exists_branch_neg hv1 ht1
      refine ⟨b, hb, h1, h2, ?_⟩
      rw [abs_of_nonpos h] at hv; rw [hs]; simp; linarith
  have hB := fun a => hcov a b hb v₁ hk1 hk2
  rw [← hv2] at hB
  obtain ⟨a₀, ha₀⟩ : ∃ a, 0 < w a := by
    by_contra hne
    push Not at hne
    have : ∑ a, w a ≤ 0 := Finset.sum_nonpos fun a _ => hne a
    linarith
  have hsum : ∑ a, w a * (11 / 125) < ∑ a, w a * (prefixMoment (F a) v₁ v₂ +
      ∑ i ∈ Finset.range 150, (b.mult.getD i 0 : ℝ) / 1024 *
        (tentOverlap (F a) 192 ((i + 1 : ℕ) : ℤ) - 191 / 500)) :=
    Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hB a).le (hw0 a))
      ⟨a₀, Finset.mem_univ _, mul_lt_mul_of_pos_left (hB a₀) ha₀⟩
  rw [← Finset.sum_mul, hw1, one_mul] at hsum
  simp only [mul_add, Finset.sum_add_distrib] at hsum
  have hneg : ∑ a, w a * ∑ i ∈ Finset.range 150, (b.mult.getD i 0 : ℝ) / 1024 *
      (tentOverlap (F a) 192 ((i + 1 : ℕ) : ℤ) - 191 / 500) ≤ 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_nonpos fun i _ => ?_
    have e : ∑ a, w a * ((b.mult.getD i 0 : ℝ) / 1024 *
        (tentOverlap (F a) 192 ((i + 1 : ℕ) : ℤ) - 191 / 500)) =
        (b.mult.getD i 0 : ℝ) / 1024 *
          (∑ a, w a * tentOverlap (F a) 192 ((i + 1 : ℕ) : ℤ) - 191 / 500) := by
      calc _ = (b.mult.getD i 0 : ℝ) / 1024 * (∑ a, w a * tentOverlap (F a) 192 ((i + 1 : ℕ) : ℤ) -
            (∑ a, w a) * (191 / 500)) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by ring
        _ = _ := by rw [hw1, one_mul]
    rw [e]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hcap _))
  linarith

end

noncomputable section

lemma Atom.sound {A : Atom} (h : atomCheck A = true) (s : Bool) :
    (∀ k, |A.spin s k| ≤ 1) ∧ ∀ b ∈ coverBranches, BranchHolds (A.profile s) b := by
  rw [atomCheck, Bool.and_eq_true] at h
  cases s
  · exact orientedCheck_sound h.1
  · exact orientedCheck_sound h.2

/-- Checked profiles are measurable densities with values in `[0,1]`. -/
theorem Atom.profile_isDensity {A : Atom} (h : atomCheck A = true) (s : Bool) : IsDensity (A.profile s) :=
  stepDensity_isDensity 192 (Atom.sound h s).1

/-- The two-prefix exclusion for any list of profiles passing the finite checks: take probability
weights on the profiles, each with either orientation of the colors.  If every averaged native tent overlap
is at most `0.382`, then in every direction of `ℓ¹` norm one the averaged second moment of the
prefix masses at the knots 33 and 66 is greater than `0.088`. -/
theorem mixture_moment_gt_of_checked {as : List Atom}
    (has : ∀ A ∈ as, atomCheck A = true) (w : Fin as.length × Bool → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1)
    (hcap : ∀ j : ℤ, ∑ a, w a * tentOverlap ((as.get a.1).profile a.2) 192 j ≤ 191 / 500)
    {v₁ v₂ : ℝ} (hv : |v₁| + |v₂| = 1) :
    11 / 125 < ∑ a, w a * ∫ u in (0 : ℝ)..1,
      (v₁ * prefixMass ((as.get a.1).profile a.2) 192 33 u +
        v₂ * prefixMass ((as.get a.1).profile a.2) 192 66 u) ^ 2 := by
  have h := mixture_moment_gt (F := fun a : Fin as.length × Bool => (as.get a.1).profile a.2) hw0 hw1
    (fun a => (Atom.sound (has _ (List.get_mem as a.1)) a.2).2) hcap hv
  exact h

/-- An average of densities whose projected second moment exceeds `11/125` in every direction of
`ℓ¹` norm one does not have the prefix Gram matrix of a single density. -/
lemma gram_ne_of_moment_gt {ι : Type*} [Fintype ι] {F : ι → ℝ → ℝ} {w : ι → ℝ}
    (hF : ∀ a, IsDensity (F a))
    (hgt : ∀ v₁ v₂ : ℝ, |v₁| + |v₂| = 1 → 11 / 125 < ∑ a, w a * prefixMoment (F a) v₁ v₂) :
    ¬ ∃ f : ℝ → ℝ, IsDensity f ∧ ∀ k ∈ ({33, 66} : Set ℕ), ∀ l ∈ ({33, 66} : Set ℕ),
      ∫ u in (0 : ℝ)..1, prefixMass f 192 k u * prefixMass f 192 l u =
        ∑ a, w a * ∫ u in (0 : ℝ)..1, prefixMass (F a) 192 k u * prefixMass (F a) 192 l u := by
  rintro ⟨f, hf, hG⟩
  obtain ⟨v₁, v₂, hv, hle⟩ := two_prefix_test hf (n := 192) (by norm_num) 33 66
  have hlt := hgt v₁ v₂ hv
  unfold prefixMoment at hlt
  have hexp : ∀ g : ℝ → ℝ, IsDensity g → ∫ u in (0 : ℝ)..1,
      (v₁ * prefixMass g 192 33 u + v₂ * prefixMass g 192 66 u) ^ 2 =
      v₁ ^ 2 * (∫ u in (0 : ℝ)..1, prefixMass g 192 33 u * prefixMass g 192 33 u) +
        2 * v₁ * v₂ * (∫ u in (0 : ℝ)..1, prefixMass g 192 33 u * prefixMass g 192 66 u) +
        v₂ ^ 2 * (∫ u in (0 : ℝ)..1, prefixMass g 192 66 u * prefixMass g 192 66 u) := by
    intro g hg
    have hc : ∀ k, Continuous (prefixMass g 192 k) := fun k =>
      continuous_finsetSum _ fun i _ => signedCell_continuous hg (by norm_num) _
    have h1 := hc 33
    have h2 := hc 66
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      ← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    ring
  rw [hexp f hf, hG 33 (by simp) 33 (by simp), hG 33 (by simp) 66 (by simp),
    hG 66 (by simp) 66 (by simp)] at hle
  have hsum : ∑ a, w a * ∫ u in (0 : ℝ)..1,
      (v₁ * prefixMass (F a) 192 33 u +
        v₂ * prefixMass (F a) 192 66 u) ^ 2 = _ :=
    Finset.sum_congr rfl fun a _ => congrArg (w a * ·)
      (hexp _ (hF a))
  rw [hsum] at hlt
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib] at hle
  have heq : ∀ a : ι, ∀ x y z : ℝ,
      v₁ ^ 2 * (w a * x) + 2 * v₁ * v₂ * (w a * y) + v₂ ^ 2 * (w a * z) =
        w a * (v₁ ^ 2 * x + 2 * v₁ * v₂ * y + v₂ ^ 2 * z) := fun a x y z => by ring
  simp only [heq] at hle
  linarith

/-- No such mixture has the prefix Gram matrix, at the knots 33 and 66, of a single density. -/
theorem mixture_gram_ne_of_checked {as : List Atom}
    (has : ∀ A ∈ as, atomCheck A = true) (w : Fin as.length × Bool → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1)
    (hcap : ∀ j : ℤ, ∑ a, w a * tentOverlap ((as.get a.1).profile a.2) 192 j ≤ 191 / 500) :
    ¬ ∃ f : ℝ → ℝ, IsDensity f ∧ ∀ k ∈ ({33, 66} : Set ℕ), ∀ l ∈ ({33, 66} : Set ℕ),
      ∫ u in (0 : ℝ)..1, prefixMass f 192 k u * prefixMass f 192 l u =
        ∑ a, w a * ∫ u in (0 : ℝ)..1,
          prefixMass ((as.get a.1).profile a.2) 192 k u *
            prefixMass ((as.get a.1).profile a.2) 192 l u :=
  gram_ne_of_moment_gt (F := fun a : Fin as.length × Bool => (as.get a.1).profile a.2)
    (fun a => Atom.profile_isDensity (has _ (List.get_mem as a.1)) a.2)
    fun _ _ hv => mixture_moment_gt_of_checked has w hw0 hw1 hcap hv

end

noncomputable section

/-- The listed profiles are measurable densities with values in `[0,1]`. -/
theorem listed_isDensity {A : Atom} (hA : A ∈ atoms) (s : Bool) : IsDensity (A.profile s) :=
  Atom.profile_isDensity (atoms_checked A hA) s

/-- **The two-prefix exclusion on the published examples.** Take any probability weights on the 262
listed profiles, each with either orientation of the colors.  If every averaged native tent overlap
is at most `0.382`, then in every direction of `ℓ¹` norm one the averaged second moment of the
prefix masses at the knots 33 and 66 is greater than `0.088`. -/
theorem published_mixture_moment_gt (w : Fin atoms.length × Bool → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1)
    (hcap : ∀ j : ℤ, ∑ a, w a * tentOverlap ((atoms.get a.1).profile a.2) 192 j ≤ 191 / 500)
    {v₁ v₂ : ℝ} (hv : |v₁| + |v₂| = 1) :
    11 / 125 < ∑ a, w a * ∫ u in (0 : ℝ)..1,
      (v₁ * prefixMass ((atoms.get a.1).profile a.2) 192 33 u +
        v₂ * prefixMass ((atoms.get a.1).profile a.2) 192 66 u) ^ 2 :=
  mixture_moment_gt_of_checked atoms_checked w hw0 hw1 hcap hv

/-- No such reweighting of the published examples has the prefix Gram matrix, at the knots 33 and
66, of a single measurable density. -/
theorem published_mixture_gram_ne (w : Fin atoms.length × Bool → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (hw1 : ∑ a, w a = 1)
    (hcap : ∀ j : ℤ, ∑ a, w a * tentOverlap ((atoms.get a.1).profile a.2) 192 j ≤ 191 / 500) :
    ¬ ∃ f : ℝ → ℝ, IsDensity f ∧ ∀ k ∈ ({33, 66} : Set ℕ), ∀ l ∈ ({33, 66} : Set ℕ),
      ∫ u in (0 : ℝ)..1, prefixMass f 192 k u * prefixMass f 192 l u =
        ∑ a, w a * ∫ u in (0 : ℝ)..1,
          prefixMass ((atoms.get a.1).profile a.2) 192 k u *
            prefixMass ((atoms.get a.1).profile a.2) 192 l u :=
  mixture_gram_ne_of_checked atoms_checked w hw0 hw1 hcap

end

end ErdosMinimumOverlapMoments

