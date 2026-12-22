import Conjectures.ErdosMinimumOverlapMoments.Mixtures
import Conjectures.ErdosMinimumOverlapMoments.PublishedMixtureCheck

/-!
# The three published mixtures

Soundness of the integer checks in `PublishedMixtureCheck.lean`: each of the three mixtures in
Sonny's report 84, with its source weights, meets the cap `0.382` at every native lag.  Hence none of the three
published mixtures has the prefix Gram matrix of a single measurable density.
-/

set_option autoImplicit false
set_option Elab.async false

open MeasureTheory Set Finset
open scoped BigOperators

namespace ErdosMinimumOverlapMoments

/-! ## Correlations at all integer lags -/

noncomputable section

/-- Native correlation of the two colors at an integer lag. -/
def intCorr (n : ℕ) (z : ℕ → ℝ) (j : ℤ) : ℝ :=
  ∑ k ∈ Finset.range n, cellVal n z true k * cellVal n z false (k + j)

/-- The tent averages at all knots, positive, zero and negative. -/
theorem tentOverlap_step_int {n : ℕ} (hn : 0 < n) {z : ℕ → ℝ} (hz : ∀ k, |z k| ≤ 1) (j : ℤ) :
    tentOverlap (stepDensity n z) n j =
      2 / n * ((intCorr n z (j - 1) + 4 * intCorr n z j + intCorr n z (j + 1)) / 6) := by
  rw [← lag_eq_tentOverlap (stepDensity_isDensity n hz) hn]
  congr 1
  let a : ℤ → ℝ := cellVal n z true
  let b : ℤ → ℝ := cellVal n z false
  have h1 : ∀ i : ℤ, ∫ u in (0 : ℝ)..1, cellMass (stepDensity n z) n true i u *
      cellMass (stepDensity n z) n false (i + j) u =
      (2 * (a (i - 1) * b (i + (j - 1))) + a (i - 1) * b (i + j) + a i * b (i + (j - 1)) +
        2 * (a i * b (i + j))) / 6 := fun i => by
    rw [← integral_affine_mul]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [cellMass_step hn hz _ _ hu, a, b, add_sub_assoc]
  simp only [h1]
  have s1 : ∀ m : ℤ, ∑ k ∈ Finset.range (n + 1), a ((k : ℤ) - 1) * b (k + m) =
      intCorr n z (m + 1) := fun m => by
    rw [Finset.sum_range_succ']
    have h0 : a (((0 : ℕ) : ℤ) - 1) = 0 := cellVal_out n z true (by simp)
    rw [h0, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 + m = k + (m + 1) by ring]
  have s2 : ∀ m : ℤ, ∑ k ∈ Finset.range (n + 1), a (k : ℤ) * b (k + m) = intCorr n z m :=
    fun m => by
    rw [Finset.sum_range_succ]
    have h0 : a ((n : ℕ) : ℤ) = 0 := cellVal_out n z true (by simp)
    rw [h0, zero_mul, add_zero]
    rfl
  rw [sum_Icc_cast, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, s1, s1, s2, s2, sub_add_cancel]
  ring

lemma intCorr_out {n : ℕ} (z : ℕ → ℝ) {j : ℤ} (hj : (n : ℤ) ≤ j ∨ j ≤ -n) :
    intCorr n z j = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [cellVal_out n z false (by omega), mul_zero]

/-- The heights of a checked list are the scaled cell values of its step profile. -/
lemma heights_cellVal {D : ℕ} {L : List ℤ} (hD : 0 < D) (hlen : L.length = 192)
    (hbd : ∀ x ∈ L, -(D : ℤ) ≤ x ∧ x ≤ D) (k : ℕ) :
    (((heightsA D L).getD k 0 : ℕ) : ℝ) =
        2 * D * cellVal 192 (fun k => ((L.getD k 0 : ℤ) : ℝ) / D) true k ∧
      (((heightsB D L).getD k 0 : ℕ) : ℝ) =
        2 * D * cellVal 192 (fun k => ((L.getD k 0 : ℤ) : ℝ) / D) false k := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [heightsA, heightsB, getD_heights, getD_heights]
  by_cases hk : k < 192
  · have hb : -(D : ℤ) ≤ L.getD k 0 ∧ L.getD k 0 ≤ D := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
      exact hbd _ (List.getElem_mem (by omega))
    have h1 : (((D : ℤ) + L.getD k 0).toNat : ℤ) = D + L.getD k 0 :=
      Int.toNat_of_nonneg (by linarith [hb.1])
    have h2 : (((D : ℤ) - L.getD k 0).toNat : ℤ) = D - L.getD k 0 :=
      Int.toNat_of_nonneg (by linarith [hb.2])
    have h1' : ((((D : ℤ) + L.getD k 0).toNat : ℕ) : ℝ) = D + ((L.getD k 0 : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2' : ((((D : ℤ) - L.getD k 0).toNat : ℕ) : ℝ) = D - ((L.getD k 0 : ℤ) : ℝ) := by
      exact_mod_cast h2
    have h3 : (0 : ℤ) ≤ k ∧ (k : ℤ) < (192 : ℕ) := ⟨by omega, by omega⟩
    rw [ite_eq_left (by omega), ite_eq_left (by omega), h1', h2', cellVal, cellVal,
      ite_eq_left h3, ite_eq_left h3]
    simp only [ite_true, Bool.false_eq_true, ite_false, Int.toNat_natCast]
    constructor
    · field_simp
    · field_simp; ring
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), cellVal_out _ _ _ (by push_cast; omega),
      cellVal_out _ _ _ (by push_cast; omega)]
    simp

/-- The coefficients of the product polynomial of one checked profile. -/
lemma coeff_heights {D : ℕ} {L : List ℤ} (hD : 0 < D) (hlen : L.length = 192)
    (hbd : ∀ x ∈ L, -(D : ℤ) ≤ x ∧ x ≤ D) (e : ℕ) :
    (((toPoly (heightsA D L) * toPoly (heightsB D L).reverse).coeff e : ℕ) : ℝ) =
      4 * D ^ 2 * intCorr 192 (fun k => ((L.getD k 0 : ℤ) : ℝ) / D) (191 - e) := by
  have hA := fun k => (heights_cellVal hD hlen hbd k).1
  have hB := fun k => (heights_cellVal hD hlen hbd k).2
  set z : ℕ → ℝ := fun k => ((L.getD k 0 : ℤ) : ℝ) / D
  have hBl : (heightsB D L).length = 192 := by simp [heightsB, hlen]
  have hrev : ∀ m : ℕ, (((heightsB D L).reverse.getD m 0 : ℕ) : ℝ) =
      2 * D * cellVal 192 z false (191 - m) := fun m => by
    by_cases hm : m ≤ 191
    · rw [getD_reverse_eq hBl hm, hB, Nat.cast_sub hm]; rfl
    · rw [getD_out (by rw [List.length_reverse, hBl]; omega), cellVal_out _ _ _ (by omega)]; simp
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [coeff_toPoly]
  push_cast
  unfold intCorr
  rw [Finset.mul_sum]
  have e1 : ∑ k ∈ Finset.range (e + 1), (((heightsA D L).getD k 0 : ℕ) : ℝ) *
      (((heightsB D L).reverse.getD (e - k) 0 : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (e + 1), 4 * (D : ℝ) ^ 2 *
        (cellVal 192 z true k * cellVal 192 z false (k + (191 - e))) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [hA, hrev, Nat.cast_sub (by omega), show (191 : ℤ) - (e - k) = k + (191 - e) by ring]
    ring
  rw [e1]
  have ext : ∀ N ≤ e + 193, (∀ k : ℕ, N ≤ k → cellVal 192 z true k *
      cellVal 192 z false (k + (191 - e)) = 0) →
      ∑ k ∈ Finset.range N, 4 * (D : ℝ) ^ 2 *
        (cellVal 192 z true k * cellVal 192 z false (k + (191 - e))) =
      ∑ k ∈ Finset.range (e + 193), 4 * (D : ℝ) ^ 2 *
        (cellVal 192 z true k * cellVal 192 z false (k + (191 - e))) := fun N hN h0 =>
    Finset.sum_subset (Finset.range_mono hN) fun k _ hk => by
      rw [h0 k (by simpa using hk), mul_zero]
  rw [ext (e + 1) (by omega) fun k hk => by
      rw [cellVal_out 192 z false (by push_cast; omega), mul_zero],
    ext 192 (by omega) fun k hk => by rw [cellVal_out 192 z true (by push_cast; omega), zero_mul]]

/-! ## Soundness of the mixture check -/

/-- The polynomial evaluated by `mixPacked`. -/
def mixPoly : List (ℕ × Atom) → Polynomial ℕ
  | [] => 0
  | p :: l => Polynomial.C (mixScale p.1 p.2.den) *
      (toPoly (heightsA p.2.den (p.2.spins false)) *
        toPoly (heightsB p.2.den (p.2.spins false)).reverse) + mixPoly l

lemma eval_mixPoly (l : List (ℕ × Atom)) : (mixPoly l).eval packBase = mixPacked l := by
  induction l with
  | nil => simp [mixPoly, mixPacked]
  | cons p l ih =>
    simp only [mixPoly, mixPacked, packedProduct, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, eval_toPoly, ih]

lemma eval_one_mixPoly (l : List (ℕ × Atom)) : (mixPoly l).eval 1 = mixSize l := by
  induction l with
  | nil => simp [mixPoly, mixSize]
  | cons p l ih =>
    simp only [mixPoly, mixSize, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, eval_toPoly, pack_one, List.sum_reverse, ih]

lemma digitsLe_sound {c : ℕ} : ∀ {k P : ℕ}, digitsLe c k P = true →
    ∀ e < k, P / packBase ^ e % packBase ≤ c := by
  intro k
  induction k with
  | zero => intro P _ e he; omega
  | succ k ih =>
    intro P h e he
    simp only [digitsLe, Bool.and_eq_true, decide_eq_true_eq] at h
    cases e with
    | zero => simpa using h.1
    | succ e =>
      have := ih h.2 e (by omega)
      rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at this

lemma coeff_tent_mul (P : Polynomial ℕ) {N : ℤ → ℝ} (hN : ∀ e : ℕ, (P.coeff e : ℝ) = N (191 - e))
    (h0 : ∀ j, 192 ≤ j → N j = 0) (e : ℕ) :
    (((P * toPoly [1, 4, 1]).coeff e : ℕ) : ℝ) =
      N (192 - e - 1) + 4 * N (192 - e) + N (192 - e + 1) := by
  have h : P * toPoly [1, 4, 1] =
      P + Polynomial.X * (Polynomial.C 4 * P) + Polynomial.X * (Polynomial.X * P) := by
    simp only [toPoly, Polynomial.C_1]; ring
  rw [h]
  rcases e with _ | _ | e
  · simp [hN, h0]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_mul_zero, zero_add]
    push_cast
    rw [hN, hN]
    norm_num [h0 192 le_rfl]
  · simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    push_cast
    rw [hN, hN, hN]
    push_cast
    rw [show (191 : ℤ) - (e + 1 + 1) = 192 - (e + 1 + 1) - 1 by ring,
      show (191 : ℤ) - (e + 1) = 192 - (e + 1 + 1) by ring,
      show (191 : ℤ) - e = 192 - (e + 1 + 1) + 1 by ring]

/-- The facts about one profile extracted from its finite check. -/
lemma Atom.bounds {A : Atom} (h : atomCheck A = true) :
    0 < A.den ∧ (A.spins false).length = 192 ∧
      ∀ x ∈ A.spins false, -(A.den : ℤ) ≤ x ∧ x ≤ A.den := by
  rw [atomCheck, Bool.and_eq_true] at h
  have h := h.1
  simp only [orientedCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

/-- The averaged tent overlap, bounded by a coefficient of the packed sum. -/
lemma mixture_tent_le (l : List (ℕ × Atom)) (hl : ∀ p ∈ l, atomCheck p.2 = true) (e : ℕ) :
    ∑ a : Fin l.length, ((l.get a).1 : ℝ) / 10 ^ 9 *
        tentOverlap ((l.get a).2.profile false) 192 (192 - e) ≤
      (((mixPoly l * toPoly [1, 4, 1]).coeff e : ℕ) : ℝ) / (2304 * 10 ^ 9 * 2 ^ 236) := by
  induction l with
  | nil => simp [mixPoly]
  | cons p l ih =>
    have ih := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
    have hp := hl p List.mem_cons_self
    obtain ⟨hD, hlen, hbd⟩ := Atom.bounds hp
    have hD' : (0 : ℝ) < p.2.den := by exact_mod_cast hD
    have hz := (Atom.sound hp false).1
    have ht : tentOverlap (p.2.profile false) 192 (192 - e) = _ :=
      tentOverlap_step_int (n := 192) (by norm_num) hz (192 - e)
    have hc := coeff_tent_mul (toPoly (heightsA p.2.den (p.2.spins false)) *
      toPoly (heightsB p.2.den (p.2.spins false)).reverse)
      (N := fun j => 4 * (p.2.den : ℝ) ^ 2 * intCorr 192 (p.2.spin false) j)
      (coeff_heights hD hlen hbd) (fun j hj => by
        rw [intCorr_out _ (Or.inl (by exact_mod_cast hj)), mul_zero]) e
    have hs : (p.1 : ℝ) * 2 ^ 236 ≤ mixScale p.1 p.2.den * (p.2.den : ℝ) ^ 2 := by
      have h1 : p.1 * 2 ^ 236 < p.2.den * p.2.den * (p.1 * 2 ^ 236 / (p.2.den * p.2.den) + 1) :=
        Nat.lt_mul_div_succ _ (Nat.mul_pos hD hD)
      have h2 : p.1 * 2 ^ 236 ≤ mixScale p.1 p.2.den * p.2.den ^ 2 := by
        rw [mixScale, pow_two, mul_comm (_ + 1)]; exact h1.le
      exact_mod_cast h2
    set c : ℕ := (toPoly (heightsA p.2.den (p.2.spins false)) *
      toPoly (heightsB p.2.den (p.2.spins false)).reverse * toPoly [1, 4, 1]).coeff e with hcdef
    have ht' : tentOverlap (p.2.profile false) 192 (192 - e) = c / (2304 * (p.2.den : ℝ) ^ 2) := by
      rw [ht, hc]; push_cast; field_simp; ring
    have hcoeff : (mixPoly (p :: l) * toPoly [1, 4, 1]).coeff e =
        mixScale p.1 p.2.den * c + (mixPoly l * toPoly [1, 4, 1]).coeff e := by
      rw [mixPoly, add_mul, Polynomial.coeff_add, mul_assoc (Polynomial.C _), Polynomial.coeff_C_mul]
    have hsum : ∑ a : Fin (p :: l).length, (((p :: l).get a).1 : ℝ) / 10 ^ 9 *
        tentOverlap (((p :: l).get a).2.profile false) 192 (192 - e) =
        (p.1 : ℝ) / 10 ^ 9 * tentOverlap (p.2.profile false) 192 (192 - e) +
        ∑ a : Fin l.length, ((l.get a).1 : ℝ) / 10 ^ 9 *
          tentOverlap ((l.get a).2.profile false) 192 (192 - e) := Fin.sum_univ_succ _
    rw [hsum, hcoeff, ht']
    push_cast
    rw [add_div]
    refine add_le_add ?_ ih
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right hs (by positivity : (0 : ℝ) ≤ c * (2304 * 10 ^ 9))
    linarith

/-- A checked mixture meets the cap at every integer lag. -/
theorem mixture_cap_of_checked {l : List (ℕ × Atom)} (h : mixtureCheck l = true)
    (hl : ∀ p ∈ l, atomCheck p.2 = true) (j : ℤ) :
    ∑ a : Fin l.length, ((l.get a).1 : ℝ) / 10 ^ 9 *
      tentOverlap ((l.get a).2.profile false) 192 j ≤ 191 / 500 := by
  simp only [mixtureCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hsize⟩, hdig⟩ := h
  by_cases hj : -192 ≤ j ∧ j ≤ 192
  · obtain ⟨e, he⟩ : ∃ e : ℕ, j = 192 - e := ⟨(192 - j).toNat, by omega⟩
    subst he
    refine (mixture_tent_le l hl e).trans ?_
    have hc : ∀ i, (mixPoly l * toPoly [1, 4, 1]).coeff i < packBase := fun i => by
      refine (coeff_le_eval_one _ i).trans_lt ?_
      rw [Polynomial.eval_mul, eval_one_mixPoly, eval_toPoly, pack_one]
      simpa using hsize
    have hd := digitsLe_sound hdig e (by omega)
    rw [← eval_mixPoly, ← eval_toPoly, ← Polynomial.eval_mul, digit_eval packBase_pos e _ hc] at hd
    have hd' : (((mixPoly l * toPoly [1, 4, 1]).coeff e : ℕ) : ℝ) ≤ 191 * 4608000000 * 2 ^ 236 := by
      have : (((mixPoly l * toPoly [1, 4, 1]).coeff e : ℕ) : ℝ) ≤ (capUnits : ℕ) := by
        exact_mod_cast hd
      refine this.trans (le_of_eq ?_)
      unfold capUnits; push_cast; ring
    rw [div_le_iff₀ (by positivity)]
    refine hd'.trans (le_of_eq ?_)
    norm_num
  · have h0 : ∀ a : Fin l.length, tentOverlap ((l.get a).2.profile false) 192 j = 0 := fun a => by
      have hz := (Atom.sound (hl _ (List.get_mem l a)) false).1
      refine (tentOverlap_step_int (n := 192) (by norm_num) hz j).trans ?_
      rw [intCorr_out _ (by push_cast; omega), intCorr_out _ (by push_cast; omega),
        intCorr_out _ (by push_cast; omega)]
      norm_num
    simp only [h0, mul_zero, Finset.sum_const_zero]
    norm_num

/-! ## The published examples -/

/-- The weight of a profile in one of the three published mixtures. -/
def exampleWeight (i : Fin 3) (a : Fin (publishedMixture i).length) : ℝ :=
  (((publishedMixture i).get a).1 : ℝ) / 10 ^ 9

/-- A profile of one of the three published mixtures. -/
def exampleProfile (i : Fin 3) (a : Fin (publishedMixture i).length) : ℝ → ℝ :=
  ((publishedMixture i).get a).2.profile false

lemma exampleAtom_checked (i : Fin 3) : ∀ p ∈ publishedMixture i, atomCheck p.2 = true :=
  fun _ hp => atoms_checked _ (publishedMixture_mem i hp)

/-- Every profile in the published mixtures is a density. -/
theorem exampleProfile_isDensity (i : Fin 3) (a : Fin (publishedMixture i).length) :
    IsDensity (exampleProfile i a) :=
  Atom.profile_isDensity (exampleAtom_checked i _ (List.get_mem _ a)) false

theorem exampleWeight_nonneg (i : Fin 3) (a : Fin (publishedMixture i).length) :
    0 ≤ exampleWeight i a := by
  unfold exampleWeight; positivity

/-- The published weights are probability weights. -/
theorem exampleWeight_sum (i : Fin 3) : ∑ a, exampleWeight i a = 1 := by
  have h := publishedMixture_checked i
  simp only [mixtureCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := h.1.1
  have h2 : ∀ l : List (ℕ × Atom), ∑ a : Fin l.length, ((l.get a).1 : ℝ) =
      ((l.map Prod.fst).sum : ℕ) := fun l => by
    induction l with
    | nil => simp
    | cons p l ih =>
      have := Fin.sum_univ_succ (n := l.length) fun a => (((p :: l).get a).1 : ℝ)
      refine this.trans ?_
      rw [List.map_cons, List.sum_cons, Nat.cast_add, ← ih]; rfl
  unfold exampleWeight
  rw [← Finset.sum_div, h2, h1]; norm_num

/-- Each published mixture meets the cap `0.382` at every native lag. -/
theorem published_example_cap (i : Fin 3) (j : ℤ) :
    ∑ a, exampleWeight i a * tentOverlap (exampleProfile i a) 192 j ≤ 191 / 500 :=
  mixture_cap_of_checked (publishedMixture_checked i) (exampleAtom_checked i) j

/-- In every direction of `ℓ¹` norm one, the averaged second moment of the prefix masses at the
knots 33 and 66 of each published mixture is greater than `0.088`. -/
theorem published_example_moment_gt (i : Fin 3) {v₁ v₂ : ℝ} (hv : |v₁| + |v₂| = 1) :
    11 / 125 < ∑ a, exampleWeight i a * ∫ u in (0 : ℝ)..1,
      (v₁ * prefixMass (exampleProfile i a) 192 33 u +
        v₂ * prefixMass (exampleProfile i a) 192 66 u) ^ 2 :=
  mixture_moment_gt (exampleWeight_nonneg i) (exampleWeight_sum i)
    (fun a => (Atom.sound (exampleAtom_checked i _ (List.get_mem _ a)) false).2)
    (published_example_cap i) hv

/-- None of the three published mixtures has the prefix Gram matrix, at the knots 33 and 66, of a
single measurable density. -/
theorem published_example_gram_ne (i : Fin 3) :
    ¬ ∃ f : ℝ → ℝ, IsDensity f ∧ ∀ k ∈ ({33, 66} : Set ℕ), ∀ l ∈ ({33, 66} : Set ℕ),
      ∫ u in (0 : ℝ)..1, prefixMass f 192 k u * prefixMass f 192 l u =
        ∑ a, exampleWeight i a * ∫ u in (0 : ℝ)..1,
          prefixMass (exampleProfile i a) 192 k u * prefixMass (exampleProfile i a) 192 l u :=
  gram_ne_of_moment_gt (exampleProfile_isDensity i) fun _ _ hv => published_example_moment_gt i hv

end

end ErdosMinimumOverlapMoments

