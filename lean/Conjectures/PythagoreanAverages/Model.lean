import Conjectures.PythagoreanAverages.Sieve
import Conjectures.Erdos301Density.Mertens

/-!
# Pythagorean averages: the independent model

Averages of nonnegative functions of the complete label pattern over the square are bounded by
averages in the independent model, after removing the points whose labelled primes have a
large product.  The removed set is small.
-/

namespace PythagoreanAverages

open Finset

/-- The primes `M < p ≤ Y`. -/
def primesIn (M Y : ℕ) : Finset ℕ := (Nat.primesLE Y).filter fun p => M < p

theorem mem_primesIn {M Y p : ℕ} : p ∈ primesIn M Y ↔ p.Prime ∧ M < p ∧ p ≤ Y := by
  simp only [primesIn, mem_filter, Nat.mem_primesLE]; tauto

theorem sum_log_primesIn_le (M Y : ℕ) :
    ∑ p ∈ primesIn M Y, Real.log p / p ≤ 2 * Real.log Y :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)).trans
      (Erdos301Density.sum_log_div_le Y)

/-- The complete label pattern of a point. -/
def pat (q : Fin 3 → Quad) (S : Finset ℕ) (x : ℕ × ℕ) : S → Fin 4 := fun p => label q p x

/-- The expectation in the independent model. -/
noncomputable def modelE (q : Fin 3 → Quad) (S : Finset ℕ) (Φ : (S → Fin 4) → ℝ) : ℝ :=
  ∑ z : S → Fin 4, (∏ p : S, freq q p (z p)) * Φ z

theorem modelE_nonneg {q : Fin 3 → Quad} {S : Finset ℕ} {Φ : (S → Fin 4) → ℝ}
    (h : ∀ z, 0 ≤ Φ z) : 0 ≤ modelE q S Φ :=
  sum_nonneg fun z _ => mul_nonneg (prod_nonneg fun _ _ => freq_nonneg _ _ _) (h z)

/-- The expectation of a product over the primes. -/
theorem modelE_prod (q : Fin 3 → Quad) (S : Finset ℕ) (φ : S → Fin 4 → ℝ) :
    modelE q S (fun z => ∏ p : S, φ p (z p)) = ∏ p : S, ∑ j, freq q p j * φ p j := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  exact sum_congr rfl fun z _ => prod_mul_distrib.symm

theorem modelE_one (q : Fin 3 → Quad) {S : Finset ℕ} (hS : ∀ p ∈ S, 0 < p) :
    modelE q S (fun _ => 1) = 1 := by
  have h := modelE_prod q S fun _ _ => 1
  simp only [prod_const_one, mul_one] at h
  rw [h]
  exact prod_eq_one fun p _ => sum_freq q (hS p p.2)

/-- Extension of a pattern by the label `0`. -/
def extPat {S : Finset ℕ} (z : S → Fin 4) (p : ℕ) : Fin 4 := if h : p ∈ S then z ⟨p, h⟩ else 0

/-- The product of the primes with a nonzero label. -/
def labelled (q : Fin 3 → Quad) (S : Finset ℕ) (x : ℕ × ℕ) : ℕ :=
  ∏ p ∈ S.filter (fun p => label q p x ≠ 0), p

/-- Averages of nonnegative functions of the pattern are dominated by the model. -/
theorem sum_pattern_le {q : Fin 3 → Quad} (hq : Function.Injective q) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hS29 : ∀ p ∈ S, 29 ≤ p) {R N : ℕ} (hR : 2 ≤ R) (hRN : 3 * R ^ 5 ≤ N)
    (hsmall : ∑ p ∈ S, nz q p * Real.log p ≤ Real.log R / 2) {Φ : (S → Fin 4) → ℝ}
    (hΦ : ∀ z, 0 ≤ Φ z) :
    ∑ x ∈ (box N).filter (fun x => labelled q S x ≤ R), Φ (pat q S x) ≤
      4 * (N : ℝ) ^ 2 * modelE q S Φ := by
  classical
  rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (S → Fin 4))) (g := pat q S)
    (fun _ _ => mem_univ _), modelE, mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [sum_congr rfl (g := fun _ => Φ z) fun x hx => by rw [(mem_filter.mp hx).2], sum_const,
    nsmul_eq_mul]
  have hz1 : ∀ x, pat q S x = z ↔ ∀ p ∈ S, label q p x = extPat z p := by
    intro x
    constructor
    · rintro rfl p hp; simp [extPat, hp, pat]
    · intro h; funext p; have := h p p.2; simpa [extPat, pat] using this
  have hz2 : ∏ p : S, freq q p (z p) = ∏ p ∈ S, freq q p (extPat z p) := by
    rw [← prod_coe_sort S fun p => freq q p (extPat z p)]
    exact prod_congr rfl fun p _ => by simp [extPat]
  by_cases hsz : ∏ p ∈ S.filter (fun p => extPat z p ≠ 0), p ≤ R
  · have h := pattern_domination hq hS hS29 hR hRN hsmall (extPat z) hsz
    have h1 : ((((box N).filter fun x => labelled q S x ≤ R).filter
        fun x => pat q S x = z).card : ℝ) ≤ 4 * (N : ℝ) ^ 2 * ∏ p ∈ S, freq q p (extPat z p) := by
      refine le_trans ?_ h
      unfold cnt
      refine Nat.cast_le.mpr (card_le_card fun x hx => ?_)
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp h1).1, (hz1 x).mp h2⟩
    rw [hz2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (hΦ z)
  · have h1 : ((box N).filter fun x => labelled q S x ≤ R).filter (fun x => pat q S x = z) = ∅ := by
      refine filter_eq_empty_iff.mpr fun x hx h => hsz ?_
      have h2 := (mem_filter.mp hx).2
      have h3 := (hz1 x).mp h
      refine le_trans (le_of_eq ?_) h2
      unfold labelled
      refine prod_congr (filter_congr fun p hp => by rw [h3 p hp]) fun _ _ => rfl
    rw [h1, card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by positivity)
      (mul_nonneg (prod_nonneg fun _ _ => freq_nonneg _ _ _) (hΦ z))

/-- Points whose labelled primes have a large product are rare. -/
theorem cnt_labelled_gt (q : Fin 3 → Quad) (hq : Function.Injective q) {M Y R N : ℕ}
    (hM : 7 ≤ M) (hYN : Y ≤ N) (hR : 2 ≤ R) :
    Real.log R * cnt (box N) (fun x => R < labelled q (primesIn M Y) x) ≤
      24 * (N : ℝ) ^ 2 * Real.log Y := by
  classical
  set S := primesIn M Y
  have hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p ∧ p ≤ N := fun p hp => by
    have := mem_primesIn.mp hp; exact ⟨this.1, by omega, by omega⟩
  have hlab : ∀ p ∈ S, cnt (box N) (fun x => label q p x ≠ 0) ≤ 12 * (N : ℝ) ^ 2 / p := by
    intro p hp
    obtain ⟨hp1, hp7, hpN⟩ := hS p hp
    have h1 : cnt (box N) (fun x => label q p x ≠ 0) ≤
        ∑ j : Fin 3, cnt (box N) (fun x => (p : ℤ) ∣ (q j).eval x.1 x.2) := by
      refine le_trans ?_ (cnt_exists_le (box N) (univ : Finset (Fin 3))
        fun j x => (p : ℤ) ∣ (q j).eval x.1 x.2)
      refine cnt_mono (subset_refl _) fun x _ h => ?_
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq.mpr h
      exact ⟨j, mem_univ _, ((label_eq_succ_iff hq hp1 hp7 x j).mp hj.symm).2⟩
    refine h1.trans ((sum_le_sum fun j _ => cnt_dvd_box_le (q j) hp1 hpN).trans (le_of_eq ?_))
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  calc Real.log R * cnt (box N) (fun x => R < labelled q S x)
      ≤ ∑ x ∈ box N, ∑ p ∈ S, if label q p x ≠ 0 then Real.log p else 0 := by
        unfold cnt
        rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
        refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset _ _) fun x _ _ => sum_nonneg fun p _ => by
            split_ifs
            · exact Real.log_natCast_nonneg p
            · exact le_rfl)
        rw [← sum_filter, ← Real.log_prod fun p hp => by
          exact_mod_cast (hS p (mem_filter.mp hp).1).1.ne_zero]
        refine Real.log_le_log (by positivity) ?_
        rw [← Nat.cast_prod]
        exact_mod_cast (mem_filter.mp hx).2.le
    _ = ∑ p ∈ S, Real.log p * cnt (box N) (fun x => label q p x ≠ 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun p _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]; rfl
    _ ≤ ∑ p ∈ S, Real.log p * (12 * (N : ℝ) ^ 2 / p) :=
        sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hlab p hp) (Real.log_natCast_nonneg p)
    _ = 12 * (N : ℝ) ^ 2 * ∑ p ∈ S, Real.log p / p := by
        rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
    _ ≤ 12 * (N : ℝ) ^ 2 * (2 * Real.log Y) :=
        mul_le_mul_of_nonneg_left (sum_log_primesIn_le M Y) (by positivity)
    _ = _ := by ring

theorem sum_nz_log_le {q : Fin 3 → Quad} (hq : Function.Injective q) {M Y : ℕ} (hM : 7 ≤ M) :
    ∑ p ∈ primesIn M Y, nz q p * Real.log p ≤ 24 * Real.log Y := by
  calc _ ≤ ∑ p ∈ primesIn M Y, 12 * (Real.log p / p) := by
        refine sum_le_sum fun p hp => ?_
        have h := mem_primesIn.mp hp
        calc nz q p * Real.log p ≤ 12 / p * Real.log p :=
              mul_le_mul_of_nonneg_right (nz_le hq h.1 (by omega)) (Real.log_natCast_nonneg p)
          _ = _ := by ring
    _ ≤ 12 * (2 * Real.log Y) := by
        rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_log_primesIn_le M Y) (by norm_num)
    _ = _ := by ring

end PythagoreanAverages
