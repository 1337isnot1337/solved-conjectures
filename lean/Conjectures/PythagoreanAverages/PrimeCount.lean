import Conjectures.PythagoreanAverages.Atom
import Conjectures.PythagoreanAverages.Results

/-!
# Pythagorean averages: a local bound for prime counts

The numbers of prime factors from finitely many classes of primes, for the three forms of a row.
The differences of these counts lie, with probability close to one, in moving boxes, and their
joint atoms are bounded by a constant over the volume of the boxes.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter Topology

variable {κ : Type*} [DecidableEq κ]

/-- The number of prime factors of `t` in the class `i`, counted with multiplicity. -/
def classOmega (cls : ℕ → κ) (i : κ) (t : ℕ) : ℕ :=
  ∑ p ∈ t.primeFactors, if cls p = i then t.factorization p else 0

/-- The difference of the counts for the form `q j` and the third form `q 2`. -/
def countDiff (q : Fin 3 → Quad) (cls : ℕ → κ) (j : Fin 3) (x : ℕ × ℕ) (i : κ) : ℤ :=
  (classOmega cls i ((q j).val x.1 x.2) : ℤ) - classOmega cls i ((q 2).val x.1 x.2)

/-- The class has divergent reciprocal sum. -/
def Divergent (cls : ℕ → κ) (i : κ) : Prop :=
  ¬ Summable fun p : Nat.Primes => if cls p = i then 1 / ((p : ℕ) : ℝ) else 0

theorem classOmega_eq (cls : ℕ → κ) (i : κ) {t X : ℕ} (ht : 0 < t) (hX : t ≤ X) :
    classOmega cls i t = ∑ p ∈ Nat.primesLE X, if cls p = i then t.factorization p else 0 := by
  refine sum_subset (fun p hp => ?_) fun p _ hp => ?_
  · exact Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd ht (Nat.dvd_of_mem_primeFactors hp)).trans hX, Nat.prime_of_mem_primeFactors hp⟩
  · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
    rw [hp, ite_self]

theorem countDiff_eq {q : Fin 3 → Quad} (cls : ℕ → κ) {c : ℕ} (hc : ∀ j, (q j).slope ≤ c) {N : ℕ}
    {x : ℕ × ℕ} (hx : x ∈ tri c N) (j : Fin 3) (i : κ) :
    countDiff q cls j x i =
      ∑ p ∈ Nat.primesLE (2 * N ^ 2), if cls p = i then valDiff q j x p else 0 := by
  have hx' := mem_tri.mp hx
  have h := fun l => classOmega_eq cls i ((q l).val_pos (hc l) hx'.2 hx'.1.2.1)
    ((q l).val_le hx'.1.1.2 hx'.1.2.2)
  rw [countDiff, h, h]
  push_cast
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun p _ => by split_ifs <;> simp [valDiff]

/-- Outside the exceptional points the counts differ from the label sums by a bounded amount. -/
theorem countDiff_near {q : Fin 3 → Quad} (hq : Function.Injective q) (cls : ℕ → κ) {c : ℕ}
    (hc : ∀ j, (q j).slope ≤ c) {M Y N k : ℕ} (hM : 7 ≤ M) (hMY : M ≤ Y) (hYX : Y ≤ 2 * N ^ 2)
    {x : ℕ × ℕ} (hx : x ∈ tri c N) (hbad : ¬ SieveBad q M Y x) (hsmall : ¬ SmallBad q M k x) {l : ℝ}
    (hlarge : ∀ a, 0 < a → a ≤ 2 * N ^ 2 →
      ∑ p ∈ primesIn Y (2 * N ^ 2), (a.factorization p : ℝ) ≤ l)
    {E : ℕ} (hE : ((M + 1) * (2 * k) : ℕ) + l ≤ E) (i : κ) {j : Fin 3} {e : Fin 4 → ℤ}
    (he : ∀ l, e l = (if l = j.succ then 1 else 0) - if l = (2 : Fin 3).succ then 1 else 0) :
    |countDiff q cls j x i - labelSum cls (primesIn M Y) e i (pat q (primesIn M Y) x)| ≤ E := by
  have hx' := mem_tri.mp hx
  have hpos := fun l => (q l).val_pos (hc l) hx'.2 hx'.1.2.1
  have hle := fun l => (q l).val_le hx'.1.1.2 hx'.1.2.2
  have h1 : labelSum cls (primesIn M Y) e i (pat q (primesIn M Y) x) =
      ∑ p ∈ primesIn M Y, if cls p = i then valDiff q j x p else 0 := by
    rw [labelSum, ← sum_coe_sort (primesIn M Y) fun p => if cls p = i then valDiff q j x p else 0]
    refine sum_congr rfl fun p _ => ?_
    have hp := mem_primesIn.mp p.2
    have hb : ¬ BadAt q p x := fun h => hbad ⟨p, p.2, h⟩
    rw [valDiff, factorization_eq_label hq hc hp.1 (by omega) hx hb,
      factorization_eq_label hq hc hp.1 (by omega) hx hb, he]
    simp [pat]
    rfl
  rw [countDiff_eq cls hc hx, h1, primesLE_split (hMY.trans hYX),
    sum_union (primesLE_disjoint _ _), primesIn_split hMY hYX, sum_union (primesIn_disjoint _ _ _),
    show ∀ a b d : ℤ, a + (b + d) - b = a + d by intros; ring]
  have h2 : |∑ p ∈ Nat.primesLE M, if cls p = i then valDiff q j x p else 0| ≤
      ((M + 1) * (2 * k) : ℕ) := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * k : ℤ) fun p hp => ?_).trans ?_)
    · have h3 : ∀ l, ((q l).val x.1 x.2).factorization p < 2 * k := fun l => by
        by_contra! hcon
        exact hsmall ⟨(p, l), mem_product.mpr ⟨hp, mem_univ _⟩, hcon⟩
      have h4 := h3 j
      have h5 := h3 2
      split_ifs
      · unfold valDiff; rw [abs_le]; omega
      · simp
    · have h6 : (Nat.primesLE M).card ≤ M + 1 := by
        refine (card_le_card (t := range (M + 1)) fun p hp => ?_).trans_eq (card_range _)
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1)
      rw [nsmul_eq_mul]; push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h6) (by positivity)
  have h3 : |((∑ p ∈ primesIn Y (2 * N ^ 2), if cls p = i then valDiff q j x p else 0 : ℤ) : ℝ)| ≤
      l := by
    have h4 : ((∑ p ∈ primesIn Y (2 * N ^ 2), if cls p = i then valDiff q j x p else 0 : ℤ) : ℝ) =
        ∑ p ∈ primesIn Y (2 * N ^ 2), (if cls p = i then
            (((q j).val x.1 x.2).factorization p : ℝ) else 0) -
          ∑ p ∈ primesIn Y (2 * N ^ 2), (if cls p = i then
            (((q 2).val x.1 x.2).factorization p : ℝ) else 0) := by
      push_cast
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by split_ifs <;> simp [valDiff]
    have h5 : ∀ l', 0 ≤ ∑ p ∈ primesIn Y (2 * N ^ 2), (if cls p = i then
        (((q l').val x.1 x.2).factorization p : ℝ) else 0) ∧
        ∑ p ∈ primesIn Y (2 * N ^ 2), (if cls p = i then
          (((q l').val x.1 x.2).factorization p : ℝ) else 0) ≤ l := fun l' =>
      ⟨sum_nonneg fun p _ => by split_ifs <;> positivity,
        (sum_le_sum fun p _ => by split_ifs <;> simp).trans (hlarge _ (hpos l') (hle l'))⟩
    rw [h4, abs_le]
    have := h5 j
    have := h5 2
    constructor <;> linarith
  have h7 : (|(∑ p ∈ Nat.primesLE M, if cls p = i then valDiff q j x p else 0) +
      ∑ p ∈ primesIn Y (2 * N ^ 2), if cls p = i then valDiff q j x p else 0| : ℤ) ≤ (E : ℝ) := by
    have h8 : ((|∑ p ∈ Nat.primesLE M, if cls p = i then valDiff q j x p else 0| : ℤ) : ℝ) ≤
        (((M + 1) * (2 * k) : ℕ) : ℝ) := by exact_mod_cast h2
    rw [Int.cast_abs] at h8 ⊢
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (by linarith)
  exact_mod_cast h7

/-- The center of a label sum. -/
def center (q : Fin 3 → Quad) (cls : ℕ → κ) (S : Finset ℕ) (e : Fin 4 → ℤ) (i : κ) : ℝ :=
  ∑ p ∈ S, (if cls p = i then 1 else 0) * meanExp q e p

theorem mass_nonneg (cls : ℕ → κ) (S : Finset ℕ) (i : κ) : 0 ≤ mass cls S i :=
  sum_nonneg fun p _ => by split_ifs <;> positivity

theorem abs_center_le {q : Fin 3 → Quad} (hq : Function.Injective q) (cls : ℕ → κ)
    {M Y : ℕ} (hM : 7 ≤ M) {e : Fin 4 → ℤ} (he : ∀ j, |e j| ≤ 1) (he0 : e 0 = 0) (i : κ) :
    |center q cls (primesIn M Y) e i| ≤ 12 * mass cls (primesIn M Y) i := by
  rw [mass, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  have hp' := mem_primesIn.mp hp
  split_ifs
  · rw [one_mul, mul_one_div]
    refine le_trans ?_ (nz_le hq hp'.1 (by omega))
    have h1 := sum_freq q hp'.1.pos
    rw [Fin.sum_univ_succ] at h1
    have h2 : nz q p = ∑ l : Fin 3, freq q p l.succ := by unfold nz; linarith
    rw [meanExp, Fin.sum_univ_succ, he0, Int.cast_zero, mul_zero, zero_add, h2]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_of_nonneg (freq_nonneg _ _ _)]
    exact mul_le_of_le_one_right (freq_nonneg _ _ _) (by exact_mod_cast he _)
  · simp

open scoped Classical in
/-- Large deviations of a label sum are rare. -/
theorem cnt_deviation_le {q : Fin 3 → Quad} (hq : Function.Injective q) (cls : ℕ → κ)
    {M Y N : ℕ} (hM : 7 ≤ M) (hY : Y ^ 4 ≤ N) {e : Fin 4 → ℤ} (he : ∀ j, |e j| ≤ 1) (he0 : e 0 = 0)
    (i : κ) {K : ℝ} (hK : 0 < K) :
    cnt (box N) (fun x => K * Real.sqrt (mass cls (primesIn M Y) i + 1) <
      |(labelSum cls (primesIn M Y) e i (pat q (primesIn M Y) x) : ℝ) -
        center q cls (primesIn M Y) e i|) ≤ 240 / K ^ 2 * (N : ℝ) ^ 2 := by
  set S := primesIn M Y with hSdef
  set u : ℕ → ℝ := fun p => if cls p = i then 1 else 0 with hu
  have hu4 : ∀ p, |u p| ≤ 4 := fun p => by rw [hu]; dsimp only; split_ifs <;> norm_num
  have hm := mass_nonneg cls S i
  have hY2 : Y ^ 2 ≤ N := by
    refine le_trans ?_ hY
    rcases Nat.eq_zero_or_pos Y with rfl | h
    · simp
    · exact Nat.pow_le_pow_right h (by norm_num)
  have h1 := variance_le hq he he0 hu4 (M := M) (Y := Y) (N := N) hM hY2
  rw [← hSdef] at h1
  have h2 : ∀ x, ∑ p ∈ S, centered q e u p (label q p x) =
      (labelSum cls S e i (pat q S x) : ℝ) - center q cls S e i := by
    intro x
    have h3 : (labelSum cls S e i (pat q S x) : ℝ) =
        ∑ p ∈ S, (((if cls p = i then e (label q p x) else 0 : ℤ)) : ℝ) := by
      rw [labelSum, Int.cast_sum, ← sum_coe_sort S]; rfl
    rw [h3, center, ← sum_sub_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [centered, hu]; dsimp only; split_ifs <;> simp
  have h3 : ∑ p ∈ S, u p ^ 2 / p = mass cls S i :=
    sum_congr rfl fun p _ => by rw [hu]; dsimp only; split_ifs <;> simp
  rw [h3] at h1
  simp only [h2] at h1
  have h4 : 192 * (Y : ℝ) ^ 4 * N ≤ 192 * (N : ℝ) ^ 2 := by
    have : ((Y : ℝ)) ^ 4 ≤ N := by exact_mod_cast hY
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h5 : cnt (box N) (fun x => K * Real.sqrt (mass cls S i + 1) <
      |(labelSum cls S e i (pat q S x) : ℝ) - center q cls S e i|) * (K ^ 2 * (mass cls S i + 1)) ≤
      240 * (N : ℝ) ^ 2 * (mass cls S i + 1) := by
    refine le_trans ?_ (h1.trans (by nlinarith [sq_nonneg (N : ℝ)]))
    unfold cnt
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun x _ _ => sq_nonneg _)
    have h6 := (mem_filter.mp hx).2
    have h7 := pow_le_pow_left₀ (by positivity) h6.le 2
    rwa [mul_pow, Real.sq_sqrt (by linarith), sq_abs] at h7
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (show 0 < mass cls S i + 1 by linarith)
  linarith

theorem sum_primes_eq (g : ℕ → ℝ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ T : Finset Nat.Primes, ∑ p ∈ S, g p = ∑ p ∈ T, g p :=
  ⟨S.subtype Nat.Prime, (sum_subtype_of_mem g hS).symm⟩

theorem tendsto_mass {cls : ℕ → κ} {i : κ} (h : Divergent cls i) (M : ℕ) :
    Tendsto (fun Y => mass cls (primesIn M Y) i) atTop atTop := by
  set g : ℕ → ℝ := fun p => if cls p = i then 1 / (p : ℝ) else 0 with hg
  have g0 : ∀ p, 0 ≤ g p := fun p => by rw [hg]; dsimp only; split_ifs <;> positivity
  refine tendsto_atTop_atTop_of_monotone (fun Y Y' hY => ?_) fun b => ?_
  · refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => g0 p
    have := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨this.1, this.2.1, this.2.2.trans hY⟩
  · by_contra! hcon
    refine h ((summable_iff_bound fun p => g0 p).mpr ?_)
    obtain ⟨C, hC⟩ := exists_nat_ge (∑ p ∈ Nat.primesLE M, g p + b)
    refine ⟨C, fun s => le_trans ?_ hC⟩
    obtain ⟨Y, hY⟩ := (s.image fun p : Nat.Primes => (p : ℕ)).exists_nat_subset_range
    have h1 : ∑ p ∈ s, g p = ∑ p ∈ s.image fun p : Nat.Primes => (p : ℕ), g p :=
      (sum_image fun _ _ _ _ h => Nat.Primes.coe_nat_injective h).symm
    rw [h1]
    have h2 : (s.image fun p : Nat.Primes => (p : ℕ)) ⊆ Nat.primesLE M ∪ primesIn M (M + Y) := by
      intro p hp
      have h3 := mem_range.mp (hY hp)
      obtain ⟨p', -, rfl⟩ := mem_image.mp hp
      rw [← primesLE_split (Nat.le_add_right M Y)]
      exact Nat.mem_primesLE.mpr ⟨by omega, p'.2⟩
    refine (sum_le_sum_of_subset_of_nonneg h2 fun p _ _ => g0 p).trans ?_
    rw [sum_union (primesLE_disjoint _ _)]
    exact add_le_add le_rfl (hcon (M + Y)).le

theorem mass_le_tsum {cls : ℕ → κ} {i : κ}
    (h : Summable fun p : Nat.Primes => if cls p = i then 1 / ((p : ℕ) : ℝ) else 0) (M Y : ℕ) :
    mass cls (primesIn M Y) i ≤
      ∑' p : Nat.Primes, if cls p = i then 1 / ((p : ℕ) : ℝ) else 0 := by
  obtain ⟨T, hT⟩ := sum_primes_eq (fun p => if cls p = i then 1 / (p : ℝ) else 0) (primesIn M Y)
    fun p hp => (mem_primesIn.mp hp).1
  rw [mass, hT]
  exact h.sum_le_tsum T fun p _ => by split_ifs <;> positivity

end PythagoreanAverages

end
