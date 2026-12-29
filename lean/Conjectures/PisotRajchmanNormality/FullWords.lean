import Conjectures.PisotRajchmanNormality.Greedy

/-!
# Cylinders with full image

The left end points of the cylinders of length `n` of the greedy map in base `b` that are mapped
affinely onto `[0, 1)` form a finite set `full b n`. It has at least `b ^ n / (n + 1)` elements.
-/

open Finset

namespace PisotRajchmanNormality

/-- `u` is the left end point of a full cylinder of length `n`: the interval
`[u, u + b ^ (-n))` lies in `[0, 1)`, the first `n` iterates are affine on it with slopes
`b ^ j`, and the last one maps it onto `[0, 1)`. -/
structure IsFull (b : ℝ) (n : ℕ) (u : ℝ) : Prop where
  nonneg : 0 ≤ u
  right_le : u + (b⁻¹) ^ n ≤ 1
  affine : ∀ j ≤ n, ∀ z ∈ Set.Ico (0 : ℝ) 1,
    (greedy b)^[j] (u + (b⁻¹) ^ n * z) = (greedy b)^[j] u + (b⁻¹) ^ (n - j) * z
  last : (greedy b)^[n] u = 0

open Classical in
/-- The left end points of the full cylinders, built from the first digit. -/
noncomputable def full (b : ℝ) : ℕ → Finset ℝ
  | 0 => {0}
  | n + 1 => ((range (⌊b⌋₊ + 1) ×ˢ full b n).filter fun q => q.1 + q.2 + (b⁻¹) ^ n ≤ b).image
      fun q => b⁻¹ * (q.1 + q.2)

variable {b : ℝ} (hb : 1 < b)
include hb

lemma mem_full_succ {n : ℕ} {u : ℝ} :
    u ∈ full b (n + 1) ↔ ∃ a : ℕ, ∃ v ∈ full b n, a + v + (b⁻¹) ^ n ≤ b ∧ b⁻¹ * (a + v) = u := by
  classical
  have hb0 : 0 < b := by linarith
  rw [full, mem_image]
  constructor
  · rintro ⟨⟨a, v⟩, h, rfl⟩
    rw [mem_filter, mem_product] at h
    exact ⟨a, v, h.1.2, h.2, rfl⟩
  · rintro ⟨a, v, hv, h, rfl⟩
    have hv0 : ∀ n, ∀ v ∈ full b n, 0 ≤ v := by
      intro n
      induction n with
      | zero => intro v hv; rw [full, mem_singleton] at hv; exact hv.ge
      | succ n ih =>
        intro v hv
        rw [full, mem_image] at hv
        obtain ⟨⟨a, w⟩, h, rfl⟩ := hv
        rw [mem_filter, mem_product] at h
        have := ih w h.1.2
        positivity
    refine ⟨(a, v), mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 (Nat.lt_succ_of_le ?_), hv⟩, h⟩, rfl⟩
    refine Nat.le_floor ?_
    have := hv0 n v hv
    have : 0 < (b⁻¹) ^ n := by positivity
    linarith

lemma greedy_digit (a : ℕ) {y : ℝ} (hy : y ∈ Set.Ico (0 : ℝ) 1) : greedy b (b⁻¹ * (a + y)) = y := by
  have hb0 : b ≠ 0 := by linarith
  rw [greedy_eq_fract, mul_inv_cancel_left₀ hb0, add_comm, Int.fract_add_natCast,
    Int.fract_eq_self.2 hy]

/-- The recursive set consists exactly of the full left end points. -/
theorem mem_full_iff {n : ℕ} {u : ℝ} : u ∈ full b n ↔ IsFull b n u := by
  have hb0 : 0 < b := by linarith
  induction n generalizing u with
  | zero =>
    rw [full, mem_singleton]
    constructor
    · rintro rfl
      exact ⟨le_rfl, by simp, fun j hj z _ => by
        obtain rfl : j = 0 := by omega
        simp, rfl⟩
    · intro h; exact h.last
  | succ n ih =>
    rw [mem_full_succ hb]
    have hin : 0 < (b⁻¹) ^ n := by positivity
    constructor
    · rintro ⟨a, v, hv, h, rfl⟩
      have hv := ih.1 hv
      have hmem : ∀ z ∈ Set.Ico (0 : ℝ) 1, v + (b⁻¹) ^ n * z ∈ Set.Ico (0 : ℝ) 1 := fun z hz => by
        have h1 := hv.right_le
        have h2 := hv.nonneg
        have h3 := mul_lt_mul_of_pos_left hz.2 hin
        have h4 := mul_nonneg hin.le hz.1
        constructor <;> linarith
      have hstep : ∀ z ∈ Set.Ico (0 : ℝ) 1,
          greedy b (b⁻¹ * (a + v) + (b⁻¹) ^ (n + 1) * z) = v + (b⁻¹) ^ n * z := fun z hz => by
        rw [← greedy_digit hb a (hmem z hz)]
        congr 1; ring
      have hstep0 : greedy b (b⁻¹ * (a + v)) = v := by simpa using hstep 0 (by simp)
      refine ⟨by have := hv.nonneg; positivity, ?_, fun j hj z hz => ?_, ?_⟩
      · calc b⁻¹ * (a + v) + (b⁻¹) ^ (n + 1) = b⁻¹ * (a + v + (b⁻¹) ^ n) := by ring
          _ ≤ b⁻¹ * b := by gcongr
          _ = 1 := inv_mul_cancel₀ hb0.ne'
      · cases j with
        | zero => simp
        | succ j =>
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hstep z hz, hstep0,
            hv.affine j (by omega) z hz, Nat.add_sub_add_right]
      · rw [Function.iterate_succ_apply, hstep0, hv.last]
    · intro h
      have hfl : (0 : ℤ) ≤ ⌊b * u⌋ := Int.floor_nonneg.2 (mul_nonneg hb0.le h.nonneg)
      have ha : ((⌊b * u⌋.toNat : ℕ) : ℝ) = ⌊b * u⌋ := by
        exact_mod_cast Int.toNat_of_nonneg hfl
      have hu : (⌊b * u⌋ : ℝ) + greedy b u = b * u := floor_add_greedy b u
      have h1 : ∀ z ∈ Set.Ico (0 : ℝ) 1,
          greedy b (u + (b⁻¹) ^ (n + 1) * z) = greedy b u + (b⁻¹) ^ n * z := fun z hz => by
        simpa using h.affine 1 (by omega) z hz
      refine ⟨⌊b * u⌋.toNat, greedy b u, ih.2 ⟨greedy_nonneg b u, ?_, fun j hj z hz => ?_, ?_⟩,
        ?_, ?_⟩
      · by_contra hc
        rw [not_le] at hc
        have h2 : 0 ≤ 1 - greedy b u := by linarith [greedy_lt_one b u]
        have h3 : (1 - greedy b u) / (b⁻¹) ^ n ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨by positivity, by rw [div_lt_one hin]; linarith⟩
        have h4 := h1 _ h3
        rw [mul_div_cancel₀ _ hin.ne'] at h4
        linarith [greedy_lt_one b (u + (b⁻¹) ^ (n + 1) * ((1 - greedy b u) / (b⁻¹) ^ n))]
      · rw [← h1 z hz, ← Function.iterate_succ_apply, h.affine (j + 1) (by omega) z hz,
          Function.iterate_succ_apply, Nat.add_sub_add_right]
      · rw [← Function.iterate_succ_apply]; exact h.last
      · rw [ha, hu]
        have := mul_le_mul_of_nonneg_left h.right_le hb0.le
        rw [mul_add, pow_succ', mul_inv_cancel_left₀ hb0.ne', mul_one] at this
        exact this
      · rw [ha, hu, inv_mul_cancel_left₀ hb0.ne']

omit hb in
lemma IsFull.lt_one {n : ℕ} {u : ℝ} (h : IsFull b n u) (hb : 1 < b) : u < 1 := by
  have : 0 < (b⁻¹) ^ n := by positivity
  linarith [h.right_le]

/-- Distinct full cylinders of the same length are disjoint, so their left end points are
separated by the common length. -/
lemma full_separated {n : ℕ} {u v : ℝ} (hu : IsFull b n u) (hv : IsFull b n v) (huv : u < v) :
    u + (b⁻¹) ^ n ≤ v := by
  have hin : 0 < (b⁻¹) ^ n := by positivity
  by_contra hc
  rw [not_le] at hc
  have h1 : (v - u) / (b⁻¹) ^ n ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hin.le, by rw [div_lt_one hin]; linarith⟩
  have h2 := hu.affine n le_rfl _ h1
  rw [mul_div_cancel₀ _ hin.ne', add_sub_cancel, hv.last, hu.last, Nat.sub_self, pow_zero,
    one_mul, zero_add] at h2
  have : 0 < (v - u) / (b⁻¹) ^ n := div_pos (by linarith) hin
  linarith

open Classical in
/-- The number of full cylinders of length `n` inside `[0, u)`. -/
noncomputable def fullCount (b : ℝ) (n : ℕ) (u : ℝ) : ℕ :=
  ((full b n).filter fun v => v + (b⁻¹) ^ n ≤ u).card

lemma fullCount_one (n : ℕ) : fullCount b n 1 = (full b n).card := by
  classical
  rw [fullCount, filter_true_of_mem fun v hv => ((mem_full_iff hb).1 hv).right_le]

lemma fullCount_succ (n : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (fullCount b (n + 1) u : ℝ) = ⌊b * u⌋ * fullCount b n 1 + fullCount b n (greedy b u) := by
  classical
  have hb0 : 0 < b := by linarith
  have hin : 0 < (b⁻¹) ^ n := by positivity
  have hfl : (0 : ℤ) ≤ ⌊b * u⌋ := Int.floor_nonneg.2 (mul_nonneg hb0.le hu.1)
  set k := ⌊b * u⌋.toNat with hk
  have ha : (k : ℝ) = ⌊b * u⌋ := by exact_mod_cast Int.toNat_of_nonneg hfl
  have hbu : (k : ℝ) + greedy b u = b * u := by rw [ha]; exact floor_add_greedy b u
  have hg0 := greedy_nonneg b u
  have hg1 := greedy_lt_one b u
  have hbub : b * u ≤ b := by nlinarith [hu.2]
  let A : Finset (ℕ × ℝ) := range k ×ˢ full b n
  let B : Finset (ℕ × ℝ) := {k} ×ˢ (full b n).filter fun v => v + (b⁻¹) ^ n ≤ greedy b u
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    rintro ⟨a, v⟩ h1 h2
    rw [mem_product] at h1 h2
    exact absurd (mem_singleton.1 h2.1) (mem_range.1 h1.1).ne
  have himg : (full b (n + 1)).filter (fun v => v + (b⁻¹) ^ (n + 1) ≤ u)
      = (A ∪ B).image fun q => b⁻¹ * (q.1 + q.2) := by
    ext w
    have e : ∀ (a : ℕ) (v : ℝ), b⁻¹ * (a + v) + (b⁻¹) ^ (n + 1) ≤ u ↔ a + v + (b⁻¹) ^ n ≤ b * u := by
      intro a v
      rw [show b⁻¹ * (a + v) + (b⁻¹) ^ (n + 1) = b⁻¹ * (a + v + (b⁻¹) ^ n) by ring,
        inv_mul_le_iff₀ hb0]
    rw [mem_filter, mem_full_succ hb, mem_image]
    constructor
    · rintro ⟨⟨a, v, hv, -, rfl⟩, h2⟩
      rw [e, ← hbu] at h2
      have hv' := (mem_full_iff hb).1 hv
      have hv0 := hv'.nonneg
      have h3 : a ≤ k := by
        have : (a : ℝ) < k + 1 := by linarith
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      refine ⟨(a, v), mem_union.2 ?_, rfl⟩
      rcases h3.lt_or_eq with h4 | rfl
      · exact Or.inl (mem_product.2 ⟨mem_range.2 h4, hv⟩)
      · exact Or.inr (mem_product.2 ⟨mem_singleton_self _, mem_filter.2 ⟨hv, by linarith⟩⟩)
    · rintro ⟨⟨a, v⟩, h1, rfl⟩
      have h2 : v ∈ full b n ∧ a + v + (b⁻¹) ^ n ≤ b * u := by
        rcases mem_union.1 h1 with h1 | h1
        · obtain ⟨h3, h4⟩ := mem_product.1 h1
          have h5 := ((mem_full_iff hb).1 h4).right_le
          have h6 : (a : ℝ) + 1 ≤ k := by exact_mod_cast mem_range.1 h3
          exact ⟨h4, by simp only at h5; linarith⟩
        · obtain ⟨h3, h4⟩ := mem_product.1 h1
          obtain ⟨h5, h6⟩ := mem_filter.1 h4
          rw [mem_singleton] at h3
          simp only at h3 h5 h6
          exact ⟨h5, by rw [h3]; linarith⟩
      exact ⟨⟨a, v, h2.1, h2.2.trans hbub, rfl⟩, (e a v).2 h2.2⟩
  have hinj : Set.InjOn (fun q : ℕ × ℝ => b⁻¹ * (q.1 + q.2)) (A ∪ B : Finset (ℕ × ℝ)) := by
    have hmem : ∀ q ∈ A ∪ B, q.2 ∈ Set.Ico (0 : ℝ) 1 := by
      intro q hq
      have : q.2 ∈ full b n := by
        rcases mem_union.1 hq with h1 | h1
        · exact (mem_product.1 h1).2
        · exact (mem_filter.1 (mem_product.1 h1).2).1
      have h2 := (mem_full_iff hb).1 this
      exact ⟨h2.nonneg, h2.lt_one hb⟩
    rintro ⟨a, v⟩ h1 ⟨a', v'⟩ h2 h3
    have h4 := hmem _ h1
    have h5 := hmem _ h2
    have h6 : v = v' := by
      have := congrArg (greedy b) h3
      simpa only [greedy_digit hb a h4, greedy_digit hb a' h5] using this
    have h7 := mul_left_cancel₀ (inv_ne_zero hb0.ne') h3
    simp only [h6, add_left_inj, Nat.cast_inj] at h7
    rw [h6, h7]
  rw [fullCount, himg, card_image_of_injOn hinj, card_union_of_disjoint hAB, card_product,
    card_product, card_range, card_singleton, one_mul, ← fullCount_one hb, ← ha]
  push_cast
  rfl

/-- The cylinders of length `n` cover `[0, u)`, classified by the last time at which their image
is full. -/
lemma cover_count (n : ℕ) : ∀ u ∈ Set.Icc (0 : ℝ) 1,
    b ^ n * u + fullCount b 0 u ≤ 1 + ∑ j ∈ range (n + 1), (fullCount b j u : ℝ) := by
  induction n with
  | zero => intro u hu; simp [hu.2]
  | succ n ih =>
    intro u hu
    have h1 := ih 1 one_mem
    have h2 := ih _ (greedy_mem b u)
    have h3 : fullCount b 0 (greedy b u) = 0 := by
      classical
      rw [fullCount, card_eq_zero, filter_eq_empty_iff]
      intro v hv
      rw [full, mem_singleton] at hv
      rw [hv]; simp [greedy_lt_one b u]
    have h4 : fullCount b 0 1 = 1 := by rw [fullCount_one hb]; rfl
    rw [h3, Nat.cast_zero, add_zero] at h2
    rw [h4, Nat.cast_one, mul_one] at h1
    have hfl : (0 : ℝ) ≤ ⌊b * u⌋ := by
      exact_mod_cast Int.floor_nonneg.2 (mul_nonneg (by linarith : (0 : ℝ) ≤ b) hu.1)
    rw [sum_range_succ', sum_congr rfl fun j _ => fullCount_succ hb j hu, sum_add_distrib,
      ← mul_sum]
    have h5 := mul_le_mul_of_nonneg_left 
      (by linarith : b ^ n ≤ ∑ j ∈ range (n + 1), (fullCount b j 1 : ℝ)) hfl
    have h6 : b ^ (n + 1) * u = ⌊b * u⌋ * b ^ n + b ^ n * greedy b u := by
      linear_combination (-(b ^ n)) * floor_add_greedy b u
    rw [h6]
    linarith

lemma card_full_mono (n : ℕ) : (full b n).card ≤ (full b (n + 1)).card := by
  have hb0 : 0 < b := by linarith
  refine card_le_card_of_injOn (fun v => b⁻¹ * v) (fun v hv => ?_) fun v _ w _ h =>
    mul_left_cancel₀ (inv_ne_zero hb0.ne') h
  refine (mem_full_succ hb).2 ⟨0, v, hv, ?_, by simp⟩
  have := ((mem_full_iff hb).1 hv).right_le
  push_cast; linarith

/-- **Many words with full image**, formula (2). -/
theorem le_card_full (n : ℕ) : b ^ n / (n + 1) ≤ (full b n).card := by
  have h1 := cover_count hb n 1 one_mem
  have h4 : fullCount b 0 1 = 1 := by rw [fullCount_one hb]; rfl
  rw [h4, Nat.cast_one, mul_one] at h1
  have h2 : ∑ j ∈ range (n + 1), (fullCount b j 1 : ℝ) ≤ ∑ j ∈ range (n + 1), ((full b n).card : ℝ) := by
    refine sum_le_sum fun j hj => ?_
    rw [fullCount_one hb]
    exact_mod_cast monotone_nat_of_le_succ (card_full_mono hb) (Nat.lt_succ_iff.1 (mem_range.1 hj))
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  rw [div_le_iff₀ (by positivity)]
  push_cast at h2
  linarith

end PisotRajchmanNormality
