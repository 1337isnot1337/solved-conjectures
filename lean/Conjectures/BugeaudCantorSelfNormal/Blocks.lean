import Conjectures.BugeaudCantorSelfNormal.Words
import Conjectures.PisotRajchmanNormality.Parry
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# Partitions of the unit interval into full cylinders

The full cylinders `[s_i + a b^{-i-1}, s_i + (a+1) b^{-i-1})` with `s_i` the value of the first
`i` digits of `1` and `a` below the next digit partition the unit interval. Products of this
partition with itself are again partitions into full cylinders.
-/

open MeasureTheory Filter Topology Set PisotRajchmanNormality
open scoped ENNReal

namespace BugeaudCantorSelfNormal

/-- Lebesgue measure on `[0, 1)`. -/
noncomputable abbrev uI : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure uI := ⟨by simp [uI]⟩

/-- The inverse branch of a full cylinder of order `n` with left end point `u`. -/
noncomputable def br (b : ℝ) (n : ℕ) (u z : ℝ) : ℝ := u + (b⁻¹) ^ n * z

@[fun_prop]
lemma measurable_br (b : ℝ) (n : ℕ) (u : ℝ) : Measurable (br b n u) := by unfold br; fun_prop

/-- A countable partition of the unit interval into full cylinders. -/
structure Blocks (b : ℝ) (J : Type) (len : J → ℕ) (u : J → ℝ) : Prop where
  pos : ∀ j, 1 ≤ len j
  full : ∀ j, IsFull b (len j) (u j)
  split : uI = Measure.sum fun j => ENNReal.ofReal ((b⁻¹) ^ len j) • uI.map (br b (len j) (u j))

lemma br_mem {b : ℝ} (hb : 1 < b) {n : ℕ} {u : ℝ} (h : IsFull b n u) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) : br b n u z ∈ Ico (0 : ℝ) 1 := by
  have h0 : 0 < (b⁻¹) ^ n := by have : 0 < b := by linarith
                                positivity
  refine ⟨add_nonneg h.nonneg (mul_nonneg h0.le hz.1), ?_⟩
  have : (b⁻¹) ^ n * z < (b⁻¹) ^ n * 1 := by gcongr; exact hz.2
  have := h.right_le
  unfold br; linarith

lemma iterate_br {b : ℝ} {n : ℕ} {u : ℝ} (h : IsFull b n u) {z : ℝ} (hz : z ∈ Ico (0 : ℝ) 1) :
    (greedy b)^[n] (br b n u z) = z := by
  rw [br, h.affine n le_rfl z hz, h.last]; simp

/-- The digits of a full cylinder do not depend on the point. -/
lemma digs_br {b : ℝ} (hb : 1 < b) {n : ℕ} {u : ℝ} (h : IsFull b n u) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) : digs b n (br b n u z) = digs b n u := by
  have hb0 : 0 < b := by linarith
  refine digs_congr n fun i hi => ?_
  have h1 := h.affine i hi.le z hz
  have h2 := h.affine (i + 1) hi z hz
  have h3 := nfloor_add_greedy hb0.le (iterate_greedy_mem b (u := br b n u z)
    ⟨(br_mem hb h hz).1, (br_mem hb h hz).2.le⟩ i).1
  have h4 := nfloor_add_greedy hb0.le (iterate_greedy_mem b (u := u)
    ⟨h.nonneg, (h.lt_one hb).le⟩ i).1
  rw [← Function.iterate_succ_apply' (greedy b)] at h3 h4
  have h5 : (b⁻¹) ^ (n - i) = b⁻¹ * (b⁻¹) ^ (n - (i + 1)) := by
    rw [← pow_succ']; congr 1; omega
  have h6 : b * ((b⁻¹) ^ (n - i) * z) = (b⁻¹) ^ (n - (i + 1)) * z := by
    rw [h5]; field_simp
  unfold br at h3 ⊢
  have : (⌊b * (greedy b)^[i] (u + (b⁻¹) ^ n * z)⌋₊ : ℝ) = ⌊b * (greedy b)^[i] u⌋₊ := by
    rw [h2] at h3
    have h7 : b * (greedy b)^[i] (u + (b⁻¹) ^ n * z)
        = b * (greedy b)^[i] u + (b⁻¹) ^ (n - (i + 1)) * z := by rw [h1, mul_add, h6]
    linarith
  exact_mod_cast this

/-- Affine change of variables from the unit interval. -/
lemma restrict_Ico_eq {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    volume.restrict (Ico c (c + δ)) = ENNReal.ofReal δ • uI.map fun z => c + δ * z := by
  have hm : Measurable fun z : ℝ => c + δ * z := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have h1 : (fun z : ℝ => c + δ * z) '' Ico 0 1 = Ico c (c + δ) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have := hz.1; have := hz.2
      exact ⟨by nlinarith, by nlinarith⟩
    · intro hy
      refine ⟨(y - c) / δ, ⟨div_nonneg (by linarith [hy.1]) hδ.le, ?_⟩, ?_⟩
      · rw [div_lt_one hδ]; linarith [hy.2]
      · simp only; field_simp; ring
  rw [lintegral_smul_measure, lintegral_map hf hm, ← h1,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ico (f' := fun _ => δ)
      (fun x _ => by simpa using (((hasDerivAt_id x).const_mul δ).const_add c).hasDerivWithinAt)
      (fun x _ y _ h => by simpa [hδ.ne'] using h), abs_of_pos hδ,
    lintegral_const_mul (ENNReal.ofReal δ) (f := fun z => f (c + δ * z)) (hf.comp hm)]
  rfl

section base

variable {b : ℝ} (hb : 1 < b)
include hb

/-- The first `i` digits of `x` followed by a letter below the next digit form a full word. -/
lemma full_piece (i : ℕ) : ∀ {x : ℝ}, x ∈ Icc (0 : ℝ) 1 → ∀ a < ⌊b * (greedy b)^[i] x⌋₊,
    val b (digs b i x) + a * (b⁻¹) ^ (i + 1) ∈ full b (i + 1) := by
  have hb0 : 0 < b := by linarith
  induction i with
  | zero =>
    intro x hx a ha
    refine (mem_full_succ hb).2 ⟨a, 0, by simp [full], ?_, by simp [digs, val, mul_comm]⟩
    have h1 : ((a + 1 : ℕ) : ℝ) ≤ b * x := (Nat.le_floor_iff (by have := hx.1; positivity)).1 ha
    have h2 : b * x ≤ b * 1 := by gcongr; exact hx.2
    push_cast at h1
    simp only [pow_zero]; linarith
  | succ i ih =>
    intro x hx a ha
    rw [Function.iterate_succ_apply] at ha
    have hT := greedy_mem b x
    refine (mem_full_succ hb).2 ⟨⌊b * x⌋₊, _, ih hT a ha, ?_, ?_⟩
    · have h0 := (iterate_greedy_mem b hT i).1
      have h1 : ((a + 1 : ℕ) : ℝ) ≤ b * (greedy b)^[i] (greedy b x) :=
        (Nat.le_floor_iff (by positivity)).1 ha
      have h2 := nfloor_add_greedy hb0.le hx.1
      have h3 : b * x ≤ b * 1 := by gcongr; exact hx.2
      rw [val_digs hb i hT.1]
      have h4 : ((a : ℝ) + 1) * (b⁻¹) ^ (i + 1) ≤ (b⁻¹) ^ i * (greedy b)^[i] (greedy b x) := by
        push_cast at h1
        calc _ ≤ (b * (greedy b)^[i] (greedy b x)) * (b⁻¹) ^ (i + 1) := by gcongr
          _ = _ := by rw [pow_succ]; field_simp
      linarith
    · rw [digs, val, pow_succ (b⁻¹) (i + 1)]; ring

/-- The value of the first `i` digits of `1`. -/
noncomputable def sOne (b : ℝ) (i : ℕ) : ℝ := val b (digs b i 1)

omit hb in
lemma sOne_zero : sOne b 0 = 0 := rfl

lemma sOne_eq (i : ℕ) : sOne b i = 1 - (b⁻¹) ^ i * (greedy b)^[i] 1 := val_digs hb i zero_le_one

lemma sOne_succ (i : ℕ) :
    sOne b (i + 1) = sOne b i + ⌊b * (greedy b)^[i] 1⌋₊ * (b⁻¹) ^ (i + 1) := by
  have hb0 : 0 < b := by linarith
  have h := nfloor_add_greedy hb0.le (iterate_greedy_mem b one_mem i).1
  have h2 : (⌊b * (greedy b)^[i] 1⌋₊ : ℝ)
      = b * (greedy b)^[i] 1 - greedy b ((greedy b)^[i] 1) := by linarith
  rw [sOne_eq hb, sOne_eq hb, h2, Function.iterate_succ_apply', pow_succ]
  field_simp; ring

lemma monotone_sOne : Monotone (sOne b) := monotone_nat_of_le_succ fun i => by
  have hb0 : 0 < b := by linarith
  rw [sOne_succ hb]
  have : 0 ≤ (⌊b * (greedy b)^[i] 1⌋₊ : ℝ) * (b⁻¹) ^ (i + 1) := by positivity
  linarith

lemma one_sub_sOne_le (i : ℕ) : 1 - sOne b i ≤ (b⁻¹) ^ i := by
  have hb0 : 0 < b := by linarith
  rw [sOne_eq hb, sub_sub_cancel]
  exact mul_le_of_le_one_right (by positivity) (iterate_greedy_mem b one_mem i).2

lemma sOne_le (i : ℕ) : sOne b i ≤ 1 := val_digs_le hb i one_mem

lemma tendsto_sOne : Tendsto (sOne b) atTop (𝓝 1) := by
  have h := pow_inv_tendsto hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun i => 1 - (b⁻¹) ^ i) (h := fun _ => 1)
    ?_ tendsto_const_nhds (fun i => ?_) (sOne_le hb)
  · simpa using h.const_sub 1
  · have := one_sub_sOne_le hb i; simp only; linarith

lemma iUnion_Ico_sOne : ⋃ i, Ico (sOne b i) (sOne b (i + 1)) = Ico 0 1 := by
  classical
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, h1, h2⟩
    have := monotone_sOne hb (Nat.zero_le i)
    rw [sOne_zero] at this
    exact ⟨this.trans h1, h2.trans_le (sOne_le hb _)⟩
  · rintro ⟨h0, h1⟩
    have hex : ∃ i, x < sOne b i := ((tendsto_sOne hb).eventually (lt_mem_nhds h1)).exists
    have h2 := Nat.find_spec hex
    have h3 : Nat.find hex ≠ 0 := fun h => by
      rw [h, sOne_zero] at h2; linarith
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h3
    refine ⟨i, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
    rw [hi] at h2; exact h2

omit hb in
/-- An interval cut into `n` pieces of equal length. -/
lemma restrict_Ico_sum {δ : ℝ} (hδ : 0 ≤ δ) (c : ℝ) (n : ℕ) :
    volume.restrict (Ico c (c + n * δ))
      = ∑ a : Fin n, volume.restrict (Ico (c + a * δ) (c + a * δ + δ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← ih]
    have h : Ico c (c + ((n + 1 : ℕ) : ℝ) * δ)
        = Ico c (c + n * δ) ∪ Ico (c + n * δ) (c + n * δ + δ) := by
      have : 0 ≤ (n : ℝ) * δ := by positivity
      rw [Ico_union_Ico_eq_Ico (by linarith) (by linarith)]
      push_cast; congr 1; ring
    rw [h, Measure.restrict_union _ measurableSet_Ico]
    exact Set.disjoint_left.2 fun x h1 h2 => not_lt.2 h2.1 h1.2

/-- The digits of `1`. -/
noncomputable def dOne (b : ℝ) (i : ℕ) : ℕ := ⌊b * (greedy b)^[i] 1⌋₊

/-- The partition by first returns. -/
theorem blocks_base : Blocks b (Σ i : ℕ, Fin (dOne b i)) (fun j => j.1 + 1)
    (fun j => sOne b j.1 + (j.2 : ℕ) * (b⁻¹) ^ (j.1 + 1)) := by
  have hb0 : 0 < b := by linarith
  refine ⟨fun j => Nat.le_add_left _ _, fun j =>
    (mem_full_iff hb).1 (full_piece hb j.1 one_mem j.2 j.2.2), ?_⟩
  have h1 : uI = Measure.sum fun i => volume.restrict (Ico (sOne b i) (sOne b (i + 1))) := by
    rw [uI, ← iUnion_Ico_sOne hb]
    exact Measure.restrict_iUnion (monotone_sOne hb).pairwise_disjoint_on_Ico_succ
      fun i => measurableSet_Ico
  conv_lhs => rw [h1]
  have h2 : ∀ i, volume.restrict (Ico (sOne b i) (sOne b (i + 1)))
      = Measure.sum fun a : Fin (dOne b i) => ENNReal.ofReal ((b⁻¹) ^ (i + 1)) •
        uI.map (br b (i + 1) (sOne b i + (a : ℕ) * (b⁻¹) ^ (i + 1))) := by
    intro i
    rw [sOne_succ hb, restrict_Ico_sum (by positivity), Measure.sum_fintype]
    exact Finset.sum_congr rfl fun a _ => restrict_Ico_eq (by positivity) _
  simp only [h2]
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, ENNReal.tsum_sigma']
  exact tsum_congr fun i => Measure.sum_apply _ hs

end base

/-- Products of partitions into full cylinders. -/
theorem Blocks.prod {b : ℝ} (hb : 1 < b) {J J' : Type} [Countable J] [Countable J'] {len : J → ℕ}
    {u : J → ℝ} {len' : J' → ℕ} {u' : J' → ℝ} (h : Blocks b J len u) (h' : Blocks b J' len' u') :
    Blocks b (J × J') (fun j => len j.1 + len' j.2)
      (fun j => br b (len j.1) (u j.1) (u' j.2)) := by
  have hb0 : 0 < b := by linarith
  have hcomp : ∀ (j : J) (j' : J') z, br b (len j + len' j') (br b (len j) (u j) (u' j')) z
      = br b (len j) (u j) (br b (len' j') (u' j') z) := by
    intro j j' z; unfold br; rw [pow_add]; ring
  refine ⟨fun j => (h.pos j.1).trans (Nat.le_add_right _ _), fun j => ?_, ?_⟩
  · have h1 := h.full j.1
    have h2 := h'.full j.2
    have hu : u' j.2 ∈ Ico (0 : ℝ) 1 := ⟨h2.nonneg, h2.lt_one hb⟩
    refine ⟨(br_mem hb h1 hu).1, ?_, fun i hi z hz => ?_, ?_⟩
    · have h3 := h2.right_le
      have h4 := h1.right_le
      have h5 : (b⁻¹) ^ len j.1 * (u' j.2 + (b⁻¹) ^ len' j.2) ≤ (b⁻¹) ^ len j.1 * 1 := by gcongr
      unfold br; rw [pow_add]; linarith
    · have h6 := hcomp j.1 j.2 z
      have h7 := br_mem hb h2 hz
      unfold br at h6 h7 ⊢
      rw [h6]
      rcases le_total i (len j.1) with hi' | hi'
      · rw [h1.affine i hi' _ h7, h1.affine i hi' _ hu,
          show len j.1 + len' j.2 - i = len j.1 - i + len' j.2 by omega, pow_add]
        ring
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi'
        have h8 := iterate_br h1 h7
        have h9 := iterate_br h1 hu
        unfold br at h8 h9
        rw [add_comm (len j.1) k, Function.iterate_add_apply, Function.iterate_add_apply, h8, h9,
          h2.affine k (by omega) z hz]
        congr 3; omega
    · rw [add_comm (len j.1), Function.iterate_add_apply, iterate_br h1 hu, h2.last]
  · have hs := h.split
    ext s hs'
    conv_lhs => rw [hs, Measure.sum_apply _ hs']
    rw [Measure.sum_apply _ hs', ENNReal.tsum_prod']
    refine tsum_congr fun j => ?_
    have hm := measurable_br b (len j) (u j)
    rw [Measure.smul_apply, Measure.map_apply hm hs']
    conv_lhs => rw [h'.split, Measure.sum_apply _ (hm hs')]
    rw [smul_eq_mul, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun j' => ?_
    have hm' := measurable_br b (len' j') (u' j')
    rw [Measure.smul_apply, Measure.smul_apply, Measure.map_apply hm' (hm hs'),
      Measure.map_apply (measurable_br _ _ _) hs', smul_eq_mul, smul_eq_mul, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← pow_add]
    congr 2
    ext z; simp only [mem_preimage, hcomp]

end BugeaudCantorSelfNormal
