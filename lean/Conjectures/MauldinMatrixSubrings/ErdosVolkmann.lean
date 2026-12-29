import Conjectures.MauldinMatrixSubrings.ContentDim
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Borel subgroups of the line of every dimension

The Erdős–Volkmann theorem: for every `s ∈ [0,1]` there is a Borel additive subgroup of the line of
Hausdorff dimension `s`. For `0 < s < 1` the group consists of the numbers `x` with
`dist (2^(a j) x, ℤ) ≤ C 2^(a j - β (j+1))` for all `j`, for some `C`, where `β` grows
superexponentially and `a j` is about `s β (j+1)`. The upper bound uses the obvious covers. For the
lower bound, `[0,1]` is contained in the sum of the group and a set covered by about `2^((1-s)ℓ)`
intervals of length `2^(-ℓ)` at every scale.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

/-- Scales for the construction. -/
structure Scales (s : ℝ) where
  β : ℕ → ℕ
  a : ℕ → ℕ
  step : ∀ j, β j + 1 ≤ a j
  le : ∀ j, a j ≤ β (j + 1)
  lower : ∀ j, s * β (j + 1) ≤ a j
  upper : ∀ j, (a j : ℝ) ≤ s * β (j + 1) + 1
  sparse : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧ ∀ j, (β j : ℝ) ≤ ε * a j + c
  id_le : ∀ j, j ≤ β j

theorem exists_scales {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : Nonempty (Scales s) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / s)
  have hN' : 2 < s * N := by rwa [div_lt_iff₀ hs, mul_comm] at hN
  set β : ℕ → ℕ := fun j => (j + N).factorial with hβ
  have hsucc : ∀ j, (β (j + 1) : ℝ) = (j + 1 + N) * β j := by
    intro j; simp only [hβ]
    rw [show j + 1 + N = (j + N) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have hpos : ∀ j, (1 : ℝ) ≤ β j := fun j => by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos (j + N))
  refine ⟨⟨β, fun j => ⌈s * β (j + 1)⌉₊, fun j => ?_, fun j => ?_, fun j => Nat.le_ceil _,
    fun j => (Nat.ceil_lt_add_one (by positivity)).le, fun ε hε => ?_, fun j => ?_⟩⟩
  · have h1 : ((β j + 1 : ℕ) : ℝ) ≤ s * β (j + 1) := by
      push_cast; rw [hsucc]
      have : (0 : ℝ) ≤ s * (j + 1) * β j := by positivity
      nlinarith [hpos j]
    exact_mod_cast h1.trans (Nat.le_ceil _)
  · exact Nat.ceil_le.2 (mul_le_of_le_one_left (by positivity) hs1.le)
  · obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ε * s))
    have hM' : 1 < ε * (s * M) := by
      rwa [div_lt_iff₀ (by positivity), mul_comm, mul_assoc] at hM
    refine ⟨∑ i ∈ Finset.range M, (β i : ℝ), Finset.sum_nonneg fun _ _ => by positivity,
      fun j => ?_⟩
    rcases lt_or_ge j M with h | h
    · have h1 := Finset.single_le_sum (f := fun i => (β i : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_range.2 h)
      have : (0 : ℝ) ≤ ε * (⌈s * β (j + 1)⌉₊ : ℝ) := by positivity
      linarith
    · have h2 : (β j : ℝ) ≤ ε * (s * β (j + 1)) := by
        have h3 : (M : ℝ) ≤ j := by exact_mod_cast h
        calc (β j : ℝ) = 1 * β j := (one_mul _).symm
          _ ≤ (ε * (s * M)) * β j := by gcongr
          _ ≤ (ε * (s * (j + 1 + N))) * β j := by gcongr; linarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
          _ = _ := by rw [hsucc]; ring
      have h4 : ε * (s * β (j + 1)) ≤ ε * (⌈s * β (j + 1)⌉₊ : ℝ) := by gcongr; exact Nat.le_ceil _
      have : (0 : ℝ) ≤ ∑ i ∈ Finset.range M, (β i : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      linarith
  · exact (Nat.le_add_right j N).trans (Nat.self_le_factorial _)

variable {s : ℝ} (S : Scales s)

/-- Numbers whose dyadic expansion nearly breaks off at each `a j` and resumes at `β (j+1)`. -/
def evSet (C : ℕ) : Set ℝ :=
  {x | ∀ j, ∃ p : ℤ, |x * 2 ^ S.a j - p| ≤ C * (2 ^ S.a j / 2 ^ S.β (j + 1))}

/-- The subgroup of the line. -/
def evGroup : AddSubgroup ℝ where
  carrier := ⋃ C, evSet S C
  zero_mem' := mem_iUnion.2 ⟨0, fun j => ⟨0, by simp⟩⟩
  add_mem' := by
    intro x y hx hy
    obtain ⟨C, hC⟩ := mem_iUnion.1 hx
    obtain ⟨C', hC'⟩ := mem_iUnion.1 hy
    refine mem_iUnion.2 ⟨C + C', fun j => ?_⟩
    obtain ⟨p, hp⟩ := hC j
    obtain ⟨q, hq⟩ := hC' j
    refine ⟨p + q, ?_⟩
    push_cast
    rw [show (x + y) * 2 ^ S.a j - (p + q) = (x * 2 ^ S.a j - p) + (y * 2 ^ S.a j - q) by ring,
      add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  neg_mem' := by
    intro x hx
    obtain ⟨C, hC⟩ := mem_iUnion.1 hx
    refine mem_iUnion.2 ⟨C, fun j => ?_⟩
    obtain ⟨p, hp⟩ := hC j
    refine ⟨-p, ?_⟩
    push_cast
    rwa [show -x * 2 ^ S.a j - -(p : ℝ) = -(x * 2 ^ S.a j - p) by ring, abs_neg]

theorem coe_evGroup : (evGroup S : Set ℝ) = ⋃ C, evSet S C := rfl

theorem measurableSet_evGroup : MeasurableSet (evGroup S : Set ℝ) := by
  rw [coe_evGroup]
  refine MeasurableSet.iUnion fun C => ?_
  have : evSet S C = ⋂ j, ⋃ p : ℤ, {x : ℝ | |x * 2 ^ S.a j - p| ≤
      C * (2 ^ S.a j / 2 ^ S.β (j + 1))} := by ext x; simp [evSet]
  rw [this]
  refine MeasurableSet.iInter fun j => MeasurableSet.iUnion fun p => ?_
  exact measurableSet_le (by fun_prop) measurable_const

theorem evSet_upper {e : ℝ} (he0 : 0 < e) (he : s < e) (C N : ℕ) :
    dimH (evSet S C ∩ Icc (-N : ℝ) N) ≤ ENNReal.ofReal e := by
  set b : ℕ → ℕ := fun j => S.β (j + 1) with hb
  have hbt : Tendsto (fun j => (b j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => (S.id_le (j + 1)))
      (tendsto_add_atTop_nat 1))
  set I : ℕ → Finset ℤ := fun j => Finset.Icc (-((N * 2 ^ S.a j + C : ℕ) : ℤ)) (N * 2 ^ S.a j + C : ℕ)
    with hI
  set K : ℝ := 2 * N + 2 * C + 1 with hK
  have hcard : ∀ j, ((I j).card : ℝ) ≤ K * 2 ^ S.a j := by
    intro j
    have h1 : (I j).card = 2 * (N * 2 ^ S.a j + C) + 1 := by
      rw [hI, Int.card_Icc]; omega
    rw [h1]; push_cast
    have : (1 : ℝ) ≤ 2 ^ S.a j := one_le_pow₀ one_le_two
    have h2 : (0 : ℝ) ≤ C := C.cast_nonneg
    rw [hK]; nlinarith
  have hdiam : ∀ j (p : ℤ), ediam (closedBall ((p : ℝ) / 2 ^ S.a j) (C / 2 ^ b j)) ≤
      ENNReal.ofReal (2 * C / 2 ^ b j) := by
    intro j p
    refine ediam_le fun x hx y hy => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ((dist_triangle_right x y ((p : ℝ) / 2 ^ S.a j)).trans ?_)
    rw [mem_closedBall] at hx hy
    calc _ ≤ (C : ℝ) / 2 ^ b j + C / 2 ^ b j := add_le_add hx hy
      _ = _ := by ring
  have hr : Tendsto (fun j => ENNReal.ofReal (2 * C / 2 ^ b j)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun j => (2 : ℝ) ^ b j) atTop atTop := by
      have := (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℝ) < 2)).comp
        (tendsto_natCast_atTop_iff.1 hbt)
      exact this
    simpa using h1.const_div_atTop (2 * (C : ℝ))
  have hcov : ∀ j, evSet S C ∩ Icc (-N : ℝ) N ⊆
      ⋃ p : I j, closedBall ((p.1 : ℝ) / 2 ^ S.a j) (C / 2 ^ b j) := by
    rintro j x ⟨hx, hxN⟩
    obtain ⟨p, hp⟩ := hx j
    have h2 : (0 : ℝ) < 2 ^ S.a j := by positivity
    have h3 : (2 : ℝ) ^ S.a j / 2 ^ S.β (j + 1) ≤ 1 :=
      div_le_one_of_le₀ (pow_le_pow_right₀ one_le_two (S.le j)) (by positivity)
    have h4 := abs_le.1 (hp.trans (mul_le_of_le_one_right C.cast_nonneg h3))
    refine mem_iUnion.2 ⟨⟨p, ?_⟩, ?_⟩
    · rw [hI, Finset.mem_Icc]
      have hu : x * 2 ^ S.a j ≤ N * 2 ^ S.a j := by gcongr; exact hxN.2
      have hl : -(N : ℝ) * 2 ^ S.a j ≤ x * 2 ^ S.a j := by gcongr; exact hxN.1
      constructor
      · have : (-((N * 2 ^ S.a j + C : ℕ) : ℤ) : ℝ) ≤ p := by push_cast; linarith [h4.2]
        exact_mod_cast this
      · have : (p : ℝ) ≤ ((N * 2 ^ S.a j + C : ℕ) : ℝ) := by push_cast; linarith [h4.1]
        exact_mod_cast this
    · rw [mem_closedBall, Real.dist_eq]
      have : x - p / 2 ^ S.a j = (x * 2 ^ S.a j - p) / 2 ^ S.a j := by field_simp
      rw [this, abs_div, abs_of_pos h2, div_le_iff₀ h2]
      refine hp.trans (le_of_eq ?_); simp only [hb]; ring
  have hsum : ∀ j, ∑ p : I j, ediam (closedBall ((p.1 : ℝ) / 2 ^ S.a j) (C / 2 ^ b j)) ^ e ≤
      ENNReal.ofReal (2 * K * (2 * C) ^ e * 2 ^ (-((e - s) * b j))) := by
    intro j
    calc _ ≤ ∑ _p : I j, ENNReal.ofReal ((2 * C / 2 ^ b j) ^ e) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) he0.le]
          exact ENNReal.rpow_le_rpow (hdiam j p) he0.le
      _ = ENNReal.ofReal ((I j).card * (2 * C / 2 ^ b j) ^ e) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : (2 : ℝ) ^ S.a j ≤ 2 * 2 ^ (s * b j) := by
            rw [← Real.rpow_natCast, ← Real.rpow_one_add' two_pos.le (by
              have := S.lower j; have h5 := (S.a j).cast_nonneg (α := ℝ)
              have h6 := S.step j
              have h7 : (1 : ℝ) ≤ S.a j := by exact_mod_cast (by omega : 1 ≤ S.a j)
              have := S.upper j; simp only [hb]; linarith)]
            exact Real.rpow_le_rpow_of_exponent_le one_le_two (by have := S.upper j; linarith)
          have h2 : (2 * (C : ℝ) / 2 ^ b j) ^ e = (2 * C) ^ e * 2 ^ (-(e * b j)) := by
            rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), two_rpow_neg_mul]
          have h3 : (2 : ℝ) ^ (-((e - s) * b j)) = 2 ^ (s * b j) * 2 ^ (-(e * b j)) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
          rw [h2, h3]
          calc _ ≤ (K * (2 * 2 ^ (s * b j))) * ((2 * C) ^ e * 2 ^ (-(e * b j))) := by
                gcongr; exact (hcard j).trans (by gcongr)
            _ = _ := by ring
  have hlim : Tendsto (fun j => ENNReal.ofReal (2 * K * (2 * C) ^ e * 2 ^ (-((e - s) * b j))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h1 : Tendsto (fun j => (2 : ℝ) ^ (-((e - s) * b j))) atTop (𝓝 0) :=
      (tendsto_rpow_atBot_of_base_gt_one _ one_lt_two).comp
        (tendsto_neg_atTop_atBot.comp (hbt.const_mul_atTop (by linarith)))
    simpa using h1.const_mul (2 * K * (2 * C) ^ e)
  have h0 : Measure.hausdorffMeasure e (evSet S C ∩ Icc (-N : ℝ) N) ≤ 0 :=
    (Measure.hausdorffMeasure_le_liminf_sum e _ _ hr
      (fun j (p : I j) => closedBall ((p.1 : ℝ) / 2 ^ S.a j) (C / 2 ^ b j))
      (Eventually.of_forall fun j p => hdiam j p) (Eventually.of_forall hcov)).trans
      ((liminf_le_liminf (Eventually.of_forall hsum)).trans hlim.liminf_eq.le)
  exact dimH_le_of_hausdorffMeasure_ne_top (d := e.toNNReal)
    (by rw [Real.coe_toNNReal e he0.le, nonpos_iff_eq_zero.1 h0]; simp)

theorem dimH_evGroup_le (hs : 0 < s) : dimH (evGroup S : Set ℝ) ≤ ENNReal.ofReal s := by
  have h1 : (evGroup S : Set ℝ) = ⋃ C : ℕ, ⋃ N : ℕ, evSet S C ∩ Icc (-N : ℝ) N := by
    rw [coe_evGroup]
    refine iUnion_congr fun C => ?_
    rw [← inter_iUnion, inter_eq_left.2]
    intro x _
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact mem_iUnion.2 ⟨N, abs_le.1 hN⟩
  rw [h1, dimH_iUnion]
  refine iSup_le fun C => ?_
  rw [dimH_iUnion]
  refine iSup_le fun N => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have := evSet_upper S (e := s + ε) (by positivity) (by simpa using hε) C N
  rwa [ENNReal.ofReal_add hs.le ε.coe_nonneg, ENNReal.ofReal_coe_nnreal] at this

/-! ### Lower bound -/

/-- The block of digits of `x` between positions `a j` and `β (j+1)`. -/
def blk (x : ℝ) (j : ℕ) : ℝ :=
  ⌊x * 2 ^ S.β (j + 1)⌋ / 2 ^ S.β (j + 1) - ⌊x * 2 ^ S.a j⌋ / 2 ^ S.a j

theorem floor_div_bounds (x : ℝ) (k : ℕ) :
    (⌊x * 2 ^ k⌋ : ℝ) / 2 ^ k ≤ x ∧ x < ⌊x * 2 ^ k⌋ / 2 ^ k + (2 ^ k)⁻¹ := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · rw [div_le_iff₀ hk]; exact Int.floor_le _
  · rw [← one_div, ← add_div, lt_div_iff₀ hk]; exact Int.lt_floor_add_one _

theorem floor_div_mono (x : ℝ) {k l : ℕ} (h : k ≤ l) :
    (⌊x * 2 ^ k⌋ : ℝ) / 2 ^ k ≤ ⌊x * 2 ^ l⌋ / 2 ^ l := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hl : (0 : ℝ) < 2 ^ l := by positivity
  rw [le_div_iff₀ hl]
  have : (⌊x * 2 ^ k⌋ * 2 ^ (l - k) : ℤ) ≤ ⌊x * 2 ^ l⌋ := by
    rw [Int.le_floor]; push_cast
    calc (⌊x * 2 ^ k⌋ : ℝ) * 2 ^ (l - k) ≤ (x * 2 ^ k) * 2 ^ (l - k) := by
          gcongr; exact Int.floor_le _
      _ = x * 2 ^ l := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' h]
  have h2 : ((⌊x * 2 ^ k⌋ * 2 ^ (l - k) : ℤ) : ℝ) ≤ (⌊x * 2 ^ l⌋ : ℝ) := by exact_mod_cast this
  refine le_trans (le_of_eq ?_) h2
  push_cast
  rw [← Nat.add_sub_cancel' h, pow_add, Nat.add_sub_cancel_left]; field_simp

theorem blk_nonneg (x : ℝ) (j : ℕ) : 0 ≤ blk S x j := sub_nonneg.2 (floor_div_mono x (S.le j))

theorem blk_le (x : ℝ) (j : ℕ) : blk S x j ≤ (2 ^ S.a j)⁻¹ := by
  have h1 := (floor_div_bounds x (S.β (j + 1))).1
  have h2 := (floor_div_bounds x (S.a j)).2
  rw [blk]; linarith

theorem a_add_le (j i : ℕ) : S.a j + i ≤ S.a (i + j) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := S.step (i + j + 1)
    have h2 := S.le (i + j)
    rw [show i + 1 + j = i + j + 1 by ring]; omega

theorem blk_le_geom (x : ℝ) (j i : ℕ) : blk S x (i + j) ≤ (2 ^ S.a j)⁻¹ * (1 / 2) ^ i := by
  refine (blk_le S x _).trans ?_
  rw [one_div, inv_pow, ← mul_inv, ← pow_add]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (a_add_le S j i))

theorem summable_blk (x : ℝ) : Summable (blk S x) :=
  Summable.of_nonneg_of_le (blk_nonneg S x) (fun i => blk_le_geom S x 0 i)
    ((summable_geometric_two).mul_left _)

theorem tail_blk (x : ℝ) (j : ℕ) :
    0 ≤ ∑' i, blk S x (i + j) ∧ ∑' i, blk S x (i + j) ≤ 2 * (2 ^ S.a j)⁻¹ := by
  refine ⟨tsum_nonneg fun i => blk_nonneg S x _, ?_⟩
  calc _ ≤ ∑' i : ℕ, (2 ^ S.a j : ℝ)⁻¹ * (1 / 2) ^ i :=
        ((summable_nat_add_iff j).2 (summable_blk S x)).tsum_le_tsum (fun i => blk_le_geom S x j i)
          ((summable_geometric_two).mul_left _)
    _ = _ := by rw [tsum_mul_left, tsum_geometric_two]; ring

/-- The part of `x` made of the blocks. -/
def blocks (x : ℝ) : ℝ := ∑' j, blk S x j

theorem dyadic_int {k l : ℕ} (h : k ≤ l) (p : ℤ) : ∃ q : ℤ, (p : ℝ) / 2 ^ k = q / 2 ^ l := by
  refine ⟨p * 2 ^ (l - k), ?_⟩
  push_cast
  conv_rhs => rw [← Nat.add_sub_cancel' h, pow_add, Nat.add_sub_cancel_left]
  field_simp

theorem partial_blk (x : ℝ) (j : ℕ) : ∃ q : ℤ, ∑ i ∈ Finset.range j, blk S x i = q / 2 ^ S.β j := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨q1, h1⟩ := dyadic_int ((Nat.le_succ _).trans ((S.step j).trans (S.le j))) q
    obtain ⟨q2, h2⟩ := dyadic_int (S.le j) ⌊x * 2 ^ S.a j⌋
    refine ⟨q1 + ⌊x * 2 ^ S.β (j + 1)⌋ - q2, ?_⟩
    rw [Finset.sum_range_succ, hq, h1, blk, h2]; push_cast; ring

theorem sub_blocks_mem (x : ℝ) : x - blocks S x ∈ evGroup S := by
  refine mem_iUnion.2 ⟨2, fun j => ?_⟩
  obtain ⟨q, hq⟩ := partial_blk S x j
  obtain ⟨q1, h1⟩ := dyadic_int ((Nat.le_succ _).trans (S.step j)) q
  refine ⟨⌊x * 2 ^ S.a j⌋ - q1, ?_⟩
  have h2 : blocks S x = ∑ i ∈ Finset.range j, blk S x i + blk S x j + ∑' i, blk S x (i + (j + 1)) := by
    rw [blocks, ← (summable_blk S x).sum_add_tsum_nat_add (j + 1), Finset.sum_range_succ]
  have h3 := tail_blk S x (j + 1)
  have h4 := floor_div_bounds x (S.β (j + 1))
  have h5 : (2 ^ S.a (j + 1) : ℝ)⁻¹ * 2 ≤ (2 ^ S.β (j + 1))⁻¹ := by
    have h6 := inv_anti₀ (by positivity) (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (S.step (j + 1)))
    rw [pow_succ, mul_inv] at h6
    linarith
  have hp : (0 : ℝ) < 2 ^ S.a j := by positivity
  set t := ∑' i, blk S x (i + (j + 1)) with ht
  have e : (x - blocks S x) * 2 ^ S.a j - ((⌊x * 2 ^ S.a j⌋ - q1 : ℤ) : ℝ) =
      ((x - ⌊x * 2 ^ S.β (j + 1)⌋ / 2 ^ S.β (j + 1)) - t) * 2 ^ S.a j := by
    rw [h2, hq, h1, blk]; push_cast; field_simp; ring
  rw [e, abs_mul, abs_of_pos hp]
  calc _ ≤ (2 * (2 ^ S.β (j + 1))⁻¹ : ℝ) * 2 ^ S.a j := by
        gcongr
        rw [abs_le]
        have : (0 : ℝ) < (2 ^ S.β (j + 1))⁻¹ := by positivity
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    _ = _ := by push_cast; ring

/-- At every scale the values of `blocks` on `[0,1]` are covered by few intervals. -/
theorem blocks_cover (hs1 : s < 1) {t : ℝ} (ht : 1 - s < t) : ∃ M : ℝ, 0 < M ∧
    ∀ ℓ : ℕ, ∃ T : Finset ℝ, (T.card : ℝ) ≤ M * 2 ^ (t * ℓ) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ∃ c ∈ T, |blocks S x - c| ≤ 3 * (2 ^ ℓ)⁻¹ := by
  obtain ⟨c, hc0, hc⟩ := S.sparse (t - (1 - s)) (by linarith)
  refine ⟨12 * 2 ^ c, by positivity, fun ℓ => ?_⟩
  have ht0 : 0 < t := by linarith
  have hone : (1 : ℝ) ≤ 2 ^ (t * ℓ) := Real.one_le_rpow one_le_two (by positivity)
  have hcone : (1 : ℝ) ≤ 2 ^ c := Real.one_le_rpow one_le_two hc0
  rcases le_or_gt ℓ (S.a 0) with h0 | h0
  · refine ⟨{0}, by simp only [Finset.card_singleton, Nat.cast_one]; nlinarith, fun x _ =>
      ⟨0, by simp, ?_⟩⟩
    have h1 := tail_blk S x 0
    simp only [add_zero] at h1
    rw [sub_zero, blocks, abs_of_nonneg h1.1]
    have := inv_anti₀ (by positivity) (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) h0)
    have h2 : (0 : ℝ) < (2 ^ ℓ)⁻¹ := by positivity
    linarith [h1.2]
  -- `j` is the last index with `a j < ℓ`
  obtain ⟨j, hj, hj'⟩ : ∃ j, S.a j < ℓ ∧ ℓ ≤ S.a (j + 1) := by
    have hex : ∃ j, ℓ ≤ S.a (j + 1) := by
      refine ⟨ℓ, ?_⟩
      have := a_add_le S 0 (ℓ + 1); simp at this; omega
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases h : Nat.find hex with _ | i
    · exact h0
    · have := Nat.find_min hex (m := i) (by omega); omega
  set b := min ℓ (S.β (j + 1)) with hb
  have hab : S.a j ≤ b := le_min hj.le (S.le j)
  classical
  set T : Finset ℝ := (Finset.range (3 * 2 ^ S.β j) ×ˢ Finset.range (2 * 2 ^ (b - S.a j))).image
    fun p => (p.1 : ℝ) / 2 ^ S.β j + p.2 / 2 ^ b with hT
  refine ⟨T, ?_, fun x hx => ?_⟩
  · have h1 : T.card ≤ (3 * 2 ^ S.β j) * (2 * 2 ^ (b - S.a j)) :=
      Finset.card_image_le.trans (by simp)
    have h2 : (T.card : ℝ) ≤ 6 * 2 ^ ((S.β j : ℝ) + ((b : ℝ) - S.a j)) := by
      rw [Real.rpow_add two_pos, Real.rpow_natCast, ← Nat.cast_sub hab, Real.rpow_natCast]
      calc (T.card : ℝ) ≤ (((3 * 2 ^ S.β j) * (2 * 2 ^ (b - S.a j)) : ℕ) : ℝ) := by exact_mod_cast h1
        _ = _ := by push_cast; ring
    have h3 : (S.β j : ℝ) + ((b : ℝ) - S.a j) ≤ c + t * ℓ := by
      have e1 := hc j
      have e2 : (S.a j : ℝ) ≤ ℓ := by exact_mod_cast hj.le
      have e3 : (b : ℝ) ≤ ℓ := by exact_mod_cast min_le_left _ _
      have e4 : (b : ℝ) ≤ S.β (j + 1) := by exact_mod_cast min_le_right _ _
      have e5 := S.lower j
      have e6 : s * b ≤ S.a j := by
        rcases le_or_gt 0 s with hs | hs
        · exact (mul_le_mul_of_nonneg_left e4 hs).trans e5
        · exact (mul_nonpos_of_nonpos_of_nonneg hs.le b.cast_nonneg).trans (S.a j).cast_nonneg
      have e7 : (1 - s) * b ≤ (1 - s) * ℓ := mul_le_mul_of_nonneg_left e3 (by linarith)
      have e8 : (t - (1 - s)) * S.a j ≤ (t - (1 - s)) * ℓ :=
        mul_le_mul_of_nonneg_left e2 (by linarith)
      nlinarith
    calc (T.card : ℝ) ≤ 6 * 2 ^ (c + t * ℓ) := h2.trans (by
          gcongr; exact one_le_two)
      _ ≤ _ := by
          rw [Real.rpow_add two_pos]
          nlinarith [mul_pos (lt_of_lt_of_le one_pos hcone) (lt_of_lt_of_le one_pos hone)]
  · obtain ⟨q, hq⟩ := partial_blk S x j
    -- the first part
    have hsumle : ∑ i ∈ Finset.range j, blk S x i ≤ 2 := by
      have h1 := (summable_blk S x).sum_le_tsum (Finset.range j) fun i _ => blk_nonneg S x i
      have h2 := (tail_blk S x 0).2
      simp only [add_zero] at h2
      have h3 : (2 ^ S.a 0 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      linarith
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range j, blk S x i := Finset.sum_nonneg fun i _ => blk_nonneg S x i
    have hβ : (0 : ℝ) < 2 ^ S.β j := by positivity
    have hq0 : 0 ≤ q := by
      rw [hq] at hsum0
      have := mul_nonneg hsum0 hβ.le
      rw [div_mul_cancel₀ _ hβ.ne'] at this
      exact_mod_cast this
    have hq1 : q.toNat < 3 * 2 ^ S.β j := by
      rw [hq, div_le_iff₀ hβ] at hsumle
      have h4 : (q : ℝ) < 3 * 2 ^ S.β j := by linarith
      have h5 : q < 3 * 2 ^ S.β j := by exact_mod_cast h4
      zify; rw [Int.toNat_of_nonneg hq0]; exact h5
    -- the truncated current block
    have hb2 : (0 : ℝ) < 2 ^ b := by positivity
    set u := ⌊blk S x j * 2 ^ b⌋ with hu
    have hu0 : 0 ≤ u := Int.floor_nonneg.2 (mul_nonneg (blk_nonneg S x j) hb2.le)
    have hu1 : u.toNat < 2 * 2 ^ (b - S.a j) := by
      have h4 : (u : ℝ) ≤ 2 ^ (b - S.a j) := by
        refine (Int.floor_le _).trans ((mul_le_mul_of_nonneg_right (blk_le S x j) hb2.le).trans ?_)
        rw [← Nat.add_sub_cancel' hab, pow_add, Nat.add_sub_cancel_left]
        refine le_of_eq ?_; field_simp
      have h5 : u ≤ 2 ^ (b - S.a j) := by exact_mod_cast h4
      have h6 : (0 : ℤ) < 2 ^ (b - S.a j) := by positivity
      zify; rw [Int.toNat_of_nonneg hu0]; linarith
    refine ⟨q / 2 ^ S.β j + u / 2 ^ b, ?_, ?_⟩
    · rw [hT, Finset.mem_image]
      refine ⟨(q.toNat, u.toNat), Finset.mem_product.2 ⟨Finset.mem_range.2 hq1,
        Finset.mem_range.2 hu1⟩, ?_⟩
      have h7 : ((q.toNat : ℕ) : ℝ) = q := by exact_mod_cast Int.toNat_of_nonneg hq0
      have h8 : ((u.toNat : ℕ) : ℝ) = u := by exact_mod_cast Int.toNat_of_nonneg hu0
      simp only [h7, h8]
    · have h2 : blocks S x = ∑ i ∈ Finset.range j, blk S x i + blk S x j +
          ∑' i, blk S x (i + (j + 1)) := by
        rw [blocks, ← (summable_blk S x).sum_add_tsum_nat_add (j + 1), Finset.sum_range_succ]
      have h3 := tail_blk S x (j + 1)
      have h4 := inv_anti₀ (by positivity) (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hj')
      have h5 : 0 ≤ blk S x j - u / 2 ^ b ∧ blk S x j - u / 2 ^ b ≤ (2 ^ ℓ)⁻¹ := by
        rcases le_total ℓ (S.β (j + 1)) with h | h
        · have hbe : b = ℓ := min_eq_left h
          have := floor_div_bounds (blk S x j) b
          rw [← hu] at this
          constructor
          · linarith [this.1]
          · rw [← hbe]; linarith [this.2]
        · have hbe : b = S.β (j + 1) := min_eq_right h
          have : blk S x j = u / 2 ^ b := by
            obtain ⟨q2, h2⟩ := dyadic_int (S.le j) ⌊x * 2 ^ S.a j⌋
            have e1 : blk S x j * 2 ^ b = ((⌊x * 2 ^ S.β (j + 1)⌋ - q2 : ℤ) : ℝ) := by
              rw [blk, h2, hbe]; push_cast; field_simp
            rw [hu, e1, Int.floor_intCast, ← e1]; field_simp
          rw [← this]; constructor
          · simp
          · simp
      rw [h2, hq, abs_le]
      constructor <;> linarith [h3.1, h3.2, h5.1, h5.2]

theorem le_dimH_evGroup (hs : 0 < s) (hs1 : s < 1) : ENNReal.ofReal s ≤ dimH (evGroup S : Set ℝ) := by
  by_contra hcon
  push Not at hcon
  set L := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm with hL
  set G : Set (Fin 1 → ℝ) := L '' (evGroup S : Set ℝ) with hG
  have hGd : dimH G = dimH (evGroup S : Set ℝ) := L.dimH_image _
  obtain ⟨e, he1, he2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hcon
  have he0 : 0 < e := by exact_mod_cast zero_le.trans_lt he1
  have hes : (e : ℝ) < s := by
    rwa [ENNReal.ofReal, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, Real.coe_toNNReal s hs.le] at he2
  have hcz : content e G = 0 := content_eq_zero_of_dimH_lt (by exact_mod_cast he0)
    (by rwa [hGd, ENNReal.ofReal_coe_nnreal])
  obtain ⟨M, hM0, hM⟩ := blocks_cover S hs1 (t := 1 - e) (by linarith)
  choose T hTc hT using hM
  have hδ : (0 : ℝ≥0∞) < (ENNReal.ofReal (8 * M))⁻¹ := ENNReal.inv_pos.2 ENNReal.ofReal_ne_top
  obtain ⟨C, hC, hW⟩ := exists_cover (hcz.trans_lt hδ)
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ q ∈ C, ⋃ c ∈ T q.1,
      closedBall ((q.2 0 : ℝ) / 2 ^ q.1 + c) (4 * (2 ^ q.1)⁻¹) := by
    intro x hx
    have hg : L (x - blocks S x) ∈ G := mem_image_of_mem _ (sub_blocks_mem S x)
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 (hC hg)
    obtain ⟨c, hc, hxc⟩ := hT q.1 x hx
    refine mem_iUnion₂.2 ⟨q, hq, mem_iUnion₂.2 ⟨c, hc, ?_⟩⟩
    have h1 : ⌊(x - blocks S x) * 2 ^ q.1⌋ = q.2 0 := congrFun hxq 0
    have h2 := floor_div_bounds (x - blocks S x) q.1
    rw [h1] at h2
    rw [mem_closedBall, Real.dist_eq, abs_le]
    have h3 := abs_le.1 hxc
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h1 : (1 : ℝ≥0∞) < 1 := by
    calc (1 : ℝ≥0∞) = volume (Icc (0 : ℝ) 1) := by simp
      _ ≤ ∑' q : C, volume (⋃ c ∈ T q.1.1,
          closedBall ((q.1.2 0 : ℝ) / 2 ^ q.1.1 + c) (4 * (2 ^ q.1.1)⁻¹)) :=
          (measure_mono hcov).trans (measure_biUnion_le _ C.to_countable _)
      _ ≤ ∑' q : C, ENNReal.ofReal (8 * M) * wt e q.1.1 := by
          refine ENNReal.tsum_le_tsum fun q => (measure_biUnion_finset_le _ _).trans ?_
          simp_rw [Real.volume_closedBall]
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity), wt, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h2 : (2 : ℝ) ^ (-((e : ℝ) * q.1.1)) = 2 ^ ((1 - (e : ℝ)) * q.1.1) * (2 ^ q.1.1)⁻¹ := by
            rw [← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]
            congr 1; ring
          rw [h2]
          calc _ ≤ (M * 2 ^ ((1 - (e : ℝ)) * q.1.1)) * (2 * (4 * (2 ^ q.1.1)⁻¹)) := by
                gcongr; exact hTc _
            _ = _ := by ring
      _ = ENNReal.ofReal (8 * M) * W e C := by rw [ENNReal.tsum_mul_left, W_eq_tsum]
      _ < ENNReal.ofReal (8 * M) * (ENNReal.ofReal (8 * M))⁻¹ := by
          refine (ENNReal.mul_lt_mul_iff_right ?_ ENNReal.ofReal_ne_top).2 hW
          rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
      _ ≤ 1 := ENNReal.mul_inv_le_one _
  exact lt_irrefl _ h1

/-- **Erdős–Volkmann.** Borel additive subgroups of the line have every dimension in `[0,1]`. -/
theorem erdos_volkmann {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ G : AddSubgroup ℝ, MeasurableSet (G : Set ℝ) ∧ dimH (G : Set ℝ) = ENNReal.ofReal s := by
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨⊥, by simp, by simp⟩
  rcases hs1.eq_or_lt with rfl | hs1
  · exact ⟨⊤, by simp, by simp [Real.dimH_univ]⟩
  obtain ⟨S⟩ := exists_scales hs hs1
  exact ⟨evGroup S, measurableSet_evGroup S, le_antisymm (dimH_evGroup_le S hs)
    (le_dimH_evGroup S hs hs1)⟩

end

end MauldinMatrixSubrings
