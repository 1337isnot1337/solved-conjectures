import Conjectures.BugeaudDigitFrequencies.Tree
import Conjectures.BugeaudDigitFrequencies.Counting
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The lower bound, with bounded count errors and an explicit constant

Blocks of length `k` receive prescribed counts. A child interval is deleted when it comes close to
a fraction whose denominator belongs to the range tested at its parent. At most four children of
each parent are deleted.
-/

namespace BugeaudDigitFrequencies

open Filter Topology Finset

/-- With `B = b ^ k`, the child `c` of generation `i + 1` comes within `1 / (4 B² q²)` of a fraction
`a / q` whose denominator is tested at generation `i`, that is `B ^ i ≤ B q²` and `q² < B ^ i`. -/
def Forbidden (B i c : ℕ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ q ^ 2 < B ^ i ∧ B ^ i ≤ q ^ 2 * B ∧ ∃ a : ℤ, ∃ y : ℝ, (c : ℝ) ≤ y ∧ y ≤ c + 1 ∧
    |y / (B : ℝ) ^ (i + 1) - a / q| < 1 / (4 * (B : ℝ) ^ 2) / (q : ℝ) ^ 2

theorem card_forbidden_le {B i N : ℕ} (hB : 1 ≤ B) (T : Finset ℕ)
    (hT : ∀ c ∈ T, N * B ≤ c ∧ c + 1 ≤ N * B + B ∧ Forbidden B i c) : #T ≤ 4 := by
  classical
  have hBR : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hB0 : (0 : ℝ) < B := by linarith
  have key : ∀ c ∈ T, ∃ q : ℕ, ∃ a : ℤ, 1 ≤ q ∧ q ^ 2 < B ^ i ∧
      (c : ℝ) - 1 / 4 < a * (B : ℝ) ^ (i + 1) / q ∧ a * (B : ℝ) ^ (i + 1) / q < c + 5 / 4 := by
    intro c hc
    obtain ⟨-, -, q, hq, h1, h2, a, y, hy1, hy2, h3⟩ := hT c hc
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    refine ⟨q, a, hq, h1, ?_⟩
    have hp : (0 : ℝ) < (B : ℝ) ^ (i + 1) := by positivity
    have h2' : (B : ℝ) ^ i ≤ (q : ℝ) ^ 2 * B := by exact_mod_cast h2
    have h4 : |y - a * (B : ℝ) ^ (i + 1) / q| < 1 / 4 := by
      have e : y - a * (B : ℝ) ^ (i + 1) / q =
          (y / (B : ℝ) ^ (i + 1) - a / q) * (B : ℝ) ^ (i + 1) := by field_simp
      rw [e, abs_mul, abs_of_pos hp]
      calc _ < 1 / (4 * (B : ℝ) ^ 2) / (q : ℝ) ^ 2 * (B : ℝ) ^ (i + 1) :=
            mul_lt_mul_of_pos_right h3 hp
        _ = (B : ℝ) ^ i / ((q : ℝ) ^ 2 * B) * (1 / 4) := by field_simp; ring
        _ ≤ 1 * (1 / 4) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            rw [div_le_one (by positivity)]; exact h2'
        _ = _ := one_mul _
    rw [abs_lt] at h4
    constructor <;> linarith
  choose! q a hq hqi hz1 hz2 using key
  refine card_near_centres hBR (L := N * B) T
    (fun c hc => ⟨by exact_mod_cast (hT c hc).1, by exact_mod_cast (hT c hc).2.1⟩)
    (fun c => a c * (B : ℝ) ^ (i + 1) / q c) (fun c hc => ⟨hz1 c hc, hz2 c hc⟩) ?_
  intro t ht u hu
  have q1 : (0 : ℝ) < q t := by exact_mod_cast hq t ht
  have q2 : (0 : ℝ) < q u := by exact_mod_cast hq u hu
  have e : a t * (B : ℝ) ^ (i + 1) / q t - a u * (B : ℝ) ^ (i + 1) / q u =
      ((a t * q u - a u * q t : ℤ) : ℝ) * ((B : ℝ) ^ (i + 1) / (q t * q u)) := by
    push_cast; field_simp
  by_cases h0 : a t * q u - a u * q t = 0
  · left; rw [← sub_eq_zero, e, h0]; simp
  · right
    have hqq : q t * q u < B ^ i := by
      have h1 := hqi t ht
      have h2 := hqi u hu
      nlinarith [sq_nonneg ((q t : ℤ) - q u), two_mul_le_add_sq (q t) (q u)]
    have hqq' : (q t : ℝ) * q u < (B : ℝ) ^ i := by exact_mod_cast hqq
    have h1 : (1 : ℝ) ≤ |((a t * q u - a u * q t : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs h0
    rw [e, abs_mul, abs_of_pos (by positivity : 0 < (B : ℝ) ^ (i + 1) / (q t * q u))]
    have h2 : (B : ℝ) < (B : ℝ) ^ (i + 1) / (q t * q u) := by
      rw [lt_div_iff₀ (by positivity), pow_succ, mul_comm]
      exact mul_lt_mul_of_pos_right hqq' hB0
    exact h2.trans_le (le_mul_of_one_le_left (by positivity) h1)

/-- A point whose prefixes are never forbidden is badly approximable. -/
theorem bad_of_not_forbidden {B : ℕ} (hB : 2 ≤ B) {x : ℝ} (c : ℕ → ℕ)
    (hc : ∀ i, (c i : ℝ) ≤ x * (B : ℝ) ^ (i + 1) ∧ x * (B : ℝ) ^ (i + 1) ≤ c i + 1)
    (h : ∀ i, ¬ Forbidden B i (c i)) : Bad (1 / (4 * (B : ℝ) ^ 2)) x := by
  classical
  intro q hq a
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hex : ∃ i, q ^ 2 < B ^ i := ⟨q ^ 2, Nat.lt_pow_self (by omega)⟩
  obtain ⟨i, hi⟩ : ∃ i, Nat.find hex = i + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h0 => ?_
    have := Nat.find_spec hex
    rw [h0, pow_zero] at this
    have : 1 ≤ q ^ 2 := Nat.one_le_pow _ _ hq
    omega
  have h1 : q ^ 2 < B ^ (i + 1) := hi ▸ Nat.find_spec hex
  have h2 : B ^ i ≤ q ^ 2 := by simpa using Nat.find_min hex (m := i) (by omega)
  by_contra hcon
  push Not at hcon
  refine h (i + 1) ⟨q, hq, h1, by rw [pow_succ]; exact Nat.mul_le_mul_right _ h2, a, _,
    (hc _).1, (hc _).2, ?_⟩
  have hp : (B : ℝ) ^ (i + 1 + 1) ≠ 0 := by positivity
  rw [mul_div_assoc, div_self hp, mul_one, lt_div_iff₀ (by positivity)]
  refine lt_of_eq_of_lt ?_ hcon
  have e : (q : ℝ) * x - a = q * (x - a / q) := by field_simp
  rw [e, abs_mul, abs_of_pos hq0]
  ring

/-- Counts of a digit in a prefix of a digit string. -/
def cnt {b : ℕ} (f : ℕ → Fin b) (v : Fin b) (n : ℕ) : ℕ := #{j ∈ range n | f j = v}

theorem cnt_add {b : ℕ} (f : ℕ → Fin b) (v : Fin b) (m n : ℕ) :
    cnt f v (m + n) = cnt f v m + #{r ∈ range n | f (m + r) = v} := by
  simp only [cnt, card_filter]
  exact sum_range_add _ _ _

theorem sum_cnt {b : ℕ} (f : ℕ → Fin b) (n : ℕ) : ∑ v, cnt f v n = n := by
  have := card_eq_sum_card_fiberwise (f := f) (s := range n) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
  rw [card_range] at this
  exact this.symm

/-- The counts prescribed in the block of index `j`, with the digit `d` absorbing the rounding. -/
noncomputable def blockCount {b : ℕ} (p : Fin b → ℝ) (d : Fin b) (k j : ℕ) (v : Fin b) : ℕ :=
  if v = d then k - ∑ u ∈ univ.erase d, (⌊((j + 1) * k : ℕ) * p u⌋₊ - ⌊((j * k : ℕ) : ℝ) * p u⌋₊)
  else ⌊((j + 1) * k : ℕ) * p v⌋₊ - ⌊((j * k : ℕ) : ℝ) * p v⌋₊

section BlockCount

variable {b : ℕ} {p : Fin b → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (d : Fin b)

include hp in
theorem floor_mono (k j : ℕ) (u : Fin b) :
    ⌊((j * k : ℕ) : ℝ) * p u⌋₊ ≤ ⌊(((j + 1) * k : ℕ) : ℝ) * p u⌋₊ :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.mul_le_mul_right k (Nat.le_succ j)) (hp u))

include hp in
theorem floor_diff (k j : ℕ) (u : Fin b) :
    |((⌊((j + 1) * k : ℕ) * p u⌋₊ - ⌊((j * k : ℕ) : ℝ) * p u⌋₊ : ℕ) : ℝ) - k * p u| ≤ 1 := by
  rw [Nat.cast_sub (floor_mono hp k j u)]
  have a1 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg ((j + 1) * k)) (hp u))
  have a2 := Nat.lt_floor_add_one (((j + 1) * k : ℕ) * p u)
  have a3 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (j * k)) (hp u))
  have a4 := Nat.lt_floor_add_one (((j * k : ℕ) : ℝ) * p u)
  have e : (((j + 1) * k : ℕ) : ℝ) * p u = ((j * k : ℕ) : ℝ) * p u + k * p u := by push_cast; ring
  rw [e] at a1 a2 ⊢
  rw [abs_le]
  constructor <;> linarith

include hs in
theorem sum_erase_p : ∑ u ∈ univ.erase d, p u = 1 - p d := by
  rw [← hs, ← add_sum_erase _ _ (mem_univ d)]; ring

theorem card_erase_cast : (#(univ.erase d) : ℝ) = b - 1 := by
  rw [card_erase_of_mem (mem_univ d), card_univ, Fintype.card_fin,
    Nat.cast_sub (by have := d.isLt; omega)]
  simp

include hp hs in
theorem sum_diff_le {k : ℕ} (hk : (b : ℝ) ≤ k * p d) (j : ℕ) :
    ∑ u ∈ univ.erase d, (⌊((j + 1) * k : ℕ) * p u⌋₊ - ⌊((j * k : ℕ) : ℝ) * p u⌋₊) ≤ k := by
  have h : ∀ u ∈ univ.erase d,
      ((⌊((j + 1) * k : ℕ) * p u⌋₊ - ⌊((j * k : ℕ) : ℝ) * p u⌋₊ : ℕ) : ℝ) ≤ k * p u + 1 :=
    fun u _ => by have := (abs_le.1 (floor_diff hp k j u)).2; linarith
  have h2 := sum_le_sum h
  rw [sum_add_distrib, ← mul_sum, sum_erase_p hs d, sum_const, nsmul_eq_mul, mul_one,
    card_erase_cast d] at h2
  have : ((∑ u ∈ univ.erase d, (⌊((j + 1) * k : ℕ) * p u⌋₊ - ⌊((j * k : ℕ) : ℝ) * p u⌋₊) : ℕ) : ℝ)
      ≤ k := by rw [Nat.cast_sum]; linarith
  exact_mod_cast this

include hp hs in
theorem blockCount_sum {k : ℕ} (hk : (b : ℝ) ≤ k * p d) (j : ℕ) : ∑ v, blockCount p d k j v = k := by
  rw [← add_sum_erase _ _ (mem_univ d)]
  have e : ∑ v ∈ univ.erase d, blockCount p d k j v =
      ∑ u ∈ univ.erase d, (⌊((j + 1) * k : ℕ) * p u⌋₊ - ⌊((j * k : ℕ) : ℝ) * p u⌋₊) :=
    sum_congr rfl fun v hv => by rw [blockCount, ite_eq_right (ne_of_mem_erase hv)]
  rw [e, blockCount, ite_eq_left rfl]
  exact Nat.sub_add_cancel (sum_diff_le hp hs d hk j)

/-- Rounding errors that are at most one off `d` are at most `b - 1` at `d`. -/
theorem error_at {E : Fin b → ℝ} (h0 : ∑ v, E v = 0) (h : ∀ v, v ≠ d → |E v| ≤ 1) (v : Fin b) :
    |E v| ≤ b := by
  have hb : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by have := d.isLt; omega)
  by_cases hv : v = d
  · subst hv
    have e : E v = -∑ u ∈ univ.erase v, E u := by
      rw [← add_sum_erase _ _ (mem_univ v)] at h0; linarith
    rw [e, abs_neg]
    calc _ ≤ ∑ u ∈ univ.erase v, |E u| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ univ.erase v, 1 := sum_le_sum fun u hu => h u (ne_of_mem_erase hu)
      _ = b - 1 := by rw [sum_const, nsmul_eq_mul, mul_one, card_erase_cast]
      _ ≤ b := by linarith
  · exact (h v hv).trans hb

include hp hs in
theorem blockCount_close {k : ℕ} (hk : (b : ℝ) ≤ k * p d) (j : ℕ) (v : Fin b) :
    |(blockCount p d k j v : ℝ) - k * p v| ≤ b := by
  refine error_at d (E := fun v => (blockCount p d k j v : ℝ) - k * p v) ?_ (fun v hv => ?_) v
  · rw [sum_sub_distrib, ← mul_sum, hs, ← Nat.cast_sum, blockCount_sum hp hs d hk]; ring
  · simp only [blockCount, ite_eq_right hv]; exact floor_diff hp k j v

include hp hs in
/-- Digit strings with the prescribed block counts have bounded count errors in every prefix. -/
theorem prefix_error {k : ℕ} (hk0 : 0 < k) (f : ℕ → Fin b)
    (hf : ∀ j v, #{r ∈ range k | f (j * k + r) = v} = blockCount p d k j v) (v : Fin b) (n : ℕ) :
    |(cnt f v n : ℝ) - n * p v| ≤ k + b := by
  have hend : ∀ j v, v ≠ d → cnt f v (j * k) = ⌊((j * k : ℕ) : ℝ) * p v⌋₊ := by
    intro j v hv
    induction j with
    | zero => simp [cnt]
    | succ j ih =>
      have e : (j + 1) * k = j * k + k := by ring
      rw [show cnt f v ((j + 1) * k) = cnt f v (j * k + k) by rw [e], cnt_add, ih, hf, blockCount,
        ite_eq_right hv]
      exact Nat.add_sub_of_le (floor_mono hp k j v)
  have hend' : ∀ j v, |(cnt f v (j * k) : ℝ) - ((j * k : ℕ) : ℝ) * p v| ≤ b := by
    intro j v
    refine error_at d (E := fun v => (cnt f v (j * k) : ℝ) - ((j * k : ℕ) : ℝ) * p v) ?_
      (fun v hv => ?_) v
    · rw [sum_sub_distrib, ← mul_sum, hs, ← Nat.cast_sum, sum_cnt]; ring
    · simp only [hend j v hv]
      have a3 := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (j * k)) (hp v))
      have a4 := Nat.lt_floor_add_one (((j * k : ℕ) : ℝ) * p v)
      rw [abs_le]; constructor <;> linarith
  have hn : n = n / k * k + n % k := (Nat.div_add_mod' n k).symm
  have h1 := abs_le.1 (hend' (n / k) v)
  have hr : n % k < k := Nat.mod_lt _ hk0
  generalize n / k = j at hn h1
  generalize n % k = r at hn hr
  subst hn
  rw [cnt_add]
  have h2 : #{i ∈ range r | f (j * k + i) = v} ≤ r := (card_filter_le _ _).trans (card_range r).le
  have h2' : ((#{i ∈ range r | f (j * k + i) = v} : ℕ) : ℝ) ≤ r := by exact_mod_cast h2
  have h3 : (0 : ℝ) ≤ (#{i ∈ range r | f (j * k + i) = v} : ℕ) := by positivity
  have hrk : (r : ℝ) ≤ k := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hp1 : p v ≤ 1 := hs ▸ single_le_sum (fun i _ => hp i) (mem_univ v)
  have h4 : (r : ℝ) * p v ≤ r := mul_le_of_le_one_right hr0 hp1
  have h5 : 0 ≤ (r : ℝ) * p v := mul_nonneg hr0 (hp v)
  rw [abs_le]
  push_cast at h1 ⊢
  constructor <;> linarith

end BlockCount

/-- **The quantitative lower bound.** For every sufficiently large `k` there is a compact set `K` of
badly approximable numbers in `[0,1)` with constant `b^(-2k)/4`. Digits of weight zero never appear,
every count error is at most `k + b`, and the dimension is at least `H(p)/log b - C log k / k`. -/
theorem compact_subset {b : ℕ} [NeZero b] (hb : 2 ≤ b) (p : Fin b → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : ∑ i, p i = 1) (hH : 0 < entropy p) :
    ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ K : Set ℝ, IsCompact K ∧
      (∀ x ∈ K, x ∈ Set.Ico (0 : ℝ) 1 ∧ Bad (((b : ℝ) ^ (2 * k))⁻¹ / 4) x ∧
        (∀ i n, |(digitCount b x i n : ℝ) - n * p i| ≤ k + b) ∧
        (∀ i, p i = 0 → ∀ n, Real.digits x b n ≠ i)) ∧
      ENNReal.ofReal (entropy p / Real.log b - C * (Real.log k / k)) ≤ dimH K := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, 0 < p d := by
    by_contra h
    push Not at h
    have : ∑ i, p i ≤ 0 := sum_nonpos fun i _ => h i
    linarith
  obtain ⟨C, hC⟩ := card_blocks_lower p hp
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b from hb)
  have hlb := Real.log_pos hbR
  -- the exponent grows without bound
  have hgrow : Tendsto (fun k : ℕ => (k : ℝ) * entropy p - b * Real.log k - C) atTop atTop := by
    have h1 : Tendsto (fun k : ℕ => Real.log k / k) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
      exact this.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun k : ℕ => entropy p - b * (Real.log k / k)) atTop (𝓝 (entropy p)) := by
      simpa using tendsto_const_nhds.sub (h1.const_mul (b : ℝ))
    have h3 := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hH h2
    refine (tendsto_atTop_add_const_right _ (-C) h3).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlarge : ∀ᶠ k : ℕ in atTop, 3 ≤ k ∧ (b : ℝ) ≤ k * p d ∧
      Real.log 8 ≤ (k : ℝ) * entropy p - b * Real.log k - C :=
    (eventually_ge_atTop 3).and
      ((((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hd).eventually_ge_atTop _).and
        (hgrow.eventually_ge_atTop _))
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.1 hlarge
  refine ⟨(b + |C| + Real.log 4) / Real.log b, k₀, fun k hk => ?_⟩
  obtain ⟨hk3, hkd, hR8⟩ := hk₀ k hk
  have hk0 : 0 < k := by omega
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  set L : ℝ := (k : ℝ) * entropy p - b * Real.log k - C with hL
  set R : ℝ := Real.exp L with hRdef
  have hR : 8 ≤ R := by
    rw [hRdef, ← Real.log_le_iff_le_exp (by norm_num)]; exact hR8
  set M : ℕ := ⌊R / 2⌋₊ with hM
  have hM1 : (M : ℝ) ≤ R / 2 := Nat.floor_le (by linarith)
  have hM2 : R / 2 < M + 1 := Nat.lt_floor_add_one _
  have hMge : 2 ≤ M := by
    have : (2 : ℝ) < M + 1 := by linarith
    have : 2 < M + 1 := by exact_mod_cast this
    omega
  set B : ℕ := b ^ k with hB
  have hB2 : 2 ≤ B := hb.trans (Nat.le_self_pow hk0.ne' b)
  -- admissible blocks
  let A : ℕ → ℕ → Finset (Fin k → Fin b) := fun j N =>
    {w ∈ blocks (blockCount p d k j) | ¬ Forbidden B j (N * B + pref (ext w) k)}
  have hzero : ∀ j v, p v = 0 → blockCount p d k j v = 0 := by
    intro j v hv
    have : v ≠ d := by rintro rfl; linarith
    simp [blockCount, this, hv]
  have hA : ∀ j N, M ≤ #(A j N) := by
    intro j N
    have h1 := hC k (by omega) (blockCount p d k j) (blockCount_sum hp hs d hkd j)
      (blockCount_close hp hs d hkd j) (hzero j)
    have h2 : #{w ∈ blocks (k := k) (blockCount p d k j) | Forbidden B j (N * B + pref (ext w) k)} ≤ 4 := by
      rw [← card_image_of_injective _
        (show Function.Injective fun w : Fin k → Fin b => N * B + pref (ext w) k from
          fun w w' h => ext_injective (Nat.add_left_cancel h))]
      refine card_forbidden_le (N := N) (by omega : 1 ≤ B) _ (i := j) fun c hc => ?_
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hc
      have := pref_lt (ext w) k
      exact ⟨by omega, by omega, (mem_filter.1 hw).2⟩
    have h3 := card_filter_add_card_filter_not (s := blocks (k := k) (blockCount p d k j))
      (fun w => Forbidden B j (N * B + pref (ext w) k))
    have h4 : (#(blocks (k := k) (blockCount p d k j)) : ℝ) ≤ 4 + #(A j N) := by
      exact_mod_cast (show #(blocks (k := k) (blockCount p d k j)) ≤ 4 + #(A j N) by
        change _ ≤ 4 + #{w ∈ _ | _}; omega)
    have h5 : R ≤ #(blocks (k := k) (blockCount p d k j)) := h1
    have : (M : ℝ) ≤ #(A j N) := by linarith
    exact_mod_cast this
  have hemb : ∀ j N, ∃ φ : Fin M → Fin k → Fin b, Function.Injective φ ∧ ∀ i, φ i ∈ A j N := by
    intro j N
    obtain ⟨φ⟩ : Nonempty (Fin M ↪ A j N) :=
      Function.Embedding.nonempty_of_card_le (by simpa using hA j N)
    exact ⟨fun i => φ i, fun i i' h => φ.injective (Subtype.ext h), fun i => (φ i).2⟩
  choose g hginj hgA using hemb
  refine ⟨limitSet g, isCompact_limitSet g, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩
    set f := branch g a with hf
    have hmem := fun j => mem_filter.1 (hgA j (node g a j) (a j))
    have hbad : Bad (((b : ℝ) ^ (2 * k))⁻¹ / 4) (Real.ofDigits f) := by
      have h := bad_of_not_forbidden hB2 (x := Real.ofDigits f) (fun i => node g a (i + 1))
        (fun i => by
          have := ofDigits_mem_box hb f ((i + 1) * k)
          rw [hf, pref_branch hk0] at this
          have e : ((B : ℕ) : ℝ) ^ (i + 1) = (b : ℝ) ^ ((i + 1) * k) := by
            rw [hB, mul_comm, pow_mul]; push_cast; rfl
          rw [e]; exact this)
        (fun i => (hmem i).2)
      have e : ((b : ℝ) ^ (2 * k))⁻¹ / 4 = 1 / (4 * ((B : ℕ) : ℝ) ^ 2) := by
        rw [hB, mul_comm 2 k, pow_mul]; push_cast; field_simp
      rwa [e]
    obtain ⟨hdig, hico⟩ := digits_ofDigits_of_irrational hb f (hbad.irrational (by positivity))
    have hblock : ∀ j v, #{r ∈ range k | f (j * k + r) = v} = blockCount p d k j v := by
      intro j v
      rw [← mem_blocks.1 (hmem j).1 v, card_filter, card_filter, sum_range]
      refine sum_congr rfl fun r _ => ?_
      rw [hf, branch_block hk0 a j r r.isLt]
      simp [ext, r.isLt]
    refine ⟨hico, hbad, fun i n => ?_, fun i hi n h => ?_⟩
    · have : digitCount b (Real.ofDigits f) i n = cnt f i n := by rw [digitCount, hdig, cnt]
      rw [this]
      exact prefix_error hp hs d hk0 f hblock i n
    · rw [hdig] at h
      have h1 := hblock (n / k) i
      rw [hzero _ i hi, card_eq_zero, filter_eq_empty_iff] at h1
      refine h1 (mem_range.2 (Nat.mod_lt n hk0)) ?_
      rwa [Nat.div_add_mod' n k]
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (dim_limitSet hb hk0 hMge hginj)
    have hlogk : 1 ≤ Real.log k := by
      rw [Real.le_log_iff_exp_le hkR]
      have := Real.exp_one_lt_three
      have h3 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
      linarith
    have hlogM : L - Real.log 4 ≤ Real.log M := by
      have h1 : R / 4 ≤ M := by linarith
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_div (by positivity) (by norm_num), hRdef, Real.log_exp] at h2
    have hl4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h1 : (k : ℝ) * entropy p - (b + |C| + Real.log 4) * Real.log k ≤ Real.log M := by
      have a1 := mul_le_mul_of_nonneg_left hlogk (add_nonneg (abs_nonneg C) hl4)
      have a2 := le_abs_self C
      linarith
    have e : entropy p / Real.log b - (b + |C| + Real.log 4) / Real.log b * (Real.log k / k) =
        (k * entropy p - (b + |C| + Real.log 4) * Real.log k) / (k * Real.log b) := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right h1 (by positivity)

end BugeaudDigitFrequencies
