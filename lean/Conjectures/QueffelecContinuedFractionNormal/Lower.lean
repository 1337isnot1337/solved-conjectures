import Conjectures.QueffelecContinuedFractionNormal.Transfer
import Conjectures.QueffelecContinuedFractionNormal.WordLemma
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# The lower bound for expansions with periodic stretches

If a word occurs to arbitrarily high powers in the base-`b` expansion of a continued fraction normal
number, then the upper limit of `p(n) - 3 n / 2` is infinite.
-/

namespace QueffelecContinuedFractionNormal

open Finset Filter Topology

/-- Arbitrarily high powers of some nonempty word occur in the base-`b` digits of `x`. -/
def HighPowers (b : ℕ) (x : ℝ) : Prop :=
  ∃ (t : ℕ) (ht : 0 < t) (u : Fin t → ℕ), ∀ N, ∃ i, ∀ k < N * t,
    digit b x (i + k) = u ⟨k % t, Nat.mod_lt _ ht⟩

/-- The sequence of differences at distance `t`. -/
noncomputable def diffs (b : ℕ) (x : ℝ) (t i : ℕ) : ℤ := (digit b x (i + t) : ℤ) - digit b x i

theorem word_diffs {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : Irrational x) {t : ℕ} (ht : 0 < t)
    (hrun : ∀ L, ∃ i, ∀ k < L, digit b x (i + k + t) = digit b x (i + k)) {C : ℕ}
    (hC : ∀ n, 2 * complexity b x n ≤ 3 * n + 2 * C) : Word (diffs b x t) (C + 2 * t) := by
  refine ⟨?_, fun N => ?_, fun L => ?_, fun n => ?_⟩
  · refine (Set.finite_Icc (-(b : ℤ)) b).subset ?_
    rintro _ ⟨i, rfl⟩
    have h1 := digit_lt (by omega : 0 < b) x i
    have h2 := digit_lt (by omega : 0 < b) x (i + t)
    rw [Set.mem_Icc, diffs]; omega
  · by_contra h
    push Not at h
    refine not_eventually_periodic hb hx (i := N) ht fun s hs => ?_
    have := h s hs
    rw [diffs] at this; omega
  · obtain ⟨i, hi⟩ := hrun L
    exact ⟨i, fun k hk => by rw [diffs, hi k hk, sub_self]⟩
  · have h1 : bc (diffs b x t) n ≤ complexity b x (n + t) := by
      have e : Set.range (blk (diffs b x t) n) = (fun u : Fin (n + t) → ℕ => fun j : Fin n =>
          (u ⟨j.val + t, by omega⟩ : ℤ) - u ⟨j.val, by omega⟩) ''
            Set.range (blk (digit b x) (n + t)) := by
        rw [← Set.range_comp]
        congr 1
        funext i j
        simp only [blk, diffs, Function.comp_apply, add_assoc]
      rw [bc, e]
      exact Set.ncard_image_le (finite_digits (by omega) x _)
    have h2 := hC (n + t)
    omega

/-- The integer with base-`b` digits `w 0 … w l`. -/
def lead (b : ℕ) (w : ℕ → ℤ) : ℕ → ℤ
  | 0 => w 0
  | l + 1 => b * lead b w l + w (l + 1)

theorem lead_ne {b : ℕ} {w : ℕ → ℤ} {l : ℕ} (h0 : w 0 ≠ 0)
    (hw : ∀ k ≤ l, |w k| < b) : lead b w l ≠ 0 := by
  induction l with
  | zero => exact h0
  | succ l ih =>
    have h1 := Int.one_le_abs (ih fun k hk => hw k (by omega))
    have h2 := hw (l + 1) le_rfl
    intro h
    rw [lead] at h
    have h3 : w (l + 1) = -(b * lead b w l) := by linarith
    rw [h3, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ b)] at h2
    have : (b : ℤ) * 1 ≤ b * |lead b w l| := by gcongr
    linarith

theorem lead_sum {b : ℕ} (hb : 0 < b) (w : ℕ → ℤ) (l : ℕ) :
    ∑ k ∈ range (l + 1), (w k : ℝ) / (b : ℝ) ^ (k + 1) = lead b w l / (b : ℝ) ^ (l + 1) := by
  induction l with
  | zero => simp [lead]
  | succ l ih =>
    rw [sum_range_succ, ih, lead]
    push_cast
    field_simp
    ring

/-- The partial sums of the series with coefficients `z`. -/
noncomputable def psum (b : ℕ) (z : ℕ → ℤ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (z i : ℝ) / (b : ℝ) ^ (i + 1)

theorem psum_int {b : ℕ} (hb : 0 < b) (z : ℕ → ℤ) (n : ℕ) :
    ∃ R : ℤ, psum b z n = R / (b : ℝ) ^ n := by
  induction n with
  | zero => exact ⟨0, by simp [psum]⟩
  | succ n ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨R * b + z n, ?_⟩
    rw [psum, sum_range_succ, ← psum, hR]
    push_cast
    field_simp
    ring

/-- The sums of the differences converge to `b ^ t * x - x` up to an integer. -/
theorem psum_diffs {b : ℕ} (hb : 0 < b) (x : ℝ) (t : ℕ) (n : ℕ) :
    |Int.fract ((b : ℝ) ^ t * x) - Int.fract x - psum b (diffs b x t) n| ≤ 1 / (b : ℝ) ^ n := by
  have h1 := digit_sum hb x t n
  have h2 := digit_sum hb x 0 n
  have hp : (0 : ℝ) < (b : ℝ) ^ n := by positivity
  have e : psum b (diffs b x t) n =
      ∑ k ∈ range n, (digit b x (t + k) : ℝ) / (b : ℝ) ^ (k + 1) -
        ∑ k ∈ range n, (digit b x (0 + k) : ℝ) / (b : ℝ) ^ (k + 1) := by
    rw [← sum_sub_distrib, psum]
    refine sum_congr rfl fun k _ => ?_
    rw [diffs, add_comm t k, zero_add]; push_cast; ring
  rw [e, h1, h2, pow_zero, one_mul]
  have e2 : Int.fract ((b : ℝ) ^ t * x) - Int.fract x -
      (Int.fract ((b : ℝ) ^ t * x) - Int.fract ((b : ℝ) ^ (t + n) * x) / (b : ℝ) ^ n -
        (Int.fract x - Int.fract ((b : ℝ) ^ (0 + n) * x) / (b : ℝ) ^ n)) =
      (Int.fract ((b : ℝ) ^ (t + n) * x) - Int.fract ((b : ℝ) ^ (0 + n) * x)) / (b : ℝ) ^ n := by
    ring
  rw [e2, abs_div, abs_of_pos hp]
  gcongr
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg ((b : ℝ) ^ (t + n) * x),
    Int.fract_nonneg ((b : ℝ) ^ (0 + n) * x), Int.fract_lt_one ((b : ℝ) ^ (t + n) * x),
    Int.fract_lt_one ((b : ℝ) ^ (0 + n) * x)]

/-- The sum over one copy and the zeros behind it. -/
theorem psum_copy {b : ℕ} (hb : 0 < b) {z w : ℕ → ℤ} {l s s' : ℕ} (h1 : s + l < s')
    (h2 : ∀ k ≤ l, z (s + k) = w k) (h3 : ∀ q, s + l < q → q < s' → z q = 0) :
    psum b z s' = psum b z s + lead b w l / (b : ℝ) ^ (s + l + 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (by omega : s + (l + 1) ≤ s')
  have hr : ∀ r, (∀ q, s + l < q → q < s + (l + 1) + r → z q = 0) →
      psum b z (s + (l + 1) + r) = psum b z (s + (l + 1)) := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro h
      rw [psum, ← add_assoc, sum_range_succ, ← psum, ih fun q h4 h5 => h q h4 (by omega),
        h _ (by omega) (by omega)]
      simp
  rw [hr r h3, psum, sum_range_add, ← psum]
  congr 1
  have : ∀ k ∈ range (l + 1), (z (s + k) : ℝ) / (b : ℝ) ^ (s + k + 1) =
      (w k : ℝ) / (b : ℝ) ^ (k + 1) * (1 / (b : ℝ) ^ s) := by
    intro k hk
    rw [h2 k (by have := mem_range.1 hk; omega), add_assoc, pow_add]
    field_simp
  rw [sum_congr rfl this, ← sum_mul, lead_sum hb, add_assoc, pow_add]
  field_simp
  ring

/-- A bound `p(n) ≤ 3 n / 2 + C` for all `n` contradicts long periodic stretches. -/
theorem no_bound {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : x ∈ Irr) (hn : NormalCF x) {t : ℕ} (ht : 0 < t)
    (hrun : ∀ L, ∃ i, ∀ k < L, digit b x (i + k + t) = digit b x (i + k)) {C : ℕ}
    (hC : ∀ n, 2 * complexity b x n ≤ 3 * n + 2 * C) : False := by
  have hb0 : 0 < b := by omega
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hb
  have hbR : (0 : ℝ) < b := by positivity
  obtain ⟨l, w, s, hw0, -, hs1, hs2, hs3, hs4⟩ := (word_diffs hb hx.2.2 ht hrun hC).structure
  have hsi : ∀ i, i ≤ s i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih => have := hs1 i; omega
  obtain ⟨i0, hi0⟩ := (hs4 2).exists_forall_of_atTop
  set i1 := i0 + 2
  set M : ℕ → ℕ := fun i => s (i1 + i) + l + 1 with hM
  have hM0 : 2 ≤ M 0 := by have := hsi (i1 + 0); show 2 ≤ s (i1 + 0) + l + 1; omega
  have hMs : ∀ i, 2 * M i + 2 ≤ M (i + 1) := fun i => hi0 (i1 + i) (by omega)
  -- the leading coefficient
  set c := lead b w l with hc
  have hc0 : c ≠ 0 := by
    refine lead_ne hw0 fun k hk => ?_
    rw [← hs2 0 k hk, diffs, abs_lt]
    have h1 := digit_lt hb0 x (s 0 + k)
    have h2 := digit_lt hb0 x (s 0 + k + t)
    omega
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast hc0
  set κ := Int.fract ((b : ℝ) ^ t * x) - Int.fract x with hκ
  set S0 := psum b (diffs b x t) (s i1) with hS0
  set P : ℕ → ℝ := fun J => ∑ k ∈ range J, 1 / (b : ℝ) ^ M k with hP
  have hpart : ∀ J, psum b (diffs b x t) (s (i1 + J)) = S0 + c * P J := by
    intro J
    induction J with
    | zero => simp [hP, hS0]
    | succ J ih =>
      have := psum_copy hb0 (hs1 (i1 + J)) (hs2 (i1 + J)) (hs3 (i1 + J))
      rw [show i1 + (J + 1) = i1 + J + 1 by ring, this, ih]
      simp only [hP]
      rw [sum_range_succ]
      ring
  set y := (κ - S0) / c with hy
  have hlim : Tendsto P atTop (𝓝 y) := by
    have h1 : Tendsto (fun J => psum b (diffs b x t) (s (i1 + J))) atTop (𝓝 κ) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h2 : Tendsto (fun J : ℕ => 1 / (b : ℝ) ^ J) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hb1)
      refine squeeze_zero (fun _ => dist_nonneg) (fun J => ?_) h2
      rw [dist_comm, Real.dist_eq]
      refine (psum_diffs hb0 x t _).trans ?_
      refine one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hb1.le ?_)
      have := hsi (i1 + J); omega
    have h2 := (h1.sub_const S0).div_const (c : ℝ)
    refine h2.congr fun J => ?_
    rw [hpart, add_sub_cancel_left, mul_div_cancel_left₀ _ hcR]
  have hmono : Monotone P := monotone_nat_of_le_succ fun J => by
    simp only [hP]; rw [sum_range_succ]
    have : 0 < 1 / (b : ℝ) ^ M J := by positivity
    linarith
  have hup : ∀ J n, P (J + n) ≤ P J + (2 / (b : ℝ) ^ M J - 2 / (b : ℝ) ^ M (J + n)) := by
    intro J n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : P (J + (n + 1)) = P (J + n) + 1 / (b : ℝ) ^ M (J + n) := by
        simp only [hP]; rw [← add_assoc, sum_range_succ]
      have h1 : 2 / (b : ℝ) ^ M (J + (n + 1)) ≤ 1 / (b : ℝ) ^ M (J + n) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        have h2 : (b : ℝ) ^ (M (J + n) + 1) ≤ (b : ℝ) ^ M (J + (n + 1)) :=
          pow_le_pow_right₀ hb1.le (by
            have h3 := hMs (J + n)
            have h4 : M (J + (n + 1)) = M (J + n + 1) := rfl
            omega)
        refine le_trans ?_ h2
        rw [pow_succ' (b : ℝ) (M (J + n))]
        have : (2 : ℝ) ≤ b := by exact_mod_cast hb
        exact mul_le_mul_of_nonneg_right this (by positivity)
      have h3 : 2 / (b : ℝ) ^ M (J + n) = 1 / (b : ℝ) ^ M (J + n) + 1 / (b : ℝ) ^ M (J + n) := by
        ring
      rw [e]; linarith
  have hfold : ∀ i, 0 ≤ y - P (i + 1) ∧ y - P (i + 1) ≤ 2 / (b : ℝ) ^ M (i + 1) := by
    intro i
    constructor
    · exact sub_nonneg.2 (hmono.ge_of_tendsto hlim _)
    · rw [sub_le_iff_le_add']
      refine le_of_tendsto hlim ?_
      filter_upwards [eventually_ge_atTop (i + 1)] with J hJ
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hJ
      have h1 := hup (i + 1) n
      have h2 : 0 < 2 / (b : ℝ) ^ M (i + 1 + n) := by positivity
      linarith
  -- the affine relation
  obtain ⟨R, hR⟩ := psum_int hb0 (diffs b x t) (s i1)
  set F : ℤ := ⌊(b : ℝ) ^ t * x⌋
  have hrel : ((c * b ^ s i1 : ℤ) : ℝ) * y =
      ((b ^ s i1 * (b ^ t - 1) : ℤ) : ℝ) * x + ((-(b ^ s i1 * F + R) : ℤ) : ℝ) := by
    have h1 : (c : ℝ) * y = κ - S0 := by rw [hy]; field_simp
    have h2 : κ = (b : ℝ) ^ t * x - F - x := by
      rw [hκ, Int.fract_eq_self.2 ⟨hx.1.le, hx.2.1⟩]; rfl
    have h3 : S0 * (b : ℝ) ^ s i1 = R := by rw [hS0, hR]; field_simp
    push_cast
    calc (c : ℝ) * (b : ℝ) ^ s i1 * y = (c * y) * (b : ℝ) ^ s i1 := by ring
      _ = κ * (b : ℝ) ^ s i1 - S0 * (b : ℝ) ^ s i1 := by rw [h1]; ring
      _ = _ := by rw [h3, h2]; ring
  have hu : (b ^ s i1 * (b ^ t - 1) : ℤ) ≠ 0 := by
    have h1 : (1 : ℤ) < (b : ℤ) ^ t := one_lt_pow₀ (by exact_mod_cast hb) ht.ne'
    have h2 : (0 : ℤ) < (b : ℤ) ^ s i1 := by positivity
    exact (mul_pos h2 (by linarith)).ne'
  have hyi : Irrational y := by
    rintro ⟨q, hq⟩
    refine hx.2.2 ⟨(((c * b ^ s i1 : ℤ) : ℚ) * q - ((-(b ^ s i1 * F + R) : ℤ) : ℚ)) /
      ((b ^ s i1 * (b ^ t - 1) : ℤ) : ℚ), ?_⟩
    have hu' : ((b ^ s i1 * (b ^ t - 1) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hu
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_mul, hq, Rat.cast_intCast, Rat.cast_intCast,
      Rat.cast_intCast, hrel, div_eq_iff hu']
    ring
  obtain ⟨hyI, hall⟩ := fold_letters hb hM0 hMs hyi hfold
  have hbs : (0 : ℤ) < (b : ℤ) ^ s i1 := by positivity
  rcases lt_or_gt_of_ne hc0 with h | h
  · obtain ⟨n, h1⟩ := exists_not_allowed (a := b ^ M 0 - 1) hb hx hn hyI
      (e := -(c * b ^ s i1)) (u := -(b ^ s i1 * (b ^ t - 1))) (w := b ^ s i1 * F + R)
      (by have := mul_neg_of_neg_of_pos h hbs; linarith) (neg_ne_zero.2 hu) (by
        rw [Int.cast_neg, neg_mul, hrel, Int.cast_neg, Int.cast_neg]; ring)
    exact h1 (hall n)
  · obtain ⟨n, h1⟩ := exists_not_allowed (a := b ^ M 0 - 1) hb hx hn hyI
      (mul_pos h hbs) hu hrel
    exact h1 (hall n)

/-! ## The theorem for real numbers -/

theorem digit_fract (b : ℕ) (x : ℝ) : digit b (Int.fract x) = digit b x := by
  funext i
  have : (b : ℝ) ^ i * Int.fract x = (b : ℝ) ^ i * x - ((b ^ i * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rw [digit, digit, this, Int.fract_sub_intCast]

theorem complexity_fract (b : ℕ) (x : ℝ) : complexity b (Int.fract x) = complexity b x := by
  funext n; rw [complexity_eq, complexity_eq, digit_fract]

theorem normal_fract {x : ℝ} (hx : NormalCF x) : Int.fract x ∈ Irr ∧ NormalCF (Int.fract x) := by
  have h1 : Irrational (Int.fract x) := (irrational_of_normal hx).sub_intCast ⌊x⌋
  refine ⟨⟨lt_of_le_of_ne (Int.fract_nonneg _) h1.ne_zero.symm, Int.fract_lt_one _, h1⟩, ?_⟩
  have e : partialQuotient (Int.fract x) = partialQuotient x := by
    funext i; rw [partialQuotient, partialQuotient, Int.fract_fract]
  unfold NormalCF Occurs at hx ⊢
  rw [e]; exact hx

/-- A continued fraction normal number with arbitrarily high powers has no bound
`p(n) ≤ 3 n / 2 + C` valid for all large `n`. -/
theorem not_eventually_bound {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : NormalCF x) (hp : HighPowers b x)
    (C : ℝ) : ¬ ∀ᶠ n : ℕ in atTop, (complexity b x n : ℝ) ≤ 3 / 2 * n + C := by
  intro h
  obtain ⟨N, hN⟩ := h.exists_forall_of_atTop
  obtain ⟨C1, hC1⟩ := exists_nat_ge C
  obtain ⟨t, ht, u, hu⟩ := hp
  obtain ⟨h1, h2⟩ := normal_fract hx
  refine no_bound (C := C1 + ∑ k ∈ range N, complexity b x k) hb h1 h2 ht (fun L => ?_) fun n => ?_
  · obtain ⟨i, hi⟩ := hu (L + 1)
    refine ⟨i, fun k hk => ?_⟩
    have h3 : L ≤ L * t := Nat.le_mul_of_pos_right _ ht
    rw [digit_fract, add_assoc, hi (k + t) (by rw [add_mul]; omega), hi k (by rw [add_mul]; omega)]
    congr 2
    exact Nat.add_mod_right k t
  · rw [complexity_fract]
    rcases le_or_gt N n with h3 | h3
    · have h4 := hN n h3
      have h5 : ((2 * complexity b x n : ℕ) : ℝ) ≤ ((3 * n + 2 * C1 : ℕ) : ℝ) := by
        push_cast; linarith
      have h6 : 2 * complexity b x n ≤ 3 * n + 2 * C1 := by exact_mod_cast h5
      omega
    · have := single_le_sum (f := fun k => complexity b x k) (fun _ _ => Nat.zero_le _)
        (mem_range.2 h3)
      omega

/-- The theorem of `LOWER.md`: if some nonempty word occurs to arbitrarily high powers in the
base-`b` expansion of a continued fraction normal number, then the upper limit of
`p(n) - 3 n / 2` is `+∞`. -/
theorem limsup_eq_top_of_highPowers {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : NormalCF x)
    (hp : HighPowers b x) :
    limsup (fun n : ℕ => (((complexity b x n : ℝ) - 3 / 2 * n : ℝ) : EReal)) atTop = ⊤ := by
  by_contra h
  obtain ⟨C, hC, -⟩ := EReal.lt_iff_exists_real_btwn.1 (lt_top_iff_ne_top.2 h)
  refine not_eventually_bound hb hx hp C ?_
  filter_upwards [eventually_lt_of_limsup_lt hC] with n hn
  have : (complexity b x n : ℝ) - 3 / 2 * n < C := by exact_mod_cast hn
  linarith

/-- Lower density zero of the nonzero digits gives arbitrarily long zero runs. -/
theorem highPowers_of_density {b : ℕ} {x : ℝ}
    (h : liminf (fun n : ℕ => (#{i ∈ range n | digit b x i ≠ 0} : ℝ) / n) atTop = 0) :
    HighPowers b x := by
  classical
  refine ⟨1, one_pos, fun _ => 0, fun L => ?_⟩
  by_contra hcon
  push Not at hcon
  rw [mul_one] at hcon
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · obtain ⟨k, hk, -⟩ := hcon 0; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  have hcnt : ∀ q, q ≤ #{i ∈ range (q * L) | digit b x i ≠ 0} := by
    intro q
    induction q with
    | zero => omega
    | succ q ih =>
      obtain ⟨k, hk1, hk2⟩ := hcon (q * L)
      have hsub : insert (q * L + k) {i ∈ range (q * L) | digit b x i ≠ 0} ⊆
          {i ∈ range ((q + 1) * L) | digit b x i ≠ 0} := by
        intro i hi
        rw [add_mul, one_mul]
        rcases mem_insert.1 hi with rfl | hi
        · exact mem_filter.2 ⟨mem_range.2 (by omega), hk2⟩
        · have := mem_filter.1 hi
          exact mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 this.1; omega), this.2⟩
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (by simp)] at h1
      omega
  have hge : (1 : ℝ) / (2 * L) ≤
      liminf (fun n : ℕ => (#{i ∈ range n | digit b x i ≠ 0} : ℝ) / n) atTop := by
    refine le_liminf_of_le ?_ ?_
    · refine isCoboundedUnder_ge_of_le atTop (x := 1) fun n => ?_
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (card_filter_le _ _).trans (card_range n).le
    · filter_upwards [eventually_ge_atTop L] with n hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hL.trans_le hn
      have h1 := hcnt (n / L)
      have h2 : #{i ∈ range (n / L * L) | digit b x i ≠ 0} ≤ #{i ∈ range n | digit b x i ≠ 0} :=
        card_le_card (filter_subset_filter _ (range_subset_range.2 (Nat.div_mul_le_self n L)))
      have h3 : n ≤ 2 * L * #{i ∈ range n | digit b x i ≠ 0} := by
        have h4 := Nat.div_add_mod n L
        have h5 := Nat.mod_lt n hL
        have h6 : 1 ≤ n / L := (Nat.one_le_div_iff hL).2 hn
        have h7 : L * 1 ≤ L * (n / L) := Nat.mul_le_mul_left _ h6
        have h8 : L * (n / L) ≤ L * #{i ∈ range n | digit b x i ≠ 0} :=
          Nat.mul_le_mul_left _ (h1.trans h2)
        have h9 : 2 * L * #{i ∈ range n | digit b x i ≠ 0} =
          2 * (L * #{i ∈ range n | digit b x i ≠ 0}) := by ring
        omega
      rw [div_le_div_iff₀ (by positivity) hn0, one_mul, mul_comm]
      exact_mod_cast h3
  rw [h] at hge
  have : (0 : ℝ) < 1 / (2 * L) := by positivity
  linarith

/-- The case of digits with lower density zero of the nonzero digits. -/
theorem limsup_eq_top_of_density {b : ℕ} (hb : 2 ≤ b) {x : ℝ} (hx : NormalCF x)
    (h : liminf (fun n : ℕ => (#{i ∈ range n | digit b x i ≠ 0} : ℝ) / n) atTop = 0) :
    limsup (fun n : ℕ => (((complexity b x n : ℝ) - 3 / 2 * n : ℝ) : EReal)) atTop = ⊤ :=
  limsup_eq_top_of_highPowers hb hx (highPowers_of_density h)

end QueffelecContinuedFractionNormal
