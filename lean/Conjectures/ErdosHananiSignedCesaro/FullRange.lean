import Conjectures.ErdosHananiSignedCesaro.Framework
import Conjectures.ErdosHananiSignedCesaro.Block
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The full range `0 ≤ γ < 1` (§5)

Block `k` comes from the block lemma with `D = k + 10`: the value `2 c_j` sits at the offset `w j`,
`j ≤ M`, and `2 c_{M+1}` at the offset `w M + 1`.
-/

namespace ErdosHananiSignedCesaro

open Filter Finset Topology Asymptotics

/-- The data delivered by the block lemma, together with the step `w` of the grid. -/
structure Level (γ : ℝ) (D L : ℕ) where
  M : ℕ
  w : ℕ
  c : ℕ → ℤ
  le_M : L ≤ M
  M_even : Even M
  w_pos : 1 ≤ w
  c_ne : ∀ j ≤ M + 1, c j ≠ 0
  c_sum : ∑ j ∈ range (M + 2), c j = 0
  c_le : ∀ j ≤ M + 1, |(c j : ℝ)| ≤ 32 * M / D
  err_le : ∑ j ∈ range M, err M c j ≤ 1 / D
  x_le : ∀ k ≤ M, |xsum M c k| ≤ 56 / D
  w_le : 0 < γ → (w : ℝ) ≤ (D : ℝ) ^ (-((1 - γ) / 2)) * ((M * w : ℕ) : ℝ) ^ γ
  c_small : (M : ℝ) / D ≤ 2 * (D : ℝ) ^ (-((1 : ℝ) / 2)) * ((M * w : ℕ) : ℝ) ^ (1 - γ)
  w_zero : γ = 0 → w = 1

lemma exists_level (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) (D L : ℕ) (hD : 10 ≤ D) :
    Nonempty (Level γ D L) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D by omega)
  rcases h0.eq_or_lt with h | hγ
  · obtain ⟨M, hL, hM, c, c1, c2, c3, c4, c5⟩ := block_lemma D hD L
    refine ⟨⟨M, 1, c, hL, hM, le_rfl, c1, c2, c3, c4, c5, fun h' => by linarith, ?_, fun _ => rfl⟩⟩
    rw [mul_one, ← h, sub_zero, Real.rpow_one]
    have h2 : 1 / (D : ℝ) ≤ (D : ℝ) ^ (-((1 : ℝ) / 2)) := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) M)
    rw [mul_one_div] at h3
    have h4 : 0 ≤ (D : ℝ) ^ (-((1 : ℝ) / 2)) * M := by positivity
    linarith
  · set κ : ℝ := γ / (1 - γ) with hκ
    have h1γ : 0 < 1 - γ := by linarith
    have hκ0 : 0 < κ := div_pos hγ h1γ
    have hlim : Tendsto (fun M : ℕ => (M : ℝ) ^ κ * (D : ℝ) ^ (-((1 : ℝ) / 2))) atTop atTop :=
      ((tendsto_rpow_atTop hκ0).comp tendsto_natCast_atTop_atTop).atTop_mul_const
        (Real.rpow_pos_of_pos hDR _)
    obtain ⟨n0, hn0⟩ := eventually_atTop.mp (hlim.eventually_ge_atTop 2)
    obtain ⟨M, hL, hM, c, c1, c2, c3, c4, c5⟩ := block_lemma D hD (L + n0 + 1)
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    set X : ℝ := (M : ℝ) ^ κ * (D : ℝ) ^ (-((1 : ℝ) / 2)) with hX
    have hX2 : 2 ≤ X := hn0 M (by omega)
    set w := ⌊X⌋₊ with hw
    have hw2 : 2 ≤ w := Nat.le_floor (by exact_mod_cast hX2)
    have hwX : (w : ℝ) ≤ X := Nat.floor_le (by linarith)
    have hXw : X / 2 ≤ w := by
      have : X < w + 1 := Nat.lt_floor_add_one X
      linarith
    have hwpos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
    have hNpow : ∀ e : ℝ, ((M * w : ℕ) : ℝ) ^ e = (M : ℝ) ^ e * (w : ℝ) ^ e := by
      intro e
      rw [Nat.cast_mul, Real.mul_rpow hMpos.le hwpos.le]
    -- `X ^ (1 - γ) = M ^ γ * D ^ (-(1 - γ) / 2)`
    have hXpow : X ^ (1 - γ) = (M : ℝ) ^ γ * (D : ℝ) ^ (-((1 - γ) / 2)) := by
      rw [hX, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hMpos.le,
        ← Real.rpow_mul hDR.le]
      congr 2
      · rw [hκ]; field_simp
      · ring
    refine ⟨⟨M, w, c, by omega, hM, by omega, c1, c2, c3, c4, c5, fun _ => ?_, ?_,
      fun h => by linarith⟩⟩
    · have h2 : (w : ℝ) ^ (1 - γ) ≤ (M : ℝ) ^ γ * (D : ℝ) ^ (-((1 - γ) / 2)) := by
        rw [← hXpow]
        exact Real.rpow_le_rpow hwpos.le hwX h1γ.le
      have h3 : (w : ℝ) = (w : ℝ) ^ (1 - γ) * (w : ℝ) ^ γ := by
        rw [← Real.rpow_add hwpos, sub_add_cancel, Real.rpow_one]
      rw [hNpow]
      calc (w : ℝ) = (w : ℝ) ^ (1 - γ) * (w : ℝ) ^ γ := h3
        _ ≤ ((M : ℝ) ^ γ * (D : ℝ) ^ (-((1 - γ) / 2))) * (w : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = _ := by ring
    · have h2 : X ^ (1 - γ) / 2 ≤ (w : ℝ) ^ (1 - γ) := by
        refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hXw h1γ.le)
        rw [Real.div_rpow (by positivity) (by norm_num)]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
          (show 1 - γ ≤ 1 by linarith)
        rwa [Real.rpow_one] at this
      have e1 : (M : ℝ) ^ (1 - γ) * (M : ℝ) ^ γ = M := by
        rw [← Real.rpow_add hMpos, sub_add_cancel, Real.rpow_one]
      have e2 : (D : ℝ) ^ (-((1 : ℝ) / 2)) * (D : ℝ) ^ (-((1 - γ) / 2))
          = (D : ℝ) ^ (-(1 - γ / 2)) := by
        rw [← Real.rpow_add hDR]; congr 1; ring
      have e3 : 1 / (D : ℝ) ≤ (D : ℝ) ^ (-(1 - γ / 2)) := by
        rw [one_div, ← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hD1 (by linarith)
      rw [hNpow]
      have h4 : (M : ℝ) ^ (1 - γ) * (X ^ (1 - γ) / 2) ≤ (M : ℝ) ^ (1 - γ) * (w : ℝ) ^ (1 - γ) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have h5 := mul_le_mul_of_nonneg_left h4
        (show 0 ≤ 2 * (D : ℝ) ^ (-((1 : ℝ) / 2)) by positivity)
      refine le_trans ?_ h5
      have e4 : 2 * (D : ℝ) ^ (-((1 : ℝ) / 2)) * ((M : ℝ) ^ (1 - γ) * (X ^ (1 - γ) / 2))
          = M * (D : ℝ) ^ (-(1 - γ / 2)) := by
        rw [hXpow, ← e2]
        linear_combination
          ((D : ℝ) ^ (-((1 : ℝ) / 2)) * (D : ℝ) ^ (-((1 - γ) / 2))) * e1
      rw [e4, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left e3 hMpos.le

/-! ### The signed entries of one block -/

/-- The entries of a block with the signs of the attaining signing. -/
def gridD (M w : ℕ) (c : ℕ → ℤ) (i : ℕ) : ℤ :=
  (∑ j ∈ range (M + 1), if i = w * j then 2 * c j else 0)
    + if i = M * w + 1 then 2 * c (M + 1) else 0

section Grid

variable {M w : ℕ} {c : ℕ → ℤ} (hw : 1 ≤ w)

include hw

lemma gridD_mul {j : ℕ} (hj : j ≤ M) : gridD M w c (w * j) = 2 * c j := by
  have h1 : w * j ≠ M * w + 1 := by
    have : w * j ≤ M * w := by rw [Nat.mul_comm M]; exact Nat.mul_le_mul_left _ hj
    omega
  unfold gridD
  rw [ite_eq_right h1, add_zero]
  rw [sum_eq_single j]
  · rw [ite_eq_left rfl]
  · intro j' _ hne
    refine ite_eq_right fun e => hne ?_
    exact (Nat.eq_of_mul_eq_mul_left (by omega) e).symm
  · exact fun h => absurd (mem_range.mpr (by omega)) h

omit hw in
lemma gridD_last : gridD M w c (M * w + 1) = 2 * c (M + 1) + 
    ∑ j ∈ range (M + 1), if M * w + 1 = w * j then 2 * c j else 0 := by
  unfold gridD
  rw [ite_eq_left rfl, add_comm]

omit hw in
lemma gridD_end : gridD M w c (M * w + 1) = 2 * c (M + 1) := by
  rw [gridD_last, sum_eq_zero, add_zero]
  intro j hj
  rw [mem_range] at hj
  refine ite_eq_right fun e => ?_
  have : w * j ≤ M * w := by rw [Nat.mul_comm M]; exact Nat.mul_le_mul_left _ (by omega)
  omega

omit hw in
lemma gridD_cases (i : ℕ) : (∃ j ≤ M, i = w * j) ∨ i = M * w + 1 ∨ gridD M w c i = 0 := by
  by_cases h1 : ∃ j ≤ M, i = w * j
  · exact Or.inl h1
  by_cases h2 : i = M * w + 1
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  unfold gridD
  rw [ite_eq_right h2, add_zero]
  exact sum_eq_zero fun j hj => ite_eq_right fun e =>
    h1 ⟨j, Nat.lt_succ_iff.mp (mem_range.mp hj), e⟩

end Grid

/-- The partial sums of the signed block. -/
lemma gridD_sum (M w : ℕ) (c : ℕ → ℤ) (n : ℕ) :
    ∑ i ∈ range n, gridD M w c i
      = (∑ j ∈ range (M + 1), if w * j < n then 2 * c j else 0)
        + if M * w + 1 < n then 2 * c (M + 1) else 0 := by
  unfold gridD
  rw [sum_add_distrib, sum_comm, sum_ite_eq']
  simp only [sum_ite_eq', mem_range]

lemma sum_step (a L : ℕ) (v : ℤ) :
    ∑ m ∈ range L, (if a < m + 1 then v else 0) = ((L - a : ℕ) : ℤ) * v := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih]
    split_ifs with h
    · rw [show L + 1 - a = (L - a) + 1 by omega]
      push_cast; ring
    · rw [show L + 1 - a = L - a by omega, add_zero]

/-- The sums of partial sums of the signed block. -/
def gridF (M w : ℕ) (c : ℕ → ℤ) (L : ℕ) : ℤ :=
  ∑ m ∈ range L, ∑ i ∈ range (m + 1), gridD M w c i

lemma gridF_eq (M w : ℕ) (c : ℕ → ℤ) (L : ℕ) :
    gridF M w c L = (∑ j ∈ range (M + 1), ((L - w * j : ℕ) : ℤ) * (2 * c j))
      + ((L - (M * w + 1) : ℕ) : ℤ) * (2 * c (M + 1)) := by
  unfold gridF
  simp only [gridD_sum]
  rw [sum_add_distrib, sum_comm]
  simp only [sum_step]

lemma gridF_bound (M w D : ℕ) (c : ℕ → ℤ) (hw : 1 ≤ w) (hD : 0 < D)
    (hsum : ∑ j ∈ range (M + 2), c j = 0) (hc : ∀ j ≤ M + 1, |(c j : ℝ)| ≤ 32 * M / D)
    (hx : ∀ k ≤ M, |xsum M c k| ≤ 56 / D) (L : ℕ) (hL : L ≤ M * w + 2) :
    |(gridF M w c L : ℝ)| ≤ 240 * ((M * w : ℕ) : ℝ) / D := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hwR : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  set N := M * w with hN
  have hMN : (M : ℝ) ≤ N := by exact_mod_cast Nat.le_mul_of_pos_right M hw
  -- below `N` the values are interpolated between grid points
  have hmain : ∀ L ≤ N, (gridF M w c L : ℝ)
      = ∑ j ∈ range (M + 1), ((L - w * j : ℕ) : ℝ) * (2 * c j) := by
    intro L hL
    rw [gridF_eq, show L - (M * w + 1) = 0 by omega]
    push_cast
    ring
  have hgrid : ∀ q ≤ M, (gridF M w c (w * q) : ℝ) = 2 * w * M * xsum M c q := by
    intro q hq
    have hqN : w * q ≤ N := by rw [hN, Nat.mul_comm M]; exact Nat.mul_le_mul_left _ hq
    rw [hmain _ hqN]
    have h1 : ∑ j ∈ range (M + 1), ((w * q - w * j : ℕ) : ℝ) * (2 * c j)
        = ∑ j ∈ range q, (2 * w) * (((q : ℝ) - j) * c j) := by
      rw [← sum_subset (range_subset_range.mpr (show q ≤ M + 1 by omega))]
      · refine sum_congr rfl fun j hj => ?_
        rw [mem_range] at hj
        rw [← Nat.mul_sub, Nat.cast_mul, Nat.cast_sub hj.le]
        ring
      · intro j _ hj
        rw [mem_range, not_lt] at hj
        rw [Nat.sub_eq_zero_of_le (Nat.mul_le_mul_left _ hj)]
        simp
    rw [h1, ← mul_sum, xsum]
    rcases Nat.eq_zero_or_pos M with h | h
    · have : q = 0 := by omega
      simp [this]
    · have : (M : ℝ) ≠ 0 := by positivity
      field_simp
  have hgridb : ∀ q ≤ M, |(gridF M w c (w * q) : ℝ)| ≤ 112 * N / D := by
    intro q hq
    rw [hgrid q hq, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hx q hq) (by positivity)).trans_eq ?_
    rw [hN]; push_cast; ring
  have hbelow : ∀ L ≤ N, |(gridF M w c L : ℝ)| ≤ 112 * N / D := by
    intro L hL
    set q := L / w with hq
    set r := L % w with hr
    have hL' : w * q + r = L := Nat.div_add_mod L w
    have hrw : r < w := Nat.mod_lt _ (by omega)
    have hqM : q ≤ M := by
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm]; exact hL
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [← hL', h0, Nat.add_zero]; exact hgridb q hqM
    have hqM' : q < M := by
      refine lt_of_le_of_ne hqM fun e => ?_
      rw [e, Nat.mul_comm, ← hN] at hL'
      omega
    set t : ℝ := (r : ℝ) / w with ht
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 := by
      rw [ht, div_le_one hwR]; exact_mod_cast hrw.le
    have hq1 : w * (q + 1) ≤ N := by
      rw [hN, Nat.mul_comm M]; exact Nat.mul_le_mul_left _ hqM'
    have key : (gridF M w c L : ℝ) = (1 - t) * gridF M w c (w * q)
        + t * gridF M w c (w * (q + 1)) := by
      rw [hmain L hL, hmain _ (by rw [hN, Nat.mul_comm M]; exact Nat.mul_le_mul_left _ hqM),
        hmain _ hq1, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have : ((L - w * j : ℕ) : ℝ)
          = (1 - t) * ((w * q - w * j : ℕ) : ℝ) + t * ((w * (q + 1) - w * j : ℕ) : ℝ) := by
        rcases lt_trichotomy j q with h | rfl | h
        · have h1 : w * j ≤ w * q := Nat.mul_le_mul_left _ h.le
          have h2 : w * (q + 1) = w * q + w := by ring
          rw [Nat.cast_sub (show w * j ≤ L by omega), Nat.cast_sub h1,
            Nat.cast_sub (show w * j ≤ w * (q + 1) by omega), ← hL', ht]
          push_cast
          field_simp
          ring
        · have h2 : w * (q + 1) = w * q + w := by ring
          rw [show L - w * q = r by omega, Nat.sub_self,
            show w * (q + 1) - w * q = w by omega, ht]
          push_cast
          field_simp
          ring
        · have h1 : w * (q + 1) ≤ w * j := Nat.mul_le_mul_left _ h
          have h2 : w * (q + 1) = w * q + w := by ring
          rw [show L - w * j = 0 by omega, show w * q - w * j = 0 by omega,
            show w * (q + 1) - w * j = 0 by omega]
          simp
      rw [this]; ring
    rw [key]
    have a := hgridb q hqM
    have b := hgridb (q + 1) hqM'
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - t by linarith), abs_of_nonneg ht0]
    have h1 := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - t by linarith)
    have h2 := mul_le_mul_of_nonneg_left b ht0
    linarith
  rcases le_or_gt L N with h | h
  · refine (hbelow L h).trans (div_le_div_of_nonneg_right ?_ hDR.le)
    exact mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)
  -- the last two sites
  set S : ℤ := ∑ j ∈ range (M + 1), c j with hS
  have hSc : S = -c (M + 1) := by
    rw [sum_range_succ, ← hS] at hsum
    omega
  have hwj : ∀ j ∈ range (M + 1), w * j ≤ N := fun j hj => by
    rw [hN, Nat.mul_comm M]
    exact Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (mem_range.mp hj))
  have hextra : ∀ e : ℕ, e ≤ 2 → gridF M w c (N + e) = gridF M w c N + e * (2 * S)
      + ((N + e - (N + 1) : ℕ) : ℤ) * (2 * c (M + 1)) := by
    intro e _
    rw [gridF_eq, gridF_eq, ← hN, show N - (N + 1) = 0 by omega, hS]
    have : ∑ j ∈ range (M + 1), ((N + e - w * j : ℕ) : ℤ) * (2 * c j)
        = ∑ j ∈ range (M + 1), (((N - w * j : ℕ) : ℤ) * (2 * c j) + e * (2 * c j)) := by
      refine sum_congr rfl fun j hj => ?_
      have := hwj j hj
      rw [show N + e - w * j = (N - w * j) + e by omega]
      push_cast; ring
    rw [this, sum_add_distrib, mul_sum, mul_sum]
    push_cast
    ring
  have hcl := hc (M + 1) le_rfl
  have hbound : 112 * (N : ℝ) / D + 4 * (32 * M / D) ≤ 240 * N / D := by
    have e : 112 * (N : ℝ) / D + 4 * (32 * M / D) = (112 * N + 128 * M) / D := by ring
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hDR.le
  obtain ⟨e, he1, he2, rfl⟩ : ∃ e, 1 ≤ e ∧ e ≤ 2 ∧ L = N + e := ⟨L - N, by omega, by omega, by omega⟩
  have hval : gridF M w c (N + e) = gridF M w c N - 2 * c (M + 1) * (if e = 1 then 1 else 1) := by
    rw [hextra e he2, hSc]
    rcases (show e = 1 ∨ e = 2 by omega) with rfl | rfl
    · rw [show N + 1 - (N + 1) = 0 by omega]; push_cast; ring
    · rw [show N + 2 - (N + 1) = 1 by omega]; push_cast; ring
  rw [ite_self, mul_one] at hval
  rw [hval]
  push_cast
  have a := hbelow N le_rfl
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_two]
  have h0 : (0 : ℝ) ≤ 32 * M / D := by positivity
  linarith

/-! ### The sequence -/

/-- The levels chosen one after another, each far beyond the previous one. -/
noncomputable def levels (γ : ℝ) (h : ∀ D L, 10 ≤ D → Nonempty (Level γ D L)) :
    (k : ℕ) → Σ L, Level γ (k + 10) L
  | 0 => ⟨4, Classical.choice (h 10 4 le_rfl)⟩
  | k + 1 =>
    ⟨4 * ((levels γ h k).2.M * (levels γ h k).2.w),
      Classical.choice (h (k + 11) _ (by omega))⟩

/-- **The construction of §5.**  For `0 ≤ γ < 1` there is a sequence of natural numbers, glued from
blocks, whose finite signed Cesàro limits are exactly the even integers;
its terms are `o(j ^ (1 - γ))`.  For `γ = 0` every term at a positive index is positive.  For
`γ > 0` the next positive term after a positive term at `j` comes within `o(j ^ γ)` steps. -/
theorem full_range (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∃ B : Blocks, cesaroAttainable B.rseq = evenIntegers ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, (B.seq j : ℝ) ≤ ε * (j : ℝ) ^ (1 - γ)) ∧
      (γ = 0 → ∀ j, 0 < j → B.seq j ≠ 0) ∧
      (0 < γ → ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop, B.seq j ≠ 0 →
        ∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ (j' : ℝ) - j ≤ ε * (j : ℝ) ^ γ) := by
  have hex : ∀ D L, 10 ≤ D → Nonempty (Level γ D L) := fun D L hD =>
    exists_level γ h0 h1 D L hD
  set lv : (k : ℕ) → Level γ (k + 10) (levels γ hex k).1 := fun k => (levels γ hex k).2 with hlv
  set M : ℕ → ℕ := fun k => (lv k).M with hM
  set w : ℕ → ℕ := fun k => (lv k).w with hw
  set c : ℕ → ℕ → ℤ := fun k => (lv k).c with hc
  set N : ℕ → ℕ := fun k => M k * w k with hN
  have hw1 : ∀ k, 1 ≤ w k := fun k => (lv k).w_pos
  have hMN : ∀ k, M k ≤ N k := fun k => Nat.le_mul_of_pos_right _ (hw1 k)
  have hM4 : 4 ≤ M 0 := (lv 0).le_M
  have hgrow : ∀ k, 4 * N k ≤ N (k + 1) := fun k => ((lv (k + 1)).le_M).trans (hMN (k + 1))
  have hNeven : ∀ k, Even (N k) := fun k => (lv k).M_even.mul_right _
  let B : Blocks :=
    { N := N
      len := fun k => N k + 2
      b := fun k i => (gridD (M k) (w k) (c k) i).natAbs
      N_even := hNeven
      len_even := fun k => (hNeven k).add even_two
      N_zero := hM4.trans (hMN 0)
      growth := hgrow
      le_len := fun k => Nat.le_add_right _ _
      len_le := fun k => le_rfl }
  have hBN : ∀ k, B.N k = N k := fun _ => rfl
  have hBlen : ∀ k, B.len k = N k + 2 := fun _ => rfl
  have hBb : ∀ k i, B.b k i = (gridD (M k) (w k) (c k) i).natAbs := fun _ _ => rfl
  have hDtend : Tendsto (fun k : ℕ => ((k + 10 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 10)
  have hDpos : ∀ k : ℕ, (0 : ℝ) < ((k + 10 : ℕ) : ℝ) := fun k => by positivity
  -- exclusion
  have hexcl : ∀ t ∈ cesaroAttainable B.rseq, t ∈ evenIntegers := by
    intro t ht
    set sg : ℕ → ℕ → ℤ := fun k j => if 0 ≤ c k j then 1 else -1 with hsg
    set ev : ℕ → ℕ → ℤ := fun k j =>
      2 * (sg k j * (c k j - round ((j : ℝ) * c k j / M k))) with hev
    set e : ℕ → ℕ → ℤ := fun k i =>
      ∑ j ∈ range (M k), if i = w k * j then ev k j else 0 with he
    have habs : ∀ k j, |(c k j : ℝ)| = sg k j * c k j := by
      intro k j
      simp only [hsg]
      split_ifs with h
      · rw [abs_of_nonneg (by exact_mod_cast h)]; simp
      · rw [abs_of_neg (by exact_mod_cast not_le.mp h)]; simp
    have hsg1 : ∀ k j, |(sg k j : ℝ)| = 1 := by
      intro k j; simp only [hsg]; split_ifs <;> simp
    refine B.limit_even (fun k => even_sum _ fun i _ => ?_) (fun _ => 1) (fun _ => 1)
      (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => by norm_num) e (fun k => even_sum _ fun i _ => ?_)
      (fun k => 2 / ((k + 10 : ℕ) : ℝ)) (tendsto_const_nhds.div_atTop hDtend) (fun k => ?_) ht
    · rw [hBb, Int.natAbs_even]
      unfold gridD
      refine (even_sum _ fun j _ => ?_).add ?_
      · split_ifs
        · exact even_two_mul _
        · exact Even.zero
      · split_ifs
        · exact even_two_mul _
        · exact Even.zero
    · simp only [he]
      refine even_sum _ fun j _ => ?_
      split_ifs
      · exact even_two_mul _
      · exact Even.zero
    · have hwk : 0 < w k := hw1 k
      have hsub : (range (M k)).image (fun j => w k * j) ⊆ range (B.len k) := by
        intro i hi
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
        rw [mem_range] at hj ⊢
        have : w k * j ≤ M k * w k := by rw [Nat.mul_comm (M k)]; exact Nat.mul_le_mul_left _ hj.le
        rw [hBlen]
        simp only [hN]
        omega
      have hinj : ∀ a ∈ range (M k), ∀ b ∈ range (M k), w k * a = w k * b → a = b :=
        fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hwk h
      rw [← sum_subset hsub, sum_image hinj]
      · have h2 : ∀ j ∈ range (M k),
            |(B.b k (w k * j) : ℝ) * clip (1 - 1 * ((w k * j : ℕ) : ℝ) / B.N k) - e k (w k * j)|
              = 2 * err (M k) (c k) j := by
          intro j hj
          rw [mem_range] at hj
          have hMpos : (0 : ℝ) < M k := by exact_mod_cast (show 0 < M k by omega)
          have hwR : (0 : ℝ) < w k := by exact_mod_cast hwk
          have hclip : clip (1 - 1 * ((w k * j : ℕ) : ℝ) / B.N k) = 1 - (j : ℝ) / M k := by
            have e1 : 1 * ((w k * j : ℕ) : ℝ) / B.N k = (j : ℝ) / M k := by
              rw [hBN]; simp only [hN]; push_cast; field_simp
            have h3 : (j : ℝ) / M k ≤ 1 := (div_le_one hMpos).mpr (by exact_mod_cast hj.le)
            have h4 : (0 : ℝ) ≤ (j : ℝ) / M k := by positivity
            rw [e1]; exact clip_of_mem (by linarith) (by linarith)
          have hb : (B.b k (w k * j) : ℝ) = 2 * |(c k j : ℝ)| := by
            rw [hBb, gridD_mul (hw1 k) hj.le, Nat.cast_natAbs]
            push_cast
            rw [abs_mul, abs_two]
          have he' : e k (w k * j) = ev k j := by
            simp only [he]
            rw [sum_eq_single j]
            · rw [ite_eq_left rfl]
            · intro j' _ hne
              exact ite_eq_right fun h => hne (Nat.eq_of_mul_eq_mul_left hwk h).symm
            · exact fun h => absurd (mem_range.mpr hj) h
          have e2 : 2 * |(c k j : ℝ)| * (1 - (j : ℝ) / M k) - (ev k j : ℝ)
              = -(2 * ((sg k j : ℝ) * ((j : ℝ) * c k j / M k
                  - round ((j : ℝ) * c k j / M k)))) := by
            rw [habs]; simp only [hev]; push_cast; ring
          rw [hclip, hb, he', e2, abs_neg, abs_mul, abs_mul, abs_two, hsg1, one_mul, err]
        rw [sum_congr rfl h2, ← mul_sum, div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (lv k).err_le two_pos.le
      · intro i hi hnot
        have he0 : e k i = 0 := by
          simp only [he]
          refine sum_eq_zero fun j hj => ite_eq_right fun h => hnot ?_
          exact mem_image.mpr ⟨j, hj, h.symm⟩
        have hb0 : (B.b k i : ℝ) * clip (1 - 1 * (i : ℝ) / B.N k) = 0 := by
          have hNpos : (0 : ℝ) < B.N k := by
            exact_mod_cast (show 0 < B.N k by have := B.four_le k; omega)
          have hz : (B.N k : ℝ) ≤ i → clip (1 - 1 * (i : ℝ) / B.N k) = 0 := by
            intro h
            refine clip_of_nonpos ?_
            rw [one_mul, sub_nonpos, le_div_iff₀ hNpos, one_mul]
            exact h
          rcases gridD_cases (M := M k) (w := w k) (c := c k) i with ⟨j, hj, h⟩ | h | h
          · have hj' : j = M k := by
              refine le_antisymm hj (not_lt.mp fun hlt => hnot ?_)
              exact mem_image.mpr ⟨j, mem_range.mpr hlt, h.symm⟩
            rw [hz, mul_zero]
            rw [hBN, h, hj', Nat.mul_comm]
          · rw [hz, mul_zero]
            rw [hBN, h]; exact_mod_cast Nat.le_succ _
          · rw [hBb, h]; simp
        rw [hb0, he0, Int.cast_zero, sub_zero, abs_zero]
  -- attainment
  have hatt : ∀ z : ℤ, 2 * (z : ℝ) ∈ cesaroAttainable B.rseq := by
    intro z
    set η : ℕ → ℕ → ℝ := fun k i => if gridD (M k) (w k) (c k) i < 0 then -1 else 1 with hη
    have hηb : ∀ k i, η k i * (B.b k i : ℝ) = (gridD (M k) (w k) (c k) i : ℝ) := by
      intro k i
      rw [hBb, Nat.cast_natAbs]
      simp only [hη]
      split_ifs with h
      · rw [abs_of_neg h]; push_cast; ring
      · rw [abs_of_nonneg (not_lt.mp h), one_mul]
    have hbs : ∀ k m, B.blockSum η k m = ((∑ i ∈ range m, gridD (M k) (w k) (c k) i : ℤ) : ℝ) := by
      intro k m
      rw [Blocks.blockSum, Int.cast_sum]
      exact sum_congr rfl fun i _ => hηb k i
    refine B.attain η (fun k i => ?_) (fun k => ?_)
      (fun k => 240 * (N k : ℝ) / ((k + 10 : ℕ) : ℝ)) (fun k L hL => ?_) ?_ z
    · simp only [hη]; split_ifs <;> simp
    · rw [hbs, Int.cast_eq_zero, hBlen, gridD_sum]
      have hsum := (lv k).c_sum
      change ∑ j ∈ range (M k + 2), c k j = 0 at hsum
      have h1 : ∀ j ∈ range (M k + 1), (if w k * j < N k + 2 then 2 * c k j else 0)
          = 2 * c k j := by
        intro j hj
        refine ite_eq_left ?_
        have : w k * j ≤ M k * w k := by
          rw [Nat.mul_comm (M k)]
          exact Nat.mul_le_mul_left _ (Nat.lt_succ_iff.mp (mem_range.mp hj))
        simp only [hN]; omega
      rw [sum_congr rfl h1, ite_eq_left (show M k * w k + 1 < N k + 2 by simp only [hN]; omega),
        ← mul_sum, ← mul_add, ← sum_range_succ, hsum, mul_zero]
    · have h := gridF_bound (M k) (w k) (k + 10) (c k) (hw1 k) (by omega) (lv k).c_sum
        (lv k).c_le (lv k).x_le L (by rw [hBlen] at hL; exact hL)
      refine le_trans (le_of_eq ?_) h
      rw [gridF, Int.cast_sum]
      congr 1
      exact sum_congr rfl fun m _ => hbs k (m + 1)
    · have : (fun k => 240 * (N k : ℝ) / ((k + 10 : ℕ) : ℝ) / (B.N k : ℝ))
          = fun k => 240 / ((k + 10 : ℕ) : ℝ) := by
        funext k
        have : (N k : ℝ) ≠ 0 := by
          exact_mod_cast (show N k ≠ 0 by have := B.four_le k; rw [hBN] at this; omega)
        rw [hBN]; field_simp
      rw [this]
      exact tendsto_const_nhds.div_atTop hDtend
  have hSC : cesaroAttainable B.rseq = evenIntegers :=
    Set.Subset.antisymm hexcl (by rintro _ ⟨z, rfl⟩; exact hatt z)
  -- positions inside blocks
  have hpos : ∀ k j, j ≤ M k → B.seq (N k + 1 + w k * j) ≠ 0 := by
    intro k j hj
    have h2 : w k * j ≤ M k * w k := by rw [Nat.mul_comm (M k)]; exact Nat.mul_le_mul_left _ hj
    have h3 := B.seq_block (k := k) (i := w k * j) (by rw [hBlen]; simp only [hN]; omega)
    rw [hBN] at h3
    rw [h3, hBb, gridD_mul (hw1 k) hj, Int.natAbs_ne_zero]
    exact mul_ne_zero two_ne_zero ((lv k).c_ne j (by change j ≤ M k + 1; omega))
  have hposlast : ∀ k, B.seq (N k + 1 + (N k + 1)) ≠ 0 := by
    intro k
    have h3 := B.seq_block (k := k) (i := N k + 1) (by rw [hBlen]; omega)
    rw [hBN] at h3
    rw [h3, hBb, show N k + 1 = M k * w k + 1 from rfl, gridD_end, Int.natAbs_ne_zero]
    exact mul_ne_zero two_ne_zero ((lv k).c_ne _ le_rfl)
  -- the next positive term
  have hnext : ∀ j, 0 < j → B.seq j ≠ 0 →
      (∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ j' = j + 1) ∨
      ∃ k, B.Mem k j ∧ ∃ j', j < j' ∧ B.seq j' ≠ 0 ∧ j' ≤ j + w k := by
    intro j hj0 hj
    by_cases hmem : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hmem
      have hk' := hk
      unfold Blocks.Mem at hk'
      rw [hBN, hBlen] at hk'
      obtain ⟨i, rfl⟩ : ∃ i, j = N k + 1 + i := ⟨j - N k - 1, by omega⟩
      have hb : gridD (M k) (w k) (c k) i ≠ 0 := by
        have h3 := B.seq_block (k := k) (i := i) (by rw [hBlen]; omega)
        rw [hBN] at h3
        rw [h3, hBb, Int.natAbs_ne_zero] at hj
        exact hj
      rcases gridD_cases (M := M k) (w := w k) (c := c k) i with ⟨l, hl, h⟩ | h | h
      · rcases hl.eq_or_lt with hl' | hl'
        · have hiN : i = N k := by rw [h, hl', Nat.mul_comm]
          refine Or.inl ⟨N k + 1 + (N k + 1), by omega, hposlast k, by omega⟩
        · refine Or.inr ⟨k, hk, N k + 1 + w k * (l + 1), ?_, hpos k _ hl', ?_⟩
          · have h2 : w k * (l + 1) = w k * l + w k := by ring
            have := hw1 k
            omega
          · have h2 : w k * (l + 1) = w k * l + w k := by ring
            omega
      · have h' : i = N k + 1 := h
        have h4 := B.end_add_four k
        simp only [hBN, hBlen] at h4
        have hunit : B.seq (N k + 1 + i + 1) = 1 :=
          B.seq_unit (by omega) (B.not_mem_of_between (k := k)
            (by simp only [hBN, hBlen]; omega) (by simp only [hBN]; omega))
        exact Or.inl ⟨_, Nat.lt_succ_self _, by rw [hunit]; norm_num, rfl⟩
      · exact absurd h hb
    · have hout : ∀ k, ¬ B.Mem k j := fun k hk => hmem ⟨k, hk⟩
      refine Or.inl ⟨j + 1, Nat.lt_succ_self _, ?_, rfl⟩
      by_cases hstart : ∃ k, j = N k
      · obtain ⟨k, hk⟩ := hstart
        have h := hpos k 0 (Nat.zero_le _)
        rwa [Nat.mul_zero, Nat.add_zero, ← hk] at h
      · have hnot : ∀ k, ¬ B.Mem k (j + 1) := by
          intro k hk
          have h2 := hout k
          unfold Blocks.Mem at hk h2
          exact hstart ⟨k, by rw [← hBN]; omega⟩
        rw [B.seq_unit (by omega) hnot]; norm_num
  -- beyond a given block the levels are as large as we wish
  have hlater : ∀ (k0 k j : ℕ), N k0 + N k0 + 2 < j → B.Mem k j → k0 < k := by
    intro k0 k j hj hk
    unfold Blocks.Mem at hk
    rw [hBN, hBlen] at hk
    refine not_le.mp fun h => ?_
    have := B.strictMono_N.monotone h
    rw [hBN, hBN] at this
    omega
  refine ⟨B, hSC, fun ε hε => ?_, fun hγ j hj => ?_, fun hγ ε hε => ?_⟩
  · have hD : ∀ᶠ k : ℕ in atTop, 128 * ((k + 10 : ℕ) : ℝ) ^ (-((1 : ℝ) / 2)) ≤ ε := by
      have h := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
        hDtend).const_mul 128
      rw [mul_zero] at h
      exact (h.eventually (gt_mem_nhds hε)).mono fun k hk => hk.le
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp hD
    have h1γ : 0 < 1 - γ := by linarith
    have hunit : ∀ᶠ j : ℕ in atTop, (1 : ℝ) ≤ ε * (j : ℝ) ^ (1 - γ) :=
      (((tendsto_rpow_atTop h1γ).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hε).eventually_ge_atTop 1
    filter_upwards [hunit, eventually_gt_atTop (N k0 + N k0 + 2)] with j h1' h2
    by_cases hmem : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hmem
      have hkk := hlater k0 k j h2 hk
      have hk' := hk
      unfold Blocks.Mem at hk'
      rw [hBN] at hk'
      have hval : (B.seq j : ℝ) ≤ 64 * ((M k : ℝ) / ((k + 10 : ℕ) : ℝ)) := by
        rw [B.seq_mem hk, hBb, Nat.cast_natAbs]
        set i := j - B.N k - 1
        have hcb : ∀ l ≤ M k + 1, |((2 * c k l : ℤ) : ℝ)| ≤ 64 * ((M k : ℝ) / ((k + 10 : ℕ) : ℝ)) := by
          intro l hl
          have h := (lv k).c_le l hl
          change |(c k l : ℝ)| ≤ 32 * (M k : ℝ) / ((k + 10 : ℕ) : ℝ) at h
          rw [mul_div_assoc] at h
          push_cast at h ⊢
          rw [abs_mul, abs_two]
          linarith
        rcases gridD_cases (M := M k) (w := w k) (c := c k) i with ⟨l, hl, h⟩ | h | h
        · rw [h, gridD_mul (hw1 k) hl, Int.cast_abs]
          exact hcb l (by omega)
        · rw [h, gridD_end, Int.cast_abs]
          exact hcb _ le_rfl
        · rw [h, abs_zero, Int.cast_zero]; positivity
      have hsmall := (lv k).c_small
      change (M k : ℝ) / ((k + 10 : ℕ) : ℝ)
        ≤ 2 * ((k + 10 : ℕ) : ℝ) ^ (-((1 : ℝ) / 2)) * (N k : ℝ) ^ (1 - γ) at hsmall
      have hNj : (N k : ℝ) ^ (1 - γ) ≤ (j : ℝ) ^ (1 - γ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hk'.1.le) h1γ.le
      have h3 := mul_le_mul_of_nonneg_left hNj
        (show 0 ≤ 2 * ((k + 10 : ℕ) : ℝ) ^ (-((1 : ℝ) / 2)) by positivity)
      have h4 := mul_le_mul_of_nonneg_right (hk0 k hkk.le)
        (show 0 ≤ (j : ℝ) ^ (1 - γ) by positivity)
      linarith
    · rw [B.seq_unit (by omega) fun k hk => hmem ⟨k, hk⟩, Nat.cast_one]
      exact h1'
  · by_cases hmem : ∃ k, B.Mem k j
    · obtain ⟨k, hk⟩ := hmem
      have hk' := hk
      unfold Blocks.Mem at hk'
      rw [hBN, hBlen] at hk'
      have hwk : w k = 1 := (lv k).w_zero hγ
      have hNM : N k = M k := by simp only [hN, hwk, Nat.mul_one]
      obtain ⟨i, rfl⟩ : ∃ i, j = N k + 1 + i := ⟨j - N k - 1, by omega⟩
      rcases (show i ≤ M k ∨ i = N k + 1 by omega) with h | h
      · have := hpos k i h
        rwa [hwk, Nat.one_mul] at this
      · rw [h]; exact hposlast k
    · rw [B.seq_unit (by omega) fun k hk => hmem ⟨k, hk⟩]; norm_num
  · have h1γ : 0 < (1 - γ) / 2 := by linarith
    have hD : ∀ᶠ k : ℕ in atTop, ((k + 10 : ℕ) : ℝ) ^ (-((1 - γ) / 2)) ≤ ε := by
      have h := (tendsto_rpow_neg_atTop h1γ).comp hDtend
      exact (h.eventually (gt_mem_nhds hε)).mono fun k hk => hk.le
    obtain ⟨k0, hk0⟩ := eventually_atTop.mp hD
    have hunit : ∀ᶠ j : ℕ in atTop, (1 : ℝ) ≤ ε * (j : ℝ) ^ γ :=
      (((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        hε).eventually_ge_atTop 1
    filter_upwards [hunit, eventually_gt_atTop (N k0 + N k0 + 2)] with j h1' h2 hj
    rcases hnext j (by omega) hj with ⟨j', a, b, e⟩ | ⟨k, hkj, j', a, b, e⟩
    · refine ⟨j', a, b, ?_⟩
      rw [e]; push_cast; linarith
    · refine ⟨j', a, b, ?_⟩
      have hkk : k0 ≤ k := (hlater k0 k j h2 hkj).le
      have hwle := (lv k).w_le hγ
      change (w k : ℝ) ≤ ((k + 10 : ℕ) : ℝ) ^ (-((1 - γ) / 2)) * (N k : ℝ) ^ γ at hwle
      have h3 : (N k : ℝ) ^ γ ≤ (j : ℝ) ^ γ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by
          have := hkj.1; rw [hBN] at this; exact_mod_cast this.le) hγ.le
      have h4 := mul_le_mul (hk0 k hkk) h3 (by positivity) hε.le
      have h5 : (j' : ℝ) ≤ j + w k := by exact_mod_cast e
      linarith

end ErdosHananiSignedCesaro
