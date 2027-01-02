-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksRectangularTableaux.Initial
import Conjectures.BksRectangularTableaux.Finite
import Conjectures.BksRectangularTableaux.Integral

/-!
# Billey–Konvalinka–Swanson Conjecture 8.3(1) for rectangles

Formalization of `results/bks-rectangular-tableaux`.  Let `λ` be the rectangle with `d` rows and
`L` columns, `n = d L`.  Standard tableaux are bijective fillings by `1, …, n` increasing along rows
and columns (`BksSkewNormality.tabs`), and the major index sums the labels `i` for which `i + 1`
lies in a strictly lower row (`BksSkewNormality.major`).  `count d L k` is the number of tableaux
with major index `minMaj d L + k`, where `minMaj d L = ∑ (i - 1) λ_i` is the minimum.

Proved unconditionally:
* (R1), symmetry `f_k = f_{D-k}` with `D = n (d - 1) (L - 1) / 2`, and `f_0 = 1, f_1 = 0, f_2 = 1`;
* the initial comparisons `f_{k-1} ≤ f_k` for `2 ≤ k ≤ max d L` (colored partition injection);
* the full statement for every rectangle of area `31 ≤ n ≤ 150` (kernel-checked computation);
* the reduction (R2): a tilt with mean `k - 1/2` exists and a positive integral gives `f_{k-1} < f_k`.

The remaining comparisons `max d L < k ≤ ⌊D/2⌋` for areas `151 ≤ n` rest on five claims of the
written proof, stated below as explicit hypotheses (two exact computations, the central estimate,
the prefix bound on the tilt and the tail estimate).  `near_unimodal_of_claims` derives the
conjecture from them.
-/

namespace BksRectangularTableaux

open BksSkewNormality

/-- The conclusion of Conjecture 8.3(1) for the `d × L` rectangle: the shifted counts are symmetric,
begin `1, 0, 1` and increase weakly from index `1` to the middle. -/
def NearUnimodalAt (d L : ℕ) : Prop :=
  (∀ k ≤ topDeg d L, count d L k = count d L (topDeg d L - k)) ∧
    count d L 0 = 1 ∧ count d L 1 = 0 ∧ count d L 2 = 1 ∧
    ∀ k, 2 ≤ k → k ≤ topDeg d L / 2 → count d L (k - 1) ≤ count d L k

/-! ## The claims of the written proof that are not formalized -/

/-- `τ_d = min((d - 1)/80, 1/7)`. -/
noncomputable def tau (d : ℕ) : ℝ := min (((d : ℝ) - 1) / 80) (1 / 7)

/-- `K_d = ⌈10560 / (d - 1)⌉` for `d ≤ 12` and `830` otherwise. -/
def cutoff (d : ℕ) : ℕ := if d ≤ 12 then (10560 + d - 2) / (d - 1) else 830

/-- `check_rectangles.cpp` for the areas `151 ≤ n ≤ 1023` (areas up to 150 are proved in Lean),
restricted to the comparisons not covered by the initial injection. -/
def FiniteRangeClaim : Prop :=
  ∀ d L k : ℕ, 2 ≤ d → d ≤ L → 150 < d * L → d * L ≤ 1023 → L < k → k ≤ topDeg d L / 2 →
    count d L (k - 1) ≤ count d L k

/-- `CENTRAL-ARCS.md` with `OUTER-ARCS.md` and `check_center.py`: for `n ≥ 1024` and a tilt with
`s = n t ≤ 8`, the integral (R2) is positive. -/
def CentralClaim : Prop :=
  ∀ d L k : ℕ, 2 ≤ d → d ≤ L → 1024 ≤ d * L → L < k → k ≤ topDeg d L / 2 →
    ∀ t : ℝ, 0 < t → mean d L t = k - 1 / 2 → ((d * L : ℕ) : ℝ) * t ≤ 8 →
      0 < (tiltIntegral d L k t).re

/-- The first lemma of `TAILS.md`: a tilt `t > τ_d` forces `k ≤ K_d`. -/
def PrefixTiltClaim : Prop :=
  ∀ d L k : ℕ, 2 ≤ d → d ≤ L → 1024 ≤ d * L → L < k → k ≤ topDeg d L / 2 →
    ∀ t : ℝ, 0 < t → mean d L t = k - 1 / 2 → 8 < ((d * L : ℕ) : ℝ) * t → tau d < t →
      k ≤ cutoff d

/-- `check_prefix.cpp`: the comparisons `L < k ≤ K_d` for areas `n ≥ 1024`. -/
def PrefixClaim : Prop :=
  ∀ d L k : ℕ, 2 ≤ d → d ≤ L → 1024 ≤ d * L → L < k → k ≤ cutoff d →
    count d L (k - 1) ≤ count d L k

/-- `TAILS.md` with `SHORT-ROWS.md`, `LONG-ROWS.md` and `check_tail.py`: for `n ≥ 1024`,
`s = n t > 8` and `t ≤ τ_d`, the integral (R2) is positive. -/
def TailClaim : Prop :=
  ∀ d L k : ℕ, 2 ≤ d → d ≤ L → 1024 ≤ d * L → L < k → k ≤ topDeg d L / 2 →
    ∀ t : ℝ, 0 < t → mean d L t = k - 1 / 2 → 8 < ((d * L : ℕ) : ℝ) * t → t ≤ tau d →
      0 < (tiltIntegral d L k t).re

/-! ## Assembly -/

lemma topDeg_comm (d L : ℕ) : topDeg d L = topDeg L d := by
  unfold topDeg; ring_nf

/-- Every comparison for `2 ≤ d ≤ L`, area above 30, from the claims. -/
lemma mono_of_claims (hF : FiniteRangeClaim) (hC : CentralClaim) (hPT : PrefixTiltClaim)
    (hP : PrefixClaim) (hT : TailClaim) {d L : ℕ} (hd : 2 ≤ d) (hdL : d ≤ L) (hn : 30 < d * L)
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k ≤ topDeg d L / 2) : count d L (k - 1) ≤ count d L k := by
  by_cases hkL : k ≤ L
  · exact count_mono_initial (by omega) (by omega) hk2 hkL
  push Not at hkL
  by_cases h150 : d * L ≤ 150
  · exact check_sound (by omega) (by omega) (check_small hd hdL (by omega) h150) hk2 hk
  push Not at h150
  by_cases h1023 : d * L ≤ 1023
  · exact hF d L k hd hdL h150 h1023 hkL hk
  push Not at h1023
  obtain ⟨t, ht, hmean⟩ := exists_tilt (by omega) (by omega) (by omega : 1 ≤ k) hk
  by_cases hs : ((d * L : ℕ) : ℝ) * t ≤ 8
  · exact (count_lt_of_tiltIntegral_pos (by omega) (by omega) (by omega) ht
      (hC d L k hd hdL h1023 hkL hk t ht hmean hs)).le
  push Not at hs
  by_cases hτ : t ≤ tau d
  · exact (count_lt_of_tiltIntegral_pos (by omega) (by omega) (by omega) ht
      (hT d L k hd hdL h1023 hkL hk t ht hmean hs hτ)).le
  push Not at hτ
  exact hP d L k hd hdL h1023 hkL (hPT d L k hd hdL h1023 hkL hk t ht hmean hs hτ)

/-- The unconditional part: symmetry, the first three coefficients and the initial comparisons up
to the longer side, for every rectangle with both sides at least two. -/
theorem rect_facts {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) :
    (∀ k ≤ topDeg d L, count d L k = count d L (topDeg d L - k)) ∧
      count d L 0 = 1 ∧ count d L 1 = 0 ∧ count d L 2 = 1 ∧
      ∀ k, 2 ≤ k → k ≤ max d L → count d L (k - 1) ≤ count d L k :=
  ⟨fun _ hk => count_symm (by omega) (by omega) hk, count_zero d L, (count_one_two hd hL).1,
    (count_one_two hd hL).2, fun _ hk2 hk => count_mono_initial_max (by omega) (by omega) hk2 hk⟩

lemma near_unimodal_of_mono {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L)
    (hmono : ∀ k, 2 ≤ k → k ≤ topDeg d L / 2 → count d L (k - 1) ≤ count d L k) :
    NearUnimodalAt d L :=
  ⟨(rect_facts hd hL).1, count_zero d L, (count_one_two hd hL).1, (count_one_two hd hL).2, hmono⟩

/-- Conjecture 8.3(1), unconditionally, for every rectangle of area between 31 and 150. -/
theorem near_unimodal_small {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hn : 30 < d * L)
    (h150 : d * L ≤ 150) : NearUnimodalAt d L := by
  refine near_unimodal_of_mono hd hL fun k hk2 hk => ?_
  rcases le_total d L with h | h
  · exact check_sound (by omega) (by omega) (check_small hd h (by omega) h150) hk2 hk
  · rw [count_comm (d := d) (L := L) (by omega) (by omega) k,
      count_comm (d := d) (L := L) (by omega) (by omega) (k - 1)]
    rw [topDeg_comm] at hk
    exact check_sound (by omega) (by omega)
      (check_small hL h (by rw [mul_comm]; omega) (by rw [mul_comm]; omega)) hk2 hk

/-- **Conjecture 8.3(1)** of Billey, Konvalinka and Swanson, from the five unformalized claims of
the written proof: every rectangle with at least two rows, at least two columns and more than 30
cells has near-unimodal major-index counts. -/
theorem near_unimodal_of_claims (hF : FiniteRangeClaim) (hC : CentralClaim)
    (hPT : PrefixTiltClaim) (hP : PrefixClaim) (hT : TailClaim) {d L : ℕ} (hd : 2 ≤ d)
    (hL : 2 ≤ L) (hn : 30 < d * L) : NearUnimodalAt d L := by
  refine near_unimodal_of_mono hd hL fun k hk2 hk => ?_
  rcases le_total d L with h | h
  · exact mono_of_claims hF hC hPT hP hT hd h hn hk2 hk
  · rw [count_comm (d := d) (L := L) (by omega) (by omega) k,
      count_comm (d := d) (L := L) (by omega) (by omega) (k - 1)]
    rw [topDeg_comm] at hk
    exact mono_of_claims hF hC hPT hP hT hL h (by rw [mul_comm]; omega) hk2 hk

/-- The counts are not unimodal (the dip `1, 0, 1`). -/
theorem not_unimodal {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) :
    ¬ ∃ m, (∀ i < m, count d L i ≤ count d L (i + 1)) ∧ (∀ i, m ≤ i → count d L (i + 1) ≤ count d L i) := by
  rintro ⟨m, h1, h2⟩
  have c0 := count_zero d L
  obtain ⟨c1, c2⟩ := count_one_two hd hL
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have h := h2 1 (by omega)
    rw [show 1 + 1 = 2 from rfl, c1, c2] at h
    omega
  · have h := h1 0 hm
    rw [zero_add, c0, c1] at h
    omega

/-! ## MacMahon's `q`-Catalan numbers -/

/-- The two-row case: if `C ∏_{j=2}^{L} (1 - q^j) = ∏_{j=2}^{L} (1 - q^{L+j})` (MacMahon's `q`-Catalan
polynomial `C_L(q)`), then `C` is the shifted major-index polynomial of the `2 × L` rectangle. -/
theorem qCatalan_eq {L : ℕ} (hL : 1 ≤ L) {C : Polynomial ℤ}
    (hC : C * ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (j + 2)) =
      ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (L + j + 2))) :
    C = shifted 2 L := by
  have h := shifted_mul_denProd (by norm_num : 1 ≤ 2) hL
  have hden : denProd 2 L = ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (j + 2)) := by
    rw [denProd, Finset.prod_product]; simp
  have hnum : numProd 2 L = ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (L + j + 2)) := by
    rw [numProd]; simp only [show 2 - 1 = 1 from rfl, one_mul]
    exact Finset.prod_congr rfl fun j _ => by ring_nf
  rw [hden, hnum, ← hC] at h
  exact (mul_right_cancel₀ (by rw [← hden]; exact denProd_ne_zero 2 L) h).symm

/-- A statement implying Conjecture 4.1 of Chen, Wang and Wang (see `cww41_of_claims`) for MacMahon's `q`-Catalan polynomials of index `L ≥ 16`,
from the same claims: the coefficients are symmetric, begin `1, 0, 1` and increase weakly to the
middle.  For `16 ≤ L ≤ 75` no claim is needed (`qCatalan_small`). -/
theorem qCatalan_of_claims (hF : FiniteRangeClaim) (hC : CentralClaim) (hPT : PrefixTiltClaim)
    (hP : PrefixClaim) (hT : TailClaim) {L : ℕ} (hL : 16 ≤ L) {C : Polynomial ℤ}
    (hCat : C * ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (j + 2)) =
      ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (L + j + 2))) :
    (∀ k ≤ L * (L - 1), C.coeff k = C.coeff (L * (L - 1) - k)) ∧
      C.coeff 0 = 1 ∧ C.coeff 1 = 0 ∧ C.coeff 2 = 1 ∧
      ∀ k, 2 ≤ k → k ≤ L * (L - 1) / 2 → C.coeff (k - 1) ≤ C.coeff k := by
  have hD : topDeg 2 L = L * (L - 1) := by
    unfold topDeg
    rw [show 2 * L * ((2 - 1) * (L - 1)) = L * (L - 1) * 2 by
      rw [show 2 - 1 = 1 from rfl]; ring, Nat.mul_div_cancel _ (by norm_num)]
  rw [qCatalan_eq (L := L) (by omega) hCat]
  obtain ⟨h1, h2, h3, h4, h5⟩ := near_unimodal_of_claims hF hC hPT hP hT (L := L) (le_refl 2)
    (by omega) (by omega)
  rw [hD] at h1 h5
  simp only [coeff_shifted]
  refine ⟨fun k hk => by rw [h1 k hk], by rw [h2]; rfl, by rw [h3]; rfl, by rw [h4]; rfl,
    fun k hk2 hk => by exact_mod_cast h5 k hk2 hk⟩

/-- The `q`-Catalan statement for `16 ≤ L ≤ 75`, unconditionally. -/
theorem qCatalan_small {L : ℕ} (hL : 16 ≤ L) (hL75 : L ≤ 75) {C : Polynomial ℤ}
    (hCat : C * ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (j + 2)) =
      ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (L + j + 2))) :
    ∀ k, 2 ≤ k → k ≤ L * (L - 1) / 2 → C.coeff (k - 1) ≤ C.coeff k := by
  have hD : topDeg 2 L = L * (L - 1) := by
    unfold topDeg
    rw [show 2 * L * ((2 - 1) * (L - 1)) = L * (L - 1) * 2 by
      rw [show 2 - 1 = 1 from rfl]; ring, Nat.mul_div_cancel _ (by norm_num)]
  rw [qCatalan_eq (L := L) (by omega) hCat]
  obtain ⟨-, -, -, -, h5⟩ := near_unimodal_small (L := L) (le_refl 2) (by omega) (by omega) (by omega)
  rw [hD] at h5
  intro k hk2 hk
  simp only [coeff_shifted]
  exact_mod_cast h5 k hk2 hk


end BksRectangularTableaux


namespace BksRectangularTableaux

open BksSkewNormality

/-- The paper's definition (BKS §8) of "nearly unimodal" for `c_0, …, c_n`:
symmetric, and `c_0 ≤ ⋯ ≤ c_j, c_{j+1} = c_j - 1 < c_{j+2} ≤ ⋯ ≤ c_{⌊n/2⌋}` for some `j`. -/
def PaperNearlyUnimodal (c : ℕ → ℕ) (n : ℕ) : Prop :=
  (∀ i ≤ n, c i = c (n - i)) ∧ ∃ j, j + 2 ≤ n / 2 ∧ (∀ i < j, c i ≤ c (i + 1)) ∧
    c (j + 1) + 1 = c j ∧ c (j + 1) < c (j + 2) ∧ ∀ i, j + 2 ≤ i → i < n / 2 → c i ≤ c (i + 1)

/-- The paper's definition of unimodal for `c_0, …, c_n`. -/
def PaperUnimodal (c : ℕ → ℕ) (n : ℕ) : Prop :=
  ∃ j ≤ n, (∀ i < j, c i ≤ c (i + 1)) ∧ ∀ i, j ≤ i → i < n → c (i + 1) ≤ c i

lemma four_le_topDeg {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hn : 30 < d * L) : 4 ≤ topDeg d L / 2 := by
  unfold topDeg
  have h1 : 1 ≤ (d - 1) * (L - 1) := Nat.one_le_iff_ne_zero.2 (by
    apply Nat.mul_ne_zero <;> omega)
  have : 31 ≤ d * L * ((d - 1) * (L - 1)) := by nlinarith
  omega

lemma paper_of_nearUnimodal {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hn : 30 < d * L)
    (h : NearUnimodalAt d L) :
    PaperNearlyUnimodal (count d L) (topDeg d L) ∧ ¬ PaperUnimodal (count d L) (topDeg d L) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hD := four_le_topDeg hd hL hn
  refine ⟨⟨h1, 0, by omega, fun i hi => absurd hi (by omega), by rw [h2, h3], by rw [h3, h4]; omega,
    fun i hi hi' => by simpa using h5 (i + 1) (by omega) (by omega)⟩, ?_⟩
  rintro ⟨j, hj, hinc, hdec⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have := hdec 1 (by omega) (by omega); rw [h3, h4] at this; omega
  · have := hinc 0 hj0; rw [h2, h3] at this; omega

/-- Conjecture 8.3(1) in the paper's own wording ("nearly unimodal but not unimodal"), from the
five claims. -/
theorem bks83_paper_of_claims (hF : FiniteRangeClaim) (hC : CentralClaim) (hPT : PrefixTiltClaim)
    (hP : PrefixClaim) (hT : TailClaim) {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hn : 30 < d * L) :
    PaperNearlyUnimodal (count d L) (topDeg d L) ∧ ¬ PaperUnimodal (count d L) (topDeg d L) :=
  paper_of_nearUnimodal hd hL hn (near_unimodal_of_claims hF hC hPT hP hT hd hL hn)

theorem bks83_paper_small {d L : ℕ} (hd : 2 ≤ d) (hL : 2 ≤ L) (hn : 30 < d * L)
    (h150 : d * L ≤ 150) :
    PaperNearlyUnimodal (count d L) (topDeg d L) ∧ ¬ PaperUnimodal (count d L) (topDeg d L) :=
  paper_of_nearUnimodal hd hL hn (near_unimodal_small hd hL hn h150)

/-- Chen–Wang–Wang Conjecture 4.1 literally: `m(1), …, m(L(L-1)-1)` is unimodal, for `L ≥ 16`. -/
theorem cww41_of_claims (hF : FiniteRangeClaim) (hC : CentralClaim) (hPT : PrefixTiltClaim)
    (hP : PrefixClaim) (hT : TailClaim) {L : ℕ} (hL : 16 ≤ L) {C : Polynomial ℤ}
    (hCat : C * ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (j + 2)) =
      ∏ j ∈ Finset.range (L - 1), (1 - Polynomial.X ^ (L + j + 2))) :
    ∃ m, (∀ i, 1 ≤ i → i < m → C.coeff i ≤ C.coeff (i + 1)) ∧
      ∀ i, m ≤ i → i + 1 ≤ L * (L - 1) - 1 → C.coeff (i + 1) ≤ C.coeff i := by
  obtain ⟨h1, -, -, -, h5⟩ := qCatalan_of_claims hF hC hPT hP hT hL hCat
  have hev : L * (L - 1) % 2 = 0 := by
    obtain ⟨m, hm⟩ : ∃ m, L = m + 1 := ⟨L - 1, by omega⟩
    subst hm
    rw [Nat.add_sub_cancel, mul_comm]
    exact Nat.even_iff.1 (Nat.even_mul_succ_self m)
  refine ⟨L * (L - 1) / 2, fun i hi hi' => by simpa using h5 (i + 1) (by omega) (by omega),
    fun i hi hi' => ?_⟩
  rw [h1 (i + 1) (by omega), h1 i (by omega)]
  have := h5 (L * (L - 1) - i) (by omega) (by omega)
  rwa [show L * (L - 1) - i - 1 = L * (L - 1) - (i + 1) by omega] at this

end BksRectangularTableaux

