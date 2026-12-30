import Conjectures.ZanelloGorensteinInterval.Contraction
import Conjectures.ZanelloGorensteinInterval.Quartics
import Mathlib.Data.List.GetD

/-!
# Zanello's Gorenstein Interval Conjecture

Zanello's Conjecture 1.1(ii) in arXiv:0705.0806 says that if two Hilbert functions of standard
graded Artinian Gorenstein algebras of socle degree `d` agree except in the degrees `i` and
`d - i`, then every integer between their values there also occurs, with the other values
unchanged. The property `GorensteinIntervalProperty K d` is this statement over the field `K` in
socle degree `d`. The definitions are in `ZanelloGorensteinInterval.Defs`.

* `transfer_theorem` and `transfer_theorem_overlap`: a vector built from `v` is a Gorenstein Hilbert
  function exactly if `v` is a level Hilbert function, for socle degrees `d ≥ 2 e + 7` and, under a
  bound on `v`, for `d = 2 e + 6`.
* `exists_gap`: for every `d ≥ 14` and `m ≥ 1` there are two Gorenstein Hilbert functions that agree
  outside the degrees `5` and `d - 5`, with exactly `m` integers between their values there, none of
  which occurs.
* `not_gorensteinIntervalProperty` and `gorenstein_interval_conjecture_false`: the conjecture is
  false in every socle degree from 14 on.
* `counterexample_fifteen` and `counterexample_fourteen`: the numerical examples.
* `initial_drop_lemma` and `contraction_observation`: the lemma that produces the square-zero
  subspace, and the observation on contractions by a general linear form.

All results except `contraction_observation` hold over every field. The written proofs work in
characteristic zero.
-/

namespace ZanelloGorensteinInterval

open ZanelloLevelInterval (hilbertFunction gradedPiece IsLevelVector level_15_16_12_2
  level_15_18_12_2 not_level_15_17_12_2)
open GorensteinHilbertMinima (lowCount lowCount_eq divs)
open GorensteinFourSI (IsGorenstein)

/-- Zanello's Conjecture 1.1(ii) over the field `K`, restricted to socle degree `d`: if two
Gorenstein Hilbert functions agree outside the degrees `i` and `d - i`, then every integer between
their values in degree `i` also gives a Gorenstein Hilbert function when it is put in both
degrees. -/
def GorensteinIntervalProperty (K : Type*) [Field K] (d : ℕ) : Prop :=
  ∀ (h h' : ℕ → ℕ) (i : ℕ), i ≤ d → IsGorensteinHilbert K d h → IsGorensteinHilbert K d h' →
    (∀ j, j ≠ i → j ≠ d - i → h j = h' j) → ∀ m, h i ≤ m → m ≤ h' i →
      IsGorensteinHilbert K d (Function.update (Function.update h i m) (d - i) m)

/-- **The coefficient ring.** The quotient by the ideal (1) has dimension `coeffDim r t c j` in
degree `j`, and this number is given by formula (2). Here `monoCount a i` is the number of monomials
of degree `i` in `a` variables, which is zero for negative `i`. -/
theorem coefficient_ring (K : Type*) [Field K] {r t c : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hc : 3 ≤ c)
    (j : ℕ) : hilbertFunction (coeffIdeal K r t c) j = coeffDim r t c j ∧
      (coeffDim r t c j : ℤ) = monoCount (r + t + 1) j - monoCount (r + t + 1) (j - 3) -
        monoCount (r + t) (j - c + 1) + monoCount r (j - c + 1) :=
  ⟨hilbertFunction_coeffIdeal hr ht j, coeffDim_eq hc ht j⟩

/-- **The initial drop lemma.** Write `b_l(s) = lowCount (d - 1) l s`. By
`GorensteinHilbertMinima.ncard_divisors` this is the number of divisors of degree `l` of the first
`s` monomials of degree `d - 1` in colexicographic order. Suppose `q > b_2(q) = b_2(q - 1)`, and let
`C_l` be the sum of `b_0(q), …, b_l(q)`. A Gorenstein algebra of socle degree `d ≥ 3` with
`h_1 = C_{d-1} + C_1` and `h_2 = C_{d-2} + C_2` has a subspace `W` in degree one with
`dim W = C_{d-1}` and `W ^ 2 = 0`, and the quotient by the annihilator of `W` has the Hilbert
function `C` in the degrees up to `d - 1`. -/
theorem initial_drop_lemma {K : Type*} [Field K] {n d q : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : IsGorenstein I d) (hd : 3 ≤ d)
    (hq : lowCount (d - 1) 2 q < q) (hq' : lowCount (d - 1) 2 (q - 1) = lowCount (d - 1) 2 q)
    (h1 : hilbertFunction I 1 = ∑ a ∈ Finset.range d, lowCount (d - 1) a q +
      ∑ a ∈ Finset.range 2, lowCount (d - 1) a q)
    (h2 : hilbertFunction I 2 = ∑ a ∈ Finset.range (d - 1), lowCount (d - 1) a q +
      ∑ a ∈ Finset.range 3, lowCount (d - 1) a q) :
    ∃ W ≤ gradedPiece I 1, (∀ w ∈ W, ∀ w' ∈ W, w * w' = 0) ∧
      Module.finrank K W = ∑ a ∈ Finset.range d, lowCount (d - 1) a q ∧
      ∀ l ≤ d - 1, Module.finrank K ((gradedPiece I l).map
        (Ideal.Quotient.mkₐ K (GorensteinHilbertMinima.annIdeal W)).toLinearMap) =
          ∑ a ∈ Finset.range (l + 1), lowCount (d - 1) a q := by
  have hs : ∀ n ≤ d, ∑ a ∈ Finset.range n, lowCount (d - 1) a q =
      ∑ a ∈ Finset.range n, divs a (d - 1 - a) q := fun n hn =>
    Finset.sum_congr rfl fun a ha =>
      lowCount_eq (by omega) (by have := Finset.mem_range.1 ha; omega) (by omega)
  have h3 : lowCount (d - 1) 2 q = divs 2 (d - 3) q := by
    rw [lowCount_eq (by omega) (by omega) (by omega), show d - 1 - 2 = d - 3 by omega]
  have hq2 : 2 ≤ q := by
    by_contra h
    obtain rfl : q = 1 := by omega
    have := GorensteinHilbertMinima.one_le_divs 2 (d - 3) (le_refl 1)
    omega
  have h4 : lowCount (d - 1) 2 (q - 1) = divs 2 (d - 3) (q - 1) := by
    rw [lowCount_eq (by omega) (by omega) (by omega), show d - 1 - 2 = d - 3 by omega]
  rw [h3] at hq hq'
  rw [h4] at hq'
  rw [hs d le_rfl, hs 2 (by omega)] at h1
  rw [hs (d - 1) (by omega), hs 3 hd] at h2
  obtain ⟨W, hW, h5, h6, h7⟩ := initial_drop hI hd hq hq' h1 h2
  refine ⟨W, hW, h5, by rw [h6, hs d le_rfl], fun l hl => ?_⟩
  rw [hs (l + 1) (by omega)]
  exact h7 l hl

/-- **Unbounded gaps from socle degree 14 on.** For every `d ≥ 14` and every `m ≥ 1` there are two
Gorenstein Hilbert functions of socle degree `d` that agree outside the degrees `5` and `d - 5`.
Exactly `m` integers lie strictly between their values in these degrees, and none of them occurs
with the same other entries. -/
theorem exists_gap (K : Type*) [Field K] {d : ℕ} (hd : 14 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    ∃ h h' : ℕ → ℕ, IsGorensteinHilbert K d h ∧ IsGorensteinHilbert K d h' ∧
      (∀ j, j ≠ 5 → j ≠ d - 5 → h j = h' j) ∧ h (d - 5) = h 5 ∧ h' (d - 5) = h' 5 ∧
      h' 5 = h 5 + m + 1 ∧
      ∀ x, h 5 < x → x < h' 5 →
        ¬ IsGorensteinHilbert K d (Function.update (Function.update h 5 x) (d - 5) x) := by
  obtain ⟨r, a, n, hn, h1, h2⟩ := exists_quartic_transfer K (t := m + 1) (by omega) hd
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.mul_succ] at h1
  refine ⟨transferVec r (m + 1) 4 d (quartic r ((m + 1 + 1) * n + 1) a (m + 1)),
    transferVec r (m + 1) 4 d (quartic r ((m + 1 + 1) * n + (m + 1 + 1)) a (m + 1)),
    (h2 _).2 ((h1 _).2 (by omega)), (h2 _).2 ((h1 _).2 (by omega)), fun j h5 h6 => ?_, ?_, ?_, ?_,
    fun x h3 h4 hx => ?_⟩
  · rw [transferVec_quartic hd, transferVec_quartic hd _ _ _ ((m + 1 + 1) * n + (m + 1 + 1)),
      Function.update_of_ne h6, Function.update_of_ne h5, Function.update_of_ne h6,
      Function.update_of_ne h5]
  · rw [transferVec_quartic_reflected hd, transferVec_quartic_five hd]
  · rw [transferVec_quartic_reflected hd, transferVec_quartic_five hd]
  · rw [transferVec_quartic_five hd, transferVec_quartic_five hd]
    omega
  · rw [transferVec_quartic_five hd] at h3 h4
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_add_right_le h3.le)
    rw [update_transferVec_quartic hd, h2, h1] at hx
    omega

/-- Zanello's Conjecture 1.1(ii) fails in every socle degree from 14 on, over every field. -/
theorem not_gorensteinIntervalProperty (K : Type*) [Field K] {d : ℕ} (hd : 14 ≤ d) :
    ¬ GorensteinIntervalProperty K d := by
  intro hI
  obtain ⟨h, h', h1, h2, h3, -, -, h4, h5⟩ := exists_gap K hd le_rfl
  exact h5 (h 5 + 1) (by omega) (by omega)
    (hI h h' 5 (by omega) h1 h2 h3 (h 5 + 1) (by omega) (by omega))

/-- **Zanello's Gorenstein Interval Conjecture is false.** -/
theorem gorenstein_interval_conjecture_false (K : Type*) [Field K] :
    ¬ ∀ d, GorensteinIntervalProperty K d :=
  fun h => not_gorensteinIntervalProperty K le_rfl (h 14)

section Examples

theorem coeffDim_fifteen : ∀ j < 15, coeffDim 15 2 8 j = [1, 18, 171, 1139, 5967, 26163, 99807,
    340119, 1055239, 3023570, 8089892, 20390820, 48762664, 111287712, 243579468].getD j 0 := by
  intro j hj
  interval_cases j <;> norm_num [coeffDim, sizes, blk, List.replicate, Nat.multichoose_eq,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

theorem coeffDim_fourteen : ∀ j < 14, coeffDim 36 2 7 j = [1, 39, 780, 10659, 111891, 961818,
    7048392, 45267688, 259970142, 1355588649, 6495317257, 28874790789, 120035401889,
    469708111564].getD j 0 := by
  intro j hj
  interval_cases j <;> norm_num [coeffDim, sizes, blk, List.replicate, Nat.multichoose_eq,
    Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- The vector of socle degree 15 that is built from `(1, 15, H, 12, 2)`. -/
def vecFifteen (H : ℕ) : List ℕ := [1, 243579486, 111287883, 48763804, 20396802, 8116055 + H,
  3123389, 1395360, 1395360, 3123389, 8116055 + H, 20396802, 48763804, 111287883, 243579486, 1]

/-- The vector of socle degree 14 that is built from `(1, 36, H, 24, 2)`. -/
def vecFourteen (H : ℕ) : List ℕ := [1, 469708111603, 120035402669, 28874801449, 6495429184,
  1356550467 + H, 267018558, 90535380, 267018558, 1356550467 + H, 6495429184, 28874801449,
  120035402669, 469708111603, 1]

theorem vecFifteen_eq (H : ℕ) :
    (fun j => (vecFifteen H).getD j 0) = transferVec 15 2 4 15 (quartic 15 H 12 2) := by
  funext j
  rcases lt_or_ge 15 j with hj | hj
  · rw [transferVec, ite_eq_right (by omega)]
    exact List.getD_eq_default _ _ (by simp [vecFifteen]; omega)
  · interval_cases j <;>
      simp [transferVec, coeffEntry, copies, quartic, vecFifteen, coeffDim_fifteen]

theorem vecFourteen_eq (H : ℕ) :
    (fun j => (vecFourteen H).getD j 0) = transferVec 36 2 4 14 (quartic 36 H 24 2) := by
  funext j
  rcases lt_or_ge 14 j with hj | hj
  · rw [transferVec, ite_eq_right (by omega)]
    exact List.getD_eq_default _ _ (by simp [vecFourteen]; omega)
  · interval_cases j <;>
      simp [transferVec, coeffEntry, copies, quartic, vecFourteen, coeffDim_fourteen]

variable (K : Type*) [Field K]

/-- The vector of socle degree 15 is Gorenstein exactly if the quartic vector is level. -/
theorem vecFifteen_iff (H : ℕ) :
    IsGorensteinVector K (vecFifteen H) ↔ IsLevelVector K [1, 15, H, 12, 2] := by
  rw [IsGorensteinVector, vecFifteen_eq]
  exact transfer_theorem (e := 4) (by omega) (by omega) (by omega) (le_refl 15) rfl
    (quartic_eq_zero 15 H 12 2) le_rfl

/-- The vector of socle degree 14 is Gorenstein exactly if the quartic vector is level. -/
theorem vecFourteen_iff (H : ℕ) :
    IsGorensteinVector K (vecFourteen H) ↔ IsLevelVector K [1, 36, H, 24, 2] := by
  rw [IsGorensteinVector, vecFourteen_eq]
  exact transfer_theorem_overlap (e := 4) (by omega) (by omega) (by omega) rfl
    (quartic_eq_zero 36 H 24 2) le_rfl (by
      change 1 * 24 + GorensteinHilbertMinima.growthFrom 4 7 4 < 36
      decide)

/-- **The counterexample in socle degree 15.** The entries `8116071` and `8116073` in the degrees
five and ten occur, and `8116072` does not. -/
theorem counterexample_fifteen : IsGorensteinVector K (vecFifteen 16) ∧
    IsGorensteinVector K (vecFifteen 18) ∧ ¬ IsGorensteinVector K (vecFifteen 17) :=
  ⟨(vecFifteen_iff K 16).2 (level_15_16_12_2 K), (vecFifteen_iff K 18).2 (level_15_18_12_2 K),
    fun h => not_level_15_17_12_2 K ((vecFifteen_iff K 17).1 h)⟩

/-- **The counterexample in socle degree 14.** The vectors with `H = 28` and `H = 30` are Gorenstein
Hilbert functions, and the vector with `H = 29` is not. -/
theorem counterexample_fourteen : IsGorensteinVector K (vecFourteen 28) ∧
    IsGorensteinVector K (vecFourteen 30) ∧ ¬ IsGorensteinVector K (vecFourteen 29) := by
  have h : ∀ H, IsLevelVector K [1, 36, H, 24, 2] ↔ H = 27 ∨ H = 28 ∨ H = 30 :=
    ZanelloLevelInterval.quartic_gap_iff K (k := 4) (t := 2) (by omega) le_rfl (by omega)
  refine ⟨(vecFourteen_iff K 28).2 ((h _).2 (by omega)),
    (vecFourteen_iff K 30).2 ((h _).2 (by omega)), fun h' => ?_⟩
  have := (h _).1 ((vecFourteen_iff K 29).1 h')
  omega

/-- The conjecture for finite vectors, in the wording of the source: `α` is added to the entries in
the degrees `i` and `e - i` of a Gorenstein vector, and then every `β ≤ α` is allowed. The socle
degree `e` is one less than the length of the vector. -/
theorem gorenstein_interval_conjecture_vector_false :
    ¬ ∀ (v : List ℕ) (i α : ℕ), 0 < α → i < v.length → IsGorensteinVector K v →
      IsGorensteinVector K ((v.set i (v.getD i 0 + α)).set (v.length - 1 - i) (v.getD i 0 + α)) →
        ∀ β ≤ α, IsGorensteinVector K
          ((v.set i (v.getD i 0 + β)).set (v.length - 1 - i) (v.getD i 0 + β)) := by
  intro h
  obtain ⟨h1, h2, h3⟩ := counterexample_fourteen K
  exact h3 (h (vecFourteen 28) 5 2 (by omega) (by simp [vecFourteen]) h1 h2 1 (by omega))

end Examples

/-- Gorenstein Hilbert functions start with one, are symmetric and vanish above the socle degree. -/
theorem IsGorensteinHilbert.basic {K : Type*} [Field K] {d : ℕ} {h : ℕ → ℕ}
    (hh : IsGorensteinHilbert K d h) :
    h 0 = 1 ∧ (∀ i j, i + j = d → h i = h j) ∧ ∀ j, d < j → h j = 0 := by
  have hs : ∀ i j, i + j = d → h i = h j := by
    obtain ⟨n, I, hI, h1⟩ := hh
    obtain ⟨Φ, hΦ, -, rfl⟩ := exists_form hI
    intro i j hij
    rw [← h1, ← h1]
    exact GorensteinFourSI.hilbertFunction_symm hΦ hij
  have h2 := isGorensteinHilbert_iff.1 hh
  refine ⟨by rw [hs 0 d (zero_add d), h2.2], hs, fun j hj => ?_⟩
  obtain ⟨n, I, hI, h1⟩ := h2.1
  rw [← h1, hI.isSystem.eq_zero j hj]

end ZanelloGorensteinInterval
