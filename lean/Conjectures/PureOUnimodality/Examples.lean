import Conjectures.PureOUnimodality.Sequences

/-!
# Nonunimodal examples

Finite examples, whose divisors are counted by the kernel.
-/

namespace PureOUnimodality

open Finset

open PureOTypeFive (Unimodal)

/-- A set of generators from a list of monomials. -/
def gens {n : ℕ} (L : List (List (Fin n))) : Finset (Multiset (Fin n)) :=
  (L.map fun l => (l : Multiset (Fin n))).toFinset

/-- The example in thirteen variables: quartics in `a₁, …, a₅` in which `a₅` has exponent at most
two, four products of squares of opposite points, and the eight lines that miss the origin. The
variables `5, …, 12` are the nonzero points of the plane over the field with three elements, in the
order `01, 02, 10, 11, 12, 20, 21, 22`. -/
def quartics13 : Finset (Multiset (Fin 13)) :=
  ((univ : Finset (Fin 5 × Fin 5 × Fin 5 × Fin 5)).filter fun t =>
      t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.2.1 ≠ 4).image
    (fun t => {t.1.castLE (by norm_num), t.2.1.castLE (by norm_num), t.2.2.1.castLE (by norm_num),
      t.2.2.2.castLE (by norm_num)}) ∪
  gens [[5, 5, 6, 6], [7, 7, 10, 10], [8, 8, 12, 12], [9, 9, 11, 11]] ∪
  gens [[0, 5, 8, 11], [0, 6, 9, 12], [1, 7, 8, 9], [1, 10, 11, 12],
    [2, 5, 9, 10], [2, 6, 7, 11], [3, 5, 7, 12], [3, 6, 8, 10]]

theorem quartics13_seq : (Homog quartics13 4) ∧
    (List.range 5).map (hfun quartics13 4) = [1, 13, 75, 74, 77] := by
  unfold Homog
  decide +kernel

/-- Of the `35` cubics in `a₁, …, a₅` exactly `34` are divisors. -/
theorem quartics13_cubics :
    ((sh quartics13).filter fun m => ∀ i ∈ m, i < 5).card = 34 := by
  decide +kernel

/-- All monomials of degree `e` in the variables `0, 1, 2`. -/
def ternary {n : ℕ} (hn : 3 ≤ n) (e : ℕ) : Finset (Multiset (Fin n)) :=
  ((range (e + 1) ×ˢ range (e + 1)).filter fun t => t.1 + t.2 ≤ e).image fun t =>
    Multiset.replicate t.1 (Fin.castLE hn 0) + Multiset.replicate t.2 (Fin.castLE hn 1) +
      Multiset.replicate (e - t.1 - t.2) (Fin.castLE hn 2)

/-- All sextics in `a, b, c`, and `a³b²x`, `abcx²y`. -/
def sextics5 : Finset (Multiset (Fin 5)) :=
  ternary (by norm_num) 6 ∪ gens [[0, 0, 0, 1, 1, 3], [0, 1, 2, 3, 3, 4]]

theorem sextics5_seq : Homog sextics5 6 ∧
    (List.range 7).map (hfun sextics5 6) = [1, 5, 14, 25, 29, 28, 30] := by
  unfold Homog
  decide +kernel

/-- All quintics in `a, b, c`, and `a²b²x`, `acxyz`. -/
def quintics6 : Finset (Multiset (Fin 6)) :=
  ternary (by norm_num) 5 ∪ gens [[0, 0, 1, 1, 3], [0, 2, 3, 4, 5]]

theorem quintics6_seq : Homog quintics6 5 ∧
    (List.range 6).map (hfun quintics6 5) = [1, 6, 16, 23, 22, 23] := by
  unfold Homog
  decide +kernel

/-- The monomial in four variables with the given exponents. -/
def quad (t : ℕ × ℕ × ℕ × ℕ) : Multiset (Fin 4) :=
  Multiset.replicate t.1 0 + Multiset.replicate t.2.1 1 + Multiset.replicate t.2.2.1 2 +
    Multiset.replicate t.2.2.2 3

/-- A set of `47` septics in four variables. -/
def septics4 : Finset (Multiset (Fin 4)) :=
  ([
    (0, 0, 0, 7), (0, 0, 1, 6), (0, 0, 4, 3), (0, 0, 5, 2), (0, 0, 6, 1), (0, 0, 7, 0), (0, 1,
    0, 6), (0, 1, 6, 0), (0, 2, 0, 5), (0, 2, 5, 0), (0, 3, 4, 0), (0, 4, 3, 0), (0, 5, 1, 1),
    (0, 5, 2, 0), (0, 6, 0, 1), (0, 6, 1, 0), (0, 7, 0, 0), (1, 0, 0, 6), (1, 0, 6, 0), (1, 2,
    2, 2), (1, 5, 0, 1), (1, 5, 1, 0), (1, 6, 0, 0), (2, 0, 0, 5), (2, 4, 0, 1), (2, 4, 1, 0),
    (2, 5, 0, 0), (3, 0, 0, 4), (3, 0, 1, 3), (3, 1, 0, 3), (3, 3, 1, 0), (3, 4, 0, 0), (4, 0,
    0, 3), (4, 0, 1, 2), (4, 1, 0, 2), (4, 1, 1, 1), (4, 2, 1, 0), (4, 3, 0, 0), (5, 0, 0, 2),
    (5, 0, 1, 1), (5, 1, 0, 1), (5, 1, 1, 0), (5, 2, 0, 0), (6, 0, 0, 1), (6, 0, 1, 0), (6, 1,
    0, 0), (7, 0, 0, 0)] :
    List (ℕ × ℕ × ℕ × ℕ)).toFinset.image quad

theorem septics4_seq : Homog septics4 7 ∧
    (List.range 8).map (hfun septics4 7) = [1, 4, 10, 20, 34, 47, 46, 47] := by
  unfold Homog
  decide +kernel

/-- The monomials of degree `e` in the variables `0, 1, 3` in which the last one has exponent at most
`k`, and one more monomial. -/
def capped (e k : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Finset (Multiset (Fin 4)) :=
  ((range (e + 1) ×ˢ range (k + 1)).filter fun t => t.1 + t.2 ≤ e).image
    (fun t => quad (t.1, e - t.1 - t.2, 0, t.2)) ∪ {quad t}

theorem capped8_seq : Homog (capped 8 3 (1, 2, 3, 2)) 8 ∧
    (List.range 9).map (hfun (capped 8 3 (1, 2, 3, 2)) 8) =
      [1, 4, 10, 19, 27, 31, 31, 30, 31] := by
  unfold Homog
  decide +kernel

theorem capped9_seq : Homog (capped 9 2 (0, 3, 3, 3)) 9 ∧
    (List.range 10).map (hfun (capped 9 2 (0, 3, 3, 3)) 9) =
      [1, 4, 9, 16, 22, 26, 28, 27, 27, 28] := by
  unfold Homog
  decide +kernel

theorem capped10_seq : Homog (capped 10 2 (0, 3, 3, 4)) 10 ∧
    (List.range 11).map (hfun (capped 10 2 (0, 3, 3, 4)) 10) =
      [1, 4, 9, 16, 23, 28, 31, 31, 30, 30, 31] := by
  unfold Homog
  decide +kernel

theorem capped11_seq : Homog (capped 11 2 (0, 3, 3, 5)) 11 ∧
    (List.range 12).map (hfun (capped 11 2 (0, 3, 3, 5)) 11) =
      [1, 4, 9, 16, 23, 29, 33, 34, 34, 33, 33, 34] := by
  unfold Homog
  decide +kernel

end PureOUnimodality
