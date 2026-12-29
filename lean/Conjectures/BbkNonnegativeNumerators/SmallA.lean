import Conjectures.BbkNonnegativeNumerators.Certs13to15
import Conjectures.BbkNonnegativeNumerators.Certs5to12
import Conjectures.BbkNonnegativeNumerators.LargeB
import Conjectures.BbkNonnegativeNumerators.Pairs
import Mathlib.Tactic.IntervalCases

/-!
# Theorem 4 for `a ≤ 15`

The pairs `(a, b)` with `2 a ^ 2 + a ≤ 2 b + 3` are covered by `split_of_large`. For each `a ≤ 15`
the finitely many other pairs have numerators that the kernel checks.
-/

namespace BbkNonnegativeNumerators

theorem split_2_3 : Split 2 (P 2 3) := split_of_check [[],[1,0,0,1,0,0,1]] (by decide +kernel)

theorem split_3 {b : ℕ} (h : 3 < b) (hb : b < 9) : Split 3 (P 3 b) := by
  interval_cases b
  · exact split_3_4
  · exact split_3_5
  · exact split_3_6
  · exact split_3_7
  · exact split_3_8

theorem split_4 {b : ℕ} (h : 4 < b) (hb : b < 17) : Split 4 (P 4 b) := by
  interval_cases b
  · exact split_4_5
  · exact split_4_6
  · exact split_4_7
  · exact split_4_8
  · exact split_4_9
  · exact split_4_10
  · exact split_4_11
  · exact split_4_12
  · exact split_4_13
  · exact split_4_14
  · exact split_4_15
  · exact split_4_16

theorem split_5 {b : ℕ} (h : 5 < b) (hb : b < 26) : Split 5 (P 5 b) := by
  rcases Nat.lt_or_ge b 13 with hb | h'
  swap
  · exact split_5_from_13 b h' hb
  interval_cases b
  · exact split_5_6
  · exact split_5_7
  · exact split_5_8
  · exact split_5_9
  · exact split_5_10
  · exact split_5_11
  · exact split_5_12

theorem split_6 {b : ℕ} (h : 6 < b) (hb : b < 38) : Split 6 (P 6 b) := by
  rcases Nat.lt_or_ge b 36 with hb | h'
  swap
  · exact split_6_from_36 b h' hb
  rcases Nat.lt_or_ge b 11 with hb | h'
  swap
  · exact split_6_from_11 b h' hb
  interval_cases b
  · exact split_6_7
  · exact split_6_8
  · exact split_6_9
  · exact split_6_10

theorem split_7 {b : ℕ} (h : 7 < b) (hb : b < 51) : Split 7 (P 7 b) := by
  rcases Nat.lt_or_ge b 37 with hb | h'
  swap
  · exact split_7_from_37 b h' hb
  rcases Nat.lt_or_ge b 12 with hb | h'
  swap
  · exact split_7_from_12 b h' hb
  interval_cases b
  · exact split_7_8
  · exact split_7_9
  · exact split_7_10
  · exact split_7_11

theorem split_8 {b : ℕ} (h : 8 < b) (hb : b < 67) : Split 8 (P 8 b) := by
  rcases Nat.lt_or_ge b 62 with hb | h'
  swap
  · exact split_8_from_62 b h' hb
  rcases Nat.lt_or_ge b 37 with hb | h'
  swap
  · exact split_8_from_37 b h' hb
  rcases Nat.lt_or_ge b 12 with hb | h'
  swap
  · exact split_8_from_12 b h' hb
  interval_cases b
  · exact split_8_9
  · exact split_8_10
  · exact split_8_11

theorem split_9 {b : ℕ} (h : 9 < b) (hb : b < 84) : Split 9 (P 9 b) := by
  rcases Nat.lt_or_ge b 62 with hb | h'
  swap
  · exact split_9_from_62 b h' hb
  rcases Nat.lt_or_ge b 37 with hb | h'
  swap
  · exact split_9_from_37 b h' hb
  rcases Nat.lt_or_ge b 12 with hb | h'
  swap
  · exact split_9_from_12 b h' hb
  interval_cases b
  · exact split_9_10
  · exact split_9_11

theorem split_10 {b : ℕ} (h : 10 < b) (hb : b < 104) : Split 10 (P 10 b) := by
  rcases Nat.lt_or_ge b 87 with hb | h'
  swap
  · exact split_10_from_87 b h' hb
  rcases Nat.lt_or_ge b 62 with hb | h'
  swap
  · exact split_10_from_62 b h' hb
  rcases Nat.lt_or_ge b 37 with hb | h'
  swap
  · exact split_10_from_37 b h' hb
  rcases Nat.lt_or_ge b 12 with hb | h'
  swap
  · exact split_10_from_12 b h' hb
  interval_cases b
  · exact split_10_11

theorem split_11 {b : ℕ} (h : 11 < b) (hb : b < 125) : Split 11 (P 11 b) := by
  rcases Nat.lt_or_ge b 112 with hb | h'
  swap
  · exact split_11_from_112 b h' hb
  rcases Nat.lt_or_ge b 87 with hb | h'
  swap
  · exact split_11_from_87 b h' hb
  rcases Nat.lt_or_ge b 62 with hb | h'
  swap
  · exact split_11_from_62 b h' hb
  rcases Nat.lt_or_ge b 37 with hb | h'
  swap
  · exact split_11_from_37 b h' hb
  exact split_11_from_12 b h hb

theorem split_12 {b : ℕ} (h : 12 < b) (hb : b < 149) : Split 12 (P 12 b) := by
  rcases Nat.lt_or_ge b 138 with hb | h'
  swap
  · exact split_12_from_138 b h' hb
  rcases Nat.lt_or_ge b 113 with hb | h'
  swap
  · exact split_12_from_113 b h' hb
  rcases Nat.lt_or_ge b 88 with hb | h'
  swap
  · exact split_12_from_88 b h' hb
  rcases Nat.lt_or_ge b 63 with hb | h'
  swap
  · exact split_12_from_63 b h' hb
  rcases Nat.lt_or_ge b 38 with hb | h'
  swap
  · exact split_12_from_38 b h' hb
  exact split_12_from_13 b h hb

theorem split_13 {b : ℕ} (h : 13 < b) (hb : b < 174) : Split 13 (P 13 b) := by
  rcases Nat.lt_or_ge b 154 with hb | h'
  swap
  · exact split_13_from_154 b h' hb
  rcases Nat.lt_or_ge b 134 with hb | h'
  swap
  · exact split_13_from_134 b h' hb
  rcases Nat.lt_or_ge b 114 with hb | h'
  swap
  · exact split_13_from_114 b h' hb
  rcases Nat.lt_or_ge b 94 with hb | h'
  swap
  · exact split_13_from_94 b h' hb
  rcases Nat.lt_or_ge b 74 with hb | h'
  swap
  · exact split_13_from_74 b h' hb
  rcases Nat.lt_or_ge b 54 with hb | h'
  swap
  · exact split_13_from_54 b h' hb
  rcases Nat.lt_or_ge b 34 with hb | h'
  swap
  · exact split_13_from_34 b h' hb
  exact split_13_from_14 b h hb

theorem split_14 {b : ℕ} (h : 14 < b) (hb : b < 202) : Split 14 (P 14 b) := by
  rcases Nat.lt_or_ge b 195 with hb | h'
  swap
  · exact split_14_from_195 b h' hb
  rcases Nat.lt_or_ge b 175 with hb | h'
  swap
  · exact split_14_from_175 b h' hb
  rcases Nat.lt_or_ge b 155 with hb | h'
  swap
  · exact split_14_from_155 b h' hb
  rcases Nat.lt_or_ge b 135 with hb | h'
  swap
  · exact split_14_from_135 b h' hb
  rcases Nat.lt_or_ge b 115 with hb | h'
  swap
  · exact split_14_from_115 b h' hb
  rcases Nat.lt_or_ge b 95 with hb | h'
  swap
  · exact split_14_from_95 b h' hb
  rcases Nat.lt_or_ge b 75 with hb | h'
  swap
  · exact split_14_from_75 b h' hb
  rcases Nat.lt_or_ge b 55 with hb | h'
  swap
  · exact split_14_from_55 b h' hb
  rcases Nat.lt_or_ge b 35 with hb | h'
  swap
  · exact split_14_from_35 b h' hb
  exact split_14_from_15 b h hb

theorem split_15 {b : ℕ} (h : 15 < b) (hb : b < 231) : Split 15 (P 15 b) := by
  rcases Nat.lt_or_ge b 216 with hb | h'
  swap
  · exact split_15_from_216 b h' hb
  rcases Nat.lt_or_ge b 196 with hb | h'
  swap
  · exact split_15_from_196 b h' hb
  rcases Nat.lt_or_ge b 176 with hb | h'
  swap
  · exact split_15_from_176 b h' hb
  rcases Nat.lt_or_ge b 156 with hb | h'
  swap
  · exact split_15_from_156 b h' hb
  rcases Nat.lt_or_ge b 136 with hb | h'
  swap
  · exact split_15_from_136 b h' hb
  rcases Nat.lt_or_ge b 116 with hb | h'
  swap
  · exact split_15_from_116 b h' hb
  rcases Nat.lt_or_ge b 96 with hb | h'
  swap
  · exact split_15_from_96 b h' hb
  rcases Nat.lt_or_ge b 76 with hb | h'
  swap
  · exact split_15_from_76 b h' hb
  rcases Nat.lt_or_ge b 56 with hb | h'
  swap
  · exact split_15_from_56 b h' hb
  rcases Nat.lt_or_ge b 36 with hb | h'
  swap
  · exact split_15_from_36 b h' hb
  exact split_15_from_16 b h hb

/-- **Theorem 4 for `a ≤ 15`**, without any hypothesis. -/
theorem split_of_le_fifteen {a b : ℕ} (ha : 1 ≤ a) (ha' : a ≤ 15) (hab : a < b) :
    Split a (P a b) := by
  rcases Nat.lt_or_ge (2 * b + 3) (2 * a ^ 2 + a) with h | h
  swap
  · exact split_of_large ha h
  interval_cases a
  · exact split_P_one b
  · obtain rfl : b = 3 := by omega
    exact split_2_3
  · exact split_3 hab (by omega)
  · exact split_4 hab (by omega)
  · exact split_5 hab (by omega)
  · exact split_6 hab (by omega)
  · exact split_7 hab (by omega)
  · exact split_8 hab (by omega)
  · exact split_9 hab (by omega)
  · exact split_10 hab (by omega)
  · exact split_11 hab (by omega)
  · exact split_12 hab (by omega)
  · exact split_13 hab (by omega)
  · exact split_14 hab (by omega)
  · exact split_15 hab (by omega)

end BbkNonnegativeNumerators
