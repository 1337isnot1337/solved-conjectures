import Conjectures.BBKQProductMonotonicity.LowerHalf
import Conjectures.BBKQProductMonotonicity.Rect.Part94

/-!
# The ranges covered by the packed computation of the lower half
-/

namespace BBKQProductMonotonicity

theorem lowerHalf_16 {b : ℕ} (h1 : 16 ≤ b) (h2 : b ≤ 262) : LowerHalf 16 b := by
  exact lowerHalf_of_check rect_16_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_17 {b : ℕ} (h1 : 17 ≤ b) (h2 : b ≤ 295) : LowerHalf 17 b := by
  exact lowerHalf_of_check rect_17_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_18 {b : ℕ} (h1 : 18 ≤ b) (h2 : b ≤ 331) : LowerHalf 18 b := by
  exact lowerHalf_of_check rect_18_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_19 {b : ℕ} (h1 : 19 ≤ b) (h2 : b ≤ 368) : LowerHalf 19 b := by
  exact lowerHalf_of_check rect_19_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_20 {b : ℕ} (h1 : 20 ≤ b) (h2 : b ≤ 408) : LowerHalf 20 b := by
  exact lowerHalf_of_check rect_20_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_21 {b : ℕ} (h1 : 21 ≤ b) (h2 : b ≤ 449) : LowerHalf 21 b := by
  exact lowerHalf_of_check rect_21_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_22 {b : ℕ} (h1 : 22 ≤ b) (h2 : b ≤ 493) : LowerHalf 22 b := by
  exact lowerHalf_of_check rect_22_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_23 {b : ℕ} (h1 : 23 ≤ b) (h2 : b ≤ 538) : LowerHalf 23 b := by
  exact lowerHalf_of_check rect_23_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_24 {b : ℕ} (h1 : 24 ≤ b) (h2 : b ≤ 586) : LowerHalf 24 b := by
  exact lowerHalf_of_check rect_24_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_25 {b : ℕ} (h1 : 25 ≤ b) (h2 : b ≤ 635) : LowerHalf 25 b := by
  exact lowerHalf_of_check rect_25_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_26 {b : ℕ} (h1 : 26 ≤ b) (h2 : b ≤ 687) : LowerHalf 26 b := by
  exact lowerHalf_of_check rect_26_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_27 {b : ℕ} (h1 : 27 ≤ b) (h2 : b ≤ 740) : LowerHalf 27 b := by
  exact lowerHalf_of_check rect_27_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_28 {b : ℕ} (h1 : 28 ≤ b) (h2 : b ≤ 796) : LowerHalf 28 b := by
  rcases Nat.lt_or_ge 269 b with h | h
  swap
  · exact lowerHalf_of_check rect_28_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_28_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_29 {b : ℕ} (h1 : 29 ≤ b) (h2 : b ≤ 853) : LowerHalf 29 b := by
  rcases Nat.lt_or_ge 455 b with h | h
  swap
  · exact lowerHalf_of_check rect_29_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_29_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_30 {b : ℕ} (h1 : 30 ≤ b) (h2 : b ≤ 913) : LowerHalf 30 b := by
  rcases Nat.lt_or_ge 593 b with h | h
  swap
  · exact lowerHalf_of_check rect_30_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_30_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_31 {b : ℕ} (h1 : 31 ≤ b) (h2 : b ≤ 974) : LowerHalf 31 b := by
  rcases Nat.lt_or_ge 192 b with h | h
  swap
  · exact lowerHalf_of_check rect_31_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 711 b with h | h
  swap
  · exact lowerHalf_of_check rect_31_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_31_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_32 {b : ℕ} (h1 : 32 ≤ b) (h2 : b ≤ 1038) : LowerHalf 32 b := by
  rcases Nat.lt_or_ge 485 b with h | h
  swap
  · exact lowerHalf_of_check rect_32_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 819 b with h | h
  swap
  · exact lowerHalf_of_check rect_32_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_32_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_33 {b : ℕ} (h1 : 33 ≤ b) (h2 : b ≤ 1103) : LowerHalf 33 b := by
  rcases Nat.lt_or_ge 159 b with h | h
  swap
  · exact lowerHalf_of_check rect_33_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 668 b with h | h
  swap
  · exact lowerHalf_of_check rect_33_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 918 b with h | h
  swap
  · exact lowerHalf_of_check rect_33_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_33_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_34 {b : ℕ} (h1 : 34 ≤ b) (h2 : b ≤ 1171) : LowerHalf 34 b := by
  rcases Nat.lt_or_ge 549 b with h | h
  swap
  · exact lowerHalf_of_check rect_34_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 828 b with h | h
  swap
  · exact lowerHalf_of_check rect_34_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 1023 b with h | h
  swap
  · exact lowerHalf_of_check rect_34_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_34_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_35 {b : ℕ} (h1 : 35 ≤ b) (h2 : b ≤ 1240) : LowerHalf 35 b := by
  rcases Nat.lt_or_ge 586 b with h | h
  swap
  · exact lowerHalf_of_check rect_35_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 816 b with h | h
  swap
  · exact lowerHalf_of_check rect_35_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 984 b with h | h
  swap
  · exact lowerHalf_of_check rect_35_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 1122 b with h | h
  swap
  · exact lowerHalf_of_check rect_35_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_35_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_36 {b : ℕ} (h1 : 36 ≤ b) (h2 : b ≤ 1312) : LowerHalf 36 b := by
  rcases Nat.lt_or_ge 580 b with h | h
  swap
  · exact lowerHalf_of_check rect_36_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 801 b with h | h
  swap
  · exact lowerHalf_of_check rect_36_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 964 b with h | h
  swap
  · exact lowerHalf_of_check rect_36_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 1097 b with h | h
  swap
  · exact lowerHalf_of_check rect_36_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  rcases Nat.lt_or_ge 1211 b with h | h
  swap
  · exact lowerHalf_of_check rect_36_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_36_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

/-- The lower half for `16 ≤ a ≤ 36`, up to the range of `P_nonneg_of_large`. -/
theorem lowerHalf_first {a b : ℕ} (h1 : 16 ≤ a) (h2 : a ≤ 36) (hab : a ≤ b)
    (hb : 2 * b + 4 ≤ 2 * a ^ 2 + a) : LowerHalf a b := by
  interval_cases a
  · exact lowerHalf_16 hab (by omega)
  · exact lowerHalf_17 hab (by omega)
  · exact lowerHalf_18 hab (by omega)
  · exact lowerHalf_19 hab (by omega)
  · exact lowerHalf_20 hab (by omega)
  · exact lowerHalf_21 hab (by omega)
  · exact lowerHalf_22 hab (by omega)
  · exact lowerHalf_23 hab (by omega)
  · exact lowerHalf_24 hab (by omega)
  · exact lowerHalf_25 hab (by omega)
  · exact lowerHalf_26 hab (by omega)
  · exact lowerHalf_27 hab (by omega)
  · exact lowerHalf_28 hab (by omega)
  · exact lowerHalf_29 hab (by omega)
  · exact lowerHalf_30 hab (by omega)
  · exact lowerHalf_31 hab (by omega)
  · exact lowerHalf_32 hab (by omega)
  · exact lowerHalf_33 hab (by omega)
  · exact lowerHalf_34 hab (by omega)
  · exact lowerHalf_35 hab (by omega)
  · exact lowerHalf_36 hab (by omega)

theorem lowerHalf_37 {b : ℕ} (h1 : 37 ≤ b) (h2 : b ≤ 178) : LowerHalf 37 b := by
  rcases Nat.lt_or_ge 144 b with h | h
  swap
  · exact lowerHalf_of_check rect_37_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_37_e (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_38 {b : ℕ} (h1 : 38 ≤ b) (h2 : b ≤ 174) : LowerHalf 38 b := by
  rcases Nat.lt_or_ge 148 b with h | h
  swap
  · exact lowerHalf_of_check rect_38_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_38_e (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_39 {b : ℕ} (h1 : 39 ≤ b) (h2 : b ≤ 169) : LowerHalf 39 b := by
  rcases Nat.lt_or_ge 152 b with h | h
  swap
  · exact lowerHalf_of_check rect_39_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_39_e (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_40 {b : ℕ} (h1 : 40 ≤ b) (h2 : b ≤ 165) : LowerHalf 40 b := by
  rcases Nat.lt_or_ge 156 b with h | h
  swap
  · exact lowerHalf_of_check rect_40_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_40_e (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_41 {b : ℕ} (h1 : 41 ≤ b) (h2 : b ≤ 161) : LowerHalf 41 b := by
  rcases Nat.lt_or_ge 160 b with h | h
  swap
  · exact lowerHalf_of_check rect_41_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_41_e (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_42 {b : ℕ} (h1 : 42 ≤ b) (h2 : b ≤ 164) : LowerHalf 42 b := by
  exact lowerHalf_of_check rect_42_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_43 {b : ℕ} (h1 : 43 ≤ b) (h2 : b ≤ 168) : LowerHalf 43 b := by
  exact lowerHalf_of_check rect_43_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_44 {b : ℕ} (h1 : 44 ≤ b) (h2 : b ≤ 172) : LowerHalf 44 b := by
  exact lowerHalf_of_check rect_44_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_45 {b : ℕ} (h1 : 45 ≤ b) (h2 : b ≤ 176) : LowerHalf 45 b := by
  exact lowerHalf_of_check rect_45_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_46 {b : ℕ} (h1 : 46 ≤ b) (h2 : b ≤ 180) : LowerHalf 46 b := by
  exact lowerHalf_of_check rect_46_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_47 {b : ℕ} (h1 : 47 ≤ b) (h2 : b ≤ 184) : LowerHalf 47 b := by
  exact lowerHalf_of_check rect_47_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_48 {b : ℕ} (h1 : 48 ≤ b) (h2 : b ≤ 188) : LowerHalf 48 b := by
  exact lowerHalf_of_check rect_48_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_49 {b : ℕ} (h1 : 49 ≤ b) (h2 : b ≤ 192) : LowerHalf 49 b := by
  exact lowerHalf_of_check rect_49_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_50 {b : ℕ} (h1 : 50 ≤ b) (h2 : b ≤ 196) : LowerHalf 50 b := by
  exact lowerHalf_of_check rect_50_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_51 {b : ℕ} (h1 : 51 ≤ b) (h2 : b ≤ 200) : LowerHalf 51 b := by
  exact lowerHalf_of_check rect_51_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_52 {b : ℕ} (h1 : 52 ≤ b) (h2 : b ≤ 204) : LowerHalf 52 b := by
  exact lowerHalf_of_check rect_52_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_53 {b : ℕ} (h1 : 53 ≤ b) (h2 : b ≤ 208) : LowerHalf 53 b := by
  exact lowerHalf_of_check rect_53_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_54 {b : ℕ} (h1 : 54 ≤ b) (h2 : b ≤ 212) : LowerHalf 54 b := by
  exact lowerHalf_of_check rect_54_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_55 {b : ℕ} (h1 : 55 ≤ b) (h2 : b ≤ 216) : LowerHalf 55 b := by
  exact lowerHalf_of_check rect_55_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_56 {b : ℕ} (h1 : 56 ≤ b) (h2 : b ≤ 220) : LowerHalf 56 b := by
  exact lowerHalf_of_check rect_56_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_57 {b : ℕ} (h1 : 57 ≤ b) (h2 : b ≤ 224) : LowerHalf 57 b := by
  exact lowerHalf_of_check rect_57_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_58 {b : ℕ} (h1 : 58 ≤ b) (h2 : b ≤ 228) : LowerHalf 58 b := by
  exact lowerHalf_of_check rect_58_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_59 {b : ℕ} (h1 : 59 ≤ b) (h2 : b ≤ 232) : LowerHalf 59 b := by
  exact lowerHalf_of_check rect_59_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_60 {b : ℕ} (h1 : 60 ≤ b) (h2 : b ≤ 236) : LowerHalf 60 b := by
  exact lowerHalf_of_check rect_60_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_61 {b : ℕ} (h1 : 61 ≤ b) (h2 : b ≤ 240) : LowerHalf 61 b := by
  exact lowerHalf_of_check rect_61_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_62 {b : ℕ} (h1 : 62 ≤ b) (h2 : b ≤ 244) : LowerHalf 62 b := by
  exact lowerHalf_of_check rect_62_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_63 {b : ℕ} (h1 : 63 ≤ b) (h2 : b ≤ 248) : LowerHalf 63 b := by
  exact lowerHalf_of_check rect_63_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_64 {b : ℕ} (h1 : 64 ≤ b) (h2 : b ≤ 252) : LowerHalf 64 b := by
  exact lowerHalf_of_check rect_64_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_65 {b : ℕ} (h1 : 65 ≤ b) (h2 : b ≤ 256) : LowerHalf 65 b := by
  exact lowerHalf_of_check rect_65_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_66 {b : ℕ} (h1 : 66 ≤ b) (h2 : b ≤ 260) : LowerHalf 66 b := by
  exact lowerHalf_of_check rect_66_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_67 {b : ℕ} (h1 : 67 ≤ b) (h2 : b ≤ 264) : LowerHalf 67 b := by
  exact lowerHalf_of_check rect_67_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_68 {b : ℕ} (h1 : 68 ≤ b) (h2 : b ≤ 268) : LowerHalf 68 b := by
  exact lowerHalf_of_check rect_68_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_69 {b : ℕ} (h1 : 69 ≤ b) (h2 : b ≤ 272) : LowerHalf 69 b := by
  exact lowerHalf_of_check rect_69_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_70 {b : ℕ} (h1 : 70 ≤ b) (h2 : b ≤ 276) : LowerHalf 70 b := by
  exact lowerHalf_of_check rect_70_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_71 {b : ℕ} (h1 : 71 ≤ b) (h2 : b ≤ 280) : LowerHalf 71 b := by
  exact lowerHalf_of_check rect_71_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_72 {b : ℕ} (h1 : 72 ≤ b) (h2 : b ≤ 284) : LowerHalf 72 b := by
  exact lowerHalf_of_check rect_72_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_73 {b : ℕ} (h1 : 73 ≤ b) (h2 : b ≤ 288) : LowerHalf 73 b := by
  exact lowerHalf_of_check rect_73_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_74 {b : ℕ} (h1 : 74 ≤ b) (h2 : b ≤ 292) : LowerHalf 74 b := by
  exact lowerHalf_of_check rect_74_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_75 {b : ℕ} (h1 : 75 ≤ b) (h2 : b ≤ 296) : LowerHalf 75 b := by
  exact lowerHalf_of_check rect_75_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_76 {b : ℕ} (h1 : 76 ≤ b) (h2 : b ≤ 300) : LowerHalf 76 b := by
  exact lowerHalf_of_check rect_76_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_77 {b : ℕ} (h1 : 77 ≤ b) (h2 : b ≤ 304) : LowerHalf 77 b := by
  exact lowerHalf_of_check rect_77_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_78 {b : ℕ} (h1 : 78 ≤ b) (h2 : b ≤ 308) : LowerHalf 78 b := by
  rcases Nat.lt_or_ge 80 b with h | h
  swap
  · exact lowerHalf_of_check rect_78_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_78_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_79 {b : ℕ} (h1 : 79 ≤ b) (h2 : b ≤ 312) : LowerHalf 79 b := by
  rcases Nat.lt_or_ge 108 b with h | h
  swap
  · exact lowerHalf_of_check rect_79_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_79_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_80 {b : ℕ} (h1 : 80 ≤ b) (h2 : b ≤ 316) : LowerHalf 80 b := by
  rcases Nat.lt_or_ge 130 b with h | h
  swap
  · exact lowerHalf_of_check rect_80_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_80_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

/-- The lower half for `37 ≤ a ≤ 80`, where `b ≤ 4 a - 4` or `(a - 1) (b - 1) ≤ 6401`. -/
theorem lowerHalf_second {a b : ℕ} (h1 : 37 ≤ a) (h2 : a ≤ 80) (hab : a ≤ b)
    (hb : b ≤ 4 * a - 4 ∨ (a - 1) * (b - 1) ≤ 6401) : LowerHalf a b := by
  interval_cases a
  · exact lowerHalf_37 hab (by omega)
  · exact lowerHalf_38 hab (by omega)
  · exact lowerHalf_39 hab (by omega)
  · exact lowerHalf_40 hab (by omega)
  · exact lowerHalf_41 hab (by omega)
  · exact lowerHalf_42 hab (by omega)
  · exact lowerHalf_43 hab (by omega)
  · exact lowerHalf_44 hab (by omega)
  · exact lowerHalf_45 hab (by omega)
  · exact lowerHalf_46 hab (by omega)
  · exact lowerHalf_47 hab (by omega)
  · exact lowerHalf_48 hab (by omega)
  · exact lowerHalf_49 hab (by omega)
  · exact lowerHalf_50 hab (by omega)
  · exact lowerHalf_51 hab (by omega)
  · exact lowerHalf_52 hab (by omega)
  · exact lowerHalf_53 hab (by omega)
  · exact lowerHalf_54 hab (by omega)
  · exact lowerHalf_55 hab (by omega)
  · exact lowerHalf_56 hab (by omega)
  · exact lowerHalf_57 hab (by omega)
  · exact lowerHalf_58 hab (by omega)
  · exact lowerHalf_59 hab (by omega)
  · exact lowerHalf_60 hab (by omega)
  · exact lowerHalf_61 hab (by omega)
  · exact lowerHalf_62 hab (by omega)
  · exact lowerHalf_63 hab (by omega)
  · exact lowerHalf_64 hab (by omega)
  · exact lowerHalf_65 hab (by omega)
  · exact lowerHalf_66 hab (by omega)
  · exact lowerHalf_67 hab (by omega)
  · exact lowerHalf_68 hab (by omega)
  · exact lowerHalf_69 hab (by omega)
  · exact lowerHalf_70 hab (by omega)
  · exact lowerHalf_71 hab (by omega)
  · exact lowerHalf_72 hab (by omega)
  · exact lowerHalf_73 hab (by omega)
  · exact lowerHalf_74 hab (by omega)
  · exact lowerHalf_75 hab (by omega)
  · exact lowerHalf_76 hab (by omega)
  · exact lowerHalf_77 hab (by omega)
  · exact lowerHalf_78 hab (by omega)
  · exact lowerHalf_79 hab (by omega)
  · exact lowerHalf_80 hab (by omega)

theorem lowerHalf_81 {b : ℕ} (h1 : 81 ≤ b) (h2 : b ≤ 160) : LowerHalf 81 b := by
  exact lowerHalf_of_check rect_81_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_82 {b : ℕ} (h1 : 82 ≤ b) (h2 : b ≤ 162) : LowerHalf 82 b := by
  exact lowerHalf_of_check rect_82_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_83 {b : ℕ} (h1 : 83 ≤ b) (h2 : b ≤ 164) : LowerHalf 83 b := by
  exact lowerHalf_of_check rect_83_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_84 {b : ℕ} (h1 : 84 ≤ b) (h2 : b ≤ 166) : LowerHalf 84 b := by
  exact lowerHalf_of_check rect_84_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_85 {b : ℕ} (h1 : 85 ≤ b) (h2 : b ≤ 168) : LowerHalf 85 b := by
  exact lowerHalf_of_check rect_85_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_86 {b : ℕ} (h1 : 86 ≤ b) (h2 : b ≤ 170) : LowerHalf 86 b := by
  exact lowerHalf_of_check rect_86_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_87 {b : ℕ} (h1 : 87 ≤ b) (h2 : b ≤ 172) : LowerHalf 87 b := by
  exact lowerHalf_of_check rect_87_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_88 {b : ℕ} (h1 : 88 ≤ b) (h2 : b ≤ 174) : LowerHalf 88 b := by
  exact lowerHalf_of_check rect_88_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_89 {b : ℕ} (h1 : 89 ≤ b) (h2 : b ≤ 176) : LowerHalf 89 b := by
  exact lowerHalf_of_check rect_89_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_90 {b : ℕ} (h1 : 90 ≤ b) (h2 : b ≤ 178) : LowerHalf 90 b := by
  exact lowerHalf_of_check rect_90_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_91 {b : ℕ} (h1 : 91 ≤ b) (h2 : b ≤ 180) : LowerHalf 91 b := by
  exact lowerHalf_of_check rect_91_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_92 {b : ℕ} (h1 : 92 ≤ b) (h2 : b ≤ 182) : LowerHalf 92 b := by
  exact lowerHalf_of_check rect_92_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_93 {b : ℕ} (h1 : 93 ≤ b) (h2 : b ≤ 184) : LowerHalf 93 b := by
  exact lowerHalf_of_check rect_93_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_94 {b : ℕ} (h1 : 94 ≤ b) (h2 : b ≤ 186) : LowerHalf 94 b := by
  exact lowerHalf_of_check rect_94_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_95 {b : ℕ} (h1 : 95 ≤ b) (h2 : b ≤ 188) : LowerHalf 95 b := by
  exact lowerHalf_of_check rect_95_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_96 {b : ℕ} (h1 : 96 ≤ b) (h2 : b ≤ 190) : LowerHalf 96 b := by
  exact lowerHalf_of_check rect_96_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_97 {b : ℕ} (h1 : 97 ≤ b) (h2 : b ≤ 192) : LowerHalf 97 b := by
  exact lowerHalf_of_check rect_97_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_98 {b : ℕ} (h1 : 98 ≤ b) (h2 : b ≤ 194) : LowerHalf 98 b := by
  exact lowerHalf_of_check rect_98_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_99 {b : ℕ} (h1 : 99 ≤ b) (h2 : b ≤ 196) : LowerHalf 99 b := by
  exact lowerHalf_of_check rect_99_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_100 {b : ℕ} (h1 : 100 ≤ b) (h2 : b ≤ 198) : LowerHalf 100 b := by
  exact lowerHalf_of_check rect_100_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_101 {b : ℕ} (h1 : 101 ≤ b) (h2 : b ≤ 200) : LowerHalf 101 b := by
  exact lowerHalf_of_check rect_101_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_102 {b : ℕ} (h1 : 102 ≤ b) (h2 : b ≤ 202) : LowerHalf 102 b := by
  exact lowerHalf_of_check rect_102_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_103 {b : ℕ} (h1 : 103 ≤ b) (h2 : b ≤ 204) : LowerHalf 103 b := by
  exact lowerHalf_of_check rect_103_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_104 {b : ℕ} (h1 : 104 ≤ b) (h2 : b ≤ 206) : LowerHalf 104 b := by
  exact lowerHalf_of_check rect_104_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_105 {b : ℕ} (h1 : 105 ≤ b) (h2 : b ≤ 208) : LowerHalf 105 b := by
  exact lowerHalf_of_check rect_105_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_106 {b : ℕ} (h1 : 106 ≤ b) (h2 : b ≤ 210) : LowerHalf 106 b := by
  exact lowerHalf_of_check rect_106_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_107 {b : ℕ} (h1 : 107 ≤ b) (h2 : b ≤ 212) : LowerHalf 107 b := by
  exact lowerHalf_of_check rect_107_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_108 {b : ℕ} (h1 : 108 ≤ b) (h2 : b ≤ 214) : LowerHalf 108 b := by
  exact lowerHalf_of_check rect_108_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_109 {b : ℕ} (h1 : 109 ≤ b) (h2 : b ≤ 216) : LowerHalf 109 b := by
  exact lowerHalf_of_check rect_109_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_110 {b : ℕ} (h1 : 110 ≤ b) (h2 : b ≤ 218) : LowerHalf 110 b := by
  exact lowerHalf_of_check rect_110_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_111 {b : ℕ} (h1 : 111 ≤ b) (h2 : b ≤ 220) : LowerHalf 111 b := by
  exact lowerHalf_of_check rect_111_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_112 {b : ℕ} (h1 : 112 ≤ b) (h2 : b ≤ 222) : LowerHalf 112 b := by
  exact lowerHalf_of_check rect_112_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_113 {b : ℕ} (h1 : 113 ≤ b) (h2 : b ≤ 224) : LowerHalf 113 b := by
  exact lowerHalf_of_check rect_113_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_114 {b : ℕ} (h1 : 114 ≤ b) (h2 : b ≤ 226) : LowerHalf 114 b := by
  exact lowerHalf_of_check rect_114_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_115 {b : ℕ} (h1 : 115 ≤ b) (h2 : b ≤ 228) : LowerHalf 115 b := by
  exact lowerHalf_of_check rect_115_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_116 {b : ℕ} (h1 : 116 ≤ b) (h2 : b ≤ 230) : LowerHalf 116 b := by
  rcases Nat.lt_or_ge 120 b with h | h
  swap
  · exact lowerHalf_of_check rect_116_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_116_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_117 {b : ℕ} (h1 : 117 ≤ b) (h2 : b ≤ 232) : LowerHalf 117 b := by
  rcases Nat.lt_or_ge 131 b with h | h
  swap
  · exact lowerHalf_of_check rect_117_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_117_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_118 {b : ℕ} (h1 : 118 ≤ b) (h2 : b ≤ 234) : LowerHalf 118 b := by
  rcases Nat.lt_or_ge 139 b with h | h
  swap
  · exact lowerHalf_of_check rect_118_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_118_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_119 {b : ℕ} (h1 : 119 ≤ b) (h2 : b ≤ 236) : LowerHalf 119 b := by
  rcases Nat.lt_or_ge 148 b with h | h
  swap
  · exact lowerHalf_of_check rect_119_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_119_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

theorem lowerHalf_120 {b : ℕ} (h1 : 120 ≤ b) (h2 : b ≤ 238) : LowerHalf 120 b := by
  rcases Nat.lt_or_ge 155 b with h | h
  swap
  · exact lowerHalf_of_check rect_120_1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
      (by omega) (by omega) (by omega)
  exact lowerHalf_of_check rect_120_0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) b (by omega)
    (by omega) (by omega) (by omega)

/-- The lower half for `81 ≤ a ≤ 120` and `a ≤ b ≤ 2 a - 2`. -/
theorem lowerHalf_third {a b : ℕ} (h1 : 81 ≤ a) (h2 : a ≤ 120) (hab : a ≤ b)
    (hb : b ≤ 2 * a - 2) : LowerHalf a b := by
  interval_cases a
  · exact lowerHalf_81 hab (by omega)
  · exact lowerHalf_82 hab (by omega)
  · exact lowerHalf_83 hab (by omega)
  · exact lowerHalf_84 hab (by omega)
  · exact lowerHalf_85 hab (by omega)
  · exact lowerHalf_86 hab (by omega)
  · exact lowerHalf_87 hab (by omega)
  · exact lowerHalf_88 hab (by omega)
  · exact lowerHalf_89 hab (by omega)
  · exact lowerHalf_90 hab (by omega)
  · exact lowerHalf_91 hab (by omega)
  · exact lowerHalf_92 hab (by omega)
  · exact lowerHalf_93 hab (by omega)
  · exact lowerHalf_94 hab (by omega)
  · exact lowerHalf_95 hab (by omega)
  · exact lowerHalf_96 hab (by omega)
  · exact lowerHalf_97 hab (by omega)
  · exact lowerHalf_98 hab (by omega)
  · exact lowerHalf_99 hab (by omega)
  · exact lowerHalf_100 hab (by omega)
  · exact lowerHalf_101 hab (by omega)
  · exact lowerHalf_102 hab (by omega)
  · exact lowerHalf_103 hab (by omega)
  · exact lowerHalf_104 hab (by omega)
  · exact lowerHalf_105 hab (by omega)
  · exact lowerHalf_106 hab (by omega)
  · exact lowerHalf_107 hab (by omega)
  · exact lowerHalf_108 hab (by omega)
  · exact lowerHalf_109 hab (by omega)
  · exact lowerHalf_110 hab (by omega)
  · exact lowerHalf_111 hab (by omega)
  · exact lowerHalf_112 hab (by omega)
  · exact lowerHalf_113 hab (by omega)
  · exact lowerHalf_114 hab (by omega)
  · exact lowerHalf_115 hab (by omega)
  · exact lowerHalf_116 hab (by omega)
  · exact lowerHalf_117 hab (by omega)
  · exact lowerHalf_118 hab (by omega)
  · exact lowerHalf_119 hab (by omega)
  · exact lowerHalf_120 hab (by omega)

end BBKQProductMonotonicity
