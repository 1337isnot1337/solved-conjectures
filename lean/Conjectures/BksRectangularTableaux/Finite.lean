-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksRectangularTableaux.Finite1
import Conjectures.BksRectangularTableaux.Finite2
import Conjectures.BksRectangularTableaux.Finite3
import Conjectures.BksRectangularTableaux.Finite4
import Conjectures.BksRectangularTableaux.Finite5
import Conjectures.BksRectangularTableaux.Finite6

/-!
# Rectangular tableaux: all rectangles of area 31 to 150

The kernel checks of the `Finite` parts, assembled by height.
-/

namespace BksRectangularTableaux

lemma check_row_2 (L : ℕ) (h1 : 16 ≤ L) (h2 : L ≤ 75) : check 2 L = true := by
  interval_cases L
  exacts [check_2_16, check_2_17, check_2_18, check_2_19, check_2_20, check_2_21, check_2_22, check_2_23, check_2_24, check_2_25, check_2_26, check_2_27, check_2_28, check_2_29, check_2_30, check_2_31, check_2_32, check_2_33, check_2_34, check_2_35, check_2_36, check_2_37, check_2_38, check_2_39, check_2_40, check_2_41, check_2_42, check_2_43, check_2_44, check_2_45, check_2_46, check_2_47, check_2_48, check_2_49, check_2_50, check_2_51, check_2_52, check_2_53, check_2_54, check_2_55, check_2_56, check_2_57, check_2_58, check_2_59, check_2_60, check_2_61, check_2_62, check_2_63, check_2_64, check_2_65, check_2_66, check_2_67, check_2_68, check_2_69, check_2_70, check_2_71, check_2_72, check_2_73, check_2_74, check_2_75]

lemma check_row_3 (L : ℕ) (h1 : 11 ≤ L) (h2 : L ≤ 50) : check 3 L = true := by
  interval_cases L
  exacts [check_3_11, check_3_12, check_3_13, check_3_14, check_3_15, check_3_16, check_3_17, check_3_18, check_3_19, check_3_20, check_3_21, check_3_22, check_3_23, check_3_24, check_3_25, check_3_26, check_3_27, check_3_28, check_3_29, check_3_30, check_3_31, check_3_32, check_3_33, check_3_34, check_3_35, check_3_36, check_3_37, check_3_38, check_3_39, check_3_40, check_3_41, check_3_42, check_3_43, check_3_44, check_3_45, check_3_46, check_3_47, check_3_48, check_3_49, check_3_50]

lemma check_row_4 (L : ℕ) (h1 : 8 ≤ L) (h2 : L ≤ 37) : check 4 L = true := by
  interval_cases L
  exacts [check_4_8, check_4_9, check_4_10, check_4_11, check_4_12, check_4_13, check_4_14, check_4_15, check_4_16, check_4_17, check_4_18, check_4_19, check_4_20, check_4_21, check_4_22, check_4_23, check_4_24, check_4_25, check_4_26, check_4_27, check_4_28, check_4_29, check_4_30, check_4_31, check_4_32, check_4_33, check_4_34, check_4_35, check_4_36, check_4_37]

lemma check_row_5 (L : ℕ) (h1 : 7 ≤ L) (h2 : L ≤ 30) : check 5 L = true := by
  interval_cases L
  exacts [check_5_7, check_5_8, check_5_9, check_5_10, check_5_11, check_5_12, check_5_13, check_5_14, check_5_15, check_5_16, check_5_17, check_5_18, check_5_19, check_5_20, check_5_21, check_5_22, check_5_23, check_5_24, check_5_25, check_5_26, check_5_27, check_5_28, check_5_29, check_5_30]

lemma check_row_6 (L : ℕ) (h1 : 6 ≤ L) (h2 : L ≤ 25) : check 6 L = true := by
  interval_cases L
  exacts [check_6_6, check_6_7, check_6_8, check_6_9, check_6_10, check_6_11, check_6_12, check_6_13, check_6_14, check_6_15, check_6_16, check_6_17, check_6_18, check_6_19, check_6_20, check_6_21, check_6_22, check_6_23, check_6_24, check_6_25]

lemma check_row_7 (L : ℕ) (h1 : 7 ≤ L) (h2 : L ≤ 21) : check 7 L = true := by
  interval_cases L
  exacts [check_7_7, check_7_8, check_7_9, check_7_10, check_7_11, check_7_12, check_7_13, check_7_14, check_7_15, check_7_16, check_7_17, check_7_18, check_7_19, check_7_20, check_7_21]

lemma check_row_8 (L : ℕ) (h1 : 8 ≤ L) (h2 : L ≤ 18) : check 8 L = true := by
  interval_cases L
  exacts [check_8_8, check_8_9, check_8_10, check_8_11, check_8_12, check_8_13, check_8_14, check_8_15, check_8_16, check_8_17, check_8_18]

lemma check_row_9 (L : ℕ) (h1 : 9 ≤ L) (h2 : L ≤ 16) : check 9 L = true := by
  interval_cases L
  exacts [check_9_9, check_9_10, check_9_11, check_9_12, check_9_13, check_9_14, check_9_15, check_9_16]

lemma check_row_10 (L : ℕ) (h1 : 10 ≤ L) (h2 : L ≤ 15) : check 10 L = true := by
  interval_cases L
  exacts [check_10_10, check_10_11, check_10_12, check_10_13, check_10_14, check_10_15]

lemma check_row_11 (L : ℕ) (h1 : 11 ≤ L) (h2 : L ≤ 13) : check 11 L = true := by
  interval_cases L
  exacts [check_11_11, check_11_12, check_11_13]

lemma check_row_12 (L : ℕ) (h1 : 12 ≤ L) (h2 : L ≤ 12) : check 12 L = true := by
  interval_cases L
  exacts [check_12_12]

/-- `check d L = true` for every rectangle `2 ≤ d ≤ L` of area between 31 and 150. -/
theorem check_small {d L : ℕ} (hd : 2 ≤ d) (hdL : d ≤ L) (h1 : 31 ≤ d * L) (h2 : d * L ≤ 150) :
    check d L = true := by
  have hd' : d ≤ 12 := by nlinarith
  interval_cases d
  · exact check_row_2 L (by omega) (by omega)
  · exact check_row_3 L (by omega) (by omega)
  · exact check_row_4 L (by omega) (by omega)
  · exact check_row_5 L (by omega) (by omega)
  · exact check_row_6 L (by omega) (by omega)
  · exact check_row_7 L (by omega) (by omega)
  · exact check_row_8 L (by omega) (by omega)
  · exact check_row_9 L (by omega) (by omega)
  · exact check_row_10 L (by omega) (by omega)
  · exact check_row_11 L (by omega) (by omega)
  · exact check_row_12 L (by omega) (by omega)

end BksRectangularTableaux
