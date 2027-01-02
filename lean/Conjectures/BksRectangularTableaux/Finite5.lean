-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksRectangularTableaux.Check

/-!
# Rectangular tableaux: kernel checks, part 5

`check d L = true` by kernel evaluation, for the rectangles below (height `d ≤ L`, area between
31 and 150).  See `Conjectures.BksRectangularTableaux.Check` for the checker and its soundness.
-/

namespace BksRectangularTableaux

theorem check_7_19 : check 7 19 = true := by decide +kernel
theorem check_7_20 : check 7 20 = true := by decide +kernel
theorem check_7_21 : check 7 21 = true := by decide +kernel
theorem check_8_8 : check 8 8 = true := by decide +kernel
theorem check_8_9 : check 8 9 = true := by decide +kernel
theorem check_8_10 : check 8 10 = true := by decide +kernel
theorem check_8_11 : check 8 11 = true := by decide +kernel
theorem check_8_12 : check 8 12 = true := by decide +kernel
theorem check_8_13 : check 8 13 = true := by decide +kernel
theorem check_8_14 : check 8 14 = true := by decide +kernel
theorem check_8_15 : check 8 15 = true := by decide +kernel
theorem check_8_16 : check 8 16 = true := by decide +kernel
theorem check_8_17 : check 8 17 = true := by decide +kernel
theorem check_8_18 : check 8 18 = true := by decide +kernel
theorem check_9_9 : check 9 9 = true := by decide +kernel
theorem check_9_10 : check 9 10 = true := by decide +kernel
theorem check_9_11 : check 9 11 = true := by decide +kernel
theorem check_9_12 : check 9 12 = true := by decide +kernel
theorem check_9_13 : check 9 13 = true := by decide +kernel
theorem check_9_14 : check 9 14 = true := by decide +kernel

end BksRectangularTableaux
