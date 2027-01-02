-- SPDX-License-Identifier: Apache-2.0
import Conjectures.BksRectangularTableaux.Check

/-!
# Rectangular tableaux: kernel checks, part 6

`check d L = true` by kernel evaluation, for the rectangles below (height `d ≤ L`, area between
31 and 150).  See `Conjectures.BksRectangularTableaux.Check` for the checker and its soundness.
-/

namespace BksRectangularTableaux

theorem check_9_15 : check 9 15 = true := by decide +kernel
theorem check_9_16 : check 9 16 = true := by decide +kernel
theorem check_10_10 : check 10 10 = true := by decide +kernel
theorem check_10_11 : check 10 11 = true := by decide +kernel
theorem check_10_12 : check 10 12 = true := by decide +kernel
theorem check_10_13 : check 10 13 = true := by decide +kernel
theorem check_10_14 : check 10 14 = true := by decide +kernel
theorem check_10_15 : check 10 15 = true := by decide +kernel
theorem check_11_11 : check 11 11 = true := by decide +kernel
theorem check_11_12 : check 11 12 = true := by decide +kernel
theorem check_11_13 : check 11 13 = true := by decide +kernel
theorem check_12_12 : check 12 12 = true := by decide +kernel

end BksRectangularTableaux
