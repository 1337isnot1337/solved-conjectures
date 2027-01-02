import Conjectures.BBKQProductMonotonicity.Programs

/-!
# The programs for the coefficients of low degree

The soundness proofs are in `LowDegree.lean`.
-/

namespace BBKQProductMonotonicity

/-- Multiplication by `1 - x ^ e` modulo `x ^ L`. -/
def mulStep (w L e T : Nat) : Nat :=
  Nat.mod (Nat.sub (Nat.add T (Nat.pow 2 (w * L)))
    (Nat.shiftLeft (Nat.mod T (Nat.pow 2 (w * (L - e)))) (w * e))) (Nat.pow 2 (w * L))

/-- Tests the series for `a` and `b, b - 1, …`, up to the degree `(a-1)(b-1)`. -/
def descendLow (w H a : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, L, b, T => (small H T).and
      (descendLow w H a n (Nat.min L ((a - 1) * (b - 2) + 1)) (b - 1)
        (ratioStep w (Nat.min L ((a - 1) * (b - 2) + 1)) (2 * b + 1) (2 * a + 2 * b - 1)
          (Nat.mod T (Nat.pow 2 (w * Nat.min L ((a - 1) * (b - 2) + 1))))))

/-- For `a, a + 1, …` tests the series for the `b'` with `lo a ≤ b' ≤ b`. -/
def blockLow (w L H b : Nat) (lo : Nat → Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, a, T => (descendLow w H a (b + 1 - lo a) L b T).and
      ((small H (ratioStep w L (2 * b + 1 + 2 * a) (2 * a + 3) T)).and
        (blockLow w L H b lo n (a + 1) (ratioStep w L (2 * b + 1 + 2 * a) (2 * a + 3) T)))

/-- The smallest `b` in the packed computation of low degrees. -/
def lowBottom (a : Nat) : Nat := if Nat.ble a 80 then 4 * a - 3 else a

/-- Division of `T` by `1 - X ^ (2 j + 3)` for `n` values of `j`. -/
def divAll (w L H : Nat) (next : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, T => next T
  | n + 1, j, T => (small H (divStep w L (2 * j + 3) T)).and
      (divAll w L H next n (j + 1) (divStep w L (2 * j + 3) T))

/-- Multiplication of `T` by `1 - X ^ (c + 2 j)` for `n` values of `j`. -/
def mulAll (w L H c : Nat) (next : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, T => next T
  | n + 1, j, T => (small H (mulStep w L (c + 2 * j) T)).and
      (mulAll w L H c next n (j + 1) (mulStep w L (c + 2 * j) T))

/-- The check of the coefficients below `L` for `a0 ≤ a < a0 + n` and `lowBottom a ≤ b' ≤ b`. -/
def checkLow (w L b a0 n : Nat) : Bool :=
  (Nat.ble L ((a0 - 1) * (b - 1) + 1)).and
  (divAll w L (tops w L) (mulAll w L (tops w L) (2 * b + 1) (blockLow w L (tops w L) b lowBottom n a0)
    (a0 - 1) 1) (a0 - 1) 1 1)

/-- `T` stores a series `r` and `U` stores `r / (1 - X ^ 2)`. Tests `r ≥ X ^ s r / (1 - X ^ 2)`. -/
def dominates (w L H s T U : Nat) : Bool :=
  (small H (Nat.sub T (Nat.shiftLeft (Nat.mod U (Nat.pow 2 (w * (L - s)))) (w * s)))).and
  (Nat.beq (Nat.add (Nat.sub T (Nat.shiftLeft (Nat.mod U (Nat.pow 2 (w * (L - s)))) (w * s)))
    (Nat.shiftLeft (Nat.mod U (Nat.pow 2 (w * (L - s)))) (w * s))) T)

/-- Runs `dominates` for `a, a + 1, …`, where `T` stores `1 / ((1 - X ^ 5) ⋯ (1 - X ^ (2 a + 1)))`. -/
def tailLow (w L H : Nat) (s : Nat → Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, a, T, U => (dominates w L H (s a) T U).and
      ((small H (divStep w L (2 * a + 3) T)).and ((small H (divStep w L (2 * a + 3) U)).and
        (tailLow w L H s n (a + 1) (divStep w L (2 * a + 3) T) (divStep w L (2 * a + 3) U))))

/-- Division of `T` and `U` by `1 - X ^ (2 j + 3)` for `n` values of `j`. -/
def tailStart (w L H : Nat) (next : Nat → Nat → Bool) : Nat → Nat → Nat → Nat → Bool
  | 0, _, T, U => next T U
  | n + 1, j, T, U => (small H (divStep w L (2 * j + 3) T)).and
      ((small H (divStep w L (2 * j + 3) U)).and
        (tailStart w L H next n (j + 1) (divStep w L (2 * j + 3) T) (divStep w L (2 * j + 3) U)))

/-- The values of `b` from `lowTop a` on do not need the packed computation. -/
def lowTop (a : Nat) : Nat :=
  if Nat.ble a 38 then 424 else if Nat.ble a 41 then 404 else if Nat.ble a 45 then 385 else
  if Nat.ble a 50 then 353 else if Nat.ble a 58 then 322 else if Nat.ble a 80 then 285 else
  if Nat.ble a 86 then 228 else if Nat.ble a 93 then 220 else if Nat.ble a 101 then 212 else
  if Nat.ble a 114 then 204 else 194

/-- The check behind `lowTop`, for `a0 ≤ a < a0 + n`. -/
def checkTail (w L a0 n : Nat) : Bool :=
  (small (tops w L) (divStep w L 2 1)).and
  (tailStart w L (tops w L) (tailLow w L (tops w L) (fun a => 2 * lowTop a + 3) n a0) (a0 - 1) 1 1
    (divStep w L 2 1))

end BBKQProductMonotonicity
