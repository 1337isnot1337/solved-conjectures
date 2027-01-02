/-!
# The programs of the packed computations

These functions use only natural numbers and have no imports, so that the modules with the kernel
computations need little memory. A power series is stored as a natural number whose digits in base
`2 ^ w` are its coefficients. The soundness proofs are in `PackedSeries.lean` and
`LowerHalf.lean`.
-/

namespace BBKQProductMonotonicity

/-- Multiplication by `(1 + x ^ d) (1 + x ^ (2 d)) ⋯` with `k` factors, where `x = 2 ^ w`. -/
def geomStep (w L : Nat) : Nat → Nat → Nat → Nat
  | 0, _, S => S
  | k + 1, d, S => geomStep w L k (2 * d)
      (Nat.add S (Nat.shiftLeft (Nat.mod S (Nat.pow 2 (w * (L - d)))) (w * d)))

/-- Division by `1 - x ^ d` modulo `x ^ L`. -/
def divStep (w L d S : Nat) : Nat :=
  Nat.mod (geomStep w L (Nat.log2 (L / d) + 1) d S) (Nat.pow 2 (w * L))

/-- Multiplication by `(1 - x ^ e) / (1 - x ^ d)` modulo `x ^ L`. -/
def ratioStep (w L e d T : Nat) : Nat :=
  divStep w L d (Nat.sub (Nat.add T (Nat.pow 2 (w * L)))
    (Nat.shiftLeft (Nat.mod T (Nat.pow 2 (w * (L - e)))) (w * e)))

/-- The number with `L` digits `1`. -/
def ones (w L : Nat) : Nat := (2 ^ (w * L) - 1) / (2 ^ w - 1)

/-- Multiplication by `(1 - x ^ e) / (1 - x ^ d)` modulo `x ^ L`, with one product of large numbers
instead of repeated doubling. This needs less memory when `L / d` is large. -/
def ratioMul (w L e d T : Nat) : Nat :=
  Nat.mod (Nat.mul (Nat.mod (Nat.sub (Nat.add T (Nat.pow 2 (w * L)))
    (Nat.shiftLeft (Nat.mod T (Nat.pow 2 (w * (L - e)))) (w * e))) (Nat.pow 2 (w * L)))
    (ones (w * d) (L / d + 1))) (Nat.pow 2 (w * L))

/-- The number with `L` digits `2 ^ (w - 1)`. -/
def tops (w L : Nat) : Nat := Nat.shiftLeft (ones w L) (w - 1)

/-- No digit has its top bit set. -/
def small (H T : Nat) : Bool := Nat.beq (Nat.land T H) 0

/-- The product `f 0 ⋯ f (n-1)`. -/
def prodBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => prodBelow f n * f n

/-- From `P j b` to `P (j+n) b`. -/
def raise (w L H b : Nat) (next : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, T => next T
  | n + 1, j, T => (small H (ratioMul w L (2 * b + 1 + 2 * j) (2 * j + 3) T)).and
      (raise w L H b next n (j + 1) (ratioMul w L (2 * b + 1 + 2 * j) (2 * j + 3) T))

/-- Tests at `b`, then at `b - 1`, and so on. -/
def descend (w R H a den : Nat) : Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _ => true
  | n + 1, b, num, T =>
    (small H T).and ((small H (Nat.add T (Nat.mul (2 ^ (w - 1) - 1 - 61 * num / (100 * den)) R))).and
      (descend w R H a den n (b - 1) (num * (2 * b + 1) / (2 * b + 2 * a - 1))
        (ratioStep w ((a - 1) * (b - 2) - 1) (2 * b + 1) (2 * a + 2 * b - 1)
          (Nat.mod T (Nat.pow 2 (w * ((a - 1) * (b - 2) - 1)))))))

/-- The whole check. -/
def checkRange (w a b n : Nat) : Bool :=
  (small (tops w ((a - 1) * (b - 1) - 1)) (divStep w ((a - 1) * (b - 1) - 1) 3 1)).and
  (raise w ((a - 1) * (b - 1) - 1) (tops w ((a - 1) * (b - 1) - 1)) b
    (descend w (ones w ((a - 1) * (b - 1) - 1)) (tops w ((a - 1) * (b - 1) - 1)) a
      (prodBelow (fun j => 2 * j + 3) a) n b (prodBelow (fun j => 2 * b + 3 + 2 * j) (a - 1)))
    (a - 1) 1 (divStep w ((a - 1) * (b - 1) - 1) 3 1))

end BBKQProductMonotonicity
