/-!
# A checker for the linear coefficient

This file only defines the natural-number computation. It imports nothing, so that the kernel runs
in `RangeDisjoint` and `RangeHub` have a small memory footprint. Correctness is proved in `Check`.
-/

namespace EdgePolytopeEhrhart

/-- A factorial function with a cheap kernel recursion. -/
def fac : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fac n

/-- `n!` times the harmonic number. -/
def facHarm : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) * facHarm n + fac n

/-- Alternating weighted digit sum, returned as (positive part, negative part). -/
def digitLoop (B BB d : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, _, _, _ => (0, 0)
  | f + 1, j, N, W =>
    let r := digitLoop B BB d f (j + 1) (N / BB) (W * (j + 1) / (d - (j + 1)))
    (r.2 + N % B * W, r.1)

/-- Block length: reading digits blockwise keeps the intermediate numbers small. -/
def digitBlocks (B BB BL d : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0, 0)
  | n + 1, j, N =>
    let r := digitLoop B BB d 32 j (N % BL) (fac j * fac (d - (j + 1)))
    let s := digitBlocks B BB BL d n (j + 32) (N / BL)
    (r.1 + s.1, r.2 + s.2)

/-- `(1+z)^a - az - bz²`, as a natural-number expression. -/
def qVal (a b B : Nat) : Nat := (1 + B) ^ a - (a * B + b * B ^ 2)

/-- `(1+z)^b - bz`, as a natural-number expression. -/
def rVal (b B : Nat) : Nat := (1 + B) ^ b - b * B

/-- `d!` times the linear coefficient for `4` disjoint cliques: positive and negative parts. -/
def linD (a b c e : Nat) : Nat × Nat :=
  let S := a + b + c + e
  let K := S + 8
  let B := 2 ^ K
  let r := digitBlocks B (B ^ 2) (B ^ 64) (S - 1) ((S + 63) / 64) 0
    (qVal a a B * qVal b b B * (qVal c c B * qVal e e B) / B ^ 2)
  (facHarm (S - 1) + r.1, r.2)

/-- `d!` times the linear coefficient for a four-clique hub graph: positive and negative parts. -/
def linC (a b c e : Nat) : Nat × Nat :=
  let S := a + b + c + e
  let K := S + 8
  let B := 2 ^ K
  let r := digitBlocks B (B ^ 2) (B ^ 64) S ((S + 63) / 64) 0
    ((1 + B) * (qVal a (a - 1) B * qVal b (b - 1) B * (qVal c (c - 1) B * qVal e (e - 1) B)) / B ^ 2)
  let s := digitBlocks B (B ^ 2) (B ^ 64) S ((S + 63) / 64) 0
    (B * ((1 + B) * (rVal (a - 1) B * rVal (b - 1) B * (rVal (c - 1) B * rVal (e - 1) B))) / B ^ 2)
  (facHarm S + r.1 + s.2, r.2 + s.1)

/-- One check for `4K_a`. -/
def checkD (a : Nat) : Bool :=
  Nat.ble (32 * ((a + a + a + a + 63) / 64)) (a + a + a + a - 1) &&
    let r := linD a a a a
    Nat.blt r.1 r.2

/-- One check for the balanced hub graph. -/
def checkC (a : Nat) : Bool :=
  Nat.ble (32 * ((a + a + a + a + 63) / 64)) (a + a + a + a) &&
    let r := linC a a a a
    Nat.blt r.1 r.2

/-- Run a check on `n` consecutive parameters. -/
def checkRange (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, a => f a && checkRange f n (a + 1)

end EdgePolytopeEhrhart
