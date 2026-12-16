import Conjectures.Asides.Xkcd2529Coords
import Conjectures.Asides.Xkcd2529Radix

/-! # The finite calculation for four marks four steps apart

A row fixes the two pieces left of the midpoint. Each of its 10000
fields tests one ordered pair of four-step walks to the right. The final
integer stores seven counts in base 10^9. The bound in "space_bound"
ensures no carries between counts.
-/

namespace MarbleWalk.Example

open Radix

/-- Outer product in 100 by 100 fields. -/
def outer (f g : Path → ℕ) :=
  encode (16384^100) blocks f * encode 16384 blocks g

def v1 (f : Path → ℕ) := outer f (fun _ => 1)
def v2 (g : Path → ℕ) := outer (fun _ => 1) g
def ones := v1 (fun _ => 1)
def nz (a b : ℕ) := unequal ones a b
def same (a b : ℕ) := ones - nz a b

def and4 (f : ℕ → ℕ) := f 0 &&& f 1 &&& f 2 &&& f 3
def check4 (f : ℕ → Bool) := f 0 && f 1 && f 2 && f 3

/-- Site codes in the first and second right pieces. -/
def va (i : ℕ) := v1 (pt i) + 72 * ones
def vb (i : ℕ) := v1 (pt 0) + v2 (pt i)

def valid := and4 fun j =>
  nz (144 * ones) (vb j) &&& and4 (fun i => nz (va i) (vb j))

def self (a b : Path) := check4 fun j =>
  144 != (pt 0 a + pt j b) && check4 fun i => (pt i a + 72) != (pt 0 a + pt j b)

def okAt (p : ℕ) := and4 fun i => nz (p * ones) (va i) &&& nz (p * ones) (vb i)

/-- Reduce a site code before looking up its mask. This gives repeated
calls on the same site a common argument during kernel reduction. -/
def lookup (p : ℕ) : ℕ :=
  match p + 2 - 1 with
  | 0 => 0
  | m+1 => okAt m

def firstOk (a : Path) := valid &&& and4 (fun i => lookup (pt i a + 72))
def secondOk (a b : Path) := and4 (fun i => lookup (pt 0 a + pt i b))

/-- Coordinates of the right pieces' displacement vectors, offset by 4. -/
def X := v1 x
def Y := v1 y
def U := v2 x
def V := v2 y
def XV := outer x y
def YU := outer y x

/-- In order, test the triples OAC, OAD, OCD and ACD. Here O is the cut
and A, C, D are the marks at times 4, 12 and 16, relative to the cut. -/
def t1 (a : Path) := same
  (x a * Y + 4 * (y a * ones + X)) (y a * X + 4 * (x a * ones + Y))
def t2 (a : Path) := same
  (x a * (Y+V) + 8 * y a * ones + 4 * (X+U)) (y a * (X+U) + 8 * x a * ones + 4 * (Y+V))
def t3 := same (XV + 4 * (Y+U)) (YU + 4 * (X+V))
def t4 (a : Path) := same
  (XV + y a * U + 4 * (x a * ones + Y)) (YU + x a * V + 4 * (X + y a * ones))

def three (a : Path) := t1 a ||| t2 a ||| t3 ||| t4 a
def four (a : Path) := t1 a &&& t2 a

def tally (a b : Path) : ℕ :=
  if self a b then
    let v := firstOk a &&& secondOk a b
    let u := v &&& (ones - four a)
    v % 16383 + 1000000000 * ((v &&& three a) % 16383) +
      1000000000000000000 * ((v &&& four a) % 16383) +
      1000000000000000000000000000 * ((u &&& t1 a) % 16383) +
      1000000000000000000000000000000000000 * ((u &&& t2 a) % 16383) +
      1000000000000000000000000000000000000000000000 * ((u &&& t4 a) % 16383) +
      1000000000000000000000000000000000000000000000000000000 * ((u &&& t3) % 16383)
  else 0

def row (a : Path) := (blocks.map fun b => tally a b).sum
def total := (blocks.map row).sum

/-- Compute in four pieces to bound peak kernel memory. The four certificates
are checked separately and do not require a symmetry assumption. -/
private def rows (s : List Path) := (s.map row).sum

private theorem split_rows (s : List Path) : rows s = rows (s.take 25) + rows (s.drop 25) := by
  simp only [rows,← List.sum_append,← List.map_append,List.take_append_drop]

private def quarter := 426374000230334000230632000446000000060125001393465004311333

set_option maxRecDepth 20000 in
private theorem part1 : rows (blocks.take 25) = quarter := by decide +kernel

set_option maxRecDepth 20000 in
private theorem part2 : rows ((blocks.drop 25).take 25) = quarter := by decide +kernel

set_option maxRecDepth 20000 in
private theorem part3 : rows ((blocks.drop 50).take 25) = quarter := by decide +kernel

set_option maxRecDepth 20000 in
private theorem part4 : rows (blocks.drop 75) = quarter := by decide +kernel

theorem reduced : total = 1705496000921336000922528001784000000240500005573860017245332 := by
  change rows blocks = _
  rw [split_rows,part1,split_rows,part2,List.drop_drop,show 25+25 = 50 from rfl,
    split_rows,part3,List.drop_drop,show 50+25 = 75 from rfl,part4]
  rfl

end MarbleWalk.Example
