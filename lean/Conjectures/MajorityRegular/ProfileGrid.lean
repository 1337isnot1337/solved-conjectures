module

public import Conjectures.MajorityRegular.ProfileData

/-!
# Integer supply and demand on each count profile
-/

@[expose] public section

/-!
# A short description of the interior coefficients

Use one natural number per total degree. With t omitted trials the two
variants of a mask have polynomials (X+Y+1)^(76-d) times (A+B)^(d-t)
or 2^t A^(d-t), in each case multiplied by choose d t.
The three shifts are multiplication by X, Y, 1. The rolling sum
implements inclusion and exclusion. This only chooses nonnegative
multipliers. The separate residual check revalidates every coefficient,
so the proof needs no assumption about carries or exact divisions.
-/
namespace RegularMajority.Paired.Counts
namespace Encoding

def radix : ℕ := 2^256
def x : ℕ := radix^77
def y : ℕ := radix
def total : ℕ := x+y+1

def combo (t d A B : ℕ) : ℕ :=
  if d < t then 0 else
    d.choose t * total^(76-d) * (A^(d-t)+B^(d-t))

def singles (t s : ℕ) : ℕ :=
  3244342683347 * combo t (1-s) (x+y) (x+y) +
  7323474333217 * combo t (4-s) (x+y) (x+y) +
  2771782061090 * combo t (5-s) (x+y) (x+y) +
  5049349753166 * combo t (12-s) (x+1) (y+1)

def pairs (t s : ℕ) : ℕ :=
  2^t * (1263297419430 * combo t (11-s) x y +
    11626650996027 * combo t (12-s) x y +
    3270921995137 * combo t (14-s) x y)

def step (t a b c : ℕ) : ℕ :=
  1000000*(singles t 0 + pairs t 0) + total*a + x*y*c -
   (1026800*singles t 1 + 1050000*pairs t 1 + (x*y + x + y)*b)

def level62 := step 14 0 0 0
def level63 := step 13 level62 0 0
def level64 := step 12 level63 level62 0
def level65 := step 11 level64 level63 level62
def level66 := step 10 level65 level64 level63
def level67 := step 9 level66 level65 level64
def level68 := step 8 level67 level66 level65
def level69 := step 7 level68 level67 level66
def level70 := step 6 level69 level68 level67
def level71 := step 5 level70 level69 level68
def level72 := step 4 level71 level70 level69
def level73 := step 3 level72 level71 level70

def level : ℕ → ℕ
  | 62 => level62
  | 63 => level63
  | 64 => level64
  | 65 => level65
  | 66 => level66
  | 67 => level67
  | 68 => level68
  | 69 => level69
  | 70 => level70
  | 71 => level71
  | 72 => level72
  | 73 => level73
  | _ => 0

end Encoding

def tsum (f : ℕ → ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => tsum f n + f n

namespace Encoding
def unpack (w i j : ℕ) : ℕ := w / x^i % x / y^j % y
def readback (w n X Y : ℕ) := tsum (fun i =>
    tsum (fun j => unpack w i j * Y^j) (n-i+1) * X^i) (n+1)
end Encoding
end RegularMajority.Paired.Counts

namespace RegularMajority.Paired.Counts
abbrev Cube := ℕ → ℕ → ℕ → ℕ
def pushX (f : Cube) (i j k : ℕ) := if i = 0 then 0 else f (i-1) j k
def pushY (f : Cube) (i j k : ℕ) := if j = 0 then 0 else f i (j-1) k
def pushZ (f : Cube) (i j k : ℕ) := if k = 0 then 0 else f i j (k-1)
def one (n d i j k : ℕ) : ℕ :=
  if i+j+k ≤ n+d then d.choose (n+d-(i+j+k)) * n.choose i * (j+k).choose j else 0
def both (n d i j k : ℕ) : ℕ :=
  if i+j+k ≤ n+d then
    d.choose (n+d-(i+j+k)) * 2^(n+d-(i+j+k)) * n.choose (j+k) * (j+k).choose j
  else 0
def bx (d : ℕ) : Cube := both (76-d) d
def by' (d i j k : ℕ) := bx d j i k
def ox (d : ℕ) : Cube := one (76-d) d
def oy (d i j k : ℕ) := ox d j i k
def oz (d i j k : ℕ) := ox d k i j
def goal (i j k : ℕ) := if i = 38 ∧ j+k = 38 then (38 : ℕ).choose j else 0
def den : ℕ := 10^18
def vol : ℕ := 3^76
def two : ℕ := 2^38
def base : ℕ := 2303470247368676000

namespace Encoding

def sparse (d X Y : ℕ) := tsum (fun i =>
    let a := entries (77*d+i)
    tsum (fun t =>
      let b := a / 100 / (10^14)^t % 10^14
      b / 100 * Y^(b%100)) (a % 100) * X^i) 77

def exchangeAxis : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | 4 => 5
  | 5 => 4
  | d => d

def marks (r a : ℕ) :=
  let d := 3*(r-1)+a
  sparse d x y + sparse (exchangeAxis d) y x

def read (w n X Y : ℕ) := if w = 0 then 0 else readback w n X Y
end Encoding

def data (r a i j k : ℕ) : ℕ :=
  if i+j+k+r = 76 then Encoding.unpack (Encoding.marks r a) i j * 1000000 * vol else 0

def pos (i j k : ℕ) : ℕ :=
  2*base*bx 0 i j k +
  1000000 * (2 * (3244342683347 * oz 1 i j k + 7323474333217 * oz 4 i j k +
    2771782061090 * oz 5 i j k) +
    5049349753166 * (ox 12 i j k + oy 12 i j k) +
    1263297419430 * (bx 11 i j k + by' 11 i j k) +
    11626650996027 * (bx 12 i j k + by' 12 i j k) +
    3270921995137 * (bx 14 i j k + by' 14 i j k))

def neg (i j k : ℕ) : ℕ :=
  1026800 * (2 * (3244342683347 * oz 0 i j k + 7323474333217 * oz 3 i j k +
    2771782061090 * oz 4 i j k) +
    5049349753166 * (ox 11 i j k + oy 11 i j k)) +
  1050000 * (1263297419430 * (bx 10 i j k + by' 10 i j k) +
    11626650996027 * (bx 11 i j k + by' 11 i j k) +
    3270921995137 * (bx 13 i j k + by' 13 i j k))

def plus (f : Cube) (i j k : ℕ) : ℕ :=
  pushX f i j k + pushY f i j k + pushZ f i j k + pushX (pushY (pushZ f)) i j k
def minus (f : Cube) (i j k : ℕ) : ℕ :=
  pushX (pushY f) i j k + pushX (pushZ f) i j k + pushY (pushZ f) i j k

def interior (i j k : ℕ) : ℕ := if i+j+k ≤ 73 then Encoding.unpack (Encoding.level (i+j+k)) i j else 0

def supply (i j k : ℕ) : ℕ :=
  two * (pos i j k + plus interior i j k +
    pushX (data 1 0) i j k + pushY (data 1 1) i j k + pushZ (data 1 2) i j k +
    pushX (data 2 0) i j k + pushY (data 2 0) i j k +
    pushX (data 2 1) i j k + pushZ (data 2 1) i j k +
    pushY (data 2 2) i j k + pushZ (data 2 2) i j k)

def demand (i j k : ℕ) : ℕ :=
  den * vol * (goal i j k + goal j i k) +
  two * (neg i j k + minus interior i j k + interior i j k +
    data 1 0 i j k + data 1 1 i j k + data 1 2 i j k +
    data 2 0 i j k + data 2 1 i j k + data 2 2 i j k +
    pushX (pushY (data 2 0)) i j k + pushX (pushZ (data 2 1)) i j k +
    pushY (pushZ (data 2 2)) i j k)

def lost (i j k : ℕ) : ℕ := demand i j k - supply i j k
def slice (n : ℕ) := tsum (fun i => tsum (fun j => lost i j (n-i-j)) (n-i+1)) (n+1)

end RegularMajority.Paired.Counts
