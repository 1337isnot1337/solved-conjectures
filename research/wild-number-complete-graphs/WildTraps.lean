import Std

/-!
# Three legal splits with no completion as chosen

The rows are the fifteen matchings of Krystian Boruszewski's score40-trap.json
(see completion.md), recording each edge by the sum of its two endpoint bits.
Colours are numbered from 1. Vertices are numbered from 0, the root.
-/

namespace WildTraps

abbrev Factorization := List (List Nat)

def original : Factorization := [
  [513, 8194, 132, 4104, 16400, 96, 2304, 33792],
  [129, 2050, 260, 24, 1056, 576, 20480, 40960],
  [1025, 258, 20, 2056, 160, 8256, 16896, 36864],
  [2049, 1026, 68, 8200, 144, 4128, 16640, 33280],
  [4097, 16386, 1028, 40, 8208, 192, 33024, 2560],
  [8193, 514, 16388, 72, 1040, 288, 4224, 34816],
  [16385, 66, 516, 1032, 272, 8224, 32896, 6144],
  [257, 10, 36, 4112, 2112, 8320, 1536, 49152],
  [32769, 18, 12, 2080, 320, 1152, 4608, 24576],
  [17, 130, 32772, 520, 16416, 1088, 4352, 10240],
  [65, 32770, 8196, 264, 2064, 544, 16512, 5120],
  [33, 6, 32776, 528, 16448, 2176, 1280, 12288],
  [3, 4100, 16392, 80, 32800, 384, 8704, 3072],
  [5, 4098, 136, 48, 32832, 768, 9216, 18432],
  [9, 34, 2052, 32784, 4160, 640, 8448, 17408]]

def bit (i : Nat) := 1 <<< i

def inside (s e : Nat) : Bool := e &&& s == e

def valid (fs : Factorization) : Bool :=
  let edges := (List.range 16).flatMap fun i =>
    (List.range i).map fun j => bit i + bit j
  fs.length == 15 &&
    fs.all (fun f => f.length == 8 && f.foldl (· ||| ·) 0 == 65535) &&
    edges.all fs.flatten.contains

-- Exchange two colours on a union of alternating cycles. The final
-- factorization is checked directly, independently of its derivation.
def swapOn (fs : Factorization) (move : Nat × Nat × Nat) : Factorization :=
  let (i, j, s) := move
  let replace := fun (f : List Nat) (k : Nat) =>
    f.filter (fun e => !inside s e) ++ ((fs[k - 1]?).getD []).filter (inside s)
  fs.zipIdx.map fun (f, k) =>
    if k+1 == i then replace f j else if k+1 == j then replace f i else f

def closed (fs : Factorization) (s : Nat) : Bool :=
  fs.any fun f => f.all fun e => e &&& s == 0 || inside s e

-- Fixed triples 123 and 456. The exterior points are 7 through 15.
def marked (fs : Factorization) (t : Nat) : Bool :=
  closed fs (1 ||| t) || closed fs (14 ||| t) ||
  closed fs (112 ||| t) || closed fs (65408 ^^^ t)

def through15 : List Nat :=
  (List.range 8).flatMap fun i =>
    (List.range i).map fun j => bit 15 + bit (7+i) + bit (7+j)

-- Same seven-set with 124 and 356. No union of two blocks is closed.
def regroup (fs : Factorization) : Bool :=
  let blocks : List Nat := [1, 22, 104, 896, 13312, 51200]
  blocks.all fun a => blocks.all fun b => a == b || !closed fs (a ||| b)

def check (moves : List (Nat × Nat × Nat)) (h j score : Nat) : Bool :=
  let fs := moves.foldl swapOn original
  let core := fs.map (List.filter (inside 127))
  let ds := (core.filter (fun es => es.length == 2)).map (fun es => es.sum)
  valid fs && core.all (fun es => es.length ≤ 2) &&
    !closed fs 15 && !closed fs 113 &&
    (ds.filter (· &&& 1 == 1)).length == h &&
    (ds.filter (fun e => e &&& 1 == 0 && [6, 10, 12].contains (e &&& 14))).length == j &&
    36 + h + 3*j == score &&
    through15.length == 28 && through15.all (marked fs) && regroup fs

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem trap43 : check [(3, 11, 48479), (5, 11, 62935)] 4 1 43 = true := by
  decide +kernel

theorem trap44 : check [(2, 3, 2334), (2, 7, 64681), (2, 5, 56259),
    (2, 11, 54731), (7, 8, 2122)] 5 1 44 = true := by
  decide +kernel

theorem trap45 : check [(2, 3, 2334), (2, 7, 64681), (7, 9, 65197),
    (3, 7, 65251), (2, 15, 8482)] 3 2 45 = true := by
  decide +kernel

end WildTraps
