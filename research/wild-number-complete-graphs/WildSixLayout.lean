import WildPrismLayout

/-!
# Exchanging colours on alternating six-cycles

The first 363 maps are the three teams' reflections and shifts.
There are also 55 maps with one switch in a first-team colour
and 44 with five switches in the colour at vertex 11.
-/

namespace WildExchange.SixCycles
open Prisms (Vertex Partner column)

private def patch (i d : ℕ) (M N : Partner) (x : Vertex) : Vertex :=
  let q := if x.val / 11 = 1 then 0 else i
  let r := (x.val%11+11-q)%11
  if x.val < 33 ∧ (r = d ∨ r+d = 11) then N x else M x

/-- With the first centre at zero, the four lists of centres
for steps one through five. -/
def centres (n : ℕ) : List ℕ :=
  match n with
  | 0 => [0,2,6,9,1]
  | 1 => [0,4,1,7,2]
  | 2 => [0,7,10,4,9]
  | _ => [0,9,5,2,10]

def switchFive (r k : ℕ) : Partner :=
  (List.range 5).foldl (fun m d =>
    let i := (r+((centres k)[d]?.getD 0))%11
    patch i (d+1) m (column 0 i i)) (column 1 0 0)

def matching (n : Fin 462) : Partner :=
  let j := n.val
  if j < 363 then column (j/121) (j/11%11) (j%11)
  else if j < 418 then
    let i := (j-363)/5
    patch i ((j-363)%5+1) (column 0 i i) (column 1 0 0)
  else switchFive ((j-418)/4) ((j-418)%4)

def allowed (m : Partner) : Prop := ∃ n, m = matching n

private def entry (w i : ℕ) : Vertex :=
  ⟨((w >>> (6*i)) % 64) % 34, Nat.mod_lt _ (by decide)⟩

private def pos (x : Vertex) : Option Port :=
  if x = 33 then none
  else some (⟨x.val/3%11,Nat.mod_lt _ (by decide)⟩,⟨x.val%3,Nat.mod_lt _ (by decide)⟩)

/-- Six-bit entries, low first. The first triples are 23,24,25 and 29,30,31. -/
def start : Layout Vertex where
  toFun
    | none => 33
    | some (i,j) => entry 0x85550438709b68b49021344c3cd2600c07050562867de759617 (3*i.val+j.val)
  invFun x := pos (entry 0x84e1440cb69908100881f5174d645d4126073d570629e35b24c x.val)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def s : Move := ((0,1),(2,2))
def t : Move := ((1,1),(3,2))
def finalLayout := change (change start s) t

theorem labels :
    start (some s.1) = 24 ∧ start (some s.2) = 22 ∧
    start (some t.1) = 30 ∧ start (some t.2) = 28 := by decide +kernel

/-- Four evaluations in order, starting from the original partition. -/
def correct (m : Partner) : Bool :=
  let z := (m 33).val
  mapTest start m == (z == 24 || z == 27 || z == 30) &&
  mapTest (change start s) m == (z == 30) &&
  mapTest (change start t) m == (z == 24) &&
  !(mapTest finalLayout m)

end WildExchange.SixCycles
