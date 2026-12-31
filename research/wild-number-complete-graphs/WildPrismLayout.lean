import WildExchangeCuts

/-!
# Two fixed exchanges on four triples

The root is 33, the teams are the three consecutive elevens.
Regular matchings have independently specified centres and shifts.
The remaining matchings use a choice of a direction at the root
and on each of the five triangular prisms.
-/

namespace WildExchange.Prisms
open Finset WildFour

abbrev Vertex := Fin 34
abbrev Partner := Vertex → Vertex

private def atTeam (j i : ℕ) : Vertex := ⟨(11*j + i) % 34, Nat.mod_lt _ (by decide)⟩

/-- A home reflection and a translation between the other teams. -/
def column (j i k : ℕ) (v : Vertex) : Vertex :=
  let u := v.val / 11
  let r := v.val % 11
  if v.val = 33 then atTeam j i
  else if u = j then
    if r = i then 33 else atTeam j ((2*i+11-r)%11)
  else if u = (j+1)%3 then atTeam ((j+2)%3) ((r+k)%11)
  else atTeam ((j+1)%3) ((r+11-k)%11)

/-- Three choices of team, ten nonzero centres and ten nonzero shifts. -/
def normal (n : Fin 300) : Partner :=
  column (n.val/100) ((n.val/10)%10+1) (n.val%10+1)

/-- The low trit acts at the root and the zeros. Digit h selects the
matching on the six points bearing the residues h and -h. -/
def special (n : Fin 729) (x : Vertex) : Vertex :=
  let i := x.val % 11
  column ((n.val/3^(min i (11-i)))%3) 0 0 x

def allowed (m : Partner) : Prop :=
  (∃ n, m = normal n) ∨ (∃ n, m = special n)

private def entry (w i : ℕ) : Vertex :=
  ⟨((w >>> (6*i)) % 64) % 34, Nat.mod_lt _ (by decide)⟩

private def pos (x : Vertex) : Option Port :=
  if x = 33 then none
  else some (⟨x.val/3%11,Nat.mod_lt _ (by decide)⟩,⟨x.val%3,Nat.mod_lt _ (by decide)⟩)

/-- Six-bit entries, low first. The first triples are 123 and 789. -/
def start : Layout Vertex where
  toFun
    | none => 33
    | some (i,j) => entry 0x85d6946d845538d81c5df1446563d348c40b19e2802481c3081 (3*i.val+j.val)
  invFun x := pos (entry 0x85750881675f45c55069e38d6cb3d960c2871440c94d2081006 x.val)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def s : Move := ((0,1),(2,0))
def t : Move := ((1,1),(3,1))
def finalLayout := change (change start s) t

theorem labels :
    start (some s.1) = 2 ∧ start (some s.2) = 0 ∧
    start (some t.1) = 8 ∧ start (some t.2) = 11 := by decide +kernel

/-- Four evaluations in order, starting from the original partition. -/
def correct (m : Partner) : Bool :=
  let z := (m 33).val
  mapTest start m == (z == 2 || z == 5 || z == 8) &&
  mapTest (change start s) m == (z == 8) &&
  mapTest (change start t) m == (z == 2) &&
  !(mapTest finalLayout m)

end WildExchange.Prisms
