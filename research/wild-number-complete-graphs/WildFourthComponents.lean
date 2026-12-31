import WildTeamsCost

/-!
# A component count for three teams

Rows have ordered slots. We divide out permutations of rows
of each type, and leave the labels on all points intact.
-/

namespace WildExchange.Teams.Fourth
open Nat

set_option maxRecDepth 8192

/-- Encode three team counts in decimal. -/
def slots (i j k : ℕ) := 2*i+k + 10*(2*j+i) + 100*(2*k+j)

def ways (i j k : ℕ) :=
  factorial (2*i+k) * factorial (2*j+i) * factorial (2*k+j) /
    (factorial i * factorial j * factorial k)

private def choices := [0,1,2,3]

/-- Slot triples determine their row counts uniquely.
Each field uses 56 bits. -/
def table := (choices.map fun i => (choices.map fun j => (choices.map fun k =>
    ways i j k <<< (56 * slots i j k)).sum).sum).sum

def weight (v : ℕ) := (table >>> (56*v)) % (2^56)

theorem fields :
    ∀ i j k : Fin 4, weight (slots i j k) = ways i j k ∧
      ways i j k * (factorial i * factorial j * factorial k) =
        factorial (2*i.val+k.val) * factorial (2*j.val+i.val) * factorial (2*k.val+j.val) := by
  decide +kernel

theorem all_slots : weight 999 * 216 = fillings := by decide +kernel

/-- Four bits each for AA, AB, AC, BB, BC, CC, in that order from the low end. -/
def digit (e k : ℕ) := (e >>> (4*k)) % 16

private def endpoints (e : ℕ) :=
  2*digit e 0 + 11*digit e 1 + 101*digit e 2 + 20*digit e 3 +
    110*digit e 4 + 200*digit e 5

/-- All nonempty row selections. Slot counts are reversed by complement
in the full board. Thus a bit in allowed v requires nonempty sides
with slot counts t and v-t. -/
private def occupied := (choices.map fun i => (choices.map fun j => (choices.map fun k =>
    if i+j+k = 0 then 0 else 1 <<< slots i j k).sum).sum).sum

def allowed (v : ℕ) :=
  occupied &&& (occupied >>> (999-v)) &&& ((1 <<< v) - 1)

private def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | n+1 => sumTo f n + f (n+1)

private def visit (e k off : ℕ) (next : ℕ → ℕ → ℕ) (mask remain : ℕ) : ℕ :=
  let n := digit e k
  if n == 0 then next mask remain else
    sumTo (fun i => choose n i * next (mask >>> (off*i)) (remain - (i <<< (4*k)))) n

/-- Set all bits obtainable using up to n edges with this endpoint code. -/
private def possible (step prev : ℕ) : ℕ → ℕ
  | 0 => prev
  | n+1 => prev ||| (possible step prev n <<< step)

private def prune (choices : ℕ) (next : ℕ → ℕ → ℕ) (mask remain : ℕ) :=
  if choices &&& mask == 0 then 0 else next mask remain

/-- For a fixed choice of marked groups compute the connected count
of the component of group x. A held group has a positive forced slot
code. Zero means no group. 'part a b' keeps x and the indicated other
groups on this component. The six visits distribute the remaining
unmarked edges. The mask records the possible sizes of the complement,
shifted down by the endpoints already allocated to it. -/
private def step (prior : ℕ → ℕ → ℕ → ℕ → ℕ) (e x y z : ℕ) :=
  let v := endpoints e + x + y + z
  let mask := allowed v
  let p := possible 2 1 (digit e 0)
  let q := possible 11 p (digit e 1)
  let r := possible 20 q (digit e 3)
  let s := possible 101 r (digit e 2)
  let part := fun a b =>
    let extra := y+z-(a+b)
    let use := fun hits k =>
      if hits % 2 == 0 then 0 else
      weight (v-(endpoints k + x + a + b)) * prior k x a b
    let aa := prune p (visit e 0 2 use)
    let ab := prune q (visit e 1 11 aa)
    let bb := prune r (visit e 3 20 ab)
    let ac := prune s (visit e 2 101 bb)
    visit e 5 200 (visit e 4 110 ac) (mask >>> extra) e
  weight v - (part y z + (if y == 0 then 0 else part 0 z) +
    (if z == 0 then 0 else part y 0) + (if y == 0 || z == 0 then 0 else part 0 0))

/-- Removing any admissible nonempty complement leaves strictly fewer
ordinary rows. Nine rows suffice for the two-seed construction. -/
def joined : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0 => fun _ _ _ _ => 0
  | n+1 => step (joined n)

def loss (e x y z : ℕ) : ℕ :=
  unitCost - (joined 9 e x y z * unitCost) / weight 999

end WildExchange.Teams.Fourth
