module

/-!
# Independent 32-bit fields in a natural number

Field zero is least significant. Inputs to comparisons have the top bit clear.
-/

@[expose] public section

namespace MajorityTournament.Lane

def width : Nat := 32
def base : Nat := 4294967296
def guard : Nat := 2147483648

def modulus (n : Nat) : Nat := 1 <<< (width * n)
def digit (a i : Nat) : Nat := (a >>> (width * i)) % base
def bound (n a u : Nat) : Prop := a < modulus n ∧ ∀ i < n, digit a i < u
def rep (n v : Nat) : Nat := ((modulus n - 1) / (base - 1)) * v
def drop (a j : Nat) : Nat := a >>> (width * j)
def shift (n a j : Nat) : Nat := (a <<< (width * j)) % modulus n
def sub (n a j : Nat) : Nat := drop a j % modulus n
def lower (a j : Nat) : Nat := a % modulus j
def upper (a j : Nat) : Nat := a - lower a j
def guardRep (n : Nat) := rep n guard
def geBits (n a b : Nat) := ((a + guardRep n - b) &&& guardRep n)
def leAll (n a b : Nat) : Bool := geBits n b a == guardRep n
def vmax (n a b : Nat) : Nat :=
  let mask := (geBits n a b >>> 31) * (base - 1)
  (a &&& mask) ||| (b &&& (modulus n - 1 - mask))

end MajorityTournament.Lane
