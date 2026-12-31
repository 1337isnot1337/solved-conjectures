import WildCycleTight

/-!
# Five edges detecting an obstruction to a single switch

Index the seventeen edges of colour zero. For each five of
them there is another colour with exactly two edges inside the
ten points. Count both ends of each internal edge.
-/

namespace WildExchange.Cycles.Obstruction
open Finset WildFour Cyclic Build

abbrev Index := Fin 17

private def read (w i : ℕ) := (w >>> (6*i)) % 64

private def number : Point → ℕ
  | none => 33
  | some (i,j) => 11*j.val + i.val

def endpoints : (Index × Bool) ≃ Point where
  toFun r :=
    let z := read 0x79d71b6995155a07c61c861785349140f38d30b2891440c2040 (r.1.val + if r.2 then 17 else 0)
    if z = 33 then none else some (⟨z%11,by omega⟩,⟨z/11%3,by omega⟩)
  invFun x :=
    let z := read 0x4585e181f79d71349969b40f38d30b2892071945561440c2040 (number x)
    (⟨z%17,by omega⟩,decide (17 ≤ z))
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def anchor : Port := (0,0)

theorem paired : ∀ i b, mate both anchor (endpoints (i,b)) = endpoints (i,!b) := by
  decide +kernel

def slot (c : Port) (p : Index × Bool) :=
  (endpoints.symm (mate both c (endpoints p))).1

def ports (L : List Index) : List (Index × Bool) :=
  L.flatMap fun i => [(i,false),(i,true)]

def test (c : Port) (L : List Index) : Bool :=
  (ports L).countP (fun p => L.contains (slot c p)) == 4

private def colours : List Port :=
  [(1,0),(2,2),(4,0),(7,1),(9,0),(6,1),(8,0),(7,2),(3,0),
   (2,1),(10,2),(6,2),(10,0),(4,1),(6,0),(5,0),(10,1)]

private def found (a b c d e : Index) :=
  colours.any fun h => test h [a,b,c,d,e]

set_option maxHeartbeats 600000000
set_option maxRecDepth 8192

private theorem cases_one (a : Index) : ∀ b : Index, a < b →
    ∀ c : Index, b < c → ∀ d : Index, c < d → ∀ e : Index, d < e →
    found a b c d e = true := by
  fin_cases a <;> intro b <;> fin_cases b <;> as_aux_lemma => decide +kernel

theorem edges {a b c d e : Index} (i : a < b) (j : b < c) (k : c < d) (l : d < e) :
    ∃ z, test z [a,b,c,d,e] = true := by
  obtain ⟨z,_,ok⟩ := List.any_eq_true.mp (cases_one a b i c j d k e l)
  exact ⟨z,ok⟩

end WildExchange.Cycles.Obstruction
