import WildColumnExample
import WildExchangeSharp
import WildRepairWitness
import Mathlib.Tactic.FinCases

/-!
# A single pair of exchanges for many switches

At each nonzero centre use either matching of the designated pair
independently on each six-cycle. At centre zero use any of the
three matchings separately on each of the five prisms.
-/

namespace WildExchange.Cycles
open Finset WildFour Cyclic Pairs

private def entry (w i : ℕ) : ℕ := (w >>> (6*i)) % 64

/-- Six-bit entries in row order and the inverse table. The
unpacked rows are in the accompanying note, numbered from zero. -/
def initial : Line where
  toFun
    | none => none
    | some (i,j) =>
      let n := entry 0x1b4894d13103c871411e1427d905518381d5da34a58b018387 (3*i.val+j.val)
      some (⟨n%11,Nat.mod_lt _ (by decide)⟩,⟨n/11%3,Nat.mod_lt _ (by decide)⟩)
  invFun
    | none => none
    | some (i,j) =>
      let n := entry 0xb45429780840224539675f71a6411db10679800d4d53123c3 (11*j.val+i.val)
      some (⟨n/3%11,Nat.mod_lt _ (by decide)⟩,⟨n%3,Nat.mod_lt _ (by decide)⟩)
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def s : Move := ((0,0),(1,0))
def t : Move := ((2,2),(3,1))
def result := change (change initial s) t

def choices (p : Port) := if p.1 = 0 then 243 else 32

private def atStep (p : Port) (a d : ℕ) : Layer :=
  if d = 0 then p.2 else
  if p.1 = 0 then
    p.2 + ⟨a / 3^(d-1) % 3,Nat.mod_lt _ (by decide)⟩
  else if a.testBit (d-1) then 2 * Sample.first p + 1 - p.2 else p.2

def variant (p : Port) (a : ℕ) : Point → Point
  | none => some p
  | some (i,k) =>
    let v := (Sample.params p).2
    let z := (i - get v k).val
    basic (atStep p a (min z (11-z))) v (some (i,k))

def Fits {C : Type*} (F : Factorization Point C) :=
  ∀ c, ∃ p, ∃ a : Fin (choices p), F.mate c = variant p a.val

theorem example_fits : Fits Sample.palette := by
  have eq : ∀ p x, Sample.play p x = variant p 1 x := by decide +kernel
  intro c
  exact ⟨c,⟨1, by unfold choices; split <;> decide⟩,funext (eq c)⟩

theorem apart : Double.separated s t := by unfold Double.separated; decide

theorem orders : result = change (change initial t) s :=
  Double.commute initial s t apart

set_option maxHeartbeats 400000000

private theorem passes : ∀ (p : Port) (a : Fin (choices p)),
    mapTest result (variant p a.val) = false := by
  rintro ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> as_aux_lemma => decide +kernel

variable {C : Type*} [Fintype C] (F : Factorization Point C)

theorem wins (h : Fits F) : bad F result = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨p,a,e⟩ := h c
  have loss := (failedTest_iff F result c).mpr ((mem_bad _ _ c).mp hc)
  change mapTest result (F.mate c) = true at loss
  rw [e, passes p a] at loss
  contradiction

theorem sharp (h : Fits F) (nc : Fintype.card C = 33) :
    HasWildNumber F.colour 22 ∧
    HasWildNumber (fun x y => F.colour (some x) (some y)) 22 :=
  sharp_both (U := Port) F (Equiv.refl Point) (by simp [Port,Block])
    nc result (by decide +kernel) (wins F h)

end WildExchange.Cycles
