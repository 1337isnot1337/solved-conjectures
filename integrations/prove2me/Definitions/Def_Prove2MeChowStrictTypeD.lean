import Mathlib

namespace Prove2MeChowStrictTypeD

open Polynomial
open scoped BigOperators

abbrev Signs (n : ℕ) := Fin n → Bool

def value {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Signs n) (i : Fin n) : ℤ :=
  if s i then -((p i).val+1 : ℤ) else ((p i).val+1 : ℤ)

def descentNumber {n : ℕ} (p : Equiv.Perm (Fin n)) (s : Signs n) : ℕ :=
  let first := if hn : 2 ≤ n then
    if value p s ⟨0, by omega⟩ + value p s ⟨1, by omega⟩ < 0 then 1 else 0
    else 0
  first+((Finset.univ : Finset (Fin (n-1))).filter (fun i =>
    value p s ⟨i.val+1, by have hi := i.isLt; omega⟩ <
      value p s ⟨i.val, by have hi := i.isLt; omega⟩)).card

noncomputable def eulerian (n : ℕ) : Polynomial ℝ :=
  ∑ p : Equiv.Perm (Fin n), ∑ s : Signs n,
    if Even ((Finset.univ.filter (fun i => s i)).card) then X^(descentNumber p s) else 0

end Prove2MeChowStrictTypeD
