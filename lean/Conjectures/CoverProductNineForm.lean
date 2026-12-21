import Conjectures.CoverProductCore
import Mathlib.Tactic.Sat.FromLRAT
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace CoverProduct.Nine
open Finset
noncomputable section


open Sat

abbrev Point := Fin 9
abbrev Block := Finset Point

structure Form (N : Block → Prop) : Prop where
  first : N {0,1,2,3}
  second : N {0,4,5,6}
  extend : ∀ T : Block, T.card = 3 → ∃ x ∉ T, N (insert x T)
  meet : ∀ A B, N A → N B → (A ∩ B).Nonempty
  omitZero : ∃ A, N A ∧ A.card = 4 ∧ 0 ∉ A

end
end CoverProduct.Nine
