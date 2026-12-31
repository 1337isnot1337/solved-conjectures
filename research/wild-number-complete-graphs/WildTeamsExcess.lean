import WildTeamsProfiles
import Mathlib.Tactic.FinCases

/-! # The finite exceptional calculation -/

namespace WildExchange.Teams

set_option maxHeartbeats 8000000
private theorem row0 : ∀ t u : Fin 2, ∀ rev : Bool,
    Certificate ⟨0, t.val+1, u.val, rev⟩ := by decide +kernel

private theorem row1 : ∀ t u : Fin 2, ∀ rev : Bool,
    Certificate ⟨1, t.val+1, u.val, rev⟩ := by decide +kernel

private theorem row2 : ∀ t u : Fin 2, ∀ rev : Bool,
    Certificate ⟨2, t.val+1, u.val, rev⟩ := by decide +kernel

private theorem row3 : ∀ t u : Fin 2, ∀ rev : Bool,
    Certificate ⟨3, t.val+1, u.val, rev⟩ := by decide +kernel

private theorem row4 : ∀ t u : Fin 2, ∀ rev : Bool,
    Certificate ⟨4, t.val+1, u.val, rev⟩ := by decide +kernel

private theorem row5 : ∀ t u : Fin 2, ∀ rev : Bool,
    Certificate ⟨5, t.val+1, u.val, rev⟩ := by decide +kernel

/-- Each valid case has 1,000 choices. Over all of them the cost above
the allowance has average at most 9,900 parts per million. -/
theorem exceptional : ∀ r : Fin 6, ∀ t u : Fin 2, ∀ rev : Bool,
    Certificate ⟨r.val,t.val+1,u.val,rev⟩ := by
  intro r
  fin_cases r
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
end WildExchange.Teams
