import WildFourthStore

/-! # Component costs in rows 96 to 111 -/

namespace WildExchange.Teams.Fourth

set_option maxHeartbeats 2000000000
set_option maxRecDepth 8192

theorem block6 : ∀ r c : Fin 16, correct (1536+16*r.val+c.val) = true := by
  intro r c
  fin_cases r <;> fin_cases c <;> as_aux_lemma => decide +kernel

end WildExchange.Teams.Fourth
