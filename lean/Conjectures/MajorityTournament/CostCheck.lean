module

public import Conjectures.MajorityTournament.Cost0A
public import Conjectures.MajorityTournament.Cost0B
public import Conjectures.MajorityTournament.Cost1A
public import Conjectures.MajorityTournament.Cost1B
public import Conjectures.MajorityTournament.Cost2A
public import Conjectures.MajorityTournament.Cost2B

/-!
# The three ranges of internal win counts cover the finite computation
-/

@[expose] public section

namespace MajorityTournament.Charge

theorem checks : Checks early late := by
  intro c hc
  rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl
  · exact checked_join rows0A rows0B
  · exact checked_join rows1A rows1B
  · exact checked_join rows2A rows2B

end MajorityTournament.Charge
