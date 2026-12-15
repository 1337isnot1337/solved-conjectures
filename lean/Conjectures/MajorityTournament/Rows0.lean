module

public import Conjectures.MajorityTournament.RowChecks

/-! # Verification of weighted triples 0 through 6 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem profile0 : Rows 0 1 := row_one (by decide +kernel)

private theorem profile1 : Rows 1 2 := row_one (by decide +kernel)

private theorem profile2 : Rows 2 3 := row_one (by decide +kernel)

private theorem profile3 : Rows 3 4 := row_one (by decide +kernel)

private theorem profile4 : Rows 4 5 := row_one (by decide +kernel)

private theorem profile5 : Rows 5 6 := row_one (by decide +kernel)

private theorem profile6 : Rows 6 7 := row_one (by decide +kernel)

theorem results0 : Rows 0 7 :=
  (row_join (row_join profile0 (row_join profile1 profile2)) (row_join (row_join profile3 profile4) (row_join profile5 profile6)))

end MajorityTournament.Charge
