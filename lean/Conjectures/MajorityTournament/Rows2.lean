module

public import Conjectures.MajorityTournament.RowChecks

/-! # Verification of weighted triples 14 through 20 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem profile14 : Rows 14 15 := row_one (by decide +kernel)

private theorem profile15 : Rows 15 16 := row_one (by decide +kernel)

private theorem profile16 : Rows 16 17 := row_one (by decide +kernel)

private theorem profile17 : Rows 17 18 := row_one (by decide +kernel)

private theorem profile18 : Rows 18 19 := row_one (by decide +kernel)

private theorem profile19 : Rows 19 20 := row_one (by decide +kernel)

private theorem profile20 : Rows 20 21 := row_one (by decide +kernel)

theorem results2 : Rows 14 21 :=
  (row_join (row_join profile14 (row_join profile15 profile16)) (row_join (row_join profile17 profile18) (row_join profile19 profile20)))

end MajorityTournament.Charge
