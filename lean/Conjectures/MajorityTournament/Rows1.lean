module

public import Conjectures.MajorityTournament.RowChecks

/-! # Verification of weighted triples 7 through 13 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem profile7 : Rows 7 8 := row_one (by decide +kernel)

private theorem profile8 : Rows 8 9 := row_one (by decide +kernel)

private theorem profile9 : Rows 9 10 := row_one (by decide +kernel)

private theorem profile10 : Rows 10 11 := row_one (by decide +kernel)

private theorem profile11 : Rows 11 12 := row_one (by decide +kernel)

private theorem profile12 : Rows 12 13 := row_one (by decide +kernel)

private theorem profile13 : Rows 13 14 := row_one (by decide +kernel)

theorem results1 : Rows 7 14 :=
  (row_join (row_join profile7 (row_join profile8 profile9)) (row_join (row_join profile10 profile11) (row_join profile12 profile13)))

end MajorityTournament.Charge
