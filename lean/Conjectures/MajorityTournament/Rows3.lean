module

public import Conjectures.MajorityTournament.RowChecks

/-! # Verification of weighted triples 21 through 27 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 24000000
set_option maxRecDepth 60000
set_option Elab.async false

private theorem profile21 : Rows 21 22 := row_one (by decide +kernel)

private theorem profile22 : Rows 22 23 := row_one (by decide +kernel)

private theorem profile23 : Rows 23 24 := row_one (by decide +kernel)

private theorem profile24 : Rows 24 25 := row_one (by decide +kernel)

private theorem profile25 : Rows 25 26 := row_one (by decide +kernel)

private theorem profile26 : Rows 26 27 := row_one (by decide +kernel)

private theorem profile27 : Rows 27 28 := row_one (by decide +kernel)

theorem results3 : Rows 21 28 :=
  (row_join (row_join profile21 (row_join profile22 profile23)) (row_join (row_join profile24 profile25) (row_join profile26 profile27)))

end MajorityTournament.Charge
