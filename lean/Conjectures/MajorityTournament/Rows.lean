module

public import Conjectures.MajorityTournament.Rows0
public import Conjectures.MajorityTournament.Rows1
public import Conjectures.MajorityTournament.Rows2
public import Conjectures.MajorityTournament.Rows3

/-! # The checks cover the 28 weighted triples -/

@[expose] public section

namespace MajorityTournament.Charge

theorem verified_rows : Rows 0 28 :=
  row_join (row_join results0 results1) (row_join results2 results3)

end MajorityTournament.Charge
