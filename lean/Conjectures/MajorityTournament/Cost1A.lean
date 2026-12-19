module

public import Conjectures.MajorityTournament.CostBase

/-! # Row checks with 1 internal wins, degrees 3 through 149 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem part1_3 : Checked 1 3 48 :=
  checked_block (by decide +kernel)

private theorem part1_48 : Checked 1 48 61 :=
  checked_block (by decide +kernel)

private theorem part1_61 : Checked 1 61 70 :=
  checked_block (by decide +kernel)

private theorem part1_70 : Checked 1 70 77 :=
  checked_block (by decide +kernel)

private theorem part1_77 : Checked 1 77 83 :=
  checked_block (by decide +kernel)

private theorem part1_83 : Checked 1 83 88 :=
  checked_block (by decide +kernel)

private theorem part1_88 : Checked 1 88 92 :=
  checked_block (by decide +kernel)

private theorem part1_92 : Checked 1 92 96 :=
  checked_block (by decide +kernel)

private theorem part1_96 : Checked 1 96 100 :=
  checked_block (by decide +kernel)

private theorem part1_100 : Checked 1 100 103 :=
  checked_block (by decide +kernel)

private theorem part1_103 : Checked 1 103 106 :=
  checked_block (by decide +kernel)

private theorem part1_106 : Checked 1 106 109 :=
  checked_block (by decide +kernel)

private theorem part1_109 : Checked 1 109 112 :=
  checked_block (by decide +kernel)

private theorem part1_112 : Checked 1 112 115 :=
  checked_block (by decide +kernel)

private theorem part1_115 : Checked 1 115 117 :=
  checked_block (by decide +kernel)

private theorem part1_117 : Checked 1 117 119 :=
  checked_block (by decide +kernel)

private theorem part1_119 : Checked 1 119 121 :=
  checked_block (by decide +kernel)

private theorem part1_121 : Checked 1 121 123 :=
  checked_block (by decide +kernel)

private theorem part1_123 : Checked 1 123 125 :=
  checked_block (by decide +kernel)

private theorem part1_125 : Checked 1 125 127 :=
  checked_block (by decide +kernel)

private theorem part1_127 : Checked 1 127 129 :=
  checked_block (by decide +kernel)

private theorem part1_129 : Checked 1 129 131 :=
  checked_block (by decide +kernel)

private theorem part1_131 : Checked 1 131 133 :=
  checked_block (by decide +kernel)

private theorem part1_133 : Checked 1 133 135 :=
  checked_block (by decide +kernel)

private theorem part1_135 : Checked 1 135 137 :=
  checked_block (by decide +kernel)

private theorem part1_137 : Checked 1 137 139 :=
  checked_block (by decide +kernel)

private theorem part1_139 : Checked 1 139 141 :=
  checked_block (by decide +kernel)

private theorem part1_141 : Checked 1 141 143 :=
  checked_block (by decide +kernel)

private theorem part1_143 : Checked 1 143 144 :=
  checked_block (by decide +kernel)

private theorem part1_144 : Checked 1 144 145 :=
  checked_block (by decide +kernel)

private theorem part1_145 : Checked 1 145 146 :=
  checked_block (by decide +kernel)

private theorem part1_146 : Checked 1 146 147 :=
  checked_block (by decide +kernel)

private theorem part1_147 : Checked 1 147 148 :=
  checked_block (by decide +kernel)

private theorem part1_148 : Checked 1 148 149 :=
  checked_block (by decide +kernel)

private theorem part1_149 : Checked 1 149 150 :=
  checked_block (by decide +kernel)

theorem rows1A : Checked 1 3 150 :=
  (checked_join (checked_join (checked_join (checked_join (checked_join part1_3 part1_48) (checked_join part1_61 part1_70)) (checked_join (checked_join part1_77 part1_83) (checked_join part1_88 part1_92))) (checked_join (checked_join (checked_join part1_96 part1_100) (checked_join part1_103 part1_106)) (checked_join (checked_join part1_109 part1_112) (checked_join part1_115 (checked_join part1_117 part1_119))))) (checked_join (checked_join (checked_join (checked_join part1_121 part1_123) (checked_join part1_125 part1_127)) (checked_join (checked_join part1_129 part1_131) (checked_join part1_133 (checked_join part1_135 part1_137)))) (checked_join (checked_join (checked_join part1_139 part1_141) (checked_join part1_143 part1_144)) (checked_join (checked_join part1_145 part1_146) (checked_join part1_147 (checked_join part1_148 part1_149))))))

end MajorityTournament.Charge
