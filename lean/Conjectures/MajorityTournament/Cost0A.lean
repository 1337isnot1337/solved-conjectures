module

public import Conjectures.MajorityTournament.CostBase

/-! # Row checks with 0 internal wins, degrees 3 through 149 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem part0_3 : Checked 0 3 47 :=
  checked_block (by decide +kernel)

private theorem part0_47 : Checked 0 47 60 :=
  checked_block (by decide +kernel)

private theorem part0_60 : Checked 0 60 69 :=
  checked_block (by decide +kernel)

private theorem part0_69 : Checked 0 69 76 :=
  checked_block (by decide +kernel)

private theorem part0_76 : Checked 0 76 82 :=
  checked_block (by decide +kernel)

private theorem part0_82 : Checked 0 82 87 :=
  checked_block (by decide +kernel)

private theorem part0_87 : Checked 0 87 91 :=
  checked_block (by decide +kernel)

private theorem part0_91 : Checked 0 91 95 :=
  checked_block (by decide +kernel)

private theorem part0_95 : Checked 0 95 99 :=
  checked_block (by decide +kernel)

private theorem part0_99 : Checked 0 99 102 :=
  checked_block (by decide +kernel)

private theorem part0_102 : Checked 0 102 105 :=
  checked_block (by decide +kernel)

private theorem part0_105 : Checked 0 105 108 :=
  checked_block (by decide +kernel)

private theorem part0_108 : Checked 0 108 111 :=
  checked_block (by decide +kernel)

private theorem part0_111 : Checked 0 111 114 :=
  checked_block (by decide +kernel)

private theorem part0_114 : Checked 0 114 116 :=
  checked_block (by decide +kernel)

private theorem part0_116 : Checked 0 116 118 :=
  checked_block (by decide +kernel)

private theorem part0_118 : Checked 0 118 120 :=
  checked_block (by decide +kernel)

private theorem part0_120 : Checked 0 120 122 :=
  checked_block (by decide +kernel)

private theorem part0_122 : Checked 0 122 124 :=
  checked_block (by decide +kernel)

private theorem part0_124 : Checked 0 124 126 :=
  checked_block (by decide +kernel)

private theorem part0_126 : Checked 0 126 128 :=
  checked_block (by decide +kernel)

private theorem part0_128 : Checked 0 128 130 :=
  checked_block (by decide +kernel)

private theorem part0_130 : Checked 0 130 132 :=
  checked_block (by decide +kernel)

private theorem part0_132 : Checked 0 132 134 :=
  checked_block (by decide +kernel)

private theorem part0_134 : Checked 0 134 136 :=
  checked_block (by decide +kernel)

private theorem part0_136 : Checked 0 136 138 :=
  checked_block (by decide +kernel)

private theorem part0_138 : Checked 0 138 140 :=
  checked_block (by decide +kernel)

private theorem part0_140 : Checked 0 140 142 :=
  checked_block (by decide +kernel)

private theorem part0_142 : Checked 0 142 143 :=
  checked_block (by decide +kernel)

private theorem part0_143 : Checked 0 143 144 :=
  checked_block (by decide +kernel)

private theorem part0_144 : Checked 0 144 145 :=
  checked_block (by decide +kernel)

private theorem part0_145 : Checked 0 145 146 :=
  checked_block (by decide +kernel)

private theorem part0_146 : Checked 0 146 147 :=
  checked_block (by decide +kernel)

private theorem part0_147 : Checked 0 147 148 :=
  checked_block (by decide +kernel)

private theorem part0_148 : Checked 0 148 149 :=
  checked_block (by decide +kernel)

private theorem part0_149 : Checked 0 149 150 :=
  checked_block (by decide +kernel)

theorem rows0A : Checked 0 3 150 :=
  (checked_join (checked_join (checked_join (checked_join (checked_join part0_3 part0_47) (checked_join part0_60 part0_69)) (checked_join (checked_join part0_76 part0_82) (checked_join part0_87 (checked_join part0_91 part0_95)))) (checked_join (checked_join (checked_join part0_99 part0_102) (checked_join part0_105 part0_108)) (checked_join (checked_join part0_111 part0_114) (checked_join part0_116 (checked_join part0_118 part0_120))))) (checked_join (checked_join (checked_join (checked_join part0_122 part0_124) (checked_join part0_126 part0_128)) (checked_join (checked_join part0_130 part0_132) (checked_join part0_134 (checked_join part0_136 part0_138)))) (checked_join (checked_join (checked_join part0_140 part0_142) (checked_join part0_143 part0_144)) (checked_join (checked_join part0_145 part0_146) (checked_join part0_147 (checked_join part0_148 part0_149))))))

end MajorityTournament.Charge
