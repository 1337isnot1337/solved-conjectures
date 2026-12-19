module

public import Conjectures.MajorityTournament.CostBase

/-! # Row checks with 2 internal wins, degrees 3 through 150 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem part2_3 : Checked 2 3 49 :=
  checked_block (by decide +kernel)

private theorem part2_49 : Checked 2 49 62 :=
  checked_block (by decide +kernel)

private theorem part2_62 : Checked 2 62 71 :=
  checked_block (by decide +kernel)

private theorem part2_71 : Checked 2 71 78 :=
  checked_block (by decide +kernel)

private theorem part2_78 : Checked 2 78 84 :=
  checked_block (by decide +kernel)

private theorem part2_84 : Checked 2 84 89 :=
  checked_block (by decide +kernel)

private theorem part2_89 : Checked 2 89 93 :=
  checked_block (by decide +kernel)

private theorem part2_93 : Checked 2 93 97 :=
  checked_block (by decide +kernel)

private theorem part2_97 : Checked 2 97 101 :=
  checked_block (by decide +kernel)

private theorem part2_101 : Checked 2 101 104 :=
  checked_block (by decide +kernel)

private theorem part2_104 : Checked 2 104 107 :=
  checked_block (by decide +kernel)

private theorem part2_107 : Checked 2 107 110 :=
  checked_block (by decide +kernel)

private theorem part2_110 : Checked 2 110 113 :=
  checked_block (by decide +kernel)

private theorem part2_113 : Checked 2 113 116 :=
  checked_block (by decide +kernel)

private theorem part2_116 : Checked 2 116 118 :=
  checked_block (by decide +kernel)

private theorem part2_118 : Checked 2 118 120 :=
  checked_block (by decide +kernel)

private theorem part2_120 : Checked 2 120 122 :=
  checked_block (by decide +kernel)

private theorem part2_122 : Checked 2 122 124 :=
  checked_block (by decide +kernel)

private theorem part2_124 : Checked 2 124 126 :=
  checked_block (by decide +kernel)

private theorem part2_126 : Checked 2 126 128 :=
  checked_block (by decide +kernel)

private theorem part2_128 : Checked 2 128 130 :=
  checked_block (by decide +kernel)

private theorem part2_130 : Checked 2 130 132 :=
  checked_block (by decide +kernel)

private theorem part2_132 : Checked 2 132 134 :=
  checked_block (by decide +kernel)

private theorem part2_134 : Checked 2 134 136 :=
  checked_block (by decide +kernel)

private theorem part2_136 : Checked 2 136 138 :=
  checked_block (by decide +kernel)

private theorem part2_138 : Checked 2 138 140 :=
  checked_block (by decide +kernel)

private theorem part2_140 : Checked 2 140 142 :=
  checked_block (by decide +kernel)

private theorem part2_142 : Checked 2 142 144 :=
  checked_block (by decide +kernel)

private theorem part2_144 : Checked 2 144 145 :=
  checked_block (by decide +kernel)

private theorem part2_145 : Checked 2 145 146 :=
  checked_block (by decide +kernel)

private theorem part2_146 : Checked 2 146 147 :=
  checked_block (by decide +kernel)

private theorem part2_147 : Checked 2 147 148 :=
  checked_block (by decide +kernel)

private theorem part2_148 : Checked 2 148 149 :=
  checked_block (by decide +kernel)

private theorem part2_149 : Checked 2 149 150 :=
  checked_block (by decide +kernel)

private theorem part2_150 : Checked 2 150 151 :=
  checked_block (by decide +kernel)

theorem rows2A : Checked 2 3 151 :=
  (checked_join (checked_join (checked_join (checked_join (checked_join part2_3 part2_49) (checked_join part2_62 part2_71)) (checked_join (checked_join part2_78 part2_84) (checked_join part2_89 part2_93))) (checked_join (checked_join (checked_join part2_97 part2_101) (checked_join part2_104 part2_107)) (checked_join (checked_join part2_110 part2_113) (checked_join part2_116 (checked_join part2_118 part2_120))))) (checked_join (checked_join (checked_join (checked_join part2_122 part2_124) (checked_join part2_126 part2_128)) (checked_join (checked_join part2_130 part2_132) (checked_join part2_134 (checked_join part2_136 part2_138)))) (checked_join (checked_join (checked_join part2_140 part2_142) (checked_join part2_144 part2_145)) (checked_join (checked_join part2_146 part2_147) (checked_join part2_148 (checked_join part2_149 part2_150))))))

end MajorityTournament.Charge
