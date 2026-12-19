module

public import Conjectures.MajorityTournament.CostBase

/-! # Row checks with 2 internal wins, degrees 151 through 185 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem part2_151 : Checked 2 151 152 :=
  checked_block (by decide +kernel)

private theorem part2_152 : Checked 2 152 153 :=
  checked_block (by decide +kernel)

private theorem part2_153 : Checked 2 153 154 :=
  checked_block (by decide +kernel)

private theorem part2_154 : Checked 2 154 155 :=
  checked_block (by decide +kernel)

private theorem part2_155 : Checked 2 155 156 :=
  checked_block (by decide +kernel)

private theorem part2_156 : Checked 2 156 157 :=
  checked_block (by decide +kernel)

private theorem part2_157 : Checked 2 157 158 :=
  checked_block (by decide +kernel)

private theorem part2_158 : Checked 2 158 159 :=
  checked_block (by decide +kernel)

private theorem part2_159 : Checked 2 159 160 :=
  checked_block (by decide +kernel)

private theorem part2_160 : Checked 2 160 161 :=
  checked_block (by decide +kernel)

private theorem part2_161 : Checked 2 161 162 :=
  checked_block (by decide +kernel)

private theorem part2_162 : Checked 2 162 163 :=
  checked_block (by decide +kernel)

private theorem part2_163 : Checked 2 163 164 :=
  checked_block (by decide +kernel)

private theorem part2_164 : Checked 2 164 165 :=
  checked_block (by decide +kernel)

private theorem part2_165 : Checked 2 165 166 :=
  checked_block (by decide +kernel)

private theorem part2_166 : Checked 2 166 167 :=
  checked_block (by decide +kernel)

private theorem part2_167 : Checked 2 167 168 :=
  checked_block (by decide +kernel)

private theorem part2_168 : Checked 2 168 169 :=
  checked_block (by decide +kernel)

private theorem part2_169 : Checked 2 169 170 :=
  checked_block (by decide +kernel)

private theorem part2_170 : Checked 2 170 171 :=
  checked_block (by decide +kernel)

private theorem part2_171 : Checked 2 171 172 :=
  checked_block (by decide +kernel)

private theorem part2_172 : Checked 2 172 173 :=
  checked_block (by decide +kernel)

private theorem part2_173 : Checked 2 173 174 :=
  checked_block (by decide +kernel)

private theorem part2_174 : Checked 2 174 175 :=
  checked_block (by decide +kernel)

private theorem part2_175 : Checked 2 175 176 :=
  checked_block (by decide +kernel)

private theorem part2_176 : Checked 2 176 177 :=
  checked_block (by decide +kernel)

private theorem part2_177 : Checked 2 177 178 :=
  checked_block (by decide +kernel)

private theorem part2_178 : Checked 2 178 179 :=
  checked_block (by decide +kernel)

private theorem part2_179 : Checked 2 179 180 :=
  checked_block (by decide +kernel)

private theorem part2_180 : Checked 2 180 181 :=
  checked_block (by decide +kernel)

private theorem part2_181 : Checked 2 181 182 :=
  checked_block (by decide +kernel)

private theorem part2_182 : Checked 2 182 183 :=
  checked_block (by decide +kernel)

private theorem part2_183 : Checked 2 183 184 :=
  checked_block (by decide +kernel)

private theorem part2_184 : Checked 2 184 185 :=
  checked_block (by decide +kernel)

private theorem part2_185 : Checked 2 185 186 :=
  checked_block (by decide +kernel)

theorem rows2B : Checked 2 151 186 :=
  (checked_join (checked_join (checked_join (checked_join (checked_join part2_151 part2_152) (checked_join part2_153 part2_154)) (checked_join (checked_join part2_155 part2_156) (checked_join part2_157 part2_158))) (checked_join (checked_join (checked_join part2_159 part2_160) (checked_join part2_161 part2_162)) (checked_join (checked_join part2_163 part2_164) (checked_join part2_165 (checked_join part2_166 part2_167))))) (checked_join (checked_join (checked_join (checked_join part2_168 part2_169) (checked_join part2_170 part2_171)) (checked_join (checked_join part2_172 part2_173) (checked_join part2_174 (checked_join part2_175 part2_176)))) (checked_join (checked_join (checked_join part2_177 part2_178) (checked_join part2_179 part2_180)) (checked_join (checked_join part2_181 part2_182) (checked_join part2_183 (checked_join part2_184 part2_185))))))

end MajorityTournament.Charge
