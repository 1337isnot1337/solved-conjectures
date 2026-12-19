module

public import Conjectures.MajorityTournament.CostBase

/-! # Row checks with 1 internal wins, degrees 150 through 185 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem part1_150 : Checked 1 150 151 :=
  checked_block (by decide +kernel)

private theorem part1_151 : Checked 1 151 152 :=
  checked_block (by decide +kernel)

private theorem part1_152 : Checked 1 152 153 :=
  checked_block (by decide +kernel)

private theorem part1_153 : Checked 1 153 154 :=
  checked_block (by decide +kernel)

private theorem part1_154 : Checked 1 154 155 :=
  checked_block (by decide +kernel)

private theorem part1_155 : Checked 1 155 156 :=
  checked_block (by decide +kernel)

private theorem part1_156 : Checked 1 156 157 :=
  checked_block (by decide +kernel)

private theorem part1_157 : Checked 1 157 158 :=
  checked_block (by decide +kernel)

private theorem part1_158 : Checked 1 158 159 :=
  checked_block (by decide +kernel)

private theorem part1_159 : Checked 1 159 160 :=
  checked_block (by decide +kernel)

private theorem part1_160 : Checked 1 160 161 :=
  checked_block (by decide +kernel)

private theorem part1_161 : Checked 1 161 162 :=
  checked_block (by decide +kernel)

private theorem part1_162 : Checked 1 162 163 :=
  checked_block (by decide +kernel)

private theorem part1_163 : Checked 1 163 164 :=
  checked_block (by decide +kernel)

private theorem part1_164 : Checked 1 164 165 :=
  checked_block (by decide +kernel)

private theorem part1_165 : Checked 1 165 166 :=
  checked_block (by decide +kernel)

private theorem part1_166 : Checked 1 166 167 :=
  checked_block (by decide +kernel)

private theorem part1_167 : Checked 1 167 168 :=
  checked_block (by decide +kernel)

private theorem part1_168 : Checked 1 168 169 :=
  checked_block (by decide +kernel)

private theorem part1_169 : Checked 1 169 170 :=
  checked_block (by decide +kernel)

private theorem part1_170 : Checked 1 170 171 :=
  checked_block (by decide +kernel)

private theorem part1_171 : Checked 1 171 172 :=
  checked_block (by decide +kernel)

private theorem part1_172 : Checked 1 172 173 :=
  checked_block (by decide +kernel)

private theorem part1_173 : Checked 1 173 174 :=
  checked_block (by decide +kernel)

private theorem part1_174 : Checked 1 174 175 :=
  checked_block (by decide +kernel)

private theorem part1_175 : Checked 1 175 176 :=
  checked_block (by decide +kernel)

private theorem part1_176 : Checked 1 176 177 :=
  checked_block (by decide +kernel)

private theorem part1_177 : Checked 1 177 178 :=
  checked_block (by decide +kernel)

private theorem part1_178 : Checked 1 178 179 :=
  checked_block (by decide +kernel)

private theorem part1_179 : Checked 1 179 180 :=
  checked_block (by decide +kernel)

private theorem part1_180 : Checked 1 180 181 :=
  checked_block (by decide +kernel)

private theorem part1_181 : Checked 1 181 182 :=
  checked_block (by decide +kernel)

private theorem part1_182 : Checked 1 182 183 :=
  checked_block (by decide +kernel)

private theorem part1_183 : Checked 1 183 184 :=
  checked_block (by decide +kernel)

private theorem part1_184 : Checked 1 184 185 :=
  checked_block (by decide +kernel)

private theorem part1_185 : Checked 1 185 186 :=
  checked_block (by decide +kernel)

theorem rows1B : Checked 1 150 186 :=
  (checked_join (checked_join (checked_join (checked_join (checked_join part1_150 part1_151) (checked_join part1_152 part1_153)) (checked_join (checked_join part1_154 part1_155) (checked_join part1_156 (checked_join part1_157 part1_158)))) (checked_join (checked_join (checked_join part1_159 part1_160) (checked_join part1_161 part1_162)) (checked_join (checked_join part1_163 part1_164) (checked_join part1_165 (checked_join part1_166 part1_167))))) (checked_join (checked_join (checked_join (checked_join part1_168 part1_169) (checked_join part1_170 part1_171)) (checked_join (checked_join part1_172 part1_173) (checked_join part1_174 (checked_join part1_175 part1_176)))) (checked_join (checked_join (checked_join part1_177 part1_178) (checked_join part1_179 part1_180)) (checked_join (checked_join part1_181 part1_182) (checked_join part1_183 (checked_join part1_184 part1_185))))))

end MajorityTournament.Charge
