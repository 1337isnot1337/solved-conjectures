module

public import Conjectures.MajorityTournament.CostBase

/-! # Row checks with 0 internal wins, degrees 150 through 185 -/

@[expose] public section

namespace MajorityTournament.Charge

set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

private theorem part0_150 : Checked 0 150 151 :=
  checked_block (by decide +kernel)

private theorem part0_151 : Checked 0 151 152 :=
  checked_block (by decide +kernel)

private theorem part0_152 : Checked 0 152 153 :=
  checked_block (by decide +kernel)

private theorem part0_153 : Checked 0 153 154 :=
  checked_block (by decide +kernel)

private theorem part0_154 : Checked 0 154 155 :=
  checked_block (by decide +kernel)

private theorem part0_155 : Checked 0 155 156 :=
  checked_block (by decide +kernel)

private theorem part0_156 : Checked 0 156 157 :=
  checked_block (by decide +kernel)

private theorem part0_157 : Checked 0 157 158 :=
  checked_block (by decide +kernel)

private theorem part0_158 : Checked 0 158 159 :=
  checked_block (by decide +kernel)

private theorem part0_159 : Checked 0 159 160 :=
  checked_block (by decide +kernel)

private theorem part0_160 : Checked 0 160 161 :=
  checked_block (by decide +kernel)

private theorem part0_161 : Checked 0 161 162 :=
  checked_block (by decide +kernel)

private theorem part0_162 : Checked 0 162 163 :=
  checked_block (by decide +kernel)

private theorem part0_163 : Checked 0 163 164 :=
  checked_block (by decide +kernel)

private theorem part0_164 : Checked 0 164 165 :=
  checked_block (by decide +kernel)

private theorem part0_165 : Checked 0 165 166 :=
  checked_block (by decide +kernel)

private theorem part0_166 : Checked 0 166 167 :=
  checked_block (by decide +kernel)

private theorem part0_167 : Checked 0 167 168 :=
  checked_block (by decide +kernel)

private theorem part0_168 : Checked 0 168 169 :=
  checked_block (by decide +kernel)

private theorem part0_169 : Checked 0 169 170 :=
  checked_block (by decide +kernel)

private theorem part0_170 : Checked 0 170 171 :=
  checked_block (by decide +kernel)

private theorem part0_171 : Checked 0 171 172 :=
  checked_block (by decide +kernel)

private theorem part0_172 : Checked 0 172 173 :=
  checked_block (by decide +kernel)

private theorem part0_173 : Checked 0 173 174 :=
  checked_block (by decide +kernel)

private theorem part0_174 : Checked 0 174 175 :=
  checked_block (by decide +kernel)

private theorem part0_175 : Checked 0 175 176 :=
  checked_block (by decide +kernel)

private theorem part0_176 : Checked 0 176 177 :=
  checked_block (by decide +kernel)

private theorem part0_177 : Checked 0 177 178 :=
  checked_block (by decide +kernel)

private theorem part0_178 : Checked 0 178 179 :=
  checked_block (by decide +kernel)

private theorem part0_179 : Checked 0 179 180 :=
  checked_block (by decide +kernel)

private theorem part0_180 : Checked 0 180 181 :=
  checked_block (by decide +kernel)

private theorem part0_181 : Checked 0 181 182 :=
  checked_block (by decide +kernel)

private theorem part0_182 : Checked 0 182 183 :=
  checked_block (by decide +kernel)

private theorem part0_183 : Checked 0 183 184 :=
  checked_block (by decide +kernel)

private theorem part0_184 : Checked 0 184 185 :=
  checked_block (by decide +kernel)

private theorem part0_185 : Checked 0 185 186 :=
  checked_block (by decide +kernel)

theorem rows0B : Checked 0 150 186 :=
  (checked_join (checked_join (checked_join (checked_join (checked_join part0_150 part0_151) (checked_join part0_152 part0_153)) (checked_join (checked_join part0_154 part0_155) (checked_join part0_156 (checked_join part0_157 part0_158)))) (checked_join (checked_join (checked_join part0_159 part0_160) (checked_join part0_161 part0_162)) (checked_join (checked_join part0_163 part0_164) (checked_join part0_165 (checked_join part0_166 part0_167))))) (checked_join (checked_join (checked_join (checked_join part0_168 part0_169) (checked_join part0_170 part0_171)) (checked_join (checked_join part0_172 part0_173) (checked_join part0_174 (checked_join part0_175 part0_176)))) (checked_join (checked_join (checked_join part0_177 part0_178) (checked_join part0_179 part0_180)) (checked_join (checked_join part0_181 part0_182) (checked_join part0_183 (checked_join part0_184 part0_185))))))

end MajorityTournament.Charge
