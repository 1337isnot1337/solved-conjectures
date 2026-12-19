import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow10

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow10.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W10

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 5010 ≠ 3 ∧ v k 1296 5028 ≠ 3 ∧ v k 1296 5046 ≠ 3 ∧ v k 1296 5052 ≠ 3 ∧ v k 1296 5064 ≠ 3 ∧ v k 1296 5100 ≠ 3 ∧ v k 1296 5124 ≠ 3 ∧ v k 1296 5130 ≠ 3

private theorem l2 (k : Nat) : ((v k 6 22) = 0) → ((v k 6 22) = 1) → False := distinct01 (v k 6 22)

private theorem l8 (k : Nat) : ((v k 6 23) ≠ 0) → ((v k 6 23) ≠ 1) → ((v k 6 23) ≠ 2) → ((v k 6 23) ≠ 3) → False := allVals (v k 6 23)

private theorem l38 (k : Nat) : ((v k 12 45) = 0) → ((v k 12 45) = 2) → False := distinct02 (v k 12 45)

private theorem l40 (k : Nat) : ((v k 12 45) = 1) → ((v k 12 45) = 2) → False := distinct12 (v k 12 45)

private theorem l43 (k : Nat) : ((v k 12 46) ≠ 0) → ((v k 12 46) ≠ 1) → ((v k 12 46) ≠ 2) → ((v k 12 46) ≠ 3) → False := allVals (v k 12 46)

private theorem l44 (k : Nat) : ((v k 12 46) = 0) → ((v k 12 46) = 1) → False := distinct01 (v k 12 46)

private theorem l45 (k : Nat) : ((v k 12 46) = 0) → ((v k 12 46) = 2) → False := distinct02 (v k 12 46)

private theorem l50 (k : Nat) : ((v k 12 47) ≠ 0) → ((v k 12 47) ≠ 1) → ((v k 12 47) ≠ 2) → ((v k 12 47) ≠ 3) → False := allVals (v k 12 47)

private theorem l65 (k : Nat) : ((v k 16 63) = 0) → ((v k 16 63) = 1) → False := distinct01 (v k 16 63)

private theorem l80 (k : Nat) : ((v k 18 66) = 0) → ((v k 18 66) = 2) → False := distinct02 (v k 18 66)

private theorem l85 (k : Nat) : ((v k 18 67) ≠ 0) → ((v k 18 67) ≠ 1) → ((v k 18 67) ≠ 2) → ((v k 18 67) ≠ 3) → False := allVals (v k 18 67)

private theorem l99 (k : Nat) : ((v k 18 69) ≠ 0) → ((v k 18 69) ≠ 1) → ((v k 18 69) ≠ 2) → ((v k 18 69) ≠ 3) → False := allVals (v k 18 69)

private theorem l100 (k : Nat) : ((v k 18 69) = 0) → ((v k 18 69) = 1) → False := distinct01 (v k 18 69)

private theorem l101 (k : Nat) : ((v k 18 69) = 0) → ((v k 18 69) = 2) → False := distinct02 (v k 18 69)

private theorem l113 (k : Nat) : ((v k 18 71) ≠ 0) → ((v k 18 71) ≠ 1) → ((v k 18 71) ≠ 2) → ((v k 18 71) ≠ 3) → False := allVals (v k 18 71)

private theorem l121 (k : Nat) : ((v k 24 91) = 0) → ((v k 24 91) = 1) → False := distinct01 (v k 24 91)

private theorem l127 (k : Nat) : ((v k 24 92) ≠ 0) → ((v k 24 92) ≠ 1) → ((v k 24 92) ≠ 2) → ((v k 24 92) ≠ 3) → False := allVals (v k 24 92)

private theorem l141 (k : Nat) : ((v k 24 94) ≠ 0) → ((v k 24 94) ≠ 1) → ((v k 24 94) ≠ 2) → ((v k 24 94) ≠ 3) → False := allVals (v k 24 94)

private theorem l148 (k : Nat) : ((v k 24 95) ≠ 0) → ((v k 24 95) ≠ 1) → ((v k 24 95) ≠ 2) → ((v k 24 95) ≠ 3) → False := allVals (v k 24 95)

private theorem l177 (k : Nat) : ((v k 36 134) = 0) → ((v k 36 134) = 1) → False := distinct01 (v k 36 134)

private theorem l178 (k : Nat) : ((v k 36 134) = 0) → ((v k 36 134) = 2) → False := distinct02 (v k 36 134)

private theorem l183 (k : Nat) : ((v k 36 135) ≠ 0) → ((v k 36 135) ≠ 1) → ((v k 36 135) ≠ 2) → ((v k 36 135) ≠ 3) → False := allVals (v k 36 135)

private theorem l191 (k : Nat) : ((v k 36 136) = 0) → ((v k 36 136) = 1) → False := distinct01 (v k 36 136)

private theorem l197 (k : Nat) : ((v k 36 137) ≠ 0) → ((v k 36 137) ≠ 1) → ((v k 36 137) ≠ 2) → ((v k 36 137) ≠ 3) → False := allVals (v k 36 137)

private theorem l204 (k : Nat) : ((v k 36 138) ≠ 0) → ((v k 36 138) ≠ 1) → ((v k 36 138) ≠ 2) → ((v k 36 138) ≠ 3) → False := allVals (v k 36 138)

private theorem l211 (k : Nat) : ((v k 36 139) ≠ 0) → ((v k 36 139) ≠ 1) → ((v k 36 139) ≠ 2) → ((v k 36 139) ≠ 3) → False := allVals (v k 36 139)

private theorem l225 (k : Nat) : ((v k 36 141) ≠ 0) → ((v k 36 141) ≠ 1) → ((v k 36 141) ≠ 2) → ((v k 36 141) ≠ 3) → False := allVals (v k 36 141)

private theorem l226 (k : Nat) : ((v k 36 141) = 0) → ((v k 36 141) = 1) → False := distinct01 (v k 36 141)

private theorem l236 (k : Nat) : ((v k 36 142) = 1) → ((v k 36 142) = 2) → False := distinct12 (v k 36 142)

private theorem l260 (k : Nat) : ((v k 48 187) ≠ 0) → ((v k 48 187) ≠ 1) → ((v k 48 187) ≠ 2) → ((v k 48 187) ≠ 3) → False := allVals (v k 48 187)

private theorem l267 (k : Nat) : ((v k 48 188) ≠ 0) → ((v k 48 188) ≠ 1) → ((v k 48 188) ≠ 2) → ((v k 48 188) ≠ 3) → False := allVals (v k 48 188)

private theorem l274 (k : Nat) : ((v k 48 189) ≠ 0) → ((v k 48 189) ≠ 1) → ((v k 48 189) ≠ 2) → ((v k 48 189) ≠ 3) → False := allVals (v k 48 189)

private theorem l278 (k : Nat) : ((v k 48 189) = 1) → ((v k 48 189) = 2) → False := distinct12 (v k 48 189)

private theorem l281 (k : Nat) : ((v k 48 190) ≠ 0) → ((v k 48 190) ≠ 1) → ((v k 48 190) ≠ 2) → ((v k 48 190) ≠ 3) → False := allVals (v k 48 190)

private theorem l295 (k : Nat) : ((v k 54 209) ≠ 0) → ((v k 54 209) ≠ 1) → ((v k 54 209) ≠ 2) → ((v k 54 209) ≠ 3) → False := allVals (v k 54 209)

private theorem l309 (k : Nat) : ((v k 54 211) ≠ 0) → ((v k 54 211) ≠ 1) → ((v k 54 211) ≠ 2) → ((v k 54 211) ≠ 3) → False := allVals (v k 54 211)

private theorem l313 (k : Nat) : ((v k 54 211) = 1) → ((v k 54 211) = 2) → False := distinct12 (v k 54 211)

private theorem l320 (k : Nat) : ((v k 54 212) = 1) → ((v k 54 212) = 2) → False := distinct12 (v k 54 212)

private theorem l344 (k : Nat) : ((v k 72 275) ≠ 0) → ((v k 72 275) ≠ 1) → ((v k 72 275) ≠ 2) → ((v k 72 275) ≠ 3) → False := allVals (v k 72 275)

private theorem l352 (k : Nat) : ((v k 72 276) = 0) → ((v k 72 276) = 1) → False := distinct01 (v k 72 276)

private theorem l358 (k : Nat) : ((v k 72 277) ≠ 0) → ((v k 72 277) ≠ 1) → ((v k 72 277) ≠ 2) → ((v k 72 277) ≠ 3) → False := allVals (v k 72 277)

private theorem l362 (k : Nat) : ((v k 72 277) = 1) → ((v k 72 277) = 2) → False := distinct12 (v k 72 277)

private theorem l365 (k : Nat) : ((v k 72 278) ≠ 0) → ((v k 72 278) ≠ 1) → ((v k 72 278) ≠ 2) → ((v k 72 278) ≠ 3) → False := allVals (v k 72 278)

private theorem l379 (k : Nat) : ((v k 72 280) ≠ 0) → ((v k 72 280) ≠ 1) → ((v k 72 280) ≠ 2) → ((v k 72 280) ≠ 3) → False := allVals (v k 72 280)

private theorem l381 (k : Nat) : ((v k 72 280) = 0) → ((v k 72 280) = 2) → False := distinct02 (v k 72 280)

private theorem l386 (k : Nat) : ((v k 72 281) ≠ 0) → ((v k 72 281) ≠ 1) → ((v k 72 281) ≠ 2) → ((v k 72 281) ≠ 3) → False := allVals (v k 72 281)

private theorem l388 (k : Nat) : ((v k 72 281) = 0) → ((v k 72 281) = 2) → False := distinct02 (v k 72 281)

private theorem l393 (k : Nat) : ((v k 72 282) ≠ 0) → ((v k 72 282) ≠ 1) → ((v k 72 282) ≠ 2) → ((v k 72 282) ≠ 3) → False := allVals (v k 72 282)

private theorem l400 (k : Nat) : ((v k 72 283) ≠ 0) → ((v k 72 283) ≠ 1) → ((v k 72 283) ≠ 2) → ((v k 72 283) ≠ 3) → False := allVals (v k 72 283)

private theorem l407 (k : Nat) : ((v k 72 284) ≠ 0) → ((v k 72 284) ≠ 1) → ((v k 72 284) ≠ 2) → ((v k 72 284) ≠ 3) → False := allVals (v k 72 284)

private theorem l411 (k : Nat) : ((v k 72 284) = 1) → ((v k 72 284) = 2) → False := distinct12 (v k 72 284)

private theorem l414 (k : Nat) : ((v k 72 285) ≠ 0) → ((v k 72 285) ≠ 1) → ((v k 72 285) ≠ 2) → ((v k 72 285) ≠ 3) → False := allVals (v k 72 285)

private theorem l460 (k : Nat) : ((v k 108 417) = 1) → ((v k 108 417) = 2) → False := distinct12 (v k 108 417)

private theorem l463 (k : Nat) : ((v k 108 418) ≠ 0) → ((v k 108 418) ≠ 1) → ((v k 108 418) ≠ 2) → ((v k 108 418) ≠ 3) → False := allVals (v k 108 418)

private theorem l464 (k : Nat) : ((v k 108 418) = 0) → ((v k 108 418) = 1) → False := distinct01 (v k 108 418)

private theorem l470 (k : Nat) : ((v k 108 419) ≠ 0) → ((v k 108 419) ≠ 1) → ((v k 108 419) ≠ 2) → ((v k 108 419) ≠ 3) → False := allVals (v k 108 419)

private theorem l478 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 420) = 1) → False := distinct01 (v k 108 420)

private theorem l479 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 420) = 2) → False := distinct02 (v k 108 420)

private theorem l484 (k : Nat) : ((v k 108 421) ≠ 0) → ((v k 108 421) ≠ 1) → ((v k 108 421) ≠ 2) → ((v k 108 421) ≠ 3) → False := allVals (v k 108 421)

private theorem l491 (k : Nat) : ((v k 108 422) ≠ 0) → ((v k 108 422) ≠ 1) → ((v k 108 422) ≠ 2) → ((v k 108 422) ≠ 3) → False := allVals (v k 108 422)

private theorem l498 (k : Nat) : ((v k 108 423) ≠ 0) → ((v k 108 423) ≠ 1) → ((v k 108 423) ≠ 2) → ((v k 108 423) ≠ 3) → False := allVals (v k 108 423)

private theorem l505 (k : Nat) : ((v k 108 424) ≠ 0) → ((v k 108 424) ≠ 1) → ((v k 108 424) ≠ 2) → ((v k 108 424) ≠ 3) → False := allVals (v k 108 424)

private theorem l506 (k : Nat) : ((v k 108 424) = 0) → ((v k 108 424) = 1) → False := distinct01 (v k 108 424)

private theorem l512 (k : Nat) : ((v k 108 425) ≠ 0) → ((v k 108 425) ≠ 1) → ((v k 108 425) ≠ 2) → ((v k 108 425) ≠ 3) → False := allVals (v k 108 425)

private theorem l513 (k : Nat) : ((v k 108 425) = 0) → ((v k 108 425) = 1) → False := distinct01 (v k 108 425)

private theorem l526 (k : Nat) : ((v k 108 427) ≠ 0) → ((v k 108 427) ≠ 1) → ((v k 108 427) ≠ 2) → ((v k 108 427) ≠ 3) → False := allVals (v k 108 427)

private theorem l547 (k : Nat) : ((v k 144 553) ≠ 0) → ((v k 144 553) ≠ 1) → ((v k 144 553) ≠ 2) → ((v k 144 553) ≠ 3) → False := allVals (v k 144 553)

private theorem l554 (k : Nat) : ((v k 144 554) ≠ 0) → ((v k 144 554) ≠ 1) → ((v k 144 554) ≠ 2) → ((v k 144 554) ≠ 3) → False := allVals (v k 144 554)

private theorem l561 (k : Nat) : ((v k 144 555) ≠ 0) → ((v k 144 555) ≠ 1) → ((v k 144 555) ≠ 2) → ((v k 144 555) ≠ 3) → False := allVals (v k 144 555)

private theorem l575 (k : Nat) : ((v k 144 557) ≠ 0) → ((v k 144 557) ≠ 1) → ((v k 144 557) ≠ 2) → ((v k 144 557) ≠ 3) → False := allVals (v k 144 557)

private theorem l610 (k : Nat) : ((v k 144 563) ≠ 0) → ((v k 144 563) ≠ 1) → ((v k 144 563) ≠ 2) → ((v k 144 563) ≠ 3) → False := allVals (v k 144 563)

private theorem l618 (k : Nat) : ((v k 144 564) = 0) → ((v k 144 564) = 1) → False := distinct01 (v k 144 564)

private theorem l619 (k : Nat) : ((v k 144 564) = 0) → ((v k 144 564) = 2) → False := distinct02 (v k 144 564)

private theorem l624 (k : Nat) : ((v k 144 565) ≠ 0) → ((v k 144 565) ≠ 1) → ((v k 144 565) ≠ 2) → ((v k 144 565) ≠ 3) → False := allVals (v k 144 565)

private theorem l631 (k : Nat) : ((v k 144 566) ≠ 0) → ((v k 144 566) ≠ 1) → ((v k 144 566) ≠ 2) → ((v k 144 566) ≠ 3) → False := allVals (v k 144 566)

private theorem l645 (k : Nat) : ((v k 144 568) ≠ 0) → ((v k 144 568) ≠ 1) → ((v k 144 568) ≠ 2) → ((v k 144 568) ≠ 3) → False := allVals (v k 144 568)

private theorem l680 (k : Nat) : ((v k 162 625) ≠ 0) → ((v k 162 625) ≠ 1) → ((v k 162 625) ≠ 2) → ((v k 162 625) ≠ 3) → False := allVals (v k 162 625)

private theorem l701 (k : Nat) : ((v k 162 631) ≠ 0) → ((v k 162 631) ≠ 1) → ((v k 162 631) ≠ 2) → ((v k 162 631) ≠ 3) → False := allVals (v k 162 631)

private theorem l729 (k : Nat) : ((v k 162 637) ≠ 0) → ((v k 162 637) ≠ 1) → ((v k 162 637) ≠ 2) → ((v k 162 637) ≠ 3) → False := allVals (v k 162 637)

private theorem l743 (k : Nat) : ((v k 162 639) ≠ 0) → ((v k 162 639) ≠ 1) → ((v k 162 639) ≠ 2) → ((v k 162 639) ≠ 3) → False := allVals (v k 162 639)

private theorem l771 (k : Nat) : ((v k 216 832) ≠ 0) → ((v k 216 832) ≠ 1) → ((v k 216 832) ≠ 2) → ((v k 216 832) ≠ 3) → False := allVals (v k 216 832)

private theorem l785 (k : Nat) : ((v k 216 834) ≠ 0) → ((v k 216 834) ≠ 1) → ((v k 216 834) ≠ 2) → ((v k 216 834) ≠ 3) → False := allVals (v k 216 834)

private theorem l792 (k : Nat) : ((v k 216 835) ≠ 0) → ((v k 216 835) ≠ 1) → ((v k 216 835) ≠ 2) → ((v k 216 835) ≠ 3) → False := allVals (v k 216 835)

private theorem l799 (k : Nat) : ((v k 216 836) ≠ 0) → ((v k 216 836) ≠ 1) → ((v k 216 836) ≠ 2) → ((v k 216 836) ≠ 3) → False := allVals (v k 216 836)

private theorem l813 (k : Nat) : ((v k 216 838) ≠ 0) → ((v k 216 838) ≠ 1) → ((v k 216 838) ≠ 2) → ((v k 216 838) ≠ 3) → False := allVals (v k 216 838)

private theorem l828 (k : Nat) : ((v k 216 840) = 0) → ((v k 216 840) = 1) → False := distinct01 (v k 216 840)

private theorem l834 (k : Nat) : ((v k 216 841) ≠ 0) → ((v k 216 841) ≠ 1) → ((v k 216 841) ≠ 2) → ((v k 216 841) ≠ 3) → False := allVals (v k 216 841)

private theorem l835 (k : Nat) : ((v k 216 841) = 0) → ((v k 216 841) = 1) → False := distinct01 (v k 216 841)

private theorem l841 (k : Nat) : ((v k 216 842) ≠ 0) → ((v k 216 842) ≠ 1) → ((v k 216 842) ≠ 2) → ((v k 216 842) ≠ 3) → False := allVals (v k 216 842)

private theorem l845 (k : Nat) : ((v k 216 842) = 1) → ((v k 216 842) = 2) → False := distinct12 (v k 216 842)

private theorem l848 (k : Nat) : ((v k 216 843) ≠ 0) → ((v k 216 843) ≠ 1) → ((v k 216 843) ≠ 2) → ((v k 216 843) ≠ 3) → False := allVals (v k 216 843)

private theorem l855 (k : Nat) : ((v k 216 844) ≠ 0) → ((v k 216 844) ≠ 1) → ((v k 216 844) ≠ 2) → ((v k 216 844) ≠ 3) → False := allVals (v k 216 844)

private theorem l870 (k : Nat) : ((v k 216 846) = 0) → ((v k 216 846) = 1) → False := distinct01 (v k 216 846)

private theorem l871 (k : Nat) : ((v k 216 846) = 0) → ((v k 216 846) = 2) → False := distinct02 (v k 216 846)

private theorem l876 (k : Nat) : ((v k 216 847) ≠ 0) → ((v k 216 847) ≠ 1) → ((v k 216 847) ≠ 2) → ((v k 216 847) ≠ 3) → False := allVals (v k 216 847)

private theorem l887 (k : Nat) : ((v k 216 848) = 1) → ((v k 216 848) = 2) → False := distinct12 (v k 216 848)

private theorem l890 (k : Nat) : ((v k 216 849) ≠ 0) → ((v k 216 849) ≠ 1) → ((v k 216 849) ≠ 2) → ((v k 216 849) ≠ 3) → False := allVals (v k 216 849)

private theorem l891 (k : Nat) : ((v k 216 849) = 0) → ((v k 216 849) = 1) → False := distinct01 (v k 216 849)

private theorem l897 (k : Nat) : ((v k 216 850) ≠ 0) → ((v k 216 850) ≠ 1) → ((v k 216 850) ≠ 2) → ((v k 216 850) ≠ 3) → False := allVals (v k 216 850)

private theorem l899 (k : Nat) : ((v k 216 850) = 0) → ((v k 216 850) = 2) → False := distinct02 (v k 216 850)

private theorem l904 (k : Nat) : ((v k 216 851) ≠ 0) → ((v k 216 851) ≠ 1) → ((v k 216 851) ≠ 2) → ((v k 216 851) ≠ 3) → False := allVals (v k 216 851)

private theorem l918 (k : Nat) : ((v k 216 853) ≠ 0) → ((v k 216 853) ≠ 1) → ((v k 216 853) ≠ 2) → ((v k 216 853) ≠ 3) → False := allVals (v k 216 853)

private theorem l925 (k : Nat) : ((v k 216 854) ≠ 0) → ((v k 216 854) ≠ 1) → ((v k 216 854) ≠ 2) → ((v k 216 854) ≠ 3) → False := allVals (v k 216 854)

private theorem l929 (k : Nat) : ((v k 216 854) = 1) → ((v k 216 854) = 2) → False := distinct12 (v k 216 854)

private theorem l932 (k : Nat) : ((v k 216 855) ≠ 0) → ((v k 216 855) ≠ 1) → ((v k 216 855) ≠ 2) → ((v k 216 855) ≠ 3) → False := allVals (v k 216 855)

private theorem l947 (k : Nat) : ((v k 324 1250) = 0) → ((v k 324 1250) = 1) → False := distinct01 (v k 324 1250)

private theorem l948 (k : Nat) : ((v k 324 1250) = 0) → ((v k 324 1250) = 2) → False := distinct02 (v k 324 1250)

private theorem l953 (k : Nat) : ((v k 324 1251) ≠ 0) → ((v k 324 1251) ≠ 1) → ((v k 324 1251) ≠ 2) → ((v k 324 1251) ≠ 3) → False := allVals (v k 324 1251)

private theorem l974 (k : Nat) : ((v k 324 1255) ≠ 0) → ((v k 324 1255) ≠ 1) → ((v k 324 1255) ≠ 2) → ((v k 324 1255) ≠ 3) → False := allVals (v k 324 1255)

private theorem l1009 (k : Nat) : ((v k 324 1261) ≠ 0) → ((v k 324 1261) ≠ 1) → ((v k 324 1261) ≠ 2) → ((v k 324 1261) ≠ 3) → False := allVals (v k 324 1261)

private theorem l1030 (k : Nat) : ((v k 324 1264) ≠ 0) → ((v k 324 1264) ≠ 1) → ((v k 324 1264) ≠ 2) → ((v k 324 1264) ≠ 3) → False := allVals (v k 324 1264)

private theorem l1037 (k : Nat) : ((v k 324 1265) ≠ 0) → ((v k 324 1265) ≠ 1) → ((v k 324 1265) ≠ 2) → ((v k 324 1265) ≠ 3) → False := allVals (v k 324 1265)

private theorem l1059 (k : Nat) : ((v k 324 1272) = 0) → ((v k 324 1272) = 1) → False := distinct01 (v k 324 1272)

private theorem l1065 (k : Nat) : ((v k 324 1273) ≠ 0) → ((v k 324 1273) ≠ 1) → ((v k 324 1273) ≠ 2) → ((v k 324 1273) ≠ 3) → False := allVals (v k 324 1273)

private theorem l1087 (k : Nat) : ((v k 324 1276) = 0) → ((v k 324 1276) = 1) → False := distinct01 (v k 324 1276)

private theorem l1088 (k : Nat) : ((v k 324 1276) = 0) → ((v k 324 1276) = 2) → False := distinct02 (v k 324 1276)

private theorem l1093 (k : Nat) : ((v k 324 1277) ≠ 0) → ((v k 324 1277) ≠ 1) → ((v k 324 1277) ≠ 2) → ((v k 324 1277) ≠ 3) → False := allVals (v k 324 1277)

private theorem l1101 (k : Nat) : ((v k 324 1278) = 0) → ((v k 324 1278) = 1) → False := distinct01 (v k 324 1278)

private theorem l1107 (k : Nat) : ((v k 324 1279) ≠ 0) → ((v k 324 1279) ≠ 1) → ((v k 324 1279) ≠ 2) → ((v k 324 1279) ≠ 3) → False := allVals (v k 324 1279)

private theorem l1143 (k : Nat) : ((v k 432 1668) = 0) → ((v k 432 1668) = 1) → False := distinct01 (v k 432 1668)

private theorem l1144 (k : Nat) : ((v k 432 1668) = 0) → ((v k 432 1668) = 2) → False := distinct02 (v k 432 1668)

private theorem l1149 (k : Nat) : ((v k 432 1669) ≠ 0) → ((v k 432 1669) ≠ 1) → ((v k 432 1669) ≠ 2) → ((v k 432 1669) ≠ 3) → False := allVals (v k 432 1669)

private theorem l1156 (k : Nat) : ((v k 432 1670) ≠ 0) → ((v k 432 1670) ≠ 1) → ((v k 432 1670) ≠ 2) → ((v k 432 1670) ≠ 3) → False := allVals (v k 432 1670)

private theorem l1170 (k : Nat) : ((v k 432 1672) ≠ 0) → ((v k 432 1672) ≠ 1) → ((v k 432 1672) ≠ 2) → ((v k 432 1672) ≠ 3) → False := allVals (v k 432 1672)

private theorem l1184 (k : Nat) : ((v k 432 1674) ≠ 0) → ((v k 432 1674) ≠ 1) → ((v k 432 1674) ≠ 2) → ((v k 432 1674) ≠ 3) → False := allVals (v k 432 1674)

private theorem l1191 (k : Nat) : ((v k 432 1675) ≠ 0) → ((v k 432 1675) ≠ 1) → ((v k 432 1675) ≠ 2) → ((v k 432 1675) ≠ 3) → False := allVals (v k 432 1675)

private theorem l1198 (k : Nat) : ((v k 432 1676) ≠ 0) → ((v k 432 1676) ≠ 1) → ((v k 432 1676) ≠ 2) → ((v k 432 1676) ≠ 3) → False := allVals (v k 432 1676)

private theorem l1219 (k : Nat) : ((v k 432 1681) ≠ 0) → ((v k 432 1681) ≠ 1) → ((v k 432 1681) ≠ 2) → ((v k 432 1681) ≠ 3) → False := allVals (v k 432 1681)

private theorem l1226 (k : Nat) : ((v k 432 1682) ≠ 0) → ((v k 432 1682) ≠ 1) → ((v k 432 1682) ≠ 2) → ((v k 432 1682) ≠ 3) → False := allVals (v k 432 1682)

private theorem l1233 (k : Nat) : ((v k 432 1683) ≠ 0) → ((v k 432 1683) ≠ 1) → ((v k 432 1683) ≠ 2) → ((v k 432 1683) ≠ 3) → False := allVals (v k 432 1683)

private theorem l1240 (k : Nat) : ((v k 432 1684) ≠ 0) → ((v k 432 1684) ≠ 1) → ((v k 432 1684) ≠ 2) → ((v k 432 1684) ≠ 3) → False := allVals (v k 432 1684)

private theorem l1247 (k : Nat) : ((v k 432 1685) ≠ 0) → ((v k 432 1685) ≠ 1) → ((v k 432 1685) ≠ 2) → ((v k 432 1685) ≠ 3) → False := allVals (v k 432 1685)

private theorem l1254 (k : Nat) : ((v k 432 1686) ≠ 0) → ((v k 432 1686) ≠ 1) → ((v k 432 1686) ≠ 2) → ((v k 432 1686) ≠ 3) → False := allVals (v k 432 1686)

private theorem l1261 (k : Nat) : ((v k 432 1687) ≠ 0) → ((v k 432 1687) ≠ 1) → ((v k 432 1687) ≠ 2) → ((v k 432 1687) ≠ 3) → False := allVals (v k 432 1687)

private theorem l1268 (k : Nat) : ((v k 432 1688) ≠ 0) → ((v k 432 1688) ≠ 1) → ((v k 432 1688) ≠ 2) → ((v k 432 1688) ≠ 3) → False := allVals (v k 432 1688)

private theorem l1289 (k : Nat) : ((v k 432 1696) ≠ 0) → ((v k 432 1696) ≠ 1) → ((v k 432 1696) ≠ 2) → ((v k 432 1696) ≠ 3) → False := allVals (v k 432 1696)

private theorem l1296 (k : Nat) : ((v k 432 1697) ≠ 0) → ((v k 432 1697) ≠ 1) → ((v k 432 1697) ≠ 2) → ((v k 432 1697) ≠ 3) → False := allVals (v k 432 1697)

private theorem l1303 (k : Nat) : ((v k 432 1698) ≠ 0) → ((v k 432 1698) ≠ 1) → ((v k 432 1698) ≠ 2) → ((v k 432 1698) ≠ 3) → False := allVals (v k 432 1698)

private theorem l1310 (k : Nat) : ((v k 432 1699) ≠ 0) → ((v k 432 1699) ≠ 1) → ((v k 432 1699) ≠ 2) → ((v k 432 1699) ≠ 3) → False := allVals (v k 432 1699)

private theorem l1312 (k : Nat) : ((v k 432 1699) = 0) → ((v k 432 1699) = 2) → False := distinct02 (v k 432 1699)

private theorem l1317 (k : Nat) : ((v k 432 1700) ≠ 0) → ((v k 432 1700) ≠ 1) → ((v k 432 1700) ≠ 2) → ((v k 432 1700) ≠ 3) → False := allVals (v k 432 1700)

private theorem l1325 (k : Nat) : ((v k 432 1707) = 0) → ((v k 432 1707) = 1) → False := distinct01 (v k 432 1707)

private theorem l1326 (k : Nat) : ((v k 432 1707) = 0) → ((v k 432 1707) = 2) → False := distinct02 (v k 432 1707)

private theorem l1331 (k : Nat) : ((v k 432 1708) ≠ 0) → ((v k 432 1708) ≠ 1) → ((v k 432 1708) ≠ 2) → ((v k 432 1708) ≠ 3) → False := allVals (v k 432 1708)

private theorem l1332 (k : Nat) : ((v k 432 1708) = 0) → ((v k 432 1708) = 1) → False := distinct01 (v k 432 1708)

private theorem l1338 (k : Nat) : ((v k 432 1709) ≠ 0) → ((v k 432 1709) ≠ 1) → ((v k 432 1709) ≠ 2) → ((v k 432 1709) ≠ 3) → False := allVals (v k 432 1709)

private theorem l1345 (k : Nat) : ((v k 432 1710) ≠ 0) → ((v k 432 1710) ≠ 1) → ((v k 432 1710) ≠ 2) → ((v k 432 1710) ≠ 3) → False := allVals (v k 432 1710)

private theorem l1361 (k : Nat) : ((v k 648 2502) = 0) → ((v k 648 2502) = 2) → False := distinct02 (v k 648 2502)

private theorem l1366 (k : Nat) : ((v k 648 2503) ≠ 0) → ((v k 648 2503) ≠ 1) → ((v k 648 2503) ≠ 2) → ((v k 648 2503) ≠ 3) → False := allVals (v k 648 2503)

private theorem l1380 (k : Nat) : ((v k 648 2505) ≠ 0) → ((v k 648 2505) ≠ 1) → ((v k 648 2505) ≠ 2) → ((v k 648 2505) ≠ 3) → False := allVals (v k 648 2505)

private theorem l1401 (k : Nat) : ((v k 648 2509) ≠ 0) → ((v k 648 2509) ≠ 1) → ((v k 648 2509) ≠ 2) → ((v k 648 2509) ≠ 3) → False := allVals (v k 648 2509)

private theorem l1415 (k : Nat) : ((v k 648 2511) ≠ 0) → ((v k 648 2511) ≠ 1) → ((v k 648 2511) ≠ 2) → ((v k 648 2511) ≠ 3) → False := allVals (v k 648 2511)

private theorem l1429 (k : Nat) : ((v k 648 2513) ≠ 0) → ((v k 648 2513) ≠ 1) → ((v k 648 2513) ≠ 2) → ((v k 648 2513) ≠ 3) → False := allVals (v k 648 2513)

private theorem l1436 (k : Nat) : ((v k 648 2514) ≠ 0) → ((v k 648 2514) ≠ 1) → ((v k 648 2514) ≠ 2) → ((v k 648 2514) ≠ 3) → False := allVals (v k 648 2514)

private theorem l1457 (k : Nat) : ((v k 648 2521) ≠ 0) → ((v k 648 2521) ≠ 1) → ((v k 648 2521) ≠ 2) → ((v k 648 2521) ≠ 3) → False := allVals (v k 648 2521)

private theorem l1465 (k : Nat) : ((v k 648 2522) = 0) → ((v k 648 2522) = 1) → False := distinct01 (v k 648 2522)

private theorem l1466 (k : Nat) : ((v k 648 2522) = 0) → ((v k 648 2522) = 2) → False := distinct02 (v k 648 2522)

private theorem l1468 (k : Nat) : ((v k 648 2522) = 1) → ((v k 648 2522) = 2) → False := distinct12 (v k 648 2522)

private theorem l1471 (k : Nat) : ((v k 648 2523) ≠ 0) → ((v k 648 2523) ≠ 1) → ((v k 648 2523) ≠ 2) → ((v k 648 2523) ≠ 3) → False := allVals (v k 648 2523)

private theorem l1478 (k : Nat) : ((v k 648 2524) ≠ 0) → ((v k 648 2524) ≠ 1) → ((v k 648 2524) ≠ 2) → ((v k 648 2524) ≠ 3) → False := allVals (v k 648 2524)

private theorem l1485 (k : Nat) : ((v k 648 2525) ≠ 0) → ((v k 648 2525) ≠ 1) → ((v k 648 2525) ≠ 2) → ((v k 648 2525) ≠ 3) → False := allVals (v k 648 2525)

private theorem l1492 (k : Nat) : ((v k 648 2526) ≠ 0) → ((v k 648 2526) ≠ 1) → ((v k 648 2526) ≠ 2) → ((v k 648 2526) ≠ 3) → False := allVals (v k 648 2526)

private theorem l1499 (k : Nat) : ((v k 648 2527) ≠ 0) → ((v k 648 2527) ≠ 1) → ((v k 648 2527) ≠ 2) → ((v k 648 2527) ≠ 3) → False := allVals (v k 648 2527)

private theorem l1513 (k : Nat) : ((v k 648 2529) ≠ 0) → ((v k 648 2529) ≠ 1) → ((v k 648 2529) ≠ 2) → ((v k 648 2529) ≠ 3) → False := allVals (v k 648 2529)

private theorem l1527 (k : Nat) : ((v k 648 2531) ≠ 0) → ((v k 648 2531) ≠ 1) → ((v k 648 2531) ≠ 2) → ((v k 648 2531) ≠ 3) → False := allVals (v k 648 2531)

private theorem l1534 (k : Nat) : ((v k 648 2532) ≠ 0) → ((v k 648 2532) ≠ 1) → ((v k 648 2532) ≠ 2) → ((v k 648 2532) ≠ 3) → False := allVals (v k 648 2532)

private theorem l1555 (k : Nat) : ((v k 648 2547) ≠ 0) → ((v k 648 2547) ≠ 1) → ((v k 648 2547) ≠ 2) → ((v k 648 2547) ≠ 3) → False := allVals (v k 648 2547)

private theorem l1562 (k : Nat) : ((v k 648 2548) ≠ 0) → ((v k 648 2548) ≠ 1) → ((v k 648 2548) ≠ 2) → ((v k 648 2548) ≠ 3) → False := allVals (v k 648 2548)

private theorem l1569 (k : Nat) : ((v k 648 2549) ≠ 0) → ((v k 648 2549) ≠ 1) → ((v k 648 2549) ≠ 2) → ((v k 648 2549) ≠ 3) → False := allVals (v k 648 2549)

private theorem l1576 (k : Nat) : ((v k 648 2550) ≠ 0) → ((v k 648 2550) ≠ 1) → ((v k 648 2550) ≠ 2) → ((v k 648 2550) ≠ 3) → False := allVals (v k 648 2550)

private theorem l1597 (k : Nat) : ((v k 648 2560) ≠ 0) → ((v k 648 2560) ≠ 1) → ((v k 648 2560) ≠ 2) → ((v k 648 2560) ≠ 3) → False := allVals (v k 648 2560)

private theorem l1611 (k : Nat) : ((v k 648 2562) ≠ 0) → ((v k 648 2562) ≠ 1) → ((v k 648 2562) ≠ 2) → ((v k 648 2562) ≠ 3) → False := allVals (v k 648 2562)

private theorem l1618 (k : Nat) : ((v k 648 2563) ≠ 0) → ((v k 648 2563) ≠ 1) → ((v k 648 2563) ≠ 2) → ((v k 648 2563) ≠ 3) → False := allVals (v k 648 2563)

private theorem l1632 (k : Nat) : ((v k 648 2565) ≠ 0) → ((v k 648 2565) ≠ 1) → ((v k 648 2565) ≠ 2) → ((v k 648 2565) ≠ 3) → False := allVals (v k 648 2565)

private theorem l1653 (k : Nat) : ((v k 1296 5008) ≠ 0) → ((v k 1296 5008) ≠ 1) → ((v k 1296 5008) ≠ 2) → ((v k 1296 5008) ≠ 3) → False := allVals (v k 1296 5008)

private theorem l1655 (k : Nat) : ((v k 1296 5008) = 0) → ((v k 1296 5008) = 2) → False := distinct02 (v k 1296 5008)

private theorem l1660 (k : Nat) : ((v k 1296 5009) ≠ 0) → ((v k 1296 5009) ≠ 1) → ((v k 1296 5009) ≠ 2) → ((v k 1296 5009) ≠ 3) → False := allVals (v k 1296 5009)

private theorem l1667 (k : Nat) : ((v k 1296 5010) ≠ 0) → ((v k 1296 5010) ≠ 1) → ((v k 1296 5010) ≠ 2) → ((v k 1296 5010) ≠ 3) → False := allVals (v k 1296 5010)

private theorem l1683 (k : Nat) : ((v k 1296 5026) = 0) → ((v k 1296 5026) = 2) → False := distinct02 (v k 1296 5026)

private theorem l1688 (k : Nat) : ((v k 1296 5027) ≠ 0) → ((v k 1296 5027) ≠ 1) → ((v k 1296 5027) ≠ 2) → ((v k 1296 5027) ≠ 3) → False := allVals (v k 1296 5027)

private theorem l1695 (k : Nat) : ((v k 1296 5028) ≠ 0) → ((v k 1296 5028) ≠ 1) → ((v k 1296 5028) ≠ 2) → ((v k 1296 5028) ≠ 3) → False := allVals (v k 1296 5028)

private theorem l1710 (k : Nat) : ((v k 1296 5043) = 0) → ((v k 1296 5043) = 1) → False := distinct01 (v k 1296 5043)

private theorem l1711 (k : Nat) : ((v k 1296 5043) = 0) → ((v k 1296 5043) = 2) → False := distinct02 (v k 1296 5043)

private theorem l1713 (k : Nat) : ((v k 1296 5043) = 1) → ((v k 1296 5043) = 2) → False := distinct12 (v k 1296 5043)

private theorem l1716 (k : Nat) : ((v k 1296 5044) ≠ 0) → ((v k 1296 5044) ≠ 1) → ((v k 1296 5044) ≠ 2) → ((v k 1296 5044) ≠ 3) → False := allVals (v k 1296 5044)

private theorem l1723 (k : Nat) : ((v k 1296 5045) ≠ 0) → ((v k 1296 5045) ≠ 1) → ((v k 1296 5045) ≠ 2) → ((v k 1296 5045) ≠ 3) → False := allVals (v k 1296 5045)

private theorem l1730 (k : Nat) : ((v k 1296 5046) ≠ 0) → ((v k 1296 5046) ≠ 1) → ((v k 1296 5046) ≠ 2) → ((v k 1296 5046) ≠ 3) → False := allVals (v k 1296 5046)

private theorem l1751 (k : Nat) : ((v k 1296 5050) ≠ 0) → ((v k 1296 5050) ≠ 1) → ((v k 1296 5050) ≠ 2) → ((v k 1296 5050) ≠ 3) → False := allVals (v k 1296 5050)

private theorem l1753 (k : Nat) : ((v k 1296 5050) = 0) → ((v k 1296 5050) = 2) → False := distinct02 (v k 1296 5050)

private theorem l1758 (k : Nat) : ((v k 1296 5051) ≠ 0) → ((v k 1296 5051) ≠ 1) → ((v k 1296 5051) ≠ 2) → ((v k 1296 5051) ≠ 3) → False := allVals (v k 1296 5051)

private theorem l1765 (k : Nat) : ((v k 1296 5052) ≠ 0) → ((v k 1296 5052) ≠ 1) → ((v k 1296 5052) ≠ 2) → ((v k 1296 5052) ≠ 3) → False := allVals (v k 1296 5052)

private theorem l1781 (k : Nat) : ((v k 1296 5062) = 0) → ((v k 1296 5062) = 2) → False := distinct02 (v k 1296 5062)

private theorem l1786 (k : Nat) : ((v k 1296 5063) ≠ 0) → ((v k 1296 5063) ≠ 1) → ((v k 1296 5063) ≠ 2) → ((v k 1296 5063) ≠ 3) → False := allVals (v k 1296 5063)

private theorem l1793 (k : Nat) : ((v k 1296 5064) ≠ 0) → ((v k 1296 5064) ≠ 1) → ((v k 1296 5064) ≠ 2) → ((v k 1296 5064) ≠ 3) → False := allVals (v k 1296 5064)

private theorem l1814 (k : Nat) : ((v k 1296 5098) ≠ 0) → ((v k 1296 5098) ≠ 1) → ((v k 1296 5098) ≠ 2) → ((v k 1296 5098) ≠ 3) → False := allVals (v k 1296 5098)

private theorem l1816 (k : Nat) : ((v k 1296 5098) = 0) → ((v k 1296 5098) = 2) → False := distinct02 (v k 1296 5098)

private theorem l1821 (k : Nat) : ((v k 1296 5099) ≠ 0) → ((v k 1296 5099) ≠ 1) → ((v k 1296 5099) ≠ 2) → ((v k 1296 5099) ≠ 3) → False := allVals (v k 1296 5099)

private theorem l1828 (k : Nat) : ((v k 1296 5100) ≠ 0) → ((v k 1296 5100) ≠ 1) → ((v k 1296 5100) ≠ 2) → ((v k 1296 5100) ≠ 3) → False := allVals (v k 1296 5100)

private theorem l1849 (k : Nat) : ((v k 1296 5122) ≠ 0) → ((v k 1296 5122) ≠ 1) → ((v k 1296 5122) ≠ 2) → ((v k 1296 5122) ≠ 3) → False := allVals (v k 1296 5122)

private theorem l1851 (k : Nat) : ((v k 1296 5122) = 0) → ((v k 1296 5122) = 2) → False := distinct02 (v k 1296 5122)

private theorem l1856 (k : Nat) : ((v k 1296 5123) ≠ 0) → ((v k 1296 5123) ≠ 1) → ((v k 1296 5123) ≠ 2) → ((v k 1296 5123) ≠ 3) → False := allVals (v k 1296 5123)

private theorem l1863 (k : Nat) : ((v k 1296 5124) ≠ 0) → ((v k 1296 5124) ≠ 1) → ((v k 1296 5124) ≠ 2) → ((v k 1296 5124) ≠ 3) → False := allVals (v k 1296 5124)

private theorem l1870 (k : Nat) : ((v k 1296 5125) ≠ 0) → ((v k 1296 5125) ≠ 1) → ((v k 1296 5125) ≠ 2) → ((v k 1296 5125) ≠ 3) → False := allVals (v k 1296 5125)

private theorem l1884 (k : Nat) : ((v k 1296 5127) ≠ 0) → ((v k 1296 5127) ≠ 1) → ((v k 1296 5127) ≠ 2) → ((v k 1296 5127) ≠ 3) → False := allVals (v k 1296 5127)

private theorem l1893 (k : Nat) : ((v k 1296 5128) = 0) → ((v k 1296 5128) = 2) → False := distinct02 (v k 1296 5128)

private theorem l1898 (k : Nat) : ((v k 1296 5129) ≠ 0) → ((v k 1296 5129) ≠ 1) → ((v k 1296 5129) ≠ 2) → ((v k 1296 5129) ≠ 3) → False := allVals (v k 1296 5129)

private theorem l1905 (k : Nat) : ((v k 1296 5130) ≠ 0) → ((v k 1296 5130) ≠ 1) → ((v k 1296 5130) ≠ 2) → ((v k 1296 5130) ≠ 3) → False := allVals (v k 1296 5130)

private theorem l1914 (k : Nat) : ((v k 6 23) = 1) → ((v k 6 22) ≠ 0) → False := money10 (v k 6 22) (eqAt k 1 22)

private theorem l1916 (k : Nat) : ((v k 6 23) = 2) → ((v k 6 22) ≠ 0) → False := money20 (v k 6 22) (eqAt k 1 22)

private theorem l1917 (k : Nat) : ((v k 6 23) = 2) → ((v k 6 22) ≠ 1) → False := money21 (v k 6 22) (eqAt k 1 22)

private theorem l1919 (k : Nat) : ((v k 6 23) = 3) → ((v k 6 22) ≠ 0) → False := money30 (v k 6 22) (eqAt k 1 22)

private theorem l1920 (k : Nat) : ((v k 6 23) = 3) → ((v k 6 22) ≠ 1) → False := money31 (v k 6 22) (eqAt k 1 22)

private theorem l1922 (k : Nat) : ((v k 12 46) = 0) → ((v k 12 45) = 0) → False := m2x00 (v k 12 45) (v k 6 23) (eqAt k 2 45)

private theorem l1923 (k : Nat) : ((v k 12 46) = 0) → ((v k 6 23) = 0) → False := m2x01 (v k 12 45) (v k 6 23) (eqAt k 2 45)

private theorem l1925 (k : Nat) : ((v k 12 46) = 1) → ((v k 6 23) = 1) → False := m2x11 (v k 12 45) (v k 6 23) (eqAt k 2 45)

private theorem l1933 (k : Nat) : ((v k 12 46) = 3) → ((v k 12 45) ≠ 0) → ((v k 6 23) ≠ 0) → False := m2y30 (v k 12 45) (v k 6 23) (eqAt k 2 45)

private theorem l1935 (k : Nat) : ((v k 12 46) = 3) → ((v k 12 45) ≠ 2) → ((v k 6 23) ≠ 2) → False := m2y32 (v k 12 45) (v k 6 23) (eqAt k 2 45)

private theorem l1936 (k : Nat) : ((v k 12 47) = 0) → ((v k 12 46) = 0) → False := monex00 (v k 12 46) (eqAt k 2 46)

private theorem l1938 (k : Nat) : ((v k 12 47) = 1) → ((v k 12 46) ≠ 0) → False := money10 (v k 12 46) (eqAt k 2 46)

private theorem l1940 (k : Nat) : ((v k 12 47) = 2) → ((v k 12 46) ≠ 0) → False := money20 (v k 12 46) (eqAt k 2 46)

private theorem l1941 (k : Nat) : ((v k 12 47) = 2) → ((v k 12 46) ≠ 1) → False := money21 (v k 12 46) (eqAt k 2 46)

private theorem l1943 (k : Nat) : ((v k 12 47) = 3) → ((v k 12 46) ≠ 0) → False := money30 (v k 12 46) (eqAt k 2 46)

private theorem l1944 (k : Nat) : ((v k 12 47) = 3) → ((v k 12 46) ≠ 1) → False := money31 (v k 12 46) (eqAt k 2 46)

private theorem l1948 (k : Nat) : ((v k 18 66) = 0) → ((v k 6 22) = 0) → False := m23x02 (v k 18 65) (v k 9 33) (v k 6 22) (eqAt k 3 65)

private theorem l1966 (k : Nat) : ((v k 18 67) = 1) → ((v k 18 66) ≠ 0) → False := money10 (v k 18 66) (eqAt k 3 66)

private theorem l1968 (k : Nat) : ((v k 18 67) = 2) → ((v k 18 66) ≠ 0) → False := money20 (v k 18 66) (eqAt k 3 66)

private theorem l1971 (k : Nat) : ((v k 18 67) = 3) → ((v k 18 66) ≠ 0) → False := money30 (v k 18 66) (eqAt k 3 66)

private theorem l1973 (k : Nat) : ((v k 18 67) = 3) → ((v k 18 66) ≠ 2) → False := money32 (v k 18 66) (eqAt k 3 66)

private theorem l1975 (k : Nat) : ((v k 18 69) = 0) → ((v k 6 23) = 0) → False := m3x01 (v k 18 68) (v k 6 23) (eqAt k 3 68)

private theorem l1978 (k : Nat) : ((v k 18 69) = 1) → ((v k 18 68) ≠ 0) → ((v k 6 23) ≠ 0) → False := m3y10 (v k 18 68) (v k 6 23) (eqAt k 3 68)

private theorem l1981 (k : Nat) : ((v k 18 69) = 2) → ((v k 18 68) ≠ 0) → ((v k 6 23) ≠ 0) → False := m3y20 (v k 18 68) (v k 6 23) (eqAt k 3 68)

private theorem l1985 (k : Nat) : ((v k 18 69) = 3) → ((v k 18 68) ≠ 0) → ((v k 6 23) ≠ 0) → False := m3y30 (v k 18 68) (v k 6 23) (eqAt k 3 68)

private theorem l1988 (k : Nat) : ((v k 18 70) = 0) → ((v k 18 69) = 0) → False := m2x00 (v k 18 69) (v k 9 35) (eqAt k 3 69)

private theorem l2004 (k : Nat) : ((v k 18 71) = 1) → ((v k 18 70) ≠ 0) → False := money10 (v k 18 70) (eqAt k 3 70)

private theorem l2006 (k : Nat) : ((v k 18 71) = 2) → ((v k 18 70) ≠ 0) → False := money20 (v k 18 70) (eqAt k 3 70)

private theorem l2009 (k : Nat) : ((v k 18 71) = 3) → ((v k 18 70) ≠ 0) → False := money30 (v k 18 70) (eqAt k 3 70)

private theorem l2018 (k : Nat) : ((v k 24 92) = 2) → ((v k 12 46) = 2) → False := m2x21 (v k 24 91) (v k 12 46) (eqAt k 4 91)

private theorem l2023 (k : Nat) : ((v k 24 92) = 3) → ((v k 24 91) ≠ 0) → ((v k 12 46) ≠ 0) → False := m2y30 (v k 24 91) (v k 12 46) (eqAt k 4 91)

private theorem l2024 (k : Nat) : ((v k 24 92) = 3) → ((v k 24 91) ≠ 1) → ((v k 12 46) ≠ 1) → False := m2y31 (v k 24 91) (v k 12 46) (eqAt k 4 91)

private theorem l2028 (k : Nat) : ((v k 24 93) = 1) → ((v k 24 92) = 1) → False := m3x10 (v k 24 92) (v k 8 31) (eqAt k 4 92)

private theorem l2041 (k : Nat) : ((v k 24 94) = 0) → ((v k 12 47) = 0) → False := m2x01 (v k 24 93) (v k 12 47) (eqAt k 4 93)

private theorem l2048 (k : Nat) : ((v k 24 94) = 2) → ((v k 24 93) ≠ 1) → ((v k 12 47) ≠ 1) → False := m2y21 (v k 24 93) (v k 12 47) (eqAt k 4 93)

private theorem l2052 (k : Nat) : ((v k 24 94) = 3) → ((v k 24 93) ≠ 1) → ((v k 12 47) ≠ 1) → False := m2y31 (v k 24 93) (v k 12 47) (eqAt k 4 93)

private theorem l2056 (k : Nat) : ((v k 24 95) = 1) → ((v k 24 94) ≠ 0) → False := money10 (v k 24 94) (eqAt k 4 94)

private theorem l2058 (k : Nat) : ((v k 24 95) = 2) → ((v k 24 94) ≠ 0) → False := money20 (v k 24 94) (eqAt k 4 94)

private theorem l2061 (k : Nat) : ((v k 24 95) = 3) → ((v k 24 94) ≠ 0) → False := money30 (v k 24 94) (eqAt k 4 94)

private theorem l2065 (k : Nat) : ((v k 36 134) = 0) → ((v k 18 67) = 0) → False := m2x01 (v k 36 133) (v k 18 67) (eqAt k 6 133)

private theorem l2082 (k : Nat) : ((v k 36 135) = 1) → ((v k 36 134) ≠ 0) → ((v k 12 45) ≠ 0) → False := m3y10 (v k 36 134) (v k 12 45) (eqAt k 6 134)

private theorem l2085 (k : Nat) : ((v k 36 135) = 2) → ((v k 36 134) ≠ 0) → ((v k 12 45) ≠ 0) → False := m3y20 (v k 36 134) (v k 12 45) (eqAt k 6 134)

private theorem l2089 (k : Nat) : ((v k 36 135) = 3) → ((v k 36 134) ≠ 0) → ((v k 12 45) ≠ 0) → False := m3y30 (v k 36 134) (v k 12 45) (eqAt k 6 134)

private theorem l2090 (k : Nat) : ((v k 36 135) = 3) → ((v k 36 134) ≠ 1) → ((v k 12 45) ≠ 1) → False := m3y31 (v k 36 134) (v k 12 45) (eqAt k 6 134)

private theorem l2091 (k : Nat) : ((v k 36 135) = 3) → ((v k 36 134) ≠ 2) → ((v k 12 45) ≠ 2) → False := m3y32 (v k 36 134) (v k 12 45) (eqAt k 6 134)

private theorem l2092 (k : Nat) : ((v k 36 136) = 0) → ((v k 36 135) = 0) → False := m2x00 (v k 36 135) (v k 18 68) (eqAt k 6 135)

private theorem l2093 (k : Nat) : ((v k 36 136) = 0) → ((v k 18 68) = 0) → False := m2x01 (v k 36 135) (v k 18 68) (eqAt k 6 135)

private theorem l2108 (k : Nat) : ((v k 36 137) = 1) → ((v k 36 136) ≠ 0) → False := money10 (v k 36 136) (eqAt k 6 136)

private theorem l2110 (k : Nat) : ((v k 36 137) = 2) → ((v k 36 136) ≠ 0) → False := money20 (v k 36 136) (eqAt k 6 136)

private theorem l2111 (k : Nat) : ((v k 36 137) = 2) → ((v k 36 136) ≠ 1) → False := money21 (v k 36 136) (eqAt k 6 136)

private theorem l2113 (k : Nat) : ((v k 36 137) = 3) → ((v k 36 136) ≠ 0) → False := money30 (v k 36 136) (eqAt k 6 136)

private theorem l2114 (k : Nat) : ((v k 36 137) = 3) → ((v k 36 136) ≠ 1) → False := money31 (v k 36 136) (eqAt k 6 136)

private theorem l2117 (k : Nat) : ((v k 36 138) = 0) → ((v k 18 69) = 0) → False := m23x01 (v k 36 137) (v k 18 69) (v k 12 46) (eqAt k 6 137)

private theorem l2118 (k : Nat) : ((v k 36 138) = 0) → ((v k 12 46) = 0) → False := m23x02 (v k 36 137) (v k 18 69) (v k 12 46) (eqAt k 6 137)

private theorem l2119 (k : Nat) : ((v k 36 138) = 1) → ((v k 36 137) = 1) → False := m23x10 (v k 36 137) (v k 18 69) (v k 12 46) (eqAt k 6 137)

private theorem l2126 (k : Nat) : ((v k 36 138) = 2) → ((v k 36 137) ≠ 0) → ((v k 18 69) ≠ 0) → ((v k 12 46) ≠ 0) → False := m23y20 (v k 36 137) (v k 18 69) (v k 12 46) (eqAt k 6 137)

private theorem l2127 (k : Nat) : ((v k 36 138) = 2) → ((v k 36 137) ≠ 1) → ((v k 18 69) ≠ 1) → ((v k 12 46) ≠ 1) → False := m23y21 (v k 36 137) (v k 18 69) (v k 12 46) (eqAt k 6 137)

private theorem l2131 (k : Nat) : ((v k 36 138) = 3) → ((v k 36 137) ≠ 0) → ((v k 18 69) ≠ 0) → ((v k 12 46) ≠ 0) → False := m23y30 (v k 36 137) (v k 18 69) (v k 12 46) (eqAt k 6 137)

private theorem l2133 (k : Nat) : ((v k 36 138) = 3) → ((v k 36 137) ≠ 2) → ((v k 18 69) ≠ 2) → ((v k 12 46) ≠ 2) → False := m23y32 (v k 36 137) (v k 18 69) (v k 12 46) (eqAt k 6 137)

private theorem l2136 (k : Nat) : ((v k 36 139) = 1) → ((v k 36 138) ≠ 0) → False := money10 (v k 36 138) (eqAt k 6 138)

private theorem l2138 (k : Nat) : ((v k 36 139) = 2) → ((v k 36 138) ≠ 0) → False := money20 (v k 36 138) (eqAt k 6 138)

private theorem l2141 (k : Nat) : ((v k 36 139) = 3) → ((v k 36 138) ≠ 0) → False := money30 (v k 36 138) (eqAt k 6 138)

private theorem l2145 (k : Nat) : ((v k 36 141) = 0) → ((v k 12 47) = 0) → False := m3x01 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l2147 (k : Nat) : ((v k 36 141) = 1) → ((v k 12 47) = 1) → False := m3x11 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l2151 (k : Nat) : ((v k 36 141) = 2) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y20 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l2155 (k : Nat) : ((v k 36 141) = 3) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y30 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l2158 (k : Nat) : ((v k 48 186) = 0) → ((v k 48 185) = 0) → False := m23x00 (v k 48 185) (v k 24 93) (v k 16 62) (eqAt k 8 185)

private theorem l2178 (k : Nat) : ((v k 48 187) = 1) → ((v k 48 186) ≠ 0) → False := money10 (v k 48 186) (eqAt k 8 186)

private theorem l2180 (k : Nat) : ((v k 48 187) = 2) → ((v k 48 186) ≠ 0) → False := money20 (v k 48 186) (eqAt k 8 186)

private theorem l2183 (k : Nat) : ((v k 48 187) = 3) → ((v k 48 186) ≠ 0) → False := money30 (v k 48 186) (eqAt k 8 186)

private theorem l2186 (k : Nat) : ((v k 48 188) = 0) → ((v k 48 187) = 0) → False := m2x00 (v k 48 187) (v k 24 94) (eqAt k 8 187)

private theorem l2189 (k : Nat) : ((v k 48 188) = 1) → ((v k 24 94) = 1) → False := m2x11 (v k 48 187) (v k 24 94) (eqAt k 8 187)

private theorem l2199 (k : Nat) : ((v k 48 188) = 3) → ((v k 48 187) ≠ 2) → ((v k 24 94) ≠ 2) → False := m2y32 (v k 48 187) (v k 24 94) (eqAt k 8 187)

private theorem l2205 (k : Nat) : ((v k 48 189) = 2) → ((v k 48 188) = 2) → False := m3x20 (v k 48 188) (v k 16 63) (eqAt k 8 188)

private theorem l2211 (k : Nat) : ((v k 48 189) = 3) → ((v k 48 188) ≠ 0) → ((v k 16 63) ≠ 0) → False := m3y30 (v k 48 188) (v k 16 63) (eqAt k 8 188)

private theorem l2212 (k : Nat) : ((v k 48 189) = 3) → ((v k 48 188) ≠ 1) → ((v k 16 63) ≠ 1) → False := m3y31 (v k 48 188) (v k 16 63) (eqAt k 8 188)

private theorem l2215 (k : Nat) : ((v k 48 190) = 0) → ((v k 24 95) = 0) → False := m2x01 (v k 48 189) (v k 24 95) (eqAt k 8 189)

private theorem l2216 (k : Nat) : ((v k 48 190) = 1) → ((v k 48 189) = 1) → False := m2x10 (v k 48 189) (v k 24 95) (eqAt k 8 189)

private theorem l2227 (k : Nat) : ((v k 48 190) = 3) → ((v k 48 189) ≠ 2) → ((v k 24 95) ≠ 2) → False := m2y32 (v k 48 189) (v k 24 95) (eqAt k 8 189)

private theorem l2230 (k : Nat) : ((v k 54 209) = 1) → ((v k 54 208) ≠ 0) → False := money10 (v k 54 208) (eqAt k 9 208)

private theorem l2232 (k : Nat) : ((v k 54 209) = 2) → ((v k 54 208) ≠ 0) → False := money20 (v k 54 208) (eqAt k 9 208)

private theorem l2235 (k : Nat) : ((v k 54 209) = 3) → ((v k 54 208) ≠ 0) → False := money30 (v k 54 208) (eqAt k 9 208)

private theorem l2238 (k : Nat) : ((v k 54 210) = 0) → ((v k 54 209) = 0) → False := m23x00 (v k 54 209) (v k 27 105) (v k 18 70) (eqAt k 9 209)

private theorem l2258 (k : Nat) : ((v k 54 211) = 1) → ((v k 54 210) ≠ 0) → False := money10 (v k 54 210) (eqAt k 9 210)

private theorem l2260 (k : Nat) : ((v k 54 211) = 2) → ((v k 54 210) ≠ 0) → False := money20 (v k 54 210) (eqAt k 9 210)

private theorem l2263 (k : Nat) : ((v k 54 211) = 3) → ((v k 54 210) ≠ 0) → False := money30 (v k 54 210) (eqAt k 9 210)

private theorem l2266 (k : Nat) : ((v k 54 212) = 0) → ((v k 54 211) = 0) → False := m2x00 (v k 54 211) (v k 27 106) (eqAt k 9 211)

private theorem l2268 (k : Nat) : ((v k 54 212) = 1) → ((v k 54 211) = 1) → False := m2x10 (v k 54 211) (v k 27 106) (eqAt k 9 211)

private theorem l2281 (k : Nat) : ((v k 54 213) = 0) → ((v k 18 71) = 0) → False := m3x01 (v k 54 212) (v k 18 71) (eqAt k 9 212)

private theorem l2295 (k : Nat) : ((v k 72 274) = 0) → ((v k 36 137) = 0) → False := m2x01 (v k 72 273) (v k 36 137) (eqAt k 12 273)

private theorem l2310 (k : Nat) : ((v k 72 275) = 1) → ((v k 72 274) ≠ 0) → False := money10 (v k 72 274) (eqAt k 12 274)

private theorem l2312 (k : Nat) : ((v k 72 275) = 2) → ((v k 72 274) ≠ 0) → False := money20 (v k 72 274) (eqAt k 12 274)

private theorem l2315 (k : Nat) : ((v k 72 275) = 3) → ((v k 72 274) ≠ 0) → False := money30 (v k 72 274) (eqAt k 12 274)

private theorem l2318 (k : Nat) : ((v k 72 276) = 0) → ((v k 72 275) = 0) → False := m23x00 (v k 72 275) (v k 36 138) (v k 24 92) (eqAt k 12 275)

private theorem l2319 (k : Nat) : ((v k 72 276) = 0) → ((v k 36 138) = 0) → False := m23x01 (v k 72 275) (v k 36 138) (v k 24 92) (eqAt k 12 275)

private theorem l2320 (k : Nat) : ((v k 72 276) = 0) → ((v k 24 92) = 0) → False := m23x02 (v k 72 275) (v k 36 138) (v k 24 92) (eqAt k 12 275)

private theorem l2322 (k : Nat) : ((v k 72 276) = 1) → ((v k 36 138) = 1) → False := m23x11 (v k 72 275) (v k 36 138) (v k 24 92) (eqAt k 12 275)

private theorem l2338 (k : Nat) : ((v k 72 277) = 1) → ((v k 72 276) ≠ 0) → False := money10 (v k 72 276) (eqAt k 12 276)

private theorem l2340 (k : Nat) : ((v k 72 277) = 2) → ((v k 72 276) ≠ 0) → False := money20 (v k 72 276) (eqAt k 12 276)

private theorem l2341 (k : Nat) : ((v k 72 277) = 2) → ((v k 72 276) ≠ 1) → False := money21 (v k 72 276) (eqAt k 12 276)

private theorem l2343 (k : Nat) : ((v k 72 277) = 3) → ((v k 72 276) ≠ 0) → False := money30 (v k 72 276) (eqAt k 12 276)

private theorem l2344 (k : Nat) : ((v k 72 277) = 3) → ((v k 72 276) ≠ 1) → False := money31 (v k 72 276) (eqAt k 12 276)

private theorem l2346 (k : Nat) : ((v k 72 278) = 0) → ((v k 72 277) = 0) → False := m2x00 (v k 72 277) (v k 36 139) (eqAt k 12 277)

private theorem l2347 (k : Nat) : ((v k 72 278) = 0) → ((v k 36 139) = 0) → False := m2x01 (v k 72 277) (v k 36 139) (eqAt k 12 277)

private theorem l2348 (k : Nat) : ((v k 72 278) = 1) → ((v k 72 277) = 1) → False := m2x10 (v k 72 277) (v k 36 139) (eqAt k 12 277)

private theorem l2359 (k : Nat) : ((v k 72 278) = 3) → ((v k 72 277) ≠ 2) → ((v k 36 139) ≠ 2) → False := m2y32 (v k 72 277) (v k 36 139) (eqAt k 12 277)

private theorem l2361 (k : Nat) : ((v k 72 280) = 0) → ((v k 36 140) = 0) → False := m2x01 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2364 (k : Nat) : ((v k 72 280) = 1) → ((v k 72 279) ≠ 0) → ((v k 36 140) ≠ 0) → False := m2y10 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2367 (k : Nat) : ((v k 72 280) = 2) → ((v k 72 279) ≠ 0) → ((v k 36 140) ≠ 0) → False := m2y20 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2371 (k : Nat) : ((v k 72 280) = 3) → ((v k 72 279) ≠ 0) → ((v k 36 140) ≠ 0) → False := m2y30 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2374 (k : Nat) : ((v k 72 281) = 0) → ((v k 72 280) = 0) → False := monex00 (v k 72 280) (eqAt k 12 280)

private theorem l2376 (k : Nat) : ((v k 72 281) = 1) → ((v k 72 280) ≠ 0) → False := money10 (v k 72 280) (eqAt k 12 280)

private theorem l2378 (k : Nat) : ((v k 72 281) = 2) → ((v k 72 280) ≠ 0) → False := money20 (v k 72 280) (eqAt k 12 280)

private theorem l2381 (k : Nat) : ((v k 72 281) = 3) → ((v k 72 280) ≠ 0) → False := money30 (v k 72 280) (eqAt k 12 280)

private theorem l2383 (k : Nat) : ((v k 72 281) = 3) → ((v k 72 280) ≠ 2) → False := money32 (v k 72 280) (eqAt k 12 280)

private theorem l2384 (k : Nat) : ((v k 72 282) = 0) → ((v k 72 281) = 0) → False := m23x00 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2385 (k : Nat) : ((v k 72 282) = 0) → ((v k 36 141) = 0) → False := m23x01 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2389 (k : Nat) : ((v k 72 282) = 1) → ((v k 24 94) = 1) → False := m23x12 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2390 (k : Nat) : ((v k 72 282) = 1) → ((v k 72 281) ≠ 0) → ((v k 36 141) ≠ 0) → ((v k 24 94) ≠ 0) → False := m23y10 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2394 (k : Nat) : ((v k 72 282) = 2) → ((v k 72 281) ≠ 0) → ((v k 36 141) ≠ 0) → ((v k 24 94) ≠ 0) → False := m23y20 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2399 (k : Nat) : ((v k 72 282) = 3) → ((v k 72 281) ≠ 0) → ((v k 36 141) ≠ 0) → ((v k 24 94) ≠ 0) → False := m23y30 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2402 (k : Nat) : ((v k 72 283) = 0) → ((v k 72 282) = 0) → False := monex00 (v k 72 282) (eqAt k 12 282)

private theorem l2404 (k : Nat) : ((v k 72 283) = 1) → ((v k 72 282) ≠ 0) → False := money10 (v k 72 282) (eqAt k 12 282)

private theorem l2406 (k : Nat) : ((v k 72 283) = 2) → ((v k 72 282) ≠ 0) → False := money20 (v k 72 282) (eqAt k 12 282)

private theorem l2407 (k : Nat) : ((v k 72 283) = 2) → ((v k 72 282) ≠ 1) → False := money21 (v k 72 282) (eqAt k 12 282)

private theorem l2409 (k : Nat) : ((v k 72 283) = 3) → ((v k 72 282) ≠ 0) → False := money30 (v k 72 282) (eqAt k 12 282)

private theorem l2410 (k : Nat) : ((v k 72 283) = 3) → ((v k 72 282) ≠ 1) → False := money31 (v k 72 282) (eqAt k 12 282)

private theorem l2412 (k : Nat) : ((v k 72 284) = 0) → ((v k 72 283) = 0) → False := m2x00 (v k 72 283) (v k 36 142) (eqAt k 12 283)

private theorem l2418 (k : Nat) : ((v k 72 284) = 2) → ((v k 36 142) = 2) → False := m2x21 (v k 72 283) (v k 36 142) (eqAt k 12 283)

private theorem l2424 (k : Nat) : ((v k 72 284) = 3) → ((v k 72 283) ≠ 1) → ((v k 36 142) ≠ 1) → False := m2y31 (v k 72 283) (v k 36 142) (eqAt k 12 283)

private theorem l2425 (k : Nat) : ((v k 72 284) = 3) → ((v k 72 283) ≠ 2) → ((v k 36 142) ≠ 2) → False := m2y32 (v k 72 283) (v k 36 142) (eqAt k 12 283)

private theorem l2427 (k : Nat) : ((v k 72 285) = 0) → ((v k 24 95) = 0) → False := m3x01 (v k 72 284) (v k 24 95) (eqAt k 12 284)

private theorem l2428 (k : Nat) : ((v k 72 285) = 1) → ((v k 72 284) = 1) → False := m3x10 (v k 72 284) (v k 24 95) (eqAt k 12 284)

private theorem l2439 (k : Nat) : ((v k 72 285) = 3) → ((v k 72 284) ≠ 2) → ((v k 24 95) ≠ 2) → False := m3y32 (v k 72 284) (v k 24 95) (eqAt k 12 284)

private theorem l2441 (k : Nat) : ((v k 108 416) = 0) → ((v k 54 208) = 0) → False := m2x01 (v k 108 415) (v k 54 208) (eqAt k 18 415)

private theorem l2455 (k : Nat) : ((v k 108 417) = 0) → ((v k 36 139) = 0) → False := m3x01 (v k 108 416) (v k 36 139) (eqAt k 18 416)

private theorem l2468 (k : Nat) : ((v k 108 418) = 0) → ((v k 108 417) = 0) → False := m2x00 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l2469 (k : Nat) : ((v k 108 418) = 0) → ((v k 54 209) = 0) → False := m2x01 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l2472 (k : Nat) : ((v k 108 418) = 1) → ((v k 108 417) ≠ 0) → ((v k 54 209) ≠ 0) → False := m2y10 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l2475 (k : Nat) : ((v k 108 418) = 2) → ((v k 108 417) ≠ 0) → ((v k 54 209) ≠ 0) → False := m2y20 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l2479 (k : Nat) : ((v k 108 418) = 3) → ((v k 108 417) ≠ 0) → ((v k 54 209) ≠ 0) → False := m2y30 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l2484 (k : Nat) : ((v k 108 419) = 1) → ((v k 108 418) ≠ 0) → False := money10 (v k 108 418) (eqAt k 18 418)

private theorem l2486 (k : Nat) : ((v k 108 419) = 2) → ((v k 108 418) ≠ 0) → False := money20 (v k 108 418) (eqAt k 18 418)

private theorem l2487 (k : Nat) : ((v k 108 419) = 2) → ((v k 108 418) ≠ 1) → False := money21 (v k 108 418) (eqAt k 18 418)

private theorem l2489 (k : Nat) : ((v k 108 419) = 3) → ((v k 108 418) ≠ 0) → False := money30 (v k 108 418) (eqAt k 18 418)

private theorem l2490 (k : Nat) : ((v k 108 419) = 3) → ((v k 108 418) ≠ 1) → False := money31 (v k 108 418) (eqAt k 18 418)

private theorem l2492 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 419) = 0) → False := m23x00 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l2493 (k : Nat) : ((v k 108 420) = 0) → ((v k 54 210) = 0) → False := m23x01 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l2494 (k : Nat) : ((v k 108 420) = 0) → ((v k 36 140) = 0) → False := m23x02 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l2512 (k : Nat) : ((v k 108 421) = 1) → ((v k 108 420) ≠ 0) → False := money10 (v k 108 420) (eqAt k 18 420)

private theorem l2514 (k : Nat) : ((v k 108 421) = 2) → ((v k 108 420) ≠ 0) → False := money20 (v k 108 420) (eqAt k 18 420)

private theorem l2515 (k : Nat) : ((v k 108 421) = 2) → ((v k 108 420) ≠ 1) → False := money21 (v k 108 420) (eqAt k 18 420)

private theorem l2517 (k : Nat) : ((v k 108 421) = 3) → ((v k 108 420) ≠ 0) → False := money30 (v k 108 420) (eqAt k 18 420)

private theorem l2519 (k : Nat) : ((v k 108 421) = 3) → ((v k 108 420) ≠ 2) → False := money32 (v k 108 420) (eqAt k 18 420)

private theorem l2520 (k : Nat) : ((v k 108 422) = 0) → ((v k 108 421) = 0) → False := m2x00 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l2521 (k : Nat) : ((v k 108 422) = 0) → ((v k 54 211) = 0) → False := m2x01 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l2522 (k : Nat) : ((v k 108 422) = 1) → ((v k 108 421) = 1) → False := m2x10 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l2528 (k : Nat) : ((v k 108 422) = 2) → ((v k 108 421) ≠ 1) → ((v k 54 211) ≠ 1) → False := m2y21 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l2532 (k : Nat) : ((v k 108 422) = 3) → ((v k 108 421) ≠ 1) → ((v k 54 211) ≠ 1) → False := m2y31 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l2533 (k : Nat) : ((v k 108 422) = 3) → ((v k 108 421) ≠ 2) → ((v k 54 211) ≠ 2) → False := m2y32 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l2535 (k : Nat) : ((v k 108 423) = 0) → ((v k 36 141) = 0) → False := m3x01 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2538 (k : Nat) : ((v k 108 423) = 1) → ((v k 108 422) ≠ 0) → ((v k 36 141) ≠ 0) → False := m3y10 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2539 (k : Nat) : ((v k 108 423) = 2) → ((v k 108 422) = 2) → False := m3x20 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2541 (k : Nat) : ((v k 108 423) = 2) → ((v k 108 422) ≠ 0) → ((v k 36 141) ≠ 0) → False := m3y20 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2545 (k : Nat) : ((v k 108 423) = 3) → ((v k 108 422) ≠ 0) → ((v k 36 141) ≠ 0) → False := m3y30 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2546 (k : Nat) : ((v k 108 423) = 3) → ((v k 108 422) ≠ 1) → ((v k 36 141) ≠ 1) → False := m3y31 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2548 (k : Nat) : ((v k 108 424) = 0) → ((v k 108 423) = 0) → False := m2x00 (v k 108 423) (v k 54 212) (eqAt k 18 423)

private theorem l2552 (k : Nat) : ((v k 108 424) = 1) → ((v k 108 423) ≠ 0) → ((v k 54 212) ≠ 0) → False := m2y10 (v k 108 423) (v k 54 212) (eqAt k 18 423)

private theorem l2555 (k : Nat) : ((v k 108 424) = 2) → ((v k 108 423) ≠ 0) → ((v k 54 212) ≠ 0) → False := m2y20 (v k 108 423) (v k 54 212) (eqAt k 18 423)

private theorem l2556 (k : Nat) : ((v k 108 424) = 2) → ((v k 108 423) ≠ 1) → ((v k 54 212) ≠ 1) → False := m2y21 (v k 108 423) (v k 54 212) (eqAt k 18 423)

private theorem l2559 (k : Nat) : ((v k 108 424) = 3) → ((v k 108 423) ≠ 0) → ((v k 54 212) ≠ 0) → False := m2y30 (v k 108 423) (v k 54 212) (eqAt k 18 423)

private theorem l2560 (k : Nat) : ((v k 108 424) = 3) → ((v k 108 423) ≠ 1) → ((v k 54 212) ≠ 1) → False := m2y31 (v k 108 423) (v k 54 212) (eqAt k 18 423)

private theorem l2561 (k : Nat) : ((v k 108 424) = 3) → ((v k 108 423) ≠ 2) → ((v k 54 212) ≠ 2) → False := m2y32 (v k 108 423) (v k 54 212) (eqAt k 18 423)

private theorem l2562 (k : Nat) : ((v k 108 425) = 0) → ((v k 108 424) = 0) → False := monex00 (v k 108 424) (eqAt k 18 424)

private theorem l2564 (k : Nat) : ((v k 108 425) = 1) → ((v k 108 424) ≠ 0) → False := money10 (v k 108 424) (eqAt k 18 424)

private theorem l2566 (k : Nat) : ((v k 108 425) = 2) → ((v k 108 424) ≠ 0) → False := money20 (v k 108 424) (eqAt k 18 424)

private theorem l2567 (k : Nat) : ((v k 108 425) = 2) → ((v k 108 424) ≠ 1) → False := money21 (v k 108 424) (eqAt k 18 424)

private theorem l2569 (k : Nat) : ((v k 108 425) = 3) → ((v k 108 424) ≠ 0) → False := money30 (v k 108 424) (eqAt k 18 424)

private theorem l2570 (k : Nat) : ((v k 108 425) = 3) → ((v k 108 424) ≠ 1) → False := money31 (v k 108 424) (eqAt k 18 424)

private theorem l2572 (k : Nat) : ((v k 108 426) = 0) → ((v k 108 425) = 0) → False := m23x00 (v k 108 425) (v k 54 213) (v k 36 142) (eqAt k 18 425)

private theorem l2592 (k : Nat) : ((v k 108 427) = 1) → ((v k 108 426) ≠ 0) → False := money10 (v k 108 426) (eqAt k 18 426)

private theorem l2594 (k : Nat) : ((v k 108 427) = 2) → ((v k 108 426) ≠ 0) → False := money20 (v k 108 426) (eqAt k 18 426)

private theorem l2597 (k : Nat) : ((v k 108 427) = 3) → ((v k 108 426) ≠ 0) → False := money30 (v k 108 426) (eqAt k 18 426)

private theorem l2601 (k : Nat) : ((v k 144 552) = 0) → ((v k 72 276) = 0) → False := m23x01 (v k 144 551) (v k 72 276) (v k 48 184) (eqAt k 24 551)

private theorem l2620 (k : Nat) : ((v k 144 553) = 1) → ((v k 144 552) ≠ 0) → False := money10 (v k 144 552) (eqAt k 24 552)

private theorem l2622 (k : Nat) : ((v k 144 553) = 2) → ((v k 144 552) ≠ 0) → False := money20 (v k 144 552) (eqAt k 24 552)

private theorem l2625 (k : Nat) : ((v k 144 553) = 3) → ((v k 144 552) ≠ 0) → False := money30 (v k 144 552) (eqAt k 24 552)

private theorem l2628 (k : Nat) : ((v k 144 554) = 0) → ((v k 144 553) = 0) → False := m2x00 (v k 144 553) (v k 72 277) (eqAt k 24 553)

private theorem l2631 (k : Nat) : ((v k 144 554) = 1) → ((v k 72 277) = 1) → False := m2x11 (v k 144 553) (v k 72 277) (eqAt k 24 553)

private theorem l2641 (k : Nat) : ((v k 144 554) = 3) → ((v k 144 553) ≠ 2) → ((v k 72 277) ≠ 2) → False := m2y32 (v k 144 553) (v k 72 277) (eqAt k 24 553)

private theorem l2646 (k : Nat) : ((v k 144 555) = 1) → ((v k 144 554) ≠ 0) → ((v k 48 185) ≠ 0) → False := m3y10 (v k 144 554) (v k 48 185) (eqAt k 24 554)

private theorem l2647 (k : Nat) : ((v k 144 555) = 2) → ((v k 144 554) = 2) → False := m3x20 (v k 144 554) (v k 48 185) (eqAt k 24 554)

private theorem l2653 (k : Nat) : ((v k 144 555) = 3) → ((v k 144 554) ≠ 0) → ((v k 48 185) ≠ 0) → False := m3y30 (v k 144 554) (v k 48 185) (eqAt k 24 554)

private theorem l2656 (k : Nat) : ((v k 144 556) = 0) → ((v k 144 555) = 0) → False := m2x00 (v k 144 555) (v k 72 278) (eqAt k 24 555)

private theorem l2672 (k : Nat) : ((v k 144 557) = 1) → ((v k 144 556) ≠ 0) → False := money10 (v k 144 556) (eqAt k 24 556)

private theorem l2674 (k : Nat) : ((v k 144 557) = 2) → ((v k 144 556) ≠ 0) → False := money20 (v k 144 556) (eqAt k 24 556)

private theorem l2677 (k : Nat) : ((v k 144 557) = 3) → ((v k 144 556) ≠ 0) → False := money30 (v k 144 556) (eqAt k 24 556)

private theorem l2681 (k : Nat) : ((v k 144 558) = 0) → ((v k 72 279) = 0) → False := m23x01 (v k 144 557) (v k 72 279) (v k 48 186) (eqAt k 24 557)

private theorem l2698 (k : Nat) : ((v k 144 562) = 0) → ((v k 144 561) = 0) → False := m2x00 (v k 144 561) (v k 72 281) (eqAt k 24 561)

private theorem l2699 (k : Nat) : ((v k 144 562) = 0) → ((v k 72 281) = 0) → False := m2x01 (v k 144 561) (v k 72 281) (eqAt k 24 561)

private theorem l2714 (k : Nat) : ((v k 144 563) = 1) → ((v k 144 562) ≠ 0) → False := money10 (v k 144 562) (eqAt k 24 562)

private theorem l2716 (k : Nat) : ((v k 144 563) = 2) → ((v k 144 562) ≠ 0) → False := money20 (v k 144 562) (eqAt k 24 562)

private theorem l2719 (k : Nat) : ((v k 144 563) = 3) → ((v k 144 562) ≠ 0) → False := money30 (v k 144 562) (eqAt k 24 562)

private theorem l2722 (k : Nat) : ((v k 144 564) = 0) → ((v k 144 563) = 0) → False := m23x00 (v k 144 563) (v k 72 282) (v k 48 188) (eqAt k 24 563)

private theorem l2742 (k : Nat) : ((v k 144 565) = 1) → ((v k 144 564) ≠ 0) → False := money10 (v k 144 564) (eqAt k 24 564)

private theorem l2744 (k : Nat) : ((v k 144 565) = 2) → ((v k 144 564) ≠ 0) → False := money20 (v k 144 564) (eqAt k 24 564)

private theorem l2745 (k : Nat) : ((v k 144 565) = 2) → ((v k 144 564) ≠ 1) → False := money21 (v k 144 564) (eqAt k 24 564)

private theorem l2747 (k : Nat) : ((v k 144 565) = 3) → ((v k 144 564) ≠ 0) → False := money30 (v k 144 564) (eqAt k 24 564)

private theorem l2749 (k : Nat) : ((v k 144 565) = 3) → ((v k 144 564) ≠ 2) → False := money32 (v k 144 564) (eqAt k 24 564)

private theorem l2750 (k : Nat) : ((v k 144 566) = 0) → ((v k 144 565) = 0) → False := m2x00 (v k 144 565) (v k 72 283) (eqAt k 24 565)

private theorem l2751 (k : Nat) : ((v k 144 566) = 0) → ((v k 72 283) = 0) → False := m2x01 (v k 144 565) (v k 72 283) (eqAt k 24 565)

private theorem l2758 (k : Nat) : ((v k 144 566) = 2) → ((v k 144 565) ≠ 1) → ((v k 72 283) ≠ 1) → False := m2y21 (v k 144 565) (v k 72 283) (eqAt k 24 565)

private theorem l2763 (k : Nat) : ((v k 144 566) = 3) → ((v k 144 565) ≠ 2) → ((v k 72 283) ≠ 2) → False := m2y32 (v k 144 565) (v k 72 283) (eqAt k 24 565)

private theorem l2765 (k : Nat) : ((v k 144 567) = 0) → ((v k 48 189) = 0) → False := m3x01 (v k 144 566) (v k 48 189) (eqAt k 24 566)

private theorem l2766 (k : Nat) : ((v k 144 567) = 1) → ((v k 144 566) = 1) → False := m3x10 (v k 144 566) (v k 48 189) (eqAt k 24 566)

private theorem l2782 (k : Nat) : ((v k 144 568) = 1) → ((v k 144 567) ≠ 0) → ((v k 72 284) ≠ 0) → False := m2y10 (v k 144 567) (v k 72 284) (eqAt k 24 567)

private theorem l2784 (k : Nat) : ((v k 144 568) = 2) → ((v k 72 284) = 2) → False := m2x21 (v k 144 567) (v k 72 284) (eqAt k 24 567)

private theorem l2790 (k : Nat) : ((v k 144 568) = 3) → ((v k 144 567) ≠ 1) → ((v k 72 284) ≠ 1) → False := m2y31 (v k 144 567) (v k 72 284) (eqAt k 24 567)

private theorem l2792 (k : Nat) : ((v k 144 569) = 0) → ((v k 144 568) = 0) → False := monex00 (v k 144 568) (eqAt k 24 568)

private theorem l2810 (k : Nat) : ((v k 144 570) = 2) → ((v k 72 285) = 2) → False := m23x21 (v k 144 569) (v k 72 285) (v k 48 190) (eqAt k 24 569)

private theorem l2811 (k : Nat) : ((v k 144 570) = 2) → ((v k 48 190) = 2) → False := m23x22 (v k 144 569) (v k 72 285) (v k 48 190) (eqAt k 24 569)

private theorem l2812 (k : Nat) : ((v k 144 570) = 2) → ((v k 144 569) ≠ 0) → ((v k 72 285) ≠ 0) → ((v k 48 190) ≠ 0) → False := m23y20 (v k 144 569) (v k 72 285) (v k 48 190) (eqAt k 24 569)

private theorem l2822 (k : Nat) : ((v k 162 624) = 0) → ((v k 54 208) = 0) → False := m23x02 (v k 162 623) (v k 81 312) (v k 54 208) (eqAt k 27 623)

private theorem l2840 (k : Nat) : ((v k 162 625) = 1) → ((v k 162 624) ≠ 0) → False := money10 (v k 162 624) (eqAt k 27 624)

private theorem l2842 (k : Nat) : ((v k 162 625) = 2) → ((v k 162 624) ≠ 0) → False := money20 (v k 162 624) (eqAt k 27 624)

private theorem l2845 (k : Nat) : ((v k 162 625) = 3) → ((v k 162 624) ≠ 0) → False := money30 (v k 162 624) (eqAt k 27 624)

private theorem l2850 (k : Nat) : ((v k 162 630) = 0) → ((v k 54 210) = 0) → False := m23x02 (v k 162 629) (v k 81 315) (v k 54 210) (eqAt k 27 629)

private theorem l2868 (k : Nat) : ((v k 162 631) = 1) → ((v k 162 630) ≠ 0) → False := money10 (v k 162 630) (eqAt k 27 630)

private theorem l2870 (k : Nat) : ((v k 162 631) = 2) → ((v k 162 630) ≠ 0) → False := money20 (v k 162 630) (eqAt k 27 630)

private theorem l2873 (k : Nat) : ((v k 162 631) = 3) → ((v k 162 630) ≠ 0) → False := money30 (v k 162 630) (eqAt k 27 630)

private theorem l2876 (k : Nat) : ((v k 162 632) = 0) → ((v k 162 631) = 0) → False := m2x00 (v k 162 631) (v k 81 316) (eqAt k 27 631)

private theorem l2892 (k : Nat) : ((v k 162 637) = 1) → ((v k 162 636) ≠ 0) → False := money10 (v k 162 636) (eqAt k 27 636)

private theorem l2894 (k : Nat) : ((v k 162 637) = 2) → ((v k 162 636) ≠ 0) → False := money20 (v k 162 636) (eqAt k 27 636)

private theorem l2897 (k : Nat) : ((v k 162 637) = 3) → ((v k 162 636) ≠ 0) → False := money30 (v k 162 636) (eqAt k 27 636)

private theorem l2904 (k : Nat) : ((v k 162 639) = 1) → ((v k 162 638) ≠ 0) → ((v k 54 213) ≠ 0) → False := m3y10 (v k 162 638) (v k 54 213) (eqAt k 27 638)

private theorem l2907 (k : Nat) : ((v k 162 639) = 2) → ((v k 162 638) ≠ 0) → ((v k 54 213) ≠ 0) → False := m3y20 (v k 162 638) (v k 54 213) (eqAt k 27 638)

private theorem l2911 (k : Nat) : ((v k 162 639) = 3) → ((v k 162 638) ≠ 0) → ((v k 54 213) ≠ 0) → False := m3y30 (v k 162 638) (v k 54 213) (eqAt k 27 638)

private theorem l2915 (k : Nat) : ((v k 216 831) = 0) → ((v k 72 277) = 0) → False := m3x01 (v k 216 830) (v k 72 277) (eqAt k 36 830)

private theorem l2932 (k : Nat) : ((v k 216 832) = 1) → ((v k 216 831) ≠ 0) → ((v k 108 416) ≠ 0) → False := m2y10 (v k 216 831) (v k 108 416) (eqAt k 36 831)

private theorem l2935 (k : Nat) : ((v k 216 832) = 2) → ((v k 216 831) ≠ 0) → ((v k 108 416) ≠ 0) → False := m2y20 (v k 216 831) (v k 108 416) (eqAt k 36 831)

private theorem l2939 (k : Nat) : ((v k 216 832) = 3) → ((v k 216 831) ≠ 0) → ((v k 108 416) ≠ 0) → False := m2y30 (v k 216 831) (v k 108 416) (eqAt k 36 831)

private theorem l2942 (k : Nat) : ((v k 216 833) = 0) → ((v k 216 832) = 0) → False := monex00 (v k 216 832) (eqAt k 36 832)

private theorem l2952 (k : Nat) : ((v k 216 834) = 0) → ((v k 216 833) = 0) → False := m23x00 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l2958 (k : Nat) : ((v k 216 834) = 1) → ((v k 216 833) ≠ 0) → ((v k 108 417) ≠ 0) → ((v k 72 278) ≠ 0) → False := m23y10 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l2961 (k : Nat) : ((v k 216 834) = 2) → ((v k 72 278) = 2) → False := m23x22 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l2962 (k : Nat) : ((v k 216 834) = 2) → ((v k 216 833) ≠ 0) → ((v k 108 417) ≠ 0) → ((v k 72 278) ≠ 0) → False := m23y20 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l2967 (k : Nat) : ((v k 216 834) = 3) → ((v k 216 833) ≠ 0) → ((v k 108 417) ≠ 0) → ((v k 72 278) ≠ 0) → False := m23y30 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l2970 (k : Nat) : ((v k 216 835) = 0) → ((v k 216 834) = 0) → False := monex00 (v k 216 834) (eqAt k 36 834)

private theorem l2972 (k : Nat) : ((v k 216 835) = 1) → ((v k 216 834) ≠ 0) → False := money10 (v k 216 834) (eqAt k 36 834)

private theorem l2975 (k : Nat) : ((v k 216 835) = 2) → ((v k 216 834) ≠ 1) → False := money21 (v k 216 834) (eqAt k 36 834)

private theorem l2978 (k : Nat) : ((v k 216 835) = 3) → ((v k 216 834) ≠ 1) → False := money31 (v k 216 834) (eqAt k 36 834)

private theorem l2979 (k : Nat) : ((v k 216 835) = 3) → ((v k 216 834) ≠ 2) → False := money32 (v k 216 834) (eqAt k 36 834)

private theorem l2981 (k : Nat) : ((v k 216 836) = 0) → ((v k 108 418) = 0) → False := m2x01 (v k 216 835) (v k 108 418) (eqAt k 36 835)

private theorem l2988 (k : Nat) : ((v k 216 836) = 2) → ((v k 216 835) ≠ 1) → ((v k 108 418) ≠ 1) → False := m2y21 (v k 216 835) (v k 108 418) (eqAt k 36 835)

private theorem l2992 (k : Nat) : ((v k 216 836) = 3) → ((v k 216 835) ≠ 1) → ((v k 108 418) ≠ 1) → False := m2y31 (v k 216 835) (v k 108 418) (eqAt k 36 835)

private theorem l2995 (k : Nat) : ((v k 216 837) = 0) → ((v k 72 279) = 0) → False := m3x01 (v k 216 836) (v k 72 279) (eqAt k 36 836)

private theorem l3011 (k : Nat) : ((v k 216 838) = 1) → ((v k 108 419) = 1) → False := m2x11 (v k 216 837) (v k 108 419) (eqAt k 36 837)

private theorem l3015 (k : Nat) : ((v k 216 838) = 2) → ((v k 216 837) ≠ 0) → ((v k 108 419) ≠ 0) → False := m2y20 (v k 216 837) (v k 108 419) (eqAt k 36 837)

private theorem l3019 (k : Nat) : ((v k 216 838) = 3) → ((v k 216 837) ≠ 0) → ((v k 108 419) ≠ 0) → False := m2y30 (v k 216 837) (v k 108 419) (eqAt k 36 837)

private theorem l3024 (k : Nat) : ((v k 216 840) = 0) → ((v k 72 280) = 0) → False := m23x02 (v k 216 839) (v k 108 420) (v k 72 280) (eqAt k 36 839)

private theorem l3040 (k : Nat) : ((v k 216 841) = 0) → ((v k 216 840) = 0) → False := monex00 (v k 216 840) (eqAt k 36 840)

private theorem l3042 (k : Nat) : ((v k 216 841) = 1) → ((v k 216 840) ≠ 0) → False := money10 (v k 216 840) (eqAt k 36 840)

private theorem l3044 (k : Nat) : ((v k 216 841) = 2) → ((v k 216 840) ≠ 0) → False := money20 (v k 216 840) (eqAt k 36 840)

private theorem l3045 (k : Nat) : ((v k 216 841) = 2) → ((v k 216 840) ≠ 1) → False := money21 (v k 216 840) (eqAt k 36 840)

private theorem l3047 (k : Nat) : ((v k 216 841) = 3) → ((v k 216 840) ≠ 0) → False := money30 (v k 216 840) (eqAt k 36 840)

private theorem l3048 (k : Nat) : ((v k 216 841) = 3) → ((v k 216 840) ≠ 1) → False := money31 (v k 216 840) (eqAt k 36 840)

private theorem l3050 (k : Nat) : ((v k 216 842) = 0) → ((v k 216 841) = 0) → False := m2x00 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l3051 (k : Nat) : ((v k 216 842) = 0) → ((v k 108 421) = 0) → False := m2x01 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l3053 (k : Nat) : ((v k 216 842) = 1) → ((v k 108 421) = 1) → False := m2x11 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l3058 (k : Nat) : ((v k 216 842) = 2) → ((v k 216 841) ≠ 1) → ((v k 108 421) ≠ 1) → False := m2y21 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l3063 (k : Nat) : ((v k 216 842) = 3) → ((v k 216 841) ≠ 2) → ((v k 108 421) ≠ 2) → False := m2y32 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l3065 (k : Nat) : ((v k 216 843) = 0) → ((v k 72 281) = 0) → False := m3x01 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l3066 (k : Nat) : ((v k 216 843) = 1) → ((v k 216 842) = 1) → False := m3x10 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l3077 (k : Nat) : ((v k 216 843) = 3) → ((v k 216 842) ≠ 2) → ((v k 72 281) ≠ 2) → False := m3y32 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l3081 (k : Nat) : ((v k 216 844) = 1) → ((v k 108 422) = 1) → False := m2x11 (v k 216 843) (v k 108 422) (eqAt k 36 843)

private theorem l3082 (k : Nat) : ((v k 216 844) = 1) → ((v k 216 843) ≠ 0) → ((v k 108 422) ≠ 0) → False := m2y10 (v k 216 843) (v k 108 422) (eqAt k 36 843)

private theorem l3085 (k : Nat) : ((v k 216 844) = 2) → ((v k 216 843) ≠ 0) → ((v k 108 422) ≠ 0) → False := m2y20 (v k 216 843) (v k 108 422) (eqAt k 36 843)

private theorem l3089 (k : Nat) : ((v k 216 844) = 3) → ((v k 216 843) ≠ 0) → ((v k 108 422) ≠ 0) → False := m2y30 (v k 216 843) (v k 108 422) (eqAt k 36 843)

private theorem l3093 (k : Nat) : ((v k 216 846) = 0) → ((v k 108 423) = 0) → False := m23x01 (v k 216 845) (v k 108 423) (v k 72 282) (eqAt k 36 845)

private theorem l3112 (k : Nat) : ((v k 216 847) = 1) → ((v k 216 846) ≠ 0) → False := money10 (v k 216 846) (eqAt k 36 846)

private theorem l3114 (k : Nat) : ((v k 216 847) = 2) → ((v k 216 846) ≠ 0) → False := money20 (v k 216 846) (eqAt k 36 846)

private theorem l3115 (k : Nat) : ((v k 216 847) = 2) → ((v k 216 846) ≠ 1) → False := money21 (v k 216 846) (eqAt k 36 846)

private theorem l3117 (k : Nat) : ((v k 216 847) = 3) → ((v k 216 846) ≠ 0) → False := money30 (v k 216 846) (eqAt k 36 846)

private theorem l3119 (k : Nat) : ((v k 216 847) = 3) → ((v k 216 846) ≠ 2) → False := money32 (v k 216 846) (eqAt k 36 846)

private theorem l3120 (k : Nat) : ((v k 216 848) = 0) → ((v k 216 847) = 0) → False := m2x00 (v k 216 847) (v k 108 424) (eqAt k 36 847)

private theorem l3121 (k : Nat) : ((v k 216 848) = 0) → ((v k 108 424) = 0) → False := m2x01 (v k 216 847) (v k 108 424) (eqAt k 36 847)

private theorem l3123 (k : Nat) : ((v k 216 848) = 1) → ((v k 108 424) = 1) → False := m2x11 (v k 216 847) (v k 108 424) (eqAt k 36 847)

private theorem l3135 (k : Nat) : ((v k 216 849) = 0) → ((v k 72 283) = 0) → False := m3x01 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l3138 (k : Nat) : ((v k 216 849) = 1) → ((v k 216 848) ≠ 0) → ((v k 72 283) ≠ 0) → False := m3y10 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l3141 (k : Nat) : ((v k 216 849) = 2) → ((v k 216 848) ≠ 0) → ((v k 72 283) ≠ 0) → False := m3y20 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l3142 (k : Nat) : ((v k 216 849) = 2) → ((v k 216 848) ≠ 1) → ((v k 72 283) ≠ 1) → False := m3y21 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l3145 (k : Nat) : ((v k 216 849) = 3) → ((v k 216 848) ≠ 0) → ((v k 72 283) ≠ 0) → False := m3y30 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l3146 (k : Nat) : ((v k 216 849) = 3) → ((v k 216 848) ≠ 1) → ((v k 72 283) ≠ 1) → False := m3y31 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l3147 (k : Nat) : ((v k 216 849) = 3) → ((v k 216 848) ≠ 2) → ((v k 72 283) ≠ 2) → False := m3y32 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l3148 (k : Nat) : ((v k 216 850) = 0) → ((v k 216 849) = 0) → False := m2x00 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3149 (k : Nat) : ((v k 216 850) = 0) → ((v k 108 425) = 0) → False := m2x01 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3151 (k : Nat) : ((v k 216 850) = 1) → ((v k 108 425) = 1) → False := m2x11 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3152 (k : Nat) : ((v k 216 850) = 1) → ((v k 216 849) ≠ 0) → ((v k 108 425) ≠ 0) → False := m2y10 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3155 (k : Nat) : ((v k 216 850) = 2) → ((v k 216 849) ≠ 0) → ((v k 108 425) ≠ 0) → False := m2y20 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3156 (k : Nat) : ((v k 216 850) = 2) → ((v k 216 849) ≠ 1) → ((v k 108 425) ≠ 1) → False := m2y21 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3159 (k : Nat) : ((v k 216 850) = 3) → ((v k 216 849) ≠ 0) → ((v k 108 425) ≠ 0) → False := m2y30 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3160 (k : Nat) : ((v k 216 850) = 3) → ((v k 216 849) ≠ 1) → ((v k 108 425) ≠ 1) → False := m2y31 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l3164 (k : Nat) : ((v k 216 851) = 1) → ((v k 216 850) ≠ 0) → False := money10 (v k 216 850) (eqAt k 36 850)

private theorem l3166 (k : Nat) : ((v k 216 851) = 2) → ((v k 216 850) ≠ 0) → False := money20 (v k 216 850) (eqAt k 36 850)

private theorem l3169 (k : Nat) : ((v k 216 851) = 3) → ((v k 216 850) ≠ 0) → False := money30 (v k 216 850) (eqAt k 36 850)

private theorem l3172 (k : Nat) : ((v k 216 852) = 0) → ((v k 216 851) = 0) → False := m23x00 (v k 216 851) (v k 108 426) (v k 72 284) (eqAt k 36 851)

private theorem l3192 (k : Nat) : ((v k 216 853) = 1) → ((v k 216 852) ≠ 0) → False := money10 (v k 216 852) (eqAt k 36 852)

private theorem l3194 (k : Nat) : ((v k 216 853) = 2) → ((v k 216 852) ≠ 0) → False := money20 (v k 216 852) (eqAt k 36 852)

private theorem l3197 (k : Nat) : ((v k 216 853) = 3) → ((v k 216 852) ≠ 0) → False := money30 (v k 216 852) (eqAt k 36 852)

private theorem l3200 (k : Nat) : ((v k 216 854) = 0) → ((v k 216 853) = 0) → False := m2x00 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l3208 (k : Nat) : ((v k 216 854) = 2) → ((v k 216 853) ≠ 1) → ((v k 108 427) ≠ 1) → False := m2y21 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l3212 (k : Nat) : ((v k 216 854) = 3) → ((v k 216 853) ≠ 1) → ((v k 108 427) ≠ 1) → False := m2y31 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l3218 (k : Nat) : ((v k 216 855) = 1) → ((v k 216 854) ≠ 0) → ((v k 72 285) ≠ 0) → False := m3y10 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l3221 (k : Nat) : ((v k 216 855) = 2) → ((v k 216 854) ≠ 0) → ((v k 72 285) ≠ 0) → False := m3y20 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l3225 (k : Nat) : ((v k 216 855) = 3) → ((v k 216 854) ≠ 0) → ((v k 72 285) ≠ 0) → False := m3y30 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l3229 (k : Nat) : ((v k 324 1250) = 0) → ((v k 162 625) = 0) → False := m2x01 (v k 324 1249) (v k 162 625) (eqAt k 54 1249)

private theorem l3246 (k : Nat) : ((v k 324 1251) = 1) → ((v k 324 1250) ≠ 0) → ((v k 108 417) ≠ 0) → False := m3y10 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l3249 (k : Nat) : ((v k 324 1251) = 2) → ((v k 324 1250) ≠ 0) → ((v k 108 417) ≠ 0) → False := m3y20 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l3253 (k : Nat) : ((v k 324 1251) = 3) → ((v k 324 1250) ≠ 0) → ((v k 108 417) ≠ 0) → False := m3y30 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l3254 (k : Nat) : ((v k 324 1251) = 3) → ((v k 324 1250) ≠ 1) → ((v k 108 417) ≠ 1) → False := m3y31 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l3255 (k : Nat) : ((v k 324 1251) = 3) → ((v k 324 1250) ≠ 2) → ((v k 108 417) ≠ 2) → False := m3y32 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l3258 (k : Nat) : ((v k 324 1255) = 1) → ((v k 324 1254) ≠ 0) → False := money10 (v k 324 1254) (eqAt k 54 1254)

private theorem l3260 (k : Nat) : ((v k 324 1255) = 2) → ((v k 324 1254) ≠ 0) → False := money20 (v k 324 1254) (eqAt k 54 1254)

private theorem l3263 (k : Nat) : ((v k 324 1255) = 3) → ((v k 324 1254) ≠ 0) → False := money30 (v k 324 1254) (eqAt k 54 1254)

private theorem l3269 (k : Nat) : ((v k 324 1257) = 1) → ((v k 108 419) = 1) → False := m3x11 (v k 324 1256) (v k 108 419) (eqAt k 54 1256)

private theorem l3281 (k : Nat) : ((v k 324 1260) = 0) → ((v k 162 630) = 0) → False := m23x01 (v k 324 1259) (v k 162 630) (v k 108 420) (eqAt k 54 1259)

private theorem l3300 (k : Nat) : ((v k 324 1261) = 1) → ((v k 324 1260) ≠ 0) → False := money10 (v k 324 1260) (eqAt k 54 1260)

private theorem l3302 (k : Nat) : ((v k 324 1261) = 2) → ((v k 324 1260) ≠ 0) → False := money20 (v k 324 1260) (eqAt k 54 1260)

private theorem l3305 (k : Nat) : ((v k 324 1261) = 3) → ((v k 324 1260) ≠ 0) → False := money30 (v k 324 1260) (eqAt k 54 1260)

private theorem l3308 (k : Nat) : ((v k 324 1262) = 0) → ((v k 324 1261) = 0) → False := m2x00 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l3309 (k : Nat) : ((v k 324 1262) = 0) → ((v k 162 631) = 0) → False := m2x01 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l3323 (k : Nat) : ((v k 324 1263) = 0) → ((v k 108 421) = 0) → False := m3x01 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l3340 (k : Nat) : ((v k 324 1264) = 1) → ((v k 324 1263) ≠ 0) → ((v k 162 632) ≠ 0) → False := m2y10 (v k 324 1263) (v k 162 632) (eqAt k 54 1263)

private theorem l3343 (k : Nat) : ((v k 324 1264) = 2) → ((v k 324 1263) ≠ 0) → ((v k 162 632) ≠ 0) → False := m2y20 (v k 324 1263) (v k 162 632) (eqAt k 54 1263)

private theorem l3347 (k : Nat) : ((v k 324 1264) = 3) → ((v k 324 1263) ≠ 0) → ((v k 162 632) ≠ 0) → False := m2y30 (v k 324 1263) (v k 162 632) (eqAt k 54 1263)

private theorem l3350 (k : Nat) : ((v k 324 1265) = 0) → ((v k 324 1264) = 0) → False := monex00 (v k 324 1264) (eqAt k 54 1264)

private theorem l3352 (k : Nat) : ((v k 324 1265) = 1) → ((v k 324 1264) ≠ 0) → False := money10 (v k 324 1264) (eqAt k 54 1264)

private theorem l3354 (k : Nat) : ((v k 324 1265) = 2) → ((v k 324 1264) ≠ 0) → False := money20 (v k 324 1264) (eqAt k 54 1264)

private theorem l3355 (k : Nat) : ((v k 324 1265) = 2) → ((v k 324 1264) ≠ 1) → False := money21 (v k 324 1264) (eqAt k 54 1264)

private theorem l3357 (k : Nat) : ((v k 324 1265) = 3) → ((v k 324 1264) ≠ 0) → False := money30 (v k 324 1264) (eqAt k 54 1264)

private theorem l3358 (k : Nat) : ((v k 324 1265) = 3) → ((v k 324 1264) ≠ 1) → False := money31 (v k 324 1264) (eqAt k 54 1264)

private theorem l3363 (k : Nat) : ((v k 324 1266) = 1) → ((v k 324 1265) = 1) → False := m23x10 (v k 324 1265) (v k 162 633) (v k 108 422) (eqAt k 54 1265)

private theorem l3365 (k : Nat) : ((v k 324 1266) = 1) → ((v k 108 422) = 1) → False := m23x12 (v k 324 1265) (v k 162 633) (v k 108 422) (eqAt k 54 1265)

private theorem l3369 (k : Nat) : ((v k 324 1266) = 2) → ((v k 108 422) = 2) → False := m23x22 (v k 324 1265) (v k 162 633) (v k 108 422) (eqAt k 54 1265)

private theorem l3379 (k : Nat) : ((v k 324 1272) = 0) → ((v k 162 636) = 0) → False := m23x01 (v k 324 1271) (v k 162 636) (v k 108 424) (eqAt k 54 1271)

private theorem l3380 (k : Nat) : ((v k 324 1272) = 0) → ((v k 108 424) = 0) → False := m23x02 (v k 324 1271) (v k 162 636) (v k 108 424) (eqAt k 54 1271)

private theorem l3398 (k : Nat) : ((v k 324 1273) = 1) → ((v k 324 1272) ≠ 0) → False := money10 (v k 324 1272) (eqAt k 54 1272)

private theorem l3400 (k : Nat) : ((v k 324 1273) = 2) → ((v k 324 1272) ≠ 0) → False := money20 (v k 324 1272) (eqAt k 54 1272)

private theorem l3401 (k : Nat) : ((v k 324 1273) = 2) → ((v k 324 1272) ≠ 1) → False := money21 (v k 324 1272) (eqAt k 54 1272)

private theorem l3403 (k : Nat) : ((v k 324 1273) = 3) → ((v k 324 1272) ≠ 0) → False := money30 (v k 324 1272) (eqAt k 54 1272)

private theorem l3406 (k : Nat) : ((v k 324 1274) = 0) → ((v k 324 1273) = 0) → False := m2x00 (v k 324 1273) (v k 162 637) (eqAt k 54 1273)

private theorem l3407 (k : Nat) : ((v k 324 1274) = 0) → ((v k 162 637) = 0) → False := m2x01 (v k 324 1273) (v k 162 637) (eqAt k 54 1273)

private theorem l3421 (k : Nat) : ((v k 324 1275) = 0) → ((v k 108 425) = 0) → False := m3x01 (v k 324 1274) (v k 108 425) (eqAt k 54 1274)

private theorem l3423 (k : Nat) : ((v k 324 1275) = 1) → ((v k 108 425) = 1) → False := m3x11 (v k 324 1274) (v k 108 425) (eqAt k 54 1274)

private theorem l3435 (k : Nat) : ((v k 324 1276) = 0) → ((v k 162 638) = 0) → False := m2x01 (v k 324 1275) (v k 162 638) (eqAt k 54 1275)

private theorem l3450 (k : Nat) : ((v k 324 1277) = 1) → ((v k 324 1276) ≠ 0) → False := money10 (v k 324 1276) (eqAt k 54 1276)

private theorem l3452 (k : Nat) : ((v k 324 1277) = 2) → ((v k 324 1276) ≠ 0) → False := money20 (v k 324 1276) (eqAt k 54 1276)

private theorem l3453 (k : Nat) : ((v k 324 1277) = 2) → ((v k 324 1276) ≠ 1) → False := money21 (v k 324 1276) (eqAt k 54 1276)

private theorem l3455 (k : Nat) : ((v k 324 1277) = 3) → ((v k 324 1276) ≠ 0) → False := money30 (v k 324 1276) (eqAt k 54 1276)

private theorem l3457 (k : Nat) : ((v k 324 1277) = 3) → ((v k 324 1276) ≠ 2) → False := money32 (v k 324 1276) (eqAt k 54 1276)

private theorem l3458 (k : Nat) : ((v k 324 1278) = 0) → ((v k 324 1277) = 0) → False := m23x00 (v k 324 1277) (v k 162 639) (v k 108 426) (eqAt k 54 1277)

private theorem l3459 (k : Nat) : ((v k 324 1278) = 0) → ((v k 162 639) = 0) → False := m23x01 (v k 324 1277) (v k 162 639) (v k 108 426) (eqAt k 54 1277)

private theorem l3478 (k : Nat) : ((v k 324 1279) = 1) → ((v k 324 1278) ≠ 0) → False := money10 (v k 324 1278) (eqAt k 54 1278)

private theorem l3480 (k : Nat) : ((v k 324 1279) = 2) → ((v k 324 1278) ≠ 0) → False := money20 (v k 324 1278) (eqAt k 54 1278)

private theorem l3481 (k : Nat) : ((v k 324 1279) = 2) → ((v k 324 1278) ≠ 1) → False := money21 (v k 324 1278) (eqAt k 54 1278)

private theorem l3483 (k : Nat) : ((v k 324 1279) = 3) → ((v k 324 1278) ≠ 0) → False := money30 (v k 324 1278) (eqAt k 54 1278)

private theorem l3486 (k : Nat) : ((v k 324 1280) = 0) → ((v k 324 1279) = 0) → False := m2x00 (v k 324 1279) (v k 162 640) (eqAt k 54 1279)

private theorem l3501 (k : Nat) : ((v k 324 1281) = 0) → ((v k 108 427) = 0) → False := m3x01 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3515 (k : Nat) : ((v k 432 1668) = 0) → ((v k 216 834) = 0) → False := m23x01 (v k 432 1667) (v k 216 834) (v k 144 556) (eqAt k 72 1667)

private theorem l3534 (k : Nat) : ((v k 432 1669) = 1) → ((v k 432 1668) ≠ 0) → False := money10 (v k 432 1668) (eqAt k 72 1668)

private theorem l3536 (k : Nat) : ((v k 432 1669) = 2) → ((v k 432 1668) ≠ 0) → False := money20 (v k 432 1668) (eqAt k 72 1668)

private theorem l3537 (k : Nat) : ((v k 432 1669) = 2) → ((v k 432 1668) ≠ 1) → False := money21 (v k 432 1668) (eqAt k 72 1668)

private theorem l3539 (k : Nat) : ((v k 432 1669) = 3) → ((v k 432 1668) ≠ 0) → False := money30 (v k 432 1668) (eqAt k 72 1668)

private theorem l3541 (k : Nat) : ((v k 432 1669) = 3) → ((v k 432 1668) ≠ 2) → False := money32 (v k 432 1668) (eqAt k 72 1668)

private theorem l3542 (k : Nat) : ((v k 432 1670) = 0) → ((v k 432 1669) = 0) → False := m2x00 (v k 432 1669) (v k 216 835) (eqAt k 72 1669)

private theorem l3545 (k : Nat) : ((v k 432 1670) = 1) → ((v k 216 835) = 1) → False := m2x11 (v k 432 1669) (v k 216 835) (eqAt k 72 1669)

private theorem l3555 (k : Nat) : ((v k 432 1670) = 3) → ((v k 432 1669) ≠ 2) → ((v k 216 835) ≠ 2) → False := m2y32 (v k 432 1669) (v k 216 835) (eqAt k 72 1669)

private theorem l3557 (k : Nat) : ((v k 432 1671) = 0) → ((v k 144 557) = 0) → False := m3x01 (v k 432 1670) (v k 144 557) (eqAt k 72 1670)

private theorem l3574 (k : Nat) : ((v k 432 1672) = 1) → ((v k 432 1671) ≠ 0) → ((v k 216 836) ≠ 0) → False := m2y10 (v k 432 1671) (v k 216 836) (eqAt k 72 1671)

private theorem l3577 (k : Nat) : ((v k 432 1672) = 2) → ((v k 432 1671) ≠ 0) → ((v k 216 836) ≠ 0) → False := m2y20 (v k 432 1671) (v k 216 836) (eqAt k 72 1671)

private theorem l3581 (k : Nat) : ((v k 432 1672) = 3) → ((v k 432 1671) ≠ 0) → ((v k 216 836) ≠ 0) → False := m2y30 (v k 432 1671) (v k 216 836) (eqAt k 72 1671)

private theorem l3584 (k : Nat) : ((v k 432 1673) = 0) → ((v k 432 1672) = 0) → False := monex00 (v k 432 1672) (eqAt k 72 1672)

private theorem l3600 (k : Nat) : ((v k 432 1674) = 1) → ((v k 432 1673) ≠ 0) → ((v k 216 837) ≠ 0) → ((v k 144 558) ≠ 0) → False := m23y10 (v k 432 1673) (v k 216 837) (v k 144 558) (eqAt k 72 1673)

private theorem l3604 (k : Nat) : ((v k 432 1674) = 2) → ((v k 432 1673) ≠ 0) → ((v k 216 837) ≠ 0) → ((v k 144 558) ≠ 0) → False := m23y20 (v k 432 1673) (v k 216 837) (v k 144 558) (eqAt k 72 1673)

private theorem l3609 (k : Nat) : ((v k 432 1674) = 3) → ((v k 432 1673) ≠ 0) → ((v k 216 837) ≠ 0) → ((v k 144 558) ≠ 0) → False := m23y30 (v k 432 1673) (v k 216 837) (v k 144 558) (eqAt k 72 1673)

private theorem l3612 (k : Nat) : ((v k 432 1675) = 0) → ((v k 432 1674) = 0) → False := monex00 (v k 432 1674) (eqAt k 72 1674)

private theorem l3617 (k : Nat) : ((v k 432 1675) = 2) → ((v k 432 1674) ≠ 1) → False := money21 (v k 432 1674) (eqAt k 72 1674)

private theorem l3621 (k : Nat) : ((v k 432 1675) = 3) → ((v k 432 1674) ≠ 2) → False := money32 (v k 432 1674) (eqAt k 72 1674)

private theorem l3623 (k : Nat) : ((v k 432 1676) = 0) → ((v k 216 838) = 0) → False := m2x01 (v k 432 1675) (v k 216 838) (eqAt k 72 1675)

private theorem l3624 (k : Nat) : ((v k 432 1676) = 1) → ((v k 432 1675) = 1) → False := m2x10 (v k 432 1675) (v k 216 838) (eqAt k 72 1675)

private theorem l3635 (k : Nat) : ((v k 432 1676) = 3) → ((v k 432 1675) ≠ 2) → ((v k 216 838) ≠ 2) → False := m2y32 (v k 432 1675) (v k 216 838) (eqAt k 72 1675)

private theorem l3637 (k : Nat) : ((v k 432 1680) = 0) → ((v k 216 840) = 0) → False := m23x01 (v k 432 1679) (v k 216 840) (v k 144 560) (eqAt k 72 1679)

private theorem l3656 (k : Nat) : ((v k 432 1681) = 1) → ((v k 432 1680) ≠ 0) → False := money10 (v k 432 1680) (eqAt k 72 1680)

private theorem l3658 (k : Nat) : ((v k 432 1681) = 2) → ((v k 432 1680) ≠ 0) → False := money20 (v k 432 1680) (eqAt k 72 1680)

private theorem l3661 (k : Nat) : ((v k 432 1681) = 3) → ((v k 432 1680) ≠ 0) → False := money30 (v k 432 1680) (eqAt k 72 1680)

private theorem l3664 (k : Nat) : ((v k 432 1682) = 0) → ((v k 432 1681) = 0) → False := m2x00 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l3665 (k : Nat) : ((v k 432 1682) = 0) → ((v k 216 841) = 0) → False := m2x01 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l3667 (k : Nat) : ((v k 432 1682) = 1) → ((v k 216 841) = 1) → False := m2x11 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l3677 (k : Nat) : ((v k 432 1682) = 3) → ((v k 432 1681) ≠ 2) → ((v k 216 841) ≠ 2) → False := m2y32 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l3679 (k : Nat) : ((v k 432 1683) = 0) → ((v k 144 561) = 0) → False := m3x01 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3682 (k : Nat) : ((v k 432 1683) = 1) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y10 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3685 (k : Nat) : ((v k 432 1683) = 2) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y20 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3689 (k : Nat) : ((v k 432 1683) = 3) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y30 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3692 (k : Nat) : ((v k 432 1684) = 0) → ((v k 432 1683) = 0) → False := m2x00 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3695 (k : Nat) : ((v k 432 1684) = 1) → ((v k 216 842) = 1) → False := m2x11 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3696 (k : Nat) : ((v k 432 1684) = 1) → ((v k 432 1683) ≠ 0) → ((v k 216 842) ≠ 0) → False := m2y10 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3699 (k : Nat) : ((v k 432 1684) = 2) → ((v k 432 1683) ≠ 0) → ((v k 216 842) ≠ 0) → False := m2y20 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3703 (k : Nat) : ((v k 432 1684) = 3) → ((v k 432 1683) ≠ 0) → ((v k 216 842) ≠ 0) → False := m2y30 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3705 (k : Nat) : ((v k 432 1684) = 3) → ((v k 432 1683) ≠ 2) → ((v k 216 842) ≠ 2) → False := m2y32 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3706 (k : Nat) : ((v k 432 1685) = 0) → ((v k 432 1684) = 0) → False := monex00 (v k 432 1684) (eqAt k 72 1684)

private theorem l3711 (k : Nat) : ((v k 432 1685) = 2) → ((v k 432 1684) ≠ 1) → False := money21 (v k 432 1684) (eqAt k 72 1684)

private theorem l3715 (k : Nat) : ((v k 432 1685) = 3) → ((v k 432 1684) ≠ 2) → False := money32 (v k 432 1684) (eqAt k 72 1684)

private theorem l3719 (k : Nat) : ((v k 432 1686) = 1) → ((v k 432 1685) = 1) → False := m23x10 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l3726 (k : Nat) : ((v k 432 1686) = 2) → ((v k 432 1685) ≠ 0) → ((v k 216 843) ≠ 0) → ((v k 144 562) ≠ 0) → False := m23y20 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l3731 (k : Nat) : ((v k 432 1686) = 3) → ((v k 432 1685) ≠ 0) → ((v k 216 843) ≠ 0) → ((v k 144 562) ≠ 0) → False := m23y30 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l3734 (k : Nat) : ((v k 432 1687) = 0) → ((v k 432 1686) = 0) → False := monex00 (v k 432 1686) (eqAt k 72 1686)

private theorem l3739 (k : Nat) : ((v k 432 1687) = 2) → ((v k 432 1686) ≠ 1) → False := money21 (v k 432 1686) (eqAt k 72 1686)

private theorem l3742 (k : Nat) : ((v k 432 1687) = 3) → ((v k 432 1686) ≠ 1) → False := money31 (v k 432 1686) (eqAt k 72 1686)

private theorem l3745 (k : Nat) : ((v k 432 1688) = 0) → ((v k 216 844) = 0) → False := m2x01 (v k 432 1687) (v k 216 844) (eqAt k 72 1687)

private theorem l3746 (k : Nat) : ((v k 432 1688) = 1) → ((v k 432 1687) = 1) → False := m2x10 (v k 432 1687) (v k 216 844) (eqAt k 72 1687)

private theorem l3757 (k : Nat) : ((v k 432 1688) = 3) → ((v k 432 1687) ≠ 2) → ((v k 216 844) ≠ 2) → False := m2y32 (v k 432 1687) (v k 216 844) (eqAt k 72 1687)

private theorem l3759 (k : Nat) : ((v k 432 1695) = 0) → ((v k 144 565) = 0) → False := m3x01 (v k 432 1694) (v k 144 565) (eqAt k 72 1694)

private theorem l3776 (k : Nat) : ((v k 432 1696) = 1) → ((v k 432 1695) ≠ 0) → ((v k 216 848) ≠ 0) → False := m2y10 (v k 432 1695) (v k 216 848) (eqAt k 72 1695)

private theorem l3779 (k : Nat) : ((v k 432 1696) = 2) → ((v k 432 1695) ≠ 0) → ((v k 216 848) ≠ 0) → False := m2y20 (v k 432 1695) (v k 216 848) (eqAt k 72 1695)

private theorem l3783 (k : Nat) : ((v k 432 1696) = 3) → ((v k 432 1695) ≠ 0) → ((v k 216 848) ≠ 0) → False := m2y30 (v k 432 1695) (v k 216 848) (eqAt k 72 1695)

private theorem l3786 (k : Nat) : ((v k 432 1697) = 0) → ((v k 432 1696) = 0) → False := monex00 (v k 432 1696) (eqAt k 72 1696)

private theorem l3791 (k : Nat) : ((v k 432 1697) = 2) → ((v k 432 1696) ≠ 1) → False := money21 (v k 432 1696) (eqAt k 72 1696)

private theorem l3794 (k : Nat) : ((v k 432 1697) = 3) → ((v k 432 1696) ≠ 1) → False := money31 (v k 432 1696) (eqAt k 72 1696)

private theorem l3797 (k : Nat) : ((v k 432 1698) = 0) → ((v k 216 849) = 0) → False := m23x01 (v k 432 1697) (v k 216 849) (v k 144 566) (eqAt k 72 1697)

private theorem l3799 (k : Nat) : ((v k 432 1698) = 1) → ((v k 432 1697) = 1) → False := m23x10 (v k 432 1697) (v k 216 849) (v k 144 566) (eqAt k 72 1697)

private theorem l3802 (k : Nat) : ((v k 432 1698) = 1) → ((v k 432 1697) ≠ 0) → ((v k 216 849) ≠ 0) → ((v k 144 566) ≠ 0) → False := m23y10 (v k 432 1697) (v k 216 849) (v k 144 566) (eqAt k 72 1697)

private theorem l3806 (k : Nat) : ((v k 432 1698) = 2) → ((v k 432 1697) ≠ 0) → ((v k 216 849) ≠ 0) → ((v k 144 566) ≠ 0) → False := m23y20 (v k 432 1697) (v k 216 849) (v k 144 566) (eqAt k 72 1697)

private theorem l3811 (k : Nat) : ((v k 432 1698) = 3) → ((v k 432 1697) ≠ 0) → ((v k 216 849) ≠ 0) → ((v k 144 566) ≠ 0) → False := m23y30 (v k 432 1697) (v k 216 849) (v k 144 566) (eqAt k 72 1697)

private theorem l3814 (k : Nat) : ((v k 432 1699) = 0) → ((v k 432 1698) = 0) → False := monex00 (v k 432 1698) (eqAt k 72 1698)

private theorem l3816 (k : Nat) : ((v k 432 1699) = 1) → ((v k 432 1698) ≠ 0) → False := money10 (v k 432 1698) (eqAt k 72 1698)

private theorem l3818 (k : Nat) : ((v k 432 1699) = 2) → ((v k 432 1698) ≠ 0) → False := money20 (v k 432 1698) (eqAt k 72 1698)

private theorem l3819 (k : Nat) : ((v k 432 1699) = 2) → ((v k 432 1698) ≠ 1) → False := money21 (v k 432 1698) (eqAt k 72 1698)

private theorem l3821 (k : Nat) : ((v k 432 1699) = 3) → ((v k 432 1698) ≠ 0) → False := money30 (v k 432 1698) (eqAt k 72 1698)

private theorem l3822 (k : Nat) : ((v k 432 1699) = 3) → ((v k 432 1698) ≠ 1) → False := money31 (v k 432 1698) (eqAt k 72 1698)

private theorem l3824 (k : Nat) : ((v k 432 1700) = 0) → ((v k 432 1699) = 0) → False := m2x00 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3825 (k : Nat) : ((v k 432 1700) = 0) → ((v k 216 850) = 0) → False := m2x01 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3826 (k : Nat) : ((v k 432 1700) = 1) → ((v k 432 1699) = 1) → False := m2x10 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3827 (k : Nat) : ((v k 432 1700) = 1) → ((v k 216 850) = 1) → False := m2x11 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3837 (k : Nat) : ((v k 432 1700) = 3) → ((v k 432 1699) ≠ 2) → ((v k 216 850) ≠ 2) → False := m2y32 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3841 (k : Nat) : ((v k 432 1708) = 1) → ((v k 216 854) = 1) → False := m2x11 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3845 (k : Nat) : ((v k 432 1708) = 2) → ((v k 432 1707) ≠ 0) → ((v k 216 854) ≠ 0) → False := m2y20 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3849 (k : Nat) : ((v k 432 1708) = 3) → ((v k 432 1707) ≠ 0) → ((v k 216 854) ≠ 0) → False := m2y30 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3850 (k : Nat) : ((v k 432 1708) = 3) → ((v k 432 1707) ≠ 1) → ((v k 216 854) ≠ 1) → False := m2y31 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3851 (k : Nat) : ((v k 432 1708) = 3) → ((v k 432 1707) ≠ 2) → ((v k 216 854) ≠ 2) → False := m2y32 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3852 (k : Nat) : ((v k 432 1709) = 0) → ((v k 432 1708) = 0) → False := monex00 (v k 432 1708) (eqAt k 72 1708)

private theorem l3856 (k : Nat) : ((v k 432 1709) = 2) → ((v k 432 1708) ≠ 0) → False := money20 (v k 432 1708) (eqAt k 72 1708)

private theorem l3857 (k : Nat) : ((v k 432 1709) = 2) → ((v k 432 1708) ≠ 1) → False := money21 (v k 432 1708) (eqAt k 72 1708)

private theorem l3859 (k : Nat) : ((v k 432 1709) = 3) → ((v k 432 1708) ≠ 0) → False := money30 (v k 432 1708) (eqAt k 72 1708)

private theorem l3860 (k : Nat) : ((v k 432 1709) = 3) → ((v k 432 1708) ≠ 1) → False := money31 (v k 432 1708) (eqAt k 72 1708)

private theorem l3863 (k : Nat) : ((v k 432 1710) = 0) → ((v k 216 855) = 0) → False := m23x01 (v k 432 1709) (v k 216 855) (v k 144 570) (eqAt k 72 1709)

private theorem l3865 (k : Nat) : ((v k 432 1710) = 1) → ((v k 432 1709) = 1) → False := m23x10 (v k 432 1709) (v k 216 855) (v k 144 570) (eqAt k 72 1709)

private theorem l3879 (k : Nat) : ((v k 432 1710) = 3) → ((v k 432 1709) ≠ 2) → ((v k 216 855) ≠ 2) → ((v k 144 570) ≠ 2) → False := m23y32 (v k 432 1709) (v k 216 855) (v k 144 570) (eqAt k 72 1709)

private theorem l3881 (k : Nat) : ((v k 648 2502) = 0) → ((v k 324 1251) = 0) → False := m23x01 (v k 648 2501) (v k 324 1251) (v k 216 834) (eqAt k 108 2501)

private theorem l3900 (k : Nat) : ((v k 648 2503) = 1) → ((v k 648 2502) ≠ 0) → False := money10 (v k 648 2502) (eqAt k 108 2502)

private theorem l3902 (k : Nat) : ((v k 648 2503) = 2) → ((v k 648 2502) ≠ 0) → False := money20 (v k 648 2502) (eqAt k 108 2502)

private theorem l3905 (k : Nat) : ((v k 648 2503) = 3) → ((v k 648 2502) ≠ 0) → False := money30 (v k 648 2502) (eqAt k 108 2502)

private theorem l3907 (k : Nat) : ((v k 648 2503) = 3) → ((v k 648 2502) ≠ 2) → False := money32 (v k 648 2502) (eqAt k 108 2502)

private theorem l3908 (k : Nat) : ((v k 648 2504) = 0) → ((v k 648 2503) = 0) → False := m2x00 (v k 648 2503) (v k 324 1252) (eqAt k 108 2503)

private theorem l3926 (k : Nat) : ((v k 648 2505) = 1) → ((v k 648 2504) ≠ 0) → ((v k 216 835) ≠ 0) → False := m3y10 (v k 648 2504) (v k 216 835) (eqAt k 108 2504)

private theorem l3929 (k : Nat) : ((v k 648 2505) = 2) → ((v k 648 2504) ≠ 0) → ((v k 216 835) ≠ 0) → False := m3y20 (v k 648 2504) (v k 216 835) (eqAt k 108 2504)

private theorem l3933 (k : Nat) : ((v k 648 2505) = 3) → ((v k 648 2504) ≠ 0) → ((v k 216 835) ≠ 0) → False := m3y30 (v k 648 2504) (v k 216 835) (eqAt k 108 2504)

private theorem l3937 (k : Nat) : ((v k 648 2508) = 0) → ((v k 324 1254) = 0) → False := m23x01 (v k 648 2507) (v k 324 1254) (v k 216 836) (eqAt k 108 2507)

private theorem l3941 (k : Nat) : ((v k 648 2508) = 1) → ((v k 216 836) = 1) → False := m23x12 (v k 648 2507) (v k 324 1254) (v k 216 836) (eqAt k 108 2507)

private theorem l3956 (k : Nat) : ((v k 648 2509) = 1) → ((v k 648 2508) ≠ 0) → False := money10 (v k 648 2508) (eqAt k 108 2508)

private theorem l3959 (k : Nat) : ((v k 648 2509) = 2) → ((v k 648 2508) ≠ 1) → False := money21 (v k 648 2508) (eqAt k 108 2508)

private theorem l3962 (k : Nat) : ((v k 648 2509) = 3) → ((v k 648 2508) ≠ 1) → False := money31 (v k 648 2508) (eqAt k 108 2508)

private theorem l3964 (k : Nat) : ((v k 648 2510) = 0) → ((v k 648 2509) = 0) → False := m2x00 (v k 648 2509) (v k 324 1255) (eqAt k 108 2509)

private theorem l3965 (k : Nat) : ((v k 648 2510) = 0) → ((v k 324 1255) = 0) → False := m2x01 (v k 648 2509) (v k 324 1255) (eqAt k 108 2509)

private theorem l3982 (k : Nat) : ((v k 648 2511) = 1) → ((v k 648 2510) ≠ 0) → ((v k 216 837) ≠ 0) → False := m3y10 (v k 648 2510) (v k 216 837) (eqAt k 108 2510)

private theorem l3985 (k : Nat) : ((v k 648 2511) = 2) → ((v k 648 2510) ≠ 0) → ((v k 216 837) ≠ 0) → False := m3y20 (v k 648 2510) (v k 216 837) (eqAt k 108 2510)

private theorem l3989 (k : Nat) : ((v k 648 2511) = 3) → ((v k 648 2510) ≠ 0) → ((v k 216 837) ≠ 0) → False := m3y30 (v k 648 2510) (v k 216 837) (eqAt k 108 2510)

private theorem l3992 (k : Nat) : ((v k 648 2512) = 0) → ((v k 648 2511) = 0) → False := m2x00 (v k 648 2511) (v k 324 1256) (eqAt k 108 2511)

private theorem l4008 (k : Nat) : ((v k 648 2513) = 1) → ((v k 648 2512) ≠ 0) → False := money10 (v k 648 2512) (eqAt k 108 2512)

private theorem l4010 (k : Nat) : ((v k 648 2513) = 2) → ((v k 648 2512) ≠ 0) → False := money20 (v k 648 2512) (eqAt k 108 2512)

private theorem l4013 (k : Nat) : ((v k 648 2513) = 3) → ((v k 648 2512) ≠ 0) → False := money30 (v k 648 2512) (eqAt k 108 2512)

private theorem l4018 (k : Nat) : ((v k 648 2514) = 0) → ((v k 216 838) = 0) → False := m23x02 (v k 648 2513) (v k 324 1257) (v k 216 838) (eqAt k 108 2513)

private theorem l4027 (k : Nat) : ((v k 648 2514) = 2) → ((v k 648 2513) ≠ 1) → ((v k 324 1257) ≠ 1) → ((v k 216 838) ≠ 1) → False := m23y21 (v k 648 2513) (v k 324 1257) (v k 216 838) (eqAt k 108 2513)

private theorem l4032 (k : Nat) : ((v k 648 2514) = 3) → ((v k 648 2513) ≠ 1) → ((v k 324 1257) ≠ 1) → ((v k 216 838) ≠ 1) → False := m23y31 (v k 648 2513) (v k 324 1257) (v k 216 838) (eqAt k 108 2513)

private theorem l4036 (k : Nat) : ((v k 648 2520) = 0) → ((v k 216 840) = 0) → False := m23x02 (v k 648 2519) (v k 324 1260) (v k 216 840) (eqAt k 108 2519)

private theorem l4054 (k : Nat) : ((v k 648 2521) = 1) → ((v k 648 2520) ≠ 0) → False := money10 (v k 648 2520) (eqAt k 108 2520)

private theorem l4056 (k : Nat) : ((v k 648 2521) = 2) → ((v k 648 2520) ≠ 0) → False := money20 (v k 648 2520) (eqAt k 108 2520)

private theorem l4059 (k : Nat) : ((v k 648 2521) = 3) → ((v k 648 2520) ≠ 0) → False := money30 (v k 648 2520) (eqAt k 108 2520)

private theorem l4062 (k : Nat) : ((v k 648 2522) = 0) → ((v k 648 2521) = 0) → False := m2x00 (v k 648 2521) (v k 324 1261) (eqAt k 108 2521)

private theorem l4077 (k : Nat) : ((v k 648 2523) = 0) → ((v k 216 841) = 0) → False := m3x01 (v k 648 2522) (v k 216 841) (eqAt k 108 2522)

private theorem l4079 (k : Nat) : ((v k 648 2523) = 1) → ((v k 216 841) = 1) → False := m3x11 (v k 648 2522) (v k 216 841) (eqAt k 108 2522)

private theorem l4083 (k : Nat) : ((v k 648 2523) = 2) → ((v k 648 2522) ≠ 0) → ((v k 216 841) ≠ 0) → False := m3y20 (v k 648 2522) (v k 216 841) (eqAt k 108 2522)

private theorem l4087 (k : Nat) : ((v k 648 2523) = 3) → ((v k 648 2522) ≠ 0) → ((v k 216 841) ≠ 0) → False := m3y30 (v k 648 2522) (v k 216 841) (eqAt k 108 2522)

private theorem l4094 (k : Nat) : ((v k 648 2524) = 1) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y10 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l4097 (k : Nat) : ((v k 648 2524) = 2) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y20 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l4101 (k : Nat) : ((v k 648 2524) = 3) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y30 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l4104 (k : Nat) : ((v k 648 2525) = 0) → ((v k 648 2524) = 0) → False := monex00 (v k 648 2524) (eqAt k 108 2524)

private theorem l4109 (k : Nat) : ((v k 648 2525) = 2) → ((v k 648 2524) ≠ 1) → False := money21 (v k 648 2524) (eqAt k 108 2524)

private theorem l4112 (k : Nat) : ((v k 648 2525) = 3) → ((v k 648 2524) ≠ 1) → False := money31 (v k 648 2524) (eqAt k 108 2524)

private theorem l4117 (k : Nat) : ((v k 648 2526) = 1) → ((v k 648 2525) = 1) → False := m23x10 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l4119 (k : Nat) : ((v k 648 2526) = 1) → ((v k 216 842) = 1) → False := m23x12 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l4124 (k : Nat) : ((v k 648 2526) = 2) → ((v k 648 2525) ≠ 0) → ((v k 324 1263) ≠ 0) → ((v k 216 842) ≠ 0) → False := m23y20 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l4129 (k : Nat) : ((v k 648 2526) = 3) → ((v k 648 2525) ≠ 0) → ((v k 324 1263) ≠ 0) → ((v k 216 842) ≠ 0) → False := m23y30 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l4132 (k : Nat) : ((v k 648 2527) = 0) → ((v k 648 2526) = 0) → False := monex00 (v k 648 2526) (eqAt k 108 2526)

private theorem l4137 (k : Nat) : ((v k 648 2527) = 2) → ((v k 648 2526) ≠ 1) → False := money21 (v k 648 2526) (eqAt k 108 2526)

private theorem l4140 (k : Nat) : ((v k 648 2527) = 3) → ((v k 648 2526) ≠ 1) → False := money31 (v k 648 2526) (eqAt k 108 2526)

private theorem l4143 (k : Nat) : ((v k 648 2528) = 0) → ((v k 324 1264) = 0) → False := m2x01 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l4144 (k : Nat) : ((v k 648 2528) = 1) → ((v k 648 2527) = 1) → False := m2x10 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l4160 (k : Nat) : ((v k 648 2529) = 1) → ((v k 648 2528) ≠ 0) → ((v k 216 843) ≠ 0) → False := m3y10 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l4162 (k : Nat) : ((v k 648 2529) = 2) → ((v k 216 843) = 2) → False := m3x21 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l4164 (k : Nat) : ((v k 648 2529) = 2) → ((v k 648 2528) ≠ 1) → ((v k 216 843) ≠ 1) → False := m3y21 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l4168 (k : Nat) : ((v k 648 2529) = 3) → ((v k 648 2528) ≠ 1) → ((v k 216 843) ≠ 1) → False := m3y31 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l4170 (k : Nat) : ((v k 648 2530) = 0) → ((v k 648 2529) = 0) → False := m2x00 (v k 648 2529) (v k 324 1265) (eqAt k 108 2529)

private theorem l4171 (k : Nat) : ((v k 648 2530) = 0) → ((v k 324 1265) = 0) → False := m2x01 (v k 648 2529) (v k 324 1265) (eqAt k 108 2529)

private theorem l4173 (k : Nat) : ((v k 648 2530) = 1) → ((v k 324 1265) = 1) → False := m2x11 (v k 648 2529) (v k 324 1265) (eqAt k 108 2529)

private theorem l4186 (k : Nat) : ((v k 648 2531) = 1) → ((v k 648 2530) ≠ 0) → False := money10 (v k 648 2530) (eqAt k 108 2530)

private theorem l4188 (k : Nat) : ((v k 648 2531) = 2) → ((v k 648 2530) ≠ 0) → False := money20 (v k 648 2530) (eqAt k 108 2530)

private theorem l4189 (k : Nat) : ((v k 648 2531) = 2) → ((v k 648 2530) ≠ 1) → False := money21 (v k 648 2530) (eqAt k 108 2530)

private theorem l4191 (k : Nat) : ((v k 648 2531) = 3) → ((v k 648 2530) ≠ 0) → False := money30 (v k 648 2530) (eqAt k 108 2530)

private theorem l4192 (k : Nat) : ((v k 648 2531) = 3) → ((v k 648 2530) ≠ 1) → False := money31 (v k 648 2530) (eqAt k 108 2530)

private theorem l4196 (k : Nat) : ((v k 648 2532) = 0) → ((v k 216 844) = 0) → False := m23x02 (v k 648 2531) (v k 324 1266) (v k 216 844) (eqAt k 108 2531)

private theorem l4205 (k : Nat) : ((v k 648 2532) = 2) → ((v k 648 2531) ≠ 1) → ((v k 324 1266) ≠ 1) → ((v k 216 844) ≠ 1) → False := m23y21 (v k 648 2531) (v k 324 1266) (v k 216 844) (eqAt k 108 2531)

private theorem l4210 (k : Nat) : ((v k 648 2532) = 3) → ((v k 648 2531) ≠ 1) → ((v k 324 1266) ≠ 1) → ((v k 216 844) ≠ 1) → False := m23y31 (v k 648 2531) (v k 324 1266) (v k 216 844) (eqAt k 108 2531)

private theorem l4211 (k : Nat) : ((v k 648 2532) = 3) → ((v k 648 2531) ≠ 2) → ((v k 324 1266) ≠ 2) → ((v k 216 844) ≠ 2) → False := m23y32 (v k 648 2531) (v k 324 1266) (v k 216 844) (eqAt k 108 2531)

private theorem l4213 (k : Nat) : ((v k 648 2546) = 0) → ((v k 324 1273) = 0) → False := m2x01 (v k 648 2545) (v k 324 1273) (eqAt k 108 2545)

private theorem l4227 (k : Nat) : ((v k 648 2547) = 0) → ((v k 216 849) = 0) → False := m3x01 (v k 648 2546) (v k 216 849) (eqAt k 108 2546)

private theorem l4230 (k : Nat) : ((v k 648 2547) = 1) → ((v k 648 2546) ≠ 0) → ((v k 216 849) ≠ 0) → False := m3y10 (v k 648 2546) (v k 216 849) (eqAt k 108 2546)

private theorem l4233 (k : Nat) : ((v k 648 2547) = 2) → ((v k 648 2546) ≠ 0) → ((v k 216 849) ≠ 0) → False := m3y20 (v k 648 2546) (v k 216 849) (eqAt k 108 2546)

private theorem l4237 (k : Nat) : ((v k 648 2547) = 3) → ((v k 648 2546) ≠ 0) → ((v k 216 849) ≠ 0) → False := m3y30 (v k 648 2546) (v k 216 849) (eqAt k 108 2546)

private theorem l4240 (k : Nat) : ((v k 648 2548) = 0) → ((v k 648 2547) = 0) → False := m2x00 (v k 648 2547) (v k 324 1274) (eqAt k 108 2547)

private theorem l4244 (k : Nat) : ((v k 648 2548) = 1) → ((v k 648 2547) ≠ 0) → ((v k 324 1274) ≠ 0) → False := m2y10 (v k 648 2547) (v k 324 1274) (eqAt k 108 2547)

private theorem l4247 (k : Nat) : ((v k 648 2548) = 2) → ((v k 648 2547) ≠ 0) → ((v k 324 1274) ≠ 0) → False := m2y20 (v k 648 2547) (v k 324 1274) (eqAt k 108 2547)

private theorem l4251 (k : Nat) : ((v k 648 2548) = 3) → ((v k 648 2547) ≠ 0) → ((v k 324 1274) ≠ 0) → False := m2y30 (v k 648 2547) (v k 324 1274) (eqAt k 108 2547)

private theorem l4254 (k : Nat) : ((v k 648 2549) = 0) → ((v k 648 2548) = 0) → False := monex00 (v k 648 2548) (eqAt k 108 2548)

private theorem l4256 (k : Nat) : ((v k 648 2549) = 1) → ((v k 648 2548) ≠ 0) → False := money10 (v k 648 2548) (eqAt k 108 2548)

private theorem l4258 (k : Nat) : ((v k 648 2549) = 2) → ((v k 648 2548) ≠ 0) → False := money20 (v k 648 2548) (eqAt k 108 2548)

private theorem l4261 (k : Nat) : ((v k 648 2549) = 3) → ((v k 648 2548) ≠ 0) → False := money30 (v k 648 2548) (eqAt k 108 2548)

private theorem l4264 (k : Nat) : ((v k 648 2550) = 0) → ((v k 648 2549) = 0) → False := m23x00 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l4270 (k : Nat) : ((v k 648 2550) = 1) → ((v k 648 2549) ≠ 0) → ((v k 324 1275) ≠ 0) → ((v k 216 850) ≠ 0) → False := m23y10 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l4274 (k : Nat) : ((v k 648 2550) = 2) → ((v k 648 2549) ≠ 0) → ((v k 324 1275) ≠ 0) → ((v k 216 850) ≠ 0) → False := m23y20 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l4275 (k : Nat) : ((v k 648 2550) = 2) → ((v k 648 2549) ≠ 1) → ((v k 324 1275) ≠ 1) → ((v k 216 850) ≠ 1) → False := m23y21 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l4279 (k : Nat) : ((v k 648 2550) = 3) → ((v k 648 2549) ≠ 0) → ((v k 324 1275) ≠ 0) → ((v k 216 850) ≠ 0) → False := m23y30 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l4280 (k : Nat) : ((v k 648 2550) = 3) → ((v k 648 2549) ≠ 1) → ((v k 324 1275) ≠ 1) → ((v k 216 850) ≠ 1) → False := m23y31 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l4283 (k : Nat) : ((v k 648 2559) = 0) → ((v k 216 853) = 0) → False := m3x01 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l4300 (k : Nat) : ((v k 648 2560) = 1) → ((v k 648 2559) ≠ 0) → ((v k 324 1280) ≠ 0) → False := m2y10 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l4303 (k : Nat) : ((v k 648 2560) = 2) → ((v k 648 2559) ≠ 0) → ((v k 324 1280) ≠ 0) → False := m2y20 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l4307 (k : Nat) : ((v k 648 2560) = 3) → ((v k 648 2559) ≠ 0) → ((v k 324 1280) ≠ 0) → False := m2y30 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l4310 (k : Nat) : ((v k 648 2561) = 0) → ((v k 648 2560) = 0) → False := monex00 (v k 648 2560) (eqAt k 108 2560)

private theorem l4320 (k : Nat) : ((v k 648 2562) = 0) → ((v k 648 2561) = 0) → False := m23x00 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l4322 (k : Nat) : ((v k 648 2562) = 0) → ((v k 216 854) = 0) → False := m23x02 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l4325 (k : Nat) : ((v k 648 2562) = 1) → ((v k 216 854) = 1) → False := m23x12 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l4330 (k : Nat) : ((v k 648 2562) = 2) → ((v k 648 2561) ≠ 0) → ((v k 324 1281) ≠ 0) → ((v k 216 854) ≠ 0) → False := m23y20 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l4335 (k : Nat) : ((v k 648 2562) = 3) → ((v k 648 2561) ≠ 0) → ((v k 324 1281) ≠ 0) → ((v k 216 854) ≠ 0) → False := m23y30 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l4338 (k : Nat) : ((v k 648 2563) = 0) → ((v k 648 2562) = 0) → False := monex00 (v k 648 2562) (eqAt k 108 2562)

private theorem l4343 (k : Nat) : ((v k 648 2563) = 2) → ((v k 648 2562) ≠ 1) → False := money21 (v k 648 2562) (eqAt k 108 2562)

private theorem l4346 (k : Nat) : ((v k 648 2563) = 3) → ((v k 648 2562) ≠ 1) → False := money31 (v k 648 2562) (eqAt k 108 2562)

private theorem l4350 (k : Nat) : ((v k 648 2564) = 1) → ((v k 648 2563) = 1) → False := m2x10 (v k 648 2563) (v k 324 1282) (eqAt k 108 2563)

private theorem l4363 (k : Nat) : ((v k 648 2565) = 0) → ((v k 216 855) = 0) → False := m3x01 (v k 648 2564) (v k 216 855) (eqAt k 108 2564)

private theorem l4370 (k : Nat) : ((v k 648 2565) = 2) → ((v k 648 2564) ≠ 1) → ((v k 216 855) ≠ 1) → False := m3y21 (v k 648 2564) (v k 216 855) (eqAt k 108 2564)

private theorem l4374 (k : Nat) : ((v k 648 2565) = 3) → ((v k 648 2564) ≠ 1) → ((v k 216 855) ≠ 1) → False := m3y31 (v k 648 2564) (v k 216 855) (eqAt k 108 2564)

private theorem l4377 (k : Nat) : ((v k 1296 5007) = 0) → ((v k 432 1669) = 0) → False := m3x01 (v k 1296 5006) (v k 432 1669) (eqAt k 216 5006)

private theorem l4394 (k : Nat) : ((v k 1296 5008) = 1) → ((v k 1296 5007) ≠ 0) → ((v k 648 2504) ≠ 0) → False := m2y10 (v k 1296 5007) (v k 648 2504) (eqAt k 216 5007)

private theorem l4397 (k : Nat) : ((v k 1296 5008) = 2) → ((v k 1296 5007) ≠ 0) → ((v k 648 2504) ≠ 0) → False := m2y20 (v k 1296 5007) (v k 648 2504) (eqAt k 216 5007)

private theorem l4401 (k : Nat) : ((v k 1296 5008) = 3) → ((v k 1296 5007) ≠ 0) → ((v k 648 2504) ≠ 0) → False := m2y30 (v k 1296 5007) (v k 648 2504) (eqAt k 216 5007)

private theorem l4404 (k : Nat) : ((v k 1296 5009) = 0) → ((v k 1296 5008) = 0) → False := monex00 (v k 1296 5008) (eqAt k 216 5008)

private theorem l4409 (k : Nat) : ((v k 1296 5009) = 2) → ((v k 1296 5008) ≠ 1) → False := money21 (v k 1296 5008) (eqAt k 216 5008)

private theorem l4411 (k : Nat) : ((v k 1296 5009) = 3) → ((v k 1296 5008) ≠ 0) → False := money30 (v k 1296 5008) (eqAt k 216 5008)

private theorem l4413 (k : Nat) : ((v k 1296 5009) = 3) → ((v k 1296 5008) ≠ 2) → False := money32 (v k 1296 5008) (eqAt k 216 5008)

private theorem l4415 (k : Nat) : ((v k 1296 5010) = 0) → ((v k 648 2505) = 0) → False := m23x01 (v k 1296 5009) (v k 648 2505) (v k 432 1670) (eqAt k 216 5009)

private theorem l4417 (k : Nat) : ((v k 1296 5010) = 1) → ((v k 1296 5009) = 1) → False := m23x10 (v k 1296 5009) (v k 648 2505) (v k 432 1670) (eqAt k 216 5009)

private theorem l4423 (k : Nat) : ((v k 1296 5010) = 2) → ((v k 432 1670) = 2) → False := m23x22 (v k 1296 5009) (v k 648 2505) (v k 432 1670) (eqAt k 216 5009)

private theorem l4433 (k : Nat) : ((v k 1296 5026) = 0) → ((v k 648 2513) = 0) → False := m2x01 (v k 1296 5025) (v k 648 2513) (eqAt k 216 5025)

private theorem l4448 (k : Nat) : ((v k 1296 5027) = 1) → ((v k 1296 5026) ≠ 0) → False := money10 (v k 1296 5026) (eqAt k 216 5026)

private theorem l4450 (k : Nat) : ((v k 1296 5027) = 2) → ((v k 1296 5026) ≠ 0) → False := money20 (v k 1296 5026) (eqAt k 216 5026)

private theorem l4453 (k : Nat) : ((v k 1296 5027) = 3) → ((v k 1296 5026) ≠ 0) → False := money30 (v k 1296 5026) (eqAt k 216 5026)

private theorem l4455 (k : Nat) : ((v k 1296 5027) = 3) → ((v k 1296 5026) ≠ 2) → False := money32 (v k 1296 5026) (eqAt k 216 5026)

private theorem l4456 (k : Nat) : ((v k 1296 5028) = 0) → ((v k 1296 5027) = 0) → False := m23x00 (v k 1296 5027) (v k 648 2514) (v k 432 1676) (eqAt k 216 5027)

private theorem l4460 (k : Nat) : ((v k 1296 5028) = 1) → ((v k 648 2514) = 1) → False := m23x11 (v k 1296 5027) (v k 648 2514) (v k 432 1676) (eqAt k 216 5027)

private theorem l4465 (k : Nat) : ((v k 1296 5028) = 2) → ((v k 432 1676) = 2) → False := m23x22 (v k 1296 5027) (v k 648 2514) (v k 432 1676) (eqAt k 216 5027)

private theorem l4475 (k : Nat) : ((v k 1296 5043) = 0) → ((v k 432 1681) = 0) → False := m3x01 (v k 1296 5042) (v k 432 1681) (eqAt k 216 5042)

private theorem l4492 (k : Nat) : ((v k 1296 5044) = 1) → ((v k 1296 5043) ≠ 0) → ((v k 648 2522) ≠ 0) → False := m2y10 (v k 1296 5043) (v k 648 2522) (eqAt k 216 5043)

private theorem l4495 (k : Nat) : ((v k 1296 5044) = 2) → ((v k 1296 5043) ≠ 0) → ((v k 648 2522) ≠ 0) → False := m2y20 (v k 1296 5043) (v k 648 2522) (eqAt k 216 5043)

private theorem l4499 (k : Nat) : ((v k 1296 5044) = 3) → ((v k 1296 5043) ≠ 0) → ((v k 648 2522) ≠ 0) → False := m2y30 (v k 1296 5043) (v k 648 2522) (eqAt k 216 5043)

private theorem l4500 (k : Nat) : ((v k 1296 5044) = 3) → ((v k 1296 5043) ≠ 1) → ((v k 648 2522) ≠ 1) → False := m2y31 (v k 1296 5043) (v k 648 2522) (eqAt k 216 5043)

private theorem l4501 (k : Nat) : ((v k 1296 5044) = 3) → ((v k 1296 5043) ≠ 2) → ((v k 648 2522) ≠ 2) → False := m2y32 (v k 1296 5043) (v k 648 2522) (eqAt k 216 5043)

private theorem l4502 (k : Nat) : ((v k 1296 5045) = 0) → ((v k 1296 5044) = 0) → False := monex00 (v k 1296 5044) (eqAt k 216 5044)

private theorem l4507 (k : Nat) : ((v k 1296 5045) = 2) → ((v k 1296 5044) ≠ 1) → False := money21 (v k 1296 5044) (eqAt k 216 5044)

private theorem l4510 (k : Nat) : ((v k 1296 5045) = 3) → ((v k 1296 5044) ≠ 1) → False := money31 (v k 1296 5044) (eqAt k 216 5044)

private theorem l4513 (k : Nat) : ((v k 1296 5046) = 0) → ((v k 648 2523) = 0) → False := m23x01 (v k 1296 5045) (v k 648 2523) (v k 432 1682) (eqAt k 216 5045)

private theorem l4515 (k : Nat) : ((v k 1296 5046) = 1) → ((v k 1296 5045) = 1) → False := m23x10 (v k 1296 5045) (v k 648 2523) (v k 432 1682) (eqAt k 216 5045)

private theorem l4521 (k : Nat) : ((v k 1296 5046) = 2) → ((v k 432 1682) = 2) → False := m23x22 (v k 1296 5045) (v k 648 2523) (v k 432 1682) (eqAt k 216 5045)

private theorem l4531 (k : Nat) : ((v k 1296 5049) = 0) → ((v k 432 1683) = 0) → False := m3x01 (v k 1296 5048) (v k 432 1683) (eqAt k 216 5048)

private theorem l4547 (k : Nat) : ((v k 1296 5050) = 1) → ((v k 648 2525) = 1) → False := m2x11 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l4551 (k : Nat) : ((v k 1296 5050) = 2) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y20 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l4555 (k : Nat) : ((v k 1296 5050) = 3) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y30 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l4558 (k : Nat) : ((v k 1296 5051) = 0) → ((v k 1296 5050) = 0) → False := monex00 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4563 (k : Nat) : ((v k 1296 5051) = 2) → ((v k 1296 5050) ≠ 1) → False := money21 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4565 (k : Nat) : ((v k 1296 5051) = 3) → ((v k 1296 5050) ≠ 0) → False := money30 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4567 (k : Nat) : ((v k 1296 5051) = 3) → ((v k 1296 5050) ≠ 2) → False := money32 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4569 (k : Nat) : ((v k 1296 5052) = 0) → ((v k 648 2526) = 0) → False := m23x01 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l4571 (k : Nat) : ((v k 1296 5052) = 1) → ((v k 1296 5051) = 1) → False := m23x10 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l4577 (k : Nat) : ((v k 1296 5052) = 2) → ((v k 432 1684) = 2) → False := m23x22 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l4587 (k : Nat) : ((v k 1296 5062) = 0) → ((v k 648 2531) = 0) → False := m2x01 (v k 1296 5061) (v k 648 2531) (eqAt k 216 5061)

private theorem l4602 (k : Nat) : ((v k 1296 5063) = 1) → ((v k 1296 5062) ≠ 0) → False := money10 (v k 1296 5062) (eqAt k 216 5062)

private theorem l4604 (k : Nat) : ((v k 1296 5063) = 2) → ((v k 1296 5062) ≠ 0) → False := money20 (v k 1296 5062) (eqAt k 216 5062)

private theorem l4607 (k : Nat) : ((v k 1296 5063) = 3) → ((v k 1296 5062) ≠ 0) → False := money30 (v k 1296 5062) (eqAt k 216 5062)

private theorem l4609 (k : Nat) : ((v k 1296 5063) = 3) → ((v k 1296 5062) ≠ 2) → False := money32 (v k 1296 5062) (eqAt k 216 5062)

private theorem l4610 (k : Nat) : ((v k 1296 5064) = 0) → ((v k 1296 5063) = 0) → False := m23x00 (v k 1296 5063) (v k 648 2532) (v k 432 1688) (eqAt k 216 5063)

private theorem l4614 (k : Nat) : ((v k 1296 5064) = 1) → ((v k 648 2532) = 1) → False := m23x11 (v k 1296 5063) (v k 648 2532) (v k 432 1688) (eqAt k 216 5063)

private theorem l4619 (k : Nat) : ((v k 1296 5064) = 2) → ((v k 432 1688) = 2) → False := m23x22 (v k 1296 5063) (v k 648 2532) (v k 432 1688) (eqAt k 216 5063)

private theorem l4629 (k : Nat) : ((v k 1296 5097) = 0) → ((v k 432 1699) = 0) → False := m3x01 (v k 1296 5096) (v k 432 1699) (eqAt k 216 5096)

private theorem l4643 (k : Nat) : ((v k 1296 5098) = 0) → ((v k 648 2549) = 0) → False := m2x01 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4646 (k : Nat) : ((v k 1296 5098) = 1) → ((v k 1296 5097) ≠ 0) → ((v k 648 2549) ≠ 0) → False := m2y10 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4649 (k : Nat) : ((v k 1296 5098) = 2) → ((v k 1296 5097) ≠ 0) → ((v k 648 2549) ≠ 0) → False := m2y20 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4653 (k : Nat) : ((v k 1296 5098) = 3) → ((v k 1296 5097) ≠ 0) → ((v k 648 2549) ≠ 0) → False := m2y30 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4656 (k : Nat) : ((v k 1296 5099) = 0) → ((v k 1296 5098) = 0) → False := monex00 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4658 (k : Nat) : ((v k 1296 5099) = 1) → ((v k 1296 5098) ≠ 0) → False := money10 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4660 (k : Nat) : ((v k 1296 5099) = 2) → ((v k 1296 5098) ≠ 0) → False := money20 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4661 (k : Nat) : ((v k 1296 5099) = 2) → ((v k 1296 5098) ≠ 1) → False := money21 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4663 (k : Nat) : ((v k 1296 5099) = 3) → ((v k 1296 5098) ≠ 0) → False := money30 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4665 (k : Nat) : ((v k 1296 5099) = 3) → ((v k 1296 5098) ≠ 2) → False := money32 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4666 (k : Nat) : ((v k 1296 5100) = 0) → ((v k 1296 5099) = 0) → False := m23x00 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4667 (k : Nat) : ((v k 1296 5100) = 0) → ((v k 648 2550) = 0) → False := m23x01 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4669 (k : Nat) : ((v k 1296 5100) = 1) → ((v k 1296 5099) = 1) → False := m23x10 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4670 (k : Nat) : ((v k 1296 5100) = 1) → ((v k 648 2550) = 1) → False := m23x11 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4675 (k : Nat) : ((v k 1296 5100) = 2) → ((v k 432 1700) = 2) → False := m23x22 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4685 (k : Nat) : ((v k 1296 5121) = 0) → ((v k 432 1707) = 0) → False := m3x01 (v k 1296 5120) (v k 432 1707) (eqAt k 216 5120)

private theorem l4702 (k : Nat) : ((v k 1296 5122) = 1) → ((v k 1296 5121) ≠ 0) → ((v k 648 2561) ≠ 0) → False := m2y10 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4705 (k : Nat) : ((v k 1296 5122) = 2) → ((v k 1296 5121) ≠ 0) → ((v k 648 2561) ≠ 0) → False := m2y20 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4709 (k : Nat) : ((v k 1296 5122) = 3) → ((v k 1296 5121) ≠ 0) → ((v k 648 2561) ≠ 0) → False := m2y30 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4712 (k : Nat) : ((v k 1296 5123) = 0) → ((v k 1296 5122) = 0) → False := monex00 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4717 (k : Nat) : ((v k 1296 5123) = 2) → ((v k 1296 5122) ≠ 1) → False := money21 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4719 (k : Nat) : ((v k 1296 5123) = 3) → ((v k 1296 5122) ≠ 0) → False := money30 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4721 (k : Nat) : ((v k 1296 5123) = 3) → ((v k 1296 5122) ≠ 2) → False := money32 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4723 (k : Nat) : ((v k 1296 5124) = 0) → ((v k 648 2562) = 0) → False := m23x01 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4725 (k : Nat) : ((v k 1296 5124) = 1) → ((v k 1296 5123) = 1) → False := m23x10 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4731 (k : Nat) : ((v k 1296 5124) = 2) → ((v k 432 1708) = 2) → False := m23x22 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4742 (k : Nat) : ((v k 1296 5125) = 1) → ((v k 1296 5124) ≠ 0) → False := money10 (v k 1296 5124) (eqAt k 216 5124)

private theorem l4744 (k : Nat) : ((v k 1296 5125) = 2) → ((v k 1296 5124) ≠ 0) → False := money20 (v k 1296 5124) (eqAt k 216 5124)

private theorem l4747 (k : Nat) : ((v k 1296 5125) = 3) → ((v k 1296 5124) ≠ 0) → False := money30 (v k 1296 5124) (eqAt k 216 5124)

private theorem l4750 (k : Nat) : ((v k 1296 5126) = 0) → ((v k 1296 5125) = 0) → False := m2x00 (v k 1296 5125) (v k 648 2563) (eqAt k 216 5125)

private theorem l4767 (k : Nat) : ((v k 1296 5127) = 1) → ((v k 432 1709) = 1) → False := m3x11 (v k 1296 5126) (v k 432 1709) (eqAt k 216 5126)

private theorem l4771 (k : Nat) : ((v k 1296 5127) = 2) → ((v k 1296 5126) ≠ 0) → ((v k 432 1709) ≠ 0) → False := m3y20 (v k 1296 5126) (v k 432 1709) (eqAt k 216 5126)

private theorem l4775 (k : Nat) : ((v k 1296 5127) = 3) → ((v k 1296 5126) ≠ 0) → ((v k 432 1709) ≠ 0) → False := m3y30 (v k 1296 5126) (v k 432 1709) (eqAt k 216 5126)

private theorem l4778 (k : Nat) : ((v k 1296 5128) = 0) → ((v k 1296 5127) = 0) → False := m2x00 (v k 1296 5127) (v k 648 2564) (eqAt k 216 5127)

private theorem l4794 (k : Nat) : ((v k 1296 5129) = 1) → ((v k 1296 5128) ≠ 0) → False := money10 (v k 1296 5128) (eqAt k 216 5128)

private theorem l4796 (k : Nat) : ((v k 1296 5129) = 2) → ((v k 1296 5128) ≠ 0) → False := money20 (v k 1296 5128) (eqAt k 216 5128)

private theorem l4799 (k : Nat) : ((v k 1296 5129) = 3) → ((v k 1296 5128) ≠ 0) → False := money30 (v k 1296 5128) (eqAt k 216 5128)

private theorem l4801 (k : Nat) : ((v k 1296 5129) = 3) → ((v k 1296 5128) ≠ 2) → False := money32 (v k 1296 5128) (eqAt k 216 5128)

private theorem l4802 (k : Nat) : ((v k 1296 5130) = 0) → ((v k 1296 5129) = 0) → False := m23x00 (v k 1296 5129) (v k 648 2565) (v k 432 1710) (eqAt k 216 5129)

private theorem l4806 (k : Nat) : ((v k 1296 5130) = 1) → ((v k 648 2565) = 1) → False := m23x11 (v k 1296 5129) (v k 648 2565) (v k 432 1710) (eqAt k 216 5129)

private theorem l4811 (k : Nat) : ((v k 1296 5130) = 2) → ((v k 432 1710) = 2) → False := m23x22 (v k 1296 5129) (v k 648 2565) (v k 432 1710) (eqAt k 216 5129)

private theorem l4820 (k : Nat) (h : Excluded k) : ((v k 1296 5010) = 3) → False := h.1

private theorem l4821 (k : Nat) (h : Excluded k) : ((v k 1296 5028) = 3) → False := h.2.1

private theorem l4822 (k : Nat) (h : Excluded k) : ((v k 1296 5046) = 3) → False := h.2.2.1

private theorem l4823 (k : Nat) (h : Excluded k) : ((v k 1296 5052) = 3) → False := h.2.2.2.1

private theorem l4824 (k : Nat) (h : Excluded k) : ((v k 1296 5064) = 3) → False := h.2.2.2.2.1

private theorem l4825 (k : Nat) (h : Excluded k) : ((v k 1296 5100) = 3) → False := h.2.2.2.2.2.1

private theorem l4826 (k : Nat) (h : Excluded k) : ((v k 1296 5124) = 3) → False := h.2.2.2.2.2.2.1

private theorem l4827 (k : Nat) (h : Excluded k) : ((v k 1296 5130) = 3) → False := h.2.2.2.2.2.2.2

private theorem l4828 (k : Nat) : ((v k 1296 5129) = 3) → False := by
    intro a0
    have s4799 : (v k 1296 5128) = 0 := Classical.byContradiction (fun hw => l4799 k a0 hw)
    have s4801 : (v k 1296 5128) = 2 := Classical.byContradiction (fun hw => l4801 k a0 hw)
    exact l1893 k s4799 s4801

private theorem l4830 (k : Nat) : ((v k 432 1708) ≠ 0) → ((v k 432 1709) ≠ 1) → ((v k 432 1709) ≠ 0) → False := by
    intro a0 a1 a2
    have s3856 : (v k 432 1709) ≠ 2 := (fun hw => l3856 k hw a0)
    have s3859 : (v k 432 1709) ≠ 3 := (fun hw => l3859 k hw a0)
    exact l1338 k a2 a1 s3856 s3859

private theorem l4831 (k : Nat) : ((v k 432 1709) ≠ 1) → ((v k 432 1709) ≠ 0) → False := by
    intro a0 a1
    have s4830 : (v k 432 1708) = 0 := Classical.byContradiction (fun hw => l4830 k hw a0 a1)
    have s1332 : (v k 432 1708) ≠ 1 := (fun hw => l1332 k s4830 hw)
    have s3857 : (v k 432 1709) ≠ 2 := (fun hw => l3857 k hw s1332)
    have s3860 : (v k 432 1709) ≠ 3 := (fun hw => l3860 k hw s1332)
    exact l1338 k a1 a0 s3857 s3860

private theorem l4833 (k : Nat) : ((v k 1296 5123) = 3) → False := by
    intro a0
    have s4719 : (v k 1296 5122) = 0 := Classical.byContradiction (fun hw => l4719 k a0 hw)
    have s4721 : (v k 1296 5122) = 2 := Classical.byContradiction (fun hw => l4721 k a0 hw)
    exact l1851 k s4719 s4721

private theorem l4834 (k : Nat) : ((v k 432 1707) ≠ 0) → ((v k 216 854) ≠ 0) → ((v k 432 1708) ≠ 1) → ((v k 432 1708) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3845 : (v k 432 1708) ≠ 2 := (fun hw => l3845 k hw a0 a1)
    have s3849 : (v k 432 1708) ≠ 3 := (fun hw => l3849 k hw a0 a1)
    exact l1331 k a3 a2 s3845 s3849

private theorem l4835 (k : Nat) (h : Excluded k) : ((v k 648 2562) = 0) → ((v k 1296 5124) ≠ 0) → ((v k 432 1708) ≠ 1) → ((v k 432 1708) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4833 : (v k 1296 5123) ≠ 3 := (fun hw => l4833 k hw)
    have s4826 : (v k 1296 5124) ≠ 3 := (fun hw => l4826 k h hw)
    have s4320 : (v k 648 2561) ≠ 0 := (fun hw => l4320 k a0 hw)
    have s4322 : (v k 216 854) ≠ 0 := (fun hw => l4322 k a0 hw)
    have s4834 : (v k 432 1707) = 0 := Classical.byContradiction (fun hw => l4834 k hw s4322 a2 a3)
    have s1325 : (v k 432 1707) ≠ 1 := (fun hw => l1325 k s4834 hw)
    have s1326 : (v k 432 1707) ≠ 2 := (fun hw => l1326 k s4834 hw)
    have s4685 : (v k 1296 5121) ≠ 0 := (fun hw => l4685 k hw s4834)
    have s4702 : (v k 1296 5122) ≠ 1 := (fun hw => l4702 k hw s4685 s4320)
    have s4705 : (v k 1296 5122) ≠ 2 := (fun hw => l4705 k hw s4685 s4320)
    have s4709 : (v k 1296 5122) ≠ 3 := (fun hw => l4709 k hw s4685 s4320)
    have s4717 : (v k 1296 5123) ≠ 2 := (fun hw => l4717 k hw s4702)
    have s1849 : (v k 1296 5122) = 0 := Classical.byContradiction (fun hw => l1849 k hw s4702 s4705 s4709)
    have s4712 : (v k 1296 5123) ≠ 0 := (fun hw => l4712 k hw s1849)
    have s1856 : (v k 1296 5123) = 1 := Classical.byContradiction (fun hw => l1856 k s4712 hw s4717 s4833)
    have s4725 : (v k 1296 5124) ≠ 1 := (fun hw => l4725 k hw s1856)
    have s1863 : (v k 1296 5124) = 2 := Classical.byContradiction (fun hw => l1863 k a1 s4725 hw s4826)
    have s4731 : (v k 432 1708) ≠ 2 := (fun hw => l4731 k s1863 hw)
    have s1331 : (v k 432 1708) = 3 := Classical.byContradiction (fun hw => l1331 k a3 a2 s4731 hw)
    have s3850 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l3850 k s1331 s1325 hw)
    have s3851 : (v k 216 854) = 2 := Classical.byContradiction (fun hw => l3851 k s1331 s1326 hw)
    exact l929 k s3850 s3851

private theorem l4837 (k : Nat) : ((v k 1296 5099) = 3) → False := by
    intro a0
    have s4663 : (v k 1296 5098) = 0 := Classical.byContradiction (fun hw => l4663 k a0 hw)
    have s4665 : (v k 1296 5098) = 2 := Classical.byContradiction (fun hw => l4665 k a0 hw)
    exact l1816 k s4663 s4665

private theorem l4842 (k : Nat) : ((v k 1296 5063) = 3) → False := by
    intro a0
    have s4607 : (v k 1296 5062) = 0 := Classical.byContradiction (fun hw => l4607 k a0 hw)
    have s4609 : (v k 1296 5062) = 2 := Classical.byContradiction (fun hw => l4609 k a0 hw)
    exact l1781 k s4607 s4609

private theorem l4844 (k : Nat) : ((v k 1296 5051) = 3) → False := by
    intro a0
    have s4565 : (v k 1296 5050) = 0 := Classical.byContradiction (fun hw => l4565 k a0 hw)
    have s4567 : (v k 1296 5050) = 2 := Classical.byContradiction (fun hw => l4567 k a0 hw)
    exact l1753 k s4565 s4567

private theorem l4849 (k : Nat) : ((v k 324 1264) ≠ 0) → ((v k 324 1265) ≠ 0) → False := by
    intro a0 a1
    have s3352 : (v k 324 1265) ≠ 1 := (fun hw => l3352 k hw a0)
    have s3354 : (v k 324 1265) ≠ 2 := (fun hw => l3354 k hw a0)
    have s3357 : (v k 324 1265) ≠ 3 := (fun hw => l3357 k hw a0)
    exact l1037 k a1 s3352 s3354 s3357

private theorem l4850 (k : Nat) : ((v k 108 421) = 2) → False := by
    intro a0
    have s2514 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2514 k a0 hw)
    have s2515 : (v k 108 420) = 1 := Classical.byContradiction (fun hw => l2515 k a0 hw)
    exact l478 k s2514 s2515

private theorem l4852 (k : Nat) : ((v k 108 421) = 3) → False := by
    intro a0
    have s2517 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2517 k a0 hw)
    have s2519 : (v k 108 420) = 2 := Classical.byContradiction (fun hw => l2519 k a0 hw)
    exact l479 k s2517 s2519

private theorem l4854 (k : Nat) : ((v k 216 841) = 2) → False := by
    intro a0
    have s3044 : (v k 216 840) = 0 := Classical.byContradiction (fun hw => l3044 k a0 hw)
    have s3045 : (v k 216 840) = 1 := Classical.byContradiction (fun hw => l3045 k a0 hw)
    exact l828 k s3044 s3045

private theorem l4855 (k : Nat) : ((v k 216 840) = 0) → ((v k 216 841) ≠ 1) → False := by
    intro a0 a1
    have s4854 : (v k 216 841) ≠ 2 := (fun hw => l4854 k hw)
    have s828 : (v k 216 840) ≠ 1 := (fun hw => l828 k a0 hw)
    have s3040 : (v k 216 841) ≠ 0 := (fun hw => l3040 k hw a0)
    have s3048 : (v k 216 841) ≠ 3 := (fun hw => l3048 k hw s828)
    exact l834 k s3040 a1 s4854 s3048

private theorem l4856 (k : Nat) : ((v k 1296 5043) = 2) → ((v k 1296 5044) = 3) → False := by
    intro a0 a1
    have s1711 : (v k 1296 5043) ≠ 0 := (fun hw => l1711 k hw a0)
    have s1713 : (v k 1296 5043) ≠ 1 := (fun hw => l1713 k hw a0)
    have s4499 : (v k 648 2522) = 0 := Classical.byContradiction (fun hw => l4499 k a1 s1711 hw)
    have s4500 : (v k 648 2522) = 1 := Classical.byContradiction (fun hw => l4500 k a1 s1713 hw)
    exact l1465 k s4499 s4500

private theorem l4857 (k : Nat) : ((v k 1296 5043) ≠ 2) → ((v k 1296 5044) = 3) → False := by
    intro a0 a1
    have s4501 : (v k 648 2522) = 2 := Classical.byContradiction (fun hw => l4501 k a1 a0 hw)
    have s1466 : (v k 648 2522) ≠ 0 := (fun hw => l1466 k hw s4501)
    have s1468 : (v k 648 2522) ≠ 1 := (fun hw => l1468 k hw s4501)
    have s4499 : (v k 1296 5043) = 0 := Classical.byContradiction (fun hw => l4499 k a1 hw s1466)
    have s4500 : (v k 1296 5043) = 1 := Classical.byContradiction (fun hw => l4500 k a1 hw s1468)
    exact l1710 k s4499 s4500

private theorem l4858 (k : Nat) : ((v k 1296 5044) = 3) → False := by
    intro a0
    have s4856 : (v k 1296 5043) ≠ 2 := (fun hw => l4856 k hw a0)
    exact l4857 k s4856 a0

private theorem l4859 (k : Nat) : ((v k 1296 5027) = 3) → False := by
    intro a0
    have s4453 : (v k 1296 5026) = 0 := Classical.byContradiction (fun hw => l4453 k a0 hw)
    have s4455 : (v k 1296 5026) = 2 := Classical.byContradiction (fun hw => l4455 k a0 hw)
    exact l1683 k s4453 s4455

private theorem l4861 (k : Nat) : ((v k 1296 5009) = 3) → False := by
    intro a0
    have s4411 : (v k 1296 5008) = 0 := Classical.byContradiction (fun hw => l4411 k a0 hw)
    have s4413 : (v k 1296 5008) = 2 := Classical.byContradiction (fun hw => l4413 k a0 hw)
    exact l1655 k s4411 s4413

private theorem l4866 (k : Nat) : ((v k 324 1260) ≠ 0) → ((v k 324 1261) ≠ 0) → False := by
    intro a0 a1
    have s3300 : (v k 324 1261) ≠ 1 := (fun hw => l3300 k hw a0)
    have s3302 : (v k 324 1261) ≠ 2 := (fun hw => l3302 k hw a0)
    have s3305 : (v k 324 1261) ≠ 3 := (fun hw => l3305 k hw a0)
    exact l1009 k a1 s3300 s3302 s3305

private theorem l4867 (k : Nat) : ((v k 324 1262) = 0) → False := by
    intro a0
    have s3308 : (v k 324 1261) ≠ 0 := (fun hw => l3308 k a0 hw)
    have s3309 : (v k 162 631) ≠ 0 := (fun hw => l3309 k a0 hw)
    have s4866 : (v k 324 1260) = 0 := Classical.byContradiction (fun hw => l4866 k hw s3308)
    have s3281 : (v k 162 630) ≠ 0 := (fun hw => l3281 k s4866 hw)
    have s2868 : (v k 162 631) ≠ 1 := (fun hw => l2868 k hw s3281)
    have s2870 : (v k 162 631) ≠ 2 := (fun hw => l2870 k hw s3281)
    have s2873 : (v k 162 631) ≠ 3 := (fun hw => l2873 k hw s3281)
    exact l701 k s3309 s2868 s2870 s2873

private theorem l4869 (k : Nat) : ((v k 648 2503) = 3) → False := by
    intro a0
    have s3905 : (v k 648 2502) = 0 := Classical.byContradiction (fun hw => l3905 k a0 hw)
    have s3907 : (v k 648 2502) = 2 := Classical.byContradiction (fun hw => l3907 k a0 hw)
    exact l1361 k s3905 s3907

private theorem l4873 (k : Nat) : ((v k 144 565) = 0) → ((v k 432 1698) ≠ 0) → ((v k 216 848) ≠ 0) → ((v k 216 849) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2750 : (v k 144 566) ≠ 0 := (fun hw => l2750 k hw a0)
    have s3759 : (v k 432 1695) ≠ 0 := (fun hw => l3759 k hw a0)
    have s3776 : (v k 432 1696) ≠ 1 := (fun hw => l3776 k hw s3759 a2)
    have s3779 : (v k 432 1696) ≠ 2 := (fun hw => l3779 k hw s3759 a2)
    have s3783 : (v k 432 1696) ≠ 3 := (fun hw => l3783 k hw s3759 a2)
    have s1289 : (v k 432 1696) = 0 := Classical.byContradiction (fun hw => l1289 k hw s3776 s3779 s3783)
    have s3786 : (v k 432 1697) ≠ 0 := (fun hw => l3786 k hw s1289)
    have s3802 : (v k 432 1698) ≠ 1 := (fun hw => l3802 k hw s3786 a3 s2750)
    have s3806 : (v k 432 1698) ≠ 2 := (fun hw => l3806 k hw s3786 a3 s2750)
    have s3811 : (v k 432 1698) ≠ 3 := (fun hw => l3811 k hw s3786 a3 s2750)
    exact l1303 k a1 s3802 s3806 s3811

private theorem l4876 (k : Nat) : ((v k 144 565) = 2) → False := by
    intro a0
    have s2744 : (v k 144 564) = 0 := Classical.byContradiction (fun hw => l2744 k a0 hw)
    have s2745 : (v k 144 564) = 1 := Classical.byContradiction (fun hw => l2745 k a0 hw)
    exact l618 k s2744 s2745

private theorem l4877 (k : Nat) : ((v k 216 842) = 3) → False := by
    intro a0
    have s4854 : (v k 216 841) ≠ 2 := (fun hw => l4854 k hw)
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    exact l3063 k a0 s4854 s4850

private theorem l4878 (k : Nat) : ((v k 144 565) = 3) → False := by
    intro a0
    have s2747 : (v k 144 564) = 0 := Classical.byContradiction (fun hw => l2747 k a0 hw)
    have s2749 : (v k 144 564) = 2 := Classical.byContradiction (fun hw => l2749 k a0 hw)
    exact l619 k s2747 s2749

private theorem l4880 (k : Nat) : ((v k 144 562) ≠ 0) → ((v k 144 563) ≠ 0) → False := by
    intro a0 a1
    have s2714 : (v k 144 563) ≠ 1 := (fun hw => l2714 k hw a0)
    have s2716 : (v k 144 563) ≠ 2 := (fun hw => l2716 k hw a0)
    have s2719 : (v k 144 563) ≠ 3 := (fun hw => l2719 k hw a0)
    exact l610 k a1 s2714 s2716 s2719

private theorem l4882 (k : Nat) (h : Excluded k) : ((v k 216 842) = 1) → ((v k 1296 5052) ≠ 1) → ((v k 432 1684) ≠ 0) → ((v k 432 1683) ≠ 2) → ((v k 648 2526) ≠ 1) → ((v k 648 2525) ≠ 0) → ((v k 216 842) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4852 : (v k 108 421) ≠ 3 := (fun hw => l4852 k hw)
    have s4823 : (v k 1296 5052) ≠ 3 := (fun hw => l4823 k h hw)
    have s845 : (v k 216 842) ≠ 2 := (fun hw => l845 k a0 hw)
    have s3053 : (v k 108 421) ≠ 1 := (fun hw => l3053 k a0 hw)
    have s3695 : (v k 432 1684) ≠ 1 := (fun hw => l3695 k hw a0)
    have s3705 : (v k 432 1684) ≠ 3 := (fun hw => l3705 k hw a3 s845)
    have s484 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l484 k hw s3053 s4850 s4852)
    have s1240 : (v k 432 1684) = 2 := Classical.byContradiction (fun hw => l1240 k a2 s3695 hw s3705)
    have s3323 : (v k 324 1263) ≠ 0 := (fun hw => l3323 k hw s484)
    have s4577 : (v k 1296 5052) ≠ 2 := (fun hw => l4577 k hw s1240)
    have s4124 : (v k 648 2526) ≠ 2 := (fun hw => l4124 k hw a5 s3323 a6)
    have s4129 : (v k 648 2526) ≠ 3 := (fun hw => l4129 k hw a5 s3323 a6)
    have s1765 : (v k 1296 5052) = 0 := Classical.byContradiction (fun hw => l1765 k hw a1 s4577 s4823)
    have s1492 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l1492 k hw a4 s4124 s4129)
    exact l4569 k s1765 s1492

private theorem l4884 (k : Nat) : ((v k 432 1669) = 2) → False := by
    intro a0
    have s3536 : (v k 432 1668) = 0 := Classical.byContradiction (fun hw => l3536 k a0 hw)
    have s3537 : (v k 432 1668) = 1 := Classical.byContradiction (fun hw => l3537 k a0 hw)
    exact l1143 k s3536 s3537

private theorem l4885 (k : Nat) : ((v k 432 1669) = 3) → False := by
    intro a0
    have s3539 : (v k 432 1668) = 0 := Classical.byContradiction (fun hw => l3539 k a0 hw)
    have s3541 : (v k 432 1668) = 2 := Classical.byContradiction (fun hw => l3541 k a0 hw)
    exact l1144 k s3539 s3541

private theorem l4889 (k : Nat) : ((v k 324 1251) = 3) → ((v k 108 417) ≠ 0) → False := by
    intro a0 a1
    have s3253 : (v k 324 1250) = 0 := Classical.byContradiction (fun hw => l3253 k a0 hw a1)
    have s947 : (v k 324 1250) ≠ 1 := (fun hw => l947 k s3253 hw)
    have s948 : (v k 324 1250) ≠ 2 := (fun hw => l948 k s3253 hw)
    have s3254 : (v k 108 417) = 1 := Classical.byContradiction (fun hw => l3254 k a0 s947 hw)
    have s3255 : (v k 108 417) = 2 := Classical.byContradiction (fun hw => l3255 k a0 s948 hw)
    exact l460 k s3254 s3255

private theorem l4891 (k : Nat) : ((v k 216 847) = 3) → False := by
    intro a0
    have s3117 : (v k 216 846) = 0 := Classical.byContradiction (fun hw => l3117 k a0 hw)
    have s3119 : (v k 216 846) = 2 := Classical.byContradiction (fun hw => l3119 k a0 hw)
    exact l871 k s3117 s3119

private theorem l4892 (k : Nat) : ((v k 162 624) ≠ 0) → ((v k 162 625) ≠ 0) → False := by
    intro a0 a1
    have s2840 : (v k 162 625) ≠ 1 := (fun hw => l2840 k hw a0)
    have s2842 : (v k 162 625) ≠ 2 := (fun hw => l2842 k hw a0)
    have s2845 : (v k 162 625) ≠ 3 := (fun hw => l2845 k hw a0)
    exact l680 k a1 s2840 s2842 s2845

private theorem l4893 (k : Nat) (h : Excluded k) : ((v k 432 1683) ≠ 2) → ((v k 432 1683) ≠ 1) → ((v k 432 1683) ≠ 3) → ((v k 1296 5050) ≠ 1) → ((v k 648 2525) ≠ 0) → ((v k 216 842) = 1) → ((v k 216 842) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s4844 : (v k 1296 5051) ≠ 3 := (fun hw => l4844 k hw)
    have s4563 : (v k 1296 5051) ≠ 2 := (fun hw => l4563 k hw a3)
    have s4119 : (v k 648 2526) ≠ 1 := (fun hw => l4119 k hw a5)
    have s1233 : (v k 432 1683) = 0 := Classical.byContradiction (fun hw => l1233 k hw a1 a0 a2)
    have s3692 : (v k 432 1684) ≠ 0 := (fun hw => l3692 k hw s1233)
    have s4531 : (v k 1296 5049) ≠ 0 := (fun hw => l4531 k hw s1233)
    have s4882 : (v k 1296 5052) = 1 := Classical.byContradiction (fun hw => l4882 k h a5 hw s3692 a0 s4119 a4 a6)
    have s4551 : (v k 1296 5050) ≠ 2 := (fun hw => l4551 k hw s4531 a4)
    have s4555 : (v k 1296 5050) ≠ 3 := (fun hw => l4555 k hw s4531 a4)
    have s4571 : (v k 1296 5051) ≠ 1 := (fun hw => l4571 k s4882 hw)
    have s1751 : (v k 1296 5050) = 0 := Classical.byContradiction (fun hw => l1751 k hw a3 s4551 s4555)
    have s1758 : (v k 1296 5051) = 0 := Classical.byContradiction (fun hw => l1758 k hw s4571 s4563 s4844)
    exact l4558 k s1758 s1751

private theorem l4894 (k : Nat) (h : Excluded k) : ((v k 216 850) = 0) → ((v k 144 565) = 0) → ((v k 648 2550) ≠ 0) → ((v k 216 848) ≠ 0) → ((v k 324 1275) ≠ 1) → ((v k 216 850) ≠ 1) → ((v k 648 2549) ≠ 3) → ((v k 648 2546) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have s4825 : (v k 1296 5100) ≠ 3 := (fun hw => l4825 k h hw)
    have s4837 : (v k 1296 5099) ≠ 3 := (fun hw => l4837 k hw)
    have s3759 : (v k 432 1695) ≠ 0 := (fun hw => l3759 k hw a1)
    have s3776 : (v k 432 1696) ≠ 1 := (fun hw => l3776 k hw s3759 a3)
    have s3794 : (v k 432 1697) ≠ 3 := (fun hw => l3794 k hw s3776)
    have s3791 : (v k 432 1697) ≠ 2 := (fun hw => l3791 k hw s3776)
    have s3783 : (v k 432 1696) ≠ 3 := (fun hw => l3783 k hw s3759 a3)
    have s3779 : (v k 432 1696) ≠ 2 := (fun hw => l3779 k hw s3759 a3)
    have s1289 : (v k 432 1696) = 0 := Classical.byContradiction (fun hw => l1289 k hw s3776 s3779 s3783)
    have s3786 : (v k 432 1697) ≠ 0 := (fun hw => l3786 k hw s1289)
    have s1296 : (v k 432 1697) = 1 := Classical.byContradiction (fun hw => l1296 k s3786 hw s3791 s3794)
    have s3799 : (v k 432 1698) ≠ 1 := (fun hw => l3799 k hw s1296)
    have s3822 : (v k 432 1699) ≠ 3 := (fun hw => l3822 k hw s3799)
    have s3819 : (v k 432 1699) ≠ 2 := (fun hw => l3819 k hw s3799)
    have s899 : (v k 216 850) ≠ 2 := (fun hw => l899 k a0 hw)
    have s3148 : (v k 216 849) ≠ 0 := (fun hw => l3148 k a0 hw)
    have s3825 : (v k 432 1700) ≠ 0 := (fun hw => l3825 k hw a0)
    have s3837 : (v k 432 1700) ≠ 3 := (fun hw => l3837 k hw s3819 s899)
    have s4230 : (v k 648 2547) ≠ 1 := (fun hw => l4230 k hw a7 s3148)
    have s4233 : (v k 648 2547) ≠ 2 := (fun hw => l4233 k hw a7 s3148)
    have s4237 : (v k 648 2547) ≠ 3 := (fun hw => l4237 k hw a7 s3148)
    have s4873 : (v k 432 1698) = 0 := Classical.byContradiction (fun hw => l4873 k a1 hw a3 s3148)
    have s1555 : (v k 648 2547) = 0 := Classical.byContradiction (fun hw => l1555 k hw s4230 s4233 s4237)
    have s3814 : (v k 432 1699) ≠ 0 := (fun hw => l3814 k hw s4873)
    have s4240 : (v k 648 2548) ≠ 0 := (fun hw => l4240 k hw s1555)
    have s1310 : (v k 432 1699) = 1 := Classical.byContradiction (fun hw => l1310 k s3814 hw s3819 s3822)
    have s4256 : (v k 648 2549) ≠ 1 := (fun hw => l4256 k hw s4240)
    have s4258 : (v k 648 2549) ≠ 2 := (fun hw => l4258 k hw s4240)
    have s3826 : (v k 432 1700) ≠ 1 := (fun hw => l3826 k hw s1310)
    have s1569 : (v k 648 2549) = 0 := Classical.byContradiction (fun hw => l1569 k hw s4256 s4258 a6)
    have s4280 : (v k 648 2550) ≠ 3 := (fun hw => l4280 k hw s4256 a4 a5)
    have s4275 : (v k 648 2550) ≠ 2 := (fun hw => l4275 k hw s4256 a4 a5)
    have s1317 : (v k 432 1700) = 2 := Classical.byContradiction (fun hw => l1317 k s3825 s3826 hw s3837)
    have s4643 : (v k 1296 5098) ≠ 0 := (fun hw => l4643 k hw s1569)
    have s1576 : (v k 648 2550) = 1 := Classical.byContradiction (fun hw => l1576 k a2 hw s4275 s4280)
    have s4675 : (v k 1296 5100) ≠ 2 := (fun hw => l4675 k hw s1317)
    have s4658 : (v k 1296 5099) ≠ 1 := (fun hw => l4658 k hw s4643)
    have s4660 : (v k 1296 5099) ≠ 2 := (fun hw => l4660 k hw s4643)
    have s4670 : (v k 1296 5100) ≠ 1 := (fun hw => l4670 k hw s1576)
    have s1828 : (v k 1296 5100) = 0 := Classical.byContradiction (fun hw => l1828 k hw s4670 s4675 s4825)
    have s1821 : (v k 1296 5099) = 0 := Classical.byContradiction (fun hw => l1821 k hw s4658 s4660 s4837)
    exact l4666 k s1828 s1821

private theorem l4895 (k : Nat) : ((v k 216 853) ≠ 1) → ((v k 108 427) ≠ 1) → ((v k 216 854) ≠ 1) → ((v k 216 854) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3208 : (v k 216 854) ≠ 2 := (fun hw => l3208 k hw a0 a1)
    have s3212 : (v k 216 854) ≠ 3 := (fun hw => l3212 k hw a0 a1)
    exact l925 k a3 a2 s3208 s3212

private theorem l4896 (k : Nat) (h : Excluded k) : ((v k 216 841) = 0) → ((v k 144 561) ≠ 0) → ((v k 108 421) ≠ 1) → False := by
    intro a0 a1 a2
    have s4852 : (v k 108 421) ≠ 3 := (fun hw => l4852 k hw)
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4867 : (v k 324 1262) ≠ 0 := (fun hw => l4867 k hw)
    have s4877 : (v k 216 842) ≠ 3 := (fun hw => l4877 k hw)
    have s484 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l484 k hw a2 s4850 s4852)
    have s3051 : (v k 216 842) ≠ 0 := (fun hw => l3051 k hw s484)
    have s835 : (v k 216 841) ≠ 1 := (fun hw => l835 k a0 hw)
    have s3665 : (v k 432 1682) ≠ 0 := (fun hw => l3665 k hw a0)
    have s4077 : (v k 648 2523) ≠ 0 := (fun hw => l4077 k hw a0)
    have s3058 : (v k 216 842) ≠ 2 := (fun hw => l3058 k hw s835 a2)
    have s4094 : (v k 648 2524) ≠ 1 := (fun hw => l4094 k hw s4077 s4867)
    have s4101 : (v k 648 2524) ≠ 3 := (fun hw => l4101 k hw s4077 s4867)
    have s4097 : (v k 648 2524) ≠ 2 := (fun hw => l4097 k hw s4077 s4867)
    have s841 : (v k 216 842) = 1 := Classical.byContradiction (fun hw => l841 k s3051 hw s3058 s4877)
    have s4109 : (v k 648 2525) ≠ 2 := (fun hw => l4109 k hw s4094)
    have s4112 : (v k 648 2525) ≠ 3 := (fun hw => l4112 k hw s4094)
    have s1478 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l1478 k hw s4094 s4097 s4101)
    have s4104 : (v k 648 2525) ≠ 0 := (fun hw => l4104 k hw s1478)
    have s1485 : (v k 648 2525) = 1 := Classical.byContradiction (fun hw => l1485 k s4104 hw s4109 s4112)
    have s4547 : (v k 1296 5050) ≠ 1 := (fun hw => l4547 k hw s1485)
    have s3682 : (v k 432 1683) ≠ 1 := (fun hw => l3682 k hw s3665 a1)
    have s3685 : (v k 432 1683) ≠ 2 := (fun hw => l3685 k hw s3665 a1)
    have s3689 : (v k 432 1683) ≠ 3 := (fun hw => l3689 k hw s3665 a1)
    exact l4893 k h s3685 s3682 s3689 s4547 s4104 s841 s3051

private theorem l4897 (k : Nat) : ((v k 216 841) ≠ 1) → ((v k 216 841) ≠ 0) → False := by
    intro a0 a1
    have s4854 : (v k 216 841) ≠ 2 := (fun hw => l4854 k hw)
    have s4855 : (v k 216 840) ≠ 0 := (fun hw => l4855 k hw a0)
    have s834 : (v k 216 841) = 3 := Classical.byContradiction (fun hw => l834 k a1 a0 s4854 hw)
    exact l3047 k s834 s4855

private theorem l4898 (k : Nat) (h : Excluded k) : ((v k 144 562) = 0) → ((v k 108 421) ≠ 1) → False := by
    intro a0 a1
    have s2698 : (v k 144 561) ≠ 0 := (fun hw => l2698 k a0 hw)
    have s2699 : (v k 72 281) ≠ 0 := (fun hw => l2699 k a0 hw)
    have s4896 : (v k 216 841) ≠ 0 := (fun hw => l4896 k h hw s2698 a1)
    have s4897 : (v k 216 841) = 1 := Classical.byContradiction (fun hw => l4897 k hw s4896)
    have s3042 : (v k 216 840) = 0 := Classical.byContradiction (fun hw => l3042 k s4897 hw)
    have s3024 : (v k 72 280) ≠ 0 := (fun hw => l3024 k s3042 hw)
    have s2376 : (v k 72 281) ≠ 1 := (fun hw => l2376 k hw s3024)
    have s2378 : (v k 72 281) ≠ 2 := (fun hw => l2378 k hw s3024)
    have s2381 : (v k 72 281) ≠ 3 := (fun hw => l2381 k hw s3024)
    exact l386 k s2699 s2376 s2378 s2381

private theorem l4899 (k : Nat) (h : Excluded k) : ((v k 216 841) ≠ 0) → False := by
    intro a0
    have s4854 : (v k 216 841) ≠ 2 := (fun hw => l4854 k hw)
    have s4858 : (v k 1296 5044) ≠ 3 := (fun hw => l4858 k hw)
    have s4822 : (v k 1296 5046) ≠ 3 := (fun hw => l4822 k h hw)
    have s4897 : (v k 216 841) = 1 := Classical.byContradiction (fun hw => l4897 k hw a0)
    have s3042 : (v k 216 840) = 0 := Classical.byContradiction (fun hw => l3042 k s4897 hw)
    have s3667 : (v k 432 1682) ≠ 1 := (fun hw => l3667 k hw s4897)
    have s4079 : (v k 648 2523) ≠ 1 := (fun hw => l4079 k hw s4897)
    have s3637 : (v k 432 1680) ≠ 0 := (fun hw => l3637 k hw s3042)
    have s4036 : (v k 648 2520) ≠ 0 := (fun hw => l4036 k hw s3042)
    have s3656 : (v k 432 1681) ≠ 1 := (fun hw => l3656 k hw s3637)
    have s3658 : (v k 432 1681) ≠ 2 := (fun hw => l3658 k hw s3637)
    have s3661 : (v k 432 1681) ≠ 3 := (fun hw => l3661 k hw s3637)
    have s4054 : (v k 648 2521) ≠ 1 := (fun hw => l4054 k hw s4036)
    have s4056 : (v k 648 2521) ≠ 2 := (fun hw => l4056 k hw s4036)
    have s4059 : (v k 648 2521) ≠ 3 := (fun hw => l4059 k hw s4036)
    have s3677 : (v k 432 1682) ≠ 3 := (fun hw => l3677 k hw s3658 s4854)
    have s1219 : (v k 432 1681) = 0 := Classical.byContradiction (fun hw => l1219 k hw s3656 s3658 s3661)
    have s1457 : (v k 648 2521) = 0 := Classical.byContradiction (fun hw => l1457 k hw s4054 s4056 s4059)
    have s3664 : (v k 432 1682) ≠ 0 := (fun hw => l3664 k hw s1219)
    have s4475 : (v k 1296 5043) ≠ 0 := (fun hw => l4475 k hw s1219)
    have s4062 : (v k 648 2522) ≠ 0 := (fun hw => l4062 k hw s1457)
    have s1226 : (v k 432 1682) = 2 := Classical.byContradiction (fun hw => l1226 k s3664 s3667 hw s3677)
    have s4083 : (v k 648 2523) ≠ 2 := (fun hw => l4083 k hw s4062 a0)
    have s4087 : (v k 648 2523) ≠ 3 := (fun hw => l4087 k hw s4062 a0)
    have s4492 : (v k 1296 5044) ≠ 1 := (fun hw => l4492 k hw s4475 s4062)
    have s4495 : (v k 1296 5044) ≠ 2 := (fun hw => l4495 k hw s4475 s4062)
    have s4521 : (v k 1296 5046) ≠ 2 := (fun hw => l4521 k hw s1226)
    have s1471 : (v k 648 2523) = 0 := Classical.byContradiction (fun hw => l1471 k hw s4079 s4083 s4087)
    have s4507 : (v k 1296 5045) ≠ 2 := (fun hw => l4507 k hw s4492)
    have s4510 : (v k 1296 5045) ≠ 3 := (fun hw => l4510 k hw s4492)
    have s1716 : (v k 1296 5044) = 0 := Classical.byContradiction (fun hw => l1716 k hw s4492 s4495 s4858)
    have s4513 : (v k 1296 5046) ≠ 0 := (fun hw => l4513 k hw s1471)
    have s4502 : (v k 1296 5045) ≠ 0 := (fun hw => l4502 k hw s1716)
    have s1730 : (v k 1296 5046) = 1 := Classical.byContradiction (fun hw => l1730 k s4513 hw s4521 s4822)
    have s1723 : (v k 1296 5045) = 1 := Classical.byContradiction (fun hw => l1723 k s4502 hw s4507 s4510)
    exact l4515 k s1730 s1723

private theorem l4900 (k : Nat) (h : Excluded k) : ((v k 216 841) = 1) → False := by
    intro a0
    have s4899 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l4899 k h hw)
    exact l835 k s4899 a0

private theorem l4904 (k : Nat) (h : Excluded k) : ((v k 648 2523) = 0) → False := by
    intro a0
    have s4899 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l4899 k h hw)
    exact l4077 k a0 s4899

private theorem l4905 (k : Nat) (h : Excluded k) : ((v k 648 2524) = 1) → False := by
    intro a0
    have s4904 : (v k 648 2523) ≠ 0 := (fun hw => l4904 k h hw)
    have s4867 : (v k 324 1262) ≠ 0 := (fun hw => l4867 k hw)
    exact l4094 k a0 s4904 s4867

private theorem l4906 (k : Nat) (h : Excluded k) : ((v k 648 2524) = 3) → False := by
    intro a0
    have s4904 : (v k 648 2523) ≠ 0 := (fun hw => l4904 k h hw)
    have s4867 : (v k 324 1262) ≠ 0 := (fun hw => l4867 k hw)
    exact l4101 k a0 s4904 s4867

private theorem l4907 (k : Nat) (h : Excluded k) : ((v k 648 2524) = 2) → False := by
    intro a0
    have s4904 : (v k 648 2523) ≠ 0 := (fun hw => l4904 k h hw)
    have s4867 : (v k 324 1262) ≠ 0 := (fun hw => l4867 k hw)
    exact l4097 k a0 s4904 s4867

private theorem l4908 (k : Nat) (h : Excluded k) : ((v k 648 2525) = 2) → False := by
    intro a0
    have s4905 : (v k 648 2524) ≠ 1 := (fun hw => l4905 k h hw)
    exact l4109 k a0 s4905

private theorem l4909 (k : Nat) (h : Excluded k) : ((v k 648 2525) = 3) → False := by
    intro a0
    have s4905 : (v k 648 2524) ≠ 1 := (fun hw => l4905 k h hw)
    exact l4112 k a0 s4905

private theorem l4910 (k : Nat) (h : Excluded k) : ((v k 648 2524) ≠ 0) → False := by
    intro a0
    have s4907 : (v k 648 2524) ≠ 2 := (fun hw => l4907 k h hw)
    have s4905 : (v k 648 2524) ≠ 1 := (fun hw => l4905 k h hw)
    have s4906 : (v k 648 2524) ≠ 3 := (fun hw => l4906 k h hw)
    exact l1478 k a0 s4905 s4907 s4906

private theorem l4911 (k : Nat) (h : Excluded k) : ((v k 648 2525) = 0) → False := by
    intro a0
    have s4910 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l4910 k h hw)
    exact l4104 k a0 s4910

private theorem l4912 (k : Nat) (h : Excluded k) : ((v k 648 2525) ≠ 1) → False := by
    intro a0
    have s4911 : (v k 648 2525) ≠ 0 := (fun hw => l4911 k h hw)
    have s4908 : (v k 648 2525) ≠ 2 := (fun hw => l4908 k h hw)
    have s4909 : (v k 648 2525) ≠ 3 := (fun hw => l4909 k h hw)
    exact l1485 k s4911 a0 s4908 s4909

private theorem l4915 (k : Nat) (h : Excluded k) : ((v k 108 425) = 1) → ((v k 216 849) ≠ 0) → ((v k 648 2549) ≠ 3) → ((v k 648 2546) ≠ 0) → ((v k 144 565) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4237 : (v k 648 2547) ≠ 3 := (fun hw => l4237 k hw a3 a1)
    have s4230 : (v k 648 2547) ≠ 1 := (fun hw => l4230 k hw a3 a1)
    have s4233 : (v k 648 2547) ≠ 2 := (fun hw => l4233 k hw a3 a1)
    have s1555 : (v k 648 2547) = 0 := Classical.byContradiction (fun hw => l1555 k hw s4230 s4233 s4237)
    have s4240 : (v k 648 2548) ≠ 0 := (fun hw => l4240 k hw s1555)
    have s4258 : (v k 648 2549) ≠ 2 := (fun hw => l4258 k hw s4240)
    have s4256 : (v k 648 2549) ≠ 1 := (fun hw => l4256 k hw s4240)
    have s1569 : (v k 648 2549) = 0 := Classical.byContradiction (fun hw => l1569 k hw s4256 s4258 a2)
    have s4264 : (v k 648 2550) ≠ 0 := (fun hw => l4264 k hw s1569)
    have s513 : (v k 108 425) ≠ 0 := (fun hw => l513 k hw a0)
    have s2564 : (v k 108 424) = 0 := Classical.byContradiction (fun hw => l2564 k a0 hw)
    have s3151 : (v k 216 850) ≠ 1 := (fun hw => l3151 k hw a0)
    have s3423 : (v k 324 1275) ≠ 1 := (fun hw => l3423 k hw a0)
    have s3155 : (v k 216 850) ≠ 2 := (fun hw => l3155 k hw a1 s513)
    have s3159 : (v k 216 850) ≠ 3 := (fun hw => l3159 k hw a1 s513)
    have s3121 : (v k 216 848) ≠ 0 := (fun hw => l3121 k hw s2564)
    have s897 : (v k 216 850) = 0 := Classical.byContradiction (fun hw => l897 k hw s3151 s3155 s3159)
    exact l4894 k h s897 a4 s4264 s3121 s3423 s3151 a2 a3

private theorem l4916 (k : Nat) : ((v k 108 424) = 0) → ((v k 108 425) ≠ 1) → False := by
    intro a0 a1
    have s506 : (v k 108 424) ≠ 1 := (fun hw => l506 k a0 hw)
    have s2562 : (v k 108 425) ≠ 0 := (fun hw => l2562 k hw a0)
    have s2567 : (v k 108 425) ≠ 2 := (fun hw => l2567 k hw s506)
    have s2570 : (v k 108 425) ≠ 3 := (fun hw => l2570 k hw s506)
    exact l512 k s2562 a1 s2567 s2570

private theorem l4917 (k : Nat) : ((v k 216 850) ≠ 0) → ((v k 216 851) ≠ 0) → False := by
    intro a0 a1
    have s3164 : (v k 216 851) ≠ 1 := (fun hw => l3164 k hw a0)
    have s3166 : (v k 216 851) ≠ 2 := (fun hw => l3166 k hw a0)
    have s3169 : (v k 216 851) ≠ 3 := (fun hw => l3169 k hw a0)
    exact l904 k a1 s3164 s3166 s3169

private theorem l4918 (k : Nat) : ((v k 108 425) ≠ 1) → ((v k 108 425) ≠ 0) → False := by
    intro a0 a1
    have s4916 : (v k 108 424) ≠ 0 := (fun hw => l4916 k hw a0)
    have s2566 : (v k 108 425) ≠ 2 := (fun hw => l2566 k hw s4916)
    have s2569 : (v k 108 425) ≠ 3 := (fun hw => l2569 k hw s4916)
    exact l512 k a1 a0 s2566 s2569

private theorem l4919 (k : Nat) (h : Excluded k) : ((v k 648 2546) ≠ 0) → ((v k 144 565) = 0) → ((v k 216 850) = 0) → False := by
    intro a0 a1 a2
    have s3149 : (v k 108 425) ≠ 0 := (fun hw => l3149 k a2 hw)
    have s4918 : (v k 108 425) = 1 := Classical.byContradiction (fun hw => l4918 k hw s3149)
    have s3148 : (v k 216 849) ≠ 0 := (fun hw => l3148 k a2 hw)
    have s4230 : (v k 648 2547) ≠ 1 := (fun hw => l4230 k hw a0 s3148)
    have s4233 : (v k 648 2547) ≠ 2 := (fun hw => l4233 k hw a0 s3148)
    have s4237 : (v k 648 2547) ≠ 3 := (fun hw => l4237 k hw a0 s3148)
    have s4915 : (v k 648 2549) = 3 := Classical.byContradiction (fun hw => l4915 k h s4918 s3148 hw a0 a1)
    have s1555 : (v k 648 2547) = 0 := Classical.byContradiction (fun hw => l1555 k hw s4230 s4233 s4237)
    have s4261 : (v k 648 2548) = 0 := Classical.byContradiction (fun hw => l4261 k s4915 hw)
    exact l4240 k s4261 s1555

private theorem l4920 (k : Nat) (h : Excluded k) : ((v k 216 842) = 0) → False := by
    intro a0
    have s4899 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l4899 k h hw)
    exact l3050 k a0 s4899

private theorem l4921 (k : Nat) (h : Excluded k) : ((v k 648 2526) = 1) → False := by
    intro a0
    have s4912 : (v k 648 2525) = 1 := Classical.byContradiction (fun hw => l4912 k h hw)
    exact l4117 k a0 s4912

private theorem l4922 (k : Nat) (h : Excluded k) : ((v k 648 2527) = 2) → False := by
    intro a0
    have s4921 : (v k 648 2526) ≠ 1 := (fun hw => l4921 k h hw)
    exact l4137 k a0 s4921

private theorem l4923 (k : Nat) (h : Excluded k) : ((v k 648 2527) = 3) → False := by
    intro a0
    have s4921 : (v k 648 2526) ≠ 1 := (fun hw => l4921 k h hw)
    exact l4140 k a0 s4921

private theorem l4924 (k : Nat) : ((v k 72 281) = 3) → False := by
    intro a0
    have s2381 : (v k 72 280) = 0 := Classical.byContradiction (fun hw => l2381 k a0 hw)
    have s2383 : (v k 72 280) = 2 := Classical.byContradiction (fun hw => l2383 k a0 hw)
    exact l381 k s2381 s2383

private theorem l4926 (k : Nat) : ((v k 108 418) ≠ 0) → ((v k 108 419) ≠ 0) → False := by
    intro a0 a1
    have s2484 : (v k 108 419) ≠ 1 := (fun hw => l2484 k hw a0)
    have s2486 : (v k 108 419) ≠ 2 := (fun hw => l2486 k hw a0)
    have s2489 : (v k 108 419) ≠ 3 := (fun hw => l2489 k hw a0)
    exact l470 k a1 s2484 s2486 s2489

private theorem l4927 (k : Nat) : ((v k 54 208) ≠ 0) → ((v k 54 209) ≠ 0) → False := by
    intro a0 a1
    have s2230 : (v k 54 209) ≠ 1 := (fun hw => l2230 k hw a0)
    have s2232 : (v k 54 209) ≠ 2 := (fun hw => l2232 k hw a0)
    have s2235 : (v k 54 209) ≠ 3 := (fun hw => l2235 k hw a0)
    exact l295 k a1 s2230 s2232 s2235

private theorem l4930 (k : Nat) : ((v k 216 847) = 2) → False := by
    intro a0
    have s3114 : (v k 216 846) = 0 := Classical.byContradiction (fun hw => l3114 k a0 hw)
    have s3115 : (v k 216 846) = 1 := Classical.byContradiction (fun hw => l3115 k a0 hw)
    exact l870 k s3114 s3115

private theorem l4932 (k : Nat) : ((v k 108 423) = 3) → ((v k 108 421) = 1) → False := by
    intro a0 a1
    have s2512 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2512 k a1 hw)
    have s2493 : (v k 54 210) ≠ 0 := (fun hw => l2493 k s2512 hw)
    have s2263 : (v k 54 211) ≠ 3 := (fun hw => l2263 k hw s2493)
    have s2258 : (v k 54 211) ≠ 1 := (fun hw => l2258 k hw s2493)
    have s2260 : (v k 54 211) ≠ 2 := (fun hw => l2260 k hw s2493)
    have s309 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l309 k hw s2258 s2260 s2263)
    have s2521 : (v k 108 422) ≠ 0 := (fun hw => l2521 k hw s309)
    have s2522 : (v k 108 422) ≠ 1 := (fun hw => l2522 k hw a1)
    have s2545 : (v k 36 141) = 0 := Classical.byContradiction (fun hw => l2545 k a0 s2521 hw)
    have s2546 : (v k 36 141) = 1 := Classical.byContradiction (fun hw => l2546 k a0 s2522 hw)
    exact l226 k s2545 s2546

private theorem l4940 (k : Nat) : ((v k 72 276) ≠ 1) → ((v k 72 277) ≠ 1) → ((v k 72 277) ≠ 0) → False := by
    intro a0 a1 a2
    have s2341 : (v k 72 277) ≠ 2 := (fun hw => l2341 k hw a0)
    have s2344 : (v k 72 277) ≠ 3 := (fun hw => l2344 k hw a0)
    exact l358 k a2 a1 s2341 s2344

private theorem l4941 (k : Nat) : ((v k 72 277) ≠ 1) → ((v k 72 277) ≠ 0) → False := by
    intro a0 a1
    have s4940 : (v k 72 276) = 1 := Classical.byContradiction (fun hw => l4940 k hw a0 a1)
    have s352 : (v k 72 276) ≠ 0 := (fun hw => l352 k hw s4940)
    have s2340 : (v k 72 277) ≠ 2 := (fun hw => l2340 k hw s352)
    have s2343 : (v k 72 277) ≠ 3 := (fun hw => l2343 k hw s352)
    exact l358 k a1 a0 s2340 s2343

private theorem l4943 (k : Nat) : ((v k 36 137) = 2) → False := by
    intro a0
    have s2110 : (v k 36 136) = 0 := Classical.byContradiction (fun hw => l2110 k a0 hw)
    have s2111 : (v k 36 136) = 1 := Classical.byContradiction (fun hw => l2111 k a0 hw)
    exact l191 k s2110 s2111

private theorem l4945 (k : Nat) : ((v k 18 70) ≠ 0) → ((v k 18 71) ≠ 0) → False := by
    intro a0 a1
    have s2004 : (v k 18 71) ≠ 1 := (fun hw => l2004 k hw a0)
    have s2006 : (v k 18 71) ≠ 2 := (fun hw => l2006 k hw a0)
    have s2009 : (v k 18 71) ≠ 3 := (fun hw => l2009 k hw a0)
    exact l113 k a1 s2004 s2006 s2009

private theorem l4946 (k : Nat) : ((v k 18 68) ≠ 0) → ((v k 6 23) ≠ 0) → ((v k 18 69) ≠ 0) → False := by
    intro a0 a1 a2
    have s1978 : (v k 18 69) ≠ 1 := (fun hw => l1978 k hw a0 a1)
    have s1981 : (v k 18 69) ≠ 2 := (fun hw => l1981 k hw a0 a1)
    have s1985 : (v k 18 69) ≠ 3 := (fun hw => l1985 k hw a0 a1)
    exact l99 k a2 s1978 s1981 s1985

private theorem l4947 (k : Nat) : ((v k 72 274) ≠ 0) → ((v k 72 275) ≠ 0) → False := by
    intro a0 a1
    have s2310 : (v k 72 275) ≠ 1 := (fun hw => l2310 k hw a0)
    have s2312 : (v k 72 275) ≠ 2 := (fun hw => l2312 k hw a0)
    have s344 : (v k 72 275) = 3 := Classical.byContradiction (fun hw => l344 k a1 s2310 s2312 hw)
    exact l2315 k s344 a0

private theorem l4948 (k : Nat) : ((v k 36 136) ≠ 0) → ((v k 36 137) ≠ 0) → False := by
    intro a0 a1
    have s4943 : (v k 36 137) ≠ 2 := (fun hw => l4943 k hw)
    have s2108 : (v k 36 137) ≠ 1 := (fun hw => l2108 k hw a0)
    have s2113 : (v k 36 137) ≠ 3 := (fun hw => l2113 k hw a0)
    exact l197 k a1 s2108 s4943 s2113

private theorem l4949 (k : Nat) : ((v k 18 69) ≠ 0) → ((v k 72 276) = 0) → False := by
    intro a0 a1
    have s4943 : (v k 36 137) ≠ 2 := (fun hw => l4943 k hw)
    have s2318 : (v k 72 275) ≠ 0 := (fun hw => l2318 k a1 hw)
    have s4947 : (v k 72 274) = 0 := Classical.byContradiction (fun hw => l4947 k hw s2318)
    have s2295 : (v k 36 137) ≠ 0 := (fun hw => l2295 k s4947 hw)
    have s4948 : (v k 36 136) = 0 := Classical.byContradiction (fun hw => l4948 k hw s2295)
    have s191 : (v k 36 136) ≠ 1 := (fun hw => l191 k s4948 hw)
    have s2114 : (v k 36 137) ≠ 3 := (fun hw => l2114 k hw s191)
    have s197 : (v k 36 137) = 1 := Classical.byContradiction (fun hw => l197 k s2295 hw s4943 s2114)
    have s2119 : (v k 36 138) ≠ 1 := (fun hw => l2119 k hw s197)
    have s2093 : (v k 18 68) ≠ 0 := (fun hw => l2093 k s4948 hw)
    have s2319 : (v k 36 138) ≠ 0 := (fun hw => l2319 k a1 hw)
    have s4946 : (v k 6 23) = 0 := Classical.byContradiction (fun hw => l4946 k s2093 hw a0)
    have s1923 : (v k 12 46) ≠ 0 := (fun hw => l1923 k hw s4946)
    have s2126 : (v k 36 138) ≠ 2 := (fun hw => l2126 k hw s2295 a0 s1923)
    have s2131 : (v k 36 138) ≠ 3 := (fun hw => l2131 k hw s2295 a0 s1923)
    exact l204 k s2319 s2119 s2126 s2131

private theorem l4952 (k : Nat) (h : Excluded k) : ((v k 72 277) = 0) → ((v k 108 418) = 0) → False := by
    intro a0 a1
    have s4869 : (v k 648 2503) ≠ 3 := (fun hw => l4869 k hw)
    have s4884 : (v k 432 1669) ≠ 2 := (fun hw => l4884 k hw)
    have s4885 : (v k 432 1669) ≠ 3 := (fun hw => l4885 k hw)
    have s4820 : (v k 1296 5010) ≠ 3 := (fun hw => l4820 k h hw)
    have s4861 : (v k 1296 5009) ≠ 3 := (fun hw => l4861 k hw)
    have s2468 : (v k 108 417) ≠ 0 := (fun hw => l2468 k a1 hw)
    have s4889 : (v k 324 1251) ≠ 3 := (fun hw => l4889 k hw s2468)
    have s2469 : (v k 54 209) ≠ 0 := (fun hw => l2469 k a1 hw)
    have s4927 : (v k 54 208) = 0 := Classical.byContradiction (fun hw => l4927 k hw s2469)
    have s2822 : (v k 162 624) ≠ 0 := (fun hw => l2822 k hw s4927)
    have s4892 : (v k 162 625) = 0 := Classical.byContradiction (fun hw => l4892 k s2822 hw)
    have s3229 : (v k 324 1250) ≠ 0 := (fun hw => l3229 k hw s4892)
    have s3246 : (v k 324 1251) ≠ 1 := (fun hw => l3246 k hw s3229 s2468)
    have s3249 : (v k 324 1251) ≠ 2 := (fun hw => l3249 k hw s3229 s2468)
    have s953 : (v k 324 1251) = 0 := Classical.byContradiction (fun hw => l953 k hw s3246 s3249 s4889)
    have s3881 : (v k 648 2502) ≠ 0 := (fun hw => l3881 k hw s953)
    have s3902 : (v k 648 2503) ≠ 2 := (fun hw => l3902 k hw s3881)
    have s3900 : (v k 648 2503) ≠ 1 := (fun hw => l3900 k hw s3881)
    have s1366 : (v k 648 2503) = 0 := Classical.byContradiction (fun hw => l1366 k hw s3900 s3902 s4869)
    have s3908 : (v k 648 2504) ≠ 0 := (fun hw => l3908 k hw s1366)
    have s2441 : (v k 108 416) ≠ 0 := (fun hw => l2441 k hw s4927)
    have s2346 : (v k 72 278) ≠ 0 := (fun hw => l2346 k hw a0)
    have s2915 : (v k 216 831) ≠ 0 := (fun hw => l2915 k hw a0)
    have s2935 : (v k 216 832) ≠ 2 := (fun hw => l2935 k hw s2915 s2441)
    have s2939 : (v k 216 832) ≠ 3 := (fun hw => l2939 k hw s2915 s2441)
    have s2932 : (v k 216 832) ≠ 1 := (fun hw => l2932 k hw s2915 s2441)
    have s771 : (v k 216 832) = 0 := Classical.byContradiction (fun hw => l771 k hw s2932 s2935 s2939)
    have s2942 : (v k 216 833) ≠ 0 := (fun hw => l2942 k hw s771)
    have s2958 : (v k 216 834) ≠ 1 := (fun hw => l2958 k hw s2942 s2468 s2346)
    have s2962 : (v k 216 834) ≠ 2 := (fun hw => l2962 k hw s2942 s2468 s2346)
    have s2967 : (v k 216 834) ≠ 3 := (fun hw => l2967 k hw s2942 s2468 s2346)
    have s2975 : (v k 216 835) ≠ 2 := (fun hw => l2975 k hw s2958)
    have s2978 : (v k 216 835) ≠ 3 := (fun hw => l2978 k hw s2958)
    have s785 : (v k 216 834) = 0 := Classical.byContradiction (fun hw => l785 k hw s2958 s2962 s2967)
    have s3555 : (v k 432 1670) ≠ 3 := (fun hw => l3555 k hw s4884 s2975)
    have s2970 : (v k 216 835) ≠ 0 := (fun hw => l2970 k hw s785)
    have s3515 : (v k 432 1668) ≠ 0 := (fun hw => l3515 k hw s785)
    have s792 : (v k 216 835) = 1 := Classical.byContradiction (fun hw => l792 k s2970 hw s2975 s2978)
    have s3933 : (v k 648 2505) ≠ 3 := (fun hw => l3933 k hw s3908 s2970)
    have s3926 : (v k 648 2505) ≠ 1 := (fun hw => l3926 k hw s3908 s2970)
    have s3929 : (v k 648 2505) ≠ 2 := (fun hw => l3929 k hw s3908 s2970)
    have s3534 : (v k 432 1669) ≠ 1 := (fun hw => l3534 k hw s3515)
    have s3545 : (v k 432 1670) ≠ 1 := (fun hw => l3545 k hw s792)
    have s1380 : (v k 648 2505) = 0 := Classical.byContradiction (fun hw => l1380 k hw s3926 s3929 s3933)
    have s1149 : (v k 432 1669) = 0 := Classical.byContradiction (fun hw => l1149 k hw s3534 s4884 s4885)
    have s4415 : (v k 1296 5010) ≠ 0 := (fun hw => l4415 k hw s1380)
    have s3542 : (v k 432 1670) ≠ 0 := (fun hw => l3542 k hw s1149)
    have s4377 : (v k 1296 5007) ≠ 0 := (fun hw => l4377 k hw s1149)
    have s1156 : (v k 432 1670) = 2 := Classical.byContradiction (fun hw => l1156 k s3542 s3545 hw s3555)
    have s4397 : (v k 1296 5008) ≠ 2 := (fun hw => l4397 k hw s4377 s3908)
    have s4394 : (v k 1296 5008) ≠ 1 := (fun hw => l4394 k hw s4377 s3908)
    have s4401 : (v k 1296 5008) ≠ 3 := (fun hw => l4401 k hw s4377 s3908)
    have s4423 : (v k 1296 5010) ≠ 2 := (fun hw => l4423 k hw s1156)
    have s1653 : (v k 1296 5008) = 0 := Classical.byContradiction (fun hw => l1653 k hw s4394 s4397 s4401)
    have s4409 : (v k 1296 5009) ≠ 2 := (fun hw => l4409 k hw s4394)
    have s1667 : (v k 1296 5010) = 1 := Classical.byContradiction (fun hw => l1667 k s4415 hw s4423 s4820)
    have s4404 : (v k 1296 5009) ≠ 0 := (fun hw => l4404 k hw s1653)
    have s4417 : (v k 1296 5009) ≠ 1 := (fun hw => l4417 k s1667 hw)
    exact l1660 k s4404 s4417 s4409 s4861

private theorem l4953 (k : Nat) (h : Excluded k) : ((v k 216 833) ≠ 0) → ((v k 108 418) = 0) → False := by
    intro a0 a1
    have s4869 : (v k 648 2503) ≠ 3 := (fun hw => l4869 k hw)
    have s4884 : (v k 432 1669) ≠ 2 := (fun hw => l4884 k hw)
    have s4885 : (v k 432 1669) ≠ 3 := (fun hw => l4885 k hw)
    have s4820 : (v k 1296 5010) ≠ 3 := (fun hw => l4820 k h hw)
    have s4861 : (v k 1296 5009) ≠ 3 := (fun hw => l4861 k hw)
    have s4952 : (v k 72 277) ≠ 0 := (fun hw => l4952 k h hw a1)
    have s4941 : (v k 72 277) = 1 := Classical.byContradiction (fun hw => l4941 k hw s4952)
    have s362 : (v k 72 277) ≠ 2 := (fun hw => l362 k s4941 hw)
    have s2338 : (v k 72 276) = 0 := Classical.byContradiction (fun hw => l2338 k s4941 hw)
    have s2319 : (v k 36 138) ≠ 0 := (fun hw => l2319 k s2338 hw)
    have s2138 : (v k 36 139) ≠ 2 := (fun hw => l2138 k hw s2319)
    have s2359 : (v k 72 278) ≠ 3 := (fun hw => l2359 k hw s362 s2138)
    have s2348 : (v k 72 278) ≠ 1 := (fun hw => l2348 k hw s4941)
    have s2141 : (v k 36 139) ≠ 3 := (fun hw => l2141 k hw s2319)
    have s2136 : (v k 36 139) ≠ 1 := (fun hw => l2136 k hw s2319)
    have s211 : (v k 36 139) = 0 := Classical.byContradiction (fun hw => l211 k hw s2136 s2138 s2141)
    have s2347 : (v k 72 278) ≠ 0 := (fun hw => l2347 k hw s211)
    have s365 : (v k 72 278) = 2 := Classical.byContradiction (fun hw => l365 k s2347 s2348 hw s2359)
    have s2961 : (v k 216 834) ≠ 2 := (fun hw => l2961 k hw s365)
    have s2979 : (v k 216 835) ≠ 3 := (fun hw => l2979 k hw s2961)
    have s2468 : (v k 108 417) ≠ 0 := (fun hw => l2468 k a1 hw)
    have s4889 : (v k 324 1251) ≠ 3 := (fun hw => l4889 k hw s2468)
    have s2469 : (v k 54 209) ≠ 0 := (fun hw => l2469 k a1 hw)
    have s4927 : (v k 54 208) = 0 := Classical.byContradiction (fun hw => l4927 k hw s2469)
    have s2822 : (v k 162 624) ≠ 0 := (fun hw => l2822 k hw s4927)
    have s4892 : (v k 162 625) = 0 := Classical.byContradiction (fun hw => l4892 k s2822 hw)
    have s3229 : (v k 324 1250) ≠ 0 := (fun hw => l3229 k hw s4892)
    have s3246 : (v k 324 1251) ≠ 1 := (fun hw => l3246 k hw s3229 s2468)
    have s3249 : (v k 324 1251) ≠ 2 := (fun hw => l3249 k hw s3229 s2468)
    have s953 : (v k 324 1251) = 0 := Classical.byContradiction (fun hw => l953 k hw s3246 s3249 s4889)
    have s3881 : (v k 648 2502) ≠ 0 := (fun hw => l3881 k hw s953)
    have s3902 : (v k 648 2503) ≠ 2 := (fun hw => l3902 k hw s3881)
    have s3900 : (v k 648 2503) ≠ 1 := (fun hw => l3900 k hw s3881)
    have s1366 : (v k 648 2503) = 0 := Classical.byContradiction (fun hw => l1366 k hw s3900 s3902 s4869)
    have s3908 : (v k 648 2504) ≠ 0 := (fun hw => l3908 k hw s1366)
    have s2958 : (v k 216 834) ≠ 1 := (fun hw => l2958 k hw a0 s2468 s2347)
    have s2967 : (v k 216 834) ≠ 3 := (fun hw => l2967 k hw a0 s2468 s2347)
    have s2975 : (v k 216 835) ≠ 2 := (fun hw => l2975 k hw s2958)
    have s785 : (v k 216 834) = 0 := Classical.byContradiction (fun hw => l785 k hw s2958 s2961 s2967)
    have s3555 : (v k 432 1670) ≠ 3 := (fun hw => l3555 k hw s4884 s2975)
    have s2970 : (v k 216 835) ≠ 0 := (fun hw => l2970 k hw s785)
    have s3515 : (v k 432 1668) ≠ 0 := (fun hw => l3515 k hw s785)
    have s792 : (v k 216 835) = 1 := Classical.byContradiction (fun hw => l792 k s2970 hw s2975 s2979)
    have s3933 : (v k 648 2505) ≠ 3 := (fun hw => l3933 k hw s3908 s2970)
    have s3926 : (v k 648 2505) ≠ 1 := (fun hw => l3926 k hw s3908 s2970)
    have s3929 : (v k 648 2505) ≠ 2 := (fun hw => l3929 k hw s3908 s2970)
    have s3534 : (v k 432 1669) ≠ 1 := (fun hw => l3534 k hw s3515)
    have s3545 : (v k 432 1670) ≠ 1 := (fun hw => l3545 k hw s792)
    have s1380 : (v k 648 2505) = 0 := Classical.byContradiction (fun hw => l1380 k hw s3926 s3929 s3933)
    have s1149 : (v k 432 1669) = 0 := Classical.byContradiction (fun hw => l1149 k hw s3534 s4884 s4885)
    have s4415 : (v k 1296 5010) ≠ 0 := (fun hw => l4415 k hw s1380)
    have s3542 : (v k 432 1670) ≠ 0 := (fun hw => l3542 k hw s1149)
    have s4377 : (v k 1296 5007) ≠ 0 := (fun hw => l4377 k hw s1149)
    have s1156 : (v k 432 1670) = 2 := Classical.byContradiction (fun hw => l1156 k s3542 s3545 hw s3555)
    have s4397 : (v k 1296 5008) ≠ 2 := (fun hw => l4397 k hw s4377 s3908)
    have s4394 : (v k 1296 5008) ≠ 1 := (fun hw => l4394 k hw s4377 s3908)
    have s4401 : (v k 1296 5008) ≠ 3 := (fun hw => l4401 k hw s4377 s3908)
    have s4423 : (v k 1296 5010) ≠ 2 := (fun hw => l4423 k hw s1156)
    have s1653 : (v k 1296 5008) = 0 := Classical.byContradiction (fun hw => l1653 k hw s4394 s4397 s4401)
    have s4409 : (v k 1296 5009) ≠ 2 := (fun hw => l4409 k hw s4394)
    have s1667 : (v k 1296 5010) = 1 := Classical.byContradiction (fun hw => l1667 k s4415 hw s4423 s4820)
    have s4404 : (v k 1296 5009) ≠ 0 := (fun hw => l4404 k hw s1653)
    have s4417 : (v k 1296 5009) ≠ 1 := (fun hw => l4417 k s1667 hw)
    exact l1660 k s4404 s4417 s4409 s4861

private theorem l4956 (k : Nat) : ((v k 12 46) ≠ 0) → ((v k 12 47) ≠ 0) → False := by
    intro a0 a1
    have s1938 : (v k 12 47) ≠ 1 := (fun hw => l1938 k hw a0)
    have s1940 : (v k 12 47) ≠ 2 := (fun hw => l1940 k hw a0)
    have s1943 : (v k 12 47) ≠ 3 := (fun hw => l1943 k hw a0)
    exact l50 k a1 s1938 s1940 s1943

private theorem l4959 (k : Nat) : ((v k 36 135) = 3) → ((v k 12 45) ≠ 0) → False := by
    intro a0 a1
    have s2089 : (v k 36 134) = 0 := Classical.byContradiction (fun hw => l2089 k a0 hw a1)
    have s177 : (v k 36 134) ≠ 1 := (fun hw => l177 k s2089 hw)
    have s178 : (v k 36 134) ≠ 2 := (fun hw => l178 k s2089 hw)
    have s2090 : (v k 12 45) = 1 := Classical.byContradiction (fun hw => l2090 k a0 s177 hw)
    have s2091 : (v k 12 45) = 2 := Classical.byContradiction (fun hw => l2091 k a0 s178 hw)
    exact l40 k s2090 s2091

private theorem l4961 (k : Nat) : ((v k 18 67) = 3) → False := by
    intro a0
    have s1971 : (v k 18 66) = 0 := Classical.byContradiction (fun hw => l1971 k a0 hw)
    have s1973 : (v k 18 66) = 2 := Classical.byContradiction (fun hw => l1973 k a0 hw)
    exact l80 k s1971 s1973

private theorem l4962 (k : Nat) : ((v k 6 22) ≠ 0) → ((v k 6 23) ≠ 0) → False := by
    intro a0 a1
    have s1914 : (v k 6 23) ≠ 1 := (fun hw => l1914 k hw a0)
    have s1916 : (v k 6 23) ≠ 2 := (fun hw => l1916 k hw a0)
    have s1919 : (v k 6 23) ≠ 3 := (fun hw => l1919 k hw a0)
    exact l8 k a1 s1914 s1916 s1919

private theorem l4963 (k : Nat) (h : Excluded k) : ((v k 216 850) = 0) → False := by
    intro a0
    have s4876 : (v k 144 565) ≠ 2 := (fun hw => l4876 k hw)
    have s4878 : (v k 144 565) ≠ 3 := (fun hw => l4878 k hw)
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4961 : (v k 18 67) ≠ 3 := (fun hw => l4961 k hw)
    have s3149 : (v k 108 425) ≠ 0 := (fun hw => l3149 k a0 hw)
    have s4918 : (v k 108 425) = 1 := Classical.byContradiction (fun hw => l4918 k hw s3149)
    have s2564 : (v k 108 424) = 0 := Classical.byContradiction (fun hw => l2564 k s4918 hw)
    have s2548 : (v k 108 423) ≠ 0 := (fun hw => l2548 k s2564 hw)
    have s3380 : (v k 324 1272) ≠ 0 := (fun hw => l3380 k hw s2564)
    have s3400 : (v k 324 1273) ≠ 2 := (fun hw => l3400 k hw s3380)
    have s3403 : (v k 324 1273) ≠ 3 := (fun hw => l3403 k hw s3380)
    have s3398 : (v k 324 1273) ≠ 1 := (fun hw => l3398 k hw s3380)
    have s1065 : (v k 324 1273) = 0 := Classical.byContradiction (fun hw => l1065 k hw s3398 s3400 s3403)
    have s4213 : (v k 648 2546) ≠ 0 := (fun hw => l4213 k hw s1065)
    have s4919 : (v k 144 565) ≠ 0 := (fun hw => l4919 k h s4213 hw a0)
    have s624 : (v k 144 565) = 1 := Classical.byContradiction (fun hw => l624 k s4919 hw s4876 s4878)
    have s2742 : (v k 144 564) = 0 := Classical.byContradiction (fun hw => l2742 k s624 hw)
    have s2722 : (v k 144 563) ≠ 0 := (fun hw => l2722 k s2742 hw)
    have s4880 : (v k 144 562) = 0 := Classical.byContradiction (fun hw => l4880 k hw s2722)
    have s4898 : (v k 108 421) = 1 := Classical.byContradiction (fun hw => l4898 k h s4880 hw)
    have s2512 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2512 k s4898 hw)
    have s2522 : (v k 108 422) ≠ 1 := (fun hw => l2522 k hw s4898)
    have s2492 : (v k 108 419) ≠ 0 := (fun hw => l2492 k s2512 hw)
    have s2493 : (v k 54 210) ≠ 0 := (fun hw => l2493 k s2512 hw)
    have s2258 : (v k 54 211) ≠ 1 := (fun hw => l2258 k hw s2493)
    have s2260 : (v k 54 211) ≠ 2 := (fun hw => l2260 k hw s2493)
    have s2263 : (v k 54 211) ≠ 3 := (fun hw => l2263 k hw s2493)
    have s2533 : (v k 108 422) ≠ 3 := (fun hw => l2533 k hw s4850 s2260)
    have s309 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l309 k hw s2258 s2260 s2263)
    have s2521 : (v k 108 422) ≠ 0 := (fun hw => l2521 k hw s309)
    have s491 : (v k 108 422) = 2 := Classical.byContradiction (fun hw => l491 k s2521 s2522 hw s2533)
    have s2539 : (v k 108 423) ≠ 2 := (fun hw => l2539 k hw s491)
    have s4926 : (v k 108 418) = 0 := Classical.byContradiction (fun hw => l4926 k hw s2492)
    have s4932 : (v k 108 423) ≠ 3 := (fun hw => l4932 k hw s4898)
    have s498 : (v k 108 423) = 1 := Classical.byContradiction (fun hw => l498 k s2548 hw s2539 s4932)
    have s2538 : (v k 36 141) = 0 := Classical.byContradiction (fun hw => l2538 k s498 s2521 hw)
    have s2145 : (v k 12 47) ≠ 0 := (fun hw => l2145 k s2538 hw)
    have s4952 : (v k 72 277) ≠ 0 := (fun hw => l4952 k h hw s4926)
    have s4941 : (v k 72 277) = 1 := Classical.byContradiction (fun hw => l4941 k hw s4952)
    have s2338 : (v k 72 276) = 0 := Classical.byContradiction (fun hw => l2338 k s4941 hw)
    have s2318 : (v k 72 275) ≠ 0 := (fun hw => l2318 k s2338 hw)
    have s4949 : (v k 18 69) = 0 := Classical.byContradiction (fun hw => l4949 k hw s2338)
    have s4947 : (v k 72 274) = 0 := Classical.byContradiction (fun hw => l4947 k hw s2318)
    have s1975 : (v k 6 23) ≠ 0 := (fun hw => l1975 k s4949 hw)
    have s2295 : (v k 36 137) ≠ 0 := (fun hw => l2295 k s4947 hw)
    have s4948 : (v k 36 136) = 0 := Classical.byContradiction (fun hw => l4948 k hw s2295)
    have s2092 : (v k 36 135) ≠ 0 := (fun hw => l2092 k s4948 hw)
    have s4956 : (v k 12 46) = 0 := Classical.byContradiction (fun hw => l4956 k hw s2145)
    have s1922 : (v k 12 45) ≠ 0 := (fun hw => l1922 k s4956 hw)
    have s4959 : (v k 36 135) ≠ 3 := (fun hw => l4959 k hw s1922)
    have s4962 : (v k 6 22) = 0 := Classical.byContradiction (fun hw => l4962 k hw s1975)
    have s1948 : (v k 18 66) ≠ 0 := (fun hw => l1948 k hw s4962)
    have s1966 : (v k 18 67) ≠ 1 := (fun hw => l1966 k hw s1948)
    have s1968 : (v k 18 67) ≠ 2 := (fun hw => l1968 k hw s1948)
    have s85 : (v k 18 67) = 0 := Classical.byContradiction (fun hw => l85 k hw s1966 s1968 s4961)
    have s2065 : (v k 36 134) ≠ 0 := (fun hw => l2065 k hw s85)
    have s2082 : (v k 36 135) ≠ 1 := (fun hw => l2082 k hw s2065 s1922)
    have s2085 : (v k 36 135) ≠ 2 := (fun hw => l2085 k hw s2065 s1922)
    exact l183 k s2092 s2082 s2085 s4959

private theorem l4967 (k : Nat) (h : Excluded k) : ((v k 216 851) ≠ 0) → False := by
    intro a0
    have s4963 : (v k 216 850) ≠ 0 := (fun hw => l4963 k h hw)
    exact l4917 k s4963 a0

private theorem l4968 (k : Nat) (h : Excluded k) : ((v k 216 852) = 0) → False := by
    intro a0
    have s4967 : (v k 216 851) = 0 := Classical.byContradiction (fun hw => l4967 k h hw)
    exact l3172 k a0 s4967

private theorem l4969 (k : Nat) (h : Excluded k) : ((v k 216 853) = 1) → False := by
    intro a0
    have s4968 : (v k 216 852) ≠ 0 := (fun hw => l4968 k h hw)
    exact l3192 k a0 s4968

private theorem l4970 (k : Nat) (h : Excluded k) : ((v k 216 853) = 2) → False := by
    intro a0
    have s4968 : (v k 216 852) ≠ 0 := (fun hw => l4968 k h hw)
    exact l3194 k a0 s4968

private theorem l4971 (k : Nat) (h : Excluded k) : ((v k 216 853) = 3) → False := by
    intro a0
    have s4968 : (v k 216 852) ≠ 0 := (fun hw => l4968 k h hw)
    exact l3197 k a0 s4968

private theorem l4972 (k : Nat) (h : Excluded k) : ((v k 216 853) ≠ 0) → False := by
    intro a0
    have s4969 : (v k 216 853) ≠ 1 := (fun hw => l4969 k h hw)
    have s4970 : (v k 216 853) ≠ 2 := (fun hw => l4970 k h hw)
    have s4971 : (v k 216 853) ≠ 3 := (fun hw => l4971 k h hw)
    exact l918 k a0 s4969 s4970 s4971

private theorem l4973 (k : Nat) (h : Excluded k) : ((v k 216 854) = 0) → False := by
    intro a0
    have s4972 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l4972 k h hw)
    exact l3200 k a0 s4972

private theorem l4974 (k : Nat) (h : Excluded k) : ((v k 648 2559) = 0) → False := by
    intro a0
    have s4972 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l4972 k h hw)
    exact l4283 k a0 s4972

private theorem l4976 (k : Nat) (h : Excluded k) : ((v k 108 425) ≠ 0) → ((v k 216 849) ≠ 0) → False := by
    intro a0 a1
    have s4963 : (v k 216 850) ≠ 0 := (fun hw => l4963 k h hw)
    have s3152 : (v k 216 850) ≠ 1 := (fun hw => l3152 k hw a1 a0)
    have s3155 : (v k 216 850) ≠ 2 := (fun hw => l3155 k hw a1 a0)
    have s3159 : (v k 216 850) ≠ 3 := (fun hw => l3159 k hw a1 a0)
    exact l897 k s4963 s3152 s3155 s3159

private theorem l4982 (k : Nat) (h : Excluded k) : ((v k 216 843) ≠ 0) → ((v k 432 1688) ≠ 2) → ((v k 216 844) ≠ 1) → ((v k 108 421) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s4852 : (v k 108 421) ≠ 3 := (fun hw => l4852 k hw)
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4899 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l4899 k h hw)
    have s4920 : (v k 216 842) ≠ 0 := (fun hw => l4920 k h hw)
    have s4896 : (v k 144 561) = 0 := Classical.byContradiction (fun hw => l4896 k h s4899 hw a3)
    have s3679 : (v k 432 1683) ≠ 0 := (fun hw => l3679 k hw s4896)
    have s3699 : (v k 432 1684) ≠ 2 := (fun hw => l3699 k hw s3679 s4920)
    have s3715 : (v k 432 1685) ≠ 3 := (fun hw => l3715 k hw s3699)
    have s3696 : (v k 432 1684) ≠ 1 := (fun hw => l3696 k hw s3679 s4920)
    have s3711 : (v k 432 1685) ≠ 2 := (fun hw => l3711 k hw s3696)
    have s3703 : (v k 432 1684) ≠ 3 := (fun hw => l3703 k hw s3679 s4920)
    have s1240 : (v k 432 1684) = 0 := Classical.byContradiction (fun hw => l1240 k hw s3696 s3699 s3703)
    have s3706 : (v k 432 1685) ≠ 0 := (fun hw => l3706 k hw s1240)
    have s1247 : (v k 432 1685) = 1 := Classical.byContradiction (fun hw => l1247 k s3706 hw s3711 s3715)
    have s3719 : (v k 432 1686) ≠ 1 := (fun hw => l3719 k hw s1247)
    have s3742 : (v k 432 1687) ≠ 3 := (fun hw => l3742 k hw s3719)
    have s3739 : (v k 432 1687) ≠ 2 := (fun hw => l3739 k hw s3719)
    have s484 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l484 k hw a3 s4850 s4852)
    have s2520 : (v k 108 422) ≠ 0 := (fun hw => l2520 k hw s484)
    have s4898 : (v k 144 562) ≠ 0 := (fun hw => l4898 k h hw a3)
    have s3085 : (v k 216 844) ≠ 2 := (fun hw => l3085 k hw a0 s2520)
    have s3089 : (v k 216 844) ≠ 3 := (fun hw => l3089 k hw a0 s2520)
    have s3726 : (v k 432 1686) ≠ 2 := (fun hw => l3726 k hw s3706 a0 s4898)
    have s3731 : (v k 432 1686) ≠ 3 := (fun hw => l3731 k hw s3706 a0 s4898)
    have s3757 : (v k 432 1688) ≠ 3 := (fun hw => l3757 k hw s3739 s3085)
    have s855 : (v k 216 844) = 0 := Classical.byContradiction (fun hw => l855 k hw a2 s3085 s3089)
    have s1254 : (v k 432 1686) = 0 := Classical.byContradiction (fun hw => l1254 k hw s3719 s3726 s3731)
    have s3745 : (v k 432 1688) ≠ 0 := (fun hw => l3745 k hw s855)
    have s3734 : (v k 432 1687) ≠ 0 := (fun hw => l3734 k hw s1254)
    have s1268 : (v k 432 1688) = 1 := Classical.byContradiction (fun hw => l1268 k s3745 hw a1 s3757)
    have s1261 : (v k 432 1687) = 1 := Classical.byContradiction (fun hw => l1261 k s3734 hw s3739 s3742)
    exact l3746 k s1268 s1261

private theorem l4983 (k : Nat) (h : Excluded k) : ((v k 648 2530) ≠ 0) → ((v k 648 2532) ≠ 0) → ((v k 1296 5064) ≠ 2) → ((v k 108 422) = 1) → False := by
    intro a0 a1 a2 a3
    have s4842 : (v k 1296 5063) ≠ 3 := (fun hw => l4842 k hw)
    have s4824 : (v k 1296 5064) ≠ 3 := (fun hw => l4824 k h hw)
    have s3365 : (v k 324 1266) ≠ 1 := (fun hw => l3365 k hw a3)
    have s3081 : (v k 216 844) ≠ 1 := (fun hw => l3081 k hw a3)
    have s4186 : (v k 648 2531) ≠ 1 := (fun hw => l4186 k hw a0)
    have s4188 : (v k 648 2531) ≠ 2 := (fun hw => l4188 k hw a0)
    have s4191 : (v k 648 2531) ≠ 3 := (fun hw => l4191 k hw a0)
    have s1527 : (v k 648 2531) = 0 := Classical.byContradiction (fun hw => l1527 k hw s4186 s4188 s4191)
    have s4205 : (v k 648 2532) ≠ 2 := (fun hw => l4205 k hw s4186 s3365 s3081)
    have s4210 : (v k 648 2532) ≠ 3 := (fun hw => l4210 k hw s4186 s3365 s3081)
    have s4587 : (v k 1296 5062) ≠ 0 := (fun hw => l4587 k hw s1527)
    have s1534 : (v k 648 2532) = 1 := Classical.byContradiction (fun hw => l1534 k a1 hw s4205 s4210)
    have s4602 : (v k 1296 5063) ≠ 1 := (fun hw => l4602 k hw s4587)
    have s4604 : (v k 1296 5063) ≠ 2 := (fun hw => l4604 k hw s4587)
    have s4614 : (v k 1296 5064) ≠ 1 := (fun hw => l4614 k hw s1534)
    have s1786 : (v k 1296 5063) = 0 := Classical.byContradiction (fun hw => l1786 k hw s4602 s4604 s4842)
    have s1793 : (v k 1296 5064) = 0 := Classical.byContradiction (fun hw => l1793 k hw s4614 a2 s4824)
    exact l4610 k s1793 s1786

private theorem l4984 (k : Nat) (h : Excluded k) : ((v k 216 843) ≠ 0) → ((v k 108 422) = 1) → ((v k 108 421) ≠ 1) → False := by
    intro a0 a1 a2
    have s4921 : (v k 648 2526) ≠ 1 := (fun hw => l4921 k h hw)
    have s4852 : (v k 108 421) ≠ 3 := (fun hw => l4852 k hw)
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4911 : (v k 648 2525) ≠ 0 := (fun hw => l4911 k h hw)
    have s4922 : (v k 648 2527) ≠ 2 := (fun hw => l4922 k h hw)
    have s4923 : (v k 648 2527) ≠ 3 := (fun hw => l4923 k h hw)
    have s4900 : (v k 216 841) ≠ 1 := (fun hw => l4900 k h hw)
    have s4920 : (v k 216 842) ≠ 0 := (fun hw => l4920 k h hw)
    have s4877 : (v k 216 842) ≠ 3 := (fun hw => l4877 k hw)
    have s3081 : (v k 216 844) ≠ 1 := (fun hw => l3081 k hw a1)
    have s3058 : (v k 216 842) ≠ 2 := (fun hw => l3058 k hw s4900 a2)
    have s841 : (v k 216 842) = 1 := Classical.byContradiction (fun hw => l841 k s4920 hw s3058 s4877)
    have s3066 : (v k 216 843) ≠ 1 := (fun hw => l3066 k hw s841)
    have s484 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l484 k hw a2 s4850 s4852)
    have s3323 : (v k 324 1263) ≠ 0 := (fun hw => l3323 k hw s484)
    have s4124 : (v k 648 2526) ≠ 2 := (fun hw => l4124 k hw s4911 s3323 s4920)
    have s4129 : (v k 648 2526) ≠ 3 := (fun hw => l4129 k hw s4911 s3323 s4920)
    have s1492 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l1492 k hw s4921 s4124 s4129)
    have s4132 : (v k 648 2527) ≠ 0 := (fun hw => l4132 k hw s1492)
    have s1499 : (v k 648 2527) = 1 := Classical.byContradiction (fun hw => l1499 k s4132 hw s4922 s4923)
    have s4144 : (v k 648 2528) ≠ 1 := (fun hw => l4144 k hw s1499)
    have s4168 : (v k 648 2529) ≠ 3 := (fun hw => l4168 k hw s4144 s3066)
    have s4164 : (v k 648 2529) ≠ 2 := (fun hw => l4164 k hw s4144 s3066)
    have s2520 : (v k 108 422) ≠ 0 := (fun hw => l2520 k hw s484)
    have s3085 : (v k 216 844) ≠ 2 := (fun hw => l3085 k hw a0 s2520)
    have s3089 : (v k 216 844) ≠ 3 := (fun hw => l3089 k hw a0 s2520)
    have s4982 : (v k 432 1688) = 2 := Classical.byContradiction (fun hw => l4982 k h a0 hw s3081 a2)
    have s855 : (v k 216 844) = 0 := Classical.byContradiction (fun hw => l855 k hw s3081 s3085 s3089)
    have s4619 : (v k 1296 5064) ≠ 2 := (fun hw => l4619 k hw s4982)
    have s4196 : (v k 648 2532) ≠ 0 := (fun hw => l4196 k hw s855)
    have s4983 : (v k 648 2530) = 0 := Classical.byContradiction (fun hw => l4983 k h hw s4196 s4619 a1)
    have s4170 : (v k 648 2529) ≠ 0 := (fun hw => l4170 k s4983 hw)
    have s4171 : (v k 324 1265) ≠ 0 := (fun hw => l4171 k s4983 hw)
    have s1513 : (v k 648 2529) = 1 := Classical.byContradiction (fun hw => l1513 k s4170 hw s4164 s4168)
    have s4849 : (v k 324 1264) = 0 := Classical.byContradiction (fun hw => l4849 k hw s4171)
    have s4160 : (v k 648 2528) = 0 := Classical.byContradiction (fun hw => l4160 k s1513 hw a0)
    exact l4143 k s4160 s4849

private theorem l4985 (k : Nat) : ((v k 36 140) ≠ 0) → ((v k 36 141) ≠ 0) → ((v k 36 141) ≠ 1) → ((v k 12 47) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2151 : (v k 36 141) ≠ 2 := (fun hw => l2151 k hw a0 a3)
    have s2155 : (v k 36 141) ≠ 3 := (fun hw => l2155 k hw a0 a3)
    exact l225 k a1 a2 s2151 s2155

private theorem l4986 (k : Nat) : ((v k 54 209) ≠ 0) → ((v k 108 418) ≠ 0) → ((v k 108 417) ≠ 0) → False := by
    intro a0 a1 a2
    have s2475 : (v k 108 418) ≠ 2 := (fun hw => l2475 k hw a2 a0)
    have s2479 : (v k 108 418) ≠ 3 := (fun hw => l2479 k hw a2 a0)
    have s463 : (v k 108 418) = 1 := Classical.byContradiction (fun hw => l463 k a1 hw s2475 s2479)
    exact l2472 k s463 a2 a0

private theorem l4987 (k : Nat) : ((v k 72 280) ≠ 0) → ((v k 72 281) ≠ 0) → False := by
    intro a0 a1
    have s4924 : (v k 72 281) ≠ 3 := (fun hw => l4924 k hw)
    have s2376 : (v k 72 281) ≠ 1 := (fun hw => l2376 k hw a0)
    have s2378 : (v k 72 281) ≠ 2 := (fun hw => l2378 k hw a0)
    exact l386 k a1 s2376 s2378 s4924

private theorem l4988 (k : Nat) (h : Excluded k) : ((v k 12 46) = 0) → ((v k 18 69) = 0) → False := by
    intro a0 a1
    have s4961 : (v k 18 67) ≠ 3 := (fun hw => l4961 k hw)
    have s4943 : (v k 36 137) ≠ 2 := (fun hw => l4943 k hw)
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4852 : (v k 108 421) ≠ 3 := (fun hw => l4852 k hw)
    have s1975 : (v k 6 23) ≠ 0 := (fun hw => l1975 k a1 hw)
    have s4962 : (v k 6 22) = 0 := Classical.byContradiction (fun hw => l4962 k hw s1975)
    have s2 : (v k 6 22) ≠ 1 := (fun hw => l2 k s4962 hw)
    have s1917 : (v k 6 23) ≠ 2 := (fun hw => l1917 k hw s2)
    have s1920 : (v k 6 23) ≠ 3 := (fun hw => l1920 k hw s2)
    have s8 : (v k 6 23) = 1 := Classical.byContradiction (fun hw => l8 k s1975 hw s1917 s1920)
    have s1925 : (v k 12 46) ≠ 1 := (fun hw => l1925 k hw s8)
    have s1944 : (v k 12 47) ≠ 3 := (fun hw => l1944 k hw s1925)
    have s1941 : (v k 12 47) ≠ 2 := (fun hw => l1941 k hw s1925)
    have s1948 : (v k 18 66) ≠ 0 := (fun hw => l1948 k hw s4962)
    have s1966 : (v k 18 67) ≠ 1 := (fun hw => l1966 k hw s1948)
    have s1968 : (v k 18 67) ≠ 2 := (fun hw => l1968 k hw s1948)
    have s85 : (v k 18 67) = 0 := Classical.byContradiction (fun hw => l85 k hw s1966 s1968 s4961)
    have s2065 : (v k 36 134) ≠ 0 := (fun hw => l2065 k hw s85)
    have s2117 : (v k 36 138) ≠ 0 := (fun hw => l2117 k hw a1)
    have s2141 : (v k 36 139) ≠ 3 := (fun hw => l2141 k hw s2117)
    have s2138 : (v k 36 139) ≠ 2 := (fun hw => l2138 k hw s2117)
    have s2136 : (v k 36 139) ≠ 1 := (fun hw => l2136 k hw s2117)
    have s211 : (v k 36 139) = 0 := Classical.byContradiction (fun hw => l211 k hw s2136 s2138 s2141)
    have s2455 : (v k 108 417) ≠ 0 := (fun hw => l2455 k hw s211)
    have s101 : (v k 18 69) ≠ 2 := (fun hw => l101 k a1 hw)
    have s100 : (v k 18 69) ≠ 1 := (fun hw => l100 k a1 hw)
    have s45 : (v k 12 46) ≠ 2 := (fun hw => l45 k a0 hw)
    have s1922 : (v k 12 45) ≠ 0 := (fun hw => l1922 k a0 hw)
    have s1936 : (v k 12 47) ≠ 0 := (fun hw => l1936 k hw a0)
    have s2133 : (v k 36 138) ≠ 3 := (fun hw => l2133 k hw s4943 s101 s45)
    have s4959 : (v k 36 135) ≠ 3 := (fun hw => l4959 k hw s1922)
    have s2082 : (v k 36 135) ≠ 1 := (fun hw => l2082 k hw s2065 s1922)
    have s2085 : (v k 36 135) ≠ 2 := (fun hw => l2085 k hw s2065 s1922)
    have s50 : (v k 12 47) = 1 := Classical.byContradiction (fun hw => l50 k s1936 hw s1941 s1944)
    have s183 : (v k 36 135) = 0 := Classical.byContradiction (fun hw => l183 k hw s2082 s2085 s4959)
    have s2147 : (v k 36 141) ≠ 1 := (fun hw => l2147 k hw s50)
    have s2092 : (v k 36 136) ≠ 0 := (fun hw => l2092 k hw s183)
    have s2108 : (v k 36 137) ≠ 1 := (fun hw => l2108 k hw s2092)
    have s4948 : (v k 36 137) = 0 := Classical.byContradiction (fun hw => l4948 k s2092 hw)
    have s2127 : (v k 36 138) ≠ 2 := (fun hw => l2127 k hw s2108 s100 s1925)
    have s2295 : (v k 72 274) ≠ 0 := (fun hw => l2295 k hw s4948)
    have s204 : (v k 36 138) = 1 := Classical.byContradiction (fun hw => l204 k s2117 hw s2127 s2133)
    have s4947 : (v k 72 275) = 0 := Classical.byContradiction (fun hw => l4947 k s2295 hw)
    have s2322 : (v k 72 276) ≠ 1 := (fun hw => l2322 k hw s204)
    have s2318 : (v k 72 276) ≠ 0 := (fun hw => l2318 k hw s4947)
    have s2341 : (v k 72 277) ≠ 2 := (fun hw => l2341 k hw s2322)
    have s2344 : (v k 72 277) ≠ 3 := (fun hw => l2344 k hw s2322)
    have s2338 : (v k 72 277) ≠ 1 := (fun hw => l2338 k hw s2318)
    have s358 : (v k 72 277) = 0 := Classical.byContradiction (fun hw => l358 k hw s2338 s2341 s2344)
    have s4952 : (v k 108 418) ≠ 0 := (fun hw => l4952 k h s358 hw)
    have s4926 : (v k 108 419) = 0 := Classical.byContradiction (fun hw => l4926 k s4952 hw)
    have s2492 : (v k 108 420) ≠ 0 := (fun hw => l2492 k hw s4926)
    have s2512 : (v k 108 421) ≠ 1 := (fun hw => l2512 k hw s2492)
    have s484 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l484 k hw s2512 s4850 s4852)
    have s2520 : (v k 108 422) ≠ 0 := (fun hw => l2520 k hw s484)
    have s4986 : (v k 54 209) = 0 := Classical.byContradiction (fun hw => l4986 k hw s4952 s2455)
    have s2238 : (v k 54 210) ≠ 0 := (fun hw => l2238 k hw s4986)
    have s2258 : (v k 54 211) ≠ 1 := (fun hw => l2258 k hw s2238)
    have s2260 : (v k 54 211) ≠ 2 := (fun hw => l2260 k hw s2238)
    have s2263 : (v k 54 211) ≠ 3 := (fun hw => l2263 k hw s2238)
    have s2528 : (v k 108 422) ≠ 2 := (fun hw => l2528 k hw s2512 s2258)
    have s2532 : (v k 108 422) ≠ 3 := (fun hw => l2532 k hw s2512 s2258)
    have s309 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l309 k hw s2258 s2260 s2263)
    have s491 : (v k 108 422) = 1 := Classical.byContradiction (fun hw => l491 k s2520 hw s2528 s2532)
    have s2266 : (v k 54 212) ≠ 0 := (fun hw => l2266 k hw s309)
    have s4984 : (v k 216 843) = 0 := Classical.byContradiction (fun hw => l4984 k h hw s491 s2512)
    have s3065 : (v k 72 281) ≠ 0 := (fun hw => l3065 k s4984 hw)
    have s4987 : (v k 72 280) = 0 := Classical.byContradiction (fun hw => l4987 k hw s3065)
    have s2361 : (v k 36 140) ≠ 0 := (fun hw => l2361 k s4987 hw)
    have s4985 : (v k 36 141) = 0 := Classical.byContradiction (fun hw => l4985 k s2361 hw s2147 s1936)
    have s2385 : (v k 72 282) ≠ 0 := (fun hw => l2385 k hw s4985)
    have s2535 : (v k 108 423) ≠ 0 := (fun hw => l2535 k hw s4985)
    have s2404 : (v k 72 283) ≠ 1 := (fun hw => l2404 k hw s2385)
    have s2406 : (v k 72 283) ≠ 2 := (fun hw => l2406 k hw s2385)
    have s2409 : (v k 72 283) ≠ 3 := (fun hw => l2409 k hw s2385)
    have s2552 : (v k 108 424) ≠ 1 := (fun hw => l2552 k hw s2535 s2266)
    have s2555 : (v k 108 424) ≠ 2 := (fun hw => l2555 k hw s2535 s2266)
    have s2559 : (v k 108 424) ≠ 3 := (fun hw => l2559 k hw s2535 s2266)
    have s400 : (v k 72 283) = 0 := Classical.byContradiction (fun hw => l400 k hw s2404 s2406 s2409)
    have s505 : (v k 108 424) = 0 := Classical.byContradiction (fun hw => l505 k hw s2552 s2555 s2559)
    have s3135 : (v k 216 849) ≠ 0 := (fun hw => l3135 k hw s400)
    have s2562 : (v k 108 425) ≠ 0 := (fun hw => l2562 k hw s505)
    exact l4976 k h s2562 s3135

private theorem l4989 (k : Nat) : ((v k 108 424) = 3) → ((v k 108 423) ≠ 2) → ((v k 108 423) ≠ 1) → False := by
    intro a0 a1 a2
    have s2560 : (v k 54 212) = 1 := Classical.byContradiction (fun hw => l2560 k a0 a2 hw)
    have s2561 : (v k 54 212) = 2 := Classical.byContradiction (fun hw => l2561 k a0 a1 hw)
    exact l320 k s2560 s2561

private theorem l4990 (k : Nat) : ((v k 12 46) = 3) → ((v k 6 23) ≠ 0) → False := by
    intro a0 a1
    have s4962 : (v k 6 22) = 0 := Classical.byContradiction (fun hw => l4962 k hw a1)
    have s2 : (v k 6 22) ≠ 1 := (fun hw => l2 k s4962 hw)
    have s1917 : (v k 6 23) ≠ 2 := (fun hw => l1917 k hw s2)
    have s1933 : (v k 12 45) = 0 := Classical.byContradiction (fun hw => l1933 k a0 hw a1)
    have s1935 : (v k 12 45) = 2 := Classical.byContradiction (fun hw => l1935 k a0 hw s1917)
    exact l38 k s1933 s1935

private theorem l4993 (k : Nat) (h : Excluded k) : ((v k 648 2549) ≠ 0) → ((v k 1296 5100) ≠ 2) → ((v k 648 2550) ≠ 1) → ((v k 324 1275) ≠ 0) → ((v k 1296 5097) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4963 : (v k 216 850) ≠ 0 := (fun hw => l4963 k h hw)
    have s4837 : (v k 1296 5099) ≠ 3 := (fun hw => l4837 k hw)
    have s4825 : (v k 1296 5100) ≠ 3 := (fun hw => l4825 k h hw)
    have s4274 : (v k 648 2550) ≠ 2 := (fun hw => l4274 k hw a0 a3 s4963)
    have s4646 : (v k 1296 5098) ≠ 1 := (fun hw => l4646 k hw a4 a0)
    have s4649 : (v k 1296 5098) ≠ 2 := (fun hw => l4649 k hw a4 a0)
    have s4653 : (v k 1296 5098) ≠ 3 := (fun hw => l4653 k hw a4 a0)
    have s4279 : (v k 648 2550) ≠ 3 := (fun hw => l4279 k hw a0 a3 s4963)
    have s4661 : (v k 1296 5099) ≠ 2 := (fun hw => l4661 k hw s4646)
    have s1814 : (v k 1296 5098) = 0 := Classical.byContradiction (fun hw => l1814 k hw s4646 s4649 s4653)
    have s1576 : (v k 648 2550) = 0 := Classical.byContradiction (fun hw => l1576 k hw a2 s4274 s4279)
    have s4656 : (v k 1296 5099) ≠ 0 := (fun hw => l4656 k hw s1814)
    have s4667 : (v k 1296 5100) ≠ 0 := (fun hw => l4667 k hw s1576)
    have s1821 : (v k 1296 5099) = 1 := Classical.byContradiction (fun hw => l1821 k s4656 hw s4661 s4837)
    have s1828 : (v k 1296 5100) = 1 := Classical.byContradiction (fun hw => l1828 k s4667 hw a1 s4825)
    exact l4669 k s1828 s1821

private theorem l4994 (k : Nat) : ((v k 324 1274) ≠ 0) → ((v k 648 2548) ≠ 0) → ((v k 648 2547) ≠ 0) → False := by
    intro a0 a1 a2
    have s4244 : (v k 648 2548) ≠ 1 := (fun hw => l4244 k hw a2 a0)
    have s4247 : (v k 648 2548) ≠ 2 := (fun hw => l4247 k hw a2 a0)
    have s4251 : (v k 648 2548) ≠ 3 := (fun hw => l4251 k hw a2 a0)
    exact l1562 k a1 s4244 s4247 s4251

private theorem l4995 (k : Nat) : ((v k 324 1273) = 2) → False := by
    intro a0
    have s3400 : (v k 324 1272) = 0 := Classical.byContradiction (fun hw => l3400 k a0 hw)
    have s3401 : (v k 324 1272) = 1 := Classical.byContradiction (fun hw => l3401 k a0 hw)
    exact l1059 k s3400 s3401

private theorem l4996 (k : Nat) : ((v k 162 636) ≠ 0) → ((v k 162 637) ≠ 0) → False := by
    intro a0 a1
    have s2892 : (v k 162 637) ≠ 1 := (fun hw => l2892 k hw a0)
    have s2894 : (v k 162 637) ≠ 2 := (fun hw => l2894 k hw a0)
    have s2897 : (v k 162 637) ≠ 3 := (fun hw => l2897 k hw a0)
    exact l729 k a1 s2892 s2894 s2897

private theorem l4997 (k : Nat) : ((v k 324 1274) = 0) → False := by
    intro a0
    have s4995 : (v k 324 1273) ≠ 2 := (fun hw => l4995 k hw)
    have s3406 : (v k 324 1273) ≠ 0 := (fun hw => l3406 k a0 hw)
    have s3407 : (v k 162 637) ≠ 0 := (fun hw => l3407 k a0 hw)
    have s4996 : (v k 162 636) = 0 := Classical.byContradiction (fun hw => l4996 k hw s3407)
    have s3379 : (v k 324 1272) ≠ 0 := (fun hw => l3379 k hw s4996)
    have s3398 : (v k 324 1273) ≠ 1 := (fun hw => l3398 k hw s3379)
    have s3403 : (v k 324 1273) ≠ 3 := (fun hw => l3403 k hw s3379)
    exact l1065 k s3406 s3398 s4995 s3403

private theorem l4998 (k : Nat) (h : Excluded k) : ((v k 108 425) = 0) → ((v k 648 2550) ≠ 1) → ((v k 648 2549) ≠ 0) → ((v k 1296 5097) ≠ 0) → ((v k 432 1700) ≠ 0) → ((v k 432 1699) ≠ 2) → ((v k 216 849) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s4963 : (v k 216 850) ≠ 0 := (fun hw => l4963 k h hw)
    have s513 : (v k 108 425) ≠ 1 := (fun hw => l513 k a0 hw)
    have s3421 : (v k 324 1275) ≠ 0 := (fun hw => l3421 k hw a0)
    have s3156 : (v k 216 850) ≠ 2 := (fun hw => l3156 k hw a6 s513)
    have s3160 : (v k 216 850) ≠ 3 := (fun hw => l3160 k hw a6 s513)
    have s4993 : (v k 1296 5100) = 2 := Classical.byContradiction (fun hw => l4993 k h a2 hw a1 s3421 a3)
    have s897 : (v k 216 850) = 1 := Classical.byContradiction (fun hw => l897 k s4963 hw s3156 s3160)
    have s3837 : (v k 432 1700) ≠ 3 := (fun hw => l3837 k hw a5 s3156)
    have s4675 : (v k 432 1700) ≠ 2 := (fun hw => l4675 k s4993 hw)
    have s3827 : (v k 432 1700) ≠ 1 := (fun hw => l3827 k hw s897)
    exact l1317 k a4 s3827 s4675 s3837

private theorem l4999 (k : Nat) : ((v k 108 422) ≠ 0) → ((v k 108 423) ≠ 0) → ((v k 36 141) ≠ 0) → False := by
    intro a0 a1 a2
    have s2538 : (v k 108 423) ≠ 1 := (fun hw => l2538 k hw a0 a2)
    have s2541 : (v k 108 423) ≠ 2 := (fun hw => l2541 k hw a0 a2)
    have s2545 : (v k 108 423) ≠ 3 := (fun hw => l2545 k hw a0 a2)
    exact l498 k a1 s2538 s2541 s2545

private theorem l5000 (k : Nat) : ((v k 108 422) = 0) → False := by
    intro a0
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4852 : (v k 108 421) ≠ 3 := (fun hw => l4852 k hw)
    have s2520 : (v k 108 421) ≠ 0 := (fun hw => l2520 k a0 hw)
    have s2521 : (v k 54 211) ≠ 0 := (fun hw => l2521 k a0 hw)
    have s484 : (v k 108 421) = 1 := Classical.byContradiction (fun hw => l484 k s2520 hw s4850 s4852)
    have s2512 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2512 k s484 hw)
    have s2493 : (v k 54 210) ≠ 0 := (fun hw => l2493 k s2512 hw)
    have s2258 : (v k 54 211) ≠ 1 := (fun hw => l2258 k hw s2493)
    have s2260 : (v k 54 211) ≠ 2 := (fun hw => l2260 k hw s2493)
    have s2263 : (v k 54 211) ≠ 3 := (fun hw => l2263 k hw s2493)
    exact l309 k s2521 s2258 s2260 s2263

private theorem l5001 (k : Nat) (h : Excluded k) : ((v k 432 1699) = 0) → ((v k 648 2549) ≠ 0) → ((v k 12 47) = 0) → False := by
    intro a0 a1 a2
    have s4930 : (v k 216 847) ≠ 2 := (fun hw => l4930 k hw)
    have s4891 : (v k 216 847) ≠ 3 := (fun hw => l4891 k hw)
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4963 : (v k 216 850) ≠ 0 := (fun hw => l4963 k h hw)
    have s4876 : (v k 144 565) ≠ 2 := (fun hw => l4876 k hw)
    have s4878 : (v k 144 565) ≠ 3 := (fun hw => l4878 k hw)
    have s2145 : (v k 36 141) ≠ 0 := (fun hw => l2145 k hw a2)
    have s4999 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l4999 k s5000 hw s2145)
    have s2548 : (v k 108 424) ≠ 0 := (fun hw => l2548 k hw s4999)
    have s2564 : (v k 108 425) ≠ 1 := (fun hw => l2564 k hw s2548)
    have s4918 : (v k 108 425) = 0 := Classical.byContradiction (fun hw => l4918 k s2564 hw)
    have s3421 : (v k 324 1275) ≠ 0 := (fun hw => l3421 k hw s4918)
    have s4270 : (v k 648 2550) ≠ 1 := (fun hw => l4270 k hw a1 s3421 s4963)
    have s3093 : (v k 216 846) ≠ 0 := (fun hw => l3093 k hw s4999)
    have s3112 : (v k 216 847) ≠ 1 := (fun hw => l3112 k hw s3093)
    have s876 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l876 k hw s3112 s4930 s4891)
    have s3120 : (v k 216 848) ≠ 0 := (fun hw => l3120 k hw s876)
    have s2041 : (v k 24 94) ≠ 0 := (fun hw => l2041 k hw a2)
    have s1312 : (v k 432 1699) ≠ 2 := (fun hw => l1312 k a0 hw)
    have s3814 : (v k 432 1698) ≠ 0 := (fun hw => l3814 k a0 hw)
    have s3824 : (v k 432 1700) ≠ 0 := (fun hw => l3824 k hw a0)
    have s4629 : (v k 1296 5097) ≠ 0 := (fun hw => l4629 k hw a0)
    have s4998 : (v k 216 849) = 1 := Classical.byContradiction (fun hw => l4998 k h s4918 s4270 a1 s4629 s3824 s1312 hw)
    have s891 : (v k 216 849) ≠ 0 := (fun hw => l891 k hw s4998)
    have s3138 : (v k 72 283) = 0 := Classical.byContradiction (fun hw => l3138 k s4998 s3120 hw)
    have s4873 : (v k 144 565) ≠ 0 := (fun hw => l4873 k hw s3814 s3120 s891)
    have s2402 : (v k 72 282) ≠ 0 := (fun hw => l2402 k s3138 hw)
    have s624 : (v k 144 565) = 1 := Classical.byContradiction (fun hw => l624 k s4873 hw s4876 s4878)
    have s2742 : (v k 144 564) = 0 := Classical.byContradiction (fun hw => l2742 k s624 hw)
    have s2722 : (v k 144 563) ≠ 0 := (fun hw => l2722 k s2742 hw)
    have s4880 : (v k 144 562) = 0 := Classical.byContradiction (fun hw => l4880 k hw s2722)
    have s2699 : (v k 72 281) ≠ 0 := (fun hw => l2699 k s4880 hw)
    have s2390 : (v k 72 282) ≠ 1 := (fun hw => l2390 k hw s2699 s2145 s2041)
    have s2394 : (v k 72 282) ≠ 2 := (fun hw => l2394 k hw s2699 s2145 s2041)
    have s2399 : (v k 72 282) ≠ 3 := (fun hw => l2399 k hw s2699 s2145 s2041)
    exact l393 k s2402 s2390 s2394 s2399

private theorem l5002 (k : Nat) : ((v k 432 1698) ≠ 0) → ((v k 432 1699) ≠ 0) → False := by
    intro a0 a1
    have s3816 : (v k 432 1699) ≠ 1 := (fun hw => l3816 k hw a0)
    have s3818 : (v k 432 1699) ≠ 2 := (fun hw => l3818 k hw a0)
    have s3821 : (v k 432 1699) ≠ 3 := (fun hw => l3821 k hw a0)
    exact l1310 k a1 s3816 s3818 s3821

private theorem l5003 (k : Nat) : ((v k 72 281) ≠ 0) → ((v k 72 282) ≠ 0) → ((v k 12 47) = 0) → False := by
    intro a0 a1 a2
    have s2145 : (v k 36 141) ≠ 0 := (fun hw => l2145 k hw a2)
    have s2041 : (v k 24 94) ≠ 0 := (fun hw => l2041 k hw a2)
    have s2390 : (v k 72 282) ≠ 1 := (fun hw => l2390 k hw a0 s2145 s2041)
    have s2394 : (v k 72 282) ≠ 2 := (fun hw => l2394 k hw a0 s2145 s2041)
    have s2399 : (v k 72 282) ≠ 3 := (fun hw => l2399 k hw a0 s2145 s2041)
    exact l393 k a1 s2390 s2394 s2399

private theorem l5010 (k : Nat) : ((v k 24 93) ≠ 1) → ((v k 24 94) ≠ 1) → ((v k 12 46) ≠ 0) → False := by
    intro a0 a1 a2
    have s4956 : (v k 12 47) = 0 := Classical.byContradiction (fun hw => l4956 k a2 hw)
    have s2041 : (v k 24 94) ≠ 0 := (fun hw => l2041 k hw s4956)
    have s1938 : (v k 12 47) ≠ 1 := (fun hw => l1938 k hw a2)
    have s2048 : (v k 24 94) ≠ 2 := (fun hw => l2048 k hw a0 s1938)
    have s2052 : (v k 24 94) ≠ 3 := (fun hw => l2052 k hw a0 s1938)
    exact l141 k s2041 a1 s2048 s2052

private theorem l5011 (k : Nat) (h : Excluded k) : ((v k 24 92) = 3) → ((v k 18 69) = 0) → False := by
    intro a0 a1
    have s4988 : (v k 12 46) ≠ 0 := (fun hw => l4988 k h hw a1)
    have s1975 : (v k 6 23) ≠ 0 := (fun hw => l1975 k a1 hw)
    have s4962 : (v k 6 22) = 0 := Classical.byContradiction (fun hw => l4962 k hw s1975)
    have s2 : (v k 6 22) ≠ 1 := (fun hw => l2 k s4962 hw)
    have s1917 : (v k 6 23) ≠ 2 := (fun hw => l1917 k hw s2)
    have s1920 : (v k 6 23) ≠ 3 := (fun hw => l1920 k hw s2)
    have s8 : (v k 6 23) = 1 := Classical.byContradiction (fun hw => l8 k s1975 hw s1917 s1920)
    have s1925 : (v k 12 46) ≠ 1 := (fun hw => l1925 k hw s8)
    have s2023 : (v k 24 91) = 0 := Classical.byContradiction (fun hw => l2023 k a0 hw s4988)
    have s2024 : (v k 24 91) = 1 := Classical.byContradiction (fun hw => l2024 k a0 hw s1925)
    exact l121 k s2023 s2024

private theorem l5015 (k : Nat) (h : Excluded k) : ((v k 648 2562) = 0) → ((v k 432 1708) ≠ 0) → ((v k 432 1708) ≠ 1) → False := by
    intro a0 a1 a2
    have s4723 : (v k 1296 5124) ≠ 0 := (fun hw => l4723 k hw a0)
    exact l4835 k h a0 s4723 a2 a1

private theorem l5017 (k : Nat) : ((v k 36 142) = 2) → ((v k 72 284) ≠ 0) → ((v k 72 283) ≠ 1) → ((v k 72 285) ≠ 2) → ((v k 72 285) ≠ 0) → ((v k 24 95) ≠ 2) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s236 : (v k 36 142) ≠ 1 := (fun hw => l236 k hw a0)
    have s2418 : (v k 72 284) ≠ 2 := (fun hw => l2418 k hw a0)
    have s2424 : (v k 72 284) ≠ 3 := (fun hw => l2424 k hw a2 s236)
    have s2439 : (v k 72 285) ≠ 3 := (fun hw => l2439 k hw s2418 a5)
    have s407 : (v k 72 284) = 1 := Classical.byContradiction (fun hw => l407 k a1 hw s2418 s2424)
    have s414 : (v k 72 285) = 1 := Classical.byContradiction (fun hw => l414 k a4 hw a3 s2439)
    exact l2428 k s414 s407

private theorem l5018 (k : Nat) : ((v k 72 284) ≠ 2) → ((v k 72 284) ≠ 3) → ((v k 72 284) ≠ 0) → ((v k 72 285) ≠ 2) → ((v k 72 285) ≠ 0) → ((v k 24 95) ≠ 2) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s2439 : (v k 72 285) ≠ 3 := (fun hw => l2439 k hw a0 a5)
    have s407 : (v k 72 284) = 1 := Classical.byContradiction (fun hw => l407 k a2 hw a0 a1)
    have s414 : (v k 72 285) = 1 := Classical.byContradiction (fun hw => l414 k a4 hw a3 s2439)
    exact l2428 k s414 s407

private theorem l5019 (k : Nat) (h : Excluded k) : ((v k 648 2561) ≠ 0) → ((v k 648 2562) ≠ 0) → ((v k 108 426) ≠ 0) → False := by
    intro a0 a1 a2
    have s4969 : (v k 216 853) ≠ 1 := (fun hw => l4969 k h hw)
    have s4973 : (v k 216 854) ≠ 0 := (fun hw => l4973 k h hw)
    have s2597 : (v k 108 427) ≠ 3 := (fun hw => l2597 k hw a2)
    have s2594 : (v k 108 427) ≠ 2 := (fun hw => l2594 k hw a2)
    have s2592 : (v k 108 427) ≠ 1 := (fun hw => l2592 k hw a2)
    have s526 : (v k 108 427) = 0 := Classical.byContradiction (fun hw => l526 k hw s2592 s2594 s2597)
    have s3501 : (v k 324 1281) ≠ 0 := (fun hw => l3501 k hw s526)
    have s4895 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4895 k s4969 s2592 hw s4973)
    have s4325 : (v k 648 2562) ≠ 1 := (fun hw => l4325 k hw s4895)
    have s4330 : (v k 648 2562) ≠ 2 := (fun hw => l4330 k hw a0 s3501 s4973)
    have s4335 : (v k 648 2562) ≠ 3 := (fun hw => l4335 k hw a0 s3501 s4973)
    exact l1611 k a1 s4325 s4330 s4335

private theorem l5020 (k : Nat) (h : Excluded k) : ((v k 324 1280) ≠ 0) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1
    have s4974 : (v k 648 2559) ≠ 0 := (fun hw => l4974 k h hw)
    have s4300 : (v k 648 2560) ≠ 1 := (fun hw => l4300 k hw s4974 a0)
    have s4303 : (v k 648 2560) ≠ 2 := (fun hw => l4303 k hw s4974 a0)
    have s4307 : (v k 648 2560) ≠ 3 := (fun hw => l4307 k hw s4974 a0)
    exact l1597 k a1 s4300 s4303 s4307

private theorem l5021 (k : Nat) : ((v k 324 1278) = 0) → ((v k 162 639) ≠ 1) → ((v k 324 1277) ≠ 3) → ((v k 324 1277) ≠ 2) → ((v k 54 213) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s3458 : (v k 324 1277) ≠ 0 := (fun hw => l3458 k a0 hw)
    have s3459 : (v k 162 639) ≠ 0 := (fun hw => l3459 k a0 hw)
    have s1093 : (v k 324 1277) = 1 := Classical.byContradiction (fun hw => l1093 k s3458 hw a3 a2)
    have s3450 : (v k 324 1276) = 0 := Classical.byContradiction (fun hw => l3450 k s1093 hw)
    have s3435 : (v k 162 638) ≠ 0 := (fun hw => l3435 k s3450 hw)
    have s2907 : (v k 162 639) ≠ 2 := (fun hw => l2907 k hw s3435 a4)
    have s2911 : (v k 162 639) ≠ 3 := (fun hw => l2911 k hw s3435 a4)
    exact l743 k s3459 a1 s2907 s2911

private theorem l5022 (k : Nat) : ((v k 72 279) ≠ 0) → ((v k 72 280) ≠ 2) → ((v k 72 280) ≠ 0) → ((v k 36 140) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2364 : (v k 72 280) ≠ 1 := (fun hw => l2364 k hw a0 a3)
    have s2371 : (v k 72 280) ≠ 3 := (fun hw => l2371 k hw a0 a3)
    exact l379 k a2 s2364 a1 s2371

private theorem l5023 (k : Nat) (h : Excluded k) : ((v k 648 2512) ≠ 0) → ((v k 1296 5028) ≠ 2) → ((v k 648 2514) ≠ 0) → ((v k 108 419) = 1) → False := by
    intro a0 a1 a2 a3
    have s4859 : (v k 1296 5027) ≠ 3 := (fun hw => l4859 k hw)
    have s4821 : (v k 1296 5028) ≠ 3 := (fun hw => l4821 k h hw)
    have s3269 : (v k 324 1257) ≠ 1 := (fun hw => l3269 k hw a3)
    have s3011 : (v k 216 838) ≠ 1 := (fun hw => l3011 k hw a3)
    have s4008 : (v k 648 2513) ≠ 1 := (fun hw => l4008 k hw a0)
    have s4010 : (v k 648 2513) ≠ 2 := (fun hw => l4010 k hw a0)
    have s4013 : (v k 648 2513) ≠ 3 := (fun hw => l4013 k hw a0)
    have s1429 : (v k 648 2513) = 0 := Classical.byContradiction (fun hw => l1429 k hw s4008 s4010 s4013)
    have s4027 : (v k 648 2514) ≠ 2 := (fun hw => l4027 k hw s4008 s3269 s3011)
    have s4032 : (v k 648 2514) ≠ 3 := (fun hw => l4032 k hw s4008 s3269 s3011)
    have s4433 : (v k 1296 5026) ≠ 0 := (fun hw => l4433 k hw s1429)
    have s1436 : (v k 648 2514) = 1 := Classical.byContradiction (fun hw => l1436 k a2 hw s4027 s4032)
    have s4448 : (v k 1296 5027) ≠ 1 := (fun hw => l4448 k hw s4433)
    have s4450 : (v k 1296 5027) ≠ 2 := (fun hw => l4450 k hw s4433)
    have s4460 : (v k 1296 5028) ≠ 1 := (fun hw => l4460 k hw s1436)
    have s1688 : (v k 1296 5027) = 0 := Classical.byContradiction (fun hw => l1688 k hw s4448 s4450 s4859)
    have s1695 : (v k 1296 5028) = 0 := Classical.byContradiction (fun hw => l1695 k hw s4460 a1 s4821)
    exact l4456 k s1695 s1688

private theorem l5024 (k : Nat) : ((v k 648 2510) = 0) → ((v k 648 2508) ≠ 1) → False := by
    intro a0 a1
    have s3962 : (v k 648 2509) ≠ 3 := (fun hw => l3962 k hw a1)
    have s3959 : (v k 648 2509) ≠ 2 := (fun hw => l3959 k hw a1)
    have s3964 : (v k 648 2509) ≠ 0 := (fun hw => l3964 k a0 hw)
    have s3965 : (v k 324 1255) ≠ 0 := (fun hw => l3965 k a0 hw)
    have s1401 : (v k 648 2509) = 1 := Classical.byContradiction (fun hw => l1401 k s3964 hw s3959 s3962)
    have s3956 : (v k 648 2508) = 0 := Classical.byContradiction (fun hw => l3956 k s1401 hw)
    have s3937 : (v k 324 1254) ≠ 0 := (fun hw => l3937 k s3956 hw)
    have s3258 : (v k 324 1255) ≠ 1 := (fun hw => l3258 k hw s3937)
    have s3260 : (v k 324 1255) ≠ 2 := (fun hw => l3260 k hw s3937)
    have s3263 : (v k 324 1255) ≠ 3 := (fun hw => l3263 k hw s3937)
    exact l974 k s3965 s3258 s3260 s3263

private theorem l5025 (k : Nat) : ((v k 432 1673) ≠ 0) → ((v k 432 1674) ≠ 2) → ((v k 144 558) ≠ 0) → ((v k 432 1676) ≠ 2) → ((v k 432 1676) ≠ 0) → ((v k 216 838) ≠ 2) → ((v k 216 837) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s3621 : (v k 432 1675) ≠ 3 := (fun hw => l3621 k hw a1)
    have s3600 : (v k 432 1674) ≠ 1 := (fun hw => l3600 k hw a0 a6 a2)
    have s3609 : (v k 432 1674) ≠ 3 := (fun hw => l3609 k hw a0 a6 a2)
    have s3617 : (v k 432 1675) ≠ 2 := (fun hw => l3617 k hw s3600)
    have s1184 : (v k 432 1674) = 0 := Classical.byContradiction (fun hw => l1184 k hw s3600 a1 s3609)
    have s3635 : (v k 432 1676) ≠ 3 := (fun hw => l3635 k hw s3617 a5)
    have s3612 : (v k 432 1675) ≠ 0 := (fun hw => l3612 k hw s1184)
    have s1198 : (v k 432 1676) = 1 := Classical.byContradiction (fun hw => l1198 k a4 hw a3 s3635)
    have s1191 : (v k 432 1675) = 1 := Classical.byContradiction (fun hw => l1191 k s3612 hw s3617 s3621)
    exact l3624 k s1198 s1191

private theorem l5028 (k : Nat) (h : Excluded k) : ((v k 48 186) ≠ 0) → ((v k 48 187) ≠ 3) → ((v k 48 189) ≠ 1) → ((v k 48 189) ≠ 0) → ((v k 72 276) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4949 : (v k 18 69) = 0 := Classical.byContradiction (fun hw => l4949 k hw a4)
    have s4988 : (v k 12 46) ≠ 0 := (fun hw => l4988 k h hw s4949)
    have s5011 : (v k 24 92) ≠ 3 := (fun hw => l5011 k h hw s4949)
    have s2320 : (v k 24 92) ≠ 0 := (fun hw => l2320 k a4 hw)
    have s1975 : (v k 6 23) ≠ 0 := (fun hw => l1975 k s4949 hw)
    have s4990 : (v k 12 46) ≠ 3 := (fun hw => l4990 k hw s1975)
    have s4962 : (v k 6 22) = 0 := Classical.byContradiction (fun hw => l4962 k hw s1975)
    have s2 : (v k 6 22) ≠ 1 := (fun hw => l2 k s4962 hw)
    have s1917 : (v k 6 23) ≠ 2 := (fun hw => l1917 k hw s2)
    have s1920 : (v k 6 23) ≠ 3 := (fun hw => l1920 k hw s2)
    have s8 : (v k 6 23) = 1 := Classical.byContradiction (fun hw => l8 k s1975 hw s1917 s1920)
    have s1925 : (v k 12 46) ≠ 1 := (fun hw => l1925 k hw s8)
    have s43 : (v k 12 46) = 2 := Classical.byContradiction (fun hw => l43 k s4988 s1925 hw s4990)
    have s2018 : (v k 24 92) ≠ 2 := (fun hw => l2018 k hw s43)
    have s127 : (v k 24 92) = 1 := Classical.byContradiction (fun hw => l127 k s2320 hw s2018 s5011)
    have s2028 : (v k 24 93) ≠ 1 := (fun hw => l2028 k hw s127)
    have s5010 : (v k 24 94) = 1 := Classical.byContradiction (fun hw => l5010 k s2028 hw s4988)
    have s2189 : (v k 48 188) ≠ 1 := (fun hw => l2189 k hw s5010)
    have s1938 : (v k 12 47) ≠ 1 := (fun hw => l1938 k hw s4988)
    have s2048 : (v k 24 94) ≠ 2 := (fun hw => l2048 k hw s2028 s1938)
    have s2178 : (v k 48 187) ≠ 1 := (fun hw => l2178 k hw a0)
    have s2180 : (v k 48 187) ≠ 2 := (fun hw => l2180 k hw a0)
    have s260 : (v k 48 187) = 0 := Classical.byContradiction (fun hw => l260 k hw s2178 s2180 a1)
    have s2199 : (v k 48 188) ≠ 3 := (fun hw => l2199 k hw s2180 s2048)
    have s2186 : (v k 48 188) ≠ 0 := (fun hw => l2186 k hw s260)
    have s267 : (v k 48 188) = 2 := Classical.byContradiction (fun hw => l267 k s2186 s2189 hw s2199)
    have s2205 : (v k 48 189) ≠ 2 := (fun hw => l2205 k hw s267)
    have s274 : (v k 48 189) = 3 := Classical.byContradiction (fun hw => l274 k a3 a2 s2205 hw)
    have s2211 : (v k 16 63) = 0 := Classical.byContradiction (fun hw => l2211 k s274 s2186 hw)
    have s2212 : (v k 16 63) = 1 := Classical.byContradiction (fun hw => l2212 k s274 s2189 hw)
    exact l65 k s2211 s2212

private theorem l5029 (k : Nat) : ((v k 48 185) ≠ 0) → ((v k 72 277) = 1) → ((v k 144 555) ≠ 0) → False := by
    intro a0 a1 a2
    have s2631 : (v k 144 554) ≠ 1 := (fun hw => l2631 k hw a1)
    have s2338 : (v k 72 276) = 0 := Classical.byContradiction (fun hw => l2338 k a1 hw)
    have s2601 : (v k 144 552) ≠ 0 := (fun hw => l2601 k hw s2338)
    have s2625 : (v k 144 553) ≠ 3 := (fun hw => l2625 k hw s2601)
    have s2622 : (v k 144 553) ≠ 2 := (fun hw => l2622 k hw s2601)
    have s2620 : (v k 144 553) ≠ 1 := (fun hw => l2620 k hw s2601)
    have s547 : (v k 144 553) = 0 := Classical.byContradiction (fun hw => l547 k hw s2620 s2622 s2625)
    have s2628 : (v k 144 554) ≠ 0 := (fun hw => l2628 k hw s547)
    have s362 : (v k 72 277) ≠ 2 := (fun hw => l362 k a1 hw)
    have s2641 : (v k 144 554) ≠ 3 := (fun hw => l2641 k hw s2622 s362)
    have s554 : (v k 144 554) = 2 := Classical.byContradiction (fun hw => l554 k s2628 s2631 hw s2641)
    have s2647 : (v k 144 555) ≠ 2 := (fun hw => l2647 k hw s554)
    have s2646 : (v k 144 555) ≠ 1 := (fun hw => l2646 k hw s2628 a0)
    have s2653 : (v k 144 555) ≠ 3 := (fun hw => l2653 k hw s2628 a0)
    exact l561 k a2 s2646 s2647 s2653

private theorem l5030 (k : Nat) (h : Excluded k) : ((v k 144 570) = 2) → ((v k 72 281) = 0) → ((v k 48 186) ≠ 0) → ((v k 72 276) = 0) → False := by
    intro a0 a1 a2 a3
    have s4876 : (v k 144 565) ≠ 2 := (fun hw => l4876 k hw)
    have s4949 : (v k 18 69) = 0 := Classical.byContradiction (fun hw => l4949 k hw a3)
    have s4988 : (v k 12 46) ≠ 0 := (fun hw => l4988 k h hw s4949)
    have s5011 : (v k 24 92) ≠ 3 := (fun hw => l5011 k h hw s4949)
    have s2320 : (v k 24 92) ≠ 0 := (fun hw => l2320 k a3 hw)
    have s1975 : (v k 6 23) ≠ 0 := (fun hw => l1975 k s4949 hw)
    have s4990 : (v k 12 46) ≠ 3 := (fun hw => l4990 k hw s1975)
    have s4962 : (v k 6 22) = 0 := Classical.byContradiction (fun hw => l4962 k hw s1975)
    have s2 : (v k 6 22) ≠ 1 := (fun hw => l2 k s4962 hw)
    have s1917 : (v k 6 23) ≠ 2 := (fun hw => l1917 k hw s2)
    have s1920 : (v k 6 23) ≠ 3 := (fun hw => l1920 k hw s2)
    have s8 : (v k 6 23) = 1 := Classical.byContradiction (fun hw => l8 k s1975 hw s1917 s1920)
    have s1925 : (v k 12 46) ≠ 1 := (fun hw => l1925 k hw s8)
    have s43 : (v k 12 46) = 2 := Classical.byContradiction (fun hw => l43 k s4988 s1925 hw s4990)
    have s2018 : (v k 24 92) ≠ 2 := (fun hw => l2018 k hw s43)
    have s127 : (v k 24 92) = 1 := Classical.byContradiction (fun hw => l127 k s2320 hw s2018 s5011)
    have s2028 : (v k 24 93) ≠ 1 := (fun hw => l2028 k hw s127)
    have s5010 : (v k 24 94) = 1 := Classical.byContradiction (fun hw => l5010 k s2028 hw s4988)
    have s2389 : (v k 72 282) ≠ 1 := (fun hw => l2389 k hw s5010)
    have s2407 : (v k 72 283) ≠ 2 := (fun hw => l2407 k hw s2389)
    have s2763 : (v k 144 566) ≠ 3 := (fun hw => l2763 k hw s4876 s2407)
    have s2410 : (v k 72 283) ≠ 3 := (fun hw => l2410 k hw s2389)
    have s2384 : (v k 72 282) ≠ 0 := (fun hw => l2384 k hw a1)
    have s2404 : (v k 72 283) ≠ 1 := (fun hw => l2404 k hw s2384)
    have s400 : (v k 72 283) = 0 := Classical.byContradiction (fun hw => l400 k hw s2404 s2407 s2410)
    have s2751 : (v k 144 566) ≠ 0 := (fun hw => l2751 k hw s400)
    have s2699 : (v k 144 562) ≠ 0 := (fun hw => l2699 k hw a1)
    have s4880 : (v k 144 563) = 0 := Classical.byContradiction (fun hw => l4880 k s2699 hw)
    have s2722 : (v k 144 564) ≠ 0 := (fun hw => l2722 k hw s4880)
    have s2742 : (v k 144 565) ≠ 1 := (fun hw => l2742 k hw s2722)
    have s2758 : (v k 144 566) ≠ 2 := (fun hw => l2758 k hw s2742 s2404)
    have s631 : (v k 144 566) = 1 := Classical.byContradiction (fun hw => l631 k s2751 hw s2758 s2763)
    have s2766 : (v k 144 567) ≠ 1 := (fun hw => l2766 k hw s631)
    have s2412 : (v k 72 284) ≠ 0 := (fun hw => l2412 k hw s400)
    have s2183 : (v k 48 187) ≠ 3 := (fun hw => l2183 k hw a2)
    have s4956 : (v k 12 47) = 0 := Classical.byContradiction (fun hw => l4956 k s4988 hw)
    have s2041 : (v k 24 94) ≠ 0 := (fun hw => l2041 k hw s4956)
    have s2061 : (v k 24 95) ≠ 3 := (fun hw => l2061 k hw s2041)
    have s2058 : (v k 24 95) ≠ 2 := (fun hw => l2058 k hw s2041)
    have s2056 : (v k 24 95) ≠ 1 := (fun hw => l2056 k hw s2041)
    have s148 : (v k 24 95) = 0 := Classical.byContradiction (fun hw => l148 k hw s2056 s2058 s2061)
    have s2427 : (v k 72 285) ≠ 0 := (fun hw => l2427 k hw s148)
    have s2215 : (v k 48 190) ≠ 0 := (fun hw => l2215 k hw s148)
    have s2810 : (v k 72 285) ≠ 2 := (fun hw => l2810 k a0 hw)
    have s2811 : (v k 48 190) ≠ 2 := (fun hw => l2811 k a0 hw)
    have s2812 : (v k 144 569) = 0 := Classical.byContradiction (fun hw => l2812 k a0 hw s2427 s2215)
    have s5017 : (v k 36 142) ≠ 2 := (fun hw => l5017 k hw s2412 s2404 s2810 s2427 s2058)
    have s2792 : (v k 144 568) ≠ 0 := (fun hw => l2792 k s2812 hw)
    have s2425 : (v k 72 284) ≠ 3 := (fun hw => l2425 k hw s2407 s5017)
    have s5018 : (v k 72 284) = 2 := Classical.byContradiction (fun hw => l5018 k hw s2425 s2412 s2810 s2427 s2058)
    have s411 : (v k 72 284) ≠ 1 := (fun hw => l411 k hw s5018)
    have s2784 : (v k 144 568) ≠ 2 := (fun hw => l2784 k hw s5018)
    have s2790 : (v k 144 568) ≠ 3 := (fun hw => l2790 k hw s2766 s411)
    have s645 : (v k 144 568) = 1 := Classical.byContradiction (fun hw => l645 k s2792 hw s2784 s2790)
    have s2782 : (v k 144 567) = 0 := Classical.byContradiction (fun hw => l2782 k s645 hw s2412)
    have s2765 : (v k 48 189) ≠ 0 := (fun hw => l2765 k s2782 hw)
    have s5028 : (v k 48 189) = 1 := Classical.byContradiction (fun hw => l5028 k h a2 s2183 hw s2765 a3)
    have s278 : (v k 48 189) ≠ 2 := (fun hw => l278 k s5028 hw)
    have s2216 : (v k 48 190) ≠ 1 := (fun hw => l2216 k hw s5028)
    have s2227 : (v k 48 190) ≠ 3 := (fun hw => l2227 k hw s278 s2058)
    exact l281 k s2215 s2216 s2811 s2227

private theorem l5031 (k : Nat) (h : Excluded k) : ((v k 648 2562) = 0) → ((v k 432 1710) ≠ 3) → ((v k 12 47) = 0) → False := by
    intro a0 a1 a2
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4969 : (v k 216 853) ≠ 1 := (fun hw => l4969 k h hw)
    have s4973 : (v k 216 854) ≠ 0 := (fun hw => l4973 k h hw)
    have s4827 : (v k 1296 5130) ≠ 3 := (fun hw => l4827 k h hw)
    have s4828 : (v k 1296 5129) ≠ 3 := (fun hw => l4828 k hw)
    have s2145 : (v k 36 141) ≠ 0 := (fun hw => l2145 k hw a2)
    have s4999 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l4999 k s5000 hw s2145)
    have s2548 : (v k 108 424) ≠ 0 := (fun hw => l2548 k hw s4999)
    have s2564 : (v k 108 425) ≠ 1 := (fun hw => l2564 k hw s2548)
    have s4918 : (v k 108 425) = 0 := Classical.byContradiction (fun hw => l4918 k s2564 hw)
    have s2572 : (v k 108 426) ≠ 0 := (fun hw => l2572 k hw s4918)
    have s2592 : (v k 108 427) ≠ 1 := (fun hw => l2592 k hw s2572)
    have s4895 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4895 k s4969 s2592 hw s4973)
    have s4325 : (v k 648 2562) ≠ 1 := (fun hw => l4325 k hw s4895)
    have s4346 : (v k 648 2563) ≠ 3 := (fun hw => l4346 k hw s4325)
    have s4343 : (v k 648 2563) ≠ 2 := (fun hw => l4343 k hw s4325)
    have s3841 : (v k 432 1708) ≠ 1 := (fun hw => l3841 k hw s4895)
    have s2041 : (v k 24 94) ≠ 0 := (fun hw => l2041 k hw a2)
    have s2061 : (v k 24 95) ≠ 3 := (fun hw => l2061 k hw s2041)
    have s2058 : (v k 24 95) ≠ 2 := (fun hw => l2058 k hw s2041)
    have s2056 : (v k 24 95) ≠ 1 := (fun hw => l2056 k hw s2041)
    have s148 : (v k 24 95) = 0 := Classical.byContradiction (fun hw => l148 k hw s2056 s2058 s2061)
    have s2427 : (v k 72 285) ≠ 0 := (fun hw => l2427 k hw s148)
    have s3225 : (v k 216 855) ≠ 3 := (fun hw => l3225 k hw s4973 s2427)
    have s3218 : (v k 216 855) ≠ 1 := (fun hw => l3218 k hw s4973 s2427)
    have s3221 : (v k 216 855) ≠ 2 := (fun hw => l3221 k hw s4973 s2427)
    have s932 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l932 k hw s3218 s3221 s3225)
    have s4363 : (v k 648 2565) ≠ 0 := (fun hw => l4363 k hw s932)
    have s3863 : (v k 432 1710) ≠ 0 := (fun hw => l3863 k hw s932)
    have s4338 : (v k 648 2563) ≠ 0 := (fun hw => l4338 k hw a0)
    have s4723 : (v k 1296 5124) ≠ 0 := (fun hw => l4723 k hw a0)
    have s5015 : (v k 432 1708) = 0 := Classical.byContradiction (fun hw => l5015 k h a0 hw s3841)
    have s1618 : (v k 648 2563) = 1 := Classical.byContradiction (fun hw => l1618 k s4338 hw s4343 s4346)
    have s4742 : (v k 1296 5125) ≠ 1 := (fun hw => l4742 k hw s4723)
    have s4744 : (v k 1296 5125) ≠ 2 := (fun hw => l4744 k hw s4723)
    have s4747 : (v k 1296 5125) ≠ 3 := (fun hw => l4747 k hw s4723)
    have s3852 : (v k 432 1709) ≠ 0 := (fun hw => l3852 k hw s5015)
    have s4350 : (v k 648 2564) ≠ 1 := (fun hw => l4350 k hw s1618)
    have s1870 : (v k 1296 5125) = 0 := Classical.byContradiction (fun hw => l1870 k hw s4742 s4744 s4747)
    have s4831 : (v k 432 1709) = 1 := Classical.byContradiction (fun hw => l4831 k hw s3852)
    have s4370 : (v k 648 2565) ≠ 2 := (fun hw => l4370 k hw s4350 s3218)
    have s4374 : (v k 648 2565) ≠ 3 := (fun hw => l4374 k hw s4350 s3218)
    have s4750 : (v k 1296 5126) ≠ 0 := (fun hw => l4750 k hw s1870)
    have s3865 : (v k 432 1710) ≠ 1 := (fun hw => l3865 k hw s4831)
    have s4767 : (v k 1296 5127) ≠ 1 := (fun hw => l4767 k hw s4831)
    have s1632 : (v k 648 2565) = 1 := Classical.byContradiction (fun hw => l1632 k s4363 hw s4370 s4374)
    have s4771 : (v k 1296 5127) ≠ 2 := (fun hw => l4771 k hw s4750 s3852)
    have s4775 : (v k 1296 5127) ≠ 3 := (fun hw => l4775 k hw s4750 s3852)
    have s1345 : (v k 432 1710) = 2 := Classical.byContradiction (fun hw => l1345 k s3863 s3865 hw a1)
    have s4806 : (v k 1296 5130) ≠ 1 := (fun hw => l4806 k hw s1632)
    have s1884 : (v k 1296 5127) = 0 := Classical.byContradiction (fun hw => l1884 k hw s4767 s4771 s4775)
    have s4811 : (v k 1296 5130) ≠ 2 := (fun hw => l4811 k hw s1345)
    have s4778 : (v k 1296 5128) ≠ 0 := (fun hw => l4778 k hw s1884)
    have s1905 : (v k 1296 5130) = 0 := Classical.byContradiction (fun hw => l1905 k hw s4806 s4811 s4827)
    have s4794 : (v k 1296 5129) ≠ 1 := (fun hw => l4794 k hw s4778)
    have s4796 : (v k 1296 5129) ≠ 2 := (fun hw => l4796 k hw s4778)
    have s4802 : (v k 1296 5129) ≠ 0 := (fun hw => l4802 k s1905 hw)
    exact l1898 k s4802 s4794 s4796 s4828

private theorem l5032 (k : Nat) : ((v k 324 1279) = 2) → False := by
    intro a0
    have s3480 : (v k 324 1278) = 0 := Classical.byContradiction (fun hw => l3480 k a0 hw)
    have s3481 : (v k 324 1278) = 1 := Classical.byContradiction (fun hw => l3481 k a0 hw)
    exact l1101 k s3480 s3481

private theorem l5034 (k : Nat) : ((v k 324 1277) = 2) → False := by
    intro a0
    have s3452 : (v k 324 1276) = 0 := Classical.byContradiction (fun hw => l3452 k a0 hw)
    have s3453 : (v k 324 1276) = 1 := Classical.byContradiction (fun hw => l3453 k a0 hw)
    exact l1087 k s3452 s3453

private theorem l5035 (k : Nat) : ((v k 324 1277) = 3) → False := by
    intro a0
    have s3455 : (v k 324 1276) = 0 := Classical.byContradiction (fun hw => l3455 k a0 hw)
    have s3457 : (v k 324 1276) = 2 := Classical.byContradiction (fun hw => l3457 k a0 hw)
    exact l1088 k s3455 s3457

private theorem l5036 (k : Nat) : ((v k 324 1278) ≠ 0) → ((v k 324 1279) ≠ 0) → False := by
    intro a0 a1
    have s5032 : (v k 324 1279) ≠ 2 := (fun hw => l5032 k hw)
    have s3478 : (v k 324 1279) ≠ 1 := (fun hw => l3478 k hw a0)
    have s3483 : (v k 324 1279) ≠ 3 := (fun hw => l3483 k hw a0)
    exact l1107 k a1 s3478 s5032 s3483

private theorem l5037 (k : Nat) : ((v k 324 1278) = 0) → ((v k 54 213) ≠ 0) → False := by
    intro a0 a1
    have s5035 : (v k 324 1277) ≠ 3 := (fun hw => l5035 k hw)
    have s5034 : (v k 324 1277) ≠ 2 := (fun hw => l5034 k hw)
    have s3458 : (v k 324 1277) ≠ 0 := (fun hw => l3458 k a0 hw)
    have s5021 : (v k 162 639) = 1 := Classical.byContradiction (fun hw => l5021 k a0 hw s5035 s5034 a1)
    have s1093 : (v k 324 1277) = 1 := Classical.byContradiction (fun hw => l1093 k s3458 hw s5034 s5035)
    have s2904 : (v k 162 638) = 0 := Classical.byContradiction (fun hw => l2904 k s5021 hw a1)
    have s3450 : (v k 324 1276) = 0 := Classical.byContradiction (fun hw => l3450 k s1093 hw)
    exact l3435 k s3450 s2904

private theorem l5038 (k : Nat) (h : Excluded k) : ((v k 216 849) = 0) → ((v k 12 47) = 0) → False := by
    intro a0 a1
    have s4997 : (v k 324 1274) ≠ 0 := (fun hw => l4997 k hw)
    have s3797 : (v k 432 1698) ≠ 0 := (fun hw => l3797 k hw a0)
    have s4227 : (v k 648 2547) ≠ 0 := (fun hw => l4227 k hw a0)
    have s5002 : (v k 432 1699) = 0 := Classical.byContradiction (fun hw => l5002 k s3797 hw)
    have s4994 : (v k 648 2548) = 0 := Classical.byContradiction (fun hw => l4994 k s4997 hw s4227)
    have s5001 : (v k 648 2549) = 0 := Classical.byContradiction (fun hw => l5001 k h s5002 hw a1)
    exact l4254 k s5001 s4994

private theorem l5040 (k : Nat) : ((v k 216 849) = 3) → ((v k 72 282) ≠ 0) → False := by
    intro a0 a1
    have s2406 : (v k 72 283) ≠ 2 := (fun hw => l2406 k hw a1)
    have s2404 : (v k 72 283) ≠ 1 := (fun hw => l2404 k hw a1)
    have s3146 : (v k 216 848) = 1 := Classical.byContradiction (fun hw => l3146 k a0 hw s2404)
    have s3147 : (v k 216 848) = 2 := Classical.byContradiction (fun hw => l3147 k a0 hw s2406)
    exact l887 k s3146 s3147

private theorem l5042 (k : Nat) : ((v k 216 836) ≠ 0) → ((v k 432 1672) ≠ 0) → ((v k 432 1671) ≠ 0) → False := by
    intro a0 a1 a2
    have s3574 : (v k 432 1672) ≠ 1 := (fun hw => l3574 k hw a2 a0)
    have s3577 : (v k 432 1672) ≠ 2 := (fun hw => l3577 k hw a2 a0)
    have s3581 : (v k 432 1672) ≠ 3 := (fun hw => l3581 k hw a2 a0)
    exact l1170 k a1 s3574 s3577 s3581

private theorem l5043 (k : Nat) (h : Excluded k) : ((v k 108 421) ≠ 1) → ((v k 54 211) ≠ 1) → ((v k 216 843) ≠ 0) → False := by
    intro a0 a1 a2
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4984 : (v k 108 422) ≠ 1 := (fun hw => l4984 k h a2 hw a0)
    have s2528 : (v k 108 422) ≠ 2 := (fun hw => l2528 k hw a0 a1)
    have s2532 : (v k 108 422) ≠ 3 := (fun hw => l2532 k hw a0 a1)
    exact l491 k s5000 s4984 s2528 s2532

private theorem l5044 (k : Nat) (h : Excluded k) : ((v k 216 837) ≠ 0) → ((v k 432 1673) ≠ 0) → ((v k 144 558) ≠ 0) → ((v k 108 419) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4926 : (v k 108 418) = 0 := Classical.byContradiction (fun hw => l4926 k hw a3)
    have s464 : (v k 108 418) ≠ 1 := (fun hw => l464 k s4926 hw)
    have s4953 : (v k 216 833) = 0 := Classical.byContradiction (fun hw => l4953 k h hw s4926)
    have s2952 : (v k 216 834) ≠ 0 := (fun hw => l2952 k hw s4953)
    have s2972 : (v k 216 835) ≠ 1 := (fun hw => l2972 k hw s2952)
    have s2992 : (v k 216 836) ≠ 3 := (fun hw => l2992 k hw s2972 s464)
    have s2981 : (v k 216 836) ≠ 0 := (fun hw => l2981 k hw s4926)
    have s2988 : (v k 216 836) ≠ 2 := (fun hw => l2988 k hw s2972 s464)
    have s799 : (v k 216 836) = 1 := Classical.byContradiction (fun hw => l799 k s2981 hw s2988 s2992)
    have s3941 : (v k 648 2508) ≠ 1 := (fun hw => l3941 k hw s799)
    have s5024 : (v k 648 2510) ≠ 0 := (fun hw => l5024 k hw s3941)
    have s2490 : (v k 108 419) ≠ 3 := (fun hw => l2490 k hw s464)
    have s2487 : (v k 108 419) ≠ 2 := (fun hw => l2487 k hw s464)
    have s470 : (v k 108 419) = 1 := Classical.byContradiction (fun hw => l470 k a3 hw s2487 s2490)
    have s3011 : (v k 216 838) ≠ 1 := (fun hw => l3011 k hw s470)
    have s3015 : (v k 216 838) ≠ 2 := (fun hw => l3015 k hw a0 a3)
    have s3019 : (v k 216 838) ≠ 3 := (fun hw => l3019 k hw a0 a3)
    have s3604 : (v k 432 1674) ≠ 2 := (fun hw => l3604 k hw a1 a0 a2)
    have s3985 : (v k 648 2511) ≠ 2 := (fun hw => l3985 k hw s5024 a0)
    have s3989 : (v k 648 2511) ≠ 3 := (fun hw => l3989 k hw s5024 a0)
    have s3982 : (v k 648 2511) ≠ 1 := (fun hw => l3982 k hw s5024 a0)
    have s813 : (v k 216 838) = 0 := Classical.byContradiction (fun hw => l813 k hw s3011 s3015 s3019)
    have s1415 : (v k 648 2511) = 0 := Classical.byContradiction (fun hw => l1415 k hw s3982 s3985 s3989)
    have s3623 : (v k 432 1676) ≠ 0 := (fun hw => l3623 k hw s813)
    have s4018 : (v k 648 2514) ≠ 0 := (fun hw => l4018 k hw s813)
    have s3992 : (v k 648 2512) ≠ 0 := (fun hw => l3992 k hw s1415)
    have s5025 : (v k 432 1676) = 2 := Classical.byContradiction (fun hw => l5025 k a1 s3604 a2 hw s3623 s3015 a0)
    have s5023 : (v k 1296 5028) = 2 := Classical.byContradiction (fun hw => l5023 k h s3992 hw s4018 s470)
    exact l4465 k s5023 s5025

private theorem l5045 (k : Nat) : ((v k 72 279) ≠ 0) → ((v k 36 140) ≠ 0) → ((v k 72 280) ≠ 0) → False := by
    intro a0 a1 a2
    have s2367 : (v k 72 280) ≠ 2 := (fun hw => l2367 k hw a0 a1)
    exact l5022 k a0 s2367 a2 a1

private theorem l5046 (k : Nat) : ((v k 144 556) ≠ 0) → ((v k 144 557) ≠ 0) → False := by
    intro a0 a1
    have s2672 : (v k 144 557) ≠ 1 := (fun hw => l2672 k hw a0)
    have s2674 : (v k 144 557) ≠ 2 := (fun hw => l2674 k hw a0)
    have s2677 : (v k 144 557) ≠ 3 := (fun hw => l2677 k hw a0)
    exact l575 k a1 s2672 s2674 s2677

private theorem l5047 (k : Nat) (h : Excluded k) : ((v k 72 281) = 0) → ((v k 216 849) ≠ 1) → ((v k 12 47) = 0) → False := by
    intro a0 a1 a2
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4969 : (v k 216 853) ≠ 1 := (fun hw => l4969 k h hw)
    have s4973 : (v k 216 854) ≠ 0 := (fun hw => l4973 k h hw)
    have s5038 : (v k 216 849) ≠ 0 := (fun hw => l5038 k h hw a2)
    have s4976 : (v k 108 425) = 0 := Classical.byContradiction (fun hw => l4976 k h hw s5038)
    have s2572 : (v k 108 426) ≠ 0 := (fun hw => l2572 k hw s4976)
    have s2592 : (v k 108 427) ≠ 1 := (fun hw => l2592 k hw s2572)
    have s4895 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4895 k s4969 s2592 hw s4973)
    have s3841 : (v k 432 1708) ≠ 1 := (fun hw => l3841 k hw s4895)
    have s3857 : (v k 432 1709) ≠ 2 := (fun hw => l3857 k hw s3841)
    have s2041 : (v k 24 94) ≠ 0 := (fun hw => l2041 k hw a2)
    have s2061 : (v k 24 95) ≠ 3 := (fun hw => l2061 k hw s2041)
    have s2058 : (v k 24 95) ≠ 2 := (fun hw => l2058 k hw s2041)
    have s2056 : (v k 24 95) ≠ 1 := (fun hw => l2056 k hw s2041)
    have s148 : (v k 24 95) = 0 := Classical.byContradiction (fun hw => l148 k hw s2056 s2058 s2061)
    have s2427 : (v k 72 285) ≠ 0 := (fun hw => l2427 k hw s148)
    have s3221 : (v k 216 855) ≠ 2 := (fun hw => l3221 k hw s4973 s2427)
    have s2145 : (v k 36 141) ≠ 0 := (fun hw => l2145 k hw a2)
    have s4999 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l4999 k s5000 hw s2145)
    have s2548 : (v k 108 424) ≠ 0 := (fun hw => l2548 k hw s4999)
    have s2538 : (v k 108 423) ≠ 1 := (fun hw => l2538 k hw s5000 s2145)
    have s2541 : (v k 108 423) ≠ 2 := (fun hw => l2541 k hw s5000 s2145)
    have s4989 : (v k 108 424) ≠ 3 := (fun hw => l4989 k hw s2541 s2538)
    have s2374 : (v k 72 280) ≠ 0 := (fun hw => l2374 k a0 hw)
    have s2384 : (v k 72 282) ≠ 0 := (fun hw => l2384 k hw a0)
    have s3065 : (v k 216 843) ≠ 0 := (fun hw => l3065 k hw a0)
    have s2404 : (v k 72 283) ≠ 1 := (fun hw => l2404 k hw s2384)
    have s5040 : (v k 216 849) ≠ 3 := (fun hw => l5040 k hw s2384)
    have s890 : (v k 216 849) = 2 := Classical.byContradiction (fun hw => l890 k s5038 a1 hw s5040)
    have s3142 : (v k 216 848) = 1 := Classical.byContradiction (fun hw => l3142 k s890 hw s2404)
    have s3123 : (v k 108 424) ≠ 1 := (fun hw => l3123 k s3142 hw)
    have s505 : (v k 108 424) = 2 := Classical.byContradiction (fun hw => l505 k s2548 s3123 hw s4989)
    have s2556 : (v k 54 212) = 1 := Classical.byContradiction (fun hw => l2556 k s505 s2538 hw)
    have s2268 : (v k 54 211) ≠ 1 := (fun hw => l2268 k s2556 hw)
    have s5043 : (v k 108 421) = 1 := Classical.byContradiction (fun hw => l5043 k h hw s2268 s3065)
    have s2512 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2512 k s5043 hw)
    have s2492 : (v k 108 419) ≠ 0 := (fun hw => l2492 k s2512 hw)
    have s2494 : (v k 36 140) ≠ 0 := (fun hw => l2494 k s2512 hw)
    have s4926 : (v k 108 418) = 0 := Classical.byContradiction (fun hw => l4926 k hw s2492)
    have s2981 : (v k 216 836) ≠ 0 := (fun hw => l2981 k hw s4926)
    have s5045 : (v k 72 279) = 0 := Classical.byContradiction (fun hw => l5045 k hw s2494 s2374)
    have s4952 : (v k 72 277) ≠ 0 := (fun hw => l4952 k h hw s4926)
    have s2681 : (v k 144 558) ≠ 0 := (fun hw => l2681 k hw s5045)
    have s2995 : (v k 216 837) ≠ 0 := (fun hw => l2995 k hw s5045)
    have s4941 : (v k 72 277) = 1 := Classical.byContradiction (fun hw => l4941 k hw s4952)
    have s5044 : (v k 432 1673) = 0 := Classical.byContradiction (fun hw => l5044 k h s2995 hw s2681 s2492)
    have s2338 : (v k 72 276) = 0 := Classical.byContradiction (fun hw => l2338 k s4941 hw)
    have s3584 : (v k 432 1672) ≠ 0 := (fun hw => l3584 k s5044 hw)
    have s4949 : (v k 18 69) = 0 := Classical.byContradiction (fun hw => l4949 k hw s2338)
    have s5042 : (v k 432 1671) = 0 := Classical.byContradiction (fun hw => l5042 k s2981 s3584 hw)
    have s3557 : (v k 144 557) ≠ 0 := (fun hw => l3557 k s5042 hw)
    have s5046 : (v k 144 556) = 0 := Classical.byContradiction (fun hw => l5046 k hw s3557)
    have s1988 : (v k 18 70) ≠ 0 := (fun hw => l1988 k hw s4949)
    have s2656 : (v k 144 555) ≠ 0 := (fun hw => l2656 k s5046 hw)
    have s4945 : (v k 18 71) = 0 := Classical.byContradiction (fun hw => l4945 k s1988 hw)
    have s5029 : (v k 48 185) = 0 := Classical.byContradiction (fun hw => l5029 k hw s4941 s2656)
    have s2281 : (v k 54 213) ≠ 0 := (fun hw => l2281 k hw s4945)
    have s2158 : (v k 48 186) ≠ 0 := (fun hw => l2158 k hw s5029)
    have s5037 : (v k 324 1278) ≠ 0 := (fun hw => l5037 k hw s2281)
    have s5030 : (v k 144 570) ≠ 2 := (fun hw => l5030 k h hw a0 s2158 s2338)
    have s5036 : (v k 324 1279) = 0 := Classical.byContradiction (fun hw => l5036 k s5037 hw)
    have s3879 : (v k 432 1710) ≠ 3 := (fun hw => l3879 k hw s3857 s3221 s5030)
    have s3486 : (v k 324 1280) ≠ 0 := (fun hw => l3486 k hw s5036)
    have s5031 : (v k 648 2562) ≠ 0 := (fun hw => l5031 k h hw s3879 a2)
    have s5020 : (v k 648 2560) = 0 := Classical.byContradiction (fun hw => l5020 k h s3486 hw)
    have s5019 : (v k 648 2561) = 0 := Classical.byContradiction (fun hw => l5019 k h hw s5031 s2572)
    exact l4310 k s5019 s5020

private theorem l5048 (k : Nat) (h : Excluded k) : ((v k 216 849) ≠ 1) → ((v k 12 47) = 0) → False := by
    intro a0 a1
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4930 : (v k 216 847) ≠ 2 := (fun hw => l4930 k hw)
    have s4891 : (v k 216 847) ≠ 3 := (fun hw => l4891 k hw)
    have s2145 : (v k 36 141) ≠ 0 := (fun hw => l2145 k hw a1)
    have s4999 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l4999 k s5000 hw s2145)
    have s3093 : (v k 216 846) ≠ 0 := (fun hw => l3093 k hw s4999)
    have s3112 : (v k 216 847) ≠ 1 := (fun hw => l3112 k hw s3093)
    have s876 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l876 k hw s3112 s4930 s4891)
    have s3120 : (v k 216 848) ≠ 0 := (fun hw => l3120 k hw s876)
    have s5038 : (v k 216 849) ≠ 0 := (fun hw => l5038 k h hw a1)
    have s5047 : (v k 72 281) ≠ 0 := (fun hw => l5047 k h hw a0 a1)
    have s5003 : (v k 72 282) = 0 := Classical.byContradiction (fun hw => l5003 k s5047 hw a1)
    have s2402 : (v k 72 283) ≠ 0 := (fun hw => l2402 k hw s5003)
    have s3141 : (v k 216 849) ≠ 2 := (fun hw => l3141 k hw s3120 s2402)
    have s3145 : (v k 216 849) ≠ 3 := (fun hw => l3145 k hw s3120 s2402)
    exact l890 k s5038 a0 s3141 s3145

private theorem l5049 (k : Nat) (h : Excluded k) : ((v k 72 277) = 1) → ((v k 144 555) ≠ 0) → ((v k 12 47) = 0) → False := by
    intro a0 a1 a2
    have s4969 : (v k 216 853) ≠ 1 := (fun hw => l4969 k h hw)
    have s4973 : (v k 216 854) ≠ 0 := (fun hw => l4973 k h hw)
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4930 : (v k 216 847) ≠ 2 := (fun hw => l4930 k hw)
    have s4891 : (v k 216 847) ≠ 3 := (fun hw => l4891 k hw)
    have s2145 : (v k 36 141) ≠ 0 := (fun hw => l2145 k hw a2)
    have s4999 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l4999 k s5000 hw s2145)
    have s3093 : (v k 216 846) ≠ 0 := (fun hw => l3093 k hw s4999)
    have s3112 : (v k 216 847) ≠ 1 := (fun hw => l3112 k hw s3093)
    have s876 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l876 k hw s3112 s4930 s4891)
    have s3120 : (v k 216 848) ≠ 0 := (fun hw => l3120 k hw s876)
    have s5048 : (v k 216 849) = 1 := Classical.byContradiction (fun hw => l5048 k h hw a2)
    have s3138 : (v k 72 283) = 0 := Classical.byContradiction (fun hw => l3138 k s5048 s3120 hw)
    have s2402 : (v k 72 282) ≠ 0 := (fun hw => l2402 k s3138 hw)
    have s5003 : (v k 72 281) = 0 := Classical.byContradiction (fun hw => l5003 k hw s2402 a2)
    have s5038 : (v k 216 849) ≠ 0 := (fun hw => l5038 k h hw a2)
    have s4976 : (v k 108 425) = 0 := Classical.byContradiction (fun hw => l4976 k h hw s5038)
    have s2572 : (v k 108 426) ≠ 0 := (fun hw => l2572 k hw s4976)
    have s2592 : (v k 108 427) ≠ 1 := (fun hw => l2592 k hw s2572)
    have s4895 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4895 k s4969 s2592 hw s4973)
    have s3841 : (v k 432 1708) ≠ 1 := (fun hw => l3841 k hw s4895)
    have s3857 : (v k 432 1709) ≠ 2 := (fun hw => l3857 k hw s3841)
    have s2041 : (v k 24 94) ≠ 0 := (fun hw => l2041 k hw a2)
    have s2061 : (v k 24 95) ≠ 3 := (fun hw => l2061 k hw s2041)
    have s2058 : (v k 24 95) ≠ 2 := (fun hw => l2058 k hw s2041)
    have s2056 : (v k 24 95) ≠ 1 := (fun hw => l2056 k hw s2041)
    have s148 : (v k 24 95) = 0 := Classical.byContradiction (fun hw => l148 k hw s2056 s2058 s2061)
    have s2427 : (v k 72 285) ≠ 0 := (fun hw => l2427 k hw s148)
    have s3221 : (v k 216 855) ≠ 2 := (fun hw => l3221 k hw s4973 s2427)
    have s2338 : (v k 72 276) = 0 := Classical.byContradiction (fun hw => l2338 k a0 hw)
    have s5029 : (v k 48 185) = 0 := Classical.byContradiction (fun hw => l5029 k hw a0 a1)
    have s4949 : (v k 18 69) = 0 := Classical.byContradiction (fun hw => l4949 k hw s2338)
    have s2158 : (v k 48 186) ≠ 0 := (fun hw => l2158 k hw s5029)
    have s1988 : (v k 18 70) ≠ 0 := (fun hw => l1988 k hw s4949)
    have s5030 : (v k 144 570) ≠ 2 := (fun hw => l5030 k h hw s5003 s2158 s2338)
    have s4945 : (v k 18 71) = 0 := Classical.byContradiction (fun hw => l4945 k s1988 hw)
    have s3879 : (v k 432 1710) ≠ 3 := (fun hw => l3879 k hw s3857 s3221 s5030)
    have s2281 : (v k 54 213) ≠ 0 := (fun hw => l2281 k hw s4945)
    have s5031 : (v k 648 2562) ≠ 0 := (fun hw => l5031 k h hw s3879 a2)
    have s5037 : (v k 324 1278) ≠ 0 := (fun hw => l5037 k hw s2281)
    have s5019 : (v k 648 2561) = 0 := Classical.byContradiction (fun hw => l5019 k h hw s5031 s2572)
    have s5036 : (v k 324 1279) = 0 := Classical.byContradiction (fun hw => l5036 k s5037 hw)
    have s4310 : (v k 648 2560) ≠ 0 := (fun hw => l4310 k s5019 hw)
    have s3486 : (v k 324 1280) ≠ 0 := (fun hw => l3486 k hw s5036)
    exact l5020 k h s3486 s4310

private theorem l5050 (k : Nat) (h : Excluded k) : ((v k 108 421) ≠ 1) → ((v k 72 281) = 0) → False := by
    intro a0 a1
    have s4852 : (v k 108 421) ≠ 3 := (fun hw => l4852 k hw)
    have s4900 : (v k 216 841) ≠ 1 := (fun hw => l4900 k h hw)
    have s4877 : (v k 216 842) ≠ 3 := (fun hw => l4877 k hw)
    have s4920 : (v k 216 842) ≠ 0 := (fun hw => l4920 k h hw)
    have s4911 : (v k 648 2525) ≠ 0 := (fun hw => l4911 k h hw)
    have s4850 : (v k 108 421) ≠ 2 := (fun hw => l4850 k hw)
    have s4921 : (v k 648 2526) ≠ 1 := (fun hw => l4921 k h hw)
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4923 : (v k 648 2527) ≠ 3 := (fun hw => l4923 k h hw)
    have s4922 : (v k 648 2527) ≠ 2 := (fun hw => l4922 k h hw)
    have s4842 : (v k 1296 5063) ≠ 3 := (fun hw => l4842 k hw)
    have s4824 : (v k 1296 5064) ≠ 3 := (fun hw => l4824 k h hw)
    have s3065 : (v k 216 843) ≠ 0 := (fun hw => l3065 k hw a1)
    have s3089 : (v k 216 844) ≠ 3 := (fun hw => l3089 k hw s3065 s5000)
    have s3082 : (v k 216 844) ≠ 1 := (fun hw => l3082 k hw s3065 s5000)
    have s3085 : (v k 216 844) ≠ 2 := (fun hw => l3085 k hw s3065 s5000)
    have s855 : (v k 216 844) = 0 := Classical.byContradiction (fun hw => l855 k hw s3082 s3085 s3089)
    have s4196 : (v k 648 2532) ≠ 0 := (fun hw => l4196 k hw s855)
    have s388 : (v k 72 281) ≠ 2 := (fun hw => l388 k a1 hw)
    have s484 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l484 k hw a0 s4850 s4852)
    have s3058 : (v k 216 842) ≠ 2 := (fun hw => l3058 k hw s4900 a0)
    have s4982 : (v k 432 1688) = 2 := Classical.byContradiction (fun hw => l4982 k h s3065 hw s3082 a0)
    have s4984 : (v k 108 422) ≠ 1 := (fun hw => l4984 k h s3065 hw a0)
    have s5043 : (v k 54 211) = 1 := Classical.byContradiction (fun hw => l5043 k h a0 hw s3065)
    have s3323 : (v k 324 1263) ≠ 0 := (fun hw => l3323 k hw s484)
    have s841 : (v k 216 842) = 1 := Classical.byContradiction (fun hw => l841 k s4920 hw s3058 s4877)
    have s3077 : (v k 216 843) ≠ 3 := (fun hw => l3077 k hw s3058 s388)
    have s4619 : (v k 1296 5064) ≠ 2 := (fun hw => l4619 k hw s4982)
    have s313 : (v k 54 211) ≠ 2 := (fun hw => l313 k s5043 hw)
    have s2258 : (v k 54 210) = 0 := Classical.byContradiction (fun hw => l2258 k s5043 hw)
    have s4124 : (v k 648 2526) ≠ 2 := (fun hw => l4124 k hw s4911 s3323 s4920)
    have s4129 : (v k 648 2526) ≠ 3 := (fun hw => l4129 k hw s4911 s3323 s4920)
    have s3066 : (v k 216 843) ≠ 1 := (fun hw => l3066 k hw s841)
    have s2533 : (v k 108 422) ≠ 3 := (fun hw => l2533 k hw s4850 s313)
    have s2850 : (v k 162 630) ≠ 0 := (fun hw => l2850 k hw s2258)
    have s1492 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l1492 k hw s4921 s4124 s4129)
    have s848 : (v k 216 843) = 2 := Classical.byContradiction (fun hw => l848 k s3065 s3066 hw s3077)
    have s491 : (v k 108 422) = 2 := Classical.byContradiction (fun hw => l491 k s5000 s4984 hw s2533)
    have s2868 : (v k 162 631) ≠ 1 := (fun hw => l2868 k hw s2850)
    have s2870 : (v k 162 631) ≠ 2 := (fun hw => l2870 k hw s2850)
    have s2873 : (v k 162 631) ≠ 3 := (fun hw => l2873 k hw s2850)
    have s4132 : (v k 648 2527) ≠ 0 := (fun hw => l4132 k hw s1492)
    have s4162 : (v k 648 2529) ≠ 2 := (fun hw => l4162 k hw s848)
    have s3369 : (v k 324 1266) ≠ 2 := (fun hw => l3369 k hw s491)
    have s701 : (v k 162 631) = 0 := Classical.byContradiction (fun hw => l701 k hw s2868 s2870 s2873)
    have s1499 : (v k 648 2527) = 1 := Classical.byContradiction (fun hw => l1499 k s4132 hw s4922 s4923)
    have s2876 : (v k 162 632) ≠ 0 := (fun hw => l2876 k hw s701)
    have s4144 : (v k 648 2528) ≠ 1 := (fun hw => l4144 k hw s1499)
    have s3340 : (v k 324 1264) ≠ 1 := (fun hw => l3340 k hw s3323 s2876)
    have s3343 : (v k 324 1264) ≠ 2 := (fun hw => l3343 k hw s3323 s2876)
    have s3347 : (v k 324 1264) ≠ 3 := (fun hw => l3347 k hw s3323 s2876)
    have s4168 : (v k 648 2529) ≠ 3 := (fun hw => l4168 k hw s4144 s3066)
    have s3355 : (v k 324 1265) ≠ 2 := (fun hw => l3355 k hw s3340)
    have s3358 : (v k 324 1265) ≠ 3 := (fun hw => l3358 k hw s3340)
    have s1030 : (v k 324 1264) = 0 := Classical.byContradiction (fun hw => l1030 k hw s3340 s3343 s3347)
    have s3350 : (v k 324 1265) ≠ 0 := (fun hw => l3350 k hw s1030)
    have s4143 : (v k 648 2528) ≠ 0 := (fun hw => l4143 k hw s1030)
    have s1037 : (v k 324 1265) = 1 := Classical.byContradiction (fun hw => l1037 k s3350 hw s3355 s3358)
    have s4160 : (v k 648 2529) ≠ 1 := (fun hw => l4160 k hw s4143 s3065)
    have s3363 : (v k 324 1266) ≠ 1 := (fun hw => l3363 k hw s1037)
    have s4173 : (v k 648 2530) ≠ 1 := (fun hw => l4173 k hw s1037)
    have s1513 : (v k 648 2529) = 0 := Classical.byContradiction (fun hw => l1513 k hw s4160 s4162 s4168)
    have s4189 : (v k 648 2531) ≠ 2 := (fun hw => l4189 k hw s4173)
    have s4192 : (v k 648 2531) ≠ 3 := (fun hw => l4192 k hw s4173)
    have s4170 : (v k 648 2530) ≠ 0 := (fun hw => l4170 k hw s1513)
    have s4211 : (v k 648 2532) ≠ 3 := (fun hw => l4211 k hw s4189 s3369 s3085)
    have s4186 : (v k 648 2531) ≠ 1 := (fun hw => l4186 k hw s4170)
    have s1527 : (v k 648 2531) = 0 := Classical.byContradiction (fun hw => l1527 k hw s4186 s4189 s4192)
    have s4205 : (v k 648 2532) ≠ 2 := (fun hw => l4205 k hw s4186 s3363 s3082)
    have s4587 : (v k 1296 5062) ≠ 0 := (fun hw => l4587 k hw s1527)
    have s1534 : (v k 648 2532) = 1 := Classical.byContradiction (fun hw => l1534 k s4196 hw s4205 s4211)
    have s4602 : (v k 1296 5063) ≠ 1 := (fun hw => l4602 k hw s4587)
    have s4604 : (v k 1296 5063) ≠ 2 := (fun hw => l4604 k hw s4587)
    have s4614 : (v k 1296 5064) ≠ 1 := (fun hw => l4614 k hw s1534)
    have s1786 : (v k 1296 5063) = 0 := Classical.byContradiction (fun hw => l1786 k hw s4602 s4604 s4842)
    have s1793 : (v k 1296 5064) = 0 := Classical.byContradiction (fun hw => l1793 k hw s4614 s4619 s4824)
    exact l4610 k s1793 s1786

private theorem l5051 (k : Nat) (h : Excluded k) : ((v k 72 282) ≠ 0) → ((v k 12 47) = 0) → False := by
    intro a0 a1
    have s5003 : (v k 72 281) = 0 := Classical.byContradiction (fun hw => l5003 k hw a0 a1)
    have s2374 : (v k 72 280) ≠ 0 := (fun hw => l2374 k s5003 hw)
    have s5050 : (v k 108 421) = 1 := Classical.byContradiction (fun hw => l5050 k h hw s5003)
    have s2512 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2512 k s5050 hw)
    have s2492 : (v k 108 419) ≠ 0 := (fun hw => l2492 k s2512 hw)
    have s2494 : (v k 36 140) ≠ 0 := (fun hw => l2494 k s2512 hw)
    have s4926 : (v k 108 418) = 0 := Classical.byContradiction (fun hw => l4926 k hw s2492)
    have s5045 : (v k 72 279) = 0 := Classical.byContradiction (fun hw => l5045 k hw s2494 s2374)
    have s2981 : (v k 216 836) ≠ 0 := (fun hw => l2981 k hw s4926)
    have s4952 : (v k 72 277) ≠ 0 := (fun hw => l4952 k h hw s4926)
    have s2681 : (v k 144 558) ≠ 0 := (fun hw => l2681 k hw s5045)
    have s2995 : (v k 216 837) ≠ 0 := (fun hw => l2995 k hw s5045)
    have s4941 : (v k 72 277) = 1 := Classical.byContradiction (fun hw => l4941 k hw s4952)
    have s5044 : (v k 432 1673) = 0 := Classical.byContradiction (fun hw => l5044 k h s2995 hw s2681 s2492)
    have s5049 : (v k 144 555) = 0 := Classical.byContradiction (fun hw => l5049 k h s4941 hw a1)
    have s3584 : (v k 432 1672) ≠ 0 := (fun hw => l3584 k s5044 hw)
    have s2656 : (v k 144 556) ≠ 0 := (fun hw => l2656 k hw s5049)
    have s5042 : (v k 432 1671) = 0 := Classical.byContradiction (fun hw => l5042 k s2981 s3584 hw)
    have s5046 : (v k 144 557) = 0 := Classical.byContradiction (fun hw => l5046 k s2656 hw)
    exact l3557 k s5042 s5046

private theorem l5052 (k : Nat) (h : Excluded k) : ((v k 12 47) = 0) → False := by
    intro a0
    have s5000 : (v k 108 422) ≠ 0 := (fun hw => l5000 k hw)
    have s4891 : (v k 216 847) ≠ 3 := (fun hw => l4891 k hw)
    have s4930 : (v k 216 847) ≠ 2 := (fun hw => l4930 k hw)
    have s2145 : (v k 36 141) ≠ 0 := (fun hw => l2145 k hw a0)
    have s4999 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l4999 k s5000 hw s2145)
    have s3093 : (v k 216 846) ≠ 0 := (fun hw => l3093 k hw s4999)
    have s3112 : (v k 216 847) ≠ 1 := (fun hw => l3112 k hw s3093)
    have s876 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l876 k hw s3112 s4930 s4891)
    have s3120 : (v k 216 848) ≠ 0 := (fun hw => l3120 k hw s876)
    have s5048 : (v k 216 849) = 1 := Classical.byContradiction (fun hw => l5048 k h hw a0)
    have s3138 : (v k 72 283) = 0 := Classical.byContradiction (fun hw => l3138 k s5048 s3120 hw)
    have s2402 : (v k 72 282) ≠ 0 := (fun hw => l2402 k s3138 hw)
    exact l5051 k h s2402 a0

private theorem l5053 (k : Nat) (h : Excluded k) : ((v k 12 46) ≠ 0) → False := by
    intro a0
    have s5052 : (v k 12 47) ≠ 0 := (fun hw => l5052 k h hw)
    exact l4956 k a0 s5052

private theorem l5054 (k : Nat) (h : Excluded k) : ((v k 12 46) = 1) → False := by
    intro a0
    have s5053 : (v k 12 46) = 0 := Classical.byContradiction (fun hw => l5053 k h hw)
    exact l44 k s5053 a0

private theorem l5060 (k : Nat) (h : Excluded k) : ((v k 36 138) = 0) → False := by
    intro a0
    have s5053 : (v k 12 46) = 0 := Classical.byContradiction (fun hw => l5053 k h hw)
    exact l2118 k a0 s5053

private theorem l5062 (k : Nat) (h : Excluded k) : ((v k 18 69) = 0) → False := by
    intro a0
    have s5053 : (v k 12 46) = 0 := Classical.byContradiction (fun hw => l5053 k h hw)
    exact l4988 k h s5053 a0

private theorem l5063 (k : Nat) (h : Excluded k) : ((v k 12 47) = 2) → False := by
    intro a0
    have s5054 : (v k 12 46) ≠ 1 := (fun hw => l5054 k h hw)
    exact l1941 k a0 s5054

private theorem l5064 (k : Nat) (h : Excluded k) : ((v k 12 47) = 3) → False := by
    intro a0
    have s5054 : (v k 12 46) ≠ 1 := (fun hw => l5054 k h hw)
    exact l1944 k a0 s5054

private theorem l5068 (k : Nat) (h : Excluded k) : ((v k 36 139) = 1) → False := by
    intro a0
    have s5060 : (v k 36 138) ≠ 0 := (fun hw => l5060 k h hw)
    exact l2136 k a0 s5060

private theorem l5069 (k : Nat) (h : Excluded k) : ((v k 36 139) = 2) → False := by
    intro a0
    have s5060 : (v k 36 138) ≠ 0 := (fun hw => l5060 k h hw)
    exact l2138 k a0 s5060

private theorem l5070 (k : Nat) (h : Excluded k) : ((v k 36 139) = 3) → False := by
    intro a0
    have s5060 : (v k 36 138) ≠ 0 := (fun hw => l5060 k h hw)
    exact l2141 k a0 s5060

private theorem l5072 (k : Nat) (h : Excluded k) : ((v k 72 276) = 0) → False := by
    intro a0
    have s5062 : (v k 18 69) ≠ 0 := (fun hw => l5062 k h hw)
    exact l4949 k s5062 a0

private theorem l5073 (k : Nat) (h : Excluded k) : ((v k 12 47) ≠ 1) → False := by
    intro a0
    have s5064 : (v k 12 47) ≠ 3 := (fun hw => l5064 k h hw)
    have s5052 : (v k 12 47) ≠ 0 := (fun hw => l5052 k h hw)
    have s5063 : (v k 12 47) ≠ 2 := (fun hw => l5063 k h hw)
    exact l50 k s5052 a0 s5063 s5064

private theorem l5082 (k : Nat) (h : Excluded k) : ((v k 36 139) ≠ 0) → False := by
    intro a0
    have s5069 : (v k 36 139) ≠ 2 := (fun hw => l5069 k h hw)
    have s5068 : (v k 36 139) ≠ 1 := (fun hw => l5068 k h hw)
    have s5070 : (v k 36 139) ≠ 3 := (fun hw => l5070 k h hw)
    exact l211 k a0 s5068 s5069 s5070

private theorem l5083 (k : Nat) (h : Excluded k) : ((v k 72 277) = 1) → False := by
    intro a0
    have s5072 : (v k 72 276) ≠ 0 := (fun hw => l5072 k h hw)
    exact l2338 k a0 s5072

private theorem l5087 (k : Nat) (h : Excluded k) : ((v k 36 141) = 1) → False := by
    intro a0
    have s5073 : (v k 12 47) = 1 := Classical.byContradiction (fun hw => l5073 k h hw)
    exact l2147 k a0 s5073

private theorem l5097 (k : Nat) (h : Excluded k) : ((v k 108 417) = 0) → False := by
    intro a0
    have s5082 : (v k 36 139) = 0 := Classical.byContradiction (fun hw => l5082 k h hw)
    exact l2455 k a0 s5082

private theorem l5098 (k : Nat) (h : Excluded k) : ((v k 72 277) ≠ 0) → False := by
    intro a0
    have s5083 : (v k 72 277) ≠ 1 := (fun hw => l5083 k h hw)
    exact l4941 k s5083 a0

private theorem l5110 (k : Nat) (h : Excluded k) : ((v k 108 418) = 0) → False := by
    intro a0
    have s5098 : (v k 72 277) = 0 := Classical.byContradiction (fun hw => l5098 k h hw)
    exact l4952 k h s5098 a0

private theorem l5122 (k : Nat) (h : Excluded k) : ((v k 108 419) ≠ 0) → False := by
    intro a0
    have s5110 : (v k 108 418) ≠ 0 := (fun hw => l5110 k h hw)
    exact l4926 k s5110 a0

private theorem l5123 (k : Nat) (h : Excluded k) : ((v k 54 209) ≠ 0) → False := by
    intro a0
    have s5110 : (v k 108 418) ≠ 0 := (fun hw => l5110 k h hw)
    have s5097 : (v k 108 417) ≠ 0 := (fun hw => l5097 k h hw)
    exact l4986 k a0 s5110 s5097

private theorem l5131 (k : Nat) (h : Excluded k) : ((v k 108 420) = 0) → False := by
    intro a0
    have s5122 : (v k 108 419) = 0 := Classical.byContradiction (fun hw => l5122 k h hw)
    exact l2492 k a0 s5122

private theorem l5138 (k : Nat) (h : Excluded k) : ((v k 54 210) = 0) → False := by
    intro a0
    have s5123 : (v k 54 209) = 0 := Classical.byContradiction (fun hw => l5123 k h hw)
    exact l2238 k a0 s5123

private theorem l5149 (k : Nat) (h : Excluded k) : ((v k 108 421) = 1) → False := by
    intro a0
    have s5131 : (v k 108 420) ≠ 0 := (fun hw => l5131 k h hw)
    exact l2512 k a0 s5131

private theorem l5150 (k : Nat) (h : Excluded k) : ((v k 54 211) = 1) → False := by
    intro a0
    have s5138 : (v k 54 210) ≠ 0 := (fun hw => l5138 k h hw)
    exact l2258 k a0 s5138

private theorem l5151 (k : Nat) (h : Excluded k) : ((v k 54 211) = 2) → False := by
    intro a0
    have s5138 : (v k 54 210) ≠ 0 := (fun hw => l5138 k h hw)
    exact l2260 k a0 s5138

private theorem l5152 (k : Nat) (h : Excluded k) : ((v k 54 211) = 3) → False := by
    intro a0
    have s5138 : (v k 54 210) ≠ 0 := (fun hw => l5138 k h hw)
    exact l2263 k a0 s5138

private theorem l5163 (k : Nat) (h : Excluded k) : ((v k 72 281) = 0) → False := by
    intro a0
    have s5149 : (v k 108 421) ≠ 1 := (fun hw => l5149 k h hw)
    exact l5050 k h s5149 a0

private theorem l5167 (k : Nat) (h : Excluded k) : ((v k 54 211) ≠ 0) → False := by
    intro a0
    have s5151 : (v k 54 211) ≠ 2 := (fun hw => l5151 k h hw)
    have s5150 : (v k 54 211) ≠ 1 := (fun hw => l5150 k h hw)
    have s5152 : (v k 54 211) ≠ 3 := (fun hw => l5152 k h hw)
    exact l309 k a0 s5150 s5151 s5152

private theorem l5182 (k : Nat) (h : Excluded k) : ((v k 72 280) ≠ 0) → False := by
    intro a0
    have s5163 : (v k 72 281) ≠ 0 := (fun hw => l5163 k h hw)
    exact l4987 k a0 s5163

private theorem l5188 (k : Nat) (h : Excluded k) : ((v k 54 212) = 0) → False := by
    intro a0
    have s5167 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l5167 k h hw)
    exact l2266 k a0 s5167

private theorem l5202 (k : Nat) (h : Excluded k) : ((v k 36 140) = 0) → False := by
    intro a0
    have s5182 : (v k 72 280) = 0 := Classical.byContradiction (fun hw => l5182 k h hw)
    exact l2361 k s5182 a0

private theorem l5220 (k : Nat) (h : Excluded k) : ((v k 36 141) ≠ 0) → False := by
    intro a0
    have s5202 : (v k 36 140) ≠ 0 := (fun hw => l5202 k h hw)
    have s5087 : (v k 36 141) ≠ 1 := (fun hw => l5087 k h hw)
    have s5052 : (v k 12 47) ≠ 0 := (fun hw => l5052 k h hw)
    exact l4985 k s5202 a0 s5087 s5052

private theorem l5236 (k : Nat) (h : Excluded k) : ((v k 72 282) = 0) → False := by
    intro a0
    have s5220 : (v k 36 141) = 0 := Classical.byContradiction (fun hw => l5220 k h hw)
    exact l2385 k a0 s5220

private theorem l5237 (k : Nat) (h : Excluded k) : ((v k 108 423) = 0) → False := by
    intro a0
    have s5220 : (v k 36 141) = 0 := Classical.byContradiction (fun hw => l5220 k h hw)
    exact l2535 k a0 s5220

private theorem l5251 (k : Nat) (h : Excluded k) : ((v k 72 283) = 1) → False := by
    intro a0
    have s5236 : (v k 72 282) ≠ 0 := (fun hw => l5236 k h hw)
    exact l2404 k a0 s5236

private theorem l5252 (k : Nat) (h : Excluded k) : ((v k 72 283) = 2) → False := by
    intro a0
    have s5236 : (v k 72 282) ≠ 0 := (fun hw => l5236 k h hw)
    exact l2406 k a0 s5236

private theorem l5253 (k : Nat) (h : Excluded k) : ((v k 72 283) = 3) → False := by
    intro a0
    have s5236 : (v k 72 282) ≠ 0 := (fun hw => l5236 k h hw)
    exact l2409 k a0 s5236

private theorem l5255 (k : Nat) (h : Excluded k) : ((v k 108 424) = 1) → False := by
    intro a0
    have s5237 : (v k 108 423) ≠ 0 := (fun hw => l5237 k h hw)
    have s5188 : (v k 54 212) ≠ 0 := (fun hw => l5188 k h hw)
    exact l2552 k a0 s5237 s5188

private theorem l5256 (k : Nat) (h : Excluded k) : ((v k 108 424) = 2) → False := by
    intro a0
    have s5237 : (v k 108 423) ≠ 0 := (fun hw => l5237 k h hw)
    have s5188 : (v k 54 212) ≠ 0 := (fun hw => l5188 k h hw)
    exact l2555 k a0 s5237 s5188

private theorem l5257 (k : Nat) (h : Excluded k) : ((v k 108 424) = 3) → False := by
    intro a0
    have s5237 : (v k 108 423) ≠ 0 := (fun hw => l5237 k h hw)
    have s5188 : (v k 54 212) ≠ 0 := (fun hw => l5188 k h hw)
    exact l2559 k a0 s5237 s5188

private theorem l5269 (k : Nat) (h : Excluded k) : ((v k 72 283) ≠ 0) → False := by
    intro a0
    have s5251 : (v k 72 283) ≠ 1 := (fun hw => l5251 k h hw)
    have s5252 : (v k 72 283) ≠ 2 := (fun hw => l5252 k h hw)
    have s5253 : (v k 72 283) ≠ 3 := (fun hw => l5253 k h hw)
    exact l400 k a0 s5251 s5252 s5253

private theorem l5275 (k : Nat) (h : Excluded k) : ((v k 108 424) ≠ 0) → False := by
    intro a0
    have s5256 : (v k 108 424) ≠ 2 := (fun hw => l5256 k h hw)
    have s5255 : (v k 108 424) ≠ 1 := (fun hw => l5255 k h hw)
    have s5257 : (v k 108 424) ≠ 3 := (fun hw => l5257 k h hw)
    exact l505 k a0 s5255 s5256 s5257

private theorem l5285 (k : Nat) (h : Excluded k) : ((v k 216 849) = 0) → False := by
    intro a0
    have s5269 : (v k 72 283) = 0 := Classical.byContradiction (fun hw => l5269 k h hw)
    exact l3135 k a0 s5269

private theorem l5287 (k : Nat) (h : Excluded k) : ((v k 108 425) = 0) → False := by
    intro a0
    have s5275 : (v k 108 424) = 0 := Classical.byContradiction (fun hw => l5275 k h hw)
    exact l2562 k a0 s5275

private theorem l5295 (k : Nat) (h : Excluded k) : False := by
    have s5287 : (v k 108 425) ≠ 0 := (fun hw => l5287 k h hw)
    have s5285 : (v k 216 849) ≠ 0 := (fun hw => l5285 k h hw)
    exact l4976 k h s5287 s5285

end W10

/-- A certified window for indices in [4956,5010), modulo translation by 1296. -/

theorem window10 (k n : Nat) (lo : 1296*k+4956 ≤ n) (hi : n < 1296*k+5010) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W10.l5295 k
  exact ⟨avoid 5010 (by omega) (by omega),
    avoid 5028 (by omega) (by omega),
    avoid 5046 (by omega) (by omega),
    avoid 5052 (by omega) (by omega),
    avoid 5064 (by omega) (by omega),
    avoid 5100 (by omega) (by omega),
    avoid 5124 (by omega) (by omega),
    avoid 5130 (by omega) (by omega)⟩

end IMark

end NHLocal
