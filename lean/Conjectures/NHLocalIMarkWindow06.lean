import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow06

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow06.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W06

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4620 ≠ 3 ∧ v k 1296 4626 ≠ 3 ∧ v k 1296 4668 ≠ 3 ∧ v k 1296 4686 ≠ 3 ∧ v k 1296 4692 ≠ 3 ∧ v k 1296 4716 ≠ 3 ∧ v k 1296 4758 ≠ 3 ∧ v k 1296 4764 ≠ 3 ∧ v k 1296 4776 ≠ 3 ∧ v k 1296 4794 ≠ 3

private theorem l9 (k : Nat) : ((v k 18 64) = 0) → ((v k 18 64) = 1) → False := distinct01 (v k 18 64)

private theorem l10 (k : Nat) : ((v k 18 64) = 0) → ((v k 18 64) = 2) → False := distinct02 (v k 18 64)

private theorem l15 (k : Nat) : ((v k 18 65) ≠ 0) → ((v k 18 65) ≠ 1) → ((v k 18 65) ≠ 2) → ((v k 18 65) ≠ 3) → False := allVals (v k 18 65)

private theorem l58 (k : Nat) : ((v k 36 127) = 0) → ((v k 36 127) = 1) → False := distinct01 (v k 36 127)

private theorem l61 (k : Nat) : ((v k 36 127) = 1) → ((v k 36 127) = 2) → False := distinct12 (v k 36 127)

private theorem l64 (k : Nat) : ((v k 36 128) ≠ 0) → ((v k 36 128) ≠ 1) → ((v k 36 128) ≠ 2) → ((v k 36 128) ≠ 3) → False := allVals (v k 36 128)

private theorem l68 (k : Nat) : ((v k 36 128) = 1) → ((v k 36 128) = 2) → False := distinct12 (v k 36 128)

private theorem l71 (k : Nat) : ((v k 36 129) ≠ 0) → ((v k 36 129) ≠ 1) → ((v k 36 129) ≠ 2) → ((v k 36 129) ≠ 3) → False := allVals (v k 36 129)

private theorem l79 (k : Nat) : ((v k 36 130) = 0) → ((v k 36 130) = 1) → False := distinct01 (v k 36 130)

private theorem l85 (k : Nat) : ((v k 36 131) ≠ 0) → ((v k 36 131) ≠ 1) → ((v k 36 131) ≠ 2) → ((v k 36 131) ≠ 3) → False := allVals (v k 36 131)

private theorem l99 (k : Nat) : ((v k 36 133) ≠ 0) → ((v k 36 133) ≠ 1) → ((v k 36 133) ≠ 2) → ((v k 36 133) ≠ 3) → False := allVals (v k 36 133)

private theorem l120 (k : Nat) : ((v k 48 172) ≠ 0) → ((v k 48 172) ≠ 1) → ((v k 48 172) ≠ 2) → ((v k 48 172) ≠ 3) → False := allVals (v k 48 172)

private theorem l169 (k : Nat) : ((v k 54 193) ≠ 0) → ((v k 54 193) ≠ 1) → ((v k 54 193) ≠ 2) → ((v k 54 193) ≠ 3) → False := allVals (v k 54 193)

private theorem l197 (k : Nat) : ((v k 54 199) ≠ 0) → ((v k 54 199) ≠ 1) → ((v k 54 199) ≠ 2) → ((v k 54 199) ≠ 3) → False := allVals (v k 54 199)

private theorem l201 (k : Nat) : ((v k 54 199) = 1) → ((v k 54 199) = 2) → False := distinct12 (v k 54 199)

private theorem l206 (k : Nat) : ((v k 72 255) = 0) → ((v k 72 255) = 2) → False := distinct02 (v k 72 255)

private theorem l211 (k : Nat) : ((v k 72 256) ≠ 0) → ((v k 72 256) ≠ 1) → ((v k 72 256) ≠ 2) → ((v k 72 256) ≠ 3) → False := allVals (v k 72 256)

private theorem l219 (k : Nat) : ((v k 72 257) = 0) → ((v k 72 257) = 1) → False := distinct01 (v k 72 257)

private theorem l225 (k : Nat) : ((v k 72 258) ≠ 0) → ((v k 72 258) ≠ 1) → ((v k 72 258) ≠ 2) → ((v k 72 258) ≠ 3) → False := allVals (v k 72 258)

private theorem l226 (k : Nat) : ((v k 72 258) = 0) → ((v k 72 258) = 1) → False := distinct01 (v k 72 258)

private theorem l232 (k : Nat) : ((v k 72 259) ≠ 0) → ((v k 72 259) ≠ 1) → ((v k 72 259) ≠ 2) → ((v k 72 259) ≠ 3) → False := allVals (v k 72 259)

private theorem l254 (k : Nat) : ((v k 72 262) = 0) → ((v k 72 262) = 1) → False := distinct01 (v k 72 262)

private theorem l255 (k : Nat) : ((v k 72 262) = 0) → ((v k 72 262) = 2) → False := distinct02 (v k 72 262)

private theorem l260 (k : Nat) : ((v k 72 263) ≠ 0) → ((v k 72 263) ≠ 1) → ((v k 72 263) ≠ 2) → ((v k 72 263) ≠ 3) → False := allVals (v k 72 263)

private theorem l268 (k : Nat) : ((v k 72 264) = 0) → ((v k 72 264) = 1) → False := distinct01 (v k 72 264)

private theorem l274 (k : Nat) : ((v k 72 265) ≠ 0) → ((v k 72 265) ≠ 1) → ((v k 72 265) ≠ 2) → ((v k 72 265) ≠ 3) → False := allVals (v k 72 265)

private theorem l276 (k : Nat) : ((v k 72 265) = 0) → ((v k 72 265) = 2) → False := distinct02 (v k 72 265)

private theorem l316 (k : Nat) : ((v k 108 379) ≠ 0) → ((v k 108 379) ≠ 1) → ((v k 108 379) ≠ 2) → ((v k 108 379) ≠ 3) → False := allVals (v k 108 379)

private theorem l330 (k : Nat) : ((v k 108 381) ≠ 0) → ((v k 108 381) ≠ 1) → ((v k 108 381) ≠ 2) → ((v k 108 381) ≠ 3) → False := allVals (v k 108 381)

private theorem l344 (k : Nat) : ((v k 108 383) ≠ 0) → ((v k 108 383) ≠ 1) → ((v k 108 383) ≠ 2) → ((v k 108 383) ≠ 3) → False := allVals (v k 108 383)

private theorem l351 (k : Nat) : ((v k 108 384) ≠ 0) → ((v k 108 384) ≠ 1) → ((v k 108 384) ≠ 2) → ((v k 108 384) ≠ 3) → False := allVals (v k 108 384)

private theorem l358 (k : Nat) : ((v k 108 385) ≠ 0) → ((v k 108 385) ≠ 1) → ((v k 108 385) ≠ 2) → ((v k 108 385) ≠ 3) → False := allVals (v k 108 385)

private theorem l359 (k : Nat) : ((v k 108 385) = 0) → ((v k 108 385) = 1) → False := distinct01 (v k 108 385)

private theorem l372 (k : Nat) : ((v k 108 387) ≠ 0) → ((v k 108 387) ≠ 1) → ((v k 108 387) ≠ 2) → ((v k 108 387) ≠ 3) → False := allVals (v k 108 387)

private theorem l387 (k : Nat) : ((v k 108 389) = 0) → ((v k 108 389) = 1) → False := distinct01 (v k 108 389)

private theorem l394 (k : Nat) : ((v k 108 390) = 0) → ((v k 108 390) = 1) → False := distinct01 (v k 108 390)

private theorem l395 (k : Nat) : ((v k 108 390) = 0) → ((v k 108 390) = 2) → False := distinct02 (v k 108 390)

private theorem l400 (k : Nat) : ((v k 108 391) ≠ 0) → ((v k 108 391) ≠ 1) → ((v k 108 391) ≠ 2) → ((v k 108 391) ≠ 3) → False := allVals (v k 108 391)

private theorem l414 (k : Nat) : ((v k 108 393) ≠ 0) → ((v k 108 393) ≠ 1) → ((v k 108 393) ≠ 2) → ((v k 108 393) ≠ 3) → False := allVals (v k 108 393)

private theorem l429 (k : Nat) : ((v k 108 396) = 0) → ((v k 108 396) = 1) → False := distinct01 (v k 108 396)

private theorem l435 (k : Nat) : ((v k 108 397) ≠ 0) → ((v k 108 397) ≠ 1) → ((v k 108 397) ≠ 2) → ((v k 108 397) ≠ 3) → False := allVals (v k 108 397)

private theorem l436 (k : Nat) : ((v k 108 397) = 0) → ((v k 108 397) = 1) → False := distinct01 (v k 108 397)

private theorem l437 (k : Nat) : ((v k 108 397) = 0) → ((v k 108 397) = 2) → False := distinct02 (v k 108 397)

private theorem l442 (k : Nat) : ((v k 108 398) ≠ 0) → ((v k 108 398) ≠ 1) → ((v k 108 398) ≠ 2) → ((v k 108 398) ≠ 3) → False := allVals (v k 108 398)

private theorem l446 (k : Nat) : ((v k 108 398) = 1) → ((v k 108 398) = 2) → False := distinct12 (v k 108 398)

private theorem l449 (k : Nat) : ((v k 108 399) ≠ 0) → ((v k 108 399) ≠ 1) → ((v k 108 399) ≠ 2) → ((v k 108 399) ≠ 3) → False := allVals (v k 108 399)

private theorem l464 (k : Nat) : ((v k 144 510) = 0) → ((v k 144 510) = 1) → False := distinct01 (v k 144 510)

private theorem l470 (k : Nat) : ((v k 144 511) ≠ 0) → ((v k 144 511) ≠ 1) → ((v k 144 511) ≠ 2) → ((v k 144 511) ≠ 3) → False := allVals (v k 144 511)

private theorem l477 (k : Nat) : ((v k 144 512) ≠ 0) → ((v k 144 512) ≠ 1) → ((v k 144 512) ≠ 2) → ((v k 144 512) ≠ 3) → False := allVals (v k 144 512)

private theorem l512 (k : Nat) : ((v k 144 519) ≠ 0) → ((v k 144 519) ≠ 1) → ((v k 144 519) ≠ 2) → ((v k 144 519) ≠ 3) → False := allVals (v k 144 519)

private theorem l520 (k : Nat) : ((v k 144 520) = 0) → ((v k 144 520) = 1) → False := distinct01 (v k 144 520)

private theorem l526 (k : Nat) : ((v k 144 521) ≠ 0) → ((v k 144 521) ≠ 1) → ((v k 144 521) ≠ 2) → ((v k 144 521) ≠ 3) → False := allVals (v k 144 521)

private theorem l589 (k : Nat) : ((v k 162 577) ≠ 0) → ((v k 162 577) ≠ 1) → ((v k 162 577) ≠ 2) → ((v k 162 577) ≠ 3) → False := allVals (v k 162 577)

private theorem l597 (k : Nat) : ((v k 162 582) = 0) → ((v k 162 582) = 1) → False := distinct01 (v k 162 582)

private theorem l603 (k : Nat) : ((v k 162 583) ≠ 0) → ((v k 162 583) ≠ 1) → ((v k 162 583) ≠ 2) → ((v k 162 583) ≠ 3) → False := allVals (v k 162 583)

private theorem l632 (k : Nat) : ((v k 162 588) = 0) → ((v k 162 588) = 1) → False := distinct01 (v k 162 588)

private theorem l638 (k : Nat) : ((v k 162 589) ≠ 0) → ((v k 162 589) ≠ 1) → ((v k 162 589) ≠ 2) → ((v k 162 589) ≠ 3) → False := allVals (v k 162 589)

private theorem l653 (k : Nat) : ((v k 162 594) = 0) → ((v k 162 594) = 1) → False := distinct01 (v k 162 594)

private theorem l659 (k : Nat) : ((v k 162 595) ≠ 0) → ((v k 162 595) ≠ 1) → ((v k 162 595) ≠ 2) → ((v k 162 595) ≠ 3) → False := allVals (v k 162 595)

private theorem l667 (k : Nat) : ((v k 162 596) = 0) → ((v k 162 596) = 1) → False := distinct01 (v k 162 596)

private theorem l668 (k : Nat) : ((v k 162 596) = 0) → ((v k 162 596) = 2) → False := distinct02 (v k 162 596)

private theorem l694 (k : Nat) : ((v k 216 767) ≠ 0) → ((v k 216 767) ≠ 1) → ((v k 216 767) ≠ 2) → ((v k 216 767) ≠ 3) → False := allVals (v k 216 767)

private theorem l702 (k : Nat) : ((v k 216 768) = 0) → ((v k 216 768) = 1) → False := distinct01 (v k 216 768)

private theorem l703 (k : Nat) : ((v k 216 768) = 0) → ((v k 216 768) = 2) → False := distinct02 (v k 216 768)

private theorem l708 (k : Nat) : ((v k 216 769) ≠ 0) → ((v k 216 769) ≠ 1) → ((v k 216 769) ≠ 2) → ((v k 216 769) ≠ 3) → False := allVals (v k 216 769)

private theorem l715 (k : Nat) : ((v k 216 770) ≠ 0) → ((v k 216 770) ≠ 1) → ((v k 216 770) ≠ 2) → ((v k 216 770) ≠ 3) → False := allVals (v k 216 770)

private theorem l722 (k : Nat) : ((v k 216 771) ≠ 0) → ((v k 216 771) ≠ 1) → ((v k 216 771) ≠ 2) → ((v k 216 771) ≠ 3) → False := allVals (v k 216 771)

private theorem l738 (k : Nat) : ((v k 216 774) = 0) → ((v k 216 774) = 2) → False := distinct02 (v k 216 774)

private theorem l743 (k : Nat) : ((v k 216 775) ≠ 0) → ((v k 216 775) ≠ 1) → ((v k 216 775) ≠ 2) → ((v k 216 775) ≠ 3) → False := allVals (v k 216 775)

private theorem l757 (k : Nat) : ((v k 216 777) ≠ 0) → ((v k 216 777) ≠ 1) → ((v k 216 777) ≠ 2) → ((v k 216 777) ≠ 3) → False := allVals (v k 216 777)

private theorem l764 (k : Nat) : ((v k 216 778) ≠ 0) → ((v k 216 778) ≠ 1) → ((v k 216 778) ≠ 2) → ((v k 216 778) ≠ 3) → False := allVals (v k 216 778)

private theorem l772 (k : Nat) : ((v k 216 780) = 0) → ((v k 216 780) = 1) → False := distinct01 (v k 216 780)

private theorem l773 (k : Nat) : ((v k 216 780) = 0) → ((v k 216 780) = 2) → False := distinct02 (v k 216 780)

private theorem l778 (k : Nat) : ((v k 216 781) ≠ 0) → ((v k 216 781) ≠ 1) → ((v k 216 781) ≠ 2) → ((v k 216 781) ≠ 3) → False := allVals (v k 216 781)

private theorem l779 (k : Nat) : ((v k 216 781) = 0) → ((v k 216 781) = 1) → False := distinct01 (v k 216 781)

private theorem l785 (k : Nat) : ((v k 216 782) ≠ 0) → ((v k 216 782) ≠ 1) → ((v k 216 782) ≠ 2) → ((v k 216 782) ≠ 3) → False := allVals (v k 216 782)

private theorem l792 (k : Nat) : ((v k 216 783) ≠ 0) → ((v k 216 783) ≠ 1) → ((v k 216 783) ≠ 2) → ((v k 216 783) ≠ 3) → False := allVals (v k 216 783)

private theorem l800 (k : Nat) : ((v k 216 784) = 0) → ((v k 216 784) = 1) → False := distinct01 (v k 216 784)

private theorem l801 (k : Nat) : ((v k 216 784) = 0) → ((v k 216 784) = 2) → False := distinct02 (v k 216 784)

private theorem l806 (k : Nat) : ((v k 216 785) ≠ 0) → ((v k 216 785) ≠ 1) → ((v k 216 785) ≠ 2) → ((v k 216 785) ≠ 3) → False := allVals (v k 216 785)

private theorem l813 (k : Nat) : ((v k 216 786) ≠ 0) → ((v k 216 786) ≠ 1) → ((v k 216 786) ≠ 2) → ((v k 216 786) ≠ 3) → False := allVals (v k 216 786)

private theorem l821 (k : Nat) : ((v k 216 792) = 0) → ((v k 216 792) = 1) → False := distinct01 (v k 216 792)

private theorem l827 (k : Nat) : ((v k 216 793) ≠ 0) → ((v k 216 793) ≠ 1) → ((v k 216 793) ≠ 2) → ((v k 216 793) ≠ 3) → False := allVals (v k 216 793)

private theorem l828 (k : Nat) : ((v k 216 793) = 0) → ((v k 216 793) = 1) → False := distinct01 (v k 216 793)

private theorem l831 (k : Nat) : ((v k 216 793) = 1) → ((v k 216 793) = 2) → False := distinct12 (v k 216 793)

private theorem l834 (k : Nat) : ((v k 216 794) ≠ 0) → ((v k 216 794) ≠ 1) → ((v k 216 794) ≠ 2) → ((v k 216 794) ≠ 3) → False := allVals (v k 216 794)

private theorem l841 (k : Nat) : ((v k 216 795) ≠ 0) → ((v k 216 795) ≠ 1) → ((v k 216 795) ≠ 2) → ((v k 216 795) ≠ 3) → False := allVals (v k 216 795)

private theorem l842 (k : Nat) : ((v k 216 795) = 0) → ((v k 216 795) = 1) → False := distinct01 (v k 216 795)

private theorem l843 (k : Nat) : ((v k 216 795) = 0) → ((v k 216 795) = 2) → False := distinct02 (v k 216 795)

private theorem l848 (k : Nat) : ((v k 216 796) ≠ 0) → ((v k 216 796) ≠ 1) → ((v k 216 796) ≠ 2) → ((v k 216 796) ≠ 3) → False := allVals (v k 216 796)

private theorem l862 (k : Nat) : ((v k 216 798) ≠ 0) → ((v k 216 798) ≠ 1) → ((v k 216 798) ≠ 2) → ((v k 216 798) ≠ 3) → False := allVals (v k 216 798)

private theorem l863 (k : Nat) : ((v k 216 798) = 0) → ((v k 216 798) = 1) → False := distinct01 (v k 216 798)

private theorem l869 (k : Nat) : ((v k 216 799) ≠ 0) → ((v k 216 799) ≠ 1) → ((v k 216 799) ≠ 2) → ((v k 216 799) ≠ 3) → False := allVals (v k 216 799)

private theorem l885 (k : Nat) : ((v k 324 1152) = 0) → ((v k 324 1152) = 2) → False := distinct02 (v k 324 1152)

private theorem l890 (k : Nat) : ((v k 324 1153) ≠ 0) → ((v k 324 1153) ≠ 1) → ((v k 324 1153) ≠ 2) → ((v k 324 1153) ≠ 3) → False := allVals (v k 324 1153)

private theorem l904 (k : Nat) : ((v k 324 1155) ≠ 0) → ((v k 324 1155) ≠ 1) → ((v k 324 1155) ≠ 2) → ((v k 324 1155) ≠ 3) → False := allVals (v k 324 1155)

private theorem l926 (k : Nat) : ((v k 324 1164) = 0) → ((v k 324 1164) = 1) → False := distinct01 (v k 324 1164)

private theorem l932 (k : Nat) : ((v k 324 1165) ≠ 0) → ((v k 324 1165) ≠ 1) → ((v k 324 1165) ≠ 2) → ((v k 324 1165) ≠ 3) → False := allVals (v k 324 1165)

private theorem l946 (k : Nat) : ((v k 324 1167) ≠ 0) → ((v k 324 1167) ≠ 1) → ((v k 324 1167) ≠ 2) → ((v k 324 1167) ≠ 3) → False := allVals (v k 324 1167)

private theorem l960 (k : Nat) : ((v k 324 1169) ≠ 0) → ((v k 324 1169) ≠ 1) → ((v k 324 1169) ≠ 2) → ((v k 324 1169) ≠ 3) → False := allVals (v k 324 1169)

private theorem l968 (k : Nat) : ((v k 324 1170) = 0) → ((v k 324 1170) = 1) → False := distinct01 (v k 324 1170)

private theorem l969 (k : Nat) : ((v k 324 1170) = 0) → ((v k 324 1170) = 2) → False := distinct02 (v k 324 1170)

private theorem l974 (k : Nat) : ((v k 324 1171) ≠ 0) → ((v k 324 1171) ≠ 1) → ((v k 324 1171) ≠ 2) → ((v k 324 1171) ≠ 3) → False := allVals (v k 324 1171)

private theorem l1003 (k : Nat) : ((v k 324 1176) = 0) → ((v k 324 1176) = 1) → False := distinct01 (v k 324 1176)

private theorem l1004 (k : Nat) : ((v k 324 1176) = 0) → ((v k 324 1176) = 2) → False := distinct02 (v k 324 1176)

private theorem l1009 (k : Nat) : ((v k 324 1177) ≠ 0) → ((v k 324 1177) ≠ 1) → ((v k 324 1177) ≠ 2) → ((v k 324 1177) ≠ 3) → False := allVals (v k 324 1177)

private theorem l1044 (k : Nat) : ((v k 324 1189) ≠ 0) → ((v k 324 1189) ≠ 1) → ((v k 324 1189) ≠ 2) → ((v k 324 1189) ≠ 3) → False := allVals (v k 324 1189)

private theorem l1058 (k : Nat) : ((v k 324 1191) ≠ 0) → ((v k 324 1191) ≠ 1) → ((v k 324 1191) ≠ 2) → ((v k 324 1191) ≠ 3) → False := allVals (v k 324 1191)

private theorem l1062 (k : Nat) : ((v k 324 1191) = 1) → ((v k 324 1191) = 2) → False := distinct12 (v k 324 1191)

private theorem l1065 (k : Nat) : ((v k 324 1192) ≠ 0) → ((v k 324 1192) ≠ 1) → ((v k 324 1192) ≠ 2) → ((v k 324 1192) ≠ 3) → False := allVals (v k 324 1192)

private theorem l1072 (k : Nat) : ((v k 324 1193) ≠ 0) → ((v k 324 1193) ≠ 1) → ((v k 324 1193) ≠ 2) → ((v k 324 1193) ≠ 3) → False := allVals (v k 324 1193)

private theorem l1114 (k : Nat) : ((v k 432 1539) ≠ 0) → ((v k 432 1539) ≠ 1) → ((v k 432 1539) ≠ 2) → ((v k 432 1539) ≠ 3) → False := allVals (v k 432 1539)

private theorem l1121 (k : Nat) : ((v k 432 1540) ≠ 0) → ((v k 432 1540) ≠ 1) → ((v k 432 1540) ≠ 2) → ((v k 432 1540) ≠ 3) → False := allVals (v k 432 1540)

private theorem l1122 (k : Nat) : ((v k 432 1540) = 0) → ((v k 432 1540) = 1) → False := distinct01 (v k 432 1540)

private theorem l1123 (k : Nat) : ((v k 432 1540) = 0) → ((v k 432 1540) = 2) → False := distinct02 (v k 432 1540)

private theorem l1128 (k : Nat) : ((v k 432 1541) ≠ 0) → ((v k 432 1541) ≠ 1) → ((v k 432 1541) ≠ 2) → ((v k 432 1541) ≠ 3) → False := allVals (v k 432 1541)

private theorem l1135 (k : Nat) : ((v k 432 1542) ≠ 0) → ((v k 432 1542) ≠ 1) → ((v k 432 1542) ≠ 2) → ((v k 432 1542) ≠ 3) → False := allVals (v k 432 1542)

private theorem l1156 (k : Nat) : ((v k 432 1555) ≠ 0) → ((v k 432 1555) ≠ 1) → ((v k 432 1555) ≠ 2) → ((v k 432 1555) ≠ 3) → False := allVals (v k 432 1555)

private theorem l1163 (k : Nat) : ((v k 432 1556) ≠ 0) → ((v k 432 1556) ≠ 1) → ((v k 432 1556) ≠ 2) → ((v k 432 1556) ≠ 3) → False := allVals (v k 432 1556)

private theorem l1184 (k : Nat) : ((v k 432 1561) ≠ 0) → ((v k 432 1561) ≠ 1) → ((v k 432 1561) ≠ 2) → ((v k 432 1561) ≠ 3) → False := allVals (v k 432 1561)

private theorem l1191 (k : Nat) : ((v k 432 1562) ≠ 0) → ((v k 432 1562) ≠ 1) → ((v k 432 1562) ≠ 2) → ((v k 432 1562) ≠ 3) → False := allVals (v k 432 1562)

private theorem l1198 (k : Nat) : ((v k 432 1563) ≠ 0) → ((v k 432 1563) ≠ 1) → ((v k 432 1563) ≠ 2) → ((v k 432 1563) ≠ 3) → False := allVals (v k 432 1563)

private theorem l1205 (k : Nat) : ((v k 432 1564) ≠ 0) → ((v k 432 1564) ≠ 1) → ((v k 432 1564) ≠ 2) → ((v k 432 1564) ≠ 3) → False := allVals (v k 432 1564)

private theorem l1220 (k : Nat) : ((v k 432 1570) = 0) → ((v k 432 1570) = 1) → False := distinct01 (v k 432 1570)

private theorem l1226 (k : Nat) : ((v k 432 1571) ≠ 0) → ((v k 432 1571) ≠ 1) → ((v k 432 1571) ≠ 2) → ((v k 432 1571) ≠ 3) → False := allVals (v k 432 1571)

private theorem l1233 (k : Nat) : ((v k 432 1572) ≠ 0) → ((v k 432 1572) ≠ 1) → ((v k 432 1572) ≠ 2) → ((v k 432 1572) ≠ 3) → False := allVals (v k 432 1572)

private theorem l1254 (k : Nat) : ((v k 432 1585) ≠ 0) → ((v k 432 1585) ≠ 1) → ((v k 432 1585) ≠ 2) → ((v k 432 1585) ≠ 3) → False := allVals (v k 432 1585)

private theorem l1261 (k : Nat) : ((v k 432 1586) ≠ 0) → ((v k 432 1586) ≠ 1) → ((v k 432 1586) ≠ 2) → ((v k 432 1586) ≠ 3) → False := allVals (v k 432 1586)

private theorem l1270 (k : Nat) : ((v k 432 1587) = 0) → ((v k 432 1587) = 2) → False := distinct02 (v k 432 1587)

private theorem l1275 (k : Nat) : ((v k 432 1588) ≠ 0) → ((v k 432 1588) ≠ 1) → ((v k 432 1588) ≠ 2) → ((v k 432 1588) ≠ 3) → False := allVals (v k 432 1588)

private theorem l1289 (k : Nat) : ((v k 432 1590) ≠ 0) → ((v k 432 1590) ≠ 1) → ((v k 432 1590) ≠ 2) → ((v k 432 1590) ≠ 3) → False := allVals (v k 432 1590)

private theorem l1290 (k : Nat) : ((v k 432 1590) = 0) → ((v k 432 1590) = 1) → False := distinct01 (v k 432 1590)

private theorem l1296 (k : Nat) : ((v k 432 1591) ≠ 0) → ((v k 432 1591) ≠ 1) → ((v k 432 1591) ≠ 2) → ((v k 432 1591) ≠ 3) → False := allVals (v k 432 1591)

private theorem l1303 (k : Nat) : ((v k 432 1592) ≠ 0) → ((v k 432 1592) ≠ 1) → ((v k 432 1592) ≠ 2) → ((v k 432 1592) ≠ 3) → False := allVals (v k 432 1592)

private theorem l1318 (k : Nat) : ((v k 432 1596) = 0) → ((v k 432 1596) = 1) → False := distinct01 (v k 432 1596)

private theorem l1324 (k : Nat) : ((v k 432 1597) ≠ 0) → ((v k 432 1597) ≠ 1) → ((v k 432 1597) ≠ 2) → ((v k 432 1597) ≠ 3) → False := allVals (v k 432 1597)

private theorem l1331 (k : Nat) : ((v k 432 1598) ≠ 0) → ((v k 432 1598) ≠ 1) → ((v k 432 1598) ≠ 2) → ((v k 432 1598) ≠ 3) → False := allVals (v k 432 1598)

private theorem l1352 (k : Nat) : ((v k 648 2308) ≠ 0) → ((v k 648 2308) ≠ 1) → ((v k 648 2308) ≠ 2) → ((v k 648 2308) ≠ 3) → False := allVals (v k 648 2308)

private theorem l1353 (k : Nat) : ((v k 648 2308) = 0) → ((v k 648 2308) = 1) → False := distinct01 (v k 648 2308)

private theorem l1354 (k : Nat) : ((v k 648 2308) = 0) → ((v k 648 2308) = 2) → False := distinct02 (v k 648 2308)

private theorem l1359 (k : Nat) : ((v k 648 2309) ≠ 0) → ((v k 648 2309) ≠ 1) → ((v k 648 2309) ≠ 2) → ((v k 648 2309) ≠ 3) → False := allVals (v k 648 2309)

private theorem l1366 (k : Nat) : ((v k 648 2310) ≠ 0) → ((v k 648 2310) ≠ 1) → ((v k 648 2310) ≠ 2) → ((v k 648 2310) ≠ 3) → False := allVals (v k 648 2310)

private theorem l1373 (k : Nat) : ((v k 648 2311) ≠ 0) → ((v k 648 2311) ≠ 1) → ((v k 648 2311) ≠ 2) → ((v k 648 2311) ≠ 3) → False := allVals (v k 648 2311)

private theorem l1387 (k : Nat) : ((v k 648 2313) ≠ 0) → ((v k 648 2313) ≠ 1) → ((v k 648 2313) ≠ 2) → ((v k 648 2313) ≠ 3) → False := allVals (v k 648 2313)

private theorem l1408 (k : Nat) : ((v k 648 2332) ≠ 0) → ((v k 648 2332) ≠ 1) → ((v k 648 2332) ≠ 2) → ((v k 648 2332) ≠ 3) → False := allVals (v k 648 2332)

private theorem l1415 (k : Nat) : ((v k 648 2333) ≠ 0) → ((v k 648 2333) ≠ 1) → ((v k 648 2333) ≠ 2) → ((v k 648 2333) ≠ 3) → False := allVals (v k 648 2333)

private theorem l1422 (k : Nat) : ((v k 648 2334) ≠ 0) → ((v k 648 2334) ≠ 1) → ((v k 648 2334) ≠ 2) → ((v k 648 2334) ≠ 3) → False := allVals (v k 648 2334)

private theorem l1443 (k : Nat) : ((v k 648 2343) ≠ 0) → ((v k 648 2343) ≠ 1) → ((v k 648 2343) ≠ 2) → ((v k 648 2343) ≠ 3) → False := allVals (v k 648 2343)

private theorem l1450 (k : Nat) : ((v k 648 2344) ≠ 0) → ((v k 648 2344) ≠ 1) → ((v k 648 2344) ≠ 2) → ((v k 648 2344) ≠ 3) → False := allVals (v k 648 2344)

private theorem l1464 (k : Nat) : ((v k 648 2346) ≠ 0) → ((v k 648 2346) ≠ 1) → ((v k 648 2346) ≠ 2) → ((v k 648 2346) ≠ 3) → False := allVals (v k 648 2346)

private theorem l1485 (k : Nat) : ((v k 648 2356) ≠ 0) → ((v k 648 2356) ≠ 1) → ((v k 648 2356) ≠ 2) → ((v k 648 2356) ≠ 3) → False := allVals (v k 648 2356)

private theorem l1499 (k : Nat) : ((v k 648 2358) ≠ 0) → ((v k 648 2358) ≠ 1) → ((v k 648 2358) ≠ 2) → ((v k 648 2358) ≠ 3) → False := allVals (v k 648 2358)

private theorem l1515 (k : Nat) : ((v k 648 2376) = 0) → ((v k 648 2376) = 2) → False := distinct02 (v k 648 2376)

private theorem l1520 (k : Nat) : ((v k 648 2377) ≠ 0) → ((v k 648 2377) ≠ 1) → ((v k 648 2377) ≠ 2) → ((v k 648 2377) ≠ 3) → False := allVals (v k 648 2377)

private theorem l1534 (k : Nat) : ((v k 648 2379) ≠ 0) → ((v k 648 2379) ≠ 1) → ((v k 648 2379) ≠ 2) → ((v k 648 2379) ≠ 3) → False := allVals (v k 648 2379)

private theorem l1541 (k : Nat) : ((v k 648 2380) ≠ 0) → ((v k 648 2380) ≠ 1) → ((v k 648 2380) ≠ 2) → ((v k 648 2380) ≠ 3) → False := allVals (v k 648 2380)

private theorem l1548 (k : Nat) : ((v k 648 2381) ≠ 0) → ((v k 648 2381) ≠ 1) → ((v k 648 2381) ≠ 2) → ((v k 648 2381) ≠ 3) → False := allVals (v k 648 2381)

private theorem l1555 (k : Nat) : ((v k 648 2382) ≠ 0) → ((v k 648 2382) ≠ 1) → ((v k 648 2382) ≠ 2) → ((v k 648 2382) ≠ 3) → False := allVals (v k 648 2382)

private theorem l1562 (k : Nat) : ((v k 648 2383) ≠ 0) → ((v k 648 2383) ≠ 1) → ((v k 648 2383) ≠ 2) → ((v k 648 2383) ≠ 3) → False := allVals (v k 648 2383)

private theorem l1576 (k : Nat) : ((v k 648 2385) ≠ 0) → ((v k 648 2385) ≠ 1) → ((v k 648 2385) ≠ 2) → ((v k 648 2385) ≠ 3) → False := allVals (v k 648 2385)

private theorem l1590 (k : Nat) : ((v k 648 2387) ≠ 0) → ((v k 648 2387) ≠ 1) → ((v k 648 2387) ≠ 2) → ((v k 648 2387) ≠ 3) → False := allVals (v k 648 2387)

private theorem l1597 (k : Nat) : ((v k 648 2388) ≠ 0) → ((v k 648 2388) ≠ 1) → ((v k 648 2388) ≠ 2) → ((v k 648 2388) ≠ 3) → False := allVals (v k 648 2388)

private theorem l1613 (k : Nat) : ((v k 648 2394) = 0) → ((v k 648 2394) = 2) → False := distinct02 (v k 648 2394)

private theorem l1618 (k : Nat) : ((v k 648 2395) ≠ 0) → ((v k 648 2395) ≠ 1) → ((v k 648 2395) ≠ 2) → ((v k 648 2395) ≠ 3) → False := allVals (v k 648 2395)

private theorem l1632 (k : Nat) : ((v k 648 2397) ≠ 0) → ((v k 648 2397) ≠ 1) → ((v k 648 2397) ≠ 2) → ((v k 648 2397) ≠ 3) → False := allVals (v k 648 2397)

private theorem l1653 (k : Nat) : ((v k 1296 4618) ≠ 0) → ((v k 1296 4618) ≠ 1) → ((v k 1296 4618) ≠ 2) → ((v k 1296 4618) ≠ 3) → False := allVals (v k 1296 4618)

private theorem l1655 (k : Nat) : ((v k 1296 4618) = 0) → ((v k 1296 4618) = 2) → False := distinct02 (v k 1296 4618)

private theorem l1660 (k : Nat) : ((v k 1296 4619) ≠ 0) → ((v k 1296 4619) ≠ 1) → ((v k 1296 4619) ≠ 2) → ((v k 1296 4619) ≠ 3) → False := allVals (v k 1296 4619)

private theorem l1667 (k : Nat) : ((v k 1296 4620) ≠ 0) → ((v k 1296 4620) ≠ 1) → ((v k 1296 4620) ≠ 2) → ((v k 1296 4620) ≠ 3) → False := allVals (v k 1296 4620)

private theorem l1688 (k : Nat) : ((v k 1296 4624) ≠ 0) → ((v k 1296 4624) ≠ 1) → ((v k 1296 4624) ≠ 2) → ((v k 1296 4624) ≠ 3) → False := allVals (v k 1296 4624)

private theorem l1690 (k : Nat) : ((v k 1296 4624) = 0) → ((v k 1296 4624) = 2) → False := distinct02 (v k 1296 4624)

private theorem l1695 (k : Nat) : ((v k 1296 4625) ≠ 0) → ((v k 1296 4625) ≠ 1) → ((v k 1296 4625) ≠ 2) → ((v k 1296 4625) ≠ 3) → False := allVals (v k 1296 4625)

private theorem l1702 (k : Nat) : ((v k 1296 4626) ≠ 0) → ((v k 1296 4626) ≠ 1) → ((v k 1296 4626) ≠ 2) → ((v k 1296 4626) ≠ 3) → False := allVals (v k 1296 4626)

private theorem l1723 (k : Nat) : ((v k 1296 4666) ≠ 0) → ((v k 1296 4666) ≠ 1) → ((v k 1296 4666) ≠ 2) → ((v k 1296 4666) ≠ 3) → False := allVals (v k 1296 4666)

private theorem l1725 (k : Nat) : ((v k 1296 4666) = 0) → ((v k 1296 4666) = 2) → False := distinct02 (v k 1296 4666)

private theorem l1730 (k : Nat) : ((v k 1296 4667) ≠ 0) → ((v k 1296 4667) ≠ 1) → ((v k 1296 4667) ≠ 2) → ((v k 1296 4667) ≠ 3) → False := allVals (v k 1296 4667)

private theorem l1737 (k : Nat) : ((v k 1296 4668) ≠ 0) → ((v k 1296 4668) ≠ 1) → ((v k 1296 4668) ≠ 2) → ((v k 1296 4668) ≠ 3) → False := allVals (v k 1296 4668)

private theorem l1758 (k : Nat) : ((v k 1296 4684) ≠ 0) → ((v k 1296 4684) ≠ 1) → ((v k 1296 4684) ≠ 2) → ((v k 1296 4684) ≠ 3) → False := allVals (v k 1296 4684)

private theorem l1765 (k : Nat) : ((v k 1296 4685) ≠ 0) → ((v k 1296 4685) ≠ 1) → ((v k 1296 4685) ≠ 2) → ((v k 1296 4685) ≠ 3) → False := allVals (v k 1296 4685)

private theorem l1772 (k : Nat) : ((v k 1296 4686) ≠ 0) → ((v k 1296 4686) ≠ 1) → ((v k 1296 4686) ≠ 2) → ((v k 1296 4686) ≠ 3) → False := allVals (v k 1296 4686)

private theorem l1793 (k : Nat) : ((v k 1296 4690) ≠ 0) → ((v k 1296 4690) ≠ 1) → ((v k 1296 4690) ≠ 2) → ((v k 1296 4690) ≠ 3) → False := allVals (v k 1296 4690)

private theorem l1795 (k : Nat) : ((v k 1296 4690) = 0) → ((v k 1296 4690) = 2) → False := distinct02 (v k 1296 4690)

private theorem l1800 (k : Nat) : ((v k 1296 4691) ≠ 0) → ((v k 1296 4691) ≠ 1) → ((v k 1296 4691) ≠ 2) → ((v k 1296 4691) ≠ 3) → False := allVals (v k 1296 4691)

private theorem l1807 (k : Nat) : ((v k 1296 4692) ≠ 0) → ((v k 1296 4692) ≠ 1) → ((v k 1296 4692) ≠ 2) → ((v k 1296 4692) ≠ 3) → False := allVals (v k 1296 4692)

private theorem l1828 (k : Nat) : ((v k 1296 4714) ≠ 0) → ((v k 1296 4714) ≠ 1) → ((v k 1296 4714) ≠ 2) → ((v k 1296 4714) ≠ 3) → False := allVals (v k 1296 4714)

private theorem l1830 (k : Nat) : ((v k 1296 4714) = 0) → ((v k 1296 4714) = 2) → False := distinct02 (v k 1296 4714)

private theorem l1835 (k : Nat) : ((v k 1296 4715) ≠ 0) → ((v k 1296 4715) ≠ 1) → ((v k 1296 4715) ≠ 2) → ((v k 1296 4715) ≠ 3) → False := allVals (v k 1296 4715)

private theorem l1842 (k : Nat) : ((v k 1296 4716) ≠ 0) → ((v k 1296 4716) ≠ 1) → ((v k 1296 4716) ≠ 2) → ((v k 1296 4716) ≠ 3) → False := allVals (v k 1296 4716)

private theorem l1863 (k : Nat) : ((v k 1296 4756) ≠ 0) → ((v k 1296 4756) ≠ 1) → ((v k 1296 4756) ≠ 2) → ((v k 1296 4756) ≠ 3) → False := allVals (v k 1296 4756)

private theorem l1865 (k : Nat) : ((v k 1296 4756) = 0) → ((v k 1296 4756) = 2) → False := distinct02 (v k 1296 4756)

private theorem l1870 (k : Nat) : ((v k 1296 4757) ≠ 0) → ((v k 1296 4757) ≠ 1) → ((v k 1296 4757) ≠ 2) → ((v k 1296 4757) ≠ 3) → False := allVals (v k 1296 4757)

private theorem l1877 (k : Nat) : ((v k 1296 4758) ≠ 0) → ((v k 1296 4758) ≠ 1) → ((v k 1296 4758) ≠ 2) → ((v k 1296 4758) ≠ 3) → False := allVals (v k 1296 4758)

private theorem l1898 (k : Nat) : ((v k 1296 4762) ≠ 0) → ((v k 1296 4762) ≠ 1) → ((v k 1296 4762) ≠ 2) → ((v k 1296 4762) ≠ 3) → False := allVals (v k 1296 4762)

private theorem l1900 (k : Nat) : ((v k 1296 4762) = 0) → ((v k 1296 4762) = 2) → False := distinct02 (v k 1296 4762)

private theorem l1905 (k : Nat) : ((v k 1296 4763) ≠ 0) → ((v k 1296 4763) ≠ 1) → ((v k 1296 4763) ≠ 2) → ((v k 1296 4763) ≠ 3) → False := allVals (v k 1296 4763)

private theorem l1912 (k : Nat) : ((v k 1296 4764) ≠ 0) → ((v k 1296 4764) ≠ 1) → ((v k 1296 4764) ≠ 2) → ((v k 1296 4764) ≠ 3) → False := allVals (v k 1296 4764)

private theorem l1933 (k : Nat) : ((v k 1296 4771) ≠ 0) → ((v k 1296 4771) ≠ 1) → ((v k 1296 4771) ≠ 2) → ((v k 1296 4771) ≠ 3) → False := allVals (v k 1296 4771)

private theorem l1947 (k : Nat) : ((v k 1296 4773) ≠ 0) → ((v k 1296 4773) ≠ 1) → ((v k 1296 4773) ≠ 2) → ((v k 1296 4773) ≠ 3) → False := allVals (v k 1296 4773)

private theorem l1956 (k : Nat) : ((v k 1296 4774) = 0) → ((v k 1296 4774) = 2) → False := distinct02 (v k 1296 4774)

private theorem l1961 (k : Nat) : ((v k 1296 4775) ≠ 0) → ((v k 1296 4775) ≠ 1) → ((v k 1296 4775) ≠ 2) → ((v k 1296 4775) ≠ 3) → False := allVals (v k 1296 4775)

private theorem l1968 (k : Nat) : ((v k 1296 4776) ≠ 0) → ((v k 1296 4776) ≠ 1) → ((v k 1296 4776) ≠ 2) → ((v k 1296 4776) ≠ 3) → False := allVals (v k 1296 4776)

private theorem l1989 (k : Nat) : ((v k 1296 4792) ≠ 0) → ((v k 1296 4792) ≠ 1) → ((v k 1296 4792) ≠ 2) → ((v k 1296 4792) ≠ 3) → False := allVals (v k 1296 4792)

private theorem l1991 (k : Nat) : ((v k 1296 4792) = 0) → ((v k 1296 4792) = 2) → False := distinct02 (v k 1296 4792)

private theorem l1996 (k : Nat) : ((v k 1296 4793) ≠ 0) → ((v k 1296 4793) ≠ 1) → ((v k 1296 4793) ≠ 2) → ((v k 1296 4793) ≠ 3) → False := allVals (v k 1296 4793)

private theorem l2003 (k : Nat) : ((v k 1296 4794) ≠ 0) → ((v k 1296 4794) ≠ 1) → ((v k 1296 4794) ≠ 2) → ((v k 1296 4794) ≠ 3) → False := allVals (v k 1296 4794)

private theorem l2012 (k : Nat) : ((v k 18 65) = 1) → ((v k 18 64) ≠ 0) → False := money10 (v k 18 64) (eqAt k 3 64)

private theorem l2014 (k : Nat) : ((v k 18 65) = 2) → ((v k 18 64) ≠ 0) → False := money20 (v k 18 64) (eqAt k 3 64)

private theorem l2017 (k : Nat) : ((v k 18 65) = 3) → ((v k 18 64) ≠ 0) → False := money30 (v k 18 64) (eqAt k 3 64)

private theorem l2021 (k : Nat) : ((v k 24 86) = 0) → ((v k 12 43) = 0) → False := m2x01 (v k 24 85) (v k 12 43) (eqAt k 4 85)

private theorem l2036 (k : Nat) : ((v k 36 127) = 1) → ((v k 36 126) ≠ 0) → False := money10 (v k 36 126) (eqAt k 6 126)

private theorem l2045 (k : Nat) : ((v k 36 128) = 0) → ((v k 18 64) = 0) → False := m2x01 (v k 36 127) (v k 18 64) (eqAt k 6 127)

private theorem l2052 (k : Nat) : ((v k 36 128) = 2) → ((v k 36 127) ≠ 1) → ((v k 18 64) ≠ 1) → False := m2y21 (v k 36 127) (v k 18 64) (eqAt k 6 127)

private theorem l2056 (k : Nat) : ((v k 36 128) = 3) → ((v k 36 127) ≠ 1) → ((v k 18 64) ≠ 1) → False := m2y31 (v k 36 127) (v k 18 64) (eqAt k 6 127)

private theorem l2057 (k : Nat) : ((v k 36 128) = 3) → ((v k 36 127) ≠ 2) → ((v k 18 64) ≠ 2) → False := m2y32 (v k 36 127) (v k 18 64) (eqAt k 6 127)

private theorem l2062 (k : Nat) : ((v k 36 129) = 1) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y10 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l2065 (k : Nat) : ((v k 36 129) = 2) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y20 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l2069 (k : Nat) : ((v k 36 129) = 3) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y30 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l2072 (k : Nat) : ((v k 36 130) = 0) → ((v k 36 129) = 0) → False := m2x00 (v k 36 129) (v k 18 65) (eqAt k 6 129)

private theorem l2073 (k : Nat) : ((v k 36 130) = 0) → ((v k 18 65) = 0) → False := m2x01 (v k 36 129) (v k 18 65) (eqAt k 6 129)

private theorem l2088 (k : Nat) : ((v k 36 131) = 1) → ((v k 36 130) ≠ 0) → False := money10 (v k 36 130) (eqAt k 6 130)

private theorem l2090 (k : Nat) : ((v k 36 131) = 2) → ((v k 36 130) ≠ 0) → False := money20 (v k 36 130) (eqAt k 6 130)

private theorem l2091 (k : Nat) : ((v k 36 131) = 2) → ((v k 36 130) ≠ 1) → False := money21 (v k 36 130) (eqAt k 6 130)

private theorem l2093 (k : Nat) : ((v k 36 131) = 3) → ((v k 36 130) ≠ 0) → False := money30 (v k 36 130) (eqAt k 6 130)

private theorem l2094 (k : Nat) : ((v k 36 131) = 3) → ((v k 36 130) ≠ 1) → False := money31 (v k 36 130) (eqAt k 6 130)

private theorem l2098 (k : Nat) : ((v k 36 133) = 1) → ((v k 36 132) ≠ 0) → False := money10 (v k 36 132) (eqAt k 6 132)

private theorem l2100 (k : Nat) : ((v k 36 133) = 2) → ((v k 36 132) ≠ 0) → False := money20 (v k 36 132) (eqAt k 6 132)

private theorem l2103 (k : Nat) : ((v k 36 133) = 3) → ((v k 36 132) ≠ 0) → False := money30 (v k 36 132) (eqAt k 6 132)

private theorem l2110 (k : Nat) : ((v k 48 172) = 1) → ((v k 48 171) ≠ 0) → ((v k 24 86) ≠ 0) → False := m2y10 (v k 48 171) (v k 24 86) (eqAt k 8 171)

private theorem l2113 (k : Nat) : ((v k 48 172) = 2) → ((v k 48 171) ≠ 0) → ((v k 24 86) ≠ 0) → False := m2y20 (v k 48 171) (v k 24 86) (eqAt k 8 171)

private theorem l2117 (k : Nat) : ((v k 48 172) = 3) → ((v k 48 171) ≠ 0) → ((v k 24 86) ≠ 0) → False := m2y30 (v k 48 171) (v k 24 86) (eqAt k 8 171)

private theorem l2120 (k : Nat) : ((v k 48 173) = 0) → ((v k 48 172) = 0) → False := monex00 (v k 48 172) (eqAt k 8 172)

private theorem l2132 (k : Nat) : ((v k 54 192) = 0) → ((v k 18 64) = 0) → False := m23x02 (v k 54 191) (v k 27 96) (v k 18 64) (eqAt k 9 191)

private theorem l2150 (k : Nat) : ((v k 54 193) = 1) → ((v k 54 192) ≠ 0) → False := money10 (v k 54 192) (eqAt k 9 192)

private theorem l2152 (k : Nat) : ((v k 54 193) = 2) → ((v k 54 192) ≠ 0) → False := money20 (v k 54 192) (eqAt k 9 192)

private theorem l2155 (k : Nat) : ((v k 54 193) = 3) → ((v k 54 192) ≠ 0) → False := money30 (v k 54 192) (eqAt k 9 192)

private theorem l2160 (k : Nat) : ((v k 54 199) = 1) → ((v k 54 198) ≠ 0) → False := money10 (v k 54 198) (eqAt k 9 198)

private theorem l2162 (k : Nat) : ((v k 54 199) = 2) → ((v k 54 198) ≠ 0) → False := money20 (v k 54 198) (eqAt k 9 198)

private theorem l2165 (k : Nat) : ((v k 54 199) = 3) → ((v k 54 198) ≠ 0) → False := money30 (v k 54 198) (eqAt k 9 198)

private theorem l2171 (k : Nat) : ((v k 72 256) = 1) → ((v k 36 128) = 1) → False := m2x11 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2175 (k : Nat) : ((v k 72 256) = 2) → ((v k 72 255) ≠ 0) → ((v k 36 128) ≠ 0) → False := m2y20 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2179 (k : Nat) : ((v k 72 256) = 3) → ((v k 72 255) ≠ 0) → ((v k 36 128) ≠ 0) → False := m2y30 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2181 (k : Nat) : ((v k 72 256) = 3) → ((v k 72 255) ≠ 2) → ((v k 36 128) ≠ 2) → False := m2y32 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2182 (k : Nat) : ((v k 72 257) = 0) → ((v k 72 256) = 0) → False := monex00 (v k 72 256) (eqAt k 12 256)

private theorem l2198 (k : Nat) : ((v k 72 258) = 1) → ((v k 72 257) ≠ 0) → ((v k 36 129) ≠ 0) → ((v k 24 86) ≠ 0) → False := m23y10 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2202 (k : Nat) : ((v k 72 258) = 2) → ((v k 72 257) ≠ 0) → ((v k 36 129) ≠ 0) → ((v k 24 86) ≠ 0) → False := m23y20 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2207 (k : Nat) : ((v k 72 258) = 3) → ((v k 72 257) ≠ 0) → ((v k 36 129) ≠ 0) → ((v k 24 86) ≠ 0) → False := m23y30 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2210 (k : Nat) : ((v k 72 259) = 0) → ((v k 72 258) = 0) → False := monex00 (v k 72 258) (eqAt k 12 258)

private theorem l2212 (k : Nat) : ((v k 72 259) = 1) → ((v k 72 258) ≠ 0) → False := money10 (v k 72 258) (eqAt k 12 258)

private theorem l2214 (k : Nat) : ((v k 72 259) = 2) → ((v k 72 258) ≠ 0) → False := money20 (v k 72 258) (eqAt k 12 258)

private theorem l2215 (k : Nat) : ((v k 72 259) = 2) → ((v k 72 258) ≠ 1) → False := money21 (v k 72 258) (eqAt k 12 258)

private theorem l2217 (k : Nat) : ((v k 72 259) = 3) → ((v k 72 258) ≠ 0) → False := money30 (v k 72 258) (eqAt k 12 258)

private theorem l2218 (k : Nat) : ((v k 72 259) = 3) → ((v k 72 258) ≠ 1) → False := money31 (v k 72 258) (eqAt k 12 258)

private theorem l2220 (k : Nat) : ((v k 72 262) = 0) → ((v k 72 261) = 0) → False := m2x00 (v k 72 261) (v k 36 131) (eqAt k 12 261)

private theorem l2221 (k : Nat) : ((v k 72 262) = 0) → ((v k 36 131) = 0) → False := m2x01 (v k 72 261) (v k 36 131) (eqAt k 12 261)

private theorem l2236 (k : Nat) : ((v k 72 263) = 1) → ((v k 72 262) ≠ 0) → False := money10 (v k 72 262) (eqAt k 12 262)

private theorem l2238 (k : Nat) : ((v k 72 263) = 2) → ((v k 72 262) ≠ 0) → False := money20 (v k 72 262) (eqAt k 12 262)

private theorem l2241 (k : Nat) : ((v k 72 263) = 3) → ((v k 72 262) ≠ 0) → False := money30 (v k 72 262) (eqAt k 12 262)

private theorem l2244 (k : Nat) : ((v k 72 264) = 0) → ((v k 72 263) = 0) → False := m23x00 (v k 72 263) (v k 36 132) (v k 24 88) (eqAt k 12 263)

private theorem l2262 (k : Nat) : ((v k 72 265) = 0) → ((v k 72 264) = 0) → False := monex00 (v k 72 264) (eqAt k 12 264)

private theorem l2264 (k : Nat) : ((v k 72 265) = 1) → ((v k 72 264) ≠ 0) → False := money10 (v k 72 264) (eqAt k 12 264)

private theorem l2266 (k : Nat) : ((v k 72 265) = 2) → ((v k 72 264) ≠ 0) → False := money20 (v k 72 264) (eqAt k 12 264)

private theorem l2267 (k : Nat) : ((v k 72 265) = 2) → ((v k 72 264) ≠ 1) → False := money21 (v k 72 264) (eqAt k 12 264)

private theorem l2269 (k : Nat) : ((v k 72 265) = 3) → ((v k 72 264) ≠ 0) → False := money30 (v k 72 264) (eqAt k 12 264)

private theorem l2270 (k : Nat) : ((v k 72 265) = 3) → ((v k 72 264) ≠ 1) → False := money31 (v k 72 264) (eqAt k 12 264)

private theorem l2273 (k : Nat) : ((v k 72 266) = 0) → ((v k 36 133) = 0) → False := m2x01 (v k 72 265) (v k 36 133) (eqAt k 12 265)

private theorem l2288 (k : Nat) : ((v k 108 378) = 0) → ((v k 36 126) = 0) → False := m23x02 (v k 108 377) (v k 54 189) (v k 36 126) (eqAt k 18 377)

private theorem l2306 (k : Nat) : ((v k 108 379) = 1) → ((v k 108 378) ≠ 0) → False := money10 (v k 108 378) (eqAt k 18 378)

private theorem l2308 (k : Nat) : ((v k 108 379) = 2) → ((v k 108 378) ≠ 0) → False := money20 (v k 108 378) (eqAt k 18 378)

private theorem l2311 (k : Nat) : ((v k 108 379) = 3) → ((v k 108 378) ≠ 0) → False := money30 (v k 108 378) (eqAt k 18 378)

private theorem l2314 (k : Nat) : ((v k 108 380) = 0) → ((v k 108 379) = 0) → False := m2x00 (v k 108 379) (v k 54 190) (eqAt k 18 379)

private theorem l2331 (k : Nat) : ((v k 108 381) = 1) → ((v k 36 127) = 1) → False := m3x11 (v k 108 380) (v k 36 127) (eqAt k 18 380)

private theorem l2335 (k : Nat) : ((v k 108 381) = 2) → ((v k 108 380) ≠ 0) → ((v k 36 127) ≠ 0) → False := m3y20 (v k 108 380) (v k 36 127) (eqAt k 18 380)

private theorem l2339 (k : Nat) : ((v k 108 381) = 3) → ((v k 108 380) ≠ 0) → ((v k 36 127) ≠ 0) → False := m3y30 (v k 108 380) (v k 36 127) (eqAt k 18 380)

private theorem l2342 (k : Nat) : ((v k 108 382) = 0) → ((v k 108 381) = 0) → False := m2x00 (v k 108 381) (v k 54 191) (eqAt k 18 381)

private theorem l2358 (k : Nat) : ((v k 108 383) = 1) → ((v k 108 382) ≠ 0) → False := money10 (v k 108 382) (eqAt k 18 382)

private theorem l2360 (k : Nat) : ((v k 108 383) = 2) → ((v k 108 382) ≠ 0) → False := money20 (v k 108 382) (eqAt k 18 382)

private theorem l2363 (k : Nat) : ((v k 108 383) = 3) → ((v k 108 382) ≠ 0) → False := money30 (v k 108 382) (eqAt k 18 382)

private theorem l2366 (k : Nat) : ((v k 108 384) = 0) → ((v k 108 383) = 0) → False := m23x00 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2371 (k : Nat) : ((v k 108 384) = 1) → ((v k 36 128) = 1) → False := m23x12 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2372 (k : Nat) : ((v k 108 384) = 1) → ((v k 108 383) ≠ 0) → ((v k 54 192) ≠ 0) → ((v k 36 128) ≠ 0) → False := m23y10 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2375 (k : Nat) : ((v k 108 384) = 2) → ((v k 36 128) = 2) → False := m23x22 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2376 (k : Nat) : ((v k 108 384) = 2) → ((v k 108 383) ≠ 0) → ((v k 54 192) ≠ 0) → ((v k 36 128) ≠ 0) → False := m23y20 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2381 (k : Nat) : ((v k 108 384) = 3) → ((v k 108 383) ≠ 0) → ((v k 54 192) ≠ 0) → ((v k 36 128) ≠ 0) → False := m23y30 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2386 (k : Nat) : ((v k 108 385) = 1) → ((v k 108 384) ≠ 0) → False := money10 (v k 108 384) (eqAt k 18 384)

private theorem l2388 (k : Nat) : ((v k 108 385) = 2) → ((v k 108 384) ≠ 0) → False := money20 (v k 108 384) (eqAt k 18 384)

private theorem l2389 (k : Nat) : ((v k 108 385) = 2) → ((v k 108 384) ≠ 1) → False := money21 (v k 108 384) (eqAt k 18 384)

private theorem l2392 (k : Nat) : ((v k 108 385) = 3) → ((v k 108 384) ≠ 1) → False := money31 (v k 108 384) (eqAt k 18 384)

private theorem l2393 (k : Nat) : ((v k 108 385) = 3) → ((v k 108 384) ≠ 2) → False := money32 (v k 108 384) (eqAt k 18 384)

private theorem l2395 (k : Nat) : ((v k 108 386) = 0) → ((v k 54 193) = 0) → False := m2x01 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2412 (k : Nat) : ((v k 108 387) = 1) → ((v k 108 386) ≠ 0) → ((v k 36 129) ≠ 0) → False := m3y10 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2415 (k : Nat) : ((v k 108 387) = 2) → ((v k 108 386) ≠ 0) → ((v k 36 129) ≠ 0) → False := m3y20 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2419 (k : Nat) : ((v k 108 387) = 3) → ((v k 108 386) ≠ 0) → ((v k 36 129) ≠ 0) → False := m3y30 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2424 (k : Nat) : ((v k 108 390) = 0) → ((v k 36 130) = 0) → False := m23x02 (v k 108 389) (v k 54 195) (v k 36 130) (eqAt k 18 389)

private theorem l2442 (k : Nat) : ((v k 108 391) = 1) → ((v k 108 390) ≠ 0) → False := money10 (v k 108 390) (eqAt k 18 390)

private theorem l2444 (k : Nat) : ((v k 108 391) = 2) → ((v k 108 390) ≠ 0) → False := money20 (v k 108 390) (eqAt k 18 390)

private theorem l2445 (k : Nat) : ((v k 108 391) = 2) → ((v k 108 390) ≠ 1) → False := money21 (v k 108 390) (eqAt k 18 390)

private theorem l2447 (k : Nat) : ((v k 108 391) = 3) → ((v k 108 390) ≠ 0) → False := money30 (v k 108 390) (eqAt k 18 390)

private theorem l2449 (k : Nat) : ((v k 108 391) = 3) → ((v k 108 390) ≠ 2) → False := money32 (v k 108 390) (eqAt k 18 390)

private theorem l2450 (k : Nat) : ((v k 108 392) = 0) → ((v k 108 391) = 0) → False := m2x00 (v k 108 391) (v k 54 196) (eqAt k 18 391)

private theorem l2467 (k : Nat) : ((v k 108 393) = 1) → ((v k 36 131) = 1) → False := m3x11 (v k 108 392) (v k 36 131) (eqAt k 18 392)

private theorem l2471 (k : Nat) : ((v k 108 393) = 2) → ((v k 108 392) ≠ 0) → ((v k 36 131) ≠ 0) → False := m3y20 (v k 108 392) (v k 36 131) (eqAt k 18 392)

private theorem l2475 (k : Nat) : ((v k 108 393) = 3) → ((v k 108 392) ≠ 0) → ((v k 36 131) ≠ 0) → False := m3y30 (v k 108 392) (v k 36 131) (eqAt k 18 392)

private theorem l2479 (k : Nat) : ((v k 108 396) = 0) → ((v k 54 198) = 0) → False := m23x01 (v k 108 395) (v k 54 198) (v k 36 132) (eqAt k 18 395)

private theorem l2480 (k : Nat) : ((v k 108 396) = 0) → ((v k 36 132) = 0) → False := m23x02 (v k 108 395) (v k 54 198) (v k 36 132) (eqAt k 18 395)

private theorem l2498 (k : Nat) : ((v k 108 397) = 1) → ((v k 108 396) ≠ 0) → False := money10 (v k 108 396) (eqAt k 18 396)

private theorem l2500 (k : Nat) : ((v k 108 397) = 2) → ((v k 108 396) ≠ 0) → False := money20 (v k 108 396) (eqAt k 18 396)

private theorem l2501 (k : Nat) : ((v k 108 397) = 2) → ((v k 108 396) ≠ 1) → False := money21 (v k 108 396) (eqAt k 18 396)

private theorem l2503 (k : Nat) : ((v k 108 397) = 3) → ((v k 108 396) ≠ 0) → False := money30 (v k 108 396) (eqAt k 18 396)

private theorem l2504 (k : Nat) : ((v k 108 397) = 3) → ((v k 108 396) ≠ 1) → False := money31 (v k 108 396) (eqAt k 18 396)

private theorem l2506 (k : Nat) : ((v k 108 398) = 0) → ((v k 108 397) = 0) → False := m2x00 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l2507 (k : Nat) : ((v k 108 398) = 0) → ((v k 54 199) = 0) → False := m2x01 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l2508 (k : Nat) : ((v k 108 398) = 1) → ((v k 108 397) = 1) → False := m2x10 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l2514 (k : Nat) : ((v k 108 398) = 2) → ((v k 108 397) ≠ 1) → ((v k 54 199) ≠ 1) → False := m2y21 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l2518 (k : Nat) : ((v k 108 398) = 3) → ((v k 108 397) ≠ 1) → ((v k 54 199) ≠ 1) → False := m2y31 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l2519 (k : Nat) : ((v k 108 398) = 3) → ((v k 108 397) ≠ 2) → ((v k 54 199) ≠ 2) → False := m2y32 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l2521 (k : Nat) : ((v k 108 399) = 0) → ((v k 36 133) = 0) → False := m3x01 (v k 108 398) (v k 36 133) (eqAt k 18 398)

private theorem l2528 (k : Nat) : ((v k 108 399) = 2) → ((v k 108 398) ≠ 1) → ((v k 36 133) ≠ 1) → False := m3y21 (v k 108 398) (v k 36 133) (eqAt k 18 398)

private theorem l2532 (k : Nat) : ((v k 108 399) = 3) → ((v k 108 398) ≠ 1) → ((v k 36 133) ≠ 1) → False := m3y31 (v k 108 398) (v k 36 133) (eqAt k 18 398)

private theorem l2535 (k : Nat) : ((v k 144 510) = 0) → ((v k 72 255) = 0) → False := m23x01 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l2554 (k : Nat) : ((v k 144 511) = 1) → ((v k 144 510) ≠ 0) → False := money10 (v k 144 510) (eqAt k 24 510)

private theorem l2556 (k : Nat) : ((v k 144 511) = 2) → ((v k 144 510) ≠ 0) → False := money20 (v k 144 510) (eqAt k 24 510)

private theorem l2557 (k : Nat) : ((v k 144 511) = 2) → ((v k 144 510) ≠ 1) → False := money21 (v k 144 510) (eqAt k 24 510)

private theorem l2559 (k : Nat) : ((v k 144 511) = 3) → ((v k 144 510) ≠ 0) → False := money30 (v k 144 510) (eqAt k 24 510)

private theorem l2562 (k : Nat) : ((v k 144 512) = 0) → ((v k 144 511) = 0) → False := m2x00 (v k 144 511) (v k 72 256) (eqAt k 24 511)

private theorem l2568 (k : Nat) : ((v k 144 512) = 2) → ((v k 72 256) = 2) → False := m2x21 (v k 144 511) (v k 72 256) (eqAt k 24 511)

private theorem l2574 (k : Nat) : ((v k 144 512) = 3) → ((v k 144 511) ≠ 1) → ((v k 72 256) ≠ 1) → False := m2y31 (v k 144 511) (v k 72 256) (eqAt k 24 511)

private theorem l2577 (k : Nat) : ((v k 144 513) = 0) → ((v k 48 171) = 0) → False := m3x01 (v k 144 512) (v k 48 171) (eqAt k 24 512)

private theorem l2578 (k : Nat) : ((v k 144 513) = 1) → ((v k 144 512) = 1) → False := m3x10 (v k 144 512) (v k 48 171) (eqAt k 24 512)

private theorem l2598 (k : Nat) : ((v k 144 514) = 2) → ((v k 144 513) ≠ 1) → ((v k 72 257) ≠ 1) → False := m2y21 (v k 144 513) (v k 72 257) (eqAt k 24 513)

private theorem l2605 (k : Nat) : ((v k 144 518) = 0) → ((v k 72 259) = 0) → False := m2x01 (v k 144 517) (v k 72 259) (eqAt k 24 517)

private theorem l2622 (k : Nat) : ((v k 144 519) = 1) → ((v k 144 518) ≠ 0) → ((v k 48 173) ≠ 0) → False := m3y10 (v k 144 518) (v k 48 173) (eqAt k 24 518)

private theorem l2625 (k : Nat) : ((v k 144 519) = 2) → ((v k 144 518) ≠ 0) → ((v k 48 173) ≠ 0) → False := m3y20 (v k 144 518) (v k 48 173) (eqAt k 24 518)

private theorem l2629 (k : Nat) : ((v k 144 519) = 3) → ((v k 144 518) ≠ 0) → ((v k 48 173) ≠ 0) → False := m3y30 (v k 144 518) (v k 48 173) (eqAt k 24 518)

private theorem l2632 (k : Nat) : ((v k 144 520) = 0) → ((v k 144 519) = 0) → False := m2x00 (v k 144 519) (v k 72 260) (eqAt k 24 519)

private theorem l2647 (k : Nat) : ((v k 144 521) = 1) → ((v k 144 520) = 1) → False := monex10 (v k 144 520) (eqAt k 24 520)

private theorem l2648 (k : Nat) : ((v k 144 521) = 1) → ((v k 144 520) ≠ 0) → False := money10 (v k 144 520) (eqAt k 24 520)

private theorem l2650 (k : Nat) : ((v k 144 521) = 2) → ((v k 144 520) ≠ 0) → False := money20 (v k 144 520) (eqAt k 24 520)

private theorem l2651 (k : Nat) : ((v k 144 521) = 2) → ((v k 144 520) ≠ 1) → False := money21 (v k 144 520) (eqAt k 24 520)

private theorem l2653 (k : Nat) : ((v k 144 521) = 3) → ((v k 144 520) ≠ 0) → False := money30 (v k 144 520) (eqAt k 24 520)

private theorem l2654 (k : Nat) : ((v k 144 521) = 3) → ((v k 144 520) ≠ 1) → False := money31 (v k 144 520) (eqAt k 24 520)

private theorem l2656 (k : Nat) : ((v k 144 522) = 0) → ((v k 144 521) = 0) → False := m23x00 (v k 144 521) (v k 72 261) (v k 48 174) (eqAt k 24 521)

private theorem l2676 (k : Nat) : ((v k 144 523) = 1) → ((v k 144 522) ≠ 0) → False := money10 (v k 144 522) (eqAt k 24 522)

private theorem l2692 (k : Nat) : ((v k 144 524) = 2) → ((v k 144 523) ≠ 1) → ((v k 72 262) ≠ 1) → False := m2y21 (v k 144 523) (v k 72 262) (eqAt k 24 523)

private theorem l2699 (k : Nat) : ((v k 144 530) = 0) → ((v k 72 265) = 0) → False := m2x01 (v k 144 529) (v k 72 265) (eqAt k 24 529)

private theorem l2714 (k : Nat) : ((v k 162 577) = 1) → ((v k 162 576) ≠ 0) → False := money10 (v k 162 576) (eqAt k 27 576)

private theorem l2716 (k : Nat) : ((v k 162 577) = 2) → ((v k 162 576) ≠ 0) → False := money20 (v k 162 576) (eqAt k 27 576)

private theorem l2719 (k : Nat) : ((v k 162 577) = 3) → ((v k 162 576) ≠ 0) → False := money30 (v k 162 576) (eqAt k 27 576)

private theorem l2724 (k : Nat) : ((v k 162 583) = 1) → ((v k 162 582) ≠ 0) → False := money10 (v k 162 582) (eqAt k 27 582)

private theorem l2726 (k : Nat) : ((v k 162 583) = 2) → ((v k 162 582) ≠ 0) → False := money20 (v k 162 582) (eqAt k 27 582)

private theorem l2727 (k : Nat) : ((v k 162 583) = 2) → ((v k 162 582) ≠ 1) → False := money21 (v k 162 582) (eqAt k 27 582)

private theorem l2729 (k : Nat) : ((v k 162 583) = 3) → ((v k 162 582) ≠ 0) → False := money30 (v k 162 582) (eqAt k 27 582)

private theorem l2734 (k : Nat) : ((v k 162 589) = 1) → ((v k 162 588) ≠ 0) → False := money10 (v k 162 588) (eqAt k 27 588)

private theorem l2736 (k : Nat) : ((v k 162 589) = 2) → ((v k 162 588) ≠ 0) → False := money20 (v k 162 588) (eqAt k 27 588)

private theorem l2737 (k : Nat) : ((v k 162 589) = 2) → ((v k 162 588) ≠ 1) → False := money21 (v k 162 588) (eqAt k 27 588)

private theorem l2739 (k : Nat) : ((v k 162 589) = 3) → ((v k 162 588) ≠ 0) → False := money30 (v k 162 588) (eqAt k 27 588)

private theorem l2744 (k : Nat) : ((v k 162 594) = 0) → ((v k 54 198) = 0) → False := m23x02 (v k 162 593) (v k 81 297) (v k 54 198) (eqAt k 27 593)

private theorem l2762 (k : Nat) : ((v k 162 595) = 1) → ((v k 162 594) ≠ 0) → False := money10 (v k 162 594) (eqAt k 27 594)

private theorem l2764 (k : Nat) : ((v k 162 595) = 2) → ((v k 162 594) ≠ 0) → False := money20 (v k 162 594) (eqAt k 27 594)

private theorem l2765 (k : Nat) : ((v k 162 595) = 2) → ((v k 162 594) ≠ 1) → False := money21 (v k 162 594) (eqAt k 27 594)

private theorem l2767 (k : Nat) : ((v k 162 595) = 3) → ((v k 162 594) ≠ 0) → False := money30 (v k 162 594) (eqAt k 27 594)

private theorem l2768 (k : Nat) : ((v k 162 595) = 3) → ((v k 162 594) ≠ 1) → False := money31 (v k 162 594) (eqAt k 27 594)

private theorem l2770 (k : Nat) : ((v k 162 596) = 0) → ((v k 162 595) = 0) → False := m2x00 (v k 162 595) (v k 81 298) (eqAt k 27 595)

private theorem l2785 (k : Nat) : ((v k 216 766) = 0) → ((v k 108 383) = 0) → False := m2x01 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l2800 (k : Nat) : ((v k 216 767) = 1) → ((v k 216 766) ≠ 0) → False := money10 (v k 216 766) (eqAt k 36 766)

private theorem l2802 (k : Nat) : ((v k 216 767) = 2) → ((v k 216 766) ≠ 0) → False := money20 (v k 216 766) (eqAt k 36 766)

private theorem l2805 (k : Nat) : ((v k 216 767) = 3) → ((v k 216 766) ≠ 0) → False := money30 (v k 216 766) (eqAt k 36 766)

private theorem l2808 (k : Nat) : ((v k 216 768) = 0) → ((v k 216 767) = 0) → False := m23x00 (v k 216 767) (v k 108 384) (v k 72 256) (eqAt k 36 767)

private theorem l2809 (k : Nat) : ((v k 216 768) = 0) → ((v k 108 384) = 0) → False := m23x01 (v k 216 767) (v k 108 384) (v k 72 256) (eqAt k 36 767)

private theorem l2828 (k : Nat) : ((v k 216 769) = 1) → ((v k 216 768) ≠ 0) → False := money10 (v k 216 768) (eqAt k 36 768)

private theorem l2830 (k : Nat) : ((v k 216 769) = 2) → ((v k 216 768) ≠ 0) → False := money20 (v k 216 768) (eqAt k 36 768)

private theorem l2831 (k : Nat) : ((v k 216 769) = 2) → ((v k 216 768) ≠ 1) → False := money21 (v k 216 768) (eqAt k 36 768)

private theorem l2833 (k : Nat) : ((v k 216 769) = 3) → ((v k 216 768) ≠ 0) → False := money30 (v k 216 768) (eqAt k 36 768)

private theorem l2835 (k : Nat) : ((v k 216 769) = 3) → ((v k 216 768) ≠ 2) → False := money32 (v k 216 768) (eqAt k 36 768)

private theorem l2836 (k : Nat) : ((v k 216 770) = 0) → ((v k 216 769) = 0) → False := m2x00 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2839 (k : Nat) : ((v k 216 770) = 1) → ((v k 108 385) = 1) → False := m2x11 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2844 (k : Nat) : ((v k 216 770) = 2) → ((v k 216 769) ≠ 1) → ((v k 108 385) ≠ 1) → False := m2y21 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2848 (k : Nat) : ((v k 216 770) = 3) → ((v k 216 769) ≠ 1) → ((v k 108 385) ≠ 1) → False := m2y31 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2849 (k : Nat) : ((v k 216 770) = 3) → ((v k 216 769) ≠ 2) → ((v k 108 385) ≠ 2) → False := m2y32 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2851 (k : Nat) : ((v k 216 771) = 0) → ((v k 72 257) = 0) → False := m3x01 (v k 216 770) (v k 72 257) (eqAt k 36 770)

private theorem l2855 (k : Nat) : ((v k 216 771) = 2) → ((v k 216 770) = 2) → False := m3x20 (v k 216 770) (v k 72 257) (eqAt k 36 770)

private theorem l2858 (k : Nat) : ((v k 216 771) = 2) → ((v k 216 770) ≠ 1) → ((v k 72 257) ≠ 1) → False := m3y21 (v k 216 770) (v k 72 257) (eqAt k 36 770)

private theorem l2862 (k : Nat) : ((v k 216 771) = 3) → ((v k 216 770) ≠ 1) → ((v k 72 257) ≠ 1) → False := m3y31 (v k 216 770) (v k 72 257) (eqAt k 36 770)

private theorem l2865 (k : Nat) : ((v k 216 774) = 0) → ((v k 108 387) = 0) → False := m23x01 (v k 216 773) (v k 108 387) (v k 72 258) (eqAt k 36 773)

private theorem l2866 (k : Nat) : ((v k 216 774) = 0) → ((v k 72 258) = 0) → False := m23x02 (v k 216 773) (v k 108 387) (v k 72 258) (eqAt k 36 773)

private theorem l2884 (k : Nat) : ((v k 216 775) = 1) → ((v k 216 774) ≠ 0) → False := money10 (v k 216 774) (eqAt k 36 774)

private theorem l2886 (k : Nat) : ((v k 216 775) = 2) → ((v k 216 774) ≠ 0) → False := money20 (v k 216 774) (eqAt k 36 774)

private theorem l2889 (k : Nat) : ((v k 216 775) = 3) → ((v k 216 774) ≠ 0) → False := money30 (v k 216 774) (eqAt k 36 774)

private theorem l2891 (k : Nat) : ((v k 216 775) = 3) → ((v k 216 774) ≠ 2) → False := money32 (v k 216 774) (eqAt k 36 774)

private theorem l2892 (k : Nat) : ((v k 216 776) = 0) → ((v k 216 775) = 0) → False := m2x00 (v k 216 775) (v k 108 388) (eqAt k 36 775)

private theorem l2909 (k : Nat) : ((v k 216 777) = 1) → ((v k 72 259) = 1) → False := m3x11 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2910 (k : Nat) : ((v k 216 777) = 1) → ((v k 216 776) ≠ 0) → ((v k 72 259) ≠ 0) → False := m3y10 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2913 (k : Nat) : ((v k 216 777) = 2) → ((v k 216 776) ≠ 0) → ((v k 72 259) ≠ 0) → False := m3y20 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2917 (k : Nat) : ((v k 216 777) = 3) → ((v k 216 776) ≠ 0) → ((v k 72 259) ≠ 0) → False := m3y30 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2920 (k : Nat) : ((v k 216 778) = 0) → ((v k 216 777) = 0) → False := m2x00 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2928 (k : Nat) : ((v k 216 778) = 2) → ((v k 216 777) ≠ 1) → ((v k 108 389) ≠ 1) → False := m2y21 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2932 (k : Nat) : ((v k 216 778) = 3) → ((v k 216 777) ≠ 1) → ((v k 108 389) ≠ 1) → False := m2y31 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2938 (k : Nat) : ((v k 216 781) = 2) → ((v k 216 780) ≠ 0) → False := money20 (v k 216 780) (eqAt k 36 780)

private theorem l2939 (k : Nat) : ((v k 216 781) = 2) → ((v k 216 780) ≠ 1) → False := money21 (v k 216 780) (eqAt k 36 780)

private theorem l2941 (k : Nat) : ((v k 216 781) = 3) → ((v k 216 780) ≠ 0) → False := money30 (v k 216 780) (eqAt k 36 780)

private theorem l2943 (k : Nat) : ((v k 216 781) = 3) → ((v k 216 780) ≠ 2) → False := money32 (v k 216 780) (eqAt k 36 780)

private theorem l2945 (k : Nat) : ((v k 216 782) = 0) → ((v k 108 391) = 0) → False := m2x01 (v k 216 781) (v k 108 391) (eqAt k 36 781)

private theorem l2952 (k : Nat) : ((v k 216 782) = 2) → ((v k 216 781) ≠ 1) → ((v k 108 391) ≠ 1) → False := m2y21 (v k 216 781) (v k 108 391) (eqAt k 36 781)

private theorem l2957 (k : Nat) : ((v k 216 782) = 3) → ((v k 216 781) ≠ 2) → ((v k 108 391) ≠ 2) → False := m2y32 (v k 216 781) (v k 108 391) (eqAt k 36 781)

private theorem l2962 (k : Nat) : ((v k 216 783) = 1) → ((v k 216 782) ≠ 0) → ((v k 72 261) ≠ 0) → False := m3y10 (v k 216 782) (v k 72 261) (eqAt k 36 782)

private theorem l2965 (k : Nat) : ((v k 216 783) = 2) → ((v k 216 782) ≠ 0) → ((v k 72 261) ≠ 0) → False := m3y20 (v k 216 782) (v k 72 261) (eqAt k 36 782)

private theorem l2969 (k : Nat) : ((v k 216 783) = 3) → ((v k 216 782) ≠ 0) → ((v k 72 261) ≠ 0) → False := m3y30 (v k 216 782) (v k 72 261) (eqAt k 36 782)

private theorem l2972 (k : Nat) : ((v k 216 784) = 0) → ((v k 216 783) = 0) → False := m2x00 (v k 216 783) (v k 108 392) (eqAt k 36 783)

private theorem l2988 (k : Nat) : ((v k 216 785) = 1) → ((v k 216 784) ≠ 0) → False := money10 (v k 216 784) (eqAt k 36 784)

private theorem l2990 (k : Nat) : ((v k 216 785) = 2) → ((v k 216 784) ≠ 0) → False := money20 (v k 216 784) (eqAt k 36 784)

private theorem l2991 (k : Nat) : ((v k 216 785) = 2) → ((v k 216 784) ≠ 1) → False := money21 (v k 216 784) (eqAt k 36 784)

private theorem l2993 (k : Nat) : ((v k 216 785) = 3) → ((v k 216 784) ≠ 0) → False := money30 (v k 216 784) (eqAt k 36 784)

private theorem l2995 (k : Nat) : ((v k 216 785) = 3) → ((v k 216 784) ≠ 2) → False := money32 (v k 216 784) (eqAt k 36 784)

private theorem l2997 (k : Nat) : ((v k 216 786) = 0) → ((v k 108 393) = 0) → False := m23x01 (v k 216 785) (v k 108 393) (v k 72 262) (eqAt k 36 785)

private theorem l2998 (k : Nat) : ((v k 216 786) = 0) → ((v k 72 262) = 0) → False := m23x02 (v k 216 785) (v k 108 393) (v k 72 262) (eqAt k 36 785)

private theorem l3007 (k : Nat) : ((v k 216 786) = 2) → ((v k 216 785) ≠ 1) → ((v k 108 393) ≠ 1) → ((v k 72 262) ≠ 1) → False := m23y21 (v k 216 785) (v k 108 393) (v k 72 262) (eqAt k 36 785)

private theorem l3013 (k : Nat) : ((v k 216 786) = 3) → ((v k 216 785) ≠ 2) → ((v k 108 393) ≠ 2) → ((v k 72 262) ≠ 2) → False := m23y32 (v k 216 785) (v k 108 393) (v k 72 262) (eqAt k 36 785)

private theorem l3016 (k : Nat) : ((v k 216 793) = 1) → ((v k 216 792) ≠ 0) → False := money10 (v k 216 792) (eqAt k 36 792)

private theorem l3018 (k : Nat) : ((v k 216 793) = 2) → ((v k 216 792) ≠ 0) → False := money20 (v k 216 792) (eqAt k 36 792)

private theorem l3019 (k : Nat) : ((v k 216 793) = 2) → ((v k 216 792) ≠ 1) → False := money21 (v k 216 792) (eqAt k 36 792)

private theorem l3021 (k : Nat) : ((v k 216 793) = 3) → ((v k 216 792) ≠ 0) → False := money30 (v k 216 792) (eqAt k 36 792)

private theorem l3022 (k : Nat) : ((v k 216 793) = 3) → ((v k 216 792) ≠ 1) → False := money31 (v k 216 792) (eqAt k 36 792)

private theorem l3025 (k : Nat) : ((v k 216 794) = 0) → ((v k 108 397) = 0) → False := m2x01 (v k 216 793) (v k 108 397) (eqAt k 36 793)

private theorem l3026 (k : Nat) : ((v k 216 794) = 1) → ((v k 216 793) = 1) → False := m2x10 (v k 216 793) (v k 108 397) (eqAt k 36 793)

private theorem l3032 (k : Nat) : ((v k 216 794) = 2) → ((v k 216 793) ≠ 1) → ((v k 108 397) ≠ 1) → False := m2y21 (v k 216 793) (v k 108 397) (eqAt k 36 793)

private theorem l3036 (k : Nat) : ((v k 216 794) = 3) → ((v k 216 793) ≠ 1) → ((v k 108 397) ≠ 1) → False := m2y31 (v k 216 793) (v k 108 397) (eqAt k 36 793)

private theorem l3039 (k : Nat) : ((v k 216 795) = 0) → ((v k 72 265) = 0) → False := m3x01 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l3040 (k : Nat) : ((v k 216 795) = 1) → ((v k 216 794) = 1) → False := m3x10 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l3045 (k : Nat) : ((v k 216 795) = 2) → ((v k 216 794) ≠ 0) → ((v k 72 265) ≠ 0) → False := m3y20 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l3046 (k : Nat) : ((v k 216 795) = 2) → ((v k 216 794) ≠ 1) → ((v k 72 265) ≠ 1) → False := m3y21 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l3049 (k : Nat) : ((v k 216 795) = 3) → ((v k 216 794) ≠ 0) → ((v k 72 265) ≠ 0) → False := m3y30 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l3050 (k : Nat) : ((v k 216 795) = 3) → ((v k 216 794) ≠ 1) → ((v k 72 265) ≠ 1) → False := m3y31 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l3051 (k : Nat) : ((v k 216 795) = 3) → ((v k 216 794) ≠ 2) → ((v k 72 265) ≠ 2) → False := m3y32 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l3056 (k : Nat) : ((v k 216 796) = 1) → ((v k 216 795) ≠ 0) → ((v k 108 398) ≠ 0) → False := m2y10 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l3058 (k : Nat) : ((v k 216 796) = 2) → ((v k 108 398) = 2) → False := m2x21 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l3059 (k : Nat) : ((v k 216 796) = 2) → ((v k 216 795) ≠ 0) → ((v k 108 398) ≠ 0) → False := m2y20 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l3063 (k : Nat) : ((v k 216 796) = 3) → ((v k 216 795) ≠ 0) → ((v k 108 398) ≠ 0) → False := m2y30 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l3064 (k : Nat) : ((v k 216 796) = 3) → ((v k 216 795) ≠ 1) → ((v k 108 398) ≠ 1) → False := m2y31 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l3065 (k : Nat) : ((v k 216 796) = 3) → ((v k 216 795) ≠ 2) → ((v k 108 398) ≠ 2) → False := m2y32 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l3066 (k : Nat) : ((v k 216 797) = 0) → ((v k 216 796) = 0) → False := monex00 (v k 216 796) (eqAt k 36 796)

private theorem l3080 (k : Nat) : ((v k 216 798) = 1) → ((v k 108 399) = 1) → False := m23x11 (v k 216 797) (v k 108 399) (v k 72 266) (eqAt k 36 797)

private theorem l3086 (k : Nat) : ((v k 216 798) = 2) → ((v k 216 797) ≠ 0) → ((v k 108 399) ≠ 0) → ((v k 72 266) ≠ 0) → False := m23y20 (v k 216 797) (v k 108 399) (v k 72 266) (eqAt k 36 797)

private theorem l3091 (k : Nat) : ((v k 216 798) = 3) → ((v k 216 797) ≠ 0) → ((v k 108 399) ≠ 0) → ((v k 72 266) ≠ 0) → False := m23y30 (v k 216 797) (v k 108 399) (v k 72 266) (eqAt k 36 797)

private theorem l3094 (k : Nat) : ((v k 216 799) = 0) → ((v k 216 798) = 0) → False := monex00 (v k 216 798) (eqAt k 36 798)

private theorem l3099 (k : Nat) : ((v k 216 799) = 2) → ((v k 216 798) ≠ 1) → False := money21 (v k 216 798) (eqAt k 36 798)

private theorem l3102 (k : Nat) : ((v k 216 799) = 3) → ((v k 216 798) ≠ 1) → False := money31 (v k 216 798) (eqAt k 36 798)

private theorem l3105 (k : Nat) : ((v k 324 1152) = 0) → ((v k 162 576) = 0) → False := m23x01 (v k 324 1151) (v k 162 576) (v k 108 384) (eqAt k 54 1151)

private theorem l3124 (k : Nat) : ((v k 324 1153) = 1) → ((v k 324 1152) ≠ 0) → False := money10 (v k 324 1152) (eqAt k 54 1152)

private theorem l3126 (k : Nat) : ((v k 324 1153) = 2) → ((v k 324 1152) ≠ 0) → False := money20 (v k 324 1152) (eqAt k 54 1152)

private theorem l3129 (k : Nat) : ((v k 324 1153) = 3) → ((v k 324 1152) ≠ 0) → False := money30 (v k 324 1152) (eqAt k 54 1152)

private theorem l3131 (k : Nat) : ((v k 324 1153) = 3) → ((v k 324 1152) ≠ 2) → False := money32 (v k 324 1152) (eqAt k 54 1152)

private theorem l3132 (k : Nat) : ((v k 324 1154) = 0) → ((v k 324 1153) = 0) → False := m2x00 (v k 324 1153) (v k 162 577) (eqAt k 54 1153)

private theorem l3133 (k : Nat) : ((v k 324 1154) = 0) → ((v k 162 577) = 0) → False := m2x01 (v k 324 1153) (v k 162 577) (eqAt k 54 1153)

private theorem l3147 (k : Nat) : ((v k 324 1155) = 0) → ((v k 108 385) = 0) → False := m3x01 (v k 324 1154) (v k 108 385) (eqAt k 54 1154)

private theorem l3150 (k : Nat) : ((v k 324 1155) = 1) → ((v k 324 1154) ≠ 0) → ((v k 108 385) ≠ 0) → False := m3y10 (v k 324 1154) (v k 108 385) (eqAt k 54 1154)

private theorem l3153 (k : Nat) : ((v k 324 1155) = 2) → ((v k 324 1154) ≠ 0) → ((v k 108 385) ≠ 0) → False := m3y20 (v k 324 1154) (v k 108 385) (eqAt k 54 1154)

private theorem l3157 (k : Nat) : ((v k 324 1155) = 3) → ((v k 324 1154) ≠ 0) → ((v k 108 385) ≠ 0) → False := m3y30 (v k 324 1154) (v k 108 385) (eqAt k 54 1154)

private theorem l3161 (k : Nat) : ((v k 324 1164) = 0) → ((v k 162 582) = 0) → False := m23x01 (v k 324 1163) (v k 162 582) (v k 108 388) (eqAt k 54 1163)

private theorem l3180 (k : Nat) : ((v k 324 1165) = 1) → ((v k 324 1164) ≠ 0) → False := money10 (v k 324 1164) (eqAt k 54 1164)

private theorem l3182 (k : Nat) : ((v k 324 1165) = 2) → ((v k 324 1164) ≠ 0) → False := money20 (v k 324 1164) (eqAt k 54 1164)

private theorem l3183 (k : Nat) : ((v k 324 1165) = 2) → ((v k 324 1164) ≠ 1) → False := money21 (v k 324 1164) (eqAt k 54 1164)

private theorem l3185 (k : Nat) : ((v k 324 1165) = 3) → ((v k 324 1164) ≠ 0) → False := money30 (v k 324 1164) (eqAt k 54 1164)

private theorem l3188 (k : Nat) : ((v k 324 1166) = 0) → ((v k 324 1165) = 0) → False := m2x00 (v k 324 1165) (v k 162 583) (eqAt k 54 1165)

private theorem l3189 (k : Nat) : ((v k 324 1166) = 0) → ((v k 162 583) = 0) → False := m2x01 (v k 324 1165) (v k 162 583) (eqAt k 54 1165)

private theorem l3205 (k : Nat) : ((v k 324 1167) = 1) → ((v k 108 389) = 1) → False := m3x11 (v k 324 1166) (v k 108 389) (eqAt k 54 1166)

private theorem l3209 (k : Nat) : ((v k 324 1167) = 2) → ((v k 324 1166) ≠ 0) → ((v k 108 389) ≠ 0) → False := m3y20 (v k 324 1166) (v k 108 389) (eqAt k 54 1166)

private theorem l3213 (k : Nat) : ((v k 324 1167) = 3) → ((v k 324 1166) ≠ 0) → ((v k 108 389) ≠ 0) → False := m3y30 (v k 324 1166) (v k 108 389) (eqAt k 54 1166)

private theorem l3216 (k : Nat) : ((v k 324 1168) = 0) → ((v k 324 1167) = 0) → False := m2x00 (v k 324 1167) (v k 162 584) (eqAt k 54 1167)

private theorem l3232 (k : Nat) : ((v k 324 1169) = 1) → ((v k 324 1168) ≠ 0) → False := money10 (v k 324 1168) (eqAt k 54 1168)

private theorem l3234 (k : Nat) : ((v k 324 1169) = 2) → ((v k 324 1168) ≠ 0) → False := money20 (v k 324 1168) (eqAt k 54 1168)

private theorem l3237 (k : Nat) : ((v k 324 1169) = 3) → ((v k 324 1168) ≠ 0) → False := money30 (v k 324 1168) (eqAt k 54 1168)

private theorem l3240 (k : Nat) : ((v k 324 1170) = 0) → ((v k 324 1169) = 0) → False := m23x00 (v k 324 1169) (v k 162 585) (v k 108 390) (eqAt k 54 1169)

private theorem l3260 (k : Nat) : ((v k 324 1171) = 1) → ((v k 324 1170) ≠ 0) → False := money10 (v k 324 1170) (eqAt k 54 1170)

private theorem l3262 (k : Nat) : ((v k 324 1171) = 2) → ((v k 324 1170) ≠ 0) → False := money20 (v k 324 1170) (eqAt k 54 1170)

private theorem l3263 (k : Nat) : ((v k 324 1171) = 2) → ((v k 324 1170) ≠ 1) → False := money21 (v k 324 1170) (eqAt k 54 1170)

private theorem l3265 (k : Nat) : ((v k 324 1171) = 3) → ((v k 324 1170) ≠ 0) → False := money30 (v k 324 1170) (eqAt k 54 1170)

private theorem l3267 (k : Nat) : ((v k 324 1171) = 3) → ((v k 324 1170) ≠ 2) → False := money32 (v k 324 1170) (eqAt k 54 1170)

private theorem l3268 (k : Nat) : ((v k 324 1172) = 0) → ((v k 324 1171) = 0) → False := m2x00 (v k 324 1171) (v k 162 586) (eqAt k 54 1171)

private theorem l3283 (k : Nat) : ((v k 324 1173) = 0) → ((v k 108 391) = 0) → False := m3x01 (v k 324 1172) (v k 108 391) (eqAt k 54 1172)

private theorem l3297 (k : Nat) : ((v k 324 1176) = 0) → ((v k 162 588) = 0) → False := m23x01 (v k 324 1175) (v k 162 588) (v k 108 392) (eqAt k 54 1175)

private theorem l3316 (k : Nat) : ((v k 324 1177) = 1) → ((v k 324 1176) ≠ 0) → False := money10 (v k 324 1176) (eqAt k 54 1176)

private theorem l3318 (k : Nat) : ((v k 324 1177) = 2) → ((v k 324 1176) ≠ 0) → False := money20 (v k 324 1176) (eqAt k 54 1176)

private theorem l3319 (k : Nat) : ((v k 324 1177) = 2) → ((v k 324 1176) ≠ 1) → False := money21 (v k 324 1176) (eqAt k 54 1176)

private theorem l3321 (k : Nat) : ((v k 324 1177) = 3) → ((v k 324 1176) ≠ 0) → False := money30 (v k 324 1176) (eqAt k 54 1176)

private theorem l3323 (k : Nat) : ((v k 324 1177) = 3) → ((v k 324 1176) ≠ 2) → False := money32 (v k 324 1176) (eqAt k 54 1176)

private theorem l3324 (k : Nat) : ((v k 324 1178) = 0) → ((v k 324 1177) = 0) → False := m2x00 (v k 324 1177) (v k 162 589) (eqAt k 54 1177)

private theorem l3325 (k : Nat) : ((v k 324 1178) = 0) → ((v k 162 589) = 0) → False := m2x01 (v k 324 1177) (v k 162 589) (eqAt k 54 1177)

private theorem l3339 (k : Nat) : ((v k 324 1179) = 0) → ((v k 108 393) = 0) → False := m3x01 (v k 324 1178) (v k 108 393) (eqAt k 54 1178)

private theorem l3353 (k : Nat) : ((v k 324 1188) = 0) → ((v k 162 594) = 0) → False := m23x01 (v k 324 1187) (v k 162 594) (v k 108 396) (eqAt k 54 1187)

private theorem l3372 (k : Nat) : ((v k 324 1189) = 1) → ((v k 324 1188) ≠ 0) → False := money10 (v k 324 1188) (eqAt k 54 1188)

private theorem l3374 (k : Nat) : ((v k 324 1189) = 2) → ((v k 324 1188) ≠ 0) → False := money20 (v k 324 1188) (eqAt k 54 1188)

private theorem l3377 (k : Nat) : ((v k 324 1189) = 3) → ((v k 324 1188) ≠ 0) → False := money30 (v k 324 1188) (eqAt k 54 1188)

private theorem l3380 (k : Nat) : ((v k 324 1190) = 0) → ((v k 324 1189) = 0) → False := m2x00 (v k 324 1189) (v k 162 595) (eqAt k 54 1189)

private theorem l3381 (k : Nat) : ((v k 324 1190) = 0) → ((v k 162 595) = 0) → False := m2x01 (v k 324 1189) (v k 162 595) (eqAt k 54 1189)

private theorem l3383 (k : Nat) : ((v k 324 1190) = 1) → ((v k 162 595) = 1) → False := m2x11 (v k 324 1189) (v k 162 595) (eqAt k 54 1189)

private theorem l3395 (k : Nat) : ((v k 324 1191) = 0) → ((v k 108 397) = 0) → False := m3x01 (v k 324 1190) (v k 108 397) (eqAt k 54 1190)

private theorem l3402 (k : Nat) : ((v k 324 1191) = 2) → ((v k 324 1190) ≠ 1) → ((v k 108 397) ≠ 1) → False := m3y21 (v k 324 1190) (v k 108 397) (eqAt k 54 1190)

private theorem l3406 (k : Nat) : ((v k 324 1191) = 3) → ((v k 324 1190) ≠ 1) → ((v k 108 397) ≠ 1) → False := m3y31 (v k 324 1190) (v k 108 397) (eqAt k 54 1190)

private theorem l3409 (k : Nat) : ((v k 324 1192) = 0) → ((v k 162 596) = 0) → False := m2x01 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l3410 (k : Nat) : ((v k 324 1192) = 1) → ((v k 324 1191) = 1) → False := m2x10 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l3412 (k : Nat) : ((v k 324 1192) = 1) → ((v k 324 1191) ≠ 0) → ((v k 162 596) ≠ 0) → False := m2y10 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l3415 (k : Nat) : ((v k 324 1192) = 2) → ((v k 324 1191) ≠ 0) → ((v k 162 596) ≠ 0) → False := m2y20 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l3419 (k : Nat) : ((v k 324 1192) = 3) → ((v k 324 1191) ≠ 0) → ((v k 162 596) ≠ 0) → False := m2y30 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l3420 (k : Nat) : ((v k 324 1192) = 3) → ((v k 324 1191) ≠ 1) → ((v k 162 596) ≠ 1) → False := m2y31 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l3421 (k : Nat) : ((v k 324 1192) = 3) → ((v k 324 1191) ≠ 2) → ((v k 162 596) ≠ 2) → False := m2y32 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l3422 (k : Nat) : ((v k 324 1193) = 0) → ((v k 324 1192) = 0) → False := monex00 (v k 324 1192) (eqAt k 54 1192)

private theorem l3424 (k : Nat) : ((v k 324 1193) = 1) → ((v k 324 1192) ≠ 0) → False := money10 (v k 324 1192) (eqAt k 54 1192)

private theorem l3427 (k : Nat) : ((v k 324 1193) = 2) → ((v k 324 1192) ≠ 1) → False := money21 (v k 324 1192) (eqAt k 54 1192)

private theorem l3430 (k : Nat) : ((v k 324 1193) = 3) → ((v k 324 1192) ≠ 1) → False := money31 (v k 324 1192) (eqAt k 54 1192)

private theorem l3435 (k : Nat) : ((v k 324 1194) = 1) → ((v k 324 1193) = 1) → False := m23x10 (v k 324 1193) (v k 162 597) (v k 108 398) (eqAt k 54 1193)

private theorem l3437 (k : Nat) : ((v k 324 1194) = 1) → ((v k 108 398) = 1) → False := m23x12 (v k 324 1193) (v k 162 597) (v k 108 398) (eqAt k 54 1193)

private theorem l3451 (k : Nat) : ((v k 432 1538) = 0) → ((v k 216 769) = 0) → False := m2x01 (v k 432 1537) (v k 216 769) (eqAt k 72 1537)

private theorem l3468 (k : Nat) : ((v k 432 1539) = 1) → ((v k 432 1538) ≠ 0) → ((v k 144 513) ≠ 0) → False := m3y10 (v k 432 1538) (v k 144 513) (eqAt k 72 1538)

private theorem l3471 (k : Nat) : ((v k 432 1539) = 2) → ((v k 432 1538) ≠ 0) → ((v k 144 513) ≠ 0) → False := m3y20 (v k 432 1538) (v k 144 513) (eqAt k 72 1538)

private theorem l3475 (k : Nat) : ((v k 432 1539) = 3) → ((v k 432 1538) ≠ 0) → ((v k 144 513) ≠ 0) → False := m3y30 (v k 432 1538) (v k 144 513) (eqAt k 72 1538)

private theorem l3478 (k : Nat) : ((v k 432 1540) = 0) → ((v k 432 1539) = 0) → False := m2x00 (v k 432 1539) (v k 216 770) (eqAt k 72 1539)

private theorem l3481 (k : Nat) : ((v k 432 1540) = 1) → ((v k 216 770) = 1) → False := m2x11 (v k 432 1539) (v k 216 770) (eqAt k 72 1539)

private theorem l3491 (k : Nat) : ((v k 432 1540) = 3) → ((v k 432 1539) ≠ 2) → ((v k 216 770) ≠ 2) → False := m2y32 (v k 432 1539) (v k 216 770) (eqAt k 72 1539)

private theorem l3494 (k : Nat) : ((v k 432 1541) = 1) → ((v k 432 1540) ≠ 0) → False := money10 (v k 432 1540) (eqAt k 72 1540)

private theorem l3496 (k : Nat) : ((v k 432 1541) = 2) → ((v k 432 1540) ≠ 0) → False := money20 (v k 432 1540) (eqAt k 72 1540)

private theorem l3497 (k : Nat) : ((v k 432 1541) = 2) → ((v k 432 1540) ≠ 1) → False := money21 (v k 432 1540) (eqAt k 72 1540)

private theorem l3499 (k : Nat) : ((v k 432 1541) = 3) → ((v k 432 1540) ≠ 0) → False := money30 (v k 432 1540) (eqAt k 72 1540)

private theorem l3501 (k : Nat) : ((v k 432 1541) = 3) → ((v k 432 1540) ≠ 2) → False := money32 (v k 432 1540) (eqAt k 72 1540)

private theorem l3502 (k : Nat) : ((v k 432 1542) = 0) → ((v k 432 1541) = 0) → False := m23x00 (v k 432 1541) (v k 216 771) (v k 144 514) (eqAt k 72 1541)

private theorem l3506 (k : Nat) : ((v k 432 1542) = 1) → ((v k 216 771) = 1) → False := m23x11 (v k 432 1541) (v k 216 771) (v k 144 514) (eqAt k 72 1541)

private theorem l3519 (k : Nat) : ((v k 432 1542) = 3) → ((v k 432 1541) ≠ 2) → ((v k 216 771) ≠ 2) → ((v k 144 514) ≠ 2) → False := m23y32 (v k 432 1541) (v k 216 771) (v k 144 514) (eqAt k 72 1541)

private theorem l3521 (k : Nat) : ((v k 432 1554) = 0) → ((v k 216 777) = 0) → False := m23x01 (v k 432 1553) (v k 216 777) (v k 144 518) (eqAt k 72 1553)

private theorem l3522 (k : Nat) : ((v k 432 1554) = 0) → ((v k 144 518) = 0) → False := m23x02 (v k 432 1553) (v k 216 777) (v k 144 518) (eqAt k 72 1553)

private theorem l3540 (k : Nat) : ((v k 432 1555) = 1) → ((v k 432 1554) ≠ 0) → False := money10 (v k 432 1554) (eqAt k 72 1554)

private theorem l3542 (k : Nat) : ((v k 432 1555) = 2) → ((v k 432 1554) ≠ 0) → False := money20 (v k 432 1554) (eqAt k 72 1554)

private theorem l3545 (k : Nat) : ((v k 432 1555) = 3) → ((v k 432 1554) ≠ 0) → False := money30 (v k 432 1554) (eqAt k 72 1554)

private theorem l3548 (k : Nat) : ((v k 432 1556) = 0) → ((v k 432 1555) = 0) → False := m2x00 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3551 (k : Nat) : ((v k 432 1556) = 1) → ((v k 216 778) = 1) → False := m2x11 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3561 (k : Nat) : ((v k 432 1556) = 3) → ((v k 432 1555) ≠ 2) → ((v k 216 778) ≠ 2) → False := m2y32 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3564 (k : Nat) : ((v k 432 1560) = 0) → ((v k 144 520) = 0) → False := m23x02 (v k 432 1559) (v k 216 780) (v k 144 520) (eqAt k 72 1559)

private theorem l3582 (k : Nat) : ((v k 432 1561) = 1) → ((v k 432 1560) ≠ 0) → False := money10 (v k 432 1560) (eqAt k 72 1560)

private theorem l3584 (k : Nat) : ((v k 432 1561) = 2) → ((v k 432 1560) ≠ 0) → False := money20 (v k 432 1560) (eqAt k 72 1560)

private theorem l3587 (k : Nat) : ((v k 432 1561) = 3) → ((v k 432 1560) ≠ 0) → False := money30 (v k 432 1560) (eqAt k 72 1560)

private theorem l3590 (k : Nat) : ((v k 432 1562) = 0) → ((v k 432 1561) = 0) → False := m2x00 (v k 432 1561) (v k 216 781) (eqAt k 72 1561)

private theorem l3593 (k : Nat) : ((v k 432 1562) = 1) → ((v k 216 781) = 1) → False := m2x11 (v k 432 1561) (v k 216 781) (eqAt k 72 1561)

private theorem l3603 (k : Nat) : ((v k 432 1562) = 3) → ((v k 432 1561) ≠ 2) → ((v k 216 781) ≠ 2) → False := m2y32 (v k 432 1561) (v k 216 781) (eqAt k 72 1561)

private theorem l3607 (k : Nat) : ((v k 432 1563) = 1) → ((v k 144 521) = 1) → False := m3x11 (v k 432 1562) (v k 144 521) (eqAt k 72 1562)

private theorem l3611 (k : Nat) : ((v k 432 1563) = 2) → ((v k 432 1562) ≠ 0) → ((v k 144 521) ≠ 0) → False := m3y20 (v k 432 1562) (v k 144 521) (eqAt k 72 1562)

private theorem l3615 (k : Nat) : ((v k 432 1563) = 3) → ((v k 432 1562) ≠ 0) → ((v k 144 521) ≠ 0) → False := m3y30 (v k 432 1562) (v k 144 521) (eqAt k 72 1562)

private theorem l3618 (k : Nat) : ((v k 432 1564) = 0) → ((v k 432 1563) = 0) → False := m2x00 (v k 432 1563) (v k 216 782) (eqAt k 72 1563)

private theorem l3621 (k : Nat) : ((v k 432 1564) = 1) → ((v k 216 782) = 1) → False := m2x11 (v k 432 1563) (v k 216 782) (eqAt k 72 1563)

private theorem l3631 (k : Nat) : ((v k 432 1564) = 3) → ((v k 432 1563) ≠ 2) → ((v k 216 782) ≠ 2) → False := m2y32 (v k 432 1563) (v k 216 782) (eqAt k 72 1563)

private theorem l3633 (k : Nat) : ((v k 432 1570) = 0) → ((v k 216 785) = 0) → False := m2x01 (v k 432 1569) (v k 216 785) (eqAt k 72 1569)

private theorem l3648 (k : Nat) : ((v k 432 1571) = 1) → ((v k 432 1570) ≠ 0) → False := money10 (v k 432 1570) (eqAt k 72 1570)

private theorem l3650 (k : Nat) : ((v k 432 1571) = 2) → ((v k 432 1570) ≠ 0) → False := money20 (v k 432 1570) (eqAt k 72 1570)

private theorem l3651 (k : Nat) : ((v k 432 1571) = 2) → ((v k 432 1570) ≠ 1) → False := money21 (v k 432 1570) (eqAt k 72 1570)

private theorem l3653 (k : Nat) : ((v k 432 1571) = 3) → ((v k 432 1570) ≠ 0) → False := money30 (v k 432 1570) (eqAt k 72 1570)

private theorem l3654 (k : Nat) : ((v k 432 1571) = 3) → ((v k 432 1570) ≠ 1) → False := money31 (v k 432 1570) (eqAt k 72 1570)

private theorem l3656 (k : Nat) : ((v k 432 1572) = 0) → ((v k 432 1571) = 0) → False := m23x00 (v k 432 1571) (v k 216 786) (v k 144 524) (eqAt k 72 1571)

private theorem l3660 (k : Nat) : ((v k 432 1572) = 1) → ((v k 216 786) = 1) → False := m23x11 (v k 432 1571) (v k 216 786) (v k 144 524) (eqAt k 72 1571)

private theorem l3673 (k : Nat) : ((v k 432 1572) = 3) → ((v k 432 1571) ≠ 2) → ((v k 216 786) ≠ 2) → ((v k 144 524) ≠ 2) → False := m23y32 (v k 432 1571) (v k 216 786) (v k 144 524) (eqAt k 72 1571)

private theorem l3675 (k : Nat) : ((v k 432 1584) = 0) → ((v k 216 792) = 0) → False := m23x01 (v k 432 1583) (v k 216 792) (v k 144 528) (eqAt k 72 1583)

private theorem l3694 (k : Nat) : ((v k 432 1585) = 1) → ((v k 432 1584) ≠ 0) → False := money10 (v k 432 1584) (eqAt k 72 1584)

private theorem l3696 (k : Nat) : ((v k 432 1585) = 2) → ((v k 432 1584) ≠ 0) → False := money20 (v k 432 1584) (eqAt k 72 1584)

private theorem l3699 (k : Nat) : ((v k 432 1585) = 3) → ((v k 432 1584) ≠ 0) → False := money30 (v k 432 1584) (eqAt k 72 1584)

private theorem l3702 (k : Nat) : ((v k 432 1586) = 0) → ((v k 432 1585) = 0) → False := m2x00 (v k 432 1585) (v k 216 793) (eqAt k 72 1585)

private theorem l3705 (k : Nat) : ((v k 432 1586) = 1) → ((v k 216 793) = 1) → False := m2x11 (v k 432 1585) (v k 216 793) (eqAt k 72 1585)

private theorem l3715 (k : Nat) : ((v k 432 1586) = 3) → ((v k 432 1585) ≠ 2) → ((v k 216 793) ≠ 2) → False := m2y32 (v k 432 1585) (v k 216 793) (eqAt k 72 1585)

private theorem l3719 (k : Nat) : ((v k 432 1588) = 1) → ((v k 216 794) = 1) → False := m2x11 (v k 432 1587) (v k 216 794) (eqAt k 72 1587)

private theorem l3723 (k : Nat) : ((v k 432 1588) = 2) → ((v k 432 1587) ≠ 0) → ((v k 216 794) ≠ 0) → False := m2y20 (v k 432 1587) (v k 216 794) (eqAt k 72 1587)

private theorem l3727 (k : Nat) : ((v k 432 1588) = 3) → ((v k 432 1587) ≠ 0) → ((v k 216 794) ≠ 0) → False := m2y30 (v k 432 1587) (v k 216 794) (eqAt k 72 1587)

private theorem l3729 (k : Nat) : ((v k 432 1588) = 3) → ((v k 432 1587) ≠ 2) → ((v k 216 794) ≠ 2) → False := m2y32 (v k 432 1587) (v k 216 794) (eqAt k 72 1587)

private theorem l3730 (k : Nat) : ((v k 432 1589) = 0) → ((v k 432 1588) = 0) → False := monex00 (v k 432 1588) (eqAt k 72 1588)

private theorem l3746 (k : Nat) : ((v k 432 1590) = 1) → ((v k 432 1589) ≠ 0) → ((v k 216 795) ≠ 0) → ((v k 144 530) ≠ 0) → False := m23y10 (v k 432 1589) (v k 216 795) (v k 144 530) (eqAt k 72 1589)

private theorem l3748 (k : Nat) : ((v k 432 1590) = 2) → ((v k 216 795) = 2) → False := m23x21 (v k 432 1589) (v k 216 795) (v k 144 530) (eqAt k 72 1589)

private theorem l3755 (k : Nat) : ((v k 432 1590) = 3) → ((v k 432 1589) ≠ 0) → ((v k 216 795) ≠ 0) → ((v k 144 530) ≠ 0) → False := m23y30 (v k 432 1589) (v k 216 795) (v k 144 530) (eqAt k 72 1589)

private theorem l3758 (k : Nat) : ((v k 432 1591) = 0) → ((v k 432 1590) = 0) → False := monex00 (v k 432 1590) (eqAt k 72 1590)

private theorem l3762 (k : Nat) : ((v k 432 1591) = 2) → ((v k 432 1590) ≠ 0) → False := money20 (v k 432 1590) (eqAt k 72 1590)

private theorem l3763 (k : Nat) : ((v k 432 1591) = 2) → ((v k 432 1590) ≠ 1) → False := money21 (v k 432 1590) (eqAt k 72 1590)

private theorem l3765 (k : Nat) : ((v k 432 1591) = 3) → ((v k 432 1590) ≠ 0) → False := money30 (v k 432 1590) (eqAt k 72 1590)

private theorem l3766 (k : Nat) : ((v k 432 1591) = 3) → ((v k 432 1590) ≠ 1) → False := money31 (v k 432 1590) (eqAt k 72 1590)

private theorem l3769 (k : Nat) : ((v k 432 1592) = 0) → ((v k 216 796) = 0) → False := m2x01 (v k 432 1591) (v k 216 796) (eqAt k 72 1591)

private theorem l3770 (k : Nat) : ((v k 432 1592) = 1) → ((v k 432 1591) = 1) → False := m2x10 (v k 432 1591) (v k 216 796) (eqAt k 72 1591)

private theorem l3781 (k : Nat) : ((v k 432 1592) = 3) → ((v k 432 1591) ≠ 2) → ((v k 216 796) ≠ 2) → False := m2y32 (v k 432 1591) (v k 216 796) (eqAt k 72 1591)

private theorem l3783 (k : Nat) : ((v k 432 1596) = 0) → ((v k 216 798) = 0) → False := m23x01 (v k 432 1595) (v k 216 798) (v k 144 532) (eqAt k 72 1595)

private theorem l3802 (k : Nat) : ((v k 432 1597) = 1) → ((v k 432 1596) ≠ 0) → False := money10 (v k 432 1596) (eqAt k 72 1596)

private theorem l3804 (k : Nat) : ((v k 432 1597) = 2) → ((v k 432 1596) ≠ 0) → False := money20 (v k 432 1596) (eqAt k 72 1596)

private theorem l3805 (k : Nat) : ((v k 432 1597) = 2) → ((v k 432 1596) ≠ 1) → False := money21 (v k 432 1596) (eqAt k 72 1596)

private theorem l3807 (k : Nat) : ((v k 432 1597) = 3) → ((v k 432 1596) ≠ 0) → False := money30 (v k 432 1596) (eqAt k 72 1596)

private theorem l3808 (k : Nat) : ((v k 432 1597) = 3) → ((v k 432 1596) ≠ 1) → False := money31 (v k 432 1596) (eqAt k 72 1596)

private theorem l3810 (k : Nat) : ((v k 432 1598) = 0) → ((v k 432 1597) = 0) → False := m2x00 (v k 432 1597) (v k 216 799) (eqAt k 72 1597)

private theorem l3813 (k : Nat) : ((v k 432 1598) = 1) → ((v k 216 799) = 1) → False := m2x11 (v k 432 1597) (v k 216 799) (eqAt k 72 1597)

private theorem l3823 (k : Nat) : ((v k 432 1598) = 3) → ((v k 432 1597) ≠ 2) → ((v k 216 799) ≠ 2) → False := m2y32 (v k 432 1597) (v k 216 799) (eqAt k 72 1597)

private theorem l3825 (k : Nat) : ((v k 648 2307) = 0) → ((v k 216 769) = 0) → False := m3x01 (v k 648 2306) (v k 216 769) (eqAt k 108 2306)

private theorem l3839 (k : Nat) : ((v k 648 2308) = 0) → ((v k 324 1154) = 0) → False := m2x01 (v k 648 2307) (v k 324 1154) (eqAt k 108 2307)

private theorem l3842 (k : Nat) : ((v k 648 2308) = 1) → ((v k 648 2307) ≠ 0) → ((v k 324 1154) ≠ 0) → False := m2y10 (v k 648 2307) (v k 324 1154) (eqAt k 108 2307)

private theorem l3845 (k : Nat) : ((v k 648 2308) = 2) → ((v k 648 2307) ≠ 0) → ((v k 324 1154) ≠ 0) → False := m2y20 (v k 648 2307) (v k 324 1154) (eqAt k 108 2307)

private theorem l3849 (k : Nat) : ((v k 648 2308) = 3) → ((v k 648 2307) ≠ 0) → ((v k 324 1154) ≠ 0) → False := m2y30 (v k 648 2307) (v k 324 1154) (eqAt k 108 2307)

private theorem l3852 (k : Nat) : ((v k 648 2309) = 0) → ((v k 648 2308) = 0) → False := monex00 (v k 648 2308) (eqAt k 108 2308)

private theorem l3854 (k : Nat) : ((v k 648 2309) = 1) → ((v k 648 2308) ≠ 0) → False := money10 (v k 648 2308) (eqAt k 108 2308)

private theorem l3856 (k : Nat) : ((v k 648 2309) = 2) → ((v k 648 2308) ≠ 0) → False := money20 (v k 648 2308) (eqAt k 108 2308)

private theorem l3857 (k : Nat) : ((v k 648 2309) = 2) → ((v k 648 2308) ≠ 1) → False := money21 (v k 648 2308) (eqAt k 108 2308)

private theorem l3859 (k : Nat) : ((v k 648 2309) = 3) → ((v k 648 2308) ≠ 0) → False := money30 (v k 648 2308) (eqAt k 108 2308)

private theorem l3861 (k : Nat) : ((v k 648 2309) = 3) → ((v k 648 2308) ≠ 2) → False := money32 (v k 648 2308) (eqAt k 108 2308)

private theorem l3862 (k : Nat) : ((v k 648 2310) = 0) → ((v k 648 2309) = 0) → False := m23x00 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3863 (k : Nat) : ((v k 648 2310) = 0) → ((v k 324 1155) = 0) → False := m23x01 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3865 (k : Nat) : ((v k 648 2310) = 1) → ((v k 648 2309) = 1) → False := m23x10 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3872 (k : Nat) : ((v k 648 2310) = 2) → ((v k 648 2309) ≠ 0) → ((v k 324 1155) ≠ 0) → ((v k 216 770) ≠ 0) → False := m23y20 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3877 (k : Nat) : ((v k 648 2310) = 3) → ((v k 648 2309) ≠ 0) → ((v k 324 1155) ≠ 0) → ((v k 216 770) ≠ 0) → False := m23y30 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3882 (k : Nat) : ((v k 648 2311) = 1) → ((v k 648 2310) ≠ 0) → False := money10 (v k 648 2310) (eqAt k 108 2310)

private theorem l3884 (k : Nat) : ((v k 648 2311) = 2) → ((v k 648 2310) ≠ 0) → False := money20 (v k 648 2310) (eqAt k 108 2310)

private theorem l3888 (k : Nat) : ((v k 648 2311) = 3) → ((v k 648 2310) ≠ 1) → False := money31 (v k 648 2310) (eqAt k 108 2310)

private theorem l3890 (k : Nat) : ((v k 648 2312) = 0) → ((v k 648 2311) = 0) → False := m2x00 (v k 648 2311) (v k 324 1156) (eqAt k 108 2311)

private theorem l3908 (k : Nat) : ((v k 648 2313) = 1) → ((v k 648 2312) ≠ 0) → ((v k 216 771) ≠ 0) → False := m3y10 (v k 648 2312) (v k 216 771) (eqAt k 108 2312)

private theorem l3911 (k : Nat) : ((v k 648 2313) = 2) → ((v k 648 2312) ≠ 0) → ((v k 216 771) ≠ 0) → False := m3y20 (v k 648 2312) (v k 216 771) (eqAt k 108 2312)

private theorem l3915 (k : Nat) : ((v k 648 2313) = 3) → ((v k 648 2312) ≠ 0) → ((v k 216 771) ≠ 0) → False := m3y30 (v k 648 2312) (v k 216 771) (eqAt k 108 2312)

private theorem l3919 (k : Nat) : ((v k 648 2331) = 0) → ((v k 216 777) = 0) → False := m3x01 (v k 648 2330) (v k 216 777) (eqAt k 108 2330)

private theorem l3936 (k : Nat) : ((v k 648 2332) = 1) → ((v k 648 2331) ≠ 0) → ((v k 324 1166) ≠ 0) → False := m2y10 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l3939 (k : Nat) : ((v k 648 2332) = 2) → ((v k 648 2331) ≠ 0) → ((v k 324 1166) ≠ 0) → False := m2y20 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l3943 (k : Nat) : ((v k 648 2332) = 3) → ((v k 648 2331) ≠ 0) → ((v k 324 1166) ≠ 0) → False := m2y30 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l3946 (k : Nat) : ((v k 648 2333) = 0) → ((v k 648 2332) = 0) → False := monex00 (v k 648 2332) (eqAt k 108 2332)

private theorem l3951 (k : Nat) : ((v k 648 2333) = 2) → ((v k 648 2332) ≠ 1) → False := money21 (v k 648 2332) (eqAt k 108 2332)

private theorem l3954 (k : Nat) : ((v k 648 2333) = 3) → ((v k 648 2332) ≠ 1) → False := money31 (v k 648 2332) (eqAt k 108 2332)

private theorem l3959 (k : Nat) : ((v k 648 2334) = 1) → ((v k 648 2333) = 1) → False := m23x10 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l3962 (k : Nat) : ((v k 648 2334) = 1) → ((v k 648 2333) ≠ 0) → ((v k 324 1167) ≠ 0) → ((v k 216 778) ≠ 0) → False := m23y10 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l3966 (k : Nat) : ((v k 648 2334) = 2) → ((v k 648 2333) ≠ 0) → ((v k 324 1167) ≠ 0) → ((v k 216 778) ≠ 0) → False := m23y20 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l3971 (k : Nat) : ((v k 648 2334) = 3) → ((v k 648 2333) ≠ 0) → ((v k 324 1167) ≠ 0) → ((v k 216 778) ≠ 0) → False := m23y30 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l3975 (k : Nat) : ((v k 648 2342) = 0) → ((v k 324 1171) = 0) → False := m2x01 (v k 648 2341) (v k 324 1171) (eqAt k 108 2341)

private theorem l3988 (k : Nat) : ((v k 648 2343) = 0) → ((v k 648 2342) = 0) → False := m3x00 (v k 648 2342) (v k 216 781) (eqAt k 108 2342)

private theorem l3989 (k : Nat) : ((v k 648 2343) = 0) → ((v k 216 781) = 0) → False := m3x01 (v k 648 2342) (v k 216 781) (eqAt k 108 2342)

private theorem l3991 (k : Nat) : ((v k 648 2343) = 1) → ((v k 216 781) = 1) → False := m3x11 (v k 648 2342) (v k 216 781) (eqAt k 108 2342)

private theorem l3995 (k : Nat) : ((v k 648 2343) = 2) → ((v k 648 2342) ≠ 0) → ((v k 216 781) ≠ 0) → False := m3y20 (v k 648 2342) (v k 216 781) (eqAt k 108 2342)

private theorem l3999 (k : Nat) : ((v k 648 2343) = 3) → ((v k 648 2342) ≠ 0) → ((v k 216 781) ≠ 0) → False := m3y30 (v k 648 2342) (v k 216 781) (eqAt k 108 2342)

private theorem l4006 (k : Nat) : ((v k 648 2344) = 1) → ((v k 648 2343) ≠ 0) → ((v k 324 1172) ≠ 0) → False := m2y10 (v k 648 2343) (v k 324 1172) (eqAt k 108 2343)

private theorem l4009 (k : Nat) : ((v k 648 2344) = 2) → ((v k 648 2343) ≠ 0) → ((v k 324 1172) ≠ 0) → False := m2y20 (v k 648 2343) (v k 324 1172) (eqAt k 108 2343)

private theorem l4013 (k : Nat) : ((v k 648 2344) = 3) → ((v k 648 2343) ≠ 0) → ((v k 324 1172) ≠ 0) → False := m2y30 (v k 648 2343) (v k 324 1172) (eqAt k 108 2343)

private theorem l4016 (k : Nat) : ((v k 648 2345) = 0) → ((v k 648 2344) = 0) → False := monex00 (v k 648 2344) (eqAt k 108 2344)

private theorem l4032 (k : Nat) : ((v k 648 2346) = 1) → ((v k 648 2345) ≠ 0) → ((v k 324 1173) ≠ 0) → ((v k 216 782) ≠ 0) → False := m23y10 (v k 648 2345) (v k 324 1173) (v k 216 782) (eqAt k 108 2345)

private theorem l4036 (k : Nat) : ((v k 648 2346) = 2) → ((v k 648 2345) ≠ 0) → ((v k 324 1173) ≠ 0) → ((v k 216 782) ≠ 0) → False := m23y20 (v k 648 2345) (v k 324 1173) (v k 216 782) (eqAt k 108 2345)

private theorem l4041 (k : Nat) : ((v k 648 2346) = 3) → ((v k 648 2345) ≠ 0) → ((v k 324 1173) ≠ 0) → ((v k 216 782) ≠ 0) → False := m23y30 (v k 648 2345) (v k 324 1173) (v k 216 782) (eqAt k 108 2345)

private theorem l4045 (k : Nat) : ((v k 648 2355) = 0) → ((v k 216 785) = 0) → False := m3x01 (v k 648 2354) (v k 216 785) (eqAt k 108 2354)

private theorem l4062 (k : Nat) : ((v k 648 2356) = 1) → ((v k 648 2355) ≠ 0) → ((v k 324 1178) ≠ 0) → False := m2y10 (v k 648 2355) (v k 324 1178) (eqAt k 108 2355)

private theorem l4065 (k : Nat) : ((v k 648 2356) = 2) → ((v k 648 2355) ≠ 0) → ((v k 324 1178) ≠ 0) → False := m2y20 (v k 648 2355) (v k 324 1178) (eqAt k 108 2355)

private theorem l4069 (k : Nat) : ((v k 648 2356) = 3) → ((v k 648 2355) ≠ 0) → ((v k 324 1178) ≠ 0) → False := m2y30 (v k 648 2355) (v k 324 1178) (eqAt k 108 2355)

private theorem l4072 (k : Nat) : ((v k 648 2357) = 0) → ((v k 648 2356) = 0) → False := monex00 (v k 648 2356) (eqAt k 108 2356)

private theorem l4087 (k : Nat) : ((v k 648 2358) = 1) → ((v k 216 786) = 1) → False := m23x12 (v k 648 2357) (v k 324 1179) (v k 216 786) (eqAt k 108 2357)

private theorem l4092 (k : Nat) : ((v k 648 2358) = 2) → ((v k 648 2357) ≠ 0) → ((v k 324 1179) ≠ 0) → ((v k 216 786) ≠ 0) → False := m23y20 (v k 648 2357) (v k 324 1179) (v k 216 786) (eqAt k 108 2357)

private theorem l4097 (k : Nat) : ((v k 648 2358) = 3) → ((v k 648 2357) ≠ 0) → ((v k 324 1179) ≠ 0) → ((v k 216 786) ≠ 0) → False := m23y30 (v k 648 2357) (v k 324 1179) (v k 216 786) (eqAt k 108 2357)

private theorem l4102 (k : Nat) : ((v k 648 2376) = 0) → ((v k 216 792) = 0) → False := m23x02 (v k 648 2375) (v k 324 1188) (v k 216 792) (eqAt k 108 2375)

private theorem l4120 (k : Nat) : ((v k 648 2377) = 1) → ((v k 648 2376) ≠ 0) → False := money10 (v k 648 2376) (eqAt k 108 2376)

private theorem l4122 (k : Nat) : ((v k 648 2377) = 2) → ((v k 648 2376) ≠ 0) → False := money20 (v k 648 2376) (eqAt k 108 2376)

private theorem l4125 (k : Nat) : ((v k 648 2377) = 3) → ((v k 648 2376) ≠ 0) → False := money30 (v k 648 2376) (eqAt k 108 2376)

private theorem l4127 (k : Nat) : ((v k 648 2377) = 3) → ((v k 648 2376) ≠ 2) → False := money32 (v k 648 2376) (eqAt k 108 2376)

private theorem l4128 (k : Nat) : ((v k 648 2378) = 0) → ((v k 648 2377) = 0) → False := m2x00 (v k 648 2377) (v k 324 1189) (eqAt k 108 2377)

private theorem l4143 (k : Nat) : ((v k 648 2379) = 0) → ((v k 216 793) = 0) → False := m3x01 (v k 648 2378) (v k 216 793) (eqAt k 108 2378)

private theorem l4146 (k : Nat) : ((v k 648 2379) = 1) → ((v k 648 2378) ≠ 0) → ((v k 216 793) ≠ 0) → False := m3y10 (v k 648 2378) (v k 216 793) (eqAt k 108 2378)

private theorem l4149 (k : Nat) : ((v k 648 2379) = 2) → ((v k 648 2378) ≠ 0) → ((v k 216 793) ≠ 0) → False := m3y20 (v k 648 2378) (v k 216 793) (eqAt k 108 2378)

private theorem l4153 (k : Nat) : ((v k 648 2379) = 3) → ((v k 648 2378) ≠ 0) → ((v k 216 793) ≠ 0) → False := m3y30 (v k 648 2378) (v k 216 793) (eqAt k 108 2378)

private theorem l4160 (k : Nat) : ((v k 648 2380) = 1) → ((v k 648 2379) ≠ 0) → ((v k 324 1190) ≠ 0) → False := m2y10 (v k 648 2379) (v k 324 1190) (eqAt k 108 2379)

private theorem l4163 (k : Nat) : ((v k 648 2380) = 2) → ((v k 648 2379) ≠ 0) → ((v k 324 1190) ≠ 0) → False := m2y20 (v k 648 2379) (v k 324 1190) (eqAt k 108 2379)

private theorem l4167 (k : Nat) : ((v k 648 2380) = 3) → ((v k 648 2379) ≠ 0) → ((v k 324 1190) ≠ 0) → False := m2y30 (v k 648 2379) (v k 324 1190) (eqAt k 108 2379)

private theorem l4170 (k : Nat) : ((v k 648 2381) = 0) → ((v k 648 2380) = 0) → False := monex00 (v k 648 2380) (eqAt k 108 2380)

private theorem l4175 (k : Nat) : ((v k 648 2381) = 2) → ((v k 648 2380) ≠ 1) → False := money21 (v k 648 2380) (eqAt k 108 2380)

private theorem l4178 (k : Nat) : ((v k 648 2381) = 3) → ((v k 648 2380) ≠ 1) → False := money31 (v k 648 2380) (eqAt k 108 2380)

private theorem l4185 (k : Nat) : ((v k 648 2382) = 1) → ((v k 216 794) = 1) → False := m23x12 (v k 648 2381) (v k 324 1191) (v k 216 794) (eqAt k 108 2381)

private theorem l4190 (k : Nat) : ((v k 648 2382) = 2) → ((v k 648 2381) ≠ 0) → ((v k 324 1191) ≠ 0) → ((v k 216 794) ≠ 0) → False := m23y20 (v k 648 2381) (v k 324 1191) (v k 216 794) (eqAt k 108 2381)

private theorem l4195 (k : Nat) : ((v k 648 2382) = 3) → ((v k 648 2381) ≠ 0) → ((v k 324 1191) ≠ 0) → ((v k 216 794) ≠ 0) → False := m23y30 (v k 648 2381) (v k 324 1191) (v k 216 794) (eqAt k 108 2381)

private theorem l4197 (k : Nat) : ((v k 648 2382) = 3) → ((v k 648 2381) ≠ 2) → ((v k 324 1191) ≠ 2) → ((v k 216 794) ≠ 2) → False := m23y32 (v k 648 2381) (v k 324 1191) (v k 216 794) (eqAt k 108 2381)

private theorem l4198 (k : Nat) : ((v k 648 2383) = 0) → ((v k 648 2382) = 0) → False := monex00 (v k 648 2382) (eqAt k 108 2382)

private theorem l4203 (k : Nat) : ((v k 648 2383) = 2) → ((v k 648 2382) ≠ 1) → False := money21 (v k 648 2382) (eqAt k 108 2382)

private theorem l4206 (k : Nat) : ((v k 648 2383) = 3) → ((v k 648 2382) ≠ 1) → False := money31 (v k 648 2382) (eqAt k 108 2382)

private theorem l4209 (k : Nat) : ((v k 648 2384) = 0) → ((v k 324 1192) = 0) → False := m2x01 (v k 648 2383) (v k 324 1192) (eqAt k 108 2383)

private theorem l4210 (k : Nat) : ((v k 648 2384) = 1) → ((v k 648 2383) = 1) → False := m2x10 (v k 648 2383) (v k 324 1192) (eqAt k 108 2383)

private theorem l4226 (k : Nat) : ((v k 648 2385) = 1) → ((v k 648 2384) ≠ 0) → ((v k 216 795) ≠ 0) → False := m3y10 (v k 648 2384) (v k 216 795) (eqAt k 108 2384)

private theorem l4228 (k : Nat) : ((v k 648 2385) = 2) → ((v k 216 795) = 2) → False := m3x21 (v k 648 2384) (v k 216 795) (eqAt k 108 2384)

private theorem l4233 (k : Nat) : ((v k 648 2385) = 3) → ((v k 648 2384) ≠ 0) → ((v k 216 795) ≠ 0) → False := m3y30 (v k 648 2384) (v k 216 795) (eqAt k 108 2384)

private theorem l4234 (k : Nat) : ((v k 648 2385) = 3) → ((v k 648 2384) ≠ 1) → ((v k 216 795) ≠ 1) → False := m3y31 (v k 648 2384) (v k 216 795) (eqAt k 108 2384)

private theorem l4236 (k : Nat) : ((v k 648 2386) = 0) → ((v k 648 2385) = 0) → False := m2x00 (v k 648 2385) (v k 324 1193) (eqAt k 108 2385)

private theorem l4237 (k : Nat) : ((v k 648 2386) = 0) → ((v k 324 1193) = 0) → False := m2x01 (v k 648 2385) (v k 324 1193) (eqAt k 108 2385)

private theorem l4239 (k : Nat) : ((v k 648 2386) = 1) → ((v k 324 1193) = 1) → False := m2x11 (v k 648 2385) (v k 324 1193) (eqAt k 108 2385)

private theorem l4252 (k : Nat) : ((v k 648 2387) = 1) → ((v k 648 2386) ≠ 0) → False := money10 (v k 648 2386) (eqAt k 108 2386)

private theorem l4255 (k : Nat) : ((v k 648 2387) = 2) → ((v k 648 2386) ≠ 1) → False := money21 (v k 648 2386) (eqAt k 108 2386)

private theorem l4258 (k : Nat) : ((v k 648 2387) = 3) → ((v k 648 2386) ≠ 1) → False := money31 (v k 648 2386) (eqAt k 108 2386)

private theorem l4262 (k : Nat) : ((v k 648 2388) = 0) → ((v k 216 796) = 0) → False := m23x02 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l4263 (k : Nat) : ((v k 648 2388) = 1) → ((v k 648 2387) = 1) → False := m23x10 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l4271 (k : Nat) : ((v k 648 2388) = 2) → ((v k 648 2387) ≠ 1) → ((v k 324 1194) ≠ 1) → ((v k 216 796) ≠ 1) → False := m23y21 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l4276 (k : Nat) : ((v k 648 2388) = 3) → ((v k 648 2387) ≠ 1) → ((v k 324 1194) ≠ 1) → ((v k 216 796) ≠ 1) → False := m23y31 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l4280 (k : Nat) : ((v k 648 2394) = 0) → ((v k 216 798) = 0) → False := m23x02 (v k 648 2393) (v k 324 1197) (v k 216 798) (eqAt k 108 2393)

private theorem l4298 (k : Nat) : ((v k 648 2395) = 1) → ((v k 648 2394) ≠ 0) → False := money10 (v k 648 2394) (eqAt k 108 2394)

private theorem l4300 (k : Nat) : ((v k 648 2395) = 2) → ((v k 648 2394) ≠ 0) → False := money20 (v k 648 2394) (eqAt k 108 2394)

private theorem l4303 (k : Nat) : ((v k 648 2395) = 3) → ((v k 648 2394) ≠ 0) → False := money30 (v k 648 2394) (eqAt k 108 2394)

private theorem l4305 (k : Nat) : ((v k 648 2395) = 3) → ((v k 648 2394) ≠ 2) → False := money32 (v k 648 2394) (eqAt k 108 2394)

private theorem l4306 (k : Nat) : ((v k 648 2396) = 0) → ((v k 648 2395) = 0) → False := m2x00 (v k 648 2395) (v k 324 1198) (eqAt k 108 2395)

private theorem l4323 (k : Nat) : ((v k 648 2397) = 1) → ((v k 216 799) = 1) → False := m3x11 (v k 648 2396) (v k 216 799) (eqAt k 108 2396)

private theorem l4327 (k : Nat) : ((v k 648 2397) = 2) → ((v k 648 2396) ≠ 0) → ((v k 216 799) ≠ 0) → False := m3y20 (v k 648 2396) (v k 216 799) (eqAt k 108 2396)

private theorem l4331 (k : Nat) : ((v k 648 2397) = 3) → ((v k 648 2396) ≠ 0) → ((v k 216 799) ≠ 0) → False := m3y30 (v k 648 2396) (v k 216 799) (eqAt k 108 2396)

private theorem l4335 (k : Nat) : ((v k 1296 4617) = 0) → ((v k 432 1539) = 0) → False := m3x01 (v k 1296 4616) (v k 432 1539) (eqAt k 216 4616)

private theorem l4352 (k : Nat) : ((v k 1296 4618) = 1) → ((v k 1296 4617) ≠ 0) → ((v k 648 2309) ≠ 0) → False := m2y10 (v k 1296 4617) (v k 648 2309) (eqAt k 216 4617)

private theorem l4355 (k : Nat) : ((v k 1296 4618) = 2) → ((v k 1296 4617) ≠ 0) → ((v k 648 2309) ≠ 0) → False := m2y20 (v k 1296 4617) (v k 648 2309) (eqAt k 216 4617)

private theorem l4359 (k : Nat) : ((v k 1296 4618) = 3) → ((v k 1296 4617) ≠ 0) → ((v k 648 2309) ≠ 0) → False := m2y30 (v k 1296 4617) (v k 648 2309) (eqAt k 216 4617)

private theorem l4362 (k : Nat) : ((v k 1296 4619) = 0) → ((v k 1296 4618) = 0) → False := monex00 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4367 (k : Nat) : ((v k 1296 4619) = 2) → ((v k 1296 4618) ≠ 1) → False := money21 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4369 (k : Nat) : ((v k 1296 4619) = 3) → ((v k 1296 4618) ≠ 0) → False := money30 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4371 (k : Nat) : ((v k 1296 4619) = 3) → ((v k 1296 4618) ≠ 2) → False := money32 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4373 (k : Nat) : ((v k 1296 4620) = 0) → ((v k 648 2310) = 0) → False := m23x01 (v k 1296 4619) (v k 648 2310) (v k 432 1540) (eqAt k 216 4619)

private theorem l4375 (k : Nat) : ((v k 1296 4620) = 1) → ((v k 1296 4619) = 1) → False := m23x10 (v k 1296 4619) (v k 648 2310) (v k 432 1540) (eqAt k 216 4619)

private theorem l4381 (k : Nat) : ((v k 1296 4620) = 2) → ((v k 432 1540) = 2) → False := m23x22 (v k 1296 4619) (v k 648 2310) (v k 432 1540) (eqAt k 216 4619)

private theorem l4391 (k : Nat) : ((v k 1296 4623) = 0) → ((v k 432 1541) = 0) → False := m3x01 (v k 1296 4622) (v k 432 1541) (eqAt k 216 4622)

private theorem l4408 (k : Nat) : ((v k 1296 4624) = 1) → ((v k 1296 4623) ≠ 0) → ((v k 648 2312) ≠ 0) → False := m2y10 (v k 1296 4623) (v k 648 2312) (eqAt k 216 4623)

private theorem l4411 (k : Nat) : ((v k 1296 4624) = 2) → ((v k 1296 4623) ≠ 0) → ((v k 648 2312) ≠ 0) → False := m2y20 (v k 1296 4623) (v k 648 2312) (eqAt k 216 4623)

private theorem l4415 (k : Nat) : ((v k 1296 4624) = 3) → ((v k 1296 4623) ≠ 0) → ((v k 648 2312) ≠ 0) → False := m2y30 (v k 1296 4623) (v k 648 2312) (eqAt k 216 4623)

private theorem l4418 (k : Nat) : ((v k 1296 4625) = 0) → ((v k 1296 4624) = 0) → False := monex00 (v k 1296 4624) (eqAt k 216 4624)

private theorem l4423 (k : Nat) : ((v k 1296 4625) = 2) → ((v k 1296 4624) ≠ 1) → False := money21 (v k 1296 4624) (eqAt k 216 4624)

private theorem l4425 (k : Nat) : ((v k 1296 4625) = 3) → ((v k 1296 4624) ≠ 0) → False := money30 (v k 1296 4624) (eqAt k 216 4624)

private theorem l4427 (k : Nat) : ((v k 1296 4625) = 3) → ((v k 1296 4624) ≠ 2) → False := money32 (v k 1296 4624) (eqAt k 216 4624)

private theorem l4429 (k : Nat) : ((v k 1296 4626) = 0) → ((v k 648 2313) = 0) → False := m23x01 (v k 1296 4625) (v k 648 2313) (v k 432 1542) (eqAt k 216 4625)

private theorem l4431 (k : Nat) : ((v k 1296 4626) = 1) → ((v k 1296 4625) = 1) → False := m23x10 (v k 1296 4625) (v k 648 2313) (v k 432 1542) (eqAt k 216 4625)

private theorem l4437 (k : Nat) : ((v k 1296 4626) = 2) → ((v k 432 1542) = 2) → False := m23x22 (v k 1296 4625) (v k 648 2313) (v k 432 1542) (eqAt k 216 4625)

private theorem l4447 (k : Nat) : ((v k 1296 4665) = 0) → ((v k 432 1555) = 0) → False := m3x01 (v k 1296 4664) (v k 432 1555) (eqAt k 216 4664)

private theorem l4464 (k : Nat) : ((v k 1296 4666) = 1) → ((v k 1296 4665) ≠ 0) → ((v k 648 2333) ≠ 0) → False := m2y10 (v k 1296 4665) (v k 648 2333) (eqAt k 216 4665)

private theorem l4467 (k : Nat) : ((v k 1296 4666) = 2) → ((v k 1296 4665) ≠ 0) → ((v k 648 2333) ≠ 0) → False := m2y20 (v k 1296 4665) (v k 648 2333) (eqAt k 216 4665)

private theorem l4471 (k : Nat) : ((v k 1296 4666) = 3) → ((v k 1296 4665) ≠ 0) → ((v k 648 2333) ≠ 0) → False := m2y30 (v k 1296 4665) (v k 648 2333) (eqAt k 216 4665)

private theorem l4474 (k : Nat) : ((v k 1296 4667) = 0) → ((v k 1296 4666) = 0) → False := monex00 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4479 (k : Nat) : ((v k 1296 4667) = 2) → ((v k 1296 4666) ≠ 1) → False := money21 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4481 (k : Nat) : ((v k 1296 4667) = 3) → ((v k 1296 4666) ≠ 0) → False := money30 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4483 (k : Nat) : ((v k 1296 4667) = 3) → ((v k 1296 4666) ≠ 2) → False := money32 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4485 (k : Nat) : ((v k 1296 4668) = 0) → ((v k 648 2334) = 0) → False := m23x01 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4487 (k : Nat) : ((v k 1296 4668) = 1) → ((v k 1296 4667) = 1) → False := m23x10 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4493 (k : Nat) : ((v k 1296 4668) = 2) → ((v k 432 1556) = 2) → False := m23x22 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4503 (k : Nat) : ((v k 1296 4683) = 0) → ((v k 432 1561) = 0) → False := m3x01 (v k 1296 4682) (v k 432 1561) (eqAt k 216 4682)

private theorem l4520 (k : Nat) : ((v k 1296 4684) = 1) → ((v k 1296 4683) ≠ 0) → ((v k 648 2342) ≠ 0) → False := m2y10 (v k 1296 4683) (v k 648 2342) (eqAt k 216 4683)

private theorem l4523 (k : Nat) : ((v k 1296 4684) = 2) → ((v k 1296 4683) ≠ 0) → ((v k 648 2342) ≠ 0) → False := m2y20 (v k 1296 4683) (v k 648 2342) (eqAt k 216 4683)

private theorem l4527 (k : Nat) : ((v k 1296 4684) = 3) → ((v k 1296 4683) ≠ 0) → ((v k 648 2342) ≠ 0) → False := m2y30 (v k 1296 4683) (v k 648 2342) (eqAt k 216 4683)

private theorem l4530 (k : Nat) : ((v k 1296 4685) = 0) → ((v k 1296 4684) = 0) → False := monex00 (v k 1296 4684) (eqAt k 216 4684)

private theorem l4535 (k : Nat) : ((v k 1296 4685) = 2) → ((v k 1296 4684) ≠ 1) → False := money21 (v k 1296 4684) (eqAt k 216 4684)

private theorem l4538 (k : Nat) : ((v k 1296 4685) = 3) → ((v k 1296 4684) ≠ 1) → False := money31 (v k 1296 4684) (eqAt k 216 4684)

private theorem l4541 (k : Nat) : ((v k 1296 4686) = 0) → ((v k 648 2343) = 0) → False := m23x01 (v k 1296 4685) (v k 648 2343) (v k 432 1562) (eqAt k 216 4685)

private theorem l4543 (k : Nat) : ((v k 1296 4686) = 1) → ((v k 1296 4685) = 1) → False := m23x10 (v k 1296 4685) (v k 648 2343) (v k 432 1562) (eqAt k 216 4685)

private theorem l4549 (k : Nat) : ((v k 1296 4686) = 2) → ((v k 432 1562) = 2) → False := m23x22 (v k 1296 4685) (v k 648 2343) (v k 432 1562) (eqAt k 216 4685)

private theorem l4559 (k : Nat) : ((v k 1296 4689) = 0) → ((v k 432 1563) = 0) → False := m3x01 (v k 1296 4688) (v k 432 1563) (eqAt k 216 4688)

private theorem l4576 (k : Nat) : ((v k 1296 4690) = 1) → ((v k 1296 4689) ≠ 0) → ((v k 648 2345) ≠ 0) → False := m2y10 (v k 1296 4689) (v k 648 2345) (eqAt k 216 4689)

private theorem l4579 (k : Nat) : ((v k 1296 4690) = 2) → ((v k 1296 4689) ≠ 0) → ((v k 648 2345) ≠ 0) → False := m2y20 (v k 1296 4689) (v k 648 2345) (eqAt k 216 4689)

private theorem l4583 (k : Nat) : ((v k 1296 4690) = 3) → ((v k 1296 4689) ≠ 0) → ((v k 648 2345) ≠ 0) → False := m2y30 (v k 1296 4689) (v k 648 2345) (eqAt k 216 4689)

private theorem l4586 (k : Nat) : ((v k 1296 4691) = 0) → ((v k 1296 4690) = 0) → False := monex00 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4591 (k : Nat) : ((v k 1296 4691) = 2) → ((v k 1296 4690) ≠ 1) → False := money21 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4593 (k : Nat) : ((v k 1296 4691) = 3) → ((v k 1296 4690) ≠ 0) → False := money30 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4595 (k : Nat) : ((v k 1296 4691) = 3) → ((v k 1296 4690) ≠ 2) → False := money32 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4597 (k : Nat) : ((v k 1296 4692) = 0) → ((v k 648 2346) = 0) → False := m23x01 (v k 1296 4691) (v k 648 2346) (v k 432 1564) (eqAt k 216 4691)

private theorem l4599 (k : Nat) : ((v k 1296 4692) = 1) → ((v k 1296 4691) = 1) → False := m23x10 (v k 1296 4691) (v k 648 2346) (v k 432 1564) (eqAt k 216 4691)

private theorem l4605 (k : Nat) : ((v k 1296 4692) = 2) → ((v k 432 1564) = 2) → False := m23x22 (v k 1296 4691) (v k 648 2346) (v k 432 1564) (eqAt k 216 4691)

private theorem l4615 (k : Nat) : ((v k 1296 4713) = 0) → ((v k 432 1571) = 0) → False := m3x01 (v k 1296 4712) (v k 432 1571) (eqAt k 216 4712)

private theorem l4632 (k : Nat) : ((v k 1296 4714) = 1) → ((v k 1296 4713) ≠ 0) → ((v k 648 2357) ≠ 0) → False := m2y10 (v k 1296 4713) (v k 648 2357) (eqAt k 216 4713)

private theorem l4635 (k : Nat) : ((v k 1296 4714) = 2) → ((v k 1296 4713) ≠ 0) → ((v k 648 2357) ≠ 0) → False := m2y20 (v k 1296 4713) (v k 648 2357) (eqAt k 216 4713)

private theorem l4639 (k : Nat) : ((v k 1296 4714) = 3) → ((v k 1296 4713) ≠ 0) → ((v k 648 2357) ≠ 0) → False := m2y30 (v k 1296 4713) (v k 648 2357) (eqAt k 216 4713)

private theorem l4642 (k : Nat) : ((v k 1296 4715) = 0) → ((v k 1296 4714) = 0) → False := monex00 (v k 1296 4714) (eqAt k 216 4714)

private theorem l4647 (k : Nat) : ((v k 1296 4715) = 2) → ((v k 1296 4714) ≠ 1) → False := money21 (v k 1296 4714) (eqAt k 216 4714)

private theorem l4649 (k : Nat) : ((v k 1296 4715) = 3) → ((v k 1296 4714) ≠ 0) → False := money30 (v k 1296 4714) (eqAt k 216 4714)

private theorem l4651 (k : Nat) : ((v k 1296 4715) = 3) → ((v k 1296 4714) ≠ 2) → False := money32 (v k 1296 4714) (eqAt k 216 4714)

private theorem l4653 (k : Nat) : ((v k 1296 4716) = 0) → ((v k 648 2358) = 0) → False := m23x01 (v k 1296 4715) (v k 648 2358) (v k 432 1572) (eqAt k 216 4715)

private theorem l4655 (k : Nat) : ((v k 1296 4716) = 1) → ((v k 1296 4715) = 1) → False := m23x10 (v k 1296 4715) (v k 648 2358) (v k 432 1572) (eqAt k 216 4715)

private theorem l4661 (k : Nat) : ((v k 1296 4716) = 2) → ((v k 432 1572) = 2) → False := m23x22 (v k 1296 4715) (v k 648 2358) (v k 432 1572) (eqAt k 216 4715)

private theorem l4671 (k : Nat) : ((v k 1296 4755) = 0) → ((v k 432 1585) = 0) → False := m3x01 (v k 1296 4754) (v k 432 1585) (eqAt k 216 4754)

private theorem l4688 (k : Nat) : ((v k 1296 4756) = 1) → ((v k 1296 4755) ≠ 0) → ((v k 648 2378) ≠ 0) → False := m2y10 (v k 1296 4755) (v k 648 2378) (eqAt k 216 4755)

private theorem l4691 (k : Nat) : ((v k 1296 4756) = 2) → ((v k 1296 4755) ≠ 0) → ((v k 648 2378) ≠ 0) → False := m2y20 (v k 1296 4755) (v k 648 2378) (eqAt k 216 4755)

private theorem l4695 (k : Nat) : ((v k 1296 4756) = 3) → ((v k 1296 4755) ≠ 0) → ((v k 648 2378) ≠ 0) → False := m2y30 (v k 1296 4755) (v k 648 2378) (eqAt k 216 4755)

private theorem l4698 (k : Nat) : ((v k 1296 4757) = 0) → ((v k 1296 4756) = 0) → False := monex00 (v k 1296 4756) (eqAt k 216 4756)

private theorem l4703 (k : Nat) : ((v k 1296 4757) = 2) → ((v k 1296 4756) ≠ 1) → False := money21 (v k 1296 4756) (eqAt k 216 4756)

private theorem l4705 (k : Nat) : ((v k 1296 4757) = 3) → ((v k 1296 4756) ≠ 0) → False := money30 (v k 1296 4756) (eqAt k 216 4756)

private theorem l4707 (k : Nat) : ((v k 1296 4757) = 3) → ((v k 1296 4756) ≠ 2) → False := money32 (v k 1296 4756) (eqAt k 216 4756)

private theorem l4709 (k : Nat) : ((v k 1296 4758) = 0) → ((v k 648 2379) = 0) → False := m23x01 (v k 1296 4757) (v k 648 2379) (v k 432 1586) (eqAt k 216 4757)

private theorem l4711 (k : Nat) : ((v k 1296 4758) = 1) → ((v k 1296 4757) = 1) → False := m23x10 (v k 1296 4757) (v k 648 2379) (v k 432 1586) (eqAt k 216 4757)

private theorem l4717 (k : Nat) : ((v k 1296 4758) = 2) → ((v k 432 1586) = 2) → False := m23x22 (v k 1296 4757) (v k 648 2379) (v k 432 1586) (eqAt k 216 4757)

private theorem l4727 (k : Nat) : ((v k 1296 4761) = 0) → ((v k 432 1587) = 0) → False := m3x01 (v k 1296 4760) (v k 432 1587) (eqAt k 216 4760)

private theorem l4743 (k : Nat) : ((v k 1296 4762) = 1) → ((v k 648 2381) = 1) → False := m2x11 (v k 1296 4761) (v k 648 2381) (eqAt k 216 4761)

private theorem l4747 (k : Nat) : ((v k 1296 4762) = 2) → ((v k 1296 4761) ≠ 0) → ((v k 648 2381) ≠ 0) → False := m2y20 (v k 1296 4761) (v k 648 2381) (eqAt k 216 4761)

private theorem l4751 (k : Nat) : ((v k 1296 4762) = 3) → ((v k 1296 4761) ≠ 0) → ((v k 648 2381) ≠ 0) → False := m2y30 (v k 1296 4761) (v k 648 2381) (eqAt k 216 4761)

private theorem l4754 (k : Nat) : ((v k 1296 4763) = 0) → ((v k 1296 4762) = 0) → False := monex00 (v k 1296 4762) (eqAt k 216 4762)

private theorem l4759 (k : Nat) : ((v k 1296 4763) = 2) → ((v k 1296 4762) ≠ 1) → False := money21 (v k 1296 4762) (eqAt k 216 4762)

private theorem l4761 (k : Nat) : ((v k 1296 4763) = 3) → ((v k 1296 4762) ≠ 0) → False := money30 (v k 1296 4762) (eqAt k 216 4762)

private theorem l4763 (k : Nat) : ((v k 1296 4763) = 3) → ((v k 1296 4762) ≠ 2) → False := money32 (v k 1296 4762) (eqAt k 216 4762)

private theorem l4765 (k : Nat) : ((v k 1296 4764) = 0) → ((v k 648 2382) = 0) → False := m23x01 (v k 1296 4763) (v k 648 2382) (v k 432 1588) (eqAt k 216 4763)

private theorem l4767 (k : Nat) : ((v k 1296 4764) = 1) → ((v k 1296 4763) = 1) → False := m23x10 (v k 1296 4763) (v k 648 2382) (v k 432 1588) (eqAt k 216 4763)

private theorem l4773 (k : Nat) : ((v k 1296 4764) = 2) → ((v k 432 1588) = 2) → False := m23x22 (v k 1296 4763) (v k 648 2382) (v k 432 1588) (eqAt k 216 4763)

private theorem l4784 (k : Nat) : ((v k 1296 4770) = 0) → ((v k 432 1590) = 0) → False := m23x02 (v k 1296 4769) (v k 648 2385) (v k 432 1590) (eqAt k 216 4769)

private theorem l4802 (k : Nat) : ((v k 1296 4771) = 1) → ((v k 1296 4770) ≠ 0) → False := money10 (v k 1296 4770) (eqAt k 216 4770)

private theorem l4804 (k : Nat) : ((v k 1296 4771) = 2) → ((v k 1296 4770) ≠ 0) → False := money20 (v k 1296 4770) (eqAt k 216 4770)

private theorem l4807 (k : Nat) : ((v k 1296 4771) = 3) → ((v k 1296 4770) ≠ 0) → False := money30 (v k 1296 4770) (eqAt k 216 4770)

private theorem l4810 (k : Nat) : ((v k 1296 4772) = 0) → ((v k 1296 4771) = 0) → False := m2x00 (v k 1296 4771) (v k 648 2386) (eqAt k 216 4771)

private theorem l4827 (k : Nat) : ((v k 1296 4773) = 1) → ((v k 432 1591) = 1) → False := m3x11 (v k 1296 4772) (v k 432 1591) (eqAt k 216 4772)

private theorem l4831 (k : Nat) : ((v k 1296 4773) = 2) → ((v k 1296 4772) ≠ 0) → ((v k 432 1591) ≠ 0) → False := m3y20 (v k 1296 4772) (v k 432 1591) (eqAt k 216 4772)

private theorem l4835 (k : Nat) : ((v k 1296 4773) = 3) → ((v k 1296 4772) ≠ 0) → ((v k 432 1591) ≠ 0) → False := m3y30 (v k 1296 4772) (v k 432 1591) (eqAt k 216 4772)

private theorem l4838 (k : Nat) : ((v k 1296 4774) = 0) → ((v k 1296 4773) = 0) → False := m2x00 (v k 1296 4773) (v k 648 2387) (eqAt k 216 4773)

private theorem l4839 (k : Nat) : ((v k 1296 4774) = 0) → ((v k 648 2387) = 0) → False := m2x01 (v k 1296 4773) (v k 648 2387) (eqAt k 216 4773)

private theorem l4854 (k : Nat) : ((v k 1296 4775) = 1) → ((v k 1296 4774) ≠ 0) → False := money10 (v k 1296 4774) (eqAt k 216 4774)

private theorem l4856 (k : Nat) : ((v k 1296 4775) = 2) → ((v k 1296 4774) ≠ 0) → False := money20 (v k 1296 4774) (eqAt k 216 4774)

private theorem l4859 (k : Nat) : ((v k 1296 4775) = 3) → ((v k 1296 4774) ≠ 0) → False := money30 (v k 1296 4774) (eqAt k 216 4774)

private theorem l4861 (k : Nat) : ((v k 1296 4775) = 3) → ((v k 1296 4774) ≠ 2) → False := money32 (v k 1296 4774) (eqAt k 216 4774)

private theorem l4862 (k : Nat) : ((v k 1296 4776) = 0) → ((v k 1296 4775) = 0) → False := m23x00 (v k 1296 4775) (v k 648 2388) (v k 432 1592) (eqAt k 216 4775)

private theorem l4866 (k : Nat) : ((v k 1296 4776) = 1) → ((v k 648 2388) = 1) → False := m23x11 (v k 1296 4775) (v k 648 2388) (v k 432 1592) (eqAt k 216 4775)

private theorem l4871 (k : Nat) : ((v k 1296 4776) = 2) → ((v k 432 1592) = 2) → False := m23x22 (v k 1296 4775) (v k 648 2388) (v k 432 1592) (eqAt k 216 4775)

private theorem l4881 (k : Nat) : ((v k 1296 4791) = 0) → ((v k 432 1597) = 0) → False := m3x01 (v k 1296 4790) (v k 432 1597) (eqAt k 216 4790)

private theorem l4898 (k : Nat) : ((v k 1296 4792) = 1) → ((v k 1296 4791) ≠ 0) → ((v k 648 2396) ≠ 0) → False := m2y10 (v k 1296 4791) (v k 648 2396) (eqAt k 216 4791)

private theorem l4901 (k : Nat) : ((v k 1296 4792) = 2) → ((v k 1296 4791) ≠ 0) → ((v k 648 2396) ≠ 0) → False := m2y20 (v k 1296 4791) (v k 648 2396) (eqAt k 216 4791)

private theorem l4905 (k : Nat) : ((v k 1296 4792) = 3) → ((v k 1296 4791) ≠ 0) → ((v k 648 2396) ≠ 0) → False := m2y30 (v k 1296 4791) (v k 648 2396) (eqAt k 216 4791)

private theorem l4908 (k : Nat) : ((v k 1296 4793) = 0) → ((v k 1296 4792) = 0) → False := monex00 (v k 1296 4792) (eqAt k 216 4792)

private theorem l4913 (k : Nat) : ((v k 1296 4793) = 2) → ((v k 1296 4792) ≠ 1) → False := money21 (v k 1296 4792) (eqAt k 216 4792)

private theorem l4915 (k : Nat) : ((v k 1296 4793) = 3) → ((v k 1296 4792) ≠ 0) → False := money30 (v k 1296 4792) (eqAt k 216 4792)

private theorem l4917 (k : Nat) : ((v k 1296 4793) = 3) → ((v k 1296 4792) ≠ 2) → False := money32 (v k 1296 4792) (eqAt k 216 4792)

private theorem l4919 (k : Nat) : ((v k 1296 4794) = 0) → ((v k 648 2397) = 0) → False := m23x01 (v k 1296 4793) (v k 648 2397) (v k 432 1598) (eqAt k 216 4793)

private theorem l4921 (k : Nat) : ((v k 1296 4794) = 1) → ((v k 1296 4793) = 1) → False := m23x10 (v k 1296 4793) (v k 648 2397) (v k 432 1598) (eqAt k 216 4793)

private theorem l4927 (k : Nat) : ((v k 1296 4794) = 2) → ((v k 432 1598) = 2) → False := m23x22 (v k 1296 4793) (v k 648 2397) (v k 432 1598) (eqAt k 216 4793)

private theorem l4936 (k : Nat) (h : Excluded k) : ((v k 1296 4620) = 3) → False := h.1

private theorem l4937 (k : Nat) (h : Excluded k) : ((v k 1296 4626) = 3) → False := h.2.1

private theorem l4938 (k : Nat) (h : Excluded k) : ((v k 1296 4668) = 3) → False := h.2.2.1

private theorem l4939 (k : Nat) (h : Excluded k) : ((v k 1296 4686) = 3) → False := h.2.2.2.1

private theorem l4940 (k : Nat) (h : Excluded k) : ((v k 1296 4692) = 3) → False := h.2.2.2.2.1

private theorem l4941 (k : Nat) (h : Excluded k) : ((v k 1296 4716) = 3) → False := h.2.2.2.2.2.1

private theorem l4942 (k : Nat) (h : Excluded k) : ((v k 1296 4758) = 3) → False := h.2.2.2.2.2.2.1

private theorem l4943 (k : Nat) (h : Excluded k) : ((v k 1296 4764) = 3) → False := h.2.2.2.2.2.2.2.1

private theorem l4944 (k : Nat) (h : Excluded k) : ((v k 1296 4776) = 3) → False := h.2.2.2.2.2.2.2.2.1

private theorem l4945 (k : Nat) (h : Excluded k) : ((v k 1296 4794) = 3) → False := h.2.2.2.2.2.2.2.2.2

private theorem l4946 (k : Nat) : ((v k 1296 4793) = 3) → False := by
    intro a0
    have s4915 : (v k 1296 4792) = 0 := Classical.byContradiction (fun hw => l4915 k a0 hw)
    have s4917 : (v k 1296 4792) = 2 := Classical.byContradiction (fun hw => l4917 k a0 hw)
    exact l1991 k s4915 s4917

private theorem l4949 (k : Nat) : ((v k 1296 4775) = 3) → False := by
    intro a0
    have s4859 : (v k 1296 4774) = 0 := Classical.byContradiction (fun hw => l4859 k a0 hw)
    have s4861 : (v k 1296 4774) = 2 := Classical.byContradiction (fun hw => l4861 k a0 hw)
    exact l1956 k s4859 s4861

private theorem l4951 (k : Nat) : ((v k 432 1590) ≠ 0) → ((v k 432 1591) ≠ 1) → ((v k 432 1591) ≠ 0) → False := by
    intro a0 a1 a2
    have s3762 : (v k 432 1591) ≠ 2 := (fun hw => l3762 k hw a0)
    have s3765 : (v k 432 1591) ≠ 3 := (fun hw => l3765 k hw a0)
    exact l1296 k a2 a1 s3762 s3765

private theorem l4952 (k : Nat) : ((v k 432 1591) ≠ 1) → ((v k 432 1591) ≠ 0) → False := by
    intro a0 a1
    have s4951 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l4951 k hw a0 a1)
    have s1290 : (v k 432 1590) ≠ 1 := (fun hw => l1290 k s4951 hw)
    have s3763 : (v k 432 1591) ≠ 2 := (fun hw => l3763 k hw s1290)
    have s3766 : (v k 432 1591) ≠ 3 := (fun hw => l3766 k hw s1290)
    exact l1296 k a1 a0 s3763 s3766

private theorem l4954 (k : Nat) : ((v k 1296 4763) = 3) → False := by
    intro a0
    have s4761 : (v k 1296 4762) = 0 := Classical.byContradiction (fun hw => l4761 k a0 hw)
    have s4763 : (v k 1296 4762) = 2 := Classical.byContradiction (fun hw => l4763 k a0 hw)
    exact l1900 k s4761 s4763

private theorem l4957 (k : Nat) : ((v k 1296 4757) = 3) → False := by
    intro a0
    have s4705 : (v k 1296 4756) = 0 := Classical.byContradiction (fun hw => l4705 k a0 hw)
    have s4707 : (v k 1296 4756) = 2 := Classical.byContradiction (fun hw => l4707 k a0 hw)
    exact l1865 k s4705 s4707

private theorem l4960 (k : Nat) : ((v k 648 2379) ≠ 0) → ((v k 324 1190) ≠ 0) → ((v k 648 2380) ≠ 0) → False := by
    intro a0 a1 a2
    have s4160 : (v k 648 2380) ≠ 1 := (fun hw => l4160 k hw a0 a1)
    have s4163 : (v k 648 2380) ≠ 2 := (fun hw => l4163 k hw a0 a1)
    have s4167 : (v k 648 2380) ≠ 3 := (fun hw => l4167 k hw a0 a1)
    exact l1541 k a2 s4160 s4163 s4167

private theorem l4962 (k : Nat) : ((v k 1296 4715) = 3) → False := by
    intro a0
    have s4649 : (v k 1296 4714) = 0 := Classical.byContradiction (fun hw => l4649 k a0 hw)
    have s4651 : (v k 1296 4714) = 2 := Classical.byContradiction (fun hw => l4651 k a0 hw)
    exact l1830 k s4649 s4651

private theorem l4964 (k : Nat) : ((v k 1296 4691) = 3) → False := by
    intro a0
    have s4593 : (v k 1296 4690) = 0 := Classical.byContradiction (fun hw => l4593 k a0 hw)
    have s4595 : (v k 1296 4690) = 2 := Classical.byContradiction (fun hw => l4595 k a0 hw)
    exact l1795 k s4593 s4595

private theorem l4967 (k : Nat) (h : Excluded k) : ((v k 648 2343) = 0) → ((v k 1296 4686) ≠ 2) → ((v k 1296 4683) ≠ 0) → False := by
    intro a0 a1 a2
    have s4939 : (v k 1296 4686) ≠ 3 := (fun hw => l4939 k h hw)
    have s3988 : (v k 648 2342) ≠ 0 := (fun hw => l3988 k a0 hw)
    have s4541 : (v k 1296 4686) ≠ 0 := (fun hw => l4541 k hw a0)
    have s4520 : (v k 1296 4684) ≠ 1 := (fun hw => l4520 k hw a2 s3988)
    have s4523 : (v k 1296 4684) ≠ 2 := (fun hw => l4523 k hw a2 s3988)
    have s4527 : (v k 1296 4684) ≠ 3 := (fun hw => l4527 k hw a2 s3988)
    have s1772 : (v k 1296 4686) = 1 := Classical.byContradiction (fun hw => l1772 k s4541 hw a1 s4939)
    have s1758 : (v k 1296 4684) = 0 := Classical.byContradiction (fun hw => l1758 k hw s4520 s4523 s4527)
    have s4535 : (v k 1296 4685) ≠ 2 := (fun hw => l4535 k hw s4520)
    have s4538 : (v k 1296 4685) ≠ 3 := (fun hw => l4538 k hw s4520)
    have s4543 : (v k 1296 4685) ≠ 1 := (fun hw => l4543 k s1772 hw)
    have s4530 : (v k 1296 4685) ≠ 0 := (fun hw => l4530 k hw s1758)
    exact l1765 k s4530 s4543 s4535 s4538

private theorem l4969 (k : Nat) : ((v k 1296 4667) = 3) → False := by
    intro a0
    have s4481 : (v k 1296 4666) = 0 := Classical.byContradiction (fun hw => l4481 k a0 hw)
    have s4483 : (v k 1296 4666) = 2 := Classical.byContradiction (fun hw => l4483 k a0 hw)
    exact l1725 k s4481 s4483

private theorem l4972 (k : Nat) : ((v k 1296 4625) = 3) → False := by
    intro a0
    have s4425 : (v k 1296 4624) = 0 := Classical.byContradiction (fun hw => l4425 k a0 hw)
    have s4427 : (v k 1296 4624) = 2 := Classical.byContradiction (fun hw => l4427 k a0 hw)
    exact l1690 k s4425 s4427

private theorem l4974 (k : Nat) : ((v k 432 1541) = 2) → False := by
    intro a0
    have s3496 : (v k 432 1540) = 0 := Classical.byContradiction (fun hw => l3496 k a0 hw)
    have s3497 : (v k 432 1540) = 1 := Classical.byContradiction (fun hw => l3497 k a0 hw)
    exact l1122 k s3496 s3497

private theorem l4975 (k : Nat) : ((v k 432 1541) = 3) → False := by
    intro a0
    have s3499 : (v k 432 1540) = 0 := Classical.byContradiction (fun hw => l3499 k a0 hw)
    have s3501 : (v k 432 1540) = 2 := Classical.byContradiction (fun hw => l3501 k a0 hw)
    exact l1123 k s3499 s3501

private theorem l4978 (k : Nat) : ((v k 1296 4619) = 3) → False := by
    intro a0
    have s4369 : (v k 1296 4618) = 0 := Classical.byContradiction (fun hw => l4369 k a0 hw)
    have s4371 : (v k 1296 4618) = 2 := Classical.byContradiction (fun hw => l4371 k a0 hw)
    exact l1655 k s4369 s4371

private theorem l4981 (k : Nat) : ((v k 648 2310) ≠ 0) → ((v k 648 2311) ≠ 3) → ((v k 648 2311) ≠ 0) → False := by
    intro a0 a1 a2
    have s3882 : (v k 648 2311) ≠ 1 := (fun hw => l3882 k hw a0)
    have s3884 : (v k 648 2311) ≠ 2 := (fun hw => l3884 k hw a0)
    exact l1373 k a2 s3882 s3884 a1

private theorem l4983 (k : Nat) : ((v k 648 2395) = 3) → False := by
    intro a0
    have s4303 : (v k 648 2394) = 0 := Classical.byContradiction (fun hw => l4303 k a0 hw)
    have s4305 : (v k 648 2394) = 2 := Classical.byContradiction (fun hw => l4305 k a0 hw)
    exact l1613 k s4303 s4305

private theorem l4985 (k : Nat) : ((v k 648 2377) = 3) → False := by
    intro a0
    have s4125 : (v k 648 2376) = 0 := Classical.byContradiction (fun hw => l4125 k a0 hw)
    have s4127 : (v k 648 2376) = 2 := Classical.byContradiction (fun hw => l4127 k a0 hw)
    exact l1515 k s4125 s4127

private theorem l4986 (k : Nat) : ((v k 108 396) ≠ 0) → ((v k 108 397) ≠ 0) → False := by
    intro a0 a1
    have s2498 : (v k 108 397) ≠ 1 := (fun hw => l2498 k hw a0)
    have s2500 : (v k 108 397) ≠ 2 := (fun hw => l2500 k hw a0)
    have s2503 : (v k 108 397) ≠ 3 := (fun hw => l2503 k hw a0)
    exact l435 k a1 s2498 s2500 s2503

private theorem l4987 (k : Nat) : ((v k 108 398) = 0) → False := by
    intro a0
    have s2506 : (v k 108 397) ≠ 0 := (fun hw => l2506 k a0 hw)
    have s2507 : (v k 54 199) ≠ 0 := (fun hw => l2507 k a0 hw)
    have s4986 : (v k 108 396) = 0 := Classical.byContradiction (fun hw => l4986 k hw s2506)
    have s2479 : (v k 54 198) ≠ 0 := (fun hw => l2479 k s4986 hw)
    have s2160 : (v k 54 199) ≠ 1 := (fun hw => l2160 k hw s2479)
    have s2162 : (v k 54 199) ≠ 2 := (fun hw => l2162 k hw s2479)
    have s2165 : (v k 54 199) ≠ 3 := (fun hw => l2165 k hw s2479)
    exact l197 k s2507 s2160 s2162 s2165

private theorem l4988 (k : Nat) : ((v k 216 797) ≠ 0) → ((v k 108 397) ≠ 0) → ((v k 216 798) ≠ 0) → False := by
    intro a0 a1 a2
    have s4986 : (v k 108 396) = 0 := Classical.byContradiction (fun hw => l4986 k hw a1)
    have s2480 : (v k 36 132) ≠ 0 := (fun hw => l2480 k s4986 hw)
    have s2098 : (v k 36 133) ≠ 1 := (fun hw => l2098 k hw s2480)
    have s429 : (v k 108 396) ≠ 1 := (fun hw => l429 k s4986 hw)
    have s2504 : (v k 108 397) ≠ 3 := (fun hw => l2504 k hw s429)
    have s2501 : (v k 108 397) ≠ 2 := (fun hw => l2501 k hw s429)
    have s435 : (v k 108 397) = 1 := Classical.byContradiction (fun hw => l435 k a1 hw s2501 s2504)
    have s2508 : (v k 108 398) ≠ 1 := (fun hw => l2508 k hw s435)
    have s2532 : (v k 108 399) ≠ 3 := (fun hw => l2532 k hw s2508 s2098)
    have s2103 : (v k 36 133) ≠ 3 := (fun hw => l2103 k hw s2480)
    have s2100 : (v k 36 133) ≠ 2 := (fun hw => l2100 k hw s2480)
    have s99 : (v k 36 133) = 0 := Classical.byContradiction (fun hw => l99 k hw s2098 s2100 s2103)
    have s2521 : (v k 108 399) ≠ 0 := (fun hw => l2521 k hw s99)
    have s2528 : (v k 108 399) ≠ 2 := (fun hw => l2528 k hw s2508 s2098)
    have s449 : (v k 108 399) = 1 := Classical.byContradiction (fun hw => l449 k s2521 hw s2528 s2532)
    have s3080 : (v k 216 798) ≠ 1 := (fun hw => l3080 k hw s449)
    have s2273 : (v k 72 266) ≠ 0 := (fun hw => l2273 k hw s99)
    have s3086 : (v k 216 798) ≠ 2 := (fun hw => l3086 k hw a0 s2521 s2273)
    have s3091 : (v k 216 798) ≠ 3 := (fun hw => l3091 k hw a0 s2521 s2273)
    exact l862 k a2 s3080 s3086 s3091

private theorem l4989 (k : Nat) : ((v k 108 397) ≠ 0) → ((v k 216 796) ≠ 1) → ((v k 216 798) ≠ 0) → False := by
    intro a0 a1 a2
    have s4987 : (v k 108 398) ≠ 0 := (fun hw => l4987 k hw)
    have s4986 : (v k 108 396) = 0 := Classical.byContradiction (fun hw => l4986 k hw a0)
    have s429 : (v k 108 396) ≠ 1 := (fun hw => l429 k s4986 hw)
    have s2479 : (v k 54 198) ≠ 0 := (fun hw => l2479 k s4986 hw)
    have s2501 : (v k 108 397) ≠ 2 := (fun hw => l2501 k hw s429)
    have s2504 : (v k 108 397) ≠ 3 := (fun hw => l2504 k hw s429)
    have s2162 : (v k 54 199) ≠ 2 := (fun hw => l2162 k hw s2479)
    have s2519 : (v k 108 398) ≠ 3 := (fun hw => l2519 k hw s2501 s2162)
    have s435 : (v k 108 397) = 1 := Classical.byContradiction (fun hw => l435 k a0 hw s2501 s2504)
    have s2508 : (v k 108 398) ≠ 1 := (fun hw => l2508 k hw s435)
    have s442 : (v k 108 398) = 2 := Classical.byContradiction (fun hw => l442 k s4987 s2508 hw s2519)
    have s3058 : (v k 216 796) ≠ 2 := (fun hw => l3058 k hw s442)
    have s4988 : (v k 216 797) = 0 := Classical.byContradiction (fun hw => l4988 k hw a0 a2)
    have s3066 : (v k 216 796) ≠ 0 := (fun hw => l3066 k s4988 hw)
    have s848 : (v k 216 796) = 3 := Classical.byContradiction (fun hw => l848 k s3066 a1 s3058 hw)
    have s3063 : (v k 216 795) = 0 := Classical.byContradiction (fun hw => l3063 k s848 hw s4987)
    have s3064 : (v k 216 795) = 1 := Classical.byContradiction (fun hw => l3064 k s848 hw s2508)
    exact l842 k s3063 s3064

private theorem l4990 (k : Nat) : ((v k 216 796) = 3) → False := by
    intro a0
    have s4987 : (v k 108 398) ≠ 0 := (fun hw => l4987 k hw)
    have s3063 : (v k 216 795) = 0 := Classical.byContradiction (fun hw => l3063 k a0 hw s4987)
    have s842 : (v k 216 795) ≠ 1 := (fun hw => l842 k s3063 hw)
    have s843 : (v k 216 795) ≠ 2 := (fun hw => l843 k s3063 hw)
    have s3064 : (v k 108 398) = 1 := Classical.byContradiction (fun hw => l3064 k a0 s842 hw)
    have s3065 : (v k 108 398) = 2 := Classical.byContradiction (fun hw => l3065 k a0 s843 hw)
    exact l446 k s3064 s3065

private theorem l4991 (k : Nat) : ((v k 432 1596) ≠ 1) → ((v k 432 1597) ≠ 0) → ((v k 432 1597) ≠ 1) → False := by
    intro a0 a1 a2
    have s3805 : (v k 432 1597) ≠ 2 := (fun hw => l3805 k hw a0)
    have s3808 : (v k 432 1597) ≠ 3 := (fun hw => l3808 k hw a0)
    exact l1324 k a1 a2 s3805 s3808

private theorem l4992 (k : Nat) : ((v k 432 1597) ≠ 0) → ((v k 432 1597) ≠ 1) → False := by
    intro a0 a1
    have s4991 : (v k 432 1596) = 1 := Classical.byContradiction (fun hw => l4991 k hw a0 a1)
    have s1318 : (v k 432 1596) ≠ 0 := (fun hw => l1318 k hw s4991)
    have s3804 : (v k 432 1597) ≠ 2 := (fun hw => l3804 k hw s1318)
    have s3807 : (v k 432 1597) ≠ 3 := (fun hw => l3807 k hw s1318)
    exact l1324 k a0 a1 s3804 s3807

private theorem l4994 (k : Nat) : ((v k 216 792) ≠ 0) → ((v k 216 793) ≠ 1) → ((v k 216 793) ≠ 0) → False := by
    intro a0 a1 a2
    have s3018 : (v k 216 793) ≠ 2 := (fun hw => l3018 k hw a0)
    have s3021 : (v k 216 793) ≠ 3 := (fun hw => l3021 k hw a0)
    exact l827 k a2 a1 s3018 s3021

private theorem l4995 (k : Nat) : ((v k 216 793) ≠ 1) → ((v k 216 793) ≠ 0) → False := by
    intro a0 a1
    have s4994 : (v k 216 792) = 0 := Classical.byContradiction (fun hw => l4994 k hw a0 a1)
    have s821 : (v k 216 792) ≠ 1 := (fun hw => l821 k s4994 hw)
    have s3019 : (v k 216 793) ≠ 2 := (fun hw => l3019 k hw s821)
    have s3022 : (v k 216 793) ≠ 3 := (fun hw => l3022 k hw s821)
    exact l827 k a1 a0 s3019 s3022

private theorem l4996 (k : Nat) (h : Excluded k) : ((v k 648 2379) = 0) → ((v k 648 2378) ≠ 0) → False := by
    intro a0 a1
    have s4942 : (v k 1296 4758) ≠ 3 := (fun hw => l4942 k h hw)
    have s4957 : (v k 1296 4757) ≠ 3 := (fun hw => l4957 k hw)
    have s4143 : (v k 216 793) ≠ 0 := (fun hw => l4143 k a0 hw)
    have s4709 : (v k 1296 4758) ≠ 0 := (fun hw => l4709 k hw a0)
    have s4995 : (v k 216 793) = 1 := Classical.byContradiction (fun hw => l4995 k hw s4143)
    have s831 : (v k 216 793) ≠ 2 := (fun hw => l831 k s4995 hw)
    have s3016 : (v k 216 792) = 0 := Classical.byContradiction (fun hw => l3016 k s4995 hw)
    have s3705 : (v k 432 1586) ≠ 1 := (fun hw => l3705 k hw s4995)
    have s3675 : (v k 432 1584) ≠ 0 := (fun hw => l3675 k hw s3016)
    have s3694 : (v k 432 1585) ≠ 1 := (fun hw => l3694 k hw s3675)
    have s3696 : (v k 432 1585) ≠ 2 := (fun hw => l3696 k hw s3675)
    have s3699 : (v k 432 1585) ≠ 3 := (fun hw => l3699 k hw s3675)
    have s1254 : (v k 432 1585) = 0 := Classical.byContradiction (fun hw => l1254 k hw s3694 s3696 s3699)
    have s3715 : (v k 432 1586) ≠ 3 := (fun hw => l3715 k hw s3696 s831)
    have s3702 : (v k 432 1586) ≠ 0 := (fun hw => l3702 k hw s1254)
    have s1261 : (v k 432 1586) = 2 := Classical.byContradiction (fun hw => l1261 k s3702 s3705 hw s3715)
    have s4671 : (v k 1296 4755) ≠ 0 := (fun hw => l4671 k hw s1254)
    have s4717 : (v k 1296 4758) ≠ 2 := (fun hw => l4717 k hw s1261)
    have s4688 : (v k 1296 4756) ≠ 1 := (fun hw => l4688 k hw s4671 a1)
    have s4695 : (v k 1296 4756) ≠ 3 := (fun hw => l4695 k hw s4671 a1)
    have s1877 : (v k 1296 4758) = 1 := Classical.byContradiction (fun hw => l1877 k s4709 hw s4717 s4942)
    have s4703 : (v k 1296 4757) ≠ 2 := (fun hw => l4703 k hw s4688)
    have s4711 : (v k 1296 4757) ≠ 1 := (fun hw => l4711 k s1877 hw)
    have s1870 : (v k 1296 4757) = 0 := Classical.byContradiction (fun hw => l1870 k hw s4711 s4703 s4957)
    have s4691 : (v k 1296 4756) ≠ 2 := (fun hw => l4691 k hw s4671 a1)
    have s1863 : (v k 1296 4756) = 0 := Classical.byContradiction (fun hw => l1863 k hw s4688 s4691 s4695)
    exact l4698 k s1870 s1863

private theorem l4997 (k : Nat) (h : Excluded k) : ((v k 216 793) ≠ 0) → ((v k 648 2378) ≠ 0) → False := by
    intro a0 a1
    have s4996 : (v k 648 2379) ≠ 0 := (fun hw => l4996 k h hw a1)
    have s4146 : (v k 648 2379) ≠ 1 := (fun hw => l4146 k hw a1 a0)
    have s4149 : (v k 648 2379) ≠ 2 := (fun hw => l4149 k hw a1 a0)
    have s4153 : (v k 648 2379) ≠ 3 := (fun hw => l4153 k hw a1 a0)
    exact l1534 k s4996 s4146 s4149 s4153

private theorem l5001 (k : Nat) : ((v k 216 785) = 2) → False := by
    intro a0
    have s2990 : (v k 216 784) = 0 := Classical.byContradiction (fun hw => l2990 k a0 hw)
    have s2991 : (v k 216 784) = 1 := Classical.byContradiction (fun hw => l2991 k a0 hw)
    exact l800 k s2990 s2991

private theorem l5003 (k : Nat) : ((v k 432 1570) ≠ 0) → ((v k 432 1571) ≠ 1) → ((v k 432 1571) ≠ 0) → False := by
    intro a0 a1 a2
    have s3650 : (v k 432 1571) ≠ 2 := (fun hw => l3650 k hw a0)
    have s3653 : (v k 432 1571) ≠ 3 := (fun hw => l3653 k hw a0)
    exact l1226 k a2 a1 s3650 s3653

private theorem l5004 (k : Nat) : ((v k 432 1571) ≠ 1) → ((v k 432 1571) ≠ 0) → False := by
    intro a0 a1
    have s5003 : (v k 432 1570) = 0 := Classical.byContradiction (fun hw => l5003 k hw a0 a1)
    have s1220 : (v k 432 1570) ≠ 1 := (fun hw => l1220 k s5003 hw)
    have s3651 : (v k 432 1571) ≠ 2 := (fun hw => l3651 k hw s1220)
    have s3654 : (v k 432 1571) ≠ 3 := (fun hw => l3654 k hw s1220)
    exact l1226 k a1 a0 s3651 s3654

private theorem l5007 (k : Nat) : ((v k 216 785) = 3) → False := by
    intro a0
    have s2993 : (v k 216 784) = 0 := Classical.byContradiction (fun hw => l2993 k a0 hw)
    have s2995 : (v k 216 784) = 2 := Classical.byContradiction (fun hw => l2995 k a0 hw)
    exact l801 k s2993 s2995

private theorem l5008 (k : Nat) : ((v k 648 2309) = 2) → False := by
    intro a0
    have s3856 : (v k 648 2308) = 0 := Classical.byContradiction (fun hw => l3856 k a0 hw)
    have s3857 : (v k 648 2308) = 1 := Classical.byContradiction (fun hw => l3857 k a0 hw)
    exact l1353 k s3856 s3857

private theorem l5009 (k : Nat) : ((v k 648 2309) = 3) → False := by
    intro a0
    have s3859 : (v k 648 2308) = 0 := Classical.byContradiction (fun hw => l3859 k a0 hw)
    have s3861 : (v k 648 2308) = 2 := Classical.byContradiction (fun hw => l3861 k a0 hw)
    exact l1354 k s3859 s3861

private theorem l5011 (k : Nat) : ((v k 216 769) = 2) → False := by
    intro a0
    have s2830 : (v k 216 768) = 0 := Classical.byContradiction (fun hw => l2830 k a0 hw)
    have s2831 : (v k 216 768) = 1 := Classical.byContradiction (fun hw => l2831 k a0 hw)
    exact l702 k s2830 s2831

private theorem l5013 (k : Nat) : ((v k 72 261) ≠ 0) → ((v k 216 783) ≠ 2) → ((v k 216 782) ≠ 0) → ((v k 216 783) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2962 : (v k 216 783) ≠ 1 := (fun hw => l2962 k hw a2 a0)
    have s2969 : (v k 216 783) ≠ 3 := (fun hw => l2969 k hw a2 a0)
    exact l792 k a3 s2962 a1 s2969

private theorem l5014 (k : Nat) : ((v k 72 264) ≠ 0) → ((v k 72 265) ≠ 1) → ((v k 72 265) ≠ 0) → False := by
    intro a0 a1 a2
    have s2266 : (v k 72 265) ≠ 2 := (fun hw => l2266 k hw a0)
    have s2269 : (v k 72 265) ≠ 3 := (fun hw => l2269 k hw a0)
    exact l274 k a2 a1 s2266 s2269

private theorem l5015 (k : Nat) : ((v k 72 265) ≠ 1) → ((v k 72 265) ≠ 0) → False := by
    intro a0 a1
    have s5014 : (v k 72 264) = 0 := Classical.byContradiction (fun hw => l5014 k hw a0 a1)
    have s268 : (v k 72 264) ≠ 1 := (fun hw => l268 k s5014 hw)
    have s2267 : (v k 72 265) ≠ 2 := (fun hw => l2267 k hw s268)
    have s2270 : (v k 72 265) ≠ 3 := (fun hw => l2270 k hw s268)
    exact l274 k a1 a0 s2267 s2270

private theorem l5017 (k : Nat) : ((v k 72 262) ≠ 0) → ((v k 72 263) ≠ 0) → False := by
    intro a0 a1
    have s2236 : (v k 72 263) ≠ 1 := (fun hw => l2236 k hw a0)
    have s2238 : (v k 72 263) ≠ 2 := (fun hw => l2238 k hw a0)
    have s2241 : (v k 72 263) ≠ 3 := (fun hw => l2241 k hw a0)
    exact l260 k a1 s2236 s2238 s2241

private theorem l5018 (k : Nat) : ((v k 108 398) = 3) → ((v k 108 397) = 0) → False := by
    intro a0 a1
    have s437 : (v k 108 397) ≠ 2 := (fun hw => l437 k a1 hw)
    have s436 : (v k 108 397) ≠ 1 := (fun hw => l436 k a1 hw)
    have s2518 : (v k 54 199) = 1 := Classical.byContradiction (fun hw => l2518 k a0 s436 hw)
    have s2519 : (v k 54 199) = 2 := Classical.byContradiction (fun hw => l2519 k a0 s437 hw)
    exact l201 k s2518 s2519

private theorem l5019 (k : Nat) : ((v k 144 520) = 1) → ((v k 144 521) ≠ 0) → False := by
    intro a0 a1
    have s520 : (v k 144 520) ≠ 0 := (fun hw => l520 k hw a0)
    have s2647 : (v k 144 521) ≠ 1 := (fun hw => l2647 k hw a0)
    have s2650 : (v k 144 521) ≠ 2 := (fun hw => l2650 k hw s520)
    have s2653 : (v k 144 521) ≠ 3 := (fun hw => l2653 k hw s520)
    exact l526 k a1 s2647 s2650 s2653

private theorem l5022 (k : Nat) : ((v k 324 1177) = 2) → False := by
    intro a0
    have s3318 : (v k 324 1176) = 0 := Classical.byContradiction (fun hw => l3318 k a0 hw)
    have s3319 : (v k 324 1176) = 1 := Classical.byContradiction (fun hw => l3319 k a0 hw)
    exact l1003 k s3318 s3319

private theorem l5023 (k : Nat) : ((v k 162 589) = 2) → False := by
    intro a0
    have s2736 : (v k 162 588) = 0 := Classical.byContradiction (fun hw => l2736 k a0 hw)
    have s2737 : (v k 162 588) = 1 := Classical.byContradiction (fun hw => l2737 k a0 hw)
    exact l632 k s2736 s2737

private theorem l5025 (k : Nat) : ((v k 324 1171) = 3) → False := by
    intro a0
    have s3265 : (v k 324 1170) = 0 := Classical.byContradiction (fun hw => l3265 k a0 hw)
    have s3267 : (v k 324 1170) = 2 := Classical.byContradiction (fun hw => l3267 k a0 hw)
    exact l969 k s3265 s3267

private theorem l5026 (k : Nat) : ((v k 324 1165) = 2) → False := by
    intro a0
    have s3182 : (v k 324 1164) = 0 := Classical.byContradiction (fun hw => l3182 k a0 hw)
    have s3183 : (v k 324 1164) = 1 := Classical.byContradiction (fun hw => l3183 k a0 hw)
    exact l926 k s3182 s3183

private theorem l5027 (k : Nat) : ((v k 162 583) = 2) → False := by
    intro a0
    have s2726 : (v k 162 582) = 0 := Classical.byContradiction (fun hw => l2726 k a0 hw)
    have s2727 : (v k 162 582) = 1 := Classical.byContradiction (fun hw => l2727 k a0 hw)
    exact l597 k s2726 s2727

private theorem l5029 (k : Nat) : ((v k 108 385) ≠ 1) → ((v k 216 770) ≠ 1) → ((v k 216 770) ≠ 0) → ((v k 216 769) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s2848 : (v k 216 770) ≠ 3 := (fun hw => l2848 k hw a3 a0)
    have s2844 : (v k 216 770) ≠ 2 := (fun hw => l2844 k hw a3 a0)
    exact l715 k a2 a1 s2844 s2848

private theorem l5031 (k : Nat) : ((v k 108 385) ≠ 0) → ((v k 648 2310) = 0) → False := by
    intro a0 a1
    have s5009 : (v k 648 2309) ≠ 3 := (fun hw => l5009 k hw)
    have s5008 : (v k 648 2309) ≠ 2 := (fun hw => l5008 k hw)
    have s3862 : (v k 648 2309) ≠ 0 := (fun hw => l3862 k a1 hw)
    have s1359 : (v k 648 2309) = 1 := Classical.byContradiction (fun hw => l1359 k s3862 hw s5008 s5009)
    have s3854 : (v k 648 2308) = 0 := Classical.byContradiction (fun hw => l3854 k s1359 hw)
    have s3839 : (v k 324 1154) ≠ 0 := (fun hw => l3839 k s3854 hw)
    have s3863 : (v k 324 1155) ≠ 0 := (fun hw => l3863 k a1 hw)
    have s3150 : (v k 324 1155) ≠ 1 := (fun hw => l3150 k hw s3839 a0)
    have s3153 : (v k 324 1155) ≠ 2 := (fun hw => l3153 k hw s3839 a0)
    have s3157 : (v k 324 1155) ≠ 3 := (fun hw => l3157 k hw s3839 a0)
    exact l904 k s3863 s3150 s3153 s3157

private theorem l5034 (k : Nat) : ((v k 324 1153) = 3) → False := by
    intro a0
    have s3129 : (v k 324 1152) = 0 := Classical.byContradiction (fun hw => l3129 k a0 hw)
    have s3131 : (v k 324 1152) = 2 := Classical.byContradiction (fun hw => l3131 k a0 hw)
    exact l885 k s3129 s3131

private theorem l5035 (k : Nat) : ((v k 216 775) = 3) → False := by
    intro a0
    have s2889 : (v k 216 774) = 0 := Classical.byContradiction (fun hw => l2889 k a0 hw)
    have s2891 : (v k 216 774) = 2 := Classical.byContradiction (fun hw => l2891 k a0 hw)
    exact l738 k s2889 s2891

private theorem l5036 (k : Nat) : ((v k 72 258) ≠ 0) → ((v k 72 259) ≠ 0) → ((v k 72 259) ≠ 1) → False := by
    intro a0 a1 a2
    have s2214 : (v k 72 259) ≠ 2 := (fun hw => l2214 k hw a0)
    have s2217 : (v k 72 259) ≠ 3 := (fun hw => l2217 k hw a0)
    exact l232 k a1 a2 s2214 s2217

private theorem l5037 (k : Nat) : ((v k 72 259) ≠ 0) → ((v k 72 259) ≠ 1) → False := by
    intro a0 a1
    have s5036 : (v k 72 258) = 0 := Classical.byContradiction (fun hw => l5036 k hw a0 a1)
    have s226 : (v k 72 258) ≠ 1 := (fun hw => l226 k s5036 hw)
    have s2215 : (v k 72 259) ≠ 2 := (fun hw => l2215 k hw s226)
    have s2218 : (v k 72 259) ≠ 3 := (fun hw => l2218 k hw s226)
    exact l232 k a0 a1 s2215 s2218

private theorem l5042 (k : Nat) : ((v k 144 511) = 2) → False := by
    intro a0
    have s2556 : (v k 144 510) = 0 := Classical.byContradiction (fun hw => l2556 k a0 hw)
    have s2557 : (v k 144 510) = 1 := Classical.byContradiction (fun hw => l2557 k a0 hw)
    exact l464 k s2556 s2557

private theorem l5045 (k : Nat) : ((v k 36 130) ≠ 0) → ((v k 36 131) ≠ 0) → False := by
    intro a0 a1
    have s2088 : (v k 36 131) ≠ 1 := (fun hw => l2088 k hw a0)
    have s2090 : (v k 36 131) ≠ 2 := (fun hw => l2090 k hw a0)
    have s2093 : (v k 36 131) ≠ 3 := (fun hw => l2093 k hw a0)
    exact l85 k a1 s2088 s2090 s2093

private theorem l5046 (k : Nat) : ((v k 18 64) ≠ 0) → ((v k 18 65) ≠ 0) → False := by
    intro a0 a1
    have s2012 : (v k 18 65) ≠ 1 := (fun hw => l2012 k hw a0)
    have s2014 : (v k 18 65) ≠ 2 := (fun hw => l2014 k hw a0)
    have s2017 : (v k 18 65) ≠ 3 := (fun hw => l2017 k hw a0)
    exact l15 k a1 s2012 s2014 s2017

private theorem l5047 (k : Nat) : ((v k 36 128) = 3) → ((v k 18 64) = 0) → False := by
    intro a0 a1
    have s10 : (v k 18 64) ≠ 2 := (fun hw => l10 k a1 hw)
    have s9 : (v k 18 64) ≠ 1 := (fun hw => l9 k a1 hw)
    have s2056 : (v k 36 127) = 1 := Classical.byContradiction (fun hw => l2056 k a0 hw s9)
    have s2057 : (v k 36 127) = 2 := Classical.byContradiction (fun hw => l2057 k a0 hw s10)
    exact l61 k s2056 s2057

private theorem l5057 (k : Nat) (h : Excluded k) : ((v k 648 2357) ≠ 0) → ((v k 1296 4716) ≠ 2) → ((v k 1296 4713) ≠ 0) → ((v k 648 2358) ≠ 1) → ((v k 108 393) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4941 : (v k 1296 4716) ≠ 3 := (fun hw => l4941 k h hw)
    have s4962 : (v k 1296 4715) ≠ 3 := (fun hw => l4962 k hw)
    have s3339 : (v k 324 1179) ≠ 0 := (fun hw => l3339 k hw a4)
    have s2997 : (v k 216 786) ≠ 0 := (fun hw => l2997 k hw a4)
    have s4097 : (v k 648 2358) ≠ 3 := (fun hw => l4097 k hw a0 s3339 s2997)
    have s4092 : (v k 648 2358) ≠ 2 := (fun hw => l4092 k hw a0 s3339 s2997)
    have s4632 : (v k 1296 4714) ≠ 1 := (fun hw => l4632 k hw a2 a0)
    have s4635 : (v k 1296 4714) ≠ 2 := (fun hw => l4635 k hw a2 a0)
    have s4639 : (v k 1296 4714) ≠ 3 := (fun hw => l4639 k hw a2 a0)
    have s1499 : (v k 648 2358) = 0 := Classical.byContradiction (fun hw => l1499 k hw a3 s4092 s4097)
    have s4647 : (v k 1296 4715) ≠ 2 := (fun hw => l4647 k hw s4632)
    have s1828 : (v k 1296 4714) = 0 := Classical.byContradiction (fun hw => l1828 k hw s4632 s4635 s4639)
    have s4653 : (v k 1296 4716) ≠ 0 := (fun hw => l4653 k hw s1499)
    have s4642 : (v k 1296 4715) ≠ 0 := (fun hw => l4642 k hw s1828)
    have s1842 : (v k 1296 4716) = 1 := Classical.byContradiction (fun hw => l1842 k s4653 hw a1 s4941)
    have s1835 : (v k 1296 4715) = 1 := Classical.byContradiction (fun hw => l1835 k s4642 hw s4647 s4962)
    exact l4655 k s1842 s1835

private theorem l5058 (k : Nat) : ((v k 324 1178) = 0) → ((v k 324 1177) ≠ 3) → False := by
    intro a0 a1
    have s5022 : (v k 324 1177) ≠ 2 := (fun hw => l5022 k hw)
    have s5023 : (v k 162 589) ≠ 2 := (fun hw => l5023 k hw)
    have s3324 : (v k 324 1177) ≠ 0 := (fun hw => l3324 k a0 hw)
    have s3325 : (v k 162 589) ≠ 0 := (fun hw => l3325 k a0 hw)
    have s1009 : (v k 324 1177) = 1 := Classical.byContradiction (fun hw => l1009 k s3324 hw s5022 a1)
    have s3316 : (v k 324 1176) = 0 := Classical.byContradiction (fun hw => l3316 k s1009 hw)
    have s3297 : (v k 162 588) ≠ 0 := (fun hw => l3297 k s3316 hw)
    have s2734 : (v k 162 589) ≠ 1 := (fun hw => l2734 k hw s3297)
    have s2739 : (v k 162 589) ≠ 3 := (fun hw => l2739 k hw s3297)
    exact l638 k s3325 s2734 s5023 s2739

private theorem l5059 (k : Nat) (h : Excluded k) : ((v k 72 262) = 0) → ((v k 324 1178) ≠ 0) → ((v k 216 783) ≠ 2) → ((v k 108 393) = 0) → ((v k 432 1572) ≠ 1) → ((v k 108 393) ≠ 2) → ((v k 216 782) ≠ 0) → ((v k 144 524) ≠ 2) → ((v k 108 393) ≠ 1) → ((v k 72 262) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have s5007 : (v k 216 785) ≠ 3 := (fun hw => l5007 k hw)
    have s5001 : (v k 216 785) ≠ 2 := (fun hw => l5001 k hw)
    have s2997 : (v k 216 786) ≠ 0 := (fun hw => l2997 k hw a3)
    have s255 : (v k 72 262) ≠ 2 := (fun hw => l255 k a0 hw)
    have s2220 : (v k 72 261) ≠ 0 := (fun hw => l2220 k a0 hw)
    have s3013 : (v k 216 786) ≠ 3 := (fun hw => l3013 k hw s5001 a5 s255)
    have s5013 : (v k 216 783) = 0 := Classical.byContradiction (fun hw => l5013 k s2220 a2 a6 hw)
    have s2972 : (v k 216 784) ≠ 0 := (fun hw => l2972 k hw s5013)
    have s2988 : (v k 216 785) ≠ 1 := (fun hw => l2988 k hw s2972)
    have s806 : (v k 216 785) = 0 := Classical.byContradiction (fun hw => l806 k hw s2988 s5001 s5007)
    have s3007 : (v k 216 786) ≠ 2 := (fun hw => l3007 k hw s2988 a8 a9)
    have s3633 : (v k 432 1570) ≠ 0 := (fun hw => l3633 k hw s806)
    have s4045 : (v k 648 2355) ≠ 0 := (fun hw => l4045 k hw s806)
    have s813 : (v k 216 786) = 1 := Classical.byContradiction (fun hw => l813 k s2997 hw s3007 s3013)
    have s3648 : (v k 432 1571) ≠ 1 := (fun hw => l3648 k hw s3633)
    have s3650 : (v k 432 1571) ≠ 2 := (fun hw => l3650 k hw s3633)
    have s4087 : (v k 648 2358) ≠ 1 := (fun hw => l4087 k hw s813)
    have s5004 : (v k 432 1571) = 0 := Classical.byContradiction (fun hw => l5004 k s3648 hw)
    have s3673 : (v k 432 1572) ≠ 3 := (fun hw => l3673 k hw s3650 s3007 a7)
    have s3656 : (v k 432 1572) ≠ 0 := (fun hw => l3656 k hw s5004)
    have s4615 : (v k 1296 4713) ≠ 0 := (fun hw => l4615 k hw s5004)
    have s1233 : (v k 432 1572) = 2 := Classical.byContradiction (fun hw => l1233 k s3656 a4 hw s3673)
    have s4661 : (v k 1296 4716) ≠ 2 := (fun hw => l4661 k hw s1233)
    have s5057 : (v k 648 2357) = 0 := Classical.byContradiction (fun hw => l5057 k h hw s4661 s4615 s4087 a3)
    have s4072 : (v k 648 2356) ≠ 0 := (fun hw => l4072 k s5057 hw)
    have s4062 : (v k 648 2356) ≠ 1 := (fun hw => l4062 k hw s4045 a1)
    have s4065 : (v k 648 2356) ≠ 2 := (fun hw => l4065 k hw s4045 a1)
    have s4069 : (v k 648 2356) ≠ 3 := (fun hw => l4069 k hw s4045 a1)
    exact l1485 k s4072 s4062 s4065 s4069

private theorem l5060 (k : Nat) : ((v k 36 131) ≠ 0) → ((v k 108 393) = 2) → False := by
    intro a0 a1
    have s5045 : (v k 36 130) = 0 := Classical.byContradiction (fun hw => l5045 k hw a0)
    have s2471 : (v k 108 392) = 0 := Classical.byContradiction (fun hw => l2471 k a1 hw a0)
    have s2424 : (v k 108 390) ≠ 0 := (fun hw => l2424 k hw s5045)
    have s2450 : (v k 108 391) ≠ 0 := (fun hw => l2450 k s2471 hw)
    have s2442 : (v k 108 391) ≠ 1 := (fun hw => l2442 k hw s2424)
    have s2444 : (v k 108 391) ≠ 2 := (fun hw => l2444 k hw s2424)
    have s2447 : (v k 108 391) ≠ 3 := (fun hw => l2447 k hw s2424)
    exact l400 k s2450 s2442 s2444 s2447

private theorem l5061 (k : Nat) : ((v k 108 391) = 3) → False := by
    intro a0
    have s2447 : (v k 108 390) = 0 := Classical.byContradiction (fun hw => l2447 k a0 hw)
    have s2449 : (v k 108 390) = 2 := Classical.byContradiction (fun hw => l2449 k a0 hw)
    exact l395 k s2447 s2449

private theorem l5062 (k : Nat) : ((v k 108 391) = 2) → False := by
    intro a0
    have s2444 : (v k 108 390) = 0 := Classical.byContradiction (fun hw => l2444 k a0 hw)
    have s2445 : (v k 108 390) = 1 := Classical.byContradiction (fun hw => l2445 k a0 hw)
    exact l394 k s2444 s2445

private theorem l5065 (k : Nat) : ((v k 432 1587) ≠ 0) → ((v k 432 1588) ≠ 0) → ((v k 432 1588) ≠ 1) → ((v k 216 794) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3723 : (v k 432 1588) ≠ 2 := (fun hw => l3723 k hw a0 a3)
    have s3727 : (v k 432 1588) ≠ 3 := (fun hw => l3727 k hw a0 a3)
    exact l1275 k a1 a2 s3723 s3727

private theorem l5066 (k : Nat) (h : Excluded k) : ((v k 216 793) = 0) → ((v k 216 795) ≠ 1) → ((v k 432 1590) ≠ 0) → ((v k 324 1190) ≠ 0) → ((v k 324 1191) ≠ 0) → ((v k 216 794) ≠ 0) → ((v k 108 397) ≠ 1) → ((v k 432 1590) ≠ 1) → ((v k 72 264) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have s4943 : (v k 1296 4764) ≠ 3 := (fun hw => l4943 k h hw)
    have s4954 : (v k 1296 4763) ≠ 3 := (fun hw => l4954 k hw)
    have s2264 : (v k 72 265) ≠ 1 := (fun hw => l2264 k hw a8)
    have s5015 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l5015 k s2264 hw)
    have s3039 : (v k 216 795) ≠ 0 := (fun hw => l3039 k hw s5015)
    have s2699 : (v k 144 530) ≠ 0 := (fun hw => l2699 k hw s5015)
    have s2266 : (v k 72 265) ≠ 2 := (fun hw => l2266 k hw a8)
    have s828 : (v k 216 793) ≠ 1 := (fun hw => l828 k a0 hw)
    have s4143 : (v k 648 2379) ≠ 0 := (fun hw => l4143 k hw a0)
    have s3032 : (v k 216 794) ≠ 2 := (fun hw => l3032 k hw s828 a6)
    have s3036 : (v k 216 794) ≠ 3 := (fun hw => l3036 k hw s828 a6)
    have s4160 : (v k 648 2380) ≠ 1 := (fun hw => l4160 k hw s4143 a3)
    have s4960 : (v k 648 2380) = 0 := Classical.byContradiction (fun hw => l4960 k s4143 a3 hw)
    have s834 : (v k 216 794) = 1 := Classical.byContradiction (fun hw => l834 k a5 hw s3032 s3036)
    have s3051 : (v k 216 795) ≠ 3 := (fun hw => l3051 k hw s3032 s2266)
    have s4175 : (v k 648 2381) ≠ 2 := (fun hw => l4175 k hw s4160)
    have s4178 : (v k 648 2381) ≠ 3 := (fun hw => l4178 k hw s4160)
    have s4170 : (v k 648 2381) ≠ 0 := (fun hw => l4170 k hw s4960)
    have s3719 : (v k 432 1588) ≠ 1 := (fun hw => l3719 k hw s834)
    have s4185 : (v k 648 2382) ≠ 1 := (fun hw => l4185 k hw s834)
    have s841 : (v k 216 795) = 2 := Classical.byContradiction (fun hw => l841 k s3039 a1 hw s3051)
    have s1548 : (v k 648 2381) = 1 := Classical.byContradiction (fun hw => l1548 k s4170 hw s4175 s4178)
    have s4190 : (v k 648 2382) ≠ 2 := (fun hw => l4190 k hw s4170 a4 a5)
    have s4195 : (v k 648 2382) ≠ 3 := (fun hw => l4195 k hw s4170 a4 a5)
    have s3748 : (v k 432 1590) ≠ 2 := (fun hw => l3748 k hw s841)
    have s4743 : (v k 1296 4762) ≠ 1 := (fun hw => l4743 k hw s1548)
    have s1555 : (v k 648 2382) = 0 := Classical.byContradiction (fun hw => l1555 k hw s4185 s4190 s4195)
    have s1289 : (v k 432 1590) = 3 := Classical.byContradiction (fun hw => l1289 k a2 a7 s3748 hw)
    have s4759 : (v k 1296 4763) ≠ 2 := (fun hw => l4759 k hw s4743)
    have s4765 : (v k 1296 4764) ≠ 0 := (fun hw => l4765 k hw s1555)
    have s3755 : (v k 432 1589) = 0 := Classical.byContradiction (fun hw => l3755 k s1289 hw s3039 s2699)
    have s3730 : (v k 432 1588) ≠ 0 := (fun hw => l3730 k s3755 hw)
    have s5065 : (v k 432 1587) = 0 := Classical.byContradiction (fun hw => l5065 k hw s3730 s3719 a5)
    have s1270 : (v k 432 1587) ≠ 2 := (fun hw => l1270 k s5065 hw)
    have s4727 : (v k 1296 4761) ≠ 0 := (fun hw => l4727 k hw s5065)
    have s3729 : (v k 432 1588) ≠ 3 := (fun hw => l3729 k hw s1270 s3032)
    have s4747 : (v k 1296 4762) ≠ 2 := (fun hw => l4747 k hw s4727 s4170)
    have s4751 : (v k 1296 4762) ≠ 3 := (fun hw => l4751 k hw s4727 s4170)
    have s1275 : (v k 432 1588) = 2 := Classical.byContradiction (fun hw => l1275 k s3730 s3719 hw s3729)
    have s1898 : (v k 1296 4762) = 0 := Classical.byContradiction (fun hw => l1898 k hw s4743 s4747 s4751)
    have s4773 : (v k 1296 4764) ≠ 2 := (fun hw => l4773 k hw s1275)
    have s4754 : (v k 1296 4763) ≠ 0 := (fun hw => l4754 k hw s1898)
    have s1912 : (v k 1296 4764) = 1 := Classical.byContradiction (fun hw => l1912 k s4765 hw s4773 s4943)
    have s1905 : (v k 1296 4763) = 1 := Classical.byContradiction (fun hw => l1905 k s4754 hw s4759 s4954)
    exact l4767 k s1912 s1905

private theorem l5067 (k : Nat) (h : Excluded k) : ((v k 216 795) ≠ 1) → ((v k 432 1590) ≠ 0) → ((v k 324 1190) ≠ 0) → ((v k 324 1191) ≠ 0) → ((v k 216 794) ≠ 0) → ((v k 108 397) ≠ 1) → ((v k 432 1590) ≠ 1) → ((v k 72 264) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have s2264 : (v k 72 265) ≠ 1 := (fun hw => l2264 k hw a7)
    have s5015 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l5015 k s2264 hw)
    have s3039 : (v k 216 795) ≠ 0 := (fun hw => l3039 k hw s5015)
    have s5066 : (v k 216 793) ≠ 0 := (fun hw => l5066 k h hw a0 a1 a2 a3 a4 a5 a6 a7)
    have s4995 : (v k 216 793) = 1 := Classical.byContradiction (fun hw => l4995 k hw s5066)
    have s3026 : (v k 216 794) ≠ 1 := (fun hw => l3026 k hw s4995)
    have s3046 : (v k 216 795) ≠ 2 := (fun hw => l3046 k hw s3026 s2264)
    have s3050 : (v k 216 795) ≠ 3 := (fun hw => l3050 k hw s3026 s2264)
    exact l841 k s3039 a0 s3046 s3050

private theorem l5068 (k : Nat) (h : Excluded k) : ((v k 216 793) ≠ 0) → False := by
    intro a0
    have s4985 : (v k 648 2377) ≠ 3 := (fun hw => l4985 k hw)
    have s4995 : (v k 216 793) = 1 := Classical.byContradiction (fun hw => l4995 k hw a0)
    have s4997 : (v k 648 2378) = 0 := Classical.byContradiction (fun hw => l4997 k h a0 hw)
    have s3016 : (v k 216 792) = 0 := Classical.byContradiction (fun hw => l3016 k s4995 hw)
    have s4128 : (v k 648 2377) ≠ 0 := (fun hw => l4128 k s4997 hw)
    have s4102 : (v k 648 2376) ≠ 0 := (fun hw => l4102 k hw s3016)
    have s4120 : (v k 648 2377) ≠ 1 := (fun hw => l4120 k hw s4102)
    have s4122 : (v k 648 2377) ≠ 2 := (fun hw => l4122 k hw s4102)
    exact l1520 k s4128 s4120 s4122 s4985

private theorem l5069 (k : Nat) (h : Excluded k) : ((v k 216 793) = 1) → False := by
    intro a0
    have s5068 : (v k 216 793) = 0 := Classical.byContradiction (fun hw => l5068 k h hw)
    exact l828 k s5068 a0

private theorem l5074 (k : Nat) (h : Excluded k) : ((v k 648 2379) = 0) → False := by
    intro a0
    have s5068 : (v k 216 793) = 0 := Classical.byContradiction (fun hw => l5068 k h hw)
    exact l4143 k a0 s5068

private theorem l5075 (k : Nat) (h : Excluded k) : ((v k 432 1588) ≠ 0) → ((v k 324 1190) ≠ 0) → ((v k 108 397) = 0) → False := by
    intro a0 a1 a2
    have s5069 : (v k 216 793) ≠ 1 := (fun hw => l5069 k h hw)
    have s5074 : (v k 648 2379) ≠ 0 := (fun hw => l5074 k h hw)
    have s4943 : (v k 1296 4764) ≠ 3 := (fun hw => l4943 k h hw)
    have s4954 : (v k 1296 4763) ≠ 3 := (fun hw => l4954 k hw)
    have s3025 : (v k 216 794) ≠ 0 := (fun hw => l3025 k hw a2)
    have s3395 : (v k 324 1191) ≠ 0 := (fun hw => l3395 k hw a2)
    have s4960 : (v k 648 2380) = 0 := Classical.byContradiction (fun hw => l4960 k s5074 a1 hw)
    have s4170 : (v k 648 2381) ≠ 0 := (fun hw => l4170 k hw s4960)
    have s4190 : (v k 648 2382) ≠ 2 := (fun hw => l4190 k hw s4170 s3395 s3025)
    have s436 : (v k 108 397) ≠ 1 := (fun hw => l436 k a2 hw)
    have s3032 : (v k 216 794) ≠ 2 := (fun hw => l3032 k hw s5069 s436)
    have s3036 : (v k 216 794) ≠ 3 := (fun hw => l3036 k hw s5069 s436)
    have s834 : (v k 216 794) = 1 := Classical.byContradiction (fun hw => l834 k s3025 hw s3032 s3036)
    have s4185 : (v k 648 2382) ≠ 1 := (fun hw => l4185 k hw s834)
    have s4195 : (v k 648 2382) ≠ 3 := (fun hw => l4195 k hw s4170 s3395 s3025)
    have s1555 : (v k 648 2382) = 0 := Classical.byContradiction (fun hw => l1555 k hw s4185 s4190 s4195)
    have s4765 : (v k 1296 4764) ≠ 0 := (fun hw => l4765 k hw s1555)
    have s4160 : (v k 648 2380) ≠ 1 := (fun hw => l4160 k hw s5074 a1)
    have s4178 : (v k 648 2381) ≠ 3 := (fun hw => l4178 k hw s4160)
    have s4175 : (v k 648 2381) ≠ 2 := (fun hw => l4175 k hw s4160)
    have s1548 : (v k 648 2381) = 1 := Classical.byContradiction (fun hw => l1548 k s4170 hw s4175 s4178)
    have s4743 : (v k 1296 4762) ≠ 1 := (fun hw => l4743 k hw s1548)
    have s4759 : (v k 1296 4763) ≠ 2 := (fun hw => l4759 k hw s4743)
    have s3719 : (v k 432 1588) ≠ 1 := (fun hw => l3719 k hw s834)
    have s5065 : (v k 432 1587) = 0 := Classical.byContradiction (fun hw => l5065 k hw a0 s3719 s3025)
    have s1270 : (v k 432 1587) ≠ 2 := (fun hw => l1270 k s5065 hw)
    have s4727 : (v k 1296 4761) ≠ 0 := (fun hw => l4727 k hw s5065)
    have s3729 : (v k 432 1588) ≠ 3 := (fun hw => l3729 k hw s1270 s3032)
    have s4747 : (v k 1296 4762) ≠ 2 := (fun hw => l4747 k hw s4727 s4170)
    have s4751 : (v k 1296 4762) ≠ 3 := (fun hw => l4751 k hw s4727 s4170)
    have s1275 : (v k 432 1588) = 2 := Classical.byContradiction (fun hw => l1275 k a0 s3719 hw s3729)
    have s1898 : (v k 1296 4762) = 0 := Classical.byContradiction (fun hw => l1898 k hw s4743 s4747 s4751)
    have s4773 : (v k 1296 4764) ≠ 2 := (fun hw => l4773 k hw s1275)
    have s4754 : (v k 1296 4763) ≠ 0 := (fun hw => l4754 k hw s1898)
    have s1912 : (v k 1296 4764) = 1 := Classical.byContradiction (fun hw => l1912 k s4765 hw s4773 s4943)
    have s1905 : (v k 1296 4763) = 1 := Classical.byContradiction (fun hw => l1905 k s4754 hw s4759 s4954)
    exact l4767 k s1912 s1905

private theorem l5076 (k : Nat) : ((v k 162 596) ≠ 0) → ((v k 648 2388) ≠ 1) → ((v k 648 2385) ≠ 3) → ((v k 648 2385) ≠ 2) → ((v k 216 795) ≠ 0) → ((v k 324 1191) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s4987 : (v k 108 398) ≠ 0 := (fun hw => l4987 k hw)
    have s4990 : (v k 216 796) ≠ 3 := (fun hw => l4990 k hw)
    have s3059 : (v k 216 796) ≠ 2 := (fun hw => l3059 k hw a4 s4987)
    have s3056 : (v k 216 796) ≠ 1 := (fun hw => l3056 k hw a4 s4987)
    have s848 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l848 k hw s3056 s3059 s4990)
    have s4262 : (v k 648 2388) ≠ 0 := (fun hw => l4262 k hw s848)
    have s3412 : (v k 324 1192) ≠ 1 := (fun hw => l3412 k hw a5 a0)
    have s3415 : (v k 324 1192) ≠ 2 := (fun hw => l3415 k hw a5 a0)
    have s3419 : (v k 324 1192) ≠ 3 := (fun hw => l3419 k hw a5 a0)
    have s3427 : (v k 324 1193) ≠ 2 := (fun hw => l3427 k hw s3412)
    have s3430 : (v k 324 1193) ≠ 3 := (fun hw => l3430 k hw s3412)
    have s1065 : (v k 324 1192) = 0 := Classical.byContradiction (fun hw => l1065 k hw s3412 s3415 s3419)
    have s3422 : (v k 324 1193) ≠ 0 := (fun hw => l3422 k hw s1065)
    have s4209 : (v k 648 2384) ≠ 0 := (fun hw => l4209 k hw s1065)
    have s1072 : (v k 324 1193) = 1 := Classical.byContradiction (fun hw => l1072 k s3422 hw s3427 s3430)
    have s4226 : (v k 648 2385) ≠ 1 := (fun hw => l4226 k hw s4209 a4)
    have s3435 : (v k 324 1194) ≠ 1 := (fun hw => l3435 k hw s1072)
    have s1576 : (v k 648 2385) = 0 := Classical.byContradiction (fun hw => l1576 k hw s4226 a3 a2)
    have s4236 : (v k 648 2386) ≠ 0 := (fun hw => l4236 k hw s1576)
    have s4252 : (v k 648 2387) ≠ 1 := (fun hw => l4252 k hw s4236)
    have s4271 : (v k 648 2388) ≠ 2 := (fun hw => l4271 k hw s4252 s3435 s3056)
    have s4276 : (v k 648 2388) ≠ 3 := (fun hw => l4276 k hw s4252 s3435 s3056)
    exact l1597 k s4262 a1 s4271 s4276

private theorem l5077 (k : Nat) : ((v k 324 1192) = 3) → ((v k 324 1191) ≠ 0) → False := by
    intro a0 a1
    have s3419 : (v k 162 596) = 0 := Classical.byContradiction (fun hw => l3419 k a0 a1 hw)
    have s667 : (v k 162 596) ≠ 1 := (fun hw => l667 k s3419 hw)
    have s668 : (v k 162 596) ≠ 2 := (fun hw => l668 k s3419 hw)
    have s3420 : (v k 324 1191) = 1 := Classical.byContradiction (fun hw => l3420 k a0 hw s667)
    have s3421 : (v k 324 1191) = 2 := Classical.byContradiction (fun hw => l3421 k a0 hw s668)
    exact l1062 k s3420 s3421

private theorem l5078 (k : Nat) : ((v k 162 594) ≠ 0) → ((v k 162 595) ≠ 1) → ((v k 162 595) ≠ 0) → False := by
    intro a0 a1 a2
    have s2764 : (v k 162 595) ≠ 2 := (fun hw => l2764 k hw a0)
    have s2767 : (v k 162 595) ≠ 3 := (fun hw => l2767 k hw a0)
    exact l659 k a2 a1 s2764 s2767

private theorem l5079 (k : Nat) : ((v k 162 595) ≠ 1) → ((v k 162 595) ≠ 0) → False := by
    intro a0 a1
    have s5078 : (v k 162 594) = 0 := Classical.byContradiction (fun hw => l5078 k hw a0 a1)
    have s653 : (v k 162 594) ≠ 1 := (fun hw => l653 k s5078 hw)
    have s2765 : (v k 162 595) ≠ 2 := (fun hw => l2765 k hw s653)
    have s2768 : (v k 162 595) ≠ 3 := (fun hw => l2768 k hw s653)
    exact l659 k a1 a0 s2765 s2768

private theorem l5080 (k : Nat) : ((v k 648 2387) ≠ 1) → ((v k 648 2388) ≠ 1) → ((v k 324 1194) ≠ 1) → ((v k 216 795) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4987 : (v k 108 398) ≠ 0 := (fun hw => l4987 k hw)
    have s4990 : (v k 216 796) ≠ 3 := (fun hw => l4990 k hw)
    have s3059 : (v k 216 796) ≠ 2 := (fun hw => l3059 k hw a3 s4987)
    have s3056 : (v k 216 796) ≠ 1 := (fun hw => l3056 k hw a3 s4987)
    have s848 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l848 k hw s3056 s3059 s4990)
    have s4262 : (v k 648 2388) ≠ 0 := (fun hw => l4262 k hw s848)
    have s4271 : (v k 648 2388) ≠ 2 := (fun hw => l4271 k hw a0 a2 s3056)
    have s4276 : (v k 648 2388) ≠ 3 := (fun hw => l4276 k hw a0 a2 s3056)
    exact l1597 k s4262 a1 s4271 s4276

private theorem l5081 (k : Nat) (h : Excluded k) : ((v k 162 595) = 1) → ((v k 216 795) = 2) → ((v k 216 795) ≠ 0) → ((v k 108 397) = 0) → False := by
    intro a0 a1 a2 a3
    have s5069 : (v k 216 793) ≠ 1 := (fun hw => l5069 k h hw)
    have s4990 : (v k 216 796) ≠ 3 := (fun hw => l4990 k hw)
    have s4987 : (v k 108 398) ≠ 0 := (fun hw => l4987 k hw)
    have s5074 : (v k 648 2379) ≠ 0 := (fun hw => l5074 k h hw)
    have s4949 : (v k 1296 4775) ≠ 3 := (fun hw => l4949 k hw)
    have s4944 : (v k 1296 4776) ≠ 3 := (fun hw => l4944 k h hw)
    have s3025 : (v k 216 794) ≠ 0 := (fun hw => l3025 k hw a3)
    have s3045 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l3045 k a1 s3025 hw)
    have s2699 : (v k 144 530) ≠ 0 := (fun hw => l2699 k hw s3045)
    have s2262 : (v k 72 264) ≠ 0 := (fun hw => l2262 k s3045 hw)
    have s4228 : (v k 648 2385) ≠ 2 := (fun hw => l4228 k hw a1)
    have s3059 : (v k 216 796) ≠ 2 := (fun hw => l3059 k hw a2 s4987)
    have s3056 : (v k 216 796) ≠ 1 := (fun hw => l3056 k hw a2 s4987)
    have s848 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l848 k hw s3056 s3059 s4990)
    have s3769 : (v k 432 1592) ≠ 0 := (fun hw => l3769 k hw s848)
    have s436 : (v k 108 397) ≠ 1 := (fun hw => l436 k a3 hw)
    have s3032 : (v k 216 794) ≠ 2 := (fun hw => l3032 k hw s5069 s436)
    have s3036 : (v k 216 794) ≠ 3 := (fun hw => l3036 k hw s5069 s436)
    have s834 : (v k 216 794) = 1 := Classical.byContradiction (fun hw => l834 k s3025 hw s3032 s3036)
    have s4185 : (v k 648 2382) ≠ 1 := (fun hw => l4185 k hw s834)
    have s4206 : (v k 648 2383) ≠ 3 := (fun hw => l4206 k hw s4185)
    have s4203 : (v k 648 2383) ≠ 2 := (fun hw => l4203 k hw s4185)
    have s3040 : (v k 216 795) ≠ 1 := (fun hw => l3040 k hw s834)
    have s5018 : (v k 108 398) ≠ 3 := (fun hw => l5018 k hw a3)
    have s3395 : (v k 324 1191) ≠ 0 := (fun hw => l3395 k hw a3)
    have s2762 : (v k 162 594) = 0 := Classical.byContradiction (fun hw => l2762 k a0 hw)
    have s3383 : (v k 324 1190) ≠ 1 := (fun hw => l3383 k hw a0)
    have s2744 : (v k 54 198) ≠ 0 := (fun hw => l2744 k s2762 hw)
    have s3353 : (v k 324 1188) ≠ 0 := (fun hw => l3353 k hw s2762)
    have s3402 : (v k 324 1191) ≠ 2 := (fun hw => l3402 k hw s3383 s436)
    have s3406 : (v k 324 1191) ≠ 3 := (fun hw => l3406 k hw s3383 s436)
    have s2160 : (v k 54 199) ≠ 1 := (fun hw => l2160 k hw s2744)
    have s3372 : (v k 324 1189) ≠ 1 := (fun hw => l3372 k hw s3353)
    have s3374 : (v k 324 1189) ≠ 2 := (fun hw => l3374 k hw s3353)
    have s3377 : (v k 324 1189) ≠ 3 := (fun hw => l3377 k hw s3353)
    have s1058 : (v k 324 1191) = 1 := Classical.byContradiction (fun hw => l1058 k s3395 hw s3402 s3406)
    have s2514 : (v k 108 398) ≠ 2 := (fun hw => l2514 k hw s436 s2160)
    have s1044 : (v k 324 1189) = 0 := Classical.byContradiction (fun hw => l1044 k hw s3372 s3374 s3377)
    have s3410 : (v k 324 1192) ≠ 1 := (fun hw => l3410 k hw s1058)
    have s442 : (v k 108 398) = 1 := Classical.byContradiction (fun hw => l442 k s4987 hw s2514 s5018)
    have s3380 : (v k 324 1190) ≠ 0 := (fun hw => l3380 k hw s1044)
    have s3437 : (v k 324 1194) ≠ 1 := (fun hw => l3437 k hw s442)
    have s4160 : (v k 648 2380) ≠ 1 := (fun hw => l4160 k hw s5074 s3380)
    have s4960 : (v k 648 2380) = 0 := Classical.byContradiction (fun hw => l4960 k s5074 s3380 hw)
    have s5075 : (v k 432 1588) = 0 := Classical.byContradiction (fun hw => l5075 k h hw s3380 a3)
    have s4175 : (v k 648 2381) ≠ 2 := (fun hw => l4175 k hw s4160)
    have s3730 : (v k 432 1589) ≠ 0 := (fun hw => l3730 k hw s5075)
    have s3746 : (v k 432 1590) ≠ 1 := (fun hw => l3746 k hw s3730 a2 s2699)
    have s3763 : (v k 432 1591) ≠ 2 := (fun hw => l3763 k hw s3746)
    have s5067 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l5067 k h s3040 hw s3380 s3395 s3025 s436 s3746 s2262)
    have s3781 : (v k 432 1592) ≠ 3 := (fun hw => l3781 k hw s3763 s3059)
    have s3758 : (v k 432 1591) ≠ 0 := (fun hw => l3758 k hw s5067)
    have s4784 : (v k 1296 4770) ≠ 0 := (fun hw => l4784 k hw s5067)
    have s4952 : (v k 432 1591) = 1 := Classical.byContradiction (fun hw => l4952 k hw s3758)
    have s4802 : (v k 1296 4771) ≠ 1 := (fun hw => l4802 k hw s4784)
    have s4827 : (v k 1296 4773) ≠ 1 := (fun hw => l4827 k hw s4952)
    have s3770 : (v k 432 1592) ≠ 1 := (fun hw => l3770 k hw s4952)
    have s4197 : (v k 648 2382) ≠ 3 := (fun hw => l4197 k hw s4175 s3402 s3032)
    have s3427 : (v k 324 1193) ≠ 2 := (fun hw => l3427 k hw s3410)
    have s3430 : (v k 324 1193) ≠ 3 := (fun hw => l3430 k hw s3410)
    have s4170 : (v k 648 2381) ≠ 0 := (fun hw => l4170 k hw s4960)
    have s4804 : (v k 1296 4771) ≠ 2 := (fun hw => l4804 k hw s4784)
    have s4807 : (v k 1296 4771) ≠ 3 := (fun hw => l4807 k hw s4784)
    have s1933 : (v k 1296 4771) = 0 := Classical.byContradiction (fun hw => l1933 k hw s4802 s4804 s4807)
    have s1303 : (v k 432 1592) = 2 := Classical.byContradiction (fun hw => l1303 k s3769 s3770 hw s3781)
    have s4190 : (v k 648 2382) ≠ 2 := (fun hw => l4190 k hw s4170 s3395 s3025)
    have s4810 : (v k 1296 4772) ≠ 0 := (fun hw => l4810 k hw s1933)
    have s4871 : (v k 1296 4776) ≠ 2 := (fun hw => l4871 k hw s1303)
    have s1555 : (v k 648 2382) = 0 := Classical.byContradiction (fun hw => l1555 k hw s4185 s4190 s4197)
    have s4835 : (v k 1296 4773) ≠ 3 := (fun hw => l4835 k hw s4810 s3758)
    have s4831 : (v k 1296 4773) ≠ 2 := (fun hw => l4831 k hw s4810 s3758)
    have s4198 : (v k 648 2383) ≠ 0 := (fun hw => l4198 k hw s1555)
    have s1947 : (v k 1296 4773) = 0 := Classical.byContradiction (fun hw => l1947 k hw s4827 s4831 s4835)
    have s1562 : (v k 648 2383) = 1 := Classical.byContradiction (fun hw => l1562 k s4198 hw s4203 s4206)
    have s4838 : (v k 1296 4774) ≠ 0 := (fun hw => l4838 k hw s1947)
    have s4210 : (v k 648 2384) ≠ 1 := (fun hw => l4210 k hw s1562)
    have s4854 : (v k 1296 4775) ≠ 1 := (fun hw => l4854 k hw s4838)
    have s4856 : (v k 1296 4775) ≠ 2 := (fun hw => l4856 k hw s4838)
    have s1961 : (v k 1296 4775) = 0 := Classical.byContradiction (fun hw => l1961 k hw s4854 s4856 s4949)
    have s4862 : (v k 1296 4776) ≠ 0 := (fun hw => l4862 k hw s1961)
    have s1968 : (v k 1296 4776) = 1 := Classical.byContradiction (fun hw => l1968 k s4862 hw s4871 s4944)
    have s4866 : (v k 648 2388) ≠ 1 := (fun hw => l4866 k s1968 hw)
    have s5080 : (v k 648 2387) = 1 := Classical.byContradiction (fun hw => l5080 k hw s4866 s3437 a2)
    have s4234 : (v k 648 2385) ≠ 3 := (fun hw => l4234 k hw s4210 s3040)
    have s5076 : (v k 162 596) = 0 := Classical.byContradiction (fun hw => l5076 k hw s4866 s4234 s4228 a2 s3395)
    have s4252 : (v k 648 2386) = 0 := Classical.byContradiction (fun hw => l4252 k s5080 hw)
    have s3409 : (v k 324 1192) ≠ 0 := (fun hw => l3409 k hw s5076)
    have s4237 : (v k 324 1193) ≠ 0 := (fun hw => l4237 k s4252 hw)
    have s3424 : (v k 324 1193) ≠ 1 := (fun hw => l3424 k hw s3409)
    exact l1072 k s4237 s3424 s3427 s3430

private theorem l5082 (k : Nat) (h : Excluded k) : ((v k 216 795) = 2) → ((v k 216 795) ≠ 0) → ((v k 108 397) = 0) → False := by
    intro a0 a1 a2
    have s5069 : (v k 216 793) ≠ 1 := (fun hw => l5069 k h hw)
    have s4987 : (v k 108 398) ≠ 0 := (fun hw => l4987 k hw)
    have s4990 : (v k 216 796) ≠ 3 := (fun hw => l4990 k hw)
    have s4949 : (v k 1296 4775) ≠ 3 := (fun hw => l4949 k hw)
    have s4944 : (v k 1296 4776) ≠ 3 := (fun hw => l4944 k h hw)
    have s3059 : (v k 216 796) ≠ 2 := (fun hw => l3059 k hw a1 s4987)
    have s3056 : (v k 216 796) ≠ 1 := (fun hw => l3056 k hw a1 s4987)
    have s848 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l848 k hw s3056 s3059 s4990)
    have s3769 : (v k 432 1592) ≠ 0 := (fun hw => l3769 k hw s848)
    have s3395 : (v k 324 1191) ≠ 0 := (fun hw => l3395 k hw a2)
    have s5077 : (v k 324 1192) ≠ 3 := (fun hw => l5077 k hw s3395)
    have s436 : (v k 108 397) ≠ 1 := (fun hw => l436 k a2 hw)
    have s3032 : (v k 216 794) ≠ 2 := (fun hw => l3032 k hw s5069 s436)
    have s3025 : (v k 216 794) ≠ 0 := (fun hw => l3025 k hw a2)
    have s3036 : (v k 216 794) ≠ 3 := (fun hw => l3036 k hw s5069 s436)
    have s834 : (v k 216 794) = 1 := Classical.byContradiction (fun hw => l834 k s3025 hw s3032 s3036)
    have s3040 : (v k 216 795) ≠ 1 := (fun hw => l3040 k hw s834)
    have s3045 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l3045 k a0 s3025 hw)
    have s4228 : (v k 648 2385) ≠ 2 := (fun hw => l4228 k hw a0)
    have s2262 : (v k 72 264) ≠ 0 := (fun hw => l2262 k s3045 hw)
    have s2699 : (v k 144 530) ≠ 0 := (fun hw => l2699 k hw s3045)
    have s5081 : (v k 162 595) ≠ 1 := (fun hw => l5081 k h hw a0 a1 a2)
    have s5079 : (v k 162 595) = 0 := Classical.byContradiction (fun hw => l5079 k s5081 hw)
    have s2770 : (v k 162 596) ≠ 0 := (fun hw => l2770 k hw s5079)
    have s3381 : (v k 324 1190) ≠ 0 := (fun hw => l3381 k hw s5079)
    have s3412 : (v k 324 1192) ≠ 1 := (fun hw => l3412 k hw s3395 s2770)
    have s3415 : (v k 324 1192) ≠ 2 := (fun hw => l3415 k hw s3395 s2770)
    have s5075 : (v k 432 1588) = 0 := Classical.byContradiction (fun hw => l5075 k h hw s3381 a2)
    have s3427 : (v k 324 1193) ≠ 2 := (fun hw => l3427 k hw s3412)
    have s3430 : (v k 324 1193) ≠ 3 := (fun hw => l3430 k hw s3412)
    have s1065 : (v k 324 1192) = 0 := Classical.byContradiction (fun hw => l1065 k hw s3412 s3415 s5077)
    have s3730 : (v k 432 1589) ≠ 0 := (fun hw => l3730 k hw s5075)
    have s3422 : (v k 324 1193) ≠ 0 := (fun hw => l3422 k hw s1065)
    have s4209 : (v k 648 2384) ≠ 0 := (fun hw => l4209 k hw s1065)
    have s3746 : (v k 432 1590) ≠ 1 := (fun hw => l3746 k hw s3730 a1 s2699)
    have s1072 : (v k 324 1193) = 1 := Classical.byContradiction (fun hw => l1072 k s3422 hw s3427 s3430)
    have s4233 : (v k 648 2385) ≠ 3 := (fun hw => l4233 k hw s4209 a1)
    have s3763 : (v k 432 1591) ≠ 2 := (fun hw => l3763 k hw s3746)
    have s5067 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l5067 k h s3040 hw s3381 s3395 s3025 s436 s3746 s2262)
    have s4239 : (v k 648 2386) ≠ 1 := (fun hw => l4239 k hw s1072)
    have s5076 : (v k 648 2388) = 1 := Classical.byContradiction (fun hw => l5076 k s2770 hw s4233 s4228 a1 s3395)
    have s3781 : (v k 432 1592) ≠ 3 := (fun hw => l3781 k hw s3763 s3059)
    have s3758 : (v k 432 1591) ≠ 0 := (fun hw => l3758 k hw s5067)
    have s4255 : (v k 648 2387) ≠ 2 := (fun hw => l4255 k hw s4239)
    have s4258 : (v k 648 2387) ≠ 3 := (fun hw => l4258 k hw s4239)
    have s4263 : (v k 648 2387) ≠ 1 := (fun hw => l4263 k s5076 hw)
    have s4866 : (v k 1296 4776) ≠ 1 := (fun hw => l4866 k hw s5076)
    have s4952 : (v k 432 1591) = 1 := Classical.byContradiction (fun hw => l4952 k hw s3758)
    have s1590 : (v k 648 2387) = 0 := Classical.byContradiction (fun hw => l1590 k hw s4263 s4255 s4258)
    have s3770 : (v k 432 1592) ≠ 1 := (fun hw => l3770 k hw s4952)
    have s4839 : (v k 1296 4774) ≠ 0 := (fun hw => l4839 k hw s1590)
    have s1303 : (v k 432 1592) = 2 := Classical.byContradiction (fun hw => l1303 k s3769 s3770 hw s3781)
    have s4854 : (v k 1296 4775) ≠ 1 := (fun hw => l4854 k hw s4839)
    have s4856 : (v k 1296 4775) ≠ 2 := (fun hw => l4856 k hw s4839)
    have s4871 : (v k 1296 4776) ≠ 2 := (fun hw => l4871 k hw s1303)
    have s1961 : (v k 1296 4775) = 0 := Classical.byContradiction (fun hw => l1961 k hw s4854 s4856 s4949)
    have s1968 : (v k 1296 4776) = 0 := Classical.byContradiction (fun hw => l1968 k hw s4866 s4871 s4944)
    exact l4862 k s1968 s1961

private theorem l5083 (k : Nat) (h : Excluded k) : ((v k 216 795) = 3) → ((v k 108 397) = 0) → False := by
    intro a0 a1
    have s5069 : (v k 216 793) ≠ 1 := (fun hw => l5069 k h hw)
    have s436 : (v k 108 397) ≠ 1 := (fun hw => l436 k a1 hw)
    have s3032 : (v k 216 794) ≠ 2 := (fun hw => l3032 k hw s5069 s436)
    have s3025 : (v k 216 794) ≠ 0 := (fun hw => l3025 k hw a1)
    have s3049 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l3049 k a0 s3025 hw)
    have s3051 : (v k 72 265) = 2 := Classical.byContradiction (fun hw => l3051 k a0 s3032 hw)
    exact l276 k s3049 s3051

private theorem l5084 (k : Nat) (h : Excluded k) : ((v k 216 795) ≠ 0) → ((v k 108 397) = 0) → False := by
    intro a0 a1
    have s5069 : (v k 216 793) ≠ 1 := (fun hw => l5069 k h hw)
    have s5083 : (v k 216 795) ≠ 3 := (fun hw => l5083 k h hw a1)
    have s436 : (v k 108 397) ≠ 1 := (fun hw => l436 k a1 hw)
    have s3032 : (v k 216 794) ≠ 2 := (fun hw => l3032 k hw s5069 s436)
    have s3025 : (v k 216 794) ≠ 0 := (fun hw => l3025 k hw a1)
    have s3036 : (v k 216 794) ≠ 3 := (fun hw => l3036 k hw s5069 s436)
    have s834 : (v k 216 794) = 1 := Classical.byContradiction (fun hw => l834 k s3025 hw s3032 s3036)
    have s3040 : (v k 216 795) ≠ 1 := (fun hw => l3040 k hw s834)
    have s5082 : (v k 216 795) ≠ 2 := (fun hw => l5082 k h hw a0 a1)
    exact l841 k a0 s3040 s5082 s5083

private theorem l5089 (k : Nat) : ((v k 324 1177) = 3) → False := by
    intro a0
    have s3321 : (v k 324 1176) = 0 := Classical.byContradiction (fun hw => l3321 k a0 hw)
    have s3323 : (v k 324 1176) = 2 := Classical.byContradiction (fun hw => l3323 k a0 hw)
    exact l1004 k s3321 s3323

private theorem l5090 (k : Nat) : ((v k 324 1178) = 0) → False := by
    intro a0
    have s5089 : (v k 324 1177) ≠ 3 := (fun hw => l5089 k hw)
    exact l5058 k a0 s5089

private theorem l5091 (k : Nat) : ((v k 144 518) ≠ 0) → ((v k 48 173) ≠ 0) → ((v k 144 519) ≠ 0) → False := by
    intro a0 a1 a2
    have s2622 : (v k 144 519) ≠ 1 := (fun hw => l2622 k hw a0 a1)
    have s2625 : (v k 144 519) ≠ 2 := (fun hw => l2625 k hw a0 a1)
    have s2629 : (v k 144 519) ≠ 3 := (fun hw => l2629 k hw a0 a1)
    exact l512 k a2 s2622 s2625 s2629

private theorem l5097 (k : Nat) : ((v k 324 1166) ≠ 0) → ((v k 648 2332) ≠ 0) → ((v k 648 2331) ≠ 0) → False := by
    intro a0 a1 a2
    have s3936 : (v k 648 2332) ≠ 1 := (fun hw => l3936 k hw a2 a0)
    have s3939 : (v k 648 2332) ≠ 2 := (fun hw => l3939 k hw a2 a0)
    have s3943 : (v k 648 2332) ≠ 3 := (fun hw => l3943 k hw a2 a0)
    exact l1408 k a1 s3936 s3939 s3943

private theorem l5098 (k : Nat) (h : Excluded k) : ((v k 648 2345) ≠ 0) → ((v k 1296 4692) ≠ 2) → ((v k 648 2346) ≠ 1) → ((v k 1296 4689) ≠ 0) → ((v k 108 391) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4940 : (v k 1296 4692) ≠ 3 := (fun hw => l4940 k h hw)
    have s4964 : (v k 1296 4691) ≠ 3 := (fun hw => l4964 k hw)
    have s3283 : (v k 324 1173) ≠ 0 := (fun hw => l3283 k hw a4)
    have s2945 : (v k 216 782) ≠ 0 := (fun hw => l2945 k hw a4)
    have s4036 : (v k 648 2346) ≠ 2 := (fun hw => l4036 k hw a0 s3283 s2945)
    have s4041 : (v k 648 2346) ≠ 3 := (fun hw => l4041 k hw a0 s3283 s2945)
    have s4579 : (v k 1296 4690) ≠ 2 := (fun hw => l4579 k hw a3 a0)
    have s4576 : (v k 1296 4690) ≠ 1 := (fun hw => l4576 k hw a3 a0)
    have s4583 : (v k 1296 4690) ≠ 3 := (fun hw => l4583 k hw a3 a0)
    have s1464 : (v k 648 2346) = 0 := Classical.byContradiction (fun hw => l1464 k hw a2 s4036 s4041)
    have s4591 : (v k 1296 4691) ≠ 2 := (fun hw => l4591 k hw s4576)
    have s1793 : (v k 1296 4690) = 0 := Classical.byContradiction (fun hw => l1793 k hw s4576 s4579 s4583)
    have s4597 : (v k 1296 4692) ≠ 0 := (fun hw => l4597 k hw s1464)
    have s4586 : (v k 1296 4691) ≠ 0 := (fun hw => l4586 k hw s1793)
    have s1807 : (v k 1296 4692) = 1 := Classical.byContradiction (fun hw => l1807 k s4597 hw a1 s4940)
    have s1800 : (v k 1296 4691) = 1 := Classical.byContradiction (fun hw => l1800 k s4586 hw s4591 s4964)
    exact l4599 k s1807 s1800

private theorem l5099 (k : Nat) : ((v k 324 1172) ≠ 0) → ((v k 648 2344) ≠ 2) → ((v k 648 2343) ≠ 0) → ((v k 648 2344) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4006 : (v k 648 2344) ≠ 1 := (fun hw => l4006 k hw a2 a0)
    have s4013 : (v k 648 2344) ≠ 3 := (fun hw => l4013 k hw a2 a0)
    exact l1450 k a3 s4006 a1 s4013

private theorem l5100 (k : Nat) : ((v k 324 1171) = 2) → False := by
    intro a0
    have s3262 : (v k 324 1170) = 0 := Classical.byContradiction (fun hw => l3262 k a0 hw)
    have s3263 : (v k 324 1170) = 1 := Classical.byContradiction (fun hw => l3263 k a0 hw)
    exact l968 k s3262 s3263

private theorem l5103 (k : Nat) : ((v k 162 582) ≠ 0) → ((v k 162 583) ≠ 0) → False := by
    intro a0 a1
    have s5027 : (v k 162 583) ≠ 2 := (fun hw => l5027 k hw)
    have s2724 : (v k 162 583) ≠ 1 := (fun hw => l2724 k hw a0)
    have s2729 : (v k 162 583) ≠ 3 := (fun hw => l2729 k hw a0)
    exact l603 k a1 s2724 s5027 s2729

private theorem l5104 (k : Nat) : ((v k 324 1166) = 0) → False := by
    intro a0
    have s5026 : (v k 324 1165) ≠ 2 := (fun hw => l5026 k hw)
    have s3188 : (v k 324 1165) ≠ 0 := (fun hw => l3188 k a0 hw)
    have s3189 : (v k 162 583) ≠ 0 := (fun hw => l3189 k a0 hw)
    have s5103 : (v k 162 582) = 0 := Classical.byContradiction (fun hw => l5103 k hw s3189)
    have s3161 : (v k 324 1164) ≠ 0 := (fun hw => l3161 k hw s5103)
    have s3180 : (v k 324 1165) ≠ 1 := (fun hw => l3180 k hw s3161)
    have s3185 : (v k 324 1165) ≠ 3 := (fun hw => l3185 k hw s3161)
    exact l932 k s3188 s3180 s5026 s3185

private theorem l5105 (k : Nat) : ((v k 72 259) ≠ 0) → ((v k 216 777) ≠ 0) → False := by
    intro a0 a1
    have s5035 : (v k 216 775) ≠ 3 := (fun hw => l5035 k hw)
    have s5037 : (v k 72 259) = 1 := Classical.byContradiction (fun hw => l5037 k a0 hw)
    have s2212 : (v k 72 258) = 0 := Classical.byContradiction (fun hw => l2212 k s5037 hw)
    have s2909 : (v k 216 777) ≠ 1 := (fun hw => l2909 k hw s5037)
    have s2866 : (v k 216 774) ≠ 0 := (fun hw => l2866 k hw s2212)
    have s2884 : (v k 216 775) ≠ 1 := (fun hw => l2884 k hw s2866)
    have s2886 : (v k 216 775) ≠ 2 := (fun hw => l2886 k hw s2866)
    have s743 : (v k 216 775) = 0 := Classical.byContradiction (fun hw => l743 k hw s2884 s2886 s5035)
    have s2892 : (v k 216 776) ≠ 0 := (fun hw => l2892 k hw s743)
    have s2913 : (v k 216 777) ≠ 2 := (fun hw => l2913 k hw s2892 a0)
    have s2917 : (v k 216 777) ≠ 3 := (fun hw => l2917 k hw s2892 a0)
    exact l757 k a1 s2909 s2913 s2917

private theorem l5109 (k : Nat) : ((v k 324 1168) ≠ 0) → ((v k 324 1169) ≠ 0) → False := by
    intro a0 a1
    have s3232 : (v k 324 1169) ≠ 1 := (fun hw => l3232 k hw a0)
    have s3234 : (v k 324 1169) ≠ 2 := (fun hw => l3234 k hw a0)
    have s3237 : (v k 324 1169) ≠ 3 := (fun hw => l3237 k hw a0)
    exact l960 k a1 s3232 s3234 s3237

private theorem l5111 (k : Nat) (h : Excluded k) : ((v k 648 2310) = 0) → ((v k 1296 4620) ≠ 2) → ((v k 1296 4617) ≠ 0) → False := by
    intro a0 a1 a2
    have s4936 : (v k 1296 4620) ≠ 3 := (fun hw => l4936 k h hw)
    have s4978 : (v k 1296 4619) ≠ 3 := (fun hw => l4978 k hw)
    have s3862 : (v k 648 2309) ≠ 0 := (fun hw => l3862 k a0 hw)
    have s4373 : (v k 1296 4620) ≠ 0 := (fun hw => l4373 k hw a0)
    have s4355 : (v k 1296 4618) ≠ 2 := (fun hw => l4355 k hw a2 s3862)
    have s4352 : (v k 1296 4618) ≠ 1 := (fun hw => l4352 k hw a2 s3862)
    have s4359 : (v k 1296 4618) ≠ 3 := (fun hw => l4359 k hw a2 s3862)
    have s1667 : (v k 1296 4620) = 1 := Classical.byContradiction (fun hw => l1667 k s4373 hw a1 s4936)
    have s1653 : (v k 1296 4618) = 0 := Classical.byContradiction (fun hw => l1653 k hw s4352 s4355 s4359)
    have s4367 : (v k 1296 4619) ≠ 2 := (fun hw => l4367 k hw s4352)
    have s4375 : (v k 1296 4619) ≠ 1 := (fun hw => l4375 k s1667 hw)
    have s4362 : (v k 1296 4619) ≠ 0 := (fun hw => l4362 k hw s1653)
    exact l1660 k s4362 s4375 s4367 s4978

private theorem l5112 (k : Nat) : ((v k 648 2309) ≠ 0) → ((v k 648 2310) ≠ 0) → ((v k 648 2310) ≠ 1) → ((v k 324 1155) ≠ 0) → ((v k 216 770) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s3872 : (v k 648 2310) ≠ 2 := (fun hw => l3872 k hw a0 a3 a4)
    have s3877 : (v k 648 2310) ≠ 3 := (fun hw => l3877 k hw a0 a3 a4)
    exact l1366 k a1 a2 s3872 s3877

private theorem l5114 (k : Nat) : ((v k 216 769) = 3) → False := by
    intro a0
    have s2833 : (v k 216 768) = 0 := Classical.byContradiction (fun hw => l2833 k a0 hw)
    have s2835 : (v k 216 768) = 2 := Classical.byContradiction (fun hw => l2835 k a0 hw)
    exact l703 k s2833 s2835

private theorem l5116 (k : Nat) : ((v k 216 766) ≠ 0) → ((v k 216 767) ≠ 0) → False := by
    intro a0 a1
    have s2800 : (v k 216 767) ≠ 1 := (fun hw => l2800 k hw a0)
    have s2802 : (v k 216 767) ≠ 2 := (fun hw => l2802 k hw a0)
    have s2805 : (v k 216 767) ≠ 3 := (fun hw => l2805 k hw a0)
    exact l694 k a1 s2800 s2802 s2805

private theorem l5117 (k : Nat) : ((v k 54 192) ≠ 0) → ((v k 36 128) ≠ 0) → ((v k 216 768) = 0) → False := by
    intro a0 a1 a2
    have s2808 : (v k 216 767) ≠ 0 := (fun hw => l2808 k a2 hw)
    have s5116 : (v k 216 766) = 0 := Classical.byContradiction (fun hw => l5116 k hw s2808)
    have s2785 : (v k 108 383) ≠ 0 := (fun hw => l2785 k s5116 hw)
    have s2809 : (v k 108 384) ≠ 0 := (fun hw => l2809 k a2 hw)
    have s2372 : (v k 108 384) ≠ 1 := (fun hw => l2372 k hw s2785 a0 a1)
    have s2376 : (v k 108 384) ≠ 2 := (fun hw => l2376 k hw s2785 a0 a1)
    have s2381 : (v k 108 384) ≠ 3 := (fun hw => l2381 k hw s2785 a0 a1)
    exact l351 k s2809 s2372 s2376 s2381

private theorem l5118 (k : Nat) (h : Excluded k) : ((v k 216 798) = 0) → False := by
    intro a0
    have s4983 : (v k 648 2395) ≠ 3 := (fun hw => l4983 k hw)
    have s4946 : (v k 1296 4793) ≠ 3 := (fun hw => l4946 k hw)
    have s4945 : (v k 1296 4794) ≠ 3 := (fun hw => l4945 k h hw)
    have s863 : (v k 216 798) ≠ 1 := (fun hw => l863 k a0 hw)
    have s3094 : (v k 216 799) ≠ 0 := (fun hw => l3094 k hw a0)
    have s3783 : (v k 432 1596) ≠ 0 := (fun hw => l3783 k hw a0)
    have s4280 : (v k 648 2394) ≠ 0 := (fun hw => l4280 k hw a0)
    have s3099 : (v k 216 799) ≠ 2 := (fun hw => l3099 k hw s863)
    have s3102 : (v k 216 799) ≠ 3 := (fun hw => l3102 k hw s863)
    have s869 : (v k 216 799) = 1 := Classical.byContradiction (fun hw => l869 k s3094 hw s3099 s3102)
    have s3802 : (v k 432 1597) ≠ 1 := (fun hw => l3802 k hw s3783)
    have s3804 : (v k 432 1597) ≠ 2 := (fun hw => l3804 k hw s3783)
    have s4298 : (v k 648 2395) ≠ 1 := (fun hw => l4298 k hw s4280)
    have s4300 : (v k 648 2395) ≠ 2 := (fun hw => l4300 k hw s4280)
    have s3813 : (v k 432 1598) ≠ 1 := (fun hw => l3813 k hw s869)
    have s4323 : (v k 648 2397) ≠ 1 := (fun hw => l4323 k hw s869)
    have s4992 : (v k 432 1597) = 0 := Classical.byContradiction (fun hw => l4992 k hw s3802)
    have s3823 : (v k 432 1598) ≠ 3 := (fun hw => l3823 k hw s3804 s3099)
    have s1618 : (v k 648 2395) = 0 := Classical.byContradiction (fun hw => l1618 k hw s4298 s4300 s4983)
    have s3810 : (v k 432 1598) ≠ 0 := (fun hw => l3810 k hw s4992)
    have s4881 : (v k 1296 4791) ≠ 0 := (fun hw => l4881 k hw s4992)
    have s4306 : (v k 648 2396) ≠ 0 := (fun hw => l4306 k hw s1618)
    have s1331 : (v k 432 1598) = 2 := Classical.byContradiction (fun hw => l1331 k s3810 s3813 hw s3823)
    have s4898 : (v k 1296 4792) ≠ 1 := (fun hw => l4898 k hw s4881 s4306)
    have s4901 : (v k 1296 4792) ≠ 2 := (fun hw => l4901 k hw s4881 s4306)
    have s4905 : (v k 1296 4792) ≠ 3 := (fun hw => l4905 k hw s4881 s4306)
    have s4327 : (v k 648 2397) ≠ 2 := (fun hw => l4327 k hw s4306 s3094)
    have s4331 : (v k 648 2397) ≠ 3 := (fun hw => l4331 k hw s4306 s3094)
    have s4927 : (v k 1296 4794) ≠ 2 := (fun hw => l4927 k hw s1331)
    have s4913 : (v k 1296 4793) ≠ 2 := (fun hw => l4913 k hw s4898)
    have s1989 : (v k 1296 4792) = 0 := Classical.byContradiction (fun hw => l1989 k hw s4898 s4901 s4905)
    have s1632 : (v k 648 2397) = 0 := Classical.byContradiction (fun hw => l1632 k hw s4323 s4327 s4331)
    have s4908 : (v k 1296 4793) ≠ 0 := (fun hw => l4908 k hw s1989)
    have s4919 : (v k 1296 4794) ≠ 0 := (fun hw => l4919 k hw s1632)
    have s1996 : (v k 1296 4793) = 1 := Classical.byContradiction (fun hw => l1996 k s4908 hw s4913 s4946)
    have s2003 : (v k 1296 4794) = 1 := Classical.byContradiction (fun hw => l2003 k s4919 hw s4927 s4945)
    exact l4921 k s2003 s1996

private theorem l5125 (k : Nat) (h : Excluded k) : ((v k 216 795) ≠ 0) → False := by
    intro a0
    have s4987 : (v k 108 398) ≠ 0 := (fun hw => l4987 k hw)
    have s5118 : (v k 216 798) ≠ 0 := (fun hw => l5118 k h hw)
    have s3056 : (v k 216 796) ≠ 1 := (fun hw => l3056 k hw a0 s4987)
    have s5084 : (v k 108 397) ≠ 0 := (fun hw => l5084 k h a0 hw)
    exact l4989 k s5084 s3056 s5118

private theorem l5129 (k : Nat) (h : Excluded k) : ((v k 72 265) = 0) → False := by
    intro a0
    have s5125 : (v k 216 795) = 0 := Classical.byContradiction (fun hw => l5125 k h hw)
    exact l3039 k s5125 a0

private theorem l5133 (k : Nat) (h : Excluded k) : ((v k 72 265) ≠ 1) → False := by
    intro a0
    have s5129 : (v k 72 265) ≠ 0 := (fun hw => l5129 k h hw)
    exact l5015 k a0 s5129

private theorem l5144 (k : Nat) (h : Excluded k) : ((v k 72 264) ≠ 0) → False := by
    intro a0
    have s5133 : (v k 72 265) = 1 := Classical.byContradiction (fun hw => l5133 k h hw)
    exact l2264 k s5133 a0

private theorem l5151 (k : Nat) (h : Excluded k) : ((v k 72 263) = 0) → False := by
    intro a0
    have s5144 : (v k 72 264) = 0 := Classical.byContradiction (fun hw => l5144 k h hw)
    exact l2244 k s5144 a0

private theorem l5156 (k : Nat) (h : Excluded k) : ((v k 72 262) ≠ 0) → False := by
    intro a0
    have s5151 : (v k 72 263) ≠ 0 := (fun hw => l5151 k h hw)
    exact l5017 k a0 s5151

private theorem l5160 (k : Nat) (h : Excluded k) : ((v k 72 262) = 1) → False := by
    intro a0
    have s5156 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l5156 k h hw)
    exact l254 k s5156 a0

private theorem l5161 (k : Nat) (h : Excluded k) : ((v k 72 262) = 2) → False := by
    intro a0
    have s5156 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l5156 k h hw)
    exact l255 k s5156 a0

private theorem l5163 (k : Nat) (h : Excluded k) : ((v k 72 261) = 0) → False := by
    intro a0
    have s5156 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l5156 k h hw)
    exact l2220 k s5156 a0

private theorem l5164 (k : Nat) (h : Excluded k) : ((v k 36 131) = 0) → False := by
    intro a0
    have s5156 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l5156 k h hw)
    exact l2221 k s5156 a0

private theorem l5166 (k : Nat) (h : Excluded k) : ((v k 216 786) = 0) → False := by
    intro a0
    have s5156 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l5156 k h hw)
    exact l2998 k a0 s5156

private theorem l5171 (k : Nat) (h : Excluded k) : ((v k 36 130) ≠ 0) → False := by
    intro a0
    have s5164 : (v k 36 131) ≠ 0 := (fun hw => l5164 k h hw)
    exact l5045 k a0 s5164

private theorem l5172 (k : Nat) (h : Excluded k) : ((v k 108 393) = 2) → False := by
    intro a0
    have s5164 : (v k 36 131) ≠ 0 := (fun hw => l5164 k h hw)
    exact l5060 k s5164 a0

private theorem l5177 (k : Nat) (h : Excluded k) : ((v k 36 130) = 1) → False := by
    intro a0
    have s5171 : (v k 36 130) = 0 := Classical.byContradiction (fun hw => l5171 k h hw)
    exact l79 k s5171 a0

private theorem l5180 (k : Nat) (h : Excluded k) : ((v k 36 129) = 0) → False := by
    intro a0
    have s5171 : (v k 36 130) = 0 := Classical.byContradiction (fun hw => l5171 k h hw)
    exact l2072 k s5171 a0

private theorem l5181 (k : Nat) (h : Excluded k) : ((v k 18 65) = 0) → False := by
    intro a0
    have s5171 : (v k 36 130) = 0 := Classical.byContradiction (fun hw => l5171 k h hw)
    exact l2073 k s5171 a0

private theorem l5182 (k : Nat) (h : Excluded k) : ((v k 108 390) = 0) → False := by
    intro a0
    have s5171 : (v k 36 130) = 0 := Classical.byContradiction (fun hw => l5171 k h hw)
    exact l2424 k a0 s5171

private theorem l5183 (k : Nat) (h : Excluded k) : ((v k 216 786) = 3) → False := by
    intro a0
    have s5172 : (v k 108 393) ≠ 2 := (fun hw => l5172 k h hw)
    have s5161 : (v k 72 262) ≠ 2 := (fun hw => l5161 k h hw)
    have s5001 : (v k 216 785) ≠ 2 := (fun hw => l5001 k hw)
    exact l3013 k a0 s5001 s5172 s5161

private theorem l5185 (k : Nat) (h : Excluded k) : ((v k 36 131) = 2) → False := by
    intro a0
    have s5177 : (v k 36 130) ≠ 1 := (fun hw => l5177 k h hw)
    exact l2091 k a0 s5177

private theorem l5186 (k : Nat) (h : Excluded k) : ((v k 36 131) = 3) → False := by
    intro a0
    have s5177 : (v k 36 130) ≠ 1 := (fun hw => l5177 k h hw)
    exact l2094 k a0 s5177

private theorem l5187 (k : Nat) (h : Excluded k) : ((v k 18 64) ≠ 0) → False := by
    intro a0
    have s5181 : (v k 18 65) ≠ 0 := (fun hw => l5181 k h hw)
    exact l5046 k a0 s5181

private theorem l5188 (k : Nat) (h : Excluded k) : ((v k 108 391) = 1) → False := by
    intro a0
    have s5182 : (v k 108 390) ≠ 0 := (fun hw => l5182 k h hw)
    exact l2442 k a0 s5182

private theorem l5189 (k : Nat) (h : Excluded k) : ((v k 36 131) ≠ 1) → False := by
    intro a0
    have s5186 : (v k 36 131) ≠ 3 := (fun hw => l5186 k h hw)
    have s5185 : (v k 36 131) ≠ 2 := (fun hw => l5185 k h hw)
    have s5164 : (v k 36 131) ≠ 0 := (fun hw => l5164 k h hw)
    exact l85 k s5164 a0 s5185 s5186

private theorem l5190 (k : Nat) (h : Excluded k) : ((v k 18 64) = 1) → False := by
    intro a0
    have s5187 : (v k 18 64) = 0 := Classical.byContradiction (fun hw => l5187 k h hw)
    exact l9 k s5187 a0

private theorem l5193 (k : Nat) (h : Excluded k) : ((v k 36 128) = 0) → False := by
    intro a0
    have s5187 : (v k 18 64) = 0 := Classical.byContradiction (fun hw => l5187 k h hw)
    exact l2045 k a0 s5187

private theorem l5194 (k : Nat) (h : Excluded k) : ((v k 54 192) = 0) → False := by
    intro a0
    have s5187 : (v k 18 64) = 0 := Classical.byContradiction (fun hw => l5187 k h hw)
    exact l2132 k a0 s5187

private theorem l5195 (k : Nat) (h : Excluded k) : ((v k 36 128) = 3) → False := by
    intro a0
    have s5187 : (v k 18 64) = 0 := Classical.byContradiction (fun hw => l5187 k h hw)
    exact l5047 k a0 s5187

private theorem l5197 (k : Nat) (h : Excluded k) : ((v k 108 391) ≠ 0) → False := by
    intro a0
    have s5188 : (v k 108 391) ≠ 1 := (fun hw => l5188 k h hw)
    have s5062 : (v k 108 391) ≠ 2 := (fun hw => l5062 k hw)
    have s5061 : (v k 108 391) ≠ 3 := (fun hw => l5061 k hw)
    exact l400 k a0 s5188 s5062 s5061

private theorem l5198 (k : Nat) (h : Excluded k) : ((v k 108 393) = 1) → False := by
    intro a0
    have s5189 : (v k 36 131) = 1 := Classical.byContradiction (fun hw => l5189 k h hw)
    exact l2467 k a0 s5189

private theorem l5201 (k : Nat) (h : Excluded k) : ((v k 54 193) = 1) → False := by
    intro a0
    have s5194 : (v k 54 192) ≠ 0 := (fun hw => l5194 k h hw)
    exact l2150 k a0 s5194

private theorem l5202 (k : Nat) (h : Excluded k) : ((v k 54 193) = 2) → False := by
    intro a0
    have s5194 : (v k 54 192) ≠ 0 := (fun hw => l5194 k h hw)
    exact l2152 k a0 s5194

private theorem l5203 (k : Nat) (h : Excluded k) : ((v k 54 193) = 3) → False := by
    intro a0
    have s5194 : (v k 54 192) ≠ 0 := (fun hw => l5194 k h hw)
    exact l2155 k a0 s5194

private theorem l5204 (k : Nat) (h : Excluded k) : ((v k 216 768) = 0) → False := by
    intro a0
    have s5194 : (v k 54 192) ≠ 0 := (fun hw => l5194 k h hw)
    have s5193 : (v k 36 128) ≠ 0 := (fun hw => l5193 k h hw)
    exact l5117 k s5194 s5193 a0

private theorem l5205 (k : Nat) (h : Excluded k) : ((v k 108 392) = 0) → False := by
    intro a0
    have s5197 : (v k 108 391) = 0 := Classical.byContradiction (fun hw => l5197 k h hw)
    exact l2450 k a0 s5197

private theorem l5206 (k : Nat) (h : Excluded k) : ((v k 216 782) = 0) → False := by
    intro a0
    have s5197 : (v k 108 391) = 0 := Classical.byContradiction (fun hw => l5197 k h hw)
    exact l2945 k a0 s5197

private theorem l5207 (k : Nat) (h : Excluded k) : ((v k 324 1173) = 0) → False := by
    intro a0
    have s5197 : (v k 108 391) = 0 := Classical.byContradiction (fun hw => l5197 k h hw)
    exact l3283 k a0 s5197

private theorem l5209 (k : Nat) (h : Excluded k) : ((v k 54 193) ≠ 0) → False := by
    intro a0
    have s5201 : (v k 54 193) ≠ 1 := (fun hw => l5201 k h hw)
    have s5202 : (v k 54 193) ≠ 2 := (fun hw => l5202 k h hw)
    have s5203 : (v k 54 193) ≠ 3 := (fun hw => l5203 k h hw)
    exact l169 k a0 s5201 s5202 s5203

private theorem l5210 (k : Nat) (h : Excluded k) : ((v k 216 769) = 1) → False := by
    intro a0
    have s5204 : (v k 216 768) ≠ 0 := (fun hw => l5204 k h hw)
    exact l2828 k a0 s5204

private theorem l5211 (k : Nat) (h : Excluded k) : ((v k 108 393) = 3) → False := by
    intro a0
    have s5205 : (v k 108 392) ≠ 0 := (fun hw => l5205 k h hw)
    have s5164 : (v k 36 131) ≠ 0 := (fun hw => l5164 k h hw)
    exact l2475 k a0 s5205 s5164

private theorem l5213 (k : Nat) (h : Excluded k) : ((v k 216 783) = 2) → False := by
    intro a0
    have s5206 : (v k 216 782) ≠ 0 := (fun hw => l5206 k h hw)
    have s5163 : (v k 72 261) ≠ 0 := (fun hw => l5163 k h hw)
    exact l2965 k a0 s5206 s5163

private theorem l5215 (k : Nat) (h : Excluded k) : ((v k 108 386) = 0) → False := by
    intro a0
    have s5209 : (v k 54 193) = 0 := Classical.byContradiction (fun hw => l5209 k h hw)
    exact l2395 k a0 s5209

private theorem l5217 (k : Nat) (h : Excluded k) : ((v k 216 769) ≠ 0) → False := by
    intro a0
    have s5210 : (v k 216 769) ≠ 1 := (fun hw => l5210 k h hw)
    have s5011 : (v k 216 769) ≠ 2 := (fun hw => l5011 k hw)
    have s5114 : (v k 216 769) ≠ 3 := (fun hw => l5114 k hw)
    exact l708 k a0 s5210 s5011 s5114

private theorem l5218 (k : Nat) (h : Excluded k) : ((v k 108 393) ≠ 0) → False := by
    intro a0
    have s5211 : (v k 108 393) ≠ 3 := (fun hw => l5211 k h hw)
    have s5198 : (v k 108 393) ≠ 1 := (fun hw => l5198 k h hw)
    have s5172 : (v k 108 393) ≠ 2 := (fun hw => l5172 k h hw)
    exact l414 k a0 s5198 s5172 s5211

private theorem l5219 (k : Nat) (h : Excluded k) : ((v k 216 783) ≠ 0) → False := by
    intro a0
    have s5213 : (v k 216 783) ≠ 2 := (fun hw => l5213 k h hw)
    have s5206 : (v k 216 782) ≠ 0 := (fun hw => l5206 k h hw)
    have s5163 : (v k 72 261) ≠ 0 := (fun hw => l5163 k h hw)
    exact l5013 k s5163 s5213 s5206 a0

private theorem l5220 (k : Nat) (h : Excluded k) : ((v k 108 387) = 1) → False := by
    intro a0
    have s5215 : (v k 108 386) ≠ 0 := (fun hw => l5215 k h hw)
    have s5180 : (v k 36 129) ≠ 0 := (fun hw => l5180 k h hw)
    exact l2412 k a0 s5215 s5180

private theorem l5221 (k : Nat) (h : Excluded k) : ((v k 108 387) = 2) → False := by
    intro a0
    have s5215 : (v k 108 386) ≠ 0 := (fun hw => l5215 k h hw)
    have s5180 : (v k 36 129) ≠ 0 := (fun hw => l5180 k h hw)
    exact l2415 k a0 s5215 s5180

private theorem l5222 (k : Nat) (h : Excluded k) : ((v k 108 387) = 3) → False := by
    intro a0
    have s5215 : (v k 108 386) ≠ 0 := (fun hw => l5215 k h hw)
    have s5180 : (v k 36 129) ≠ 0 := (fun hw => l5180 k h hw)
    exact l2419 k a0 s5215 s5180

private theorem l5223 (k : Nat) (h : Excluded k) : ((v k 216 770) = 0) → False := by
    intro a0
    have s5217 : (v k 216 769) = 0 := Classical.byContradiction (fun hw => l5217 k h hw)
    exact l2836 k a0 s5217

private theorem l5224 (k : Nat) (h : Excluded k) : ((v k 432 1538) = 0) → False := by
    intro a0
    have s5217 : (v k 216 769) = 0 := Classical.byContradiction (fun hw => l5217 k h hw)
    exact l3451 k a0 s5217

private theorem l5225 (k : Nat) (h : Excluded k) : ((v k 648 2307) = 0) → False := by
    intro a0
    have s5217 : (v k 216 769) = 0 := Classical.byContradiction (fun hw => l5217 k h hw)
    exact l3825 k a0 s5217

private theorem l5227 (k : Nat) (h : Excluded k) : ((v k 216 784) = 0) → False := by
    intro a0
    have s5219 : (v k 216 783) = 0 := Classical.byContradiction (fun hw => l5219 k h hw)
    exact l2972 k a0 s5219

private theorem l5228 (k : Nat) (h : Excluded k) : ((v k 108 387) ≠ 0) → False := by
    intro a0
    have s5220 : (v k 108 387) ≠ 1 := (fun hw => l5220 k h hw)
    have s5221 : (v k 108 387) ≠ 2 := (fun hw => l5221 k h hw)
    have s5222 : (v k 108 387) ≠ 3 := (fun hw => l5222 k h hw)
    exact l372 k a0 s5220 s5221 s5222

private theorem l5229 (k : Nat) (h : Excluded k) : ((v k 216 785) = 1) → False := by
    intro a0
    have s5227 : (v k 216 784) ≠ 0 := (fun hw => l5227 k h hw)
    exact l2988 k a0 s5227

private theorem l5230 (k : Nat) (h : Excluded k) : ((v k 216 774) = 0) → False := by
    intro a0
    have s5228 : (v k 108 387) = 0 := Classical.byContradiction (fun hw => l5228 k h hw)
    exact l2865 k a0 s5228

private theorem l5232 (k : Nat) (h : Excluded k) : ((v k 216 786) = 2) → False := by
    intro a0
    have s5229 : (v k 216 785) ≠ 1 := (fun hw => l5229 k h hw)
    have s5160 : (v k 72 262) ≠ 1 := (fun hw => l5160 k h hw)
    have s5198 : (v k 108 393) ≠ 1 := (fun hw => l5198 k h hw)
    exact l3007 k a0 s5229 s5198 s5160

private theorem l5233 (k : Nat) (h : Excluded k) : ((v k 216 775) = 1) → False := by
    intro a0
    have s5230 : (v k 216 774) ≠ 0 := (fun hw => l5230 k h hw)
    exact l2884 k a0 s5230

private theorem l5234 (k : Nat) (h : Excluded k) : ((v k 216 775) = 2) → False := by
    intro a0
    have s5230 : (v k 216 774) ≠ 0 := (fun hw => l5230 k h hw)
    exact l2886 k a0 s5230

private theorem l5237 (k : Nat) (h : Excluded k) : ((v k 216 786) ≠ 1) → False := by
    intro a0
    have s5232 : (v k 216 786) ≠ 2 := (fun hw => l5232 k h hw)
    have s5166 : (v k 216 786) ≠ 0 := (fun hw => l5166 k h hw)
    have s5183 : (v k 216 786) ≠ 3 := (fun hw => l5183 k h hw)
    exact l813 k s5166 a0 s5232 s5183

private theorem l5238 (k : Nat) (h : Excluded k) : ((v k 216 775) ≠ 0) → False := by
    intro a0
    have s5234 : (v k 216 775) ≠ 2 := (fun hw => l5234 k h hw)
    have s5233 : (v k 216 775) ≠ 1 := (fun hw => l5233 k h hw)
    have s5035 : (v k 216 775) ≠ 3 := (fun hw => l5035 k hw)
    exact l743 k a0 s5233 s5234 s5035

private theorem l5245 (k : Nat) (h : Excluded k) : ((v k 432 1572) = 1) → False := by
    intro a0
    have s5237 : (v k 216 786) = 1 := Classical.byContradiction (fun hw => l5237 k h hw)
    exact l3660 k a0 s5237

private theorem l5247 (k : Nat) (h : Excluded k) : ((v k 216 776) = 0) → False := by
    intro a0
    have s5238 : (v k 216 775) = 0 := Classical.byContradiction (fun hw => l5238 k h hw)
    exact l2892 k a0 s5238

private theorem l5252 (k : Nat) (h : Excluded k) : ((v k 144 524) ≠ 2) → False := by
    intro a0
    have s5245 : (v k 432 1572) ≠ 1 := (fun hw => l5245 k h hw)
    have s5156 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l5156 k h hw)
    have s5218 : (v k 108 393) = 0 := Classical.byContradiction (fun hw => l5218 k h hw)
    have s5213 : (v k 216 783) ≠ 2 := (fun hw => l5213 k h hw)
    have s5172 : (v k 108 393) ≠ 2 := (fun hw => l5172 k h hw)
    have s5206 : (v k 216 782) ≠ 0 := (fun hw => l5206 k h hw)
    have s5090 : (v k 324 1178) ≠ 0 := (fun hw => l5090 k hw)
    have s5198 : (v k 108 393) ≠ 1 := (fun hw => l5198 k h hw)
    have s5160 : (v k 72 262) ≠ 1 := (fun hw => l5160 k h hw)
    exact l5059 k h s5156 s5090 s5213 s5218 s5245 s5172 s5206 a0 s5198 s5160

private theorem l5259 (k : Nat) (h : Excluded k) : ((v k 144 523) ≠ 1) → False := by
    intro a0
    have s5252 : (v k 144 524) = 2 := Classical.byContradiction (fun hw => l5252 k h hw)
    have s5160 : (v k 72 262) ≠ 1 := (fun hw => l5160 k h hw)
    exact l2692 k s5252 a0 s5160

private theorem l5271 (k : Nat) (h : Excluded k) : ((v k 144 522) ≠ 0) → False := by
    intro a0
    have s5259 : (v k 144 523) = 1 := Classical.byContradiction (fun hw => l5259 k h hw)
    exact l2676 k s5259 a0

private theorem l5281 (k : Nat) (h : Excluded k) : ((v k 144 521) = 0) → False := by
    intro a0
    have s5271 : (v k 144 522) = 0 := Classical.byContradiction (fun hw => l5271 k h hw)
    exact l2656 k s5271 a0

private theorem l5284 (k : Nat) (h : Excluded k) : ((v k 144 520) = 1) → False := by
    intro a0
    have s5281 : (v k 144 521) ≠ 0 := (fun hw => l5281 k h hw)
    exact l5019 k a0 s5281

private theorem l5285 (k : Nat) (h : Excluded k) : ((v k 144 521) = 2) → False := by
    intro a0
    have s5284 : (v k 144 520) ≠ 1 := (fun hw => l5284 k h hw)
    exact l2651 k a0 s5284

private theorem l5286 (k : Nat) (h : Excluded k) : ((v k 144 521) = 3) → False := by
    intro a0
    have s5284 : (v k 144 520) ≠ 1 := (fun hw => l5284 k h hw)
    exact l2654 k a0 s5284

private theorem l5287 (k : Nat) (h : Excluded k) : ((v k 144 521) ≠ 1) → False := by
    intro a0
    have s5285 : (v k 144 521) ≠ 2 := (fun hw => l5285 k h hw)
    have s5281 : (v k 144 521) ≠ 0 := (fun hw => l5281 k h hw)
    have s5286 : (v k 144 521) ≠ 3 := (fun hw => l5286 k h hw)
    exact l526 k s5281 a0 s5285 s5286

private theorem l5288 (k : Nat) (h : Excluded k) : ((v k 144 520) ≠ 0) → False := by
    intro a0
    have s5287 : (v k 144 521) = 1 := Classical.byContradiction (fun hw => l5287 k h hw)
    exact l2648 k s5287 a0

private theorem l5289 (k : Nat) (h : Excluded k) : ((v k 432 1563) = 1) → False := by
    intro a0
    have s5287 : (v k 144 521) = 1 := Classical.byContradiction (fun hw => l5287 k h hw)
    exact l3607 k a0 s5287

private theorem l5292 (k : Nat) (h : Excluded k) : ((v k 144 519) = 0) → False := by
    intro a0
    have s5288 : (v k 144 520) = 0 := Classical.byContradiction (fun hw => l5288 k h hw)
    exact l2632 k s5288 a0

private theorem l5294 (k : Nat) (h : Excluded k) : ((v k 432 1560) = 0) → False := by
    intro a0
    have s5288 : (v k 144 520) = 0 := Classical.byContradiction (fun hw => l5288 k h hw)
    exact l3564 k a0 s5288

private theorem l5295 (k : Nat) (h : Excluded k) : ((v k 432 1561) = 1) → False := by
    intro a0
    have s5294 : (v k 432 1560) ≠ 0 := (fun hw => l5294 k h hw)
    exact l3582 k a0 s5294

private theorem l5296 (k : Nat) (h : Excluded k) : ((v k 432 1561) = 2) → False := by
    intro a0
    have s5294 : (v k 432 1560) ≠ 0 := (fun hw => l5294 k h hw)
    exact l3584 k a0 s5294

private theorem l5297 (k : Nat) (h : Excluded k) : ((v k 432 1561) = 3) → False := by
    intro a0
    have s5294 : (v k 432 1560) ≠ 0 := (fun hw => l5294 k h hw)
    exact l3587 k a0 s5294

private theorem l5299 (k : Nat) (h : Excluded k) : ((v k 432 1561) ≠ 0) → False := by
    intro a0
    have s5295 : (v k 432 1561) ≠ 1 := (fun hw => l5295 k h hw)
    have s5296 : (v k 432 1561) ≠ 2 := (fun hw => l5296 k h hw)
    have s5297 : (v k 432 1561) ≠ 3 := (fun hw => l5297 k h hw)
    exact l1184 k a0 s5295 s5296 s5297

private theorem l5300 (k : Nat) (h : Excluded k) : ((v k 432 1562) = 0) → False := by
    intro a0
    have s5299 : (v k 432 1561) = 0 := Classical.byContradiction (fun hw => l5299 k h hw)
    exact l3590 k a0 s5299

private theorem l5301 (k : Nat) (h : Excluded k) : ((v k 1296 4683) = 0) → False := by
    intro a0
    have s5299 : (v k 432 1561) = 0 := Classical.byContradiction (fun hw => l5299 k h hw)
    exact l4503 k a0 s5299

private theorem l5302 (k : Nat) (h : Excluded k) : ((v k 432 1563) = 2) → False := by
    intro a0
    have s5300 : (v k 432 1562) ≠ 0 := (fun hw => l5300 k h hw)
    have s5281 : (v k 144 521) ≠ 0 := (fun hw => l5281 k h hw)
    exact l3611 k a0 s5300 s5281

private theorem l5303 (k : Nat) (h : Excluded k) : ((v k 432 1563) = 3) → False := by
    intro a0
    have s5300 : (v k 432 1562) ≠ 0 := (fun hw => l5300 k h hw)
    have s5281 : (v k 144 521) ≠ 0 := (fun hw => l5281 k h hw)
    exact l3615 k a0 s5300 s5281

private theorem l5304 (k : Nat) (h : Excluded k) : ((v k 432 1563) ≠ 0) → False := by
    intro a0
    have s5303 : (v k 432 1563) ≠ 3 := (fun hw => l5303 k h hw)
    have s5289 : (v k 432 1563) ≠ 1 := (fun hw => l5289 k h hw)
    have s5302 : (v k 432 1563) ≠ 2 := (fun hw => l5302 k h hw)
    exact l1198 k a0 s5289 s5302 s5303

private theorem l5305 (k : Nat) (h : Excluded k) : ((v k 432 1564) = 0) → False := by
    intro a0
    have s5304 : (v k 432 1563) = 0 := Classical.byContradiction (fun hw => l5304 k h hw)
    exact l3618 k a0 s5304

private theorem l5306 (k : Nat) (h : Excluded k) : ((v k 1296 4689) = 0) → False := by
    intro a0
    have s5304 : (v k 432 1563) = 0 := Classical.byContradiction (fun hw => l5304 k h hw)
    exact l4559 k a0 s5304

private theorem l5308 (k : Nat) (h : Excluded k) : ((v k 144 513) ≠ 0) → ((v k 432 1539) ≠ 1) → ((v k 432 1539) ≠ 0) → False := by
    intro a0 a1 a2
    have s5224 : (v k 432 1538) ≠ 0 := (fun hw => l5224 k h hw)
    have s3471 : (v k 432 1539) ≠ 2 := (fun hw => l3471 k hw s5224 a0)
    have s3475 : (v k 432 1539) ≠ 3 := (fun hw => l3475 k hw s5224 a0)
    exact l1114 k a2 a1 s3471 s3475

private theorem l5310 (k : Nat) : ((v k 24 86) ≠ 0) → ((v k 48 172) ≠ 0) → ((v k 48 171) ≠ 0) → False := by
    intro a0 a1 a2
    have s2110 : (v k 48 172) ≠ 1 := (fun hw => l2110 k hw a2 a0)
    have s2113 : (v k 48 172) ≠ 2 := (fun hw => l2113 k hw a2 a0)
    have s2117 : (v k 48 172) ≠ 3 := (fun hw => l2117 k hw a2 a0)
    exact l120 k a1 s2110 s2113 s2117

private theorem l5311 (k : Nat) (h : Excluded k) : ((v k 12 43) ≠ 0) → False := by
    intro a0
    have s5180 : (v k 36 129) ≠ 0 := (fun hw => l5180 k h hw)
    have s5193 : (v k 36 128) ≠ 0 := (fun hw => l5193 k h hw)
    have s2062 : (v k 36 129) ≠ 1 := (fun hw => l2062 k hw s5193 a0)
    have s2069 : (v k 36 129) ≠ 3 := (fun hw => l2069 k hw s5193 a0)
    have s71 : (v k 36 129) = 2 := Classical.byContradiction (fun hw => l71 k s5180 s2062 hw s2069)
    exact l2065 k s71 s5193 a0

private theorem l5315 (k : Nat) (h : Excluded k) : ((v k 24 86) = 0) → False := by
    intro a0
    have s5311 : (v k 12 43) = 0 := Classical.byContradiction (fun hw => l5311 k h hw)
    exact l2021 k a0 s5311

private theorem l5317 (k : Nat) (h : Excluded k) : ((v k 108 389) ≠ 1) → ((v k 432 1556) ≠ 2) → ((v k 144 518) = 0) → False := by
    intro a0 a1 a2
    have s5247 : (v k 216 776) ≠ 0 := (fun hw => l5247 k h hw)
    have s3522 : (v k 432 1554) ≠ 0 := (fun hw => l3522 k hw a2)
    have s3545 : (v k 432 1555) ≠ 3 := (fun hw => l3545 k hw s3522)
    have s3542 : (v k 432 1555) ≠ 2 := (fun hw => l3542 k hw s3522)
    have s3540 : (v k 432 1555) ≠ 1 := (fun hw => l3540 k hw s3522)
    have s1156 : (v k 432 1555) = 0 := Classical.byContradiction (fun hw => l1156 k hw s3540 s3542 s3545)
    have s3548 : (v k 432 1556) ≠ 0 := (fun hw => l3548 k hw s1156)
    have s2605 : (v k 72 259) ≠ 0 := (fun hw => l2605 k a2 hw)
    have s5105 : (v k 216 777) = 0 := Classical.byContradiction (fun hw => l5105 k s2605 hw)
    have s2920 : (v k 216 778) ≠ 0 := (fun hw => l2920 k hw s5105)
    have s2910 : (v k 216 777) ≠ 1 := (fun hw => l2910 k hw s5247 s2605)
    have s2932 : (v k 216 778) ≠ 3 := (fun hw => l2932 k hw s2910 a0)
    have s2928 : (v k 216 778) ≠ 2 := (fun hw => l2928 k hw s2910 a0)
    have s3561 : (v k 432 1556) ≠ 3 := (fun hw => l3561 k hw s3542 s2928)
    have s764 : (v k 216 778) = 1 := Classical.byContradiction (fun hw => l764 k s2920 hw s2928 s2932)
    have s1163 : (v k 432 1556) = 1 := Classical.byContradiction (fun hw => l1163 k s3548 hw a1 s3561)
    exact l3551 k s1163 s764

private theorem l5318 (k : Nat) (h : Excluded k) : ((v k 324 1167) ≠ 0) → ((v k 144 518) = 0) → False := by
    intro a0 a1
    have s4969 : (v k 1296 4667) ≠ 3 := (fun hw => l4969 k hw)
    have s4938 : (v k 1296 4668) ≠ 3 := (fun hw => l4938 k h hw)
    have s5104 : (v k 324 1166) ≠ 0 := (fun hw => l5104 k hw)
    have s3522 : (v k 432 1554) ≠ 0 := (fun hw => l3522 k hw a1)
    have s3545 : (v k 432 1555) ≠ 3 := (fun hw => l3545 k hw s3522)
    have s3542 : (v k 432 1555) ≠ 2 := (fun hw => l3542 k hw s3522)
    have s3540 : (v k 432 1555) ≠ 1 := (fun hw => l3540 k hw s3522)
    have s1156 : (v k 432 1555) = 0 := Classical.byContradiction (fun hw => l1156 k hw s3540 s3542 s3545)
    have s4447 : (v k 1296 4665) ≠ 0 := (fun hw => l4447 k hw s1156)
    have s2605 : (v k 72 259) ≠ 0 := (fun hw => l2605 k a1 hw)
    have s5105 : (v k 216 777) = 0 := Classical.byContradiction (fun hw => l5105 k s2605 hw)
    have s3919 : (v k 648 2331) ≠ 0 := (fun hw => l3919 k hw s5105)
    have s5097 : (v k 648 2332) = 0 := Classical.byContradiction (fun hw => l5097 k s5104 hw s3919)
    have s3946 : (v k 648 2333) ≠ 0 := (fun hw => l3946 k hw s5097)
    have s4464 : (v k 1296 4666) ≠ 1 := (fun hw => l4464 k hw s4447 s3946)
    have s4479 : (v k 1296 4667) ≠ 2 := (fun hw => l4479 k hw s4464)
    have s4471 : (v k 1296 4666) ≠ 3 := (fun hw => l4471 k hw s4447 s3946)
    have s4467 : (v k 1296 4666) ≠ 2 := (fun hw => l4467 k hw s4447 s3946)
    have s1723 : (v k 1296 4666) = 0 := Classical.byContradiction (fun hw => l1723 k hw s4464 s4467 s4471)
    have s4474 : (v k 1296 4667) ≠ 0 := (fun hw => l4474 k hw s1723)
    have s1730 : (v k 1296 4667) = 1 := Classical.byContradiction (fun hw => l1730 k s4474 hw s4479 s4969)
    have s4487 : (v k 1296 4668) ≠ 1 := (fun hw => l4487 k hw s1730)
    have s3936 : (v k 648 2332) ≠ 1 := (fun hw => l3936 k hw s3919 s5104)
    have s3954 : (v k 648 2333) ≠ 3 := (fun hw => l3954 k hw s3936)
    have s3951 : (v k 648 2333) ≠ 2 := (fun hw => l3951 k hw s3936)
    have s1415 : (v k 648 2333) = 1 := Classical.byContradiction (fun hw => l1415 k s3946 hw s3951 s3954)
    have s3959 : (v k 648 2334) ≠ 1 := (fun hw => l3959 k hw s1415)
    have s2920 : (v k 216 778) ≠ 0 := (fun hw => l2920 k hw s5105)
    have s3966 : (v k 648 2334) ≠ 2 := (fun hw => l3966 k hw s3946 a0 s2920)
    have s3971 : (v k 648 2334) ≠ 3 := (fun hw => l3971 k hw s3946 a0 s2920)
    have s1422 : (v k 648 2334) = 0 := Classical.byContradiction (fun hw => l1422 k hw s3959 s3966 s3971)
    have s4485 : (v k 1296 4668) ≠ 0 := (fun hw => l4485 k hw s1422)
    have s1737 : (v k 1296 4668) = 2 := Classical.byContradiction (fun hw => l1737 k s4485 s4487 hw s4938)
    have s4493 : (v k 432 1556) ≠ 2 := (fun hw => l4493 k s1737 hw)
    have s5317 : (v k 108 389) = 1 := Classical.byContradiction (fun hw => l5317 k h hw s4493 a1)
    have s387 : (v k 108 389) ≠ 0 := (fun hw => l387 k hw s5317)
    have s3209 : (v k 324 1167) ≠ 2 := (fun hw => l3209 k hw s5104 s387)
    have s3213 : (v k 324 1167) ≠ 3 := (fun hw => l3213 k hw s5104 s387)
    have s946 : (v k 324 1167) = 1 := Classical.byContradiction (fun hw => l946 k a0 hw s3209 s3213)
    exact l3205 k s946 s5317

private theorem l5319 (k : Nat) : ((v k 648 2343) ≠ 0) → ((v k 648 2344) ≠ 0) → ((v k 324 1172) ≠ 0) → False := by
    intro a0 a1 a2
    have s4009 : (v k 648 2344) ≠ 2 := (fun hw => l4009 k hw a0 a2)
    exact l5099 k a2 s4009 a0 a1

private theorem l5323 (k : Nat) : ((v k 216 781) = 2) → False := by
    intro a0
    have s2938 : (v k 216 780) = 0 := Classical.byContradiction (fun hw => l2938 k a0 hw)
    have s2939 : (v k 216 780) = 1 := Classical.byContradiction (fun hw => l2939 k a0 hw)
    exact l772 k s2938 s2939

private theorem l5324 (k : Nat) : ((v k 216 781) = 3) → False := by
    intro a0
    have s2941 : (v k 216 780) = 0 := Classical.byContradiction (fun hw => l2941 k a0 hw)
    have s2943 : (v k 216 780) = 2 := Classical.byContradiction (fun hw => l2943 k a0 hw)
    exact l773 k s2941 s2943

private theorem l5325 (k : Nat) : ((v k 216 782) = 3) → False := by
    intro a0
    have s5323 : (v k 216 781) ≠ 2 := (fun hw => l5323 k hw)
    have s5062 : (v k 108 391) ≠ 2 := (fun hw => l5062 k hw)
    exact l2957 k a0 s5323 s5062

private theorem l5326 (k : Nat) (h : Excluded k) : ((v k 432 1562) = 3) → False := by
    intro a0
    have s5323 : (v k 216 781) ≠ 2 := (fun hw => l5323 k hw)
    have s5296 : (v k 432 1561) ≠ 2 := (fun hw => l5296 k h hw)
    exact l3603 k a0 s5296 s5323

private theorem l5327 (k : Nat) (h : Excluded k) : ((v k 648 2343) = 0) → False := by
    intro a0
    have s5301 : (v k 1296 4683) ≠ 0 := (fun hw => l5301 k h hw)
    have s5323 : (v k 216 781) ≠ 2 := (fun hw => l5323 k hw)
    have s5324 : (v k 216 781) ≠ 3 := (fun hw => l5324 k hw)
    have s5300 : (v k 432 1562) ≠ 0 := (fun hw => l5300 k h hw)
    have s5326 : (v k 432 1562) ≠ 3 := (fun hw => l5326 k h hw)
    have s3989 : (v k 216 781) ≠ 0 := (fun hw => l3989 k a0 hw)
    have s4967 : (v k 1296 4686) = 2 := Classical.byContradiction (fun hw => l4967 k h a0 hw s5301)
    have s4549 : (v k 432 1562) ≠ 2 := (fun hw => l4549 k s4967 hw)
    have s778 : (v k 216 781) = 1 := Classical.byContradiction (fun hw => l778 k s3989 hw s5323 s5324)
    have s1191 : (v k 432 1562) = 1 := Classical.byContradiction (fun hw => l1191 k s5300 hw s4549 s5326)
    exact l3593 k s1191 s778

private theorem l5329 (k : Nat) (h : Excluded k) : ((v k 216 782) ≠ 2) → ((v k 432 1564) ≠ 2) → False := by
    intro a0 a1
    have s5325 : (v k 216 782) ≠ 3 := (fun hw => l5325 k hw)
    have s5206 : (v k 216 782) ≠ 0 := (fun hw => l5206 k h hw)
    have s5302 : (v k 432 1563) ≠ 2 := (fun hw => l5302 k h hw)
    have s5305 : (v k 432 1564) ≠ 0 := (fun hw => l5305 k h hw)
    have s785 : (v k 216 782) = 1 := Classical.byContradiction (fun hw => l785 k s5206 hw a0 s5325)
    have s3631 : (v k 432 1564) ≠ 3 := (fun hw => l3631 k hw s5302 a0)
    have s3621 : (v k 432 1564) ≠ 1 := (fun hw => l3621 k hw s785)
    exact l1205 k s5305 s3621 a1 s3631

private theorem l5330 (k : Nat) (h : Excluded k) : ((v k 324 1171) = 0) → False := by
    intro a0
    have s5206 : (v k 216 782) ≠ 0 := (fun hw => l5206 k h hw)
    have s5207 : (v k 324 1173) ≠ 0 := (fun hw => l5207 k h hw)
    have s5197 : (v k 108 391) = 0 := Classical.byContradiction (fun hw => l5197 k h hw)
    have s5306 : (v k 1296 4689) ≠ 0 := (fun hw => l5306 k h hw)
    have s5188 : (v k 108 391) ≠ 1 := (fun hw => l5188 k h hw)
    have s5327 : (v k 648 2343) ≠ 0 := (fun hw => l5327 k h hw)
    have s3268 : (v k 324 1172) ≠ 0 := (fun hw => l3268 k hw a0)
    have s3975 : (v k 648 2342) ≠ 0 := (fun hw => l3975 k hw a0)
    have s5319 : (v k 648 2344) = 0 := Classical.byContradiction (fun hw => l5319 k s5327 hw s3268)
    have s4016 : (v k 648 2345) ≠ 0 := (fun hw => l4016 k hw s5319)
    have s4032 : (v k 648 2346) ≠ 1 := (fun hw => l4032 k hw s4016 s5207 s5206)
    have s5098 : (v k 1296 4692) = 2 := Classical.byContradiction (fun hw => l5098 k h s4016 hw s4032 s5306 s5197)
    have s4605 : (v k 432 1564) ≠ 2 := (fun hw => l4605 k s5098 hw)
    have s5329 : (v k 216 782) = 2 := Classical.byContradiction (fun hw => l5329 k h hw s4605)
    have s2952 : (v k 216 781) = 1 := Classical.byContradiction (fun hw => l2952 k s5329 hw s5188)
    have s779 : (v k 216 781) ≠ 0 := (fun hw => l779 k hw s2952)
    have s3991 : (v k 648 2343) ≠ 1 := (fun hw => l3991 k hw s2952)
    have s3995 : (v k 648 2343) ≠ 2 := (fun hw => l3995 k hw s3975 s779)
    have s3999 : (v k 648 2343) ≠ 3 := (fun hw => l3999 k hw s3975 s779)
    exact l1443 k s5327 s3991 s3995 s3999

private theorem l5331 (k : Nat) (h : Excluded k) : ((v k 324 1171) ≠ 1) → False := by
    intro a0
    have s5330 : (v k 324 1171) ≠ 0 := (fun hw => l5330 k h hw)
    have s5100 : (v k 324 1171) ≠ 2 := (fun hw => l5100 k hw)
    have s5025 : (v k 324 1171) ≠ 3 := (fun hw => l5025 k hw)
    exact l974 k s5330 a0 s5100 s5025

private theorem l5333 (k : Nat) (h : Excluded k) : ((v k 324 1170) ≠ 0) → False := by
    intro a0
    have s5331 : (v k 324 1171) = 1 := Classical.byContradiction (fun hw => l5331 k h hw)
    exact l3260 k s5331 a0

private theorem l5338 (k : Nat) (h : Excluded k) : ((v k 324 1169) = 0) → False := by
    intro a0
    have s5333 : (v k 324 1170) = 0 := Classical.byContradiction (fun hw => l5333 k h hw)
    exact l3240 k s5333 a0

private theorem l5342 (k : Nat) (h : Excluded k) : ((v k 324 1168) ≠ 0) → False := by
    intro a0
    have s5338 : (v k 324 1169) ≠ 0 := (fun hw => l5338 k h hw)
    exact l5109 k a0 s5338

private theorem l5347 (k : Nat) (h : Excluded k) : ((v k 324 1167) = 0) → False := by
    intro a0
    have s5342 : (v k 324 1168) = 0 := Classical.byContradiction (fun hw => l5342 k h hw)
    exact l3216 k s5342 a0

private theorem l5352 (k : Nat) (h : Excluded k) : ((v k 144 518) = 0) → False := by
    intro a0
    have s5347 : (v k 324 1167) ≠ 0 := (fun hw => l5347 k h hw)
    exact l5318 k h s5347 a0

private theorem l5354 (k : Nat) (h : Excluded k) : ((v k 48 173) ≠ 0) → False := by
    intro a0
    have s5352 : (v k 144 518) ≠ 0 := (fun hw => l5352 k h hw)
    have s5292 : (v k 144 519) ≠ 0 := (fun hw => l5292 k h hw)
    exact l5091 k s5352 a0 s5292

private theorem l5356 (k : Nat) (h : Excluded k) : ((v k 48 172) = 0) → False := by
    intro a0
    have s5354 : (v k 48 173) = 0 := Classical.byContradiction (fun hw => l5354 k h hw)
    exact l2120 k s5354 a0

private theorem l5357 (k : Nat) (h : Excluded k) : ((v k 48 171) ≠ 0) → False := by
    intro a0
    have s5356 : (v k 48 172) ≠ 0 := (fun hw => l5356 k h hw)
    have s5315 : (v k 24 86) ≠ 0 := (fun hw => l5315 k h hw)
    exact l5310 k s5315 s5356 a0

private theorem l5361 (k : Nat) (h : Excluded k) : ((v k 144 513) = 0) → False := by
    intro a0
    have s5357 : (v k 48 171) = 0 := Classical.byContradiction (fun hw => l5357 k h hw)
    exact l2577 k a0 s5357

private theorem l5362 (k : Nat) (h : Excluded k) : ((v k 432 1539) = 1) → False := by
    intro a0
    have s5361 : (v k 144 513) ≠ 0 := (fun hw => l5361 k h hw)
    have s5224 : (v k 432 1538) ≠ 0 := (fun hw => l5224 k h hw)
    exact l3468 k a0 s5224 s5361

private theorem l5363 (k : Nat) (h : Excluded k) : ((v k 432 1539) = 2) → False := by
    intro a0
    have s5361 : (v k 144 513) ≠ 0 := (fun hw => l5361 k h hw)
    have s5224 : (v k 432 1538) ≠ 0 := (fun hw => l5224 k h hw)
    exact l3471 k a0 s5224 s5361

private theorem l5365 (k : Nat) (h : Excluded k) : ((v k 432 1539) ≠ 0) → False := by
    intro a0
    have s5362 : (v k 432 1539) ≠ 1 := (fun hw => l5362 k h hw)
    have s5361 : (v k 144 513) ≠ 0 := (fun hw => l5361 k h hw)
    exact l5308 k h s5361 s5362 a0

private theorem l5366 (k : Nat) (h : Excluded k) : ((v k 432 1540) = 0) → False := by
    intro a0
    have s5365 : (v k 432 1539) = 0 := Classical.byContradiction (fun hw => l5365 k h hw)
    exact l3478 k a0 s5365

private theorem l5367 (k : Nat) (h : Excluded k) : ((v k 1296 4617) = 0) → False := by
    intro a0
    have s5365 : (v k 432 1539) = 0 := Classical.byContradiction (fun hw => l5365 k h hw)
    exact l4335 k a0 s5365

private theorem l5368 (k : Nat) (h : Excluded k) : ((v k 432 1541) = 1) → False := by
    intro a0
    have s5366 : (v k 432 1540) ≠ 0 := (fun hw => l5366 k h hw)
    exact l3494 k a0 s5366

private theorem l5369 (k : Nat) (h : Excluded k) : ((v k 432 1541) ≠ 0) → False := by
    intro a0
    have s5368 : (v k 432 1541) ≠ 1 := (fun hw => l5368 k h hw)
    have s4975 : (v k 432 1541) ≠ 3 := (fun hw => l4975 k hw)
    have s4974 : (v k 432 1541) ≠ 2 := (fun hw => l4974 k hw)
    exact l1128 k a0 s5368 s4974 s4975

private theorem l5370 (k : Nat) (h : Excluded k) : ((v k 432 1542) = 0) → False := by
    intro a0
    have s5369 : (v k 432 1541) = 0 := Classical.byContradiction (fun hw => l5369 k h hw)
    exact l3502 k a0 s5369

private theorem l5371 (k : Nat) (h : Excluded k) : ((v k 1296 4623) = 0) → False := by
    intro a0
    have s5369 : (v k 432 1541) = 0 := Classical.byContradiction (fun hw => l5369 k h hw)
    exact l4391 k a0 s5369

private theorem l5373 (k : Nat) (h : Excluded k) : ((v k 108 389) = 1) → False := by
    intro a0
    have s5104 : (v k 324 1166) ≠ 0 := (fun hw => l5104 k hw)
    have s5347 : (v k 324 1167) ≠ 0 := (fun hw => l5347 k h hw)
    have s387 : (v k 108 389) ≠ 0 := (fun hw => l387 k hw a0)
    have s3205 : (v k 324 1167) ≠ 1 := (fun hw => l3205 k hw a0)
    have s3209 : (v k 324 1167) ≠ 2 := (fun hw => l3209 k hw s5104 s387)
    have s3213 : (v k 324 1167) ≠ 3 := (fun hw => l3213 k hw s5104 s387)
    exact l946 k s5347 s3205 s3209 s3213

private theorem l5375 (k : Nat) (h : Excluded k) : ((v k 72 256) = 2) → ((v k 144 512) ≠ 1) → ((v k 72 256) ≠ 1) → False := by
    intro a0 a1 a2
    have s5193 : (v k 36 128) ≠ 0 := (fun hw => l5193 k h hw)
    have s5042 : (v k 144 511) ≠ 2 := (fun hw => l5042 k hw)
    have s2175 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l2175 k a0 hw s5193)
    have s2568 : (v k 144 512) ≠ 2 := (fun hw => l2568 k hw a0)
    have s2535 : (v k 144 510) ≠ 0 := (fun hw => l2535 k hw s2175)
    have s2554 : (v k 144 511) ≠ 1 := (fun hw => l2554 k hw s2535)
    have s2559 : (v k 144 511) ≠ 3 := (fun hw => l2559 k hw s2535)
    have s2574 : (v k 144 512) ≠ 3 := (fun hw => l2574 k hw s2554 a2)
    have s470 : (v k 144 511) = 0 := Classical.byContradiction (fun hw => l470 k hw s2554 s5042 s2559)
    have s477 : (v k 144 512) = 0 := Classical.byContradiction (fun hw => l477 k hw a1 s2568 s2574)
    exact l2562 k s477 s470

private theorem l5376 (k : Nat) (h : Excluded k) : ((v k 72 256) = 3) → ((v k 36 128) ≠ 2) → False := by
    intro a0 a1
    have s5193 : (v k 36 128) ≠ 0 := (fun hw => l5193 k h hw)
    have s2179 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l2179 k a0 hw s5193)
    have s2181 : (v k 72 255) = 2 := Classical.byContradiction (fun hw => l2181 k a0 hw a1)
    exact l206 k s2179 s2181

private theorem l5377 (k : Nat) (h : Excluded k) : ((v k 72 257) ≠ 0) → ((v k 72 258) ≠ 0) → ((v k 72 258) ≠ 2) → False := by
    intro a0 a1 a2
    have s5315 : (v k 24 86) ≠ 0 := (fun hw => l5315 k h hw)
    have s5180 : (v k 36 129) ≠ 0 := (fun hw => l5180 k h hw)
    have s2198 : (v k 72 258) ≠ 1 := (fun hw => l2198 k hw a0 s5180 s5315)
    have s2207 : (v k 72 258) ≠ 3 := (fun hw => l2207 k hw a0 s5180 s5315)
    exact l225 k a1 s2198 a2 s2207

private theorem l5378 (k : Nat) (h : Excluded k) : ((v k 108 385) ≠ 0) → ((v k 648 2311) ≠ 3) → ((v k 432 1542) ≠ 1) → ((v k 144 514) ≠ 2) → ((v k 216 771) ≠ 0) → ((v k 72 257) ≠ 1) → ((v k 108 384) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s5371 : (v k 1296 4623) ≠ 0 := (fun hw => l5371 k h hw)
    have s4974 : (v k 432 1541) ≠ 2 := (fun hw => l4974 k hw)
    have s5370 : (v k 432 1542) ≠ 0 := (fun hw => l5370 k h hw)
    have s4972 : (v k 1296 4625) ≠ 3 := (fun hw => l4972 k hw)
    have s4937 : (v k 1296 4626) ≠ 3 := (fun hw => l4937 k h hw)
    have s2392 : (v k 108 385) ≠ 3 := (fun hw => l2392 k hw a6)
    have s2389 : (v k 108 385) ≠ 2 := (fun hw => l2389 k hw a6)
    have s5031 : (v k 648 2310) ≠ 0 := (fun hw => l5031 k a0 hw)
    have s358 : (v k 108 385) = 1 := Classical.byContradiction (fun hw => l358 k a0 hw s2389 s2392)
    have s4981 : (v k 648 2311) = 0 := Classical.byContradiction (fun hw => l4981 k s5031 a1 hw)
    have s2839 : (v k 216 770) ≠ 1 := (fun hw => l2839 k hw s358)
    have s3890 : (v k 648 2312) ≠ 0 := (fun hw => l3890 k hw s4981)
    have s2858 : (v k 216 771) ≠ 2 := (fun hw => l2858 k hw s2839 a5)
    have s4408 : (v k 1296 4624) ≠ 1 := (fun hw => l4408 k hw s5371 s3890)
    have s4411 : (v k 1296 4624) ≠ 2 := (fun hw => l4411 k hw s5371 s3890)
    have s4415 : (v k 1296 4624) ≠ 3 := (fun hw => l4415 k hw s5371 s3890)
    have s3908 : (v k 648 2313) ≠ 1 := (fun hw => l3908 k hw s3890 a4)
    have s3911 : (v k 648 2313) ≠ 2 := (fun hw => l3911 k hw s3890 a4)
    have s3915 : (v k 648 2313) ≠ 3 := (fun hw => l3915 k hw s3890 a4)
    have s3519 : (v k 432 1542) ≠ 3 := (fun hw => l3519 k hw s4974 s2858 a3)
    have s1688 : (v k 1296 4624) = 0 := Classical.byContradiction (fun hw => l1688 k hw s4408 s4411 s4415)
    have s4423 : (v k 1296 4625) ≠ 2 := (fun hw => l4423 k hw s4408)
    have s1387 : (v k 648 2313) = 0 := Classical.byContradiction (fun hw => l1387 k hw s3908 s3911 s3915)
    have s1135 : (v k 432 1542) = 2 := Classical.byContradiction (fun hw => l1135 k s5370 a2 hw s3519)
    have s4418 : (v k 1296 4625) ≠ 0 := (fun hw => l4418 k hw s1688)
    have s4429 : (v k 1296 4626) ≠ 0 := (fun hw => l4429 k hw s1387)
    have s4437 : (v k 1296 4626) ≠ 2 := (fun hw => l4437 k hw s1135)
    have s1695 : (v k 1296 4625) = 1 := Classical.byContradiction (fun hw => l1695 k s4418 hw s4423 s4972)
    have s1702 : (v k 1296 4626) = 1 := Classical.byContradiction (fun hw => l1702 k s4429 hw s4437 s4937)
    exact l4431 k s1702 s1695

private theorem l5379 (k : Nat) (h : Excluded k) : ((v k 648 2309) ≠ 0) → ((v k 432 1542) ≠ 1) → ((v k 144 514) ≠ 2) → ((v k 216 771) ≠ 0) → ((v k 72 257) ≠ 1) → ((v k 108 384) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s5008 : (v k 648 2309) ≠ 2 := (fun hw => l5008 k hw)
    have s5009 : (v k 648 2309) ≠ 3 := (fun hw => l5009 k hw)
    have s5210 : (v k 216 769) ≠ 1 := (fun hw => l5210 k h hw)
    have s5223 : (v k 216 770) ≠ 0 := (fun hw => l5223 k h hw)
    have s5363 : (v k 432 1539) ≠ 2 := (fun hw => l5363 k h hw)
    have s5367 : (v k 1296 4617) ≠ 0 := (fun hw => l5367 k h hw)
    have s5366 : (v k 432 1540) ≠ 0 := (fun hw => l5366 k h hw)
    have s1359 : (v k 648 2309) = 1 := Classical.byContradiction (fun hw => l1359 k a0 hw s5008 s5009)
    have s3865 : (v k 648 2310) ≠ 1 := (fun hw => l3865 k hw s1359)
    have s3888 : (v k 648 2311) ≠ 3 := (fun hw => l3888 k hw s3865)
    have s5378 : (v k 108 385) = 0 := Classical.byContradiction (fun hw => l5378 k h hw s3888 a1 a2 a3 a4 a5)
    have s359 : (v k 108 385) ≠ 1 := (fun hw => l359 k s5378 hw)
    have s3147 : (v k 324 1155) ≠ 0 := (fun hw => l3147 k hw s5378)
    have s2844 : (v k 216 770) ≠ 2 := (fun hw => l2844 k hw s5210 s359)
    have s5029 : (v k 216 770) = 1 := Classical.byContradiction (fun hw => l5029 k s359 hw s5223 s5210)
    have s5112 : (v k 648 2310) = 0 := Classical.byContradiction (fun hw => l5112 k a0 hw s3865 s3147 s5223)
    have s3491 : (v k 432 1540) ≠ 3 := (fun hw => l3491 k hw s5363 s2844)
    have s3481 : (v k 432 1540) ≠ 1 := (fun hw => l3481 k hw s5029)
    have s5111 : (v k 1296 4620) = 2 := Classical.byContradiction (fun hw => l5111 k h s5112 hw s5367)
    have s1121 : (v k 432 1540) = 2 := Classical.byContradiction (fun hw => l1121 k s5366 s3481 hw s3491)
    exact l4381 k s5111 s1121

private theorem l5381 (k : Nat) (h : Excluded k) : ((v k 324 1154) ≠ 0) → ((v k 648 2308) ≠ 0) → False := by
    intro a0 a1
    have s5225 : (v k 648 2307) ≠ 0 := (fun hw => l5225 k h hw)
    have s3842 : (v k 648 2308) ≠ 1 := (fun hw => l3842 k hw s5225 a0)
    have s3845 : (v k 648 2308) ≠ 2 := (fun hw => l3845 k hw s5225 a0)
    have s3849 : (v k 648 2308) ≠ 3 := (fun hw => l3849 k hw s5225 a0)
    exact l1352 k a1 s3842 s3845 s3849

private theorem l5387 (k : Nat) : ((v k 162 576) ≠ 0) → ((v k 162 577) ≠ 0) → False := by
    intro a0 a1
    have s2714 : (v k 162 577) ≠ 1 := (fun hw => l2714 k hw a0)
    have s2716 : (v k 162 577) ≠ 2 := (fun hw => l2716 k hw a0)
    have s2719 : (v k 162 577) ≠ 3 := (fun hw => l2719 k hw a0)
    exact l589 k a1 s2714 s2716 s2719

private theorem l5388 (k : Nat) : ((v k 324 1154) = 0) → False := by
    intro a0
    have s5034 : (v k 324 1153) ≠ 3 := (fun hw => l5034 k hw)
    have s3132 : (v k 324 1153) ≠ 0 := (fun hw => l3132 k a0 hw)
    have s3133 : (v k 162 577) ≠ 0 := (fun hw => l3133 k a0 hw)
    have s5387 : (v k 162 576) = 0 := Classical.byContradiction (fun hw => l5387 k hw s3133)
    have s3105 : (v k 324 1152) ≠ 0 := (fun hw => l3105 k hw s5387)
    have s3124 : (v k 324 1153) ≠ 1 := (fun hw => l3124 k hw s3105)
    have s3126 : (v k 324 1153) ≠ 2 := (fun hw => l3126 k hw s3105)
    exact l890 k s3132 s3124 s3126 s5034

private theorem l5392 (k : Nat) (h : Excluded k) : ((v k 648 2308) ≠ 0) → False := by
    intro a0
    have s5388 : (v k 324 1154) ≠ 0 := (fun hw => l5388 k hw)
    exact l5381 k h s5388 a0

private theorem l5393 (k : Nat) (h : Excluded k) : ((v k 648 2309) = 0) → False := by
    intro a0
    have s5392 : (v k 648 2308) = 0 := Classical.byContradiction (fun hw => l5392 k h hw)
    exact l3852 k a0 s5392

private theorem l5394 (k : Nat) (h : Excluded k) : ((v k 648 2309) ≠ 1) → False := by
    intro a0
    have s5393 : (v k 648 2309) ≠ 0 := (fun hw => l5393 k h hw)
    have s5009 : (v k 648 2309) ≠ 3 := (fun hw => l5009 k hw)
    have s5008 : (v k 648 2309) ≠ 2 := (fun hw => l5008 k hw)
    exact l1359 k s5393 a0 s5008 s5009

private theorem l5399 (k : Nat) (h : Excluded k) : ((v k 648 2310) = 1) → False := by
    intro a0
    have s5394 : (v k 648 2309) = 1 := Classical.byContradiction (fun hw => l5394 k h hw)
    exact l3865 k a0 s5394

private theorem l5406 (k : Nat) (h : Excluded k) : ((v k 108 385) = 0) → False := by
    intro a0
    have s5210 : (v k 216 769) ≠ 1 := (fun hw => l5210 k h hw)
    have s5223 : (v k 216 770) ≠ 0 := (fun hw => l5223 k h hw)
    have s5393 : (v k 648 2309) ≠ 0 := (fun hw => l5393 k h hw)
    have s5399 : (v k 648 2310) ≠ 1 := (fun hw => l5399 k h hw)
    have s5363 : (v k 432 1539) ≠ 2 := (fun hw => l5363 k h hw)
    have s5367 : (v k 1296 4617) ≠ 0 := (fun hw => l5367 k h hw)
    have s5366 : (v k 432 1540) ≠ 0 := (fun hw => l5366 k h hw)
    have s359 : (v k 108 385) ≠ 1 := (fun hw => l359 k a0 hw)
    have s3147 : (v k 324 1155) ≠ 0 := (fun hw => l3147 k hw a0)
    have s2844 : (v k 216 770) ≠ 2 := (fun hw => l2844 k hw s5210 s359)
    have s5029 : (v k 216 770) = 1 := Classical.byContradiction (fun hw => l5029 k s359 hw s5223 s5210)
    have s5112 : (v k 648 2310) = 0 := Classical.byContradiction (fun hw => l5112 k s5393 hw s5399 s3147 s5223)
    have s3491 : (v k 432 1540) ≠ 3 := (fun hw => l3491 k hw s5363 s2844)
    have s3481 : (v k 432 1540) ≠ 1 := (fun hw => l3481 k hw s5029)
    have s5111 : (v k 1296 4620) = 2 := Classical.byContradiction (fun hw => l5111 k h s5112 hw s5367)
    have s1121 : (v k 432 1540) = 2 := Classical.byContradiction (fun hw => l1121 k s5366 s3481 hw s3491)
    exact l4381 k s5111 s1121

private theorem l5425 (k : Nat) (h : Excluded k) : ((v k 72 257) = 0) → ((v k 36 128) = 1) → False := by
    intro a0 a1
    have s5406 : (v k 108 385) ≠ 0 := (fun hw => l5406 k h hw)
    have s5011 : (v k 216 769) ≠ 2 := (fun hw => l5011 k hw)
    have s5223 : (v k 216 770) ≠ 0 := (fun hw => l5223 k h hw)
    have s5393 : (v k 648 2309) ≠ 0 := (fun hw => l5393 k h hw)
    have s2371 : (v k 108 384) ≠ 1 := (fun hw => l2371 k hw a1)
    have s2389 : (v k 108 385) ≠ 2 := (fun hw => l2389 k hw s2371)
    have s2849 : (v k 216 770) ≠ 3 := (fun hw => l2849 k hw s5011 s2389)
    have s2392 : (v k 108 385) ≠ 3 := (fun hw => l2392 k hw s2371)
    have s358 : (v k 108 385) = 1 := Classical.byContradiction (fun hw => l358 k s5406 hw s2389 s2392)
    have s2839 : (v k 216 770) ≠ 1 := (fun hw => l2839 k hw s358)
    have s715 : (v k 216 770) = 2 := Classical.byContradiction (fun hw => l715 k s5223 s2839 hw s2849)
    have s2855 : (v k 216 771) ≠ 2 := (fun hw => l2855 k hw s715)
    have s68 : (v k 36 128) ≠ 2 := (fun hw => l68 k a1 hw)
    have s5376 : (v k 72 256) ≠ 3 := (fun hw => l5376 k h hw s68)
    have s2171 : (v k 72 256) ≠ 1 := (fun hw => l2171 k hw a1)
    have s219 : (v k 72 257) ≠ 1 := (fun hw => l219 k a0 hw)
    have s2182 : (v k 72 256) ≠ 0 := (fun hw => l2182 k a0 hw)
    have s2851 : (v k 216 771) ≠ 0 := (fun hw => l2851 k hw a0)
    have s2862 : (v k 216 771) ≠ 3 := (fun hw => l2862 k hw s2839 s219)
    have s211 : (v k 72 256) = 2 := Classical.byContradiction (fun hw => l211 k s2182 s2171 hw s5376)
    have s722 : (v k 216 771) = 1 := Classical.byContradiction (fun hw => l722 k s2851 hw s2855 s2862)
    have s5375 : (v k 144 512) = 1 := Classical.byContradiction (fun hw => l5375 k h s211 hw s2171)
    have s3506 : (v k 432 1542) ≠ 1 := (fun hw => l3506 k hw s722)
    have s2578 : (v k 144 513) ≠ 1 := (fun hw => l2578 k hw s5375)
    have s5379 : (v k 144 514) = 2 := Classical.byContradiction (fun hw => l5379 k h s5393 s3506 hw s2851 s219 s2371)
    exact l2598 k s5379 s2578 s219

private theorem l5426 (k : Nat) (h : Excluded k) : ((v k 72 259) ≠ 0) → False := by
    intro a0
    have s5247 : (v k 216 776) ≠ 0 := (fun hw => l5247 k h hw)
    have s5373 : (v k 108 389) ≠ 1 := (fun hw => l5373 k h hw)
    have s5104 : (v k 324 1166) ≠ 0 := (fun hw => l5104 k hw)
    have s4969 : (v k 1296 4667) ≠ 3 := (fun hw => l4969 k hw)
    have s5347 : (v k 324 1167) ≠ 0 := (fun hw => l5347 k h hw)
    have s4938 : (v k 1296 4668) ≠ 3 := (fun hw => l4938 k h hw)
    have s5105 : (v k 216 777) = 0 := Classical.byContradiction (fun hw => l5105 k a0 hw)
    have s2910 : (v k 216 777) ≠ 1 := (fun hw => l2910 k hw s5247 a0)
    have s3521 : (v k 432 1554) ≠ 0 := (fun hw => l3521 k hw s5105)
    have s3919 : (v k 648 2331) ≠ 0 := (fun hw => l3919 k hw s5105)
    have s2932 : (v k 216 778) ≠ 3 := (fun hw => l2932 k hw s2910 s5373)
    have s2928 : (v k 216 778) ≠ 2 := (fun hw => l2928 k hw s2910 s5373)
    have s3540 : (v k 432 1555) ≠ 1 := (fun hw => l3540 k hw s3521)
    have s3542 : (v k 432 1555) ≠ 2 := (fun hw => l3542 k hw s3521)
    have s3545 : (v k 432 1555) ≠ 3 := (fun hw => l3545 k hw s3521)
    have s5097 : (v k 648 2332) = 0 := Classical.byContradiction (fun hw => l5097 k s5104 hw s3919)
    have s3561 : (v k 432 1556) ≠ 3 := (fun hw => l3561 k hw s3542 s2928)
    have s1156 : (v k 432 1555) = 0 := Classical.byContradiction (fun hw => l1156 k hw s3540 s3542 s3545)
    have s3946 : (v k 648 2333) ≠ 0 := (fun hw => l3946 k hw s5097)
    have s4447 : (v k 1296 4665) ≠ 0 := (fun hw => l4447 k hw s1156)
    have s3548 : (v k 432 1556) ≠ 0 := (fun hw => l3548 k hw s1156)
    have s4467 : (v k 1296 4666) ≠ 2 := (fun hw => l4467 k hw s4447 s3946)
    have s4464 : (v k 1296 4666) ≠ 1 := (fun hw => l4464 k hw s4447 s3946)
    have s4471 : (v k 1296 4666) ≠ 3 := (fun hw => l4471 k hw s4447 s3946)
    have s1723 : (v k 1296 4666) = 0 := Classical.byContradiction (fun hw => l1723 k hw s4464 s4467 s4471)
    have s4479 : (v k 1296 4667) ≠ 2 := (fun hw => l4479 k hw s4464)
    have s4474 : (v k 1296 4667) ≠ 0 := (fun hw => l4474 k hw s1723)
    have s1730 : (v k 1296 4667) = 1 := Classical.byContradiction (fun hw => l1730 k s4474 hw s4479 s4969)
    have s4487 : (v k 1296 4668) ≠ 1 := (fun hw => l4487 k hw s1730)
    have s2920 : (v k 216 778) ≠ 0 := (fun hw => l2920 k hw s5105)
    have s764 : (v k 216 778) = 1 := Classical.byContradiction (fun hw => l764 k s2920 hw s2928 s2932)
    have s3962 : (v k 648 2334) ≠ 1 := (fun hw => l3962 k hw s3946 s5347 s2920)
    have s3966 : (v k 648 2334) ≠ 2 := (fun hw => l3966 k hw s3946 s5347 s2920)
    have s3971 : (v k 648 2334) ≠ 3 := (fun hw => l3971 k hw s3946 s5347 s2920)
    have s3551 : (v k 432 1556) ≠ 1 := (fun hw => l3551 k hw s764)
    have s1422 : (v k 648 2334) = 0 := Classical.byContradiction (fun hw => l1422 k hw s3962 s3966 s3971)
    have s4485 : (v k 1296 4668) ≠ 0 := (fun hw => l4485 k hw s1422)
    have s1163 : (v k 432 1556) = 2 := Classical.byContradiction (fun hw => l1163 k s3548 s3551 hw s3561)
    have s1737 : (v k 1296 4668) = 2 := Classical.byContradiction (fun hw => l1737 k s4485 s4487 hw s4938)
    exact l4493 k s1737 s1163

private theorem l5430 (k : Nat) (h : Excluded k) : ((v k 72 258) = 0) → False := by
    intro a0
    have s5426 : (v k 72 259) = 0 := Classical.byContradiction (fun hw => l5426 k h hw)
    exact l2210 k s5426 a0

private theorem l5434 (k : Nat) (h : Excluded k) : ((v k 72 257) ≠ 0) → False := by
    intro a0
    have s5315 : (v k 24 86) ≠ 0 := (fun hw => l5315 k h hw)
    have s5180 : (v k 36 129) ≠ 0 := (fun hw => l5180 k h hw)
    have s5430 : (v k 72 258) ≠ 0 := (fun hw => l5430 k h hw)
    have s2202 : (v k 72 258) ≠ 2 := (fun hw => l2202 k hw a0 s5180 s5315)
    exact l5377 k h a0 s5430 s2202

private theorem l5441 (k : Nat) (h : Excluded k) : ((v k 36 128) = 1) → False := by
    intro a0
    have s5434 : (v k 72 257) = 0 := Classical.byContradiction (fun hw => l5434 k h hw)
    exact l5425 k h s5434 a0

private theorem l5446 (k : Nat) (h : Excluded k) : ((v k 36 128) ≠ 2) → False := by
    intro a0
    have s5441 : (v k 36 128) ≠ 1 := (fun hw => l5441 k h hw)
    have s5195 : (v k 36 128) ≠ 3 := (fun hw => l5195 k h hw)
    have s5193 : (v k 36 128) ≠ 0 := (fun hw => l5193 k h hw)
    exact l64 k s5193 s5441 a0 s5195

private theorem l5450 (k : Nat) (h : Excluded k) : ((v k 36 127) ≠ 1) → False := by
    intro a0
    have s5446 : (v k 36 128) = 2 := Classical.byContradiction (fun hw => l5446 k h hw)
    have s5190 : (v k 18 64) ≠ 1 := (fun hw => l5190 k h hw)
    exact l2052 k s5446 a0 s5190

private theorem l5452 (k : Nat) (h : Excluded k) : ((v k 108 384) = 2) → False := by
    intro a0
    have s5446 : (v k 36 128) = 2 := Classical.byContradiction (fun hw => l5446 k h hw)
    exact l2375 k a0 s5446

private theorem l5455 (k : Nat) (h : Excluded k) : ((v k 36 127) = 0) → False := by
    intro a0
    have s5450 : (v k 36 127) = 1 := Classical.byContradiction (fun hw => l5450 k h hw)
    exact l58 k a0 s5450

private theorem l5458 (k : Nat) (h : Excluded k) : ((v k 36 126) ≠ 0) → False := by
    intro a0
    have s5450 : (v k 36 127) = 1 := Classical.byContradiction (fun hw => l5450 k h hw)
    exact l2036 k s5450 a0

private theorem l5459 (k : Nat) (h : Excluded k) : ((v k 108 381) = 1) → False := by
    intro a0
    have s5450 : (v k 36 127) = 1 := Classical.byContradiction (fun hw => l5450 k h hw)
    exact l2331 k a0 s5450

private theorem l5463 (k : Nat) (h : Excluded k) : ((v k 108 385) = 3) → False := by
    intro a0
    have s5452 : (v k 108 384) ≠ 2 := (fun hw => l5452 k h hw)
    exact l2393 k a0 s5452

private theorem l5468 (k : Nat) (h : Excluded k) : ((v k 108 378) = 0) → False := by
    intro a0
    have s5458 : (v k 36 126) = 0 := Classical.byContradiction (fun hw => l5458 k h hw)
    exact l2288 k a0 s5458

private theorem l5474 (k : Nat) (h : Excluded k) : ((v k 108 379) = 1) → False := by
    intro a0
    have s5468 : (v k 108 378) ≠ 0 := (fun hw => l5468 k h hw)
    exact l2306 k a0 s5468

private theorem l5475 (k : Nat) (h : Excluded k) : ((v k 108 379) = 2) → False := by
    intro a0
    have s5468 : (v k 108 378) ≠ 0 := (fun hw => l5468 k h hw)
    exact l2308 k a0 s5468

private theorem l5476 (k : Nat) (h : Excluded k) : ((v k 108 379) = 3) → False := by
    intro a0
    have s5468 : (v k 108 378) ≠ 0 := (fun hw => l5468 k h hw)
    exact l2311 k a0 s5468

private theorem l5482 (k : Nat) (h : Excluded k) : ((v k 108 379) ≠ 0) → False := by
    intro a0
    have s5476 : (v k 108 379) ≠ 3 := (fun hw => l5476 k h hw)
    have s5475 : (v k 108 379) ≠ 2 := (fun hw => l5475 k h hw)
    have s5474 : (v k 108 379) ≠ 1 := (fun hw => l5474 k h hw)
    exact l316 k a0 s5474 s5475 s5476

private theorem l5487 (k : Nat) (h : Excluded k) : ((v k 108 380) = 0) → False := by
    intro a0
    have s5482 : (v k 108 379) = 0 := Classical.byContradiction (fun hw => l5482 k h hw)
    exact l2314 k a0 s5482

private theorem l5490 (k : Nat) (h : Excluded k) : ((v k 108 381) = 2) → False := by
    intro a0
    have s5487 : (v k 108 380) ≠ 0 := (fun hw => l5487 k h hw)
    have s5455 : (v k 36 127) ≠ 0 := (fun hw => l5455 k h hw)
    exact l2335 k a0 s5487 s5455

private theorem l5491 (k : Nat) (h : Excluded k) : ((v k 108 381) = 3) → False := by
    intro a0
    have s5487 : (v k 108 380) ≠ 0 := (fun hw => l5487 k h hw)
    have s5455 : (v k 36 127) ≠ 0 := (fun hw => l5455 k h hw)
    exact l2339 k a0 s5487 s5455

private theorem l5494 (k : Nat) (h : Excluded k) : ((v k 108 381) ≠ 0) → False := by
    intro a0
    have s5490 : (v k 108 381) ≠ 2 := (fun hw => l5490 k h hw)
    have s5459 : (v k 108 381) ≠ 1 := (fun hw => l5459 k h hw)
    have s5491 : (v k 108 381) ≠ 3 := (fun hw => l5491 k h hw)
    exact l330 k a0 s5459 s5490 s5491

private theorem l5496 (k : Nat) (h : Excluded k) : ((v k 108 382) = 0) → False := by
    intro a0
    have s5494 : (v k 108 381) = 0 := Classical.byContradiction (fun hw => l5494 k h hw)
    exact l2342 k a0 s5494

private theorem l5497 (k : Nat) (h : Excluded k) : ((v k 108 383) = 1) → False := by
    intro a0
    have s5496 : (v k 108 382) ≠ 0 := (fun hw => l5496 k h hw)
    exact l2358 k a0 s5496

private theorem l5498 (k : Nat) (h : Excluded k) : ((v k 108 383) = 2) → False := by
    intro a0
    have s5496 : (v k 108 382) ≠ 0 := (fun hw => l5496 k h hw)
    exact l2360 k a0 s5496

private theorem l5499 (k : Nat) (h : Excluded k) : ((v k 108 383) = 3) → False := by
    intro a0
    have s5496 : (v k 108 382) ≠ 0 := (fun hw => l5496 k h hw)
    exact l2363 k a0 s5496

private theorem l5501 (k : Nat) (h : Excluded k) : ((v k 108 383) ≠ 0) → False := by
    intro a0
    have s5498 : (v k 108 383) ≠ 2 := (fun hw => l5498 k h hw)
    have s5497 : (v k 108 383) ≠ 1 := (fun hw => l5497 k h hw)
    have s5499 : (v k 108 383) ≠ 3 := (fun hw => l5499 k h hw)
    exact l344 k a0 s5497 s5498 s5499

private theorem l5502 (k : Nat) (h : Excluded k) : ((v k 108 384) = 0) → False := by
    intro a0
    have s5501 : (v k 108 383) = 0 := Classical.byContradiction (fun hw => l5501 k h hw)
    exact l2366 k a0 s5501

private theorem l5504 (k : Nat) (h : Excluded k) : ((v k 108 385) = 1) → False := by
    intro a0
    have s5502 : (v k 108 384) ≠ 0 := (fun hw => l5502 k h hw)
    exact l2386 k a0 s5502

private theorem l5505 (k : Nat) (h : Excluded k) : ((v k 108 385) = 2) → False := by
    intro a0
    have s5502 : (v k 108 384) ≠ 0 := (fun hw => l5502 k h hw)
    exact l2388 k a0 s5502

private theorem l5514 (k : Nat) (h : Excluded k) : False := by
    have s5504 : (v k 108 385) ≠ 1 := (fun hw => l5504 k h hw)
    have s5505 : (v k 108 385) ≠ 2 := (fun hw => l5505 k h hw)
    have s5406 : (v k 108 385) ≠ 0 := (fun hw => l5406 k h hw)
    have s5463 : (v k 108 385) ≠ 3 := (fun hw => l5463 k h hw)
    exact l358 k s5406 s5504 s5505 s5463

end W06

/-- A certified window for indices in [4590,4620), modulo translation by 1296. -/

theorem window06 (k n : Nat) (lo : 1296*k+4590 ≤ n) (hi : n < 1296*k+4620) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W06.l5514 k
  exact ⟨avoid 4620 (by omega) (by omega),
    avoid 4626 (by omega) (by omega),
    avoid 4668 (by omega) (by omega),
    avoid 4686 (by omega) (by omega),
    avoid 4692 (by omega) (by omega),
    avoid 4716 (by omega) (by omega),
    avoid 4758 (by omega) (by omega),
    avoid 4764 (by omega) (by omega),
    avoid 4776 (by omega) (by omega),
    avoid 4794 (by omega) (by omega)⟩

end IMark

end NHLocal
