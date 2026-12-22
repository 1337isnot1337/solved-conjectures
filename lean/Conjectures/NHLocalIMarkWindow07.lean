import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow07

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow07.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W07

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4776 ≠ 3 ∧ v k 1296 4794 ≠ 3 ∧ v k 1296 4830 ≠ 3 ∧ v k 1296 4836 ≠ 3

private theorem l12 (k : Nat) : ((v k 12 43) = 1) → ((v k 12 43) = 2) → False := distinct12 (v k 12 43)

private theorem l29 (k : Nat) : ((v k 18 65) ≠ 0) → ((v k 18 65) ≠ 1) → ((v k 18 65) ≠ 2) → ((v k 18 65) ≠ 3) → False := allVals (v k 18 65)

private theorem l43 (k : Nat) : ((v k 18 67) ≠ 0) → ((v k 18 67) ≠ 1) → ((v k 18 67) ≠ 2) → ((v k 18 67) ≠ 3) → False := allVals (v k 18 67)

private theorem l54 (k : Nat) : ((v k 24 87) = 1) → ((v k 24 87) = 2) → False := distinct12 (v k 24 87)

private theorem l58 (k : Nat) : ((v k 24 88) = 0) → ((v k 24 88) = 1) → False := distinct01 (v k 24 88)

private theorem l59 (k : Nat) : ((v k 24 88) = 0) → ((v k 24 88) = 2) → False := distinct02 (v k 24 88)

private theorem l64 (k : Nat) : ((v k 24 89) ≠ 0) → ((v k 24 89) ≠ 1) → ((v k 24 89) ≠ 2) → ((v k 24 89) ≠ 3) → False := allVals (v k 24 89)

private theorem l93 (k : Nat) : ((v k 36 128) = 0) → ((v k 36 128) = 1) → False := distinct01 (v k 36 128)

private theorem l94 (k : Nat) : ((v k 36 128) = 0) → ((v k 36 128) = 2) → False := distinct02 (v k 36 128)

private theorem l99 (k : Nat) : ((v k 36 129) ≠ 0) → ((v k 36 129) ≠ 1) → ((v k 36 129) ≠ 2) → ((v k 36 129) ≠ 3) → False := allVals (v k 36 129)

private theorem l107 (k : Nat) : ((v k 36 130) = 0) → ((v k 36 130) = 1) → False := distinct01 (v k 36 130)

private theorem l113 (k : Nat) : ((v k 36 131) ≠ 0) → ((v k 36 131) ≠ 1) → ((v k 36 131) ≠ 2) → ((v k 36 131) ≠ 3) → False := allVals (v k 36 131)

private theorem l120 (k : Nat) : ((v k 36 132) ≠ 0) → ((v k 36 132) ≠ 1) → ((v k 36 132) ≠ 2) → ((v k 36 132) ≠ 3) → False := allVals (v k 36 132)

private theorem l121 (k : Nat) : ((v k 36 132) = 0) → ((v k 36 132) = 1) → False := distinct01 (v k 36 132)

private theorem l122 (k : Nat) : ((v k 36 132) = 0) → ((v k 36 132) = 2) → False := distinct02 (v k 36 132)

private theorem l127 (k : Nat) : ((v k 36 133) ≠ 0) → ((v k 36 133) ≠ 1) → ((v k 36 133) ≠ 2) → ((v k 36 133) ≠ 3) → False := allVals (v k 36 133)

private theorem l162 (k : Nat) : ((v k 48 179) ≠ 0) → ((v k 48 179) ≠ 1) → ((v k 48 179) ≠ 2) → ((v k 48 179) ≠ 3) → False := allVals (v k 48 179)

private theorem l177 (k : Nat) : ((v k 54 198) = 0) → ((v k 54 198) = 1) → False := distinct01 (v k 54 198)

private theorem l183 (k : Nat) : ((v k 54 199) ≠ 0) → ((v k 54 199) ≠ 1) → ((v k 54 199) ≠ 2) → ((v k 54 199) ≠ 3) → False := allVals (v k 54 199)

private theorem l184 (k : Nat) : ((v k 54 199) = 0) → ((v k 54 199) = 1) → False := distinct01 (v k 54 199)

private theorem l197 (k : Nat) : ((v k 54 201) ≠ 0) → ((v k 54 201) ≠ 1) → ((v k 54 201) ≠ 2) → ((v k 54 201) ≠ 3) → False := allVals (v k 54 201)

private theorem l212 (k : Nat) : ((v k 72 260) = 0) → ((v k 72 260) = 1) → False := distinct01 (v k 72 260)

private theorem l213 (k : Nat) : ((v k 72 260) = 0) → ((v k 72 260) = 2) → False := distinct02 (v k 72 260)

private theorem l218 (k : Nat) : ((v k 72 261) ≠ 0) → ((v k 72 261) ≠ 1) → ((v k 72 261) ≠ 2) → ((v k 72 261) ≠ 3) → False := allVals (v k 72 261)

private theorem l226 (k : Nat) : ((v k 72 262) = 0) → ((v k 72 262) = 1) → False := distinct01 (v k 72 262)

private theorem l227 (k : Nat) : ((v k 72 262) = 0) → ((v k 72 262) = 2) → False := distinct02 (v k 72 262)

private theorem l232 (k : Nat) : ((v k 72 263) ≠ 0) → ((v k 72 263) ≠ 1) → ((v k 72 263) ≠ 2) → ((v k 72 263) ≠ 3) → False := allVals (v k 72 263)

private theorem l239 (k : Nat) : ((v k 72 264) ≠ 0) → ((v k 72 264) ≠ 1) → ((v k 72 264) ≠ 2) → ((v k 72 264) ≠ 3) → False := allVals (v k 72 264)

private theorem l240 (k : Nat) : ((v k 72 264) = 0) → ((v k 72 264) = 1) → False := distinct01 (v k 72 264)

private theorem l241 (k : Nat) : ((v k 72 264) = 0) → ((v k 72 264) = 2) → False := distinct02 (v k 72 264)

private theorem l246 (k : Nat) : ((v k 72 265) ≠ 0) → ((v k 72 265) ≠ 1) → ((v k 72 265) ≠ 2) → ((v k 72 265) ≠ 3) → False := allVals (v k 72 265)

private theorem l247 (k : Nat) : ((v k 72 265) = 0) → ((v k 72 265) = 1) → False := distinct01 (v k 72 265)

private theorem l295 (k : Nat) : ((v k 108 397) ≠ 0) → ((v k 108 397) ≠ 1) → ((v k 108 397) ≠ 2) → ((v k 108 397) ≠ 3) → False := allVals (v k 108 397)

private theorem l302 (k : Nat) : ((v k 108 398) ≠ 0) → ((v k 108 398) ≠ 1) → ((v k 108 398) ≠ 2) → ((v k 108 398) ≠ 3) → False := allVals (v k 108 398)

private theorem l316 (k : Nat) : ((v k 108 400) ≠ 0) → ((v k 108 400) ≠ 1) → ((v k 108 400) ≠ 2) → ((v k 108 400) ≠ 3) → False := allVals (v k 108 400)

private theorem l323 (k : Nat) : ((v k 108 401) ≠ 0) → ((v k 108 401) ≠ 1) → ((v k 108 401) ≠ 2) → ((v k 108 401) ≠ 3) → False := allVals (v k 108 401)

private theorem l331 (k : Nat) : ((v k 108 402) = 0) → ((v k 108 402) = 1) → False := distinct01 (v k 108 402)

private theorem l332 (k : Nat) : ((v k 108 402) = 0) → ((v k 108 402) = 2) → False := distinct02 (v k 108 402)

private theorem l337 (k : Nat) : ((v k 108 403) ≠ 0) → ((v k 108 403) ≠ 1) → ((v k 108 403) ≠ 2) → ((v k 108 403) ≠ 3) → False := allVals (v k 108 403)

private theorem l338 (k : Nat) : ((v k 108 403) = 0) → ((v k 108 403) = 1) → False := distinct01 (v k 108 403)

private theorem l341 (k : Nat) : ((v k 108 403) = 1) → ((v k 108 403) = 2) → False := distinct12 (v k 108 403)

private theorem l353 (k : Nat) : ((v k 144 526) = 0) → ((v k 144 526) = 2) → False := distinct02 (v k 144 526)

private theorem l358 (k : Nat) : ((v k 144 527) ≠ 0) → ((v k 144 527) ≠ 1) → ((v k 144 527) ≠ 2) → ((v k 144 527) ≠ 3) → False := allVals (v k 144 527)

private theorem l372 (k : Nat) : ((v k 144 529) ≠ 0) → ((v k 144 529) ≠ 1) → ((v k 144 529) ≠ 2) → ((v k 144 529) ≠ 3) → False := allVals (v k 144 529)

private theorem l379 (k : Nat) : ((v k 144 530) ≠ 0) → ((v k 144 530) ≠ 1) → ((v k 144 530) ≠ 2) → ((v k 144 530) ≠ 3) → False := allVals (v k 144 530)

private theorem l421 (k : Nat) : ((v k 162 595) ≠ 0) → ((v k 162 595) ≠ 1) → ((v k 162 595) ≠ 2) → ((v k 162 595) ≠ 3) → False := allVals (v k 162 595)

private theorem l432 (k : Nat) : ((v k 162 596) = 1) → ((v k 162 596) = 2) → False := distinct12 (v k 162 596)

private theorem l435 (k : Nat) : ((v k 162 597) ≠ 0) → ((v k 162 597) ≠ 1) → ((v k 162 597) ≠ 2) → ((v k 162 597) ≠ 3) → False := allVals (v k 162 597)

private theorem l463 (k : Nat) : ((v k 162 603) ≠ 0) → ((v k 162 603) ≠ 1) → ((v k 162 603) ≠ 2) → ((v k 162 603) ≠ 3) → False := allVals (v k 162 603)

private theorem l498 (k : Nat) : ((v k 216 796) ≠ 0) → ((v k 216 796) ≠ 1) → ((v k 216 796) ≠ 2) → ((v k 216 796) ≠ 3) → False := allVals (v k 216 796)

private theorem l512 (k : Nat) : ((v k 216 798) ≠ 0) → ((v k 216 798) ≠ 1) → ((v k 216 798) ≠ 2) → ((v k 216 798) ≠ 3) → False := allVals (v k 216 798)

private theorem l519 (k : Nat) : ((v k 216 799) ≠ 0) → ((v k 216 799) ≠ 1) → ((v k 216 799) ≠ 2) → ((v k 216 799) ≠ 3) → False := allVals (v k 216 799)

private theorem l534 (k : Nat) : ((v k 216 804) = 0) → ((v k 216 804) = 1) → False := distinct01 (v k 216 804)

private theorem l540 (k : Nat) : ((v k 216 805) ≠ 0) → ((v k 216 805) ≠ 1) → ((v k 216 805) ≠ 2) → ((v k 216 805) ≠ 3) → False := allVals (v k 216 805)

private theorem l541 (k : Nat) : ((v k 216 805) = 0) → ((v k 216 805) = 1) → False := distinct01 (v k 216 805)

private theorem l542 (k : Nat) : ((v k 216 805) = 0) → ((v k 216 805) = 2) → False := distinct02 (v k 216 805)

private theorem l547 (k : Nat) : ((v k 216 806) ≠ 0) → ((v k 216 806) ≠ 1) → ((v k 216 806) ≠ 2) → ((v k 216 806) ≠ 3) → False := allVals (v k 216 806)

private theorem l549 (k : Nat) : ((v k 216 806) = 0) → ((v k 216 806) = 2) → False := distinct02 (v k 216 806)

private theorem l562 (k : Nat) : ((v k 324 1191) = 0) → ((v k 324 1191) = 1) → False := distinct01 (v k 324 1191)

private theorem l563 (k : Nat) : ((v k 324 1191) = 0) → ((v k 324 1191) = 2) → False := distinct02 (v k 324 1191)

private theorem l568 (k : Nat) : ((v k 324 1192) ≠ 0) → ((v k 324 1192) ≠ 1) → ((v k 324 1192) ≠ 2) → ((v k 324 1192) ≠ 3) → False := allVals (v k 324 1192)

private theorem l575 (k : Nat) : ((v k 324 1193) ≠ 0) → ((v k 324 1193) ≠ 1) → ((v k 324 1193) ≠ 2) → ((v k 324 1193) ≠ 3) → False := allVals (v k 324 1193)

private theorem l612 (k : Nat) : ((v k 324 1200) = 0) → ((v k 324 1200) = 2) → False := distinct02 (v k 324 1200)

private theorem l617 (k : Nat) : ((v k 324 1201) ≠ 0) → ((v k 324 1201) ≠ 1) → ((v k 324 1201) ≠ 2) → ((v k 324 1201) ≠ 3) → False := allVals (v k 324 1201)

private theorem l631 (k : Nat) : ((v k 324 1203) ≠ 0) → ((v k 324 1203) ≠ 1) → ((v k 324 1203) ≠ 2) → ((v k 324 1203) ≠ 3) → False := allVals (v k 324 1203)

private theorem l640 (k : Nat) : ((v k 324 1204) = 0) → ((v k 324 1204) = 2) → False := distinct02 (v k 324 1204)

private theorem l645 (k : Nat) : ((v k 324 1205) ≠ 0) → ((v k 324 1205) ≠ 1) → ((v k 324 1205) ≠ 2) → ((v k 324 1205) ≠ 3) → False := allVals (v k 324 1205)

private theorem l659 (k : Nat) : ((v k 324 1207) ≠ 0) → ((v k 324 1207) ≠ 1) → ((v k 324 1207) ≠ 2) → ((v k 324 1207) ≠ 3) → False := allVals (v k 324 1207)

private theorem l673 (k : Nat) : ((v k 324 1209) ≠ 0) → ((v k 324 1209) ≠ 1) → ((v k 324 1209) ≠ 2) → ((v k 324 1209) ≠ 3) → False := allVals (v k 324 1209)

private theorem l677 (k : Nat) : ((v k 324 1209) = 1) → ((v k 324 1209) = 2) → False := distinct12 (v k 324 1209)

private theorem l694 (k : Nat) : ((v k 432 1588) ≠ 0) → ((v k 432 1588) ≠ 1) → ((v k 432 1588) ≠ 2) → ((v k 432 1588) ≠ 3) → False := allVals (v k 432 1588)

private theorem l708 (k : Nat) : ((v k 432 1590) ≠ 0) → ((v k 432 1590) ≠ 1) → ((v k 432 1590) ≠ 2) → ((v k 432 1590) ≠ 3) → False := allVals (v k 432 1590)

private theorem l709 (k : Nat) : ((v k 432 1590) = 0) → ((v k 432 1590) = 1) → False := distinct01 (v k 432 1590)

private theorem l715 (k : Nat) : ((v k 432 1591) ≠ 0) → ((v k 432 1591) ≠ 1) → ((v k 432 1591) ≠ 2) → ((v k 432 1591) ≠ 3) → False := allVals (v k 432 1591)

private theorem l722 (k : Nat) : ((v k 432 1592) ≠ 0) → ((v k 432 1592) ≠ 1) → ((v k 432 1592) ≠ 2) → ((v k 432 1592) ≠ 3) → False := allVals (v k 432 1592)

private theorem l737 (k : Nat) : ((v k 432 1596) = 0) → ((v k 432 1596) = 1) → False := distinct01 (v k 432 1596)

private theorem l738 (k : Nat) : ((v k 432 1596) = 0) → ((v k 432 1596) = 2) → False := distinct02 (v k 432 1596)

private theorem l743 (k : Nat) : ((v k 432 1597) ≠ 0) → ((v k 432 1597) ≠ 1) → ((v k 432 1597) ≠ 2) → ((v k 432 1597) ≠ 3) → False := allVals (v k 432 1597)

private theorem l750 (k : Nat) : ((v k 432 1598) ≠ 0) → ((v k 432 1598) ≠ 1) → ((v k 432 1598) ≠ 2) → ((v k 432 1598) ≠ 3) → False := allVals (v k 432 1598)

private theorem l771 (k : Nat) : ((v k 432 1609) ≠ 0) → ((v k 432 1609) ≠ 1) → ((v k 432 1609) ≠ 2) → ((v k 432 1609) ≠ 3) → False := allVals (v k 432 1609)

private theorem l778 (k : Nat) : ((v k 432 1610) ≠ 0) → ((v k 432 1610) ≠ 1) → ((v k 432 1610) ≠ 2) → ((v k 432 1610) ≠ 3) → False := allVals (v k 432 1610)

private theorem l785 (k : Nat) : ((v k 432 1611) ≠ 0) → ((v k 432 1611) ≠ 1) → ((v k 432 1611) ≠ 2) → ((v k 432 1611) ≠ 3) → False := allVals (v k 432 1611)

private theorem l792 (k : Nat) : ((v k 432 1612) ≠ 0) → ((v k 432 1612) ≠ 1) → ((v k 432 1612) ≠ 2) → ((v k 432 1612) ≠ 3) → False := allVals (v k 432 1612)

private theorem l813 (k : Nat) : ((v k 648 2385) ≠ 0) → ((v k 648 2385) ≠ 1) → ((v k 648 2385) ≠ 2) → ((v k 648 2385) ≠ 3) → False := allVals (v k 648 2385)

private theorem l821 (k : Nat) : ((v k 648 2386) = 0) → ((v k 648 2386) = 1) → False := distinct01 (v k 648 2386)

private theorem l827 (k : Nat) : ((v k 648 2387) ≠ 0) → ((v k 648 2387) ≠ 1) → ((v k 648 2387) ≠ 2) → ((v k 648 2387) ≠ 3) → False := allVals (v k 648 2387)

private theorem l834 (k : Nat) : ((v k 648 2388) ≠ 0) → ((v k 648 2388) ≠ 1) → ((v k 648 2388) ≠ 2) → ((v k 648 2388) ≠ 3) → False := allVals (v k 648 2388)

private theorem l850 (k : Nat) : ((v k 648 2394) = 0) → ((v k 648 2394) = 2) → False := distinct02 (v k 648 2394)

private theorem l855 (k : Nat) : ((v k 648 2395) ≠ 0) → ((v k 648 2395) ≠ 1) → ((v k 648 2395) ≠ 2) → ((v k 648 2395) ≠ 3) → False := allVals (v k 648 2395)

private theorem l869 (k : Nat) : ((v k 648 2397) ≠ 0) → ((v k 648 2397) ≠ 1) → ((v k 648 2397) ≠ 2) → ((v k 648 2397) ≠ 3) → False := allVals (v k 648 2397)

private theorem l890 (k : Nat) : ((v k 648 2413) ≠ 0) → ((v k 648 2413) ≠ 1) → ((v k 648 2413) ≠ 2) → ((v k 648 2413) ≠ 3) → False := allVals (v k 648 2413)

private theorem l898 (k : Nat) : ((v k 648 2414) = 0) → ((v k 648 2414) = 1) → False := distinct01 (v k 648 2414)

private theorem l899 (k : Nat) : ((v k 648 2414) = 0) → ((v k 648 2414) = 2) → False := distinct02 (v k 648 2414)

private theorem l901 (k : Nat) : ((v k 648 2414) = 1) → ((v k 648 2414) = 2) → False := distinct12 (v k 648 2414)

private theorem l904 (k : Nat) : ((v k 648 2415) ≠ 0) → ((v k 648 2415) ≠ 1) → ((v k 648 2415) ≠ 2) → ((v k 648 2415) ≠ 3) → False := allVals (v k 648 2415)

private theorem l911 (k : Nat) : ((v k 648 2416) ≠ 0) → ((v k 648 2416) ≠ 1) → ((v k 648 2416) ≠ 2) → ((v k 648 2416) ≠ 3) → False := allVals (v k 648 2416)

private theorem l912 (k : Nat) : ((v k 648 2416) = 0) → ((v k 648 2416) = 1) → False := distinct01 (v k 648 2416)

private theorem l918 (k : Nat) : ((v k 648 2417) ≠ 0) → ((v k 648 2417) ≠ 1) → ((v k 648 2417) ≠ 2) → ((v k 648 2417) ≠ 3) → False := allVals (v k 648 2417)

private theorem l919 (k : Nat) : ((v k 648 2417) = 0) → ((v k 648 2417) = 1) → False := distinct01 (v k 648 2417)

private theorem l925 (k : Nat) : ((v k 648 2418) ≠ 0) → ((v k 648 2418) ≠ 1) → ((v k 648 2418) ≠ 2) → ((v k 648 2418) ≠ 3) → False := allVals (v k 648 2418)

private theorem l930 (k : Nat) : ((v k 648 2418) = 1) → ((v k 648 2418) = 3) → False := distinct13 (v k 648 2418)

private theorem l946 (k : Nat) : ((v k 1296 4771) ≠ 0) → ((v k 1296 4771) ≠ 1) → ((v k 1296 4771) ≠ 2) → ((v k 1296 4771) ≠ 3) → False := allVals (v k 1296 4771)

private theorem l960 (k : Nat) : ((v k 1296 4773) ≠ 0) → ((v k 1296 4773) ≠ 1) → ((v k 1296 4773) ≠ 2) → ((v k 1296 4773) ≠ 3) → False := allVals (v k 1296 4773)

private theorem l969 (k : Nat) : ((v k 1296 4774) = 0) → ((v k 1296 4774) = 2) → False := distinct02 (v k 1296 4774)

private theorem l974 (k : Nat) : ((v k 1296 4775) ≠ 0) → ((v k 1296 4775) ≠ 1) → ((v k 1296 4775) ≠ 2) → ((v k 1296 4775) ≠ 3) → False := allVals (v k 1296 4775)

private theorem l981 (k : Nat) : ((v k 1296 4776) ≠ 0) → ((v k 1296 4776) ≠ 1) → ((v k 1296 4776) ≠ 2) → ((v k 1296 4776) ≠ 3) → False := allVals (v k 1296 4776)

private theorem l1002 (k : Nat) : ((v k 1296 4792) ≠ 0) → ((v k 1296 4792) ≠ 1) → ((v k 1296 4792) ≠ 2) → ((v k 1296 4792) ≠ 3) → False := allVals (v k 1296 4792)

private theorem l1004 (k : Nat) : ((v k 1296 4792) = 0) → ((v k 1296 4792) = 2) → False := distinct02 (v k 1296 4792)

private theorem l1009 (k : Nat) : ((v k 1296 4793) ≠ 0) → ((v k 1296 4793) ≠ 1) → ((v k 1296 4793) ≠ 2) → ((v k 1296 4793) ≠ 3) → False := allVals (v k 1296 4793)

private theorem l1016 (k : Nat) : ((v k 1296 4794) ≠ 0) → ((v k 1296 4794) ≠ 1) → ((v k 1296 4794) ≠ 2) → ((v k 1296 4794) ≠ 3) → False := allVals (v k 1296 4794)

private theorem l1037 (k : Nat) : ((v k 1296 4828) ≠ 0) → ((v k 1296 4828) ≠ 1) → ((v k 1296 4828) ≠ 2) → ((v k 1296 4828) ≠ 3) → False := allVals (v k 1296 4828)

private theorem l1044 (k : Nat) : ((v k 1296 4829) ≠ 0) → ((v k 1296 4829) ≠ 1) → ((v k 1296 4829) ≠ 2) → ((v k 1296 4829) ≠ 3) → False := allVals (v k 1296 4829)

private theorem l1051 (k : Nat) : ((v k 1296 4830) ≠ 0) → ((v k 1296 4830) ≠ 1) → ((v k 1296 4830) ≠ 2) → ((v k 1296 4830) ≠ 3) → False := allVals (v k 1296 4830)

private theorem l1065 (k : Nat) : ((v k 1296 4833) ≠ 0) → ((v k 1296 4833) ≠ 1) → ((v k 1296 4833) ≠ 2) → ((v k 1296 4833) ≠ 3) → False := allVals (v k 1296 4833)

private theorem l1066 (k : Nat) : ((v k 1296 4833) = 0) → ((v k 1296 4833) = 1) → False := distinct01 (v k 1296 4833)

private theorem l1068 (k : Nat) : ((v k 1296 4833) = 0) → ((v k 1296 4833) = 3) → False := distinct03 (v k 1296 4833)

private theorem l1070 (k : Nat) : ((v k 1296 4833) = 1) → ((v k 1296 4833) = 3) → False := distinct13 (v k 1296 4833)

private theorem l1072 (k : Nat) : ((v k 1296 4834) ≠ 0) → ((v k 1296 4834) ≠ 1) → ((v k 1296 4834) ≠ 2) → ((v k 1296 4834) ≠ 3) → False := allVals (v k 1296 4834)

private theorem l1074 (k : Nat) : ((v k 1296 4834) = 0) → ((v k 1296 4834) = 2) → False := distinct02 (v k 1296 4834)

private theorem l1079 (k : Nat) : ((v k 1296 4835) ≠ 0) → ((v k 1296 4835) ≠ 1) → ((v k 1296 4835) ≠ 2) → ((v k 1296 4835) ≠ 3) → False := allVals (v k 1296 4835)

private theorem l1080 (k : Nat) : ((v k 1296 4835) = 0) → ((v k 1296 4835) = 1) → False := distinct01 (v k 1296 4835)

private theorem l1086 (k : Nat) : ((v k 1296 4836) ≠ 0) → ((v k 1296 4836) ≠ 1) → ((v k 1296 4836) ≠ 2) → ((v k 1296 4836) ≠ 3) → False := allVals (v k 1296 4836)

private theorem l1093 (k : Nat) : ((v k 12 44) = 0) → ((v k 12 43) = 0) → False := m2x00 (v k 12 43) (v k 6 22) (eqAt k 2 43)

private theorem l1109 (k : Nat) : ((v k 18 65) = 1) → ((v k 18 64) ≠ 0) → False := money10 (v k 18 64) (eqAt k 3 64)

private theorem l1111 (k : Nat) : ((v k 18 65) = 2) → ((v k 18 64) ≠ 0) → False := money20 (v k 18 64) (eqAt k 3 64)

private theorem l1114 (k : Nat) : ((v k 18 65) = 3) → ((v k 18 64) ≠ 0) → False := money30 (v k 18 64) (eqAt k 3 64)

private theorem l1117 (k : Nat) : ((v k 18 67) = 0) → ((v k 18 66) = 0) → False := monex00 (v k 18 66) (eqAt k 3 66)

private theorem l1119 (k : Nat) : ((v k 18 67) = 1) → ((v k 18 66) ≠ 0) → False := money10 (v k 18 66) (eqAt k 3 66)

private theorem l1121 (k : Nat) : ((v k 18 67) = 2) → ((v k 18 66) ≠ 0) → False := money20 (v k 18 66) (eqAt k 3 66)

private theorem l1124 (k : Nat) : ((v k 18 67) = 3) → ((v k 18 66) ≠ 0) → False := money30 (v k 18 66) (eqAt k 3 66)

private theorem l1127 (k : Nat) : ((v k 24 88) = 0) → ((v k 24 87) = 0) → False := m2x00 (v k 24 87) (v k 12 44) (eqAt k 4 87)

private theorem l1143 (k : Nat) : ((v k 24 89) = 1) → ((v k 24 88) ≠ 0) → False := money10 (v k 24 88) (eqAt k 4 88)

private theorem l1145 (k : Nat) : ((v k 24 89) = 2) → ((v k 24 88) ≠ 0) → False := money20 (v k 24 88) (eqAt k 4 88)

private theorem l1148 (k : Nat) : ((v k 24 89) = 3) → ((v k 24 88) ≠ 0) → False := money30 (v k 24 88) (eqAt k 4 88)

private theorem l1152 (k : Nat) : ((v k 36 128) = 0) → ((v k 18 64) = 0) → False := m2x01 (v k 36 127) (v k 18 64) (eqAt k 6 127)

private theorem l1169 (k : Nat) : ((v k 36 129) = 1) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y10 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1172 (k : Nat) : ((v k 36 129) = 2) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y20 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1176 (k : Nat) : ((v k 36 129) = 3) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y30 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1177 (k : Nat) : ((v k 36 129) = 3) → ((v k 36 128) ≠ 1) → ((v k 12 43) ≠ 1) → False := m3y31 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1178 (k : Nat) : ((v k 36 129) = 3) → ((v k 36 128) ≠ 2) → ((v k 12 43) ≠ 2) → False := m3y32 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1179 (k : Nat) : ((v k 36 130) = 0) → ((v k 36 129) = 0) → False := m2x00 (v k 36 129) (v k 18 65) (eqAt k 6 129)

private theorem l1180 (k : Nat) : ((v k 36 130) = 0) → ((v k 18 65) = 0) → False := m2x01 (v k 36 129) (v k 18 65) (eqAt k 6 129)

private theorem l1195 (k : Nat) : ((v k 36 131) = 1) → ((v k 36 130) ≠ 0) → False := money10 (v k 36 130) (eqAt k 6 130)

private theorem l1197 (k : Nat) : ((v k 36 131) = 2) → ((v k 36 130) ≠ 0) → False := money20 (v k 36 130) (eqAt k 6 130)

private theorem l1198 (k : Nat) : ((v k 36 131) = 2) → ((v k 36 130) ≠ 1) → False := money21 (v k 36 130) (eqAt k 6 130)

private theorem l1200 (k : Nat) : ((v k 36 131) = 3) → ((v k 36 130) ≠ 0) → False := money30 (v k 36 130) (eqAt k 6 130)

private theorem l1201 (k : Nat) : ((v k 36 131) = 3) → ((v k 36 130) ≠ 1) → False := money31 (v k 36 130) (eqAt k 6 130)

private theorem l1203 (k : Nat) : ((v k 36 132) = 0) → ((v k 36 131) = 0) → False := m23x00 (v k 36 131) (v k 18 66) (v k 12 44) (eqAt k 6 131)

private theorem l1204 (k : Nat) : ((v k 36 132) = 0) → ((v k 18 66) = 0) → False := m23x01 (v k 36 131) (v k 18 66) (v k 12 44) (eqAt k 6 131)

private theorem l1206 (k : Nat) : ((v k 36 132) = 1) → ((v k 36 131) = 1) → False := m23x10 (v k 36 131) (v k 18 66) (v k 12 44) (eqAt k 6 131)

private theorem l1213 (k : Nat) : ((v k 36 132) = 2) → ((v k 36 131) ≠ 0) → ((v k 18 66) ≠ 0) → ((v k 12 44) ≠ 0) → False := m23y20 (v k 36 131) (v k 18 66) (v k 12 44) (eqAt k 6 131)

private theorem l1218 (k : Nat) : ((v k 36 132) = 3) → ((v k 36 131) ≠ 0) → ((v k 18 66) ≠ 0) → ((v k 12 44) ≠ 0) → False := m23y30 (v k 36 131) (v k 18 66) (v k 12 44) (eqAt k 6 131)

private theorem l1222 (k : Nat) : ((v k 36 133) = 1) → ((v k 36 132) = 1) → False := monex10 (v k 36 132) (eqAt k 6 132)

private theorem l1223 (k : Nat) : ((v k 36 133) = 1) → ((v k 36 132) ≠ 0) → False := money10 (v k 36 132) (eqAt k 6 132)

private theorem l1225 (k : Nat) : ((v k 36 133) = 2) → ((v k 36 132) ≠ 0) → False := money20 (v k 36 132) (eqAt k 6 132)

private theorem l1226 (k : Nat) : ((v k 36 133) = 2) → ((v k 36 132) ≠ 1) → False := money21 (v k 36 132) (eqAt k 6 132)

private theorem l1228 (k : Nat) : ((v k 36 133) = 3) → ((v k 36 132) ≠ 0) → False := money30 (v k 36 132) (eqAt k 6 132)

private theorem l1230 (k : Nat) : ((v k 36 133) = 3) → ((v k 36 132) ≠ 2) → False := money32 (v k 36 132) (eqAt k 6 132)

private theorem l1232 (k : Nat) : ((v k 48 178) = 0) → ((v k 24 89) = 0) → False := m2x01 (v k 48 177) (v k 24 89) (eqAt k 8 177)

private theorem l1247 (k : Nat) : ((v k 48 179) = 1) → ((v k 48 178) ≠ 0) → False := money10 (v k 48 178) (eqAt k 8 178)

private theorem l1249 (k : Nat) : ((v k 48 179) = 2) → ((v k 48 178) ≠ 0) → False := money20 (v k 48 178) (eqAt k 8 178)

private theorem l1252 (k : Nat) : ((v k 48 179) = 3) → ((v k 48 178) ≠ 0) → False := money30 (v k 48 178) (eqAt k 8 178)

private theorem l1257 (k : Nat) : ((v k 54 198) = 0) → ((v k 18 66) = 0) → False := m23x02 (v k 54 197) (v k 27 99) (v k 18 66) (eqAt k 9 197)

private theorem l1273 (k : Nat) : ((v k 54 199) = 0) → ((v k 54 198) = 0) → False := monex00 (v k 54 198) (eqAt k 9 198)

private theorem l1275 (k : Nat) : ((v k 54 199) = 1) → ((v k 54 198) ≠ 0) → False := money10 (v k 54 198) (eqAt k 9 198)

private theorem l1277 (k : Nat) : ((v k 54 199) = 2) → ((v k 54 198) ≠ 0) → False := money20 (v k 54 198) (eqAt k 9 198)

private theorem l1278 (k : Nat) : ((v k 54 199) = 2) → ((v k 54 198) ≠ 1) → False := money21 (v k 54 198) (eqAt k 9 198)

private theorem l1280 (k : Nat) : ((v k 54 199) = 3) → ((v k 54 198) ≠ 0) → False := money30 (v k 54 198) (eqAt k 9 198)

private theorem l1281 (k : Nat) : ((v k 54 199) = 3) → ((v k 54 198) ≠ 1) → False := money31 (v k 54 198) (eqAt k 9 198)

private theorem l1283 (k : Nat) : ((v k 54 200) = 0) → ((v k 54 199) = 0) → False := m2x00 (v k 54 199) (v k 27 100) (eqAt k 9 199)

private theorem l1298 (k : Nat) : ((v k 54 201) = 0) → ((v k 18 67) = 0) → False := m3x01 (v k 54 200) (v k 18 67) (eqAt k 9 200)

private theorem l1301 (k : Nat) : ((v k 54 201) = 1) → ((v k 54 200) ≠ 0) → ((v k 18 67) ≠ 0) → False := m3y10 (v k 54 200) (v k 18 67) (eqAt k 9 200)

private theorem l1304 (k : Nat) : ((v k 54 201) = 2) → ((v k 54 200) ≠ 0) → ((v k 18 67) ≠ 0) → False := m3y20 (v k 54 200) (v k 18 67) (eqAt k 9 200)

private theorem l1308 (k : Nat) : ((v k 54 201) = 3) → ((v k 54 200) ≠ 0) → ((v k 18 67) ≠ 0) → False := m3y30 (v k 54 200) (v k 18 67) (eqAt k 9 200)

private theorem l1312 (k : Nat) : ((v k 72 260) = 0) → ((v k 36 130) = 0) → False := m2x01 (v k 72 259) (v k 36 130) (eqAt k 12 259)

private theorem l1329 (k : Nat) : ((v k 72 261) = 1) → ((v k 72 260) ≠ 0) → ((v k 24 87) ≠ 0) → False := m3y10 (v k 72 260) (v k 24 87) (eqAt k 12 260)

private theorem l1332 (k : Nat) : ((v k 72 261) = 2) → ((v k 72 260) ≠ 0) → ((v k 24 87) ≠ 0) → False := m3y20 (v k 72 260) (v k 24 87) (eqAt k 12 260)

private theorem l1336 (k : Nat) : ((v k 72 261) = 3) → ((v k 72 260) ≠ 0) → ((v k 24 87) ≠ 0) → False := m3y30 (v k 72 260) (v k 24 87) (eqAt k 12 260)

private theorem l1337 (k : Nat) : ((v k 72 261) = 3) → ((v k 72 260) ≠ 1) → ((v k 24 87) ≠ 1) → False := m3y31 (v k 72 260) (v k 24 87) (eqAt k 12 260)

private theorem l1338 (k : Nat) : ((v k 72 261) = 3) → ((v k 72 260) ≠ 2) → ((v k 24 87) ≠ 2) → False := m3y32 (v k 72 260) (v k 24 87) (eqAt k 12 260)

private theorem l1339 (k : Nat) : ((v k 72 262) = 0) → ((v k 72 261) = 0) → False := m2x00 (v k 72 261) (v k 36 131) (eqAt k 12 261)

private theorem l1340 (k : Nat) : ((v k 72 262) = 0) → ((v k 36 131) = 0) → False := m2x01 (v k 72 261) (v k 36 131) (eqAt k 12 261)

private theorem l1355 (k : Nat) : ((v k 72 263) = 1) → ((v k 72 262) ≠ 0) → False := money10 (v k 72 262) (eqAt k 12 262)

private theorem l1357 (k : Nat) : ((v k 72 263) = 2) → ((v k 72 262) ≠ 0) → False := money20 (v k 72 262) (eqAt k 12 262)

private theorem l1358 (k : Nat) : ((v k 72 263) = 2) → ((v k 72 262) ≠ 1) → False := money21 (v k 72 262) (eqAt k 12 262)

private theorem l1360 (k : Nat) : ((v k 72 263) = 3) → ((v k 72 262) ≠ 0) → False := money30 (v k 72 262) (eqAt k 12 262)

private theorem l1362 (k : Nat) : ((v k 72 263) = 3) → ((v k 72 262) ≠ 2) → False := money32 (v k 72 262) (eqAt k 12 262)

private theorem l1363 (k : Nat) : ((v k 72 264) = 0) → ((v k 72 263) = 0) → False := m23x00 (v k 72 263) (v k 36 132) (v k 24 88) (eqAt k 12 263)

private theorem l1364 (k : Nat) : ((v k 72 264) = 0) → ((v k 36 132) = 0) → False := m23x01 (v k 72 263) (v k 36 132) (v k 24 88) (eqAt k 12 263)

private theorem l1365 (k : Nat) : ((v k 72 264) = 0) → ((v k 24 88) = 0) → False := m23x02 (v k 72 263) (v k 36 132) (v k 24 88) (eqAt k 12 263)

private theorem l1374 (k : Nat) : ((v k 72 264) = 2) → ((v k 72 263) ≠ 1) → ((v k 36 132) ≠ 1) → ((v k 24 88) ≠ 1) → False := m23y21 (v k 72 263) (v k 36 132) (v k 24 88) (eqAt k 12 263)

private theorem l1380 (k : Nat) : ((v k 72 264) = 3) → ((v k 72 263) ≠ 2) → ((v k 36 132) ≠ 2) → ((v k 24 88) ≠ 2) → False := m23y32 (v k 72 263) (v k 36 132) (v k 24 88) (eqAt k 12 263)

private theorem l1381 (k : Nat) : ((v k 72 265) = 0) → ((v k 72 264) = 0) → False := monex00 (v k 72 264) (eqAt k 12 264)

private theorem l1383 (k : Nat) : ((v k 72 265) = 1) → ((v k 72 264) ≠ 0) → False := money10 (v k 72 264) (eqAt k 12 264)

private theorem l1385 (k : Nat) : ((v k 72 265) = 2) → ((v k 72 264) ≠ 0) → False := money20 (v k 72 264) (eqAt k 12 264)

private theorem l1386 (k : Nat) : ((v k 72 265) = 2) → ((v k 72 264) ≠ 1) → False := money21 (v k 72 264) (eqAt k 12 264)

private theorem l1388 (k : Nat) : ((v k 72 265) = 3) → ((v k 72 264) ≠ 0) → False := money30 (v k 72 264) (eqAt k 12 264)

private theorem l1390 (k : Nat) : ((v k 72 265) = 3) → ((v k 72 264) ≠ 2) → False := money32 (v k 72 264) (eqAt k 12 264)

private theorem l1391 (k : Nat) : ((v k 72 266) = 0) → ((v k 72 265) = 0) → False := m2x00 (v k 72 265) (v k 36 133) (eqAt k 12 265)

private theorem l1392 (k : Nat) : ((v k 72 266) = 0) → ((v k 36 133) = 0) → False := m2x01 (v k 72 265) (v k 36 133) (eqAt k 12 265)

private theorem l1406 (k : Nat) : ((v k 108 396) = 0) → ((v k 54 198) = 0) → False := m23x01 (v k 108 395) (v k 54 198) (v k 36 132) (eqAt k 18 395)

private theorem l1407 (k : Nat) : ((v k 108 396) = 0) → ((v k 36 132) = 0) → False := m23x02 (v k 108 395) (v k 54 198) (v k 36 132) (eqAt k 18 395)

private theorem l1425 (k : Nat) : ((v k 108 397) = 1) → ((v k 108 396) ≠ 0) → False := money10 (v k 108 396) (eqAt k 18 396)

private theorem l1427 (k : Nat) : ((v k 108 397) = 2) → ((v k 108 396) ≠ 0) → False := money20 (v k 108 396) (eqAt k 18 396)

private theorem l1430 (k : Nat) : ((v k 108 397) = 3) → ((v k 108 396) ≠ 0) → False := money30 (v k 108 396) (eqAt k 18 396)

private theorem l1433 (k : Nat) : ((v k 108 398) = 0) → ((v k 108 397) = 0) → False := m2x00 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1434 (k : Nat) : ((v k 108 398) = 0) → ((v k 54 199) = 0) → False := m2x01 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1436 (k : Nat) : ((v k 108 398) = 1) → ((v k 54 199) = 1) → False := m2x11 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1440 (k : Nat) : ((v k 108 398) = 2) → ((v k 108 397) ≠ 0) → ((v k 54 199) ≠ 0) → False := m2y20 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1441 (k : Nat) : ((v k 108 398) = 2) → ((v k 108 397) ≠ 1) → ((v k 54 199) ≠ 1) → False := m2y21 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1444 (k : Nat) : ((v k 108 398) = 3) → ((v k 108 397) ≠ 0) → ((v k 54 199) ≠ 0) → False := m2y30 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1445 (k : Nat) : ((v k 108 398) = 3) → ((v k 108 397) ≠ 1) → ((v k 54 199) ≠ 1) → False := m2y31 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1446 (k : Nat) : ((v k 108 398) = 3) → ((v k 108 397) ≠ 2) → ((v k 54 199) ≠ 2) → False := m2y32 (v k 108 397) (v k 54 199) (eqAt k 18 397)

private theorem l1448 (k : Nat) : ((v k 108 399) = 0) → ((v k 36 133) = 0) → False := m3x01 (v k 108 398) (v k 36 133) (eqAt k 18 398)

private theorem l1461 (k : Nat) : ((v k 108 400) = 0) → ((v k 108 399) = 0) → False := m2x00 (v k 108 399) (v k 54 200) (eqAt k 18 399)

private theorem l1465 (k : Nat) : ((v k 108 400) = 1) → ((v k 108 399) ≠ 0) → ((v k 54 200) ≠ 0) → False := m2y10 (v k 108 399) (v k 54 200) (eqAt k 18 399)

private theorem l1468 (k : Nat) : ((v k 108 400) = 2) → ((v k 108 399) ≠ 0) → ((v k 54 200) ≠ 0) → False := m2y20 (v k 108 399) (v k 54 200) (eqAt k 18 399)

private theorem l1472 (k : Nat) : ((v k 108 400) = 3) → ((v k 108 399) ≠ 0) → ((v k 54 200) ≠ 0) → False := m2y30 (v k 108 399) (v k 54 200) (eqAt k 18 399)

private theorem l1475 (k : Nat) : ((v k 108 401) = 0) → ((v k 108 400) = 0) → False := monex00 (v k 108 400) (eqAt k 18 400)

private theorem l1477 (k : Nat) : ((v k 108 401) = 1) → ((v k 108 400) ≠ 0) → False := money10 (v k 108 400) (eqAt k 18 400)

private theorem l1479 (k : Nat) : ((v k 108 401) = 2) → ((v k 108 400) ≠ 0) → False := money20 (v k 108 400) (eqAt k 18 400)

private theorem l1480 (k : Nat) : ((v k 108 401) = 2) → ((v k 108 400) ≠ 1) → False := money21 (v k 108 400) (eqAt k 18 400)

private theorem l1482 (k : Nat) : ((v k 108 401) = 3) → ((v k 108 400) ≠ 0) → False := money30 (v k 108 400) (eqAt k 18 400)

private theorem l1483 (k : Nat) : ((v k 108 401) = 3) → ((v k 108 400) ≠ 1) → False := money31 (v k 108 400) (eqAt k 18 400)

private theorem l1485 (k : Nat) : ((v k 108 402) = 0) → ((v k 108 401) = 0) → False := m23x00 (v k 108 401) (v k 54 201) (v k 36 134) (eqAt k 18 401)

private theorem l1486 (k : Nat) : ((v k 108 402) = 0) → ((v k 54 201) = 0) → False := m23x01 (v k 108 401) (v k 54 201) (v k 36 134) (eqAt k 18 401)

private theorem l1505 (k : Nat) : ((v k 108 403) = 1) → ((v k 108 402) ≠ 0) → False := money10 (v k 108 402) (eqAt k 18 402)

private theorem l1507 (k : Nat) : ((v k 108 403) = 2) → ((v k 108 402) ≠ 0) → False := money20 (v k 108 402) (eqAt k 18 402)

private theorem l1508 (k : Nat) : ((v k 108 403) = 2) → ((v k 108 402) ≠ 1) → False := money21 (v k 108 402) (eqAt k 18 402)

private theorem l1510 (k : Nat) : ((v k 108 403) = 3) → ((v k 108 402) ≠ 0) → False := money30 (v k 108 402) (eqAt k 18 402)

private theorem l1512 (k : Nat) : ((v k 108 403) = 3) → ((v k 108 402) ≠ 2) → False := money32 (v k 108 402) (eqAt k 18 402)

private theorem l1514 (k : Nat) : ((v k 144 526) = 0) → ((v k 72 263) = 0) → False := m2x01 (v k 144 525) (v k 72 263) (eqAt k 24 525)

private theorem l1529 (k : Nat) : ((v k 144 527) = 1) → ((v k 144 526) ≠ 0) → False := money10 (v k 144 526) (eqAt k 24 526)

private theorem l1531 (k : Nat) : ((v k 144 527) = 2) → ((v k 144 526) ≠ 0) → False := money20 (v k 144 526) (eqAt k 24 526)

private theorem l1534 (k : Nat) : ((v k 144 527) = 3) → ((v k 144 526) ≠ 0) → False := money30 (v k 144 526) (eqAt k 24 526)

private theorem l1536 (k : Nat) : ((v k 144 527) = 3) → ((v k 144 526) ≠ 2) → False := money32 (v k 144 526) (eqAt k 24 526)

private theorem l1537 (k : Nat) : ((v k 144 528) = 0) → ((v k 144 527) = 0) → False := m23x00 (v k 144 527) (v k 72 264) (v k 48 176) (eqAt k 24 527)

private theorem l1541 (k : Nat) : ((v k 144 528) = 1) → ((v k 72 264) = 1) → False := m23x11 (v k 144 527) (v k 72 264) (v k 48 176) (eqAt k 24 527)

private theorem l1557 (k : Nat) : ((v k 144 529) = 1) → ((v k 144 528) ≠ 0) → False := money10 (v k 144 528) (eqAt k 24 528)

private theorem l1560 (k : Nat) : ((v k 144 529) = 2) → ((v k 144 528) ≠ 1) → False := money21 (v k 144 528) (eqAt k 24 528)

private theorem l1563 (k : Nat) : ((v k 144 529) = 3) → ((v k 144 528) ≠ 1) → False := money31 (v k 144 528) (eqAt k 24 528)

private theorem l1566 (k : Nat) : ((v k 144 530) = 0) → ((v k 72 265) = 0) → False := m2x01 (v k 144 529) (v k 72 265) (eqAt k 24 529)

private theorem l1573 (k : Nat) : ((v k 144 530) = 2) → ((v k 144 529) ≠ 1) → ((v k 72 265) ≠ 1) → False := m2y21 (v k 144 529) (v k 72 265) (eqAt k 24 529)

private theorem l1578 (k : Nat) : ((v k 144 530) = 3) → ((v k 144 529) ≠ 2) → ((v k 72 265) ≠ 2) → False := m2y32 (v k 144 529) (v k 72 265) (eqAt k 24 529)

private theorem l1580 (k : Nat) : ((v k 144 537) = 0) → ((v k 48 179) = 0) → False := m3x01 (v k 144 536) (v k 48 179) (eqAt k 24 536)

private theorem l1595 (k : Nat) : ((v k 162 594) = 0) → ((v k 54 198) = 0) → False := m23x02 (v k 162 593) (v k 81 297) (v k 54 198) (eqAt k 27 593)

private theorem l1613 (k : Nat) : ((v k 162 595) = 1) → ((v k 162 594) ≠ 0) → False := money10 (v k 162 594) (eqAt k 27 594)

private theorem l1615 (k : Nat) : ((v k 162 595) = 2) → ((v k 162 594) ≠ 0) → False := money20 (v k 162 594) (eqAt k 27 594)

private theorem l1618 (k : Nat) : ((v k 162 595) = 3) → ((v k 162 594) ≠ 0) → False := money30 (v k 162 594) (eqAt k 27 594)

private theorem l1621 (k : Nat) : ((v k 162 596) = 0) → ((v k 162 595) = 0) → False := m2x00 (v k 162 595) (v k 81 298) (eqAt k 27 595)

private theorem l1635 (k : Nat) : ((v k 162 597) = 0) → ((v k 162 596) = 0) → False := m3x00 (v k 162 596) (v k 54 199) (eqAt k 27 596)

private theorem l1636 (k : Nat) : ((v k 162 597) = 0) → ((v k 54 199) = 0) → False := m3x01 (v k 162 596) (v k 54 199) (eqAt k 27 596)

private theorem l1643 (k : Nat) : ((v k 162 597) = 2) → ((v k 162 596) ≠ 1) → ((v k 54 199) ≠ 1) → False := m3y21 (v k 162 596) (v k 54 199) (eqAt k 27 596)

private theorem l1647 (k : Nat) : ((v k 162 597) = 3) → ((v k 162 596) ≠ 1) → ((v k 54 199) ≠ 1) → False := m3y31 (v k 162 596) (v k 54 199) (eqAt k 27 596)

private theorem l1653 (k : Nat) : ((v k 162 603) = 1) → ((v k 162 602) ≠ 0) → ((v k 54 201) ≠ 0) → False := m3y10 (v k 162 602) (v k 54 201) (eqAt k 27 602)

private theorem l1656 (k : Nat) : ((v k 162 603) = 2) → ((v k 162 602) ≠ 0) → ((v k 54 201) ≠ 0) → False := m3y20 (v k 162 602) (v k 54 201) (eqAt k 27 602)

private theorem l1660 (k : Nat) : ((v k 162 603) = 3) → ((v k 162 602) ≠ 0) → ((v k 54 201) ≠ 0) → False := m3y30 (v k 162 602) (v k 54 201) (eqAt k 27 602)

private theorem l1664 (k : Nat) : ((v k 216 794) = 0) → ((v k 108 397) = 0) → False := m2x01 (v k 216 793) (v k 108 397) (eqAt k 36 793)

private theorem l1678 (k : Nat) : ((v k 216 795) = 0) → ((v k 72 265) = 0) → False := m3x01 (v k 216 794) (v k 72 265) (eqAt k 36 794)

private theorem l1695 (k : Nat) : ((v k 216 796) = 1) → ((v k 216 795) ≠ 0) → ((v k 108 398) ≠ 0) → False := m2y10 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l1698 (k : Nat) : ((v k 216 796) = 2) → ((v k 216 795) ≠ 0) → ((v k 108 398) ≠ 0) → False := m2y20 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l1702 (k : Nat) : ((v k 216 796) = 3) → ((v k 216 795) ≠ 0) → ((v k 108 398) ≠ 0) → False := m2y30 (v k 216 795) (v k 108 398) (eqAt k 36 795)

private theorem l1705 (k : Nat) : ((v k 216 797) = 0) → ((v k 216 796) = 0) → False := monex00 (v k 216 796) (eqAt k 36 796)

private theorem l1721 (k : Nat) : ((v k 216 798) = 1) → ((v k 216 797) ≠ 0) → ((v k 108 399) ≠ 0) → ((v k 72 266) ≠ 0) → False := m23y10 (v k 216 797) (v k 108 399) (v k 72 266) (eqAt k 36 797)

private theorem l1725 (k : Nat) : ((v k 216 798) = 2) → ((v k 216 797) ≠ 0) → ((v k 108 399) ≠ 0) → ((v k 72 266) ≠ 0) → False := m23y20 (v k 216 797) (v k 108 399) (v k 72 266) (eqAt k 36 797)

private theorem l1730 (k : Nat) : ((v k 216 798) = 3) → ((v k 216 797) ≠ 0) → ((v k 108 399) ≠ 0) → ((v k 72 266) ≠ 0) → False := m23y30 (v k 216 797) (v k 108 399) (v k 72 266) (eqAt k 36 797)

private theorem l1733 (k : Nat) : ((v k 216 799) = 0) → ((v k 216 798) = 0) → False := monex00 (v k 216 798) (eqAt k 36 798)

private theorem l1738 (k : Nat) : ((v k 216 799) = 2) → ((v k 216 798) ≠ 1) → False := money21 (v k 216 798) (eqAt k 36 798)

private theorem l1741 (k : Nat) : ((v k 216 799) = 3) → ((v k 216 798) ≠ 1) → False := money31 (v k 216 798) (eqAt k 36 798)

private theorem l1744 (k : Nat) : ((v k 216 804) = 0) → ((v k 108 402) = 0) → False := m23x01 (v k 216 803) (v k 108 402) (v k 72 268) (eqAt k 36 803)

private theorem l1763 (k : Nat) : ((v k 216 805) = 1) → ((v k 216 804) ≠ 0) → False := money10 (v k 216 804) (eqAt k 36 804)

private theorem l1765 (k : Nat) : ((v k 216 805) = 2) → ((v k 216 804) ≠ 0) → False := money20 (v k 216 804) (eqAt k 36 804)

private theorem l1766 (k : Nat) : ((v k 216 805) = 2) → ((v k 216 804) ≠ 1) → False := money21 (v k 216 804) (eqAt k 36 804)

private theorem l1768 (k : Nat) : ((v k 216 805) = 3) → ((v k 216 804) ≠ 0) → False := money30 (v k 216 804) (eqAt k 36 804)

private theorem l1769 (k : Nat) : ((v k 216 805) = 3) → ((v k 216 804) ≠ 1) → False := money31 (v k 216 804) (eqAt k 36 804)

private theorem l1771 (k : Nat) : ((v k 216 806) = 0) → ((v k 216 805) = 0) → False := m2x00 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1772 (k : Nat) : ((v k 216 806) = 0) → ((v k 108 403) = 0) → False := m2x01 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1773 (k : Nat) : ((v k 216 806) = 1) → ((v k 216 805) = 1) → False := m2x10 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1776 (k : Nat) : ((v k 216 806) = 2) → ((v k 216 805) = 2) → False := m2x20 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1778 (k : Nat) : ((v k 216 806) = 2) → ((v k 216 805) ≠ 0) → ((v k 108 403) ≠ 0) → False := m2y20 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1779 (k : Nat) : ((v k 216 806) = 2) → ((v k 216 805) ≠ 1) → ((v k 108 403) ≠ 1) → False := m2y21 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1783 (k : Nat) : ((v k 216 806) = 3) → ((v k 216 805) ≠ 1) → ((v k 108 403) ≠ 1) → False := m2y31 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1784 (k : Nat) : ((v k 216 806) = 3) → ((v k 216 805) ≠ 2) → ((v k 108 403) ≠ 2) → False := m2y32 (v k 216 805) (v k 108 403) (eqAt k 36 805)

private theorem l1786 (k : Nat) : ((v k 324 1191) = 0) → ((v k 108 397) = 0) → False := m3x01 (v k 324 1190) (v k 108 397) (eqAt k 54 1190)

private theorem l1802 (k : Nat) : ((v k 324 1192) = 1) → ((v k 162 596) = 1) → False := m2x11 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l1803 (k : Nat) : ((v k 324 1192) = 1) → ((v k 324 1191) ≠ 0) → ((v k 162 596) ≠ 0) → False := m2y10 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l1806 (k : Nat) : ((v k 324 1192) = 2) → ((v k 324 1191) ≠ 0) → ((v k 162 596) ≠ 0) → False := m2y20 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l1810 (k : Nat) : ((v k 324 1192) = 3) → ((v k 324 1191) ≠ 0) → ((v k 162 596) ≠ 0) → False := m2y30 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l1811 (k : Nat) : ((v k 324 1192) = 3) → ((v k 324 1191) ≠ 1) → ((v k 162 596) ≠ 1) → False := m2y31 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l1812 (k : Nat) : ((v k 324 1192) = 3) → ((v k 324 1191) ≠ 2) → ((v k 162 596) ≠ 2) → False := m2y32 (v k 324 1191) (v k 162 596) (eqAt k 54 1191)

private theorem l1813 (k : Nat) : ((v k 324 1193) = 0) → ((v k 324 1192) = 0) → False := monex00 (v k 324 1192) (eqAt k 54 1192)

private theorem l1815 (k : Nat) : ((v k 324 1193) = 1) → ((v k 324 1192) ≠ 0) → False := money10 (v k 324 1192) (eqAt k 54 1192)

private theorem l1817 (k : Nat) : ((v k 324 1193) = 2) → ((v k 324 1192) ≠ 0) → False := money20 (v k 324 1192) (eqAt k 54 1192)

private theorem l1818 (k : Nat) : ((v k 324 1193) = 2) → ((v k 324 1192) ≠ 1) → False := money21 (v k 324 1192) (eqAt k 54 1192)

private theorem l1820 (k : Nat) : ((v k 324 1193) = 3) → ((v k 324 1192) ≠ 0) → False := money30 (v k 324 1192) (eqAt k 54 1192)

private theorem l1821 (k : Nat) : ((v k 324 1193) = 3) → ((v k 324 1192) ≠ 1) → False := money31 (v k 324 1192) (eqAt k 54 1192)

private theorem l1826 (k : Nat) : ((v k 324 1194) = 1) → ((v k 324 1193) = 1) → False := m23x10 (v k 324 1193) (v k 162 597) (v k 108 398) (eqAt k 54 1193)

private theorem l1827 (k : Nat) : ((v k 324 1194) = 1) → ((v k 162 597) = 1) → False := m23x11 (v k 324 1193) (v k 162 597) (v k 108 398) (eqAt k 54 1193)

private theorem l1828 (k : Nat) : ((v k 324 1194) = 1) → ((v k 108 398) = 1) → False := m23x12 (v k 324 1193) (v k 162 597) (v k 108 398) (eqAt k 54 1193)

private theorem l1832 (k : Nat) : ((v k 324 1194) = 2) → ((v k 108 398) = 2) → False := m23x22 (v k 324 1193) (v k 162 597) (v k 108 398) (eqAt k 54 1193)

private theorem l1833 (k : Nat) : ((v k 324 1194) = 2) → ((v k 324 1193) ≠ 0) → ((v k 162 597) ≠ 0) → ((v k 108 398) ≠ 0) → False := m23y20 (v k 324 1193) (v k 162 597) (v k 108 398) (eqAt k 54 1193)

private theorem l1843 (k : Nat) : ((v k 324 1200) = 0) → ((v k 108 400) = 0) → False := m23x02 (v k 324 1199) (v k 162 600) (v k 108 400) (eqAt k 54 1199)

private theorem l1861 (k : Nat) : ((v k 324 1201) = 1) → ((v k 324 1200) ≠ 0) → False := money10 (v k 324 1200) (eqAt k 54 1200)

private theorem l1863 (k : Nat) : ((v k 324 1201) = 2) → ((v k 324 1200) ≠ 0) → False := money20 (v k 324 1200) (eqAt k 54 1200)

private theorem l1866 (k : Nat) : ((v k 324 1201) = 3) → ((v k 324 1200) ≠ 0) → False := money30 (v k 324 1200) (eqAt k 54 1200)

private theorem l1868 (k : Nat) : ((v k 324 1201) = 3) → ((v k 324 1200) ≠ 2) → False := money32 (v k 324 1200) (eqAt k 54 1200)

private theorem l1869 (k : Nat) : ((v k 324 1202) = 0) → ((v k 324 1201) = 0) → False := m2x00 (v k 324 1201) (v k 162 601) (eqAt k 54 1201)

private theorem l1886 (k : Nat) : ((v k 324 1203) = 1) → ((v k 108 401) = 1) → False := m3x11 (v k 324 1202) (v k 108 401) (eqAt k 54 1202)

private theorem l1890 (k : Nat) : ((v k 324 1203) = 2) → ((v k 324 1202) ≠ 0) → ((v k 108 401) ≠ 0) → False := m3y20 (v k 324 1202) (v k 108 401) (eqAt k 54 1202)

private theorem l1894 (k : Nat) : ((v k 324 1203) = 3) → ((v k 324 1202) ≠ 0) → ((v k 108 401) ≠ 0) → False := m3y30 (v k 324 1202) (v k 108 401) (eqAt k 54 1202)

private theorem l1897 (k : Nat) : ((v k 324 1204) = 0) → ((v k 324 1203) = 0) → False := m2x00 (v k 324 1203) (v k 162 602) (eqAt k 54 1203)

private theorem l1898 (k : Nat) : ((v k 324 1204) = 0) → ((v k 162 602) = 0) → False := m2x01 (v k 324 1203) (v k 162 602) (eqAt k 54 1203)

private theorem l1913 (k : Nat) : ((v k 324 1205) = 1) → ((v k 324 1204) ≠ 0) → False := money10 (v k 324 1204) (eqAt k 54 1204)

private theorem l1915 (k : Nat) : ((v k 324 1205) = 2) → ((v k 324 1204) ≠ 0) → False := money20 (v k 324 1204) (eqAt k 54 1204)

private theorem l1918 (k : Nat) : ((v k 324 1205) = 3) → ((v k 324 1204) ≠ 0) → False := money30 (v k 324 1204) (eqAt k 54 1204)

private theorem l1920 (k : Nat) : ((v k 324 1205) = 3) → ((v k 324 1204) ≠ 2) → False := money32 (v k 324 1204) (eqAt k 54 1204)

private theorem l1921 (k : Nat) : ((v k 324 1206) = 0) → ((v k 324 1205) = 0) → False := m23x00 (v k 324 1205) (v k 162 603) (v k 108 402) (eqAt k 54 1205)

private theorem l1922 (k : Nat) : ((v k 324 1206) = 0) → ((v k 162 603) = 0) → False := m23x01 (v k 324 1205) (v k 162 603) (v k 108 402) (eqAt k 54 1205)

private theorem l1923 (k : Nat) : ((v k 324 1206) = 0) → ((v k 108 402) = 0) → False := m23x02 (v k 324 1205) (v k 162 603) (v k 108 402) (eqAt k 54 1205)

private theorem l1941 (k : Nat) : ((v k 324 1207) = 1) → ((v k 324 1206) ≠ 0) → False := money10 (v k 324 1206) (eqAt k 54 1206)

private theorem l1943 (k : Nat) : ((v k 324 1207) = 2) → ((v k 324 1206) ≠ 0) → False := money20 (v k 324 1206) (eqAt k 54 1206)

private theorem l1946 (k : Nat) : ((v k 324 1207) = 3) → ((v k 324 1206) ≠ 0) → False := money30 (v k 324 1206) (eqAt k 54 1206)

private theorem l1949 (k : Nat) : ((v k 324 1208) = 0) → ((v k 324 1207) = 0) → False := m2x00 (v k 324 1207) (v k 162 604) (eqAt k 54 1207)

private theorem l1964 (k : Nat) : ((v k 324 1209) = 0) → ((v k 108 403) = 0) → False := m3x01 (v k 324 1208) (v k 108 403) (eqAt k 54 1208)

private theorem l1966 (k : Nat) : ((v k 324 1209) = 1) → ((v k 108 403) = 1) → False := m3x11 (v k 324 1208) (v k 108 403) (eqAt k 54 1208)

private theorem l1970 (k : Nat) : ((v k 324 1209) = 2) → ((v k 324 1208) ≠ 0) → ((v k 108 403) ≠ 0) → False := m3y20 (v k 324 1208) (v k 108 403) (eqAt k 54 1208)

private theorem l1974 (k : Nat) : ((v k 324 1209) = 3) → ((v k 324 1208) ≠ 0) → ((v k 108 403) ≠ 0) → False := m3y30 (v k 324 1208) (v k 108 403) (eqAt k 54 1208)

private theorem l1978 (k : Nat) : ((v k 432 1587) = 0) → ((v k 144 529) = 0) → False := m3x01 (v k 432 1586) (v k 144 529) (eqAt k 72 1586)

private theorem l1995 (k : Nat) : ((v k 432 1588) = 1) → ((v k 432 1587) ≠ 0) → ((v k 216 794) ≠ 0) → False := m2y10 (v k 432 1587) (v k 216 794) (eqAt k 72 1587)

private theorem l1998 (k : Nat) : ((v k 432 1588) = 2) → ((v k 432 1587) ≠ 0) → ((v k 216 794) ≠ 0) → False := m2y20 (v k 432 1587) (v k 216 794) (eqAt k 72 1587)

private theorem l2002 (k : Nat) : ((v k 432 1588) = 3) → ((v k 432 1587) ≠ 0) → ((v k 216 794) ≠ 0) → False := m2y30 (v k 432 1587) (v k 216 794) (eqAt k 72 1587)

private theorem l2005 (k : Nat) : ((v k 432 1589) = 0) → ((v k 432 1588) = 0) → False := monex00 (v k 432 1588) (eqAt k 72 1588)

private theorem l2020 (k : Nat) : ((v k 432 1590) = 1) → ((v k 144 530) = 1) → False := m23x12 (v k 432 1589) (v k 216 795) (v k 144 530) (eqAt k 72 1589)

private theorem l2025 (k : Nat) : ((v k 432 1590) = 2) → ((v k 432 1589) ≠ 0) → ((v k 216 795) ≠ 0) → ((v k 144 530) ≠ 0) → False := m23y20 (v k 432 1589) (v k 216 795) (v k 144 530) (eqAt k 72 1589)

private theorem l2030 (k : Nat) : ((v k 432 1590) = 3) → ((v k 432 1589) ≠ 0) → ((v k 216 795) ≠ 0) → ((v k 144 530) ≠ 0) → False := m23y30 (v k 432 1589) (v k 216 795) (v k 144 530) (eqAt k 72 1589)

private theorem l2033 (k : Nat) : ((v k 432 1591) = 0) → ((v k 432 1590) = 0) → False := monex00 (v k 432 1590) (eqAt k 72 1590)

private theorem l2037 (k : Nat) : ((v k 432 1591) = 2) → ((v k 432 1590) ≠ 0) → False := money20 (v k 432 1590) (eqAt k 72 1590)

private theorem l2038 (k : Nat) : ((v k 432 1591) = 2) → ((v k 432 1590) ≠ 1) → False := money21 (v k 432 1590) (eqAt k 72 1590)

private theorem l2040 (k : Nat) : ((v k 432 1591) = 3) → ((v k 432 1590) ≠ 0) → False := money30 (v k 432 1590) (eqAt k 72 1590)

private theorem l2041 (k : Nat) : ((v k 432 1591) = 3) → ((v k 432 1590) ≠ 1) → False := money31 (v k 432 1590) (eqAt k 72 1590)

private theorem l2044 (k : Nat) : ((v k 432 1592) = 0) → ((v k 216 796) = 0) → False := m2x01 (v k 432 1591) (v k 216 796) (eqAt k 72 1591)

private theorem l2045 (k : Nat) : ((v k 432 1592) = 1) → ((v k 432 1591) = 1) → False := m2x10 (v k 432 1591) (v k 216 796) (eqAt k 72 1591)

private theorem l2056 (k : Nat) : ((v k 432 1592) = 3) → ((v k 432 1591) ≠ 2) → ((v k 216 796) ≠ 2) → False := m2y32 (v k 432 1591) (v k 216 796) (eqAt k 72 1591)

private theorem l2058 (k : Nat) : ((v k 432 1596) = 0) → ((v k 216 798) = 0) → False := m23x01 (v k 432 1595) (v k 216 798) (v k 144 532) (eqAt k 72 1595)

private theorem l2077 (k : Nat) : ((v k 432 1597) = 1) → ((v k 432 1596) ≠ 0) → False := money10 (v k 432 1596) (eqAt k 72 1596)

private theorem l2079 (k : Nat) : ((v k 432 1597) = 2) → ((v k 432 1596) ≠ 0) → False := money20 (v k 432 1596) (eqAt k 72 1596)

private theorem l2080 (k : Nat) : ((v k 432 1597) = 2) → ((v k 432 1596) ≠ 1) → False := money21 (v k 432 1596) (eqAt k 72 1596)

private theorem l2082 (k : Nat) : ((v k 432 1597) = 3) → ((v k 432 1596) ≠ 0) → False := money30 (v k 432 1596) (eqAt k 72 1596)

private theorem l2084 (k : Nat) : ((v k 432 1597) = 3) → ((v k 432 1596) ≠ 2) → False := money32 (v k 432 1596) (eqAt k 72 1596)

private theorem l2085 (k : Nat) : ((v k 432 1598) = 0) → ((v k 432 1597) = 0) → False := m2x00 (v k 432 1597) (v k 216 799) (eqAt k 72 1597)

private theorem l2088 (k : Nat) : ((v k 432 1598) = 1) → ((v k 216 799) = 1) → False := m2x11 (v k 432 1597) (v k 216 799) (eqAt k 72 1597)

private theorem l2098 (k : Nat) : ((v k 432 1598) = 3) → ((v k 432 1597) ≠ 2) → ((v k 216 799) ≠ 2) → False := m2y32 (v k 432 1597) (v k 216 799) (eqAt k 72 1597)

private theorem l2100 (k : Nat) : ((v k 432 1608) = 0) → ((v k 216 804) = 0) → False := m23x01 (v k 432 1607) (v k 216 804) (v k 144 536) (eqAt k 72 1607)

private theorem l2119 (k : Nat) : ((v k 432 1609) = 1) → ((v k 432 1608) ≠ 0) → False := money10 (v k 432 1608) (eqAt k 72 1608)

private theorem l2121 (k : Nat) : ((v k 432 1609) = 2) → ((v k 432 1608) ≠ 0) → False := money20 (v k 432 1608) (eqAt k 72 1608)

private theorem l2124 (k : Nat) : ((v k 432 1609) = 3) → ((v k 432 1608) ≠ 0) → False := money30 (v k 432 1608) (eqAt k 72 1608)

private theorem l2127 (k : Nat) : ((v k 432 1610) = 0) → ((v k 432 1609) = 0) → False := m2x00 (v k 432 1609) (v k 216 805) (eqAt k 72 1609)

private theorem l2128 (k : Nat) : ((v k 432 1610) = 0) → ((v k 216 805) = 0) → False := m2x01 (v k 432 1609) (v k 216 805) (eqAt k 72 1609)

private theorem l2130 (k : Nat) : ((v k 432 1610) = 1) → ((v k 216 805) = 1) → False := m2x11 (v k 432 1609) (v k 216 805) (eqAt k 72 1609)

private theorem l2140 (k : Nat) : ((v k 432 1610) = 3) → ((v k 432 1609) ≠ 2) → ((v k 216 805) ≠ 2) → False := m2y32 (v k 432 1609) (v k 216 805) (eqAt k 72 1609)

private theorem l2141 (k : Nat) : ((v k 432 1611) = 0) → ((v k 432 1610) = 0) → False := m3x00 (v k 432 1610) (v k 144 537) (eqAt k 72 1610)

private theorem l2145 (k : Nat) : ((v k 432 1611) = 1) → ((v k 432 1610) ≠ 0) → ((v k 144 537) ≠ 0) → False := m3y10 (v k 432 1610) (v k 144 537) (eqAt k 72 1610)

private theorem l2148 (k : Nat) : ((v k 432 1611) = 2) → ((v k 432 1610) ≠ 0) → ((v k 144 537) ≠ 0) → False := m3y20 (v k 432 1610) (v k 144 537) (eqAt k 72 1610)

private theorem l2152 (k : Nat) : ((v k 432 1611) = 3) → ((v k 432 1610) ≠ 0) → ((v k 144 537) ≠ 0) → False := m3y30 (v k 432 1610) (v k 144 537) (eqAt k 72 1610)

private theorem l2155 (k : Nat) : ((v k 432 1612) = 0) → ((v k 432 1611) = 0) → False := m2x00 (v k 432 1611) (v k 216 806) (eqAt k 72 1611)

private theorem l2158 (k : Nat) : ((v k 432 1612) = 1) → ((v k 216 806) = 1) → False := m2x11 (v k 432 1611) (v k 216 806) (eqAt k 72 1611)

private theorem l2159 (k : Nat) : ((v k 432 1612) = 1) → ((v k 432 1611) ≠ 0) → ((v k 216 806) ≠ 0) → False := m2y10 (v k 432 1611) (v k 216 806) (eqAt k 72 1611)

private theorem l2168 (k : Nat) : ((v k 432 1612) = 3) → ((v k 432 1611) ≠ 2) → ((v k 216 806) ≠ 2) → False := m2y32 (v k 432 1611) (v k 216 806) (eqAt k 72 1611)

private theorem l2170 (k : Nat) : ((v k 648 2384) = 0) → ((v k 324 1192) = 0) → False := m2x01 (v k 648 2383) (v k 324 1192) (eqAt k 108 2383)

private theorem l2187 (k : Nat) : ((v k 648 2385) = 1) → ((v k 648 2384) ≠ 0) → ((v k 216 795) ≠ 0) → False := m3y10 (v k 648 2384) (v k 216 795) (eqAt k 108 2384)

private theorem l2190 (k : Nat) : ((v k 648 2385) = 2) → ((v k 648 2384) ≠ 0) → ((v k 216 795) ≠ 0) → False := m3y20 (v k 648 2384) (v k 216 795) (eqAt k 108 2384)

private theorem l2194 (k : Nat) : ((v k 648 2385) = 3) → ((v k 648 2384) ≠ 0) → ((v k 216 795) ≠ 0) → False := m3y30 (v k 648 2384) (v k 216 795) (eqAt k 108 2384)

private theorem l2197 (k : Nat) : ((v k 648 2386) = 0) → ((v k 648 2385) = 0) → False := m2x00 (v k 648 2385) (v k 324 1193) (eqAt k 108 2385)

private theorem l2198 (k : Nat) : ((v k 648 2386) = 0) → ((v k 324 1193) = 0) → False := m2x01 (v k 648 2385) (v k 324 1193) (eqAt k 108 2385)

private theorem l2200 (k : Nat) : ((v k 648 2386) = 1) → ((v k 324 1193) = 1) → False := m2x11 (v k 648 2385) (v k 324 1193) (eqAt k 108 2385)

private theorem l2212 (k : Nat) : ((v k 648 2387) = 1) → ((v k 648 2386) = 1) → False := monex10 (v k 648 2386) (eqAt k 108 2386)

private theorem l2213 (k : Nat) : ((v k 648 2387) = 1) → ((v k 648 2386) ≠ 0) → False := money10 (v k 648 2386) (eqAt k 108 2386)

private theorem l2215 (k : Nat) : ((v k 648 2387) = 2) → ((v k 648 2386) ≠ 0) → False := money20 (v k 648 2386) (eqAt k 108 2386)

private theorem l2216 (k : Nat) : ((v k 648 2387) = 2) → ((v k 648 2386) ≠ 1) → False := money21 (v k 648 2386) (eqAt k 108 2386)

private theorem l2218 (k : Nat) : ((v k 648 2387) = 3) → ((v k 648 2386) ≠ 0) → False := money30 (v k 648 2386) (eqAt k 108 2386)

private theorem l2221 (k : Nat) : ((v k 648 2388) = 0) → ((v k 648 2387) = 0) → False := m23x00 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l2223 (k : Nat) : ((v k 648 2388) = 0) → ((v k 216 796) = 0) → False := m23x02 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l2232 (k : Nat) : ((v k 648 2388) = 2) → ((v k 648 2387) ≠ 1) → ((v k 324 1194) ≠ 1) → ((v k 216 796) ≠ 1) → False := m23y21 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l2237 (k : Nat) : ((v k 648 2388) = 3) → ((v k 648 2387) ≠ 1) → ((v k 324 1194) ≠ 1) → ((v k 216 796) ≠ 1) → False := m23y31 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l2238 (k : Nat) : ((v k 648 2388) = 3) → ((v k 648 2387) ≠ 2) → ((v k 324 1194) ≠ 2) → ((v k 216 796) ≠ 2) → False := m23y32 (v k 648 2387) (v k 324 1194) (v k 216 796) (eqAt k 108 2387)

private theorem l2241 (k : Nat) : ((v k 648 2394) = 0) → ((v k 216 798) = 0) → False := m23x02 (v k 648 2393) (v k 324 1197) (v k 216 798) (eqAt k 108 2393)

private theorem l2259 (k : Nat) : ((v k 648 2395) = 1) → ((v k 648 2394) ≠ 0) → False := money10 (v k 648 2394) (eqAt k 108 2394)

private theorem l2261 (k : Nat) : ((v k 648 2395) = 2) → ((v k 648 2394) ≠ 0) → False := money20 (v k 648 2394) (eqAt k 108 2394)

private theorem l2264 (k : Nat) : ((v k 648 2395) = 3) → ((v k 648 2394) ≠ 0) → False := money30 (v k 648 2394) (eqAt k 108 2394)

private theorem l2266 (k : Nat) : ((v k 648 2395) = 3) → ((v k 648 2394) ≠ 2) → False := money32 (v k 648 2394) (eqAt k 108 2394)

private theorem l2267 (k : Nat) : ((v k 648 2396) = 0) → ((v k 648 2395) = 0) → False := m2x00 (v k 648 2395) (v k 324 1198) (eqAt k 108 2395)

private theorem l2284 (k : Nat) : ((v k 648 2397) = 1) → ((v k 216 799) = 1) → False := m3x11 (v k 648 2396) (v k 216 799) (eqAt k 108 2396)

private theorem l2288 (k : Nat) : ((v k 648 2397) = 2) → ((v k 648 2396) ≠ 0) → ((v k 216 799) ≠ 0) → False := m3y20 (v k 648 2396) (v k 216 799) (eqAt k 108 2396)

private theorem l2292 (k : Nat) : ((v k 648 2397) = 3) → ((v k 648 2396) ≠ 0) → ((v k 216 799) ≠ 0) → False := m3y30 (v k 648 2396) (v k 216 799) (eqAt k 108 2396)

private theorem l2297 (k : Nat) : ((v k 648 2412) = 0) → ((v k 216 804) = 0) → False := m23x02 (v k 648 2411) (v k 324 1206) (v k 216 804) (eqAt k 108 2411)

private theorem l2315 (k : Nat) : ((v k 648 2413) = 1) → ((v k 648 2412) ≠ 0) → False := money10 (v k 648 2412) (eqAt k 108 2412)

private theorem l2317 (k : Nat) : ((v k 648 2413) = 2) → ((v k 648 2412) ≠ 0) → False := money20 (v k 648 2412) (eqAt k 108 2412)

private theorem l2320 (k : Nat) : ((v k 648 2413) = 3) → ((v k 648 2412) ≠ 0) → False := money30 (v k 648 2412) (eqAt k 108 2412)

private theorem l2323 (k : Nat) : ((v k 648 2414) = 0) → ((v k 648 2413) = 0) → False := m2x00 (v k 648 2413) (v k 324 1207) (eqAt k 108 2413)

private theorem l2326 (k : Nat) : ((v k 648 2414) = 1) → ((v k 324 1207) = 1) → False := m2x11 (v k 648 2413) (v k 324 1207) (eqAt k 108 2413)

private theorem l2337 (k : Nat) : ((v k 648 2415) = 0) → ((v k 648 2414) = 0) → False := m3x00 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2338 (k : Nat) : ((v k 648 2415) = 0) → ((v k 216 805) = 0) → False := m3x01 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2340 (k : Nat) : ((v k 648 2415) = 1) → ((v k 216 805) = 1) → False := m3x11 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2344 (k : Nat) : ((v k 648 2415) = 2) → ((v k 648 2414) ≠ 0) → ((v k 216 805) ≠ 0) → False := m3y20 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2345 (k : Nat) : ((v k 648 2415) = 2) → ((v k 648 2414) ≠ 1) → ((v k 216 805) ≠ 1) → False := m3y21 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2348 (k : Nat) : ((v k 648 2415) = 3) → ((v k 648 2414) ≠ 0) → ((v k 216 805) ≠ 0) → False := m3y30 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2349 (k : Nat) : ((v k 648 2415) = 3) → ((v k 648 2414) ≠ 1) → ((v k 216 805) ≠ 1) → False := m3y31 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2350 (k : Nat) : ((v k 648 2415) = 3) → ((v k 648 2414) ≠ 2) → ((v k 216 805) ≠ 2) → False := m3y32 (v k 648 2414) (v k 216 805) (eqAt k 108 2414)

private theorem l2352 (k : Nat) : ((v k 648 2416) = 0) → ((v k 324 1208) = 0) → False := m2x01 (v k 648 2415) (v k 324 1208) (eqAt k 108 2415)

private theorem l2353 (k : Nat) : ((v k 648 2416) = 1) → ((v k 648 2415) = 1) → False := m2x10 (v k 648 2415) (v k 324 1208) (eqAt k 108 2415)

private theorem l2355 (k : Nat) : ((v k 648 2416) = 1) → ((v k 648 2415) ≠ 0) → ((v k 324 1208) ≠ 0) → False := m2y10 (v k 648 2415) (v k 324 1208) (eqAt k 108 2415)

private theorem l2356 (k : Nat) : ((v k 648 2416) = 2) → ((v k 648 2415) = 2) → False := m2x20 (v k 648 2415) (v k 324 1208) (eqAt k 108 2415)

private theorem l2358 (k : Nat) : ((v k 648 2416) = 2) → ((v k 648 2415) ≠ 0) → ((v k 324 1208) ≠ 0) → False := m2y20 (v k 648 2415) (v k 324 1208) (eqAt k 108 2415)

private theorem l2362 (k : Nat) : ((v k 648 2416) = 3) → ((v k 648 2415) ≠ 0) → ((v k 324 1208) ≠ 0) → False := m2y30 (v k 648 2415) (v k 324 1208) (eqAt k 108 2415)

private theorem l2365 (k : Nat) : ((v k 648 2417) = 0) → ((v k 648 2416) = 0) → False := monex00 (v k 648 2416) (eqAt k 108 2416)

private theorem l2367 (k : Nat) : ((v k 648 2417) = 1) → ((v k 648 2416) ≠ 0) → False := money10 (v k 648 2416) (eqAt k 108 2416)

private theorem l2370 (k : Nat) : ((v k 648 2417) = 2) → ((v k 648 2416) ≠ 1) → False := money21 (v k 648 2416) (eqAt k 108 2416)

private theorem l2373 (k : Nat) : ((v k 648 2417) = 3) → ((v k 648 2416) ≠ 1) → False := money31 (v k 648 2416) (eqAt k 108 2416)

private theorem l2375 (k : Nat) : ((v k 648 2418) = 0) → ((v k 648 2417) = 0) → False := m23x00 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2376 (k : Nat) : ((v k 648 2418) = 0) → ((v k 324 1209) = 0) → False := m23x01 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2377 (k : Nat) : ((v k 648 2418) = 0) → ((v k 216 806) = 0) → False := m23x02 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2378 (k : Nat) : ((v k 648 2418) = 1) → ((v k 648 2417) = 1) → False := m23x10 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2380 (k : Nat) : ((v k 648 2418) = 1) → ((v k 216 806) = 1) → False := m23x12 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2385 (k : Nat) : ((v k 648 2418) = 2) → ((v k 648 2417) ≠ 0) → ((v k 324 1209) ≠ 0) → ((v k 216 806) ≠ 0) → False := m23y20 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2390 (k : Nat) : ((v k 648 2418) = 3) → ((v k 648 2417) ≠ 0) → ((v k 324 1209) ≠ 0) → ((v k 216 806) ≠ 0) → False := m23y30 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2391 (k : Nat) : ((v k 648 2418) = 3) → ((v k 648 2417) ≠ 1) → ((v k 324 1209) ≠ 1) → ((v k 216 806) ≠ 1) → False := m23y31 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2392 (k : Nat) : ((v k 648 2418) = 3) → ((v k 648 2417) ≠ 2) → ((v k 324 1209) ≠ 2) → ((v k 216 806) ≠ 2) → False := m23y32 (v k 648 2417) (v k 324 1209) (v k 216 806) (eqAt k 108 2417)

private theorem l2395 (k : Nat) : ((v k 1296 4770) = 0) → ((v k 432 1590) = 0) → False := m23x02 (v k 1296 4769) (v k 648 2385) (v k 432 1590) (eqAt k 216 4769)

private theorem l2413 (k : Nat) : ((v k 1296 4771) = 1) → ((v k 1296 4770) ≠ 0) → False := money10 (v k 1296 4770) (eqAt k 216 4770)

private theorem l2415 (k : Nat) : ((v k 1296 4771) = 2) → ((v k 1296 4770) ≠ 0) → False := money20 (v k 1296 4770) (eqAt k 216 4770)

private theorem l2418 (k : Nat) : ((v k 1296 4771) = 3) → ((v k 1296 4770) ≠ 0) → False := money30 (v k 1296 4770) (eqAt k 216 4770)

private theorem l2421 (k : Nat) : ((v k 1296 4772) = 0) → ((v k 1296 4771) = 0) → False := m2x00 (v k 1296 4771) (v k 648 2386) (eqAt k 216 4771)

private theorem l2429 (k : Nat) : ((v k 1296 4772) = 2) → ((v k 1296 4771) ≠ 1) → ((v k 648 2386) ≠ 1) → False := m2y21 (v k 1296 4771) (v k 648 2386) (eqAt k 216 4771)

private theorem l2438 (k : Nat) : ((v k 1296 4773) = 1) → ((v k 432 1591) = 1) → False := m3x11 (v k 1296 4772) (v k 432 1591) (eqAt k 216 4772)

private theorem l2442 (k : Nat) : ((v k 1296 4773) = 2) → ((v k 1296 4772) ≠ 0) → ((v k 432 1591) ≠ 0) → False := m3y20 (v k 1296 4772) (v k 432 1591) (eqAt k 216 4772)

private theorem l2448 (k : Nat) : ((v k 1296 4773) = 3) → ((v k 1296 4772) ≠ 2) → ((v k 432 1591) ≠ 2) → False := m3y32 (v k 1296 4772) (v k 432 1591) (eqAt k 216 4772)

private theorem l2449 (k : Nat) : ((v k 1296 4774) = 0) → ((v k 1296 4773) = 0) → False := m2x00 (v k 1296 4773) (v k 648 2387) (eqAt k 216 4773)

private theorem l2450 (k : Nat) : ((v k 1296 4774) = 0) → ((v k 648 2387) = 0) → False := m2x01 (v k 1296 4773) (v k 648 2387) (eqAt k 216 4773)

private theorem l2465 (k : Nat) : ((v k 1296 4775) = 1) → ((v k 1296 4774) ≠ 0) → False := money10 (v k 1296 4774) (eqAt k 216 4774)

private theorem l2467 (k : Nat) : ((v k 1296 4775) = 2) → ((v k 1296 4774) ≠ 0) → False := money20 (v k 1296 4774) (eqAt k 216 4774)

private theorem l2470 (k : Nat) : ((v k 1296 4775) = 3) → ((v k 1296 4774) ≠ 0) → False := money30 (v k 1296 4774) (eqAt k 216 4774)

private theorem l2472 (k : Nat) : ((v k 1296 4775) = 3) → ((v k 1296 4774) ≠ 2) → False := money32 (v k 1296 4774) (eqAt k 216 4774)

private theorem l2473 (k : Nat) : ((v k 1296 4776) = 0) → ((v k 1296 4775) = 0) → False := m23x00 (v k 1296 4775) (v k 648 2388) (v k 432 1592) (eqAt k 216 4775)

private theorem l2477 (k : Nat) : ((v k 1296 4776) = 1) → ((v k 648 2388) = 1) → False := m23x11 (v k 1296 4775) (v k 648 2388) (v k 432 1592) (eqAt k 216 4775)

private theorem l2482 (k : Nat) : ((v k 1296 4776) = 2) → ((v k 432 1592) = 2) → False := m23x22 (v k 1296 4775) (v k 648 2388) (v k 432 1592) (eqAt k 216 4775)

private theorem l2492 (k : Nat) : ((v k 1296 4791) = 0) → ((v k 432 1597) = 0) → False := m3x01 (v k 1296 4790) (v k 432 1597) (eqAt k 216 4790)

private theorem l2509 (k : Nat) : ((v k 1296 4792) = 1) → ((v k 1296 4791) ≠ 0) → ((v k 648 2396) ≠ 0) → False := m2y10 (v k 1296 4791) (v k 648 2396) (eqAt k 216 4791)

private theorem l2512 (k : Nat) : ((v k 1296 4792) = 2) → ((v k 1296 4791) ≠ 0) → ((v k 648 2396) ≠ 0) → False := m2y20 (v k 1296 4791) (v k 648 2396) (eqAt k 216 4791)

private theorem l2516 (k : Nat) : ((v k 1296 4792) = 3) → ((v k 1296 4791) ≠ 0) → ((v k 648 2396) ≠ 0) → False := m2y30 (v k 1296 4791) (v k 648 2396) (eqAt k 216 4791)

private theorem l2519 (k : Nat) : ((v k 1296 4793) = 0) → ((v k 1296 4792) = 0) → False := monex00 (v k 1296 4792) (eqAt k 216 4792)

private theorem l2524 (k : Nat) : ((v k 1296 4793) = 2) → ((v k 1296 4792) ≠ 1) → False := money21 (v k 1296 4792) (eqAt k 216 4792)

private theorem l2526 (k : Nat) : ((v k 1296 4793) = 3) → ((v k 1296 4792) ≠ 0) → False := money30 (v k 1296 4792) (eqAt k 216 4792)

private theorem l2528 (k : Nat) : ((v k 1296 4793) = 3) → ((v k 1296 4792) ≠ 2) → False := money32 (v k 1296 4792) (eqAt k 216 4792)

private theorem l2530 (k : Nat) : ((v k 1296 4794) = 0) → ((v k 648 2397) = 0) → False := m23x01 (v k 1296 4793) (v k 648 2397) (v k 432 1598) (eqAt k 216 4793)

private theorem l2532 (k : Nat) : ((v k 1296 4794) = 1) → ((v k 1296 4793) = 1) → False := m23x10 (v k 1296 4793) (v k 648 2397) (v k 432 1598) (eqAt k 216 4793)

private theorem l2538 (k : Nat) : ((v k 1296 4794) = 2) → ((v k 432 1598) = 2) → False := m23x22 (v k 1296 4793) (v k 648 2397) (v k 432 1598) (eqAt k 216 4793)

private theorem l2548 (k : Nat) : ((v k 1296 4827) = 0) → ((v k 432 1609) = 0) → False := m3x01 (v k 1296 4826) (v k 432 1609) (eqAt k 216 4826)

private theorem l2562 (k : Nat) : ((v k 1296 4828) = 0) → ((v k 648 2414) = 0) → False := m2x01 (v k 1296 4827) (v k 648 2414) (eqAt k 216 4827)

private theorem l2565 (k : Nat) : ((v k 1296 4828) = 1) → ((v k 1296 4827) ≠ 0) → ((v k 648 2414) ≠ 0) → False := m2y10 (v k 1296 4827) (v k 648 2414) (eqAt k 216 4827)

private theorem l2568 (k : Nat) : ((v k 1296 4828) = 2) → ((v k 1296 4827) ≠ 0) → ((v k 648 2414) ≠ 0) → False := m2y20 (v k 1296 4827) (v k 648 2414) (eqAt k 216 4827)

private theorem l2572 (k : Nat) : ((v k 1296 4828) = 3) → ((v k 1296 4827) ≠ 0) → ((v k 648 2414) ≠ 0) → False := m2y30 (v k 1296 4827) (v k 648 2414) (eqAt k 216 4827)

private theorem l2575 (k : Nat) : ((v k 1296 4829) = 0) → ((v k 1296 4828) = 0) → False := monex00 (v k 1296 4828) (eqAt k 216 4828)

private theorem l2577 (k : Nat) : ((v k 1296 4829) = 1) → ((v k 1296 4828) ≠ 0) → False := money10 (v k 1296 4828) (eqAt k 216 4828)

private theorem l2579 (k : Nat) : ((v k 1296 4829) = 2) → ((v k 1296 4828) ≠ 0) → False := money20 (v k 1296 4828) (eqAt k 216 4828)

private theorem l2580 (k : Nat) : ((v k 1296 4829) = 2) → ((v k 1296 4828) ≠ 1) → False := money21 (v k 1296 4828) (eqAt k 216 4828)

private theorem l2582 (k : Nat) : ((v k 1296 4829) = 3) → ((v k 1296 4828) ≠ 0) → False := money30 (v k 1296 4828) (eqAt k 216 4828)

private theorem l2583 (k : Nat) : ((v k 1296 4829) = 3) → ((v k 1296 4828) ≠ 1) → False := money31 (v k 1296 4828) (eqAt k 216 4828)

private theorem l2585 (k : Nat) : ((v k 1296 4830) = 0) → ((v k 1296 4829) = 0) → False := m23x00 (v k 1296 4829) (v k 648 2415) (v k 432 1610) (eqAt k 216 4829)

private theorem l2586 (k : Nat) : ((v k 1296 4830) = 0) → ((v k 648 2415) = 0) → False := m23x01 (v k 1296 4829) (v k 648 2415) (v k 432 1610) (eqAt k 216 4829)

private theorem l2588 (k : Nat) : ((v k 1296 4830) = 1) → ((v k 1296 4829) = 1) → False := m23x10 (v k 1296 4829) (v k 648 2415) (v k 432 1610) (eqAt k 216 4829)

private theorem l2594 (k : Nat) : ((v k 1296 4830) = 2) → ((v k 432 1610) = 2) → False := m23x22 (v k 1296 4829) (v k 648 2415) (v k 432 1610) (eqAt k 216 4829)

private theorem l2604 (k : Nat) : ((v k 1296 4833) = 0) → ((v k 432 1611) = 0) → False := m3x01 (v k 1296 4832) (v k 432 1611) (eqAt k 216 4832)

private theorem l2620 (k : Nat) : ((v k 1296 4834) = 1) → ((v k 648 2417) = 1) → False := m2x11 (v k 1296 4833) (v k 648 2417) (eqAt k 216 4833)

private theorem l2621 (k : Nat) : ((v k 1296 4834) = 1) → ((v k 1296 4833) ≠ 0) → ((v k 648 2417) ≠ 0) → False := m2y10 (v k 1296 4833) (v k 648 2417) (eqAt k 216 4833)

private theorem l2622 (k : Nat) : ((v k 1296 4834) = 2) → ((v k 1296 4833) = 2) → False := m2x20 (v k 1296 4833) (v k 648 2417) (eqAt k 216 4833)

private theorem l2623 (k : Nat) : ((v k 1296 4834) = 2) → ((v k 648 2417) = 2) → False := m2x21 (v k 1296 4833) (v k 648 2417) (eqAt k 216 4833)

private theorem l2624 (k : Nat) : ((v k 1296 4834) = 2) → ((v k 1296 4833) ≠ 0) → ((v k 648 2417) ≠ 0) → False := m2y20 (v k 1296 4833) (v k 648 2417) (eqAt k 216 4833)

private theorem l2625 (k : Nat) : ((v k 1296 4834) = 2) → ((v k 1296 4833) ≠ 1) → ((v k 648 2417) ≠ 1) → False := m2y21 (v k 1296 4833) (v k 648 2417) (eqAt k 216 4833)

private theorem l2628 (k : Nat) : ((v k 1296 4834) = 3) → ((v k 1296 4833) ≠ 0) → ((v k 648 2417) ≠ 0) → False := m2y30 (v k 1296 4833) (v k 648 2417) (eqAt k 216 4833)

private theorem l2631 (k : Nat) : ((v k 1296 4835) = 0) → ((v k 1296 4834) = 0) → False := monex00 (v k 1296 4834) (eqAt k 216 4834)

private theorem l2636 (k : Nat) : ((v k 1296 4835) = 2) → ((v k 1296 4834) ≠ 1) → False := money21 (v k 1296 4834) (eqAt k 216 4834)

private theorem l2638 (k : Nat) : ((v k 1296 4835) = 3) → ((v k 1296 4834) ≠ 0) → False := money30 (v k 1296 4834) (eqAt k 216 4834)

private theorem l2640 (k : Nat) : ((v k 1296 4835) = 3) → ((v k 1296 4834) ≠ 2) → False := money32 (v k 1296 4834) (eqAt k 216 4834)

private theorem l2642 (k : Nat) : ((v k 1296 4836) = 0) → ((v k 648 2418) = 0) → False := m23x01 (v k 1296 4835) (v k 648 2418) (v k 432 1612) (eqAt k 216 4835)

private theorem l2644 (k : Nat) : ((v k 1296 4836) = 1) → ((v k 1296 4835) = 1) → False := m23x10 (v k 1296 4835) (v k 648 2418) (v k 432 1612) (eqAt k 216 4835)

private theorem l2648 (k : Nat) : ((v k 1296 4836) = 2) → ((v k 1296 4835) = 2) → False := m23x20 (v k 1296 4835) (v k 648 2418) (v k 432 1612) (eqAt k 216 4835)

private theorem l2649 (k : Nat) : ((v k 1296 4836) = 2) → ((v k 648 2418) = 2) → False := m23x21 (v k 1296 4835) (v k 648 2418) (v k 432 1612) (eqAt k 216 4835)

private theorem l2650 (k : Nat) : ((v k 1296 4836) = 2) → ((v k 432 1612) = 2) → False := m23x22 (v k 1296 4835) (v k 648 2418) (v k 432 1612) (eqAt k 216 4835)

private theorem l2651 (k : Nat) : ((v k 1296 4836) = 2) → ((v k 1296 4835) ≠ 0) → ((v k 648 2418) ≠ 0) → ((v k 432 1612) ≠ 0) → False := m23y20 (v k 1296 4835) (v k 648 2418) (v k 432 1612) (eqAt k 216 4835)

private theorem l2652 (k : Nat) : ((v k 1296 4836) = 2) → ((v k 1296 4835) ≠ 1) → ((v k 648 2418) ≠ 1) → ((v k 432 1612) ≠ 1) → False := m23y21 (v k 1296 4835) (v k 648 2418) (v k 432 1612) (eqAt k 216 4835)

private theorem l2659 (k : Nat) (h : Excluded k) : ((v k 1296 4776) = 3) → False := h.1

private theorem l2660 (k : Nat) (h : Excluded k) : ((v k 1296 4794) = 3) → False := h.2.1

private theorem l2661 (k : Nat) (h : Excluded k) : ((v k 1296 4830) = 3) → False := h.2.2.1

private theorem l2662 (k : Nat) (h : Excluded k) : ((v k 1296 4836) = 3) → False := h.2.2.2

private theorem l2663 (k : Nat) : ((v k 1296 4835) = 3) → False := by
    intro a0
    have s2638 : (v k 1296 4834) = 0 := Classical.byContradiction (fun hw => l2638 k a0 hw)
    have s2640 : (v k 1296 4834) = 2 := Classical.byContradiction (fun hw => l2640 k a0 hw)
    exact l1074 k s2638 s2640

private theorem l2664 (k : Nat) : ((v k 1296 4833) = 3) → ((v k 1296 4834) = 2) → False := by
    intro a0 a1
    have s1068 : (v k 1296 4833) ≠ 0 := (fun hw => l1068 k hw a0)
    have s1070 : (v k 1296 4833) ≠ 1 := (fun hw => l1070 k hw a0)
    have s2624 : (v k 648 2417) = 0 := Classical.byContradiction (fun hw => l2624 k a1 s1068 hw)
    have s2625 : (v k 648 2417) = 1 := Classical.byContradiction (fun hw => l2625 k a1 s1070 hw)
    exact l919 k s2624 s2625

private theorem l2665 (k : Nat) : ((v k 1296 4833) ≠ 1) → ((v k 1296 4834) = 2) → ((v k 1296 4835) ≠ 1) → ((v k 1296 4836) = 2) → False := by
    intro a0 a1 a2 a3
    have s2664 : (v k 1296 4833) ≠ 3 := (fun hw => l2664 k hw a1)
    have s2623 : (v k 648 2417) ≠ 2 := (fun hw => l2623 k a1 hw)
    have s2622 : (v k 1296 4833) ≠ 2 := (fun hw => l2622 k a1 hw)
    have s2649 : (v k 648 2418) ≠ 2 := (fun hw => l2649 k a3 hw)
    have s1065 : (v k 1296 4833) = 0 := Classical.byContradiction (fun hw => l1065 k hw a0 s2622 s2664)
    have s2625 : (v k 648 2417) = 1 := Classical.byContradiction (fun hw => l2625 k a1 a0 hw)
    have s2604 : (v k 432 1611) ≠ 0 := (fun hw => l2604 k s1065 hw)
    have s2367 : (v k 648 2416) = 0 := Classical.byContradiction (fun hw => l2367 k s2625 hw)
    have s2378 : (v k 648 2418) ≠ 1 := (fun hw => l2378 k hw s2625)
    have s2352 : (v k 324 1208) ≠ 0 := (fun hw => l2352 k s2367 hw)
    have s2652 : (v k 432 1612) = 1 := Classical.byContradiction (fun hw => l2652 k a3 a2 s2378 hw)
    have s2159 : (v k 216 806) = 0 := Classical.byContradiction (fun hw => l2159 k s2652 s2604 hw)
    have s549 : (v k 216 806) ≠ 2 := (fun hw => l549 k s2159 hw)
    have s1772 : (v k 108 403) ≠ 0 := (fun hw => l1772 k s2159 hw)
    have s2377 : (v k 648 2418) ≠ 0 := (fun hw => l2377 k hw s2159)
    have s1970 : (v k 324 1209) ≠ 2 := (fun hw => l1970 k hw s2352 s1772)
    have s925 : (v k 648 2418) = 3 := Classical.byContradiction (fun hw => l925 k s2377 s2378 s2649 hw)
    exact l2392 k s925 s2623 s1970 s549

private theorem l2666 (k : Nat) (h : Excluded k) : ((v k 648 2418) = 3) → ((v k 1296 4834) = 2) → ((v k 1296 4835) ≠ 1) → ((v k 1296 4836) = 2) → False := by
    intro a0 a1 a2 a3
    have s2661 : (v k 1296 4830) ≠ 3 := (fun hw => l2661 k h hw)
    have s2665 : (v k 1296 4833) = 1 := Classical.byContradiction (fun hw => l2665 k hw a1 a2 a3)
    have s1066 : (v k 1296 4833) ≠ 0 := (fun hw => l1066 k hw s2665)
    have s2624 : (v k 648 2417) = 0 := Classical.byContradiction (fun hw => l2624 k a1 s1066 hw)
    have s919 : (v k 648 2417) ≠ 1 := (fun hw => l919 k s2624 hw)
    have s2623 : (v k 648 2417) ≠ 2 := (fun hw => l2623 k a1 hw)
    have s930 : (v k 648 2418) ≠ 1 := (fun hw => l930 k hw a0)
    have s2652 : (v k 432 1612) = 1 := Classical.byContradiction (fun hw => l2652 k a3 a2 s930 hw)
    have s2158 : (v k 216 806) ≠ 1 := (fun hw => l2158 k s2652 hw)
    have s2391 : (v k 324 1209) = 1 := Classical.byContradiction (fun hw => l2391 k a0 s919 hw s2158)
    have s677 : (v k 324 1209) ≠ 2 := (fun hw => l677 k s2391 hw)
    have s1966 : (v k 108 403) ≠ 1 := (fun hw => l1966 k s2391 hw)
    have s2392 : (v k 216 806) = 2 := Classical.byContradiction (fun hw => l2392 k a0 s2623 s677 hw)
    have s549 : (v k 216 806) ≠ 0 := (fun hw => l549 k hw s2392)
    have s1776 : (v k 216 805) ≠ 2 := (fun hw => l1776 k s2392 hw)
    have s1779 : (v k 216 805) = 1 := Classical.byContradiction (fun hw => l1779 k s2392 hw s1966)
    have s2159 : (v k 432 1611) = 0 := Classical.byContradiction (fun hw => l2159 k s2652 hw s549)
    have s541 : (v k 216 805) ≠ 0 := (fun hw => l541 k hw s1779)
    have s1763 : (v k 216 804) = 0 := Classical.byContradiction (fun hw => l1763 k s1779 hw)
    have s2130 : (v k 432 1610) ≠ 1 := (fun hw => l2130 k hw s1779)
    have s2340 : (v k 648 2415) ≠ 1 := (fun hw => l2340 k hw s1779)
    have s2141 : (v k 432 1610) ≠ 0 := (fun hw => l2141 k s2159 hw)
    have s2100 : (v k 432 1608) ≠ 0 := (fun hw => l2100 k hw s1763)
    have s2297 : (v k 648 2412) ≠ 0 := (fun hw => l2297 k hw s1763)
    have s2119 : (v k 432 1609) ≠ 1 := (fun hw => l2119 k hw s2100)
    have s2121 : (v k 432 1609) ≠ 2 := (fun hw => l2121 k hw s2100)
    have s2124 : (v k 432 1609) ≠ 3 := (fun hw => l2124 k hw s2100)
    have s2315 : (v k 648 2413) ≠ 1 := (fun hw => l2315 k hw s2297)
    have s2317 : (v k 648 2413) ≠ 2 := (fun hw => l2317 k hw s2297)
    have s2320 : (v k 648 2413) ≠ 3 := (fun hw => l2320 k hw s2297)
    have s2140 : (v k 432 1610) ≠ 3 := (fun hw => l2140 k hw s2121 s1776)
    have s771 : (v k 432 1609) = 0 := Classical.byContradiction (fun hw => l771 k hw s2119 s2121 s2124)
    have s890 : (v k 648 2413) = 0 := Classical.byContradiction (fun hw => l890 k hw s2315 s2317 s2320)
    have s778 : (v k 432 1610) = 2 := Classical.byContradiction (fun hw => l778 k s2141 s2130 hw s2140)
    have s2548 : (v k 1296 4827) ≠ 0 := (fun hw => l2548 k hw s771)
    have s2323 : (v k 648 2414) ≠ 0 := (fun hw => l2323 k hw s890)
    have s2594 : (v k 1296 4830) ≠ 2 := (fun hw => l2594 k hw s778)
    have s2565 : (v k 1296 4828) ≠ 1 := (fun hw => l2565 k hw s2548 s2323)
    have s2568 : (v k 1296 4828) ≠ 2 := (fun hw => l2568 k hw s2548 s2323)
    have s2572 : (v k 1296 4828) ≠ 3 := (fun hw => l2572 k hw s2548 s2323)
    have s2344 : (v k 648 2415) ≠ 2 := (fun hw => l2344 k hw s2323 s541)
    have s2348 : (v k 648 2415) ≠ 3 := (fun hw => l2348 k hw s2323 s541)
    have s1037 : (v k 1296 4828) = 0 := Classical.byContradiction (fun hw => l1037 k hw s2565 s2568 s2572)
    have s2580 : (v k 1296 4829) ≠ 2 := (fun hw => l2580 k hw s2565)
    have s2583 : (v k 1296 4829) ≠ 3 := (fun hw => l2583 k hw s2565)
    have s904 : (v k 648 2415) = 0 := Classical.byContradiction (fun hw => l904 k hw s2340 s2344 s2348)
    have s2575 : (v k 1296 4829) ≠ 0 := (fun hw => l2575 k hw s1037)
    have s1044 : (v k 1296 4829) = 1 := Classical.byContradiction (fun hw => l1044 k s2575 hw s2580 s2583)
    have s2586 : (v k 1296 4830) ≠ 0 := (fun hw => l2586 k hw s904)
    have s2588 : (v k 1296 4830) ≠ 1 := (fun hw => l2588 k hw s1044)
    exact l1051 k s2586 s2588 s2594 s2661

private theorem l2667 (k : Nat) : ((v k 648 2415) = 1) → ((v k 648 2415) ≠ 0) → ((v k 216 806) = 2) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2340 : (v k 216 805) ≠ 1 := (fun hw => l2340 k a0 hw)
    have s2353 : (v k 648 2416) ≠ 1 := (fun hw => l2353 k hw a0)
    have s1779 : (v k 108 403) = 1 := Classical.byContradiction (fun hw => l1779 k a2 s2340 hw)
    have s1505 : (v k 108 402) = 0 := Classical.byContradiction (fun hw => l1505 k s1779 hw)
    have s1923 : (v k 324 1206) ≠ 0 := (fun hw => l1923 k hw s1505)
    have s1941 : (v k 324 1207) ≠ 1 := (fun hw => l1941 k hw s1923)
    have s1943 : (v k 324 1207) ≠ 2 := (fun hw => l1943 k hw s1923)
    have s1946 : (v k 324 1207) ≠ 3 := (fun hw => l1946 k hw s1923)
    have s659 : (v k 324 1207) = 0 := Classical.byContradiction (fun hw => l659 k hw s1941 s1943 s1946)
    have s1949 : (v k 324 1208) ≠ 0 := (fun hw => l1949 k hw s659)
    have s2358 : (v k 648 2416) ≠ 2 := (fun hw => l2358 k hw a1 s1949)
    have s2362 : (v k 648 2416) ≠ 3 := (fun hw => l2362 k hw a1 s1949)
    exact l911 k a3 s2353 s2358 s2362

private theorem l2668 (k : Nat) : ((v k 648 2415) = 2) → ((v k 648 2414) ≠ 0) → ((v k 648 2415) ≠ 0) → ((v k 216 806) = 2) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s2344 : (v k 216 805) = 0 := Classical.byContradiction (fun hw => l2344 k a0 a1 hw)
    have s2356 : (v k 648 2416) ≠ 2 := (fun hw => l2356 k hw a0)
    have s541 : (v k 216 805) ≠ 1 := (fun hw => l541 k s2344 hw)
    have s1779 : (v k 108 403) = 1 := Classical.byContradiction (fun hw => l1779 k a3 s541 hw)
    have s2345 : (v k 648 2414) = 1 := Classical.byContradiction (fun hw => l2345 k a0 hw s541)
    have s1505 : (v k 108 402) = 0 := Classical.byContradiction (fun hw => l1505 k s1779 hw)
    have s2326 : (v k 324 1207) ≠ 1 := (fun hw => l2326 k s2345 hw)
    have s1923 : (v k 324 1206) ≠ 0 := (fun hw => l1923 k hw s1505)
    have s1943 : (v k 324 1207) ≠ 2 := (fun hw => l1943 k hw s1923)
    have s1946 : (v k 324 1207) ≠ 3 := (fun hw => l1946 k hw s1923)
    have s659 : (v k 324 1207) = 0 := Classical.byContradiction (fun hw => l659 k hw s2326 s1943 s1946)
    have s1949 : (v k 324 1208) ≠ 0 := (fun hw => l1949 k hw s659)
    have s2355 : (v k 648 2416) ≠ 1 := (fun hw => l2355 k hw a2 s1949)
    have s2362 : (v k 648 2416) ≠ 3 := (fun hw => l2362 k hw a2 s1949)
    exact l911 k a4 s2355 s2356 s2362

private theorem l2669 (k : Nat) : ((v k 648 2414) ≠ 0) → ((v k 648 2415) ≠ 0) → ((v k 216 806) = 2) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2667 : (v k 648 2415) ≠ 1 := (fun hw => l2667 k hw a1 a2 a3)
    have s1776 : (v k 216 805) ≠ 2 := (fun hw => l1776 k a2 hw)
    have s2668 : (v k 648 2415) ≠ 2 := (fun hw => l2668 k hw a0 a1 a2 a3)
    have s904 : (v k 648 2415) = 3 := Classical.byContradiction (fun hw => l904 k a1 s2667 s2668 hw)
    have s2348 : (v k 216 805) = 0 := Classical.byContradiction (fun hw => l2348 k s904 a0 hw)
    have s2350 : (v k 648 2414) = 2 := Classical.byContradiction (fun hw => l2350 k s904 hw s1776)
    have s541 : (v k 216 805) ≠ 1 := (fun hw => l541 k s2348 hw)
    have s901 : (v k 648 2414) ≠ 1 := (fun hw => l901 k hw s2350)
    exact l2349 k s904 s901 s541

private theorem l2670 (k : Nat) : ((v k 1296 4830) = 0) → ((v k 216 806) = 2) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1 a2
    have s2585 : (v k 1296 4829) ≠ 0 := (fun hw => l2585 k a0 hw)
    have s2586 : (v k 648 2415) ≠ 0 := (fun hw => l2586 k a0 hw)
    have s2669 : (v k 648 2414) = 0 := Classical.byContradiction (fun hw => l2669 k hw s2586 a1 a2)
    have s2562 : (v k 1296 4828) ≠ 0 := (fun hw => l2562 k hw s2669)
    have s2577 : (v k 1296 4829) ≠ 1 := (fun hw => l2577 k hw s2562)
    have s2579 : (v k 1296 4829) ≠ 2 := (fun hw => l2579 k hw s2562)
    have s1044 : (v k 1296 4829) = 3 := Classical.byContradiction (fun hw => l1044 k s2585 s2577 s2579 hw)
    exact l2582 k s1044 s2562

private theorem l2671 (k : Nat) : ((v k 648 2415) ≠ 0) → ((v k 648 2415) ≠ 1) → ((v k 216 806) = 2) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1776 : (v k 216 805) ≠ 2 := (fun hw => l1776 k a2 hw)
    have s2669 : (v k 648 2414) = 0 := Classical.byContradiction (fun hw => l2669 k hw a0 a2 a3)
    have s898 : (v k 648 2414) ≠ 1 := (fun hw => l898 k s2669 hw)
    have s899 : (v k 648 2414) ≠ 2 := (fun hw => l899 k s2669 hw)
    have s2323 : (v k 648 2413) ≠ 0 := (fun hw => l2323 k s2669 hw)
    have s2350 : (v k 648 2415) ≠ 3 := (fun hw => l2350 k hw s899 s1776)
    have s904 : (v k 648 2415) = 2 := Classical.byContradiction (fun hw => l904 k a0 a1 hw s2350)
    have s2345 : (v k 216 805) = 1 := Classical.byContradiction (fun hw => l2345 k s904 s898 hw)
    have s1763 : (v k 216 804) = 0 := Classical.byContradiction (fun hw => l1763 k s2345 hw)
    have s2297 : (v k 648 2412) ≠ 0 := (fun hw => l2297 k hw s1763)
    have s2315 : (v k 648 2413) ≠ 1 := (fun hw => l2315 k hw s2297)
    have s2317 : (v k 648 2413) ≠ 2 := (fun hw => l2317 k hw s2297)
    have s2320 : (v k 648 2413) ≠ 3 := (fun hw => l2320 k hw s2297)
    exact l890 k s2323 s2315 s2317 s2320

private theorem l2673 (k : Nat) : ((v k 648 2415) ≠ 0) → ((v k 216 806) = 2) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1 a2
    have s2667 : (v k 648 2415) ≠ 1 := (fun hw => l2667 k hw a0 a1 a2)
    exact l2671 k a0 s2667 a1 a2

private theorem l2675 (k : Nat) : ((v k 216 805) = 0) → ((v k 216 806) ≠ 2) → ((v k 216 806) ≠ 1) → False := by
    intro a0 a1 a2
    have s541 : (v k 216 805) ≠ 1 := (fun hw => l541 k a0 hw)
    have s542 : (v k 216 805) ≠ 2 := (fun hw => l542 k a0 hw)
    have s1771 : (v k 216 806) ≠ 0 := (fun hw => l1771 k hw a0)
    have s547 : (v k 216 806) = 3 := Classical.byContradiction (fun hw => l547 k s1771 a2 a1 hw)
    have s1783 : (v k 108 403) = 1 := Classical.byContradiction (fun hw => l1783 k s547 s541 hw)
    have s1784 : (v k 108 403) = 2 := Classical.byContradiction (fun hw => l1784 k s547 s542 hw)
    exact l341 k s1783 s1784

private theorem l2676 (k : Nat) : ((v k 108 403) = 2) → False := by
    intro a0
    have s1507 : (v k 108 402) = 0 := Classical.byContradiction (fun hw => l1507 k a0 hw)
    have s1508 : (v k 108 402) = 1 := Classical.byContradiction (fun hw => l1508 k a0 hw)
    exact l331 k s1507 s1508

private theorem l2677 (k : Nat) : ((v k 108 403) = 3) → False := by
    intro a0
    have s1510 : (v k 108 402) = 0 := Classical.byContradiction (fun hw => l1510 k a0 hw)
    have s1512 : (v k 108 402) = 2 := Classical.byContradiction (fun hw => l1512 k a0 hw)
    exact l332 k s1510 s1512

private theorem l2679 (k : Nat) : ((v k 216 804) ≠ 0) → ((v k 216 805) ≠ 0) → False := by
    intro a0 a1
    have s1763 : (v k 216 805) ≠ 1 := (fun hw => l1763 k hw a0)
    have s1765 : (v k 216 805) ≠ 2 := (fun hw => l1765 k hw a0)
    have s1768 : (v k 216 805) ≠ 3 := (fun hw => l1768 k hw a0)
    exact l540 k a1 s1763 s1765 s1768

private theorem l2680 (k : Nat) : ((v k 216 806) ≠ 2) → ((v k 216 806) ≠ 1) → False := by
    intro a0 a1
    have s2677 : (v k 108 403) ≠ 3 := (fun hw => l2677 k hw)
    have s2676 : (v k 108 403) ≠ 2 := (fun hw => l2676 k hw)
    have s2675 : (v k 216 805) ≠ 0 := (fun hw => l2675 k hw a0 a1)
    have s2679 : (v k 216 804) = 0 := Classical.byContradiction (fun hw => l2679 k hw s2675)
    have s534 : (v k 216 804) ≠ 1 := (fun hw => l534 k s2679 hw)
    have s1744 : (v k 108 402) ≠ 0 := (fun hw => l1744 k s2679 hw)
    have s1766 : (v k 216 805) ≠ 2 := (fun hw => l1766 k hw s534)
    have s1505 : (v k 108 403) ≠ 1 := (fun hw => l1505 k hw s1744)
    have s1784 : (v k 216 806) ≠ 3 := (fun hw => l1784 k hw s1766 s2676)
    have s337 : (v k 108 403) = 0 := Classical.byContradiction (fun hw => l337 k hw s1505 s2676 s2677)
    have s547 : (v k 216 806) = 0 := Classical.byContradiction (fun hw => l547 k hw a1 a0 s1784)
    exact l1772 k s547 s337

private theorem l2681 (k : Nat) (h : Excluded k) : ((v k 1296 4834) = 2) → ((v k 1296 4835) ≠ 1) → ((v k 1296 4836) = 2) → False := by
    intro a0 a1 a2
    have s2661 : (v k 1296 4830) ≠ 3 := (fun hw => l2661 k h hw)
    have s2649 : (v k 648 2418) ≠ 2 := (fun hw => l2649 k a2 hw)
    have s2665 : (v k 1296 4833) = 1 := Classical.byContradiction (fun hw => l2665 k hw a0 a1 a2)
    have s1066 : (v k 1296 4833) ≠ 0 := (fun hw => l1066 k hw s2665)
    have s2624 : (v k 648 2417) = 0 := Classical.byContradiction (fun hw => l2624 k a0 s1066 hw)
    have s2365 : (v k 648 2416) ≠ 0 := (fun hw => l2365 k s2624 hw)
    have s2375 : (v k 648 2418) ≠ 0 := (fun hw => l2375 k hw s2624)
    have s2666 : (v k 648 2418) ≠ 3 := (fun hw => l2666 k h hw a0 a1 a2)
    have s925 : (v k 648 2418) = 1 := Classical.byContradiction (fun hw => l925 k s2375 hw s2649 s2666)
    have s2380 : (v k 216 806) ≠ 1 := (fun hw => l2380 k s925 hw)
    have s2680 : (v k 216 806) = 2 := Classical.byContradiction (fun hw => l2680 k hw s2380)
    have s1776 : (v k 216 805) ≠ 2 := (fun hw => l1776 k s2680 hw)
    have s2670 : (v k 1296 4830) ≠ 0 := (fun hw => l2670 k hw s2680 s2365)
    have s2673 : (v k 648 2415) = 0 := Classical.byContradiction (fun hw => l2673 k hw s2680 s2365)
    have s2337 : (v k 648 2414) ≠ 0 := (fun hw => l2337 k s2673 hw)
    have s2338 : (v k 216 805) ≠ 0 := (fun hw => l2338 k s2673 hw)
    have s1778 : (v k 108 403) = 0 := Classical.byContradiction (fun hw => l1778 k s2680 s2338 hw)
    have s2679 : (v k 216 804) = 0 := Classical.byContradiction (fun hw => l2679 k hw s2338)
    have s338 : (v k 108 403) ≠ 1 := (fun hw => l338 k s1778 hw)
    have s2100 : (v k 432 1608) ≠ 0 := (fun hw => l2100 k hw s2679)
    have s1779 : (v k 216 805) = 1 := Classical.byContradiction (fun hw => l1779 k s2680 hw s338)
    have s2119 : (v k 432 1609) ≠ 1 := (fun hw => l2119 k hw s2100)
    have s2121 : (v k 432 1609) ≠ 2 := (fun hw => l2121 k hw s2100)
    have s2124 : (v k 432 1609) ≠ 3 := (fun hw => l2124 k hw s2100)
    have s2130 : (v k 432 1610) ≠ 1 := (fun hw => l2130 k hw s1779)
    have s2140 : (v k 432 1610) ≠ 3 := (fun hw => l2140 k hw s2121 s1776)
    have s771 : (v k 432 1609) = 0 := Classical.byContradiction (fun hw => l771 k hw s2119 s2121 s2124)
    have s2548 : (v k 1296 4827) ≠ 0 := (fun hw => l2548 k hw s771)
    have s2565 : (v k 1296 4828) ≠ 1 := (fun hw => l2565 k hw s2548 s2337)
    have s2568 : (v k 1296 4828) ≠ 2 := (fun hw => l2568 k hw s2548 s2337)
    have s2572 : (v k 1296 4828) ≠ 3 := (fun hw => l2572 k hw s2548 s2337)
    have s2580 : (v k 1296 4829) ≠ 2 := (fun hw => l2580 k hw s2565)
    have s2583 : (v k 1296 4829) ≠ 3 := (fun hw => l2583 k hw s2565)
    have s1037 : (v k 1296 4828) = 0 := Classical.byContradiction (fun hw => l1037 k hw s2565 s2568 s2572)
    have s2575 : (v k 1296 4829) ≠ 0 := (fun hw => l2575 k hw s1037)
    have s2127 : (v k 432 1610) ≠ 0 := (fun hw => l2127 k hw s771)
    have s1044 : (v k 1296 4829) = 1 := Classical.byContradiction (fun hw => l1044 k s2575 hw s2580 s2583)
    have s778 : (v k 432 1610) = 2 := Classical.byContradiction (fun hw => l778 k s2127 s2130 hw s2140)
    have s2588 : (v k 1296 4830) ≠ 1 := (fun hw => l2588 k hw s1044)
    have s2594 : (v k 1296 4830) ≠ 2 := (fun hw => l2594 k hw s778)
    exact l1051 k s2670 s2588 s2594 s2661

private theorem l2682 (k : Nat) (h : Excluded k) : ((v k 216 805) ≠ 0) → ((v k 216 806) = 2) → False := by
    intro a0 a1
    have s2661 : (v k 1296 4830) ≠ 3 := (fun hw => l2661 k h hw)
    have s1776 : (v k 216 805) ≠ 2 := (fun hw => l1776 k a1 hw)
    have s1778 : (v k 108 403) = 0 := Classical.byContradiction (fun hw => l1778 k a1 a0 hw)
    have s2679 : (v k 216 804) = 0 := Classical.byContradiction (fun hw => l2679 k hw a0)
    have s338 : (v k 108 403) ≠ 1 := (fun hw => l338 k s1778 hw)
    have s2100 : (v k 432 1608) ≠ 0 := (fun hw => l2100 k hw s2679)
    have s2297 : (v k 648 2412) ≠ 0 := (fun hw => l2297 k hw s2679)
    have s1779 : (v k 216 805) = 1 := Classical.byContradiction (fun hw => l1779 k a1 hw s338)
    have s2119 : (v k 432 1609) ≠ 1 := (fun hw => l2119 k hw s2100)
    have s2121 : (v k 432 1609) ≠ 2 := (fun hw => l2121 k hw s2100)
    have s2124 : (v k 432 1609) ≠ 3 := (fun hw => l2124 k hw s2100)
    have s2315 : (v k 648 2413) ≠ 1 := (fun hw => l2315 k hw s2297)
    have s2317 : (v k 648 2413) ≠ 2 := (fun hw => l2317 k hw s2297)
    have s2320 : (v k 648 2413) ≠ 3 := (fun hw => l2320 k hw s2297)
    have s2130 : (v k 432 1610) ≠ 1 := (fun hw => l2130 k hw s1779)
    have s2340 : (v k 648 2415) ≠ 1 := (fun hw => l2340 k hw s1779)
    have s2140 : (v k 432 1610) ≠ 3 := (fun hw => l2140 k hw s2121 s1776)
    have s771 : (v k 432 1609) = 0 := Classical.byContradiction (fun hw => l771 k hw s2119 s2121 s2124)
    have s890 : (v k 648 2413) = 0 := Classical.byContradiction (fun hw => l890 k hw s2315 s2317 s2320)
    have s2127 : (v k 432 1610) ≠ 0 := (fun hw => l2127 k hw s771)
    have s2548 : (v k 1296 4827) ≠ 0 := (fun hw => l2548 k hw s771)
    have s2323 : (v k 648 2414) ≠ 0 := (fun hw => l2323 k hw s890)
    have s778 : (v k 432 1610) = 2 := Classical.byContradiction (fun hw => l778 k s2127 s2130 hw s2140)
    have s2565 : (v k 1296 4828) ≠ 1 := (fun hw => l2565 k hw s2548 s2323)
    have s2568 : (v k 1296 4828) ≠ 2 := (fun hw => l2568 k hw s2548 s2323)
    have s2572 : (v k 1296 4828) ≠ 3 := (fun hw => l2572 k hw s2548 s2323)
    have s2344 : (v k 648 2415) ≠ 2 := (fun hw => l2344 k hw s2323 a0)
    have s2348 : (v k 648 2415) ≠ 3 := (fun hw => l2348 k hw s2323 a0)
    have s2594 : (v k 1296 4830) ≠ 2 := (fun hw => l2594 k hw s778)
    have s2580 : (v k 1296 4829) ≠ 2 := (fun hw => l2580 k hw s2565)
    have s2583 : (v k 1296 4829) ≠ 3 := (fun hw => l2583 k hw s2565)
    have s1037 : (v k 1296 4828) = 0 := Classical.byContradiction (fun hw => l1037 k hw s2565 s2568 s2572)
    have s904 : (v k 648 2415) = 0 := Classical.byContradiction (fun hw => l904 k hw s2340 s2344 s2348)
    have s2575 : (v k 1296 4829) ≠ 0 := (fun hw => l2575 k hw s1037)
    have s2586 : (v k 1296 4830) ≠ 0 := (fun hw => l2586 k hw s904)
    have s1044 : (v k 1296 4829) = 1 := Classical.byContradiction (fun hw => l1044 k s2575 hw s2580 s2583)
    have s1051 : (v k 1296 4830) = 1 := Classical.byContradiction (fun hw => l1051 k s2586 hw s2594 s2661)
    exact l2588 k s1051 s1044

private theorem l2683 (k : Nat) : ((v k 648 2416) = 0) → ((v k 648 2417) ≠ 1) → False := by
    intro a0 a1
    have s912 : (v k 648 2416) ≠ 1 := (fun hw => l912 k a0 hw)
    have s2365 : (v k 648 2417) ≠ 0 := (fun hw => l2365 k hw a0)
    have s2370 : (v k 648 2417) ≠ 2 := (fun hw => l2370 k hw s912)
    have s2373 : (v k 648 2417) ≠ 3 := (fun hw => l2373 k hw s912)
    exact l918 k s2365 a1 s2370 s2373

private theorem l2684 (k : Nat) (h : Excluded k) : ((v k 216 806) = 2) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1
    have s2682 : (v k 216 805) = 0 := Classical.byContradiction (fun hw => l2682 k h hw a0)
    have s2673 : (v k 648 2415) = 0 := Classical.byContradiction (fun hw => l2673 k hw a0 a1)
    exact l2338 k s2673 s2682

private theorem l2685 (k : Nat) : ((v k 216 806) = 1) → ((v k 1296 4835) ≠ 1) → ((v k 1296 4836) = 2) → False := by
    intro a0 a1 a2
    have s2158 : (v k 432 1612) ≠ 1 := (fun hw => l2158 k hw a0)
    have s2380 : (v k 648 2418) ≠ 1 := (fun hw => l2380 k hw a0)
    exact l2652 k a2 a1 s2380 s2158

private theorem l2686 (k : Nat) (h : Excluded k) : ((v k 1296 4835) ≠ 1) → ((v k 1296 4836) = 2) → False := by
    intro a0 a1
    have s2663 : (v k 1296 4835) ≠ 3 := (fun hw => l2663 k hw)
    have s2648 : (v k 1296 4835) ≠ 2 := (fun hw => l2648 k a1 hw)
    have s1079 : (v k 1296 4835) = 0 := Classical.byContradiction (fun hw => l1079 k hw a0 s2648 s2663)
    have s2631 : (v k 1296 4834) ≠ 0 := (fun hw => l2631 k s1079 hw)
    have s2681 : (v k 1296 4834) ≠ 2 := (fun hw => l2681 k h hw a0 a1)
    have s2685 : (v k 216 806) ≠ 1 := (fun hw => l2685 k hw a0 a1)
    have s2680 : (v k 216 806) = 2 := Classical.byContradiction (fun hw => l2680 k hw s2685)
    have s549 : (v k 216 806) ≠ 0 := (fun hw => l549 k hw s2680)
    have s2684 : (v k 648 2416) = 0 := Classical.byContradiction (fun hw => l2684 k h s2680 hw)
    have s2365 : (v k 648 2417) ≠ 0 := (fun hw => l2365 k hw s2684)
    have s2683 : (v k 648 2417) = 1 := Classical.byContradiction (fun hw => l2683 k s2684 hw)
    have s2378 : (v k 648 2418) ≠ 1 := (fun hw => l2378 k hw s2683)
    have s2620 : (v k 1296 4834) ≠ 1 := (fun hw => l2620 k hw s2683)
    have s2652 : (v k 432 1612) = 1 := Classical.byContradiction (fun hw => l2652 k a1 a0 s2378 hw)
    have s1072 : (v k 1296 4834) = 3 := Classical.byContradiction (fun hw => l1072 k s2631 s2620 s2681 hw)
    have s2159 : (v k 432 1611) = 0 := Classical.byContradiction (fun hw => l2159 k s2652 hw s549)
    have s2628 : (v k 1296 4833) = 0 := Classical.byContradiction (fun hw => l2628 k s1072 hw s2365)
    exact l2604 k s2628 s2159

private theorem l2688 (k : Nat) : ((v k 1296 4793) = 3) → False := by
    intro a0
    have s2526 : (v k 1296 4792) = 0 := Classical.byContradiction (fun hw => l2526 k a0 hw)
    have s2528 : (v k 1296 4792) = 2 := Classical.byContradiction (fun hw => l2528 k a0 hw)
    exact l1004 k s2526 s2528

private theorem l2691 (k : Nat) : ((v k 1296 4775) = 3) → False := by
    intro a0
    have s2470 : (v k 1296 4774) = 0 := Classical.byContradiction (fun hw => l2470 k a0 hw)
    have s2472 : (v k 1296 4774) = 2 := Classical.byContradiction (fun hw => l2472 k a0 hw)
    exact l969 k s2470 s2472

private theorem l2693 (k : Nat) : ((v k 432 1590) ≠ 0) → ((v k 432 1591) ≠ 1) → ((v k 432 1591) ≠ 0) → False := by
    intro a0 a1 a2
    have s2037 : (v k 432 1591) ≠ 2 := (fun hw => l2037 k hw a0)
    have s2040 : (v k 432 1591) ≠ 3 := (fun hw => l2040 k hw a0)
    exact l715 k a2 a1 s2037 s2040

private theorem l2694 (k : Nat) : ((v k 432 1591) ≠ 1) → ((v k 432 1591) ≠ 0) → False := by
    intro a0 a1
    have s2693 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l2693 k hw a0 a1)
    have s709 : (v k 432 1590) ≠ 1 := (fun hw => l709 k s2693 hw)
    have s2038 : (v k 432 1591) ≠ 2 := (fun hw => l2038 k hw s709)
    have s2041 : (v k 432 1591) ≠ 3 := (fun hw => l2041 k hw s709)
    exact l715 k a1 a0 s2038 s2041

private theorem l2696 (k : Nat) : ((v k 648 2395) = 3) → False := by
    intro a0
    have s2264 : (v k 648 2394) = 0 := Classical.byContradiction (fun hw => l2264 k a0 hw)
    have s2266 : (v k 648 2394) = 2 := Classical.byContradiction (fun hw => l2266 k a0 hw)
    exact l850 k s2264 s2266

private theorem l2703 (k : Nat) : ((v k 432 1597) = 2) → False := by
    intro a0
    have s2079 : (v k 432 1596) = 0 := Classical.byContradiction (fun hw => l2079 k a0 hw)
    have s2080 : (v k 432 1596) = 1 := Classical.byContradiction (fun hw => l2080 k a0 hw)
    exact l737 k s2079 s2080

private theorem l2704 (k : Nat) : ((v k 432 1597) = 3) → False := by
    intro a0
    have s2082 : (v k 432 1596) = 0 := Classical.byContradiction (fun hw => l2082 k a0 hw)
    have s2084 : (v k 432 1596) = 2 := Classical.byContradiction (fun hw => l2084 k a0 hw)
    exact l738 k s2082 s2084

private theorem l2706 (k : Nat) : ((v k 324 1205) = 3) → False := by
    intro a0
    have s1918 : (v k 324 1204) = 0 := Classical.byContradiction (fun hw => l1918 k a0 hw)
    have s1920 : (v k 324 1204) = 2 := Classical.byContradiction (fun hw => l1920 k a0 hw)
    exact l640 k s1918 s1920

private theorem l2708 (k : Nat) : ((v k 324 1201) = 3) → False := by
    intro a0
    have s1866 : (v k 324 1200) = 0 := Classical.byContradiction (fun hw => l1866 k a0 hw)
    have s1868 : (v k 324 1200) = 2 := Classical.byContradiction (fun hw => l1868 k a0 hw)
    exact l612 k s1866 s1868

private theorem l2710 (k : Nat) : ((v k 54 198) ≠ 0) → ((v k 54 199) ≠ 0) → False := by
    intro a0 a1
    have s1275 : (v k 54 199) ≠ 1 := (fun hw => l1275 k hw a0)
    have s1277 : (v k 54 199) ≠ 2 := (fun hw => l1277 k hw a0)
    have s1280 : (v k 54 199) ≠ 3 := (fun hw => l1280 k hw a0)
    exact l183 k a1 s1275 s1277 s1280

private theorem l2711 (k : Nat) : ((v k 108 398) = 0) → False := by
    intro a0
    have s1433 : (v k 108 397) ≠ 0 := (fun hw => l1433 k a0 hw)
    have s1434 : (v k 54 199) ≠ 0 := (fun hw => l1434 k a0 hw)
    have s2710 : (v k 54 198) = 0 := Classical.byContradiction (fun hw => l2710 k hw s1434)
    have s1406 : (v k 108 396) ≠ 0 := (fun hw => l1406 k hw s2710)
    have s1425 : (v k 108 397) ≠ 1 := (fun hw => l1425 k hw s1406)
    have s1427 : (v k 108 397) ≠ 2 := (fun hw => l1427 k hw s1406)
    have s1430 : (v k 108 397) ≠ 3 := (fun hw => l1430 k hw s1406)
    exact l295 k s1433 s1425 s1427 s1430

private theorem l2712 (k : Nat) : ((v k 162 594) ≠ 0) → ((v k 162 595) ≠ 0) → False := by
    intro a0 a1
    have s1613 : (v k 162 595) ≠ 1 := (fun hw => l1613 k hw a0)
    have s1615 : (v k 162 595) ≠ 2 := (fun hw => l1615 k hw a0)
    have s1618 : (v k 162 595) ≠ 3 := (fun hw => l1618 k hw a0)
    exact l421 k a1 s1613 s1615 s1618

private theorem l2713 (k : Nat) : ((v k 162 596) = 0) → ((v k 162 597) ≠ 1) → ((v k 162 596) ≠ 1) → False := by
    intro a0 a1 a2
    have s1621 : (v k 162 595) ≠ 0 := (fun hw => l1621 k a0 hw)
    have s1635 : (v k 162 597) ≠ 0 := (fun hw => l1635 k hw a0)
    have s2712 : (v k 162 594) = 0 := Classical.byContradiction (fun hw => l2712 k hw s1621)
    have s1595 : (v k 54 198) ≠ 0 := (fun hw => l1595 k s2712 hw)
    have s1275 : (v k 54 199) ≠ 1 := (fun hw => l1275 k hw s1595)
    have s1643 : (v k 162 597) ≠ 2 := (fun hw => l1643 k hw a2 s1275)
    have s1647 : (v k 162 597) ≠ 3 := (fun hw => l1647 k hw a2 s1275)
    exact l435 k s1635 a1 s1643 s1647

private theorem l2714 (k : Nat) : ((v k 54 198) ≠ 0) → ((v k 162 597) ≠ 1) → ((v k 162 596) ≠ 1) → False := by
    intro a0 a1 a2
    have s1275 : (v k 54 199) ≠ 1 := (fun hw => l1275 k hw a0)
    have s2710 : (v k 54 199) = 0 := Classical.byContradiction (fun hw => l2710 k a0 hw)
    have s1643 : (v k 162 597) ≠ 2 := (fun hw => l1643 k hw a2 s1275)
    have s1647 : (v k 162 597) ≠ 3 := (fun hw => l1647 k hw a2 s1275)
    have s1636 : (v k 162 597) ≠ 0 := (fun hw => l1636 k hw s2710)
    exact l435 k s1636 a1 s1643 s1647

private theorem l2715 (k : Nat) : ((v k 324 1194) = 1) → ((v k 324 1192) = 1) → False := by
    intro a0 a1
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s1802 : (v k 162 596) ≠ 1 := (fun hw => l1802 k a1 hw)
    have s1827 : (v k 162 597) ≠ 1 := (fun hw => l1827 k a0 hw)
    have s1828 : (v k 108 398) ≠ 1 := (fun hw => l1828 k a0 hw)
    have s2713 : (v k 162 596) ≠ 0 := (fun hw => l2713 k hw s1827 s1802)
    have s1803 : (v k 324 1191) = 0 := Classical.byContradiction (fun hw => l1803 k a1 hw s2713)
    have s1786 : (v k 108 397) ≠ 0 := (fun hw => l1786 k s1803 hw)
    have s2714 : (v k 54 198) = 0 := Classical.byContradiction (fun hw => l2714 k hw s1827 s1802)
    have s1273 : (v k 54 199) ≠ 0 := (fun hw => l1273 k hw s2714)
    have s1440 : (v k 108 398) ≠ 2 := (fun hw => l1440 k hw s1786 s1273)
    have s1444 : (v k 108 398) ≠ 3 := (fun hw => l1444 k hw s1786 s1273)
    exact l302 k s2711 s1828 s1440 s1444

private theorem l2716 (k : Nat) : ((v k 54 198) = 0) → ((v k 324 1192) = 1) → False := by
    intro a0 a1
    have s1406 : (v k 108 396) ≠ 0 := (fun hw => l1406 k hw a0)
    have s1595 : (v k 162 594) ≠ 0 := (fun hw => l1595 k hw a0)
    have s1425 : (v k 108 397) ≠ 1 := (fun hw => l1425 k hw s1406)
    have s1427 : (v k 108 397) ≠ 2 := (fun hw => l1427 k hw s1406)
    have s1430 : (v k 108 397) ≠ 3 := (fun hw => l1430 k hw s1406)
    have s2712 : (v k 162 595) = 0 := Classical.byContradiction (fun hw => l2712 k s1595 hw)
    have s295 : (v k 108 397) = 0 := Classical.byContradiction (fun hw => l295 k hw s1425 s1427 s1430)
    have s1621 : (v k 162 596) ≠ 0 := (fun hw => l1621 k hw s2712)
    have s1786 : (v k 324 1191) ≠ 0 := (fun hw => l1786 k hw s295)
    exact l1803 k a1 s1786 s1621

private theorem l2717 (k : Nat) : ((v k 108 396) ≠ 0) → ((v k 108 397) ≠ 0) → False := by
    intro a0 a1
    have s1425 : (v k 108 397) ≠ 1 := (fun hw => l1425 k hw a0)
    have s1427 : (v k 108 397) ≠ 2 := (fun hw => l1427 k hw a0)
    have s1430 : (v k 108 397) ≠ 3 := (fun hw => l1430 k hw a0)
    exact l295 k a1 s1425 s1427 s1430

private theorem l2719 (k : Nat) : ((v k 108 400) ≠ 0) → ((v k 108 401) ≠ 0) → False := by
    intro a0 a1
    have s1477 : (v k 108 401) ≠ 1 := (fun hw => l1477 k hw a0)
    have s1479 : (v k 108 401) ≠ 2 := (fun hw => l1479 k hw a0)
    have s1482 : (v k 108 401) ≠ 3 := (fun hw => l1482 k hw a0)
    exact l323 k a1 s1477 s1479 s1482

private theorem l2722 (k : Nat) : ((v k 216 795) ≠ 0) → ((v k 216 796) ≠ 1) → ((v k 216 796) ≠ 0) → False := by
    intro a0 a1 a2
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s1698 : (v k 216 796) ≠ 2 := (fun hw => l1698 k hw a0 s2711)
    have s1702 : (v k 216 796) ≠ 3 := (fun hw => l1702 k hw a0 s2711)
    exact l498 k a2 a1 s1698 s1702

private theorem l2725 (k : Nat) : ((v k 48 178) ≠ 0) → ((v k 48 179) ≠ 0) → False := by
    intro a0 a1
    have s1247 : (v k 48 179) ≠ 1 := (fun hw => l1247 k hw a0)
    have s1249 : (v k 48 179) ≠ 2 := (fun hw => l1249 k hw a0)
    have s1252 : (v k 48 179) ≠ 3 := (fun hw => l1252 k hw a0)
    exact l162 k a1 s1247 s1249 s1252

private theorem l2726 (k : Nat) : ((v k 24 88) ≠ 0) → ((v k 24 89) ≠ 0) → False := by
    intro a0 a1
    have s1143 : (v k 24 89) ≠ 1 := (fun hw => l1143 k hw a0)
    have s1145 : (v k 24 89) ≠ 2 := (fun hw => l1145 k hw a0)
    have s1148 : (v k 24 89) ≠ 3 := (fun hw => l1148 k hw a0)
    exact l64 k a1 s1143 s1145 s1148

private theorem l2727 (k : Nat) (h : Excluded k) : ((v k 216 797) ≠ 0) → ((v k 72 266) ≠ 0) → ((v k 108 399) ≠ 0) → False := by
    intro a0 a1 a2
    have s2688 : (v k 1296 4793) ≠ 3 := (fun hw => l2688 k hw)
    have s2660 : (v k 1296 4794) ≠ 3 := (fun hw => l2660 k h hw)
    have s2703 : (v k 432 1597) ≠ 2 := (fun hw => l2703 k hw)
    have s2704 : (v k 432 1597) ≠ 3 := (fun hw => l2704 k hw)
    have s2696 : (v k 648 2395) ≠ 3 := (fun hw => l2696 k hw)
    have s1721 : (v k 216 798) ≠ 1 := (fun hw => l1721 k hw a0 a2 a1)
    have s1725 : (v k 216 798) ≠ 2 := (fun hw => l1725 k hw a0 a2 a1)
    have s1730 : (v k 216 798) ≠ 3 := (fun hw => l1730 k hw a0 a2 a1)
    have s1738 : (v k 216 799) ≠ 2 := (fun hw => l1738 k hw s1721)
    have s1741 : (v k 216 799) ≠ 3 := (fun hw => l1741 k hw s1721)
    have s512 : (v k 216 798) = 0 := Classical.byContradiction (fun hw => l512 k hw s1721 s1725 s1730)
    have s2241 : (v k 648 2394) ≠ 0 := (fun hw => l2241 k hw s512)
    have s1733 : (v k 216 799) ≠ 0 := (fun hw => l1733 k hw s512)
    have s2098 : (v k 432 1598) ≠ 3 := (fun hw => l2098 k hw s2703 s1738)
    have s2259 : (v k 648 2395) ≠ 1 := (fun hw => l2259 k hw s2241)
    have s2261 : (v k 648 2395) ≠ 2 := (fun hw => l2261 k hw s2241)
    have s519 : (v k 216 799) = 1 := Classical.byContradiction (fun hw => l519 k s1733 hw s1738 s1741)
    have s855 : (v k 648 2395) = 0 := Classical.byContradiction (fun hw => l855 k hw s2259 s2261 s2696)
    have s2058 : (v k 432 1596) ≠ 0 := (fun hw => l2058 k hw s512)
    have s2088 : (v k 432 1598) ≠ 1 := (fun hw => l2088 k hw s519)
    have s2284 : (v k 648 2397) ≠ 1 := (fun hw => l2284 k hw s519)
    have s2267 : (v k 648 2396) ≠ 0 := (fun hw => l2267 k hw s855)
    have s2077 : (v k 432 1597) ≠ 1 := (fun hw => l2077 k hw s2058)
    have s2292 : (v k 648 2397) ≠ 3 := (fun hw => l2292 k hw s2267 s1733)
    have s743 : (v k 432 1597) = 0 := Classical.byContradiction (fun hw => l743 k hw s2077 s2703 s2704)
    have s2085 : (v k 432 1598) ≠ 0 := (fun hw => l2085 k hw s743)
    have s2288 : (v k 648 2397) ≠ 2 := (fun hw => l2288 k hw s2267 s1733)
    have s869 : (v k 648 2397) = 0 := Classical.byContradiction (fun hw => l869 k hw s2284 s2288 s2292)
    have s2492 : (v k 1296 4791) ≠ 0 := (fun hw => l2492 k hw s743)
    have s750 : (v k 432 1598) = 2 := Classical.byContradiction (fun hw => l750 k s2085 s2088 hw s2098)
    have s2530 : (v k 1296 4794) ≠ 0 := (fun hw => l2530 k hw s869)
    have s2509 : (v k 1296 4792) ≠ 1 := (fun hw => l2509 k hw s2492 s2267)
    have s2512 : (v k 1296 4792) ≠ 2 := (fun hw => l2512 k hw s2492 s2267)
    have s2516 : (v k 1296 4792) ≠ 3 := (fun hw => l2516 k hw s2492 s2267)
    have s2538 : (v k 1296 4794) ≠ 2 := (fun hw => l2538 k hw s750)
    have s1016 : (v k 1296 4794) = 1 := Classical.byContradiction (fun hw => l1016 k s2530 hw s2538 s2660)
    have s2524 : (v k 1296 4793) ≠ 2 := (fun hw => l2524 k hw s2509)
    have s1002 : (v k 1296 4792) = 0 := Classical.byContradiction (fun hw => l1002 k hw s2509 s2512 s2516)
    have s2532 : (v k 1296 4793) ≠ 1 := (fun hw => l2532 k s1016 hw)
    have s2519 : (v k 1296 4793) ≠ 0 := (fun hw => l2519 k hw s1002)
    exact l1009 k s2519 s2532 s2524 s2688

private theorem l2728 (k : Nat) (h : Excluded k) : ((v k 72 265) = 0) → ((v k 108 399) ≠ 0) → False := by
    intro a0 a1
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s1391 : (v k 72 266) ≠ 0 := (fun hw => l1391 k hw a0)
    have s1678 : (v k 216 795) ≠ 0 := (fun hw => l1678 k hw a0)
    have s1695 : (v k 216 796) ≠ 1 := (fun hw => l1695 k hw s1678 s2711)
    have s2722 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l2722 k s1678 s1695 hw)
    have s1705 : (v k 216 797) ≠ 0 := (fun hw => l1705 k hw s2722)
    exact l2727 k h s1705 s1391 a1

private theorem l2729 (k : Nat) : ((v k 72 265) = 2) → False := by
    intro a0
    have s1385 : (v k 72 264) = 0 := Classical.byContradiction (fun hw => l1385 k a0 hw)
    have s1386 : (v k 72 264) = 1 := Classical.byContradiction (fun hw => l1386 k a0 hw)
    exact l240 k s1385 s1386

private theorem l2730 (k : Nat) : ((v k 72 265) = 3) → False := by
    intro a0
    have s1388 : (v k 72 264) = 0 := Classical.byContradiction (fun hw => l1388 k a0 hw)
    have s1390 : (v k 72 264) = 2 := Classical.byContradiction (fun hw => l1390 k a0 hw)
    exact l241 k s1388 s1390

private theorem l2731 (k : Nat) (h : Excluded k) : ((v k 216 806) = 2) → ((v k 1296 4836) = 2) → False := by
    intro a0 a1
    have s2729 : (v k 72 265) ≠ 2 := (fun hw => l2729 k hw)
    have s2730 : (v k 72 265) ≠ 3 := (fun hw => l2730 k hw)
    have s2686 : (v k 1296 4835) = 1 := Classical.byContradiction (fun hw => l2686 k h hw a1)
    have s1080 : (v k 1296 4835) ≠ 0 := (fun hw => l1080 k hw s2686)
    have s2682 : (v k 216 805) = 0 := Classical.byContradiction (fun hw => l2682 k h hw a0)
    have s2684 : (v k 648 2416) = 0 := Classical.byContradiction (fun hw => l2684 k h a0 hw)
    have s541 : (v k 216 805) ≠ 1 := (fun hw => l541 k s2682 hw)
    have s2128 : (v k 432 1610) ≠ 0 := (fun hw => l2128 k hw s2682)
    have s2352 : (v k 324 1208) ≠ 0 := (fun hw => l2352 k s2684 hw)
    have s1779 : (v k 108 403) = 1 := Classical.byContradiction (fun hw => l1779 k a0 s541 hw)
    have s338 : (v k 108 403) ≠ 0 := (fun hw => l338 k hw s1779)
    have s1505 : (v k 108 402) = 0 := Classical.byContradiction (fun hw => l1505 k s1779 hw)
    have s1966 : (v k 324 1209) ≠ 1 := (fun hw => l1966 k hw s1779)
    have s1974 : (v k 324 1209) ≠ 3 := (fun hw => l1974 k hw s2352 s338)
    have s1970 : (v k 324 1209) ≠ 2 := (fun hw => l1970 k hw s2352 s338)
    have s1485 : (v k 108 401) ≠ 0 := (fun hw => l1485 k s1505 hw)
    have s673 : (v k 324 1209) = 0 := Classical.byContradiction (fun hw => l673 k hw s1966 s1970 s1974)
    have s2376 : (v k 648 2418) ≠ 0 := (fun hw => l2376 k hw s673)
    have s2651 : (v k 432 1612) = 0 := Classical.byContradiction (fun hw => l2651 k a1 s1080 s2376 hw)
    have s2155 : (v k 432 1611) ≠ 0 := (fun hw => l2155 k s2651 hw)
    have s2719 : (v k 108 400) = 0 := Classical.byContradiction (fun hw => l2719 k hw s1485)
    have s1461 : (v k 108 399) ≠ 0 := (fun hw => l1461 k s2719 hw)
    have s2728 : (v k 72 265) ≠ 0 := (fun hw => l2728 k h hw s1461)
    have s246 : (v k 72 265) = 1 := Classical.byContradiction (fun hw => l246 k s2728 hw s2729 s2730)
    have s1383 : (v k 72 264) = 0 := Classical.byContradiction (fun hw => l1383 k s246 hw)
    have s1365 : (v k 24 88) ≠ 0 := (fun hw => l1365 k s1383 hw)
    have s2726 : (v k 24 89) = 0 := Classical.byContradiction (fun hw => l2726 k s1365 hw)
    have s1232 : (v k 48 178) ≠ 0 := (fun hw => l1232 k hw s2726)
    have s2725 : (v k 48 179) = 0 := Classical.byContradiction (fun hw => l2725 k s1232 hw)
    have s1580 : (v k 144 537) ≠ 0 := (fun hw => l1580 k hw s2725)
    have s2145 : (v k 432 1611) ≠ 1 := (fun hw => l2145 k hw s2128 s1580)
    have s2152 : (v k 432 1611) ≠ 3 := (fun hw => l2152 k hw s2128 s1580)
    have s785 : (v k 432 1611) = 2 := Classical.byContradiction (fun hw => l785 k s2155 s2145 hw s2152)
    exact l2148 k s785 s2128 s1580

private theorem l2732 (k : Nat) (h : Excluded k) : ((v k 432 1610) ≠ 0) → ((v k 144 537) ≠ 0) → ((v k 1296 4836) = 2) → False := by
    intro a0 a1 a2
    have s2731 : (v k 216 806) ≠ 2 := (fun hw => l2731 k h hw a2)
    have s2680 : (v k 216 806) = 1 := Classical.byContradiction (fun hw => l2680 k s2731 hw)
    have s2158 : (v k 432 1612) ≠ 1 := (fun hw => l2158 k hw s2680)
    have s2650 : (v k 432 1612) ≠ 2 := (fun hw => l2650 k a2 hw)
    have s2145 : (v k 432 1611) ≠ 1 := (fun hw => l2145 k hw a0 a1)
    have s2148 : (v k 432 1611) ≠ 2 := (fun hw => l2148 k hw a0 a1)
    have s2152 : (v k 432 1611) ≠ 3 := (fun hw => l2152 k hw a0 a1)
    have s2168 : (v k 432 1612) ≠ 3 := (fun hw => l2168 k hw s2148 s2731)
    have s785 : (v k 432 1611) = 0 := Classical.byContradiction (fun hw => l785 k hw s2145 s2148 s2152)
    have s792 : (v k 432 1612) = 0 := Classical.byContradiction (fun hw => l792 k hw s2158 s2650 s2168)
    exact l2155 k s792 s785

private theorem l2733 (k : Nat) : ((v k 216 805) ≠ 0) → ((v k 216 805) ≠ 1) → False := by
    intro a0 a1
    have s2679 : (v k 216 804) = 0 := Classical.byContradiction (fun hw => l2679 k hw a0)
    have s534 : (v k 216 804) ≠ 1 := (fun hw => l534 k s2679 hw)
    have s1766 : (v k 216 805) ≠ 2 := (fun hw => l1766 k hw s534)
    have s1769 : (v k 216 805) ≠ 3 := (fun hw => l1769 k hw s534)
    exact l540 k a0 a1 s1766 s1769

private theorem l2738 (k : Nat) : ((v k 36 133) = 2) → False := by
    intro a0
    have s1225 : (v k 36 132) = 0 := Classical.byContradiction (fun hw => l1225 k a0 hw)
    have s1226 : (v k 36 132) = 1 := Classical.byContradiction (fun hw => l1226 k a0 hw)
    exact l121 k s1225 s1226

private theorem l2740 (k : Nat) : ((v k 36 133) = 3) → False := by
    intro a0
    have s1228 : (v k 36 132) = 0 := Classical.byContradiction (fun hw => l1228 k a0 hw)
    have s1230 : (v k 36 132) = 2 := Classical.byContradiction (fun hw => l1230 k a0 hw)
    exact l122 k s1228 s1230

private theorem l2741 (k : Nat) : ((v k 648 2384) ≠ 0) → ((v k 648 2385) ≠ 0) → ((v k 648 2385) ≠ 1) → ((v k 216 795) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2190 : (v k 648 2385) ≠ 2 := (fun hw => l2190 k hw a0 a3)
    have s2194 : (v k 648 2385) ≠ 3 := (fun hw => l2194 k hw a0 a3)
    exact l813 k a1 a2 s2190 s2194

private theorem l2749 (k : Nat) : ((v k 144 527) = 3) → False := by
    intro a0
    have s1534 : (v k 144 526) = 0 := Classical.byContradiction (fun hw => l1534 k a0 hw)
    have s1536 : (v k 144 526) = 2 := Classical.byContradiction (fun hw => l1536 k a0 hw)
    exact l353 k s1534 s1536

private theorem l2750 (k : Nat) : ((v k 72 263) = 3) → False := by
    intro a0
    have s1360 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l1360 k a0 hw)
    have s1362 : (v k 72 262) = 2 := Classical.byContradiction (fun hw => l1362 k a0 hw)
    exact l227 k s1360 s1362

private theorem l2751 (k : Nat) : ((v k 72 263) = 2) → False := by
    intro a0
    have s1357 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l1357 k a0 hw)
    have s1358 : (v k 72 262) = 1 := Classical.byContradiction (fun hw => l1358 k a0 hw)
    exact l226 k s1357 s1358

private theorem l2752 (k : Nat) : ((v k 72 261) = 3) → ((v k 24 87) ≠ 0) → False := by
    intro a0 a1
    have s1336 : (v k 72 260) = 0 := Classical.byContradiction (fun hw => l1336 k a0 hw a1)
    have s212 : (v k 72 260) ≠ 1 := (fun hw => l212 k s1336 hw)
    have s213 : (v k 72 260) ≠ 2 := (fun hw => l213 k s1336 hw)
    have s1337 : (v k 24 87) = 1 := Classical.byContradiction (fun hw => l1337 k a0 s212 hw)
    have s1338 : (v k 24 87) = 2 := Classical.byContradiction (fun hw => l1338 k a0 s213 hw)
    exact l54 k s1337 s1338

private theorem l2753 (k : Nat) : ((v k 36 130) ≠ 0) → ((v k 36 131) ≠ 0) → False := by
    intro a0 a1
    have s1195 : (v k 36 131) ≠ 1 := (fun hw => l1195 k hw a0)
    have s1197 : (v k 36 131) ≠ 2 := (fun hw => l1197 k hw a0)
    have s1200 : (v k 36 131) ≠ 3 := (fun hw => l1200 k hw a0)
    exact l113 k a1 s1195 s1197 s1200

private theorem l2754 (k : Nat) : ((v k 144 526) ≠ 0) → ((v k 144 527) ≠ 0) → False := by
    intro a0 a1
    have s2749 : (v k 144 527) ≠ 3 := (fun hw => l2749 k hw)
    have s1529 : (v k 144 527) ≠ 1 := (fun hw => l1529 k hw a0)
    have s1531 : (v k 144 527) ≠ 2 := (fun hw => l1531 k hw a0)
    exact l358 k a1 s1529 s1531 s2749

private theorem l2755 (k : Nat) : ((v k 24 87) ≠ 0) → ((v k 72 261) ≠ 0) → ((v k 72 260) ≠ 0) → False := by
    intro a0 a1 a2
    have s2752 : (v k 72 261) ≠ 3 := (fun hw => l2752 k hw a0)
    have s1329 : (v k 72 261) ≠ 1 := (fun hw => l1329 k hw a2 a0)
    have s1332 : (v k 72 261) ≠ 2 := (fun hw => l1332 k hw a2 a0)
    exact l218 k a1 s1329 s1332 s2752

private theorem l2757 (k : Nat) (h : Excluded k) : ((v k 432 1610) ≠ 0) → ((v k 1296 4836) ≠ 0) → ((v k 1296 4834) ≠ 1) → ((v k 648 2417) ≠ 0) → ((v k 144 537) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s2662 : (v k 1296 4836) ≠ 3 := (fun hw => l2662 k h hw)
    have s2663 : (v k 1296 4835) ≠ 3 := (fun hw => l2663 k hw)
    have s2636 : (v k 1296 4835) ≠ 2 := (fun hw => l2636 k hw a2)
    have s2732 : (v k 1296 4836) ≠ 2 := (fun hw => l2732 k h a0 a4 hw)
    have s2145 : (v k 432 1611) ≠ 1 := (fun hw => l2145 k hw a0 a4)
    have s2148 : (v k 432 1611) ≠ 2 := (fun hw => l2148 k hw a0 a4)
    have s2152 : (v k 432 1611) ≠ 3 := (fun hw => l2152 k hw a0 a4)
    have s1086 : (v k 1296 4836) = 1 := Classical.byContradiction (fun hw => l1086 k a1 hw s2732 s2662)
    have s785 : (v k 432 1611) = 0 := Classical.byContradiction (fun hw => l785 k hw s2145 s2148 s2152)
    have s2644 : (v k 1296 4835) ≠ 1 := (fun hw => l2644 k s1086 hw)
    have s2604 : (v k 1296 4833) ≠ 0 := (fun hw => l2604 k hw s785)
    have s1079 : (v k 1296 4835) = 0 := Classical.byContradiction (fun hw => l1079 k hw s2644 s2636 s2663)
    have s2624 : (v k 1296 4834) ≠ 2 := (fun hw => l2624 k hw s2604 a3)
    have s2628 : (v k 1296 4834) ≠ 3 := (fun hw => l2628 k hw s2604 a3)
    have s2631 : (v k 1296 4834) ≠ 0 := (fun hw => l2631 k s1079 hw)
    exact l1072 k s2631 a2 s2624 s2628

private theorem l2758 (k : Nat) (h : Excluded k) : ((v k 216 805) ≠ 0) → False := by
    intro a0
    have s2682 : (v k 216 806) ≠ 2 := (fun hw => l2682 k h a0 hw)
    have s2733 : (v k 216 805) = 1 := Classical.byContradiction (fun hw => l2733 k a0 hw)
    have s2680 : (v k 216 806) = 1 := Classical.byContradiction (fun hw => l2680 k s2682 hw)
    exact l1773 k s2680 s2733

private theorem l2759 (k : Nat) (h : Excluded k) : ((v k 216 805) = 1) → False := by
    intro a0
    have s2758 : (v k 216 805) = 0 := Classical.byContradiction (fun hw => l2758 k h hw)
    exact l541 k s2758 a0

private theorem l2763 (k : Nat) (h : Excluded k) : ((v k 432 1610) = 0) → False := by
    intro a0
    have s2758 : (v k 216 805) = 0 := Classical.byContradiction (fun hw => l2758 k h hw)
    exact l2128 k a0 s2758

private theorem l2764 (k : Nat) (h : Excluded k) : ((v k 648 2415) = 0) → False := by
    intro a0
    have s2758 : (v k 216 805) = 0 := Classical.byContradiction (fun hw => l2758 k h hw)
    exact l2338 k a0 s2758

private theorem l2765 (k : Nat) (h : Excluded k) : ((v k 648 2417) ≠ 0) → ((v k 144 537) ≠ 0) → ((v k 108 403) ≠ 1) → False := by
    intro a0 a1 a2
    have s2677 : (v k 108 403) ≠ 3 := (fun hw => l2677 k hw)
    have s2676 : (v k 108 403) ≠ 2 := (fun hw => l2676 k hw)
    have s2759 : (v k 216 805) ≠ 1 := (fun hw => l2759 k h hw)
    have s2763 : (v k 432 1610) ≠ 0 := (fun hw => l2763 k h hw)
    have s2152 : (v k 432 1611) ≠ 3 := (fun hw => l2152 k hw s2763 a1)
    have s2145 : (v k 432 1611) ≠ 1 := (fun hw => l2145 k hw s2763 a1)
    have s2148 : (v k 432 1611) ≠ 2 := (fun hw => l2148 k hw s2763 a1)
    have s785 : (v k 432 1611) = 0 := Classical.byContradiction (fun hw => l785 k hw s2145 s2148 s2152)
    have s2604 : (v k 1296 4833) ≠ 0 := (fun hw => l2604 k hw s785)
    have s1779 : (v k 216 806) ≠ 2 := (fun hw => l1779 k hw s2759 a2)
    have s2680 : (v k 216 806) = 1 := Classical.byContradiction (fun hw => l2680 k s1779 hw)
    have s2380 : (v k 648 2418) ≠ 1 := (fun hw => l2380 k hw s2680)
    have s337 : (v k 108 403) = 0 := Classical.byContradiction (fun hw => l337 k hw a2 s2676 s2677)
    have s1964 : (v k 324 1209) ≠ 0 := (fun hw => l1964 k hw s337)
    have s1772 : (v k 216 806) ≠ 0 := (fun hw => l1772 k hw s337)
    have s2385 : (v k 648 2418) ≠ 2 := (fun hw => l2385 k hw a0 s1964 s1772)
    have s2390 : (v k 648 2418) ≠ 3 := (fun hw => l2390 k hw a0 s1964 s1772)
    have s2621 : (v k 1296 4834) ≠ 1 := (fun hw => l2621 k hw s2604 a0)
    have s925 : (v k 648 2418) = 0 := Classical.byContradiction (fun hw => l925 k hw s2380 s2385 s2390)
    have s2757 : (v k 1296 4836) = 0 := Classical.byContradiction (fun hw => l2757 k h s2763 hw s2621 a0 a1)
    exact l2642 k s2757 s925

private theorem l2767 (k : Nat) (h : Excluded k) : ((v k 324 1208) ≠ 0) → ((v k 648 2416) ≠ 0) → False := by
    intro a0 a1
    have s2764 : (v k 648 2415) ≠ 0 := (fun hw => l2764 k h hw)
    have s2355 : (v k 648 2416) ≠ 1 := (fun hw => l2355 k hw s2764 a0)
    have s2358 : (v k 648 2416) ≠ 2 := (fun hw => l2358 k hw s2764 a0)
    have s2362 : (v k 648 2416) ≠ 3 := (fun hw => l2362 k hw s2764 a0)
    exact l911 k a1 s2355 s2358 s2362

private theorem l2770 (k : Nat) : ((v k 162 602) ≠ 0) → ((v k 162 603) ≠ 0) → ((v k 54 201) ≠ 0) → False := by
    intro a0 a1 a2
    have s1653 : (v k 162 603) ≠ 1 := (fun hw => l1653 k hw a0 a2)
    have s1656 : (v k 162 603) ≠ 2 := (fun hw => l1656 k hw a0 a2)
    have s1660 : (v k 162 603) ≠ 3 := (fun hw => l1660 k hw a0 a2)
    exact l463 k a1 s1653 s1656 s1660

private theorem l2771 (k : Nat) : ((v k 324 1206) = 0) → ((v k 54 201) ≠ 0) → False := by
    intro a0 a1
    have s2706 : (v k 324 1205) ≠ 3 := (fun hw => l2706 k hw)
    have s1921 : (v k 324 1205) ≠ 0 := (fun hw => l1921 k a0 hw)
    have s1922 : (v k 162 603) ≠ 0 := (fun hw => l1922 k a0 hw)
    have s2770 : (v k 162 602) = 0 := Classical.byContradiction (fun hw => l2770 k hw s1922 a1)
    have s1898 : (v k 324 1204) ≠ 0 := (fun hw => l1898 k hw s2770)
    have s1913 : (v k 324 1205) ≠ 1 := (fun hw => l1913 k hw s1898)
    have s1915 : (v k 324 1205) ≠ 2 := (fun hw => l1915 k hw s1898)
    exact l645 k s1921 s1913 s1915 s2706

private theorem l2773 (k : Nat) (h : Excluded k) : ((v k 72 265) = 0) → ((v k 432 1590) ≠ 0) → ((v k 216 795) ≠ 0) → False := by
    intro a0 a1 a2
    have s2738 : (v k 36 133) ≠ 2 := (fun hw => l2738 k hw)
    have s2740 : (v k 36 133) ≠ 3 := (fun hw => l2740 k hw)
    have s2750 : (v k 72 263) ≠ 3 := (fun hw => l2750 k hw)
    have s2751 : (v k 72 263) ≠ 2 := (fun hw => l2751 k hw)
    have s2729 : (v k 72 265) ≠ 2 := (fun hw => l2729 k hw)
    have s247 : (v k 72 265) ≠ 1 := (fun hw => l247 k a0 hw)
    have s1381 : (v k 72 264) ≠ 0 := (fun hw => l1381 k a0 hw)
    have s1566 : (v k 144 530) ≠ 0 := (fun hw => l1566 k hw a0)
    have s2728 : (v k 108 399) = 0 := Classical.byContradiction (fun hw => l2728 k h a0 hw)
    have s1448 : (v k 36 133) ≠ 0 := (fun hw => l1448 k s2728 hw)
    have s1461 : (v k 108 400) ≠ 0 := (fun hw => l1461 k hw s2728)
    have s127 : (v k 36 133) = 1 := Classical.byContradiction (fun hw => l127 k s1448 hw s2738 s2740)
    have s2719 : (v k 108 401) = 0 := Classical.byContradiction (fun hw => l2719 k s1461 hw)
    have s1222 : (v k 36 132) ≠ 1 := (fun hw => l1222 k s127 hw)
    have s1223 : (v k 36 132) = 0 := Classical.byContradiction (fun hw => l1223 k s127 hw)
    have s1485 : (v k 108 402) ≠ 0 := (fun hw => l1485 k hw s2719)
    have s122 : (v k 36 132) ≠ 2 := (fun hw => l122 k s1223 hw)
    have s1203 : (v k 36 131) ≠ 0 := (fun hw => l1203 k s1223 hw)
    have s1204 : (v k 18 66) ≠ 0 := (fun hw => l1204 k s1223 hw)
    have s1407 : (v k 108 396) ≠ 0 := (fun hw => l1407 k hw s1223)
    have s1505 : (v k 108 403) ≠ 1 := (fun hw => l1505 k hw s1485)
    have s1119 : (v k 18 67) ≠ 1 := (fun hw => l1119 k hw s1204)
    have s1121 : (v k 18 67) ≠ 2 := (fun hw => l1121 k hw s1204)
    have s1124 : (v k 18 67) ≠ 3 := (fun hw => l1124 k hw s1204)
    have s2717 : (v k 108 397) = 0 := Classical.byContradiction (fun hw => l2717 k s1407 hw)
    have s43 : (v k 18 67) = 0 := Classical.byContradiction (fun hw => l43 k hw s1119 s1121 s1124)
    have s1664 : (v k 216 794) ≠ 0 := (fun hw => l1664 k hw s2717)
    have s1298 : (v k 54 201) ≠ 0 := (fun hw => l1298 k hw s43)
    have s2753 : (v k 36 130) = 0 := Classical.byContradiction (fun hw => l2753 k hw s1203)
    have s1312 : (v k 72 260) ≠ 0 := (fun hw => l1312 k hw s2753)
    have s2771 : (v k 324 1206) ≠ 0 := (fun hw => l2771 k hw s1298)
    have s1941 : (v k 324 1207) ≠ 1 := (fun hw => l1941 k hw s2771)
    have s1943 : (v k 324 1207) ≠ 2 := (fun hw => l1943 k hw s2771)
    have s1946 : (v k 324 1207) ≠ 3 := (fun hw => l1946 k hw s2771)
    have s659 : (v k 324 1207) = 0 := Classical.byContradiction (fun hw => l659 k hw s1941 s1943 s1946)
    have s1949 : (v k 324 1208) ≠ 0 := (fun hw => l1949 k hw s659)
    have s2767 : (v k 648 2416) = 0 := Classical.byContradiction (fun hw => l2767 k h s1949 hw)
    have s2365 : (v k 648 2417) ≠ 0 := (fun hw => l2365 k hw s2767)
    have s2765 : (v k 144 537) = 0 := Classical.byContradiction (fun hw => l2765 k h s2365 hw s1505)
    have s1580 : (v k 48 179) ≠ 0 := (fun hw => l1580 k s2765 hw)
    have s2725 : (v k 48 178) = 0 := Classical.byContradiction (fun hw => l2725 k hw s1580)
    have s1232 : (v k 24 89) ≠ 0 := (fun hw => l1232 k s2725 hw)
    have s2726 : (v k 24 88) = 0 := Classical.byContradiction (fun hw => l2726 k hw s1232)
    have s58 : (v k 24 88) ≠ 1 := (fun hw => l58 k s2726 hw)
    have s59 : (v k 24 88) ≠ 2 := (fun hw => l59 k s2726 hw)
    have s1127 : (v k 24 87) ≠ 0 := (fun hw => l1127 k s2726 hw)
    have s1380 : (v k 72 264) ≠ 3 := (fun hw => l1380 k hw s2751 s122 s59)
    have s2755 : (v k 72 261) = 0 := Classical.byContradiction (fun hw => l2755 k s1127 hw s1312)
    have s1339 : (v k 72 262) ≠ 0 := (fun hw => l1339 k hw s2755)
    have s1355 : (v k 72 263) ≠ 1 := (fun hw => l1355 k hw s1339)
    have s1374 : (v k 72 264) ≠ 2 := (fun hw => l1374 k hw s1355 s1222 s58)
    have s232 : (v k 72 263) = 0 := Classical.byContradiction (fun hw => l232 k hw s1355 s2751 s2750)
    have s239 : (v k 72 264) = 1 := Classical.byContradiction (fun hw => l239 k s1381 hw s1374 s1380)
    have s1514 : (v k 144 526) ≠ 0 := (fun hw => l1514 k hw s232)
    have s1541 : (v k 144 528) ≠ 1 := (fun hw => l1541 k hw s239)
    have s2754 : (v k 144 527) = 0 := Classical.byContradiction (fun hw => l2754 k s1514 hw)
    have s1560 : (v k 144 529) ≠ 2 := (fun hw => l1560 k hw s1541)
    have s1563 : (v k 144 529) ≠ 3 := (fun hw => l1563 k hw s1541)
    have s1537 : (v k 144 528) ≠ 0 := (fun hw => l1537 k hw s2754)
    have s1578 : (v k 144 530) ≠ 3 := (fun hw => l1578 k hw s1560 s2729)
    have s1557 : (v k 144 529) ≠ 1 := (fun hw => l1557 k hw s1537)
    have s1573 : (v k 144 530) ≠ 2 := (fun hw => l1573 k hw s1557 s247)
    have s372 : (v k 144 529) = 0 := Classical.byContradiction (fun hw => l372 k hw s1557 s1560 s1563)
    have s379 : (v k 144 530) = 1 := Classical.byContradiction (fun hw => l379 k s1566 hw s1573 s1578)
    have s1978 : (v k 432 1587) ≠ 0 := (fun hw => l1978 k hw s372)
    have s1998 : (v k 432 1588) ≠ 2 := (fun hw => l1998 k hw s1978 s1664)
    have s1995 : (v k 432 1588) ≠ 1 := (fun hw => l1995 k hw s1978 s1664)
    have s2002 : (v k 432 1588) ≠ 3 := (fun hw => l2002 k hw s1978 s1664)
    have s694 : (v k 432 1588) = 0 := Classical.byContradiction (fun hw => l694 k hw s1995 s1998 s2002)
    have s2005 : (v k 432 1589) ≠ 0 := (fun hw => l2005 k hw s694)
    have s2025 : (v k 432 1590) ≠ 2 := (fun hw => l2025 k hw s2005 a2 s1566)
    have s2020 : (v k 432 1590) ≠ 1 := (fun hw => l2020 k hw s379)
    have s2030 : (v k 432 1590) ≠ 3 := (fun hw => l2030 k hw s2005 a2 s1566)
    exact l708 k a1 s2020 s2025 s2030

private theorem l2776 (k : Nat) (h : Excluded k) : ((v k 36 133) = 0) → ((v k 216 797) ≠ 0) → False := by
    intro a0 a1
    have s1392 : (v k 72 266) ≠ 0 := (fun hw => l1392 k hw a0)
    have s1448 : (v k 108 399) ≠ 0 := (fun hw => l1448 k hw a0)
    exact l2727 k h a1 s1392 s1448

private theorem l2778 (k : Nat) (h : Excluded k) : ((v k 324 1194) ≠ 1) → ((v k 216 795) ≠ 0) → ((v k 648 2386) = 1) → False := by
    intro a0 a1 a2
    have s2740 : (v k 36 133) ≠ 3 := (fun hw => l2740 k hw)
    have s2738 : (v k 36 133) ≠ 2 := (fun hw => l2738 k hw)
    have s2730 : (v k 72 265) ≠ 3 := (fun hw => l2730 k hw)
    have s2729 : (v k 72 265) ≠ 2 := (fun hw => l2729 k hw)
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s2691 : (v k 1296 4775) ≠ 3 := (fun hw => l2691 k hw)
    have s2659 : (v k 1296 4776) ≠ 3 := (fun hw => l2659 k h hw)
    have s821 : (v k 648 2386) ≠ 0 := (fun hw => l821 k hw a2)
    have s2218 : (v k 648 2387) ≠ 3 := (fun hw => l2218 k hw s821)
    have s2215 : (v k 648 2387) ≠ 2 := (fun hw => l2215 k hw s821)
    have s2212 : (v k 648 2387) ≠ 1 := (fun hw => l2212 k hw a2)
    have s827 : (v k 648 2387) = 0 := Classical.byContradiction (fun hw => l827 k hw s2212 s2215 s2218)
    have s2450 : (v k 1296 4774) ≠ 0 := (fun hw => l2450 k hw s827)
    have s2467 : (v k 1296 4775) ≠ 2 := (fun hw => l2467 k hw s2450)
    have s2465 : (v k 1296 4775) ≠ 1 := (fun hw => l2465 k hw s2450)
    have s974 : (v k 1296 4775) = 0 := Classical.byContradiction (fun hw => l974 k hw s2465 s2467 s2691)
    have s2473 : (v k 1296 4776) ≠ 0 := (fun hw => l2473 k hw s974)
    have s1695 : (v k 216 796) ≠ 1 := (fun hw => l1695 k hw a1 s2711)
    have s2722 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l2722 k a1 s1695 hw)
    have s2044 : (v k 432 1592) ≠ 0 := (fun hw => l2044 k hw s2722)
    have s1698 : (v k 216 796) ≠ 2 := (fun hw => l1698 k hw a1 s2711)
    have s1705 : (v k 216 797) ≠ 0 := (fun hw => l1705 k hw s2722)
    have s2776 : (v k 36 133) ≠ 0 := (fun hw => l2776 k h hw s1705)
    have s127 : (v k 36 133) = 1 := Classical.byContradiction (fun hw => l127 k s2776 hw s2738 s2740)
    have s1223 : (v k 36 132) = 0 := Classical.byContradiction (fun hw => l1223 k s127 hw)
    have s1364 : (v k 72 264) ≠ 0 := (fun hw => l1364 k hw s1223)
    have s1383 : (v k 72 265) ≠ 1 := (fun hw => l1383 k hw s1364)
    have s246 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l246 k hw s1383 s2729 s2730)
    have s2773 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l2773 k h s246 hw a1)
    have s709 : (v k 432 1590) ≠ 1 := (fun hw => l709 k s2773 hw)
    have s2038 : (v k 432 1591) ≠ 2 := (fun hw => l2038 k hw s709)
    have s2056 : (v k 432 1592) ≠ 3 := (fun hw => l2056 k hw s2038 s1698)
    have s2033 : (v k 432 1591) ≠ 0 := (fun hw => l2033 k hw s2773)
    have s2694 : (v k 432 1591) = 1 := Classical.byContradiction (fun hw => l2694 k hw s2033)
    have s2045 : (v k 432 1592) ≠ 1 := (fun hw => l2045 k hw s2694)
    have s722 : (v k 432 1592) = 2 := Classical.byContradiction (fun hw => l722 k s2044 s2045 hw s2056)
    have s2482 : (v k 1296 4776) ≠ 2 := (fun hw => l2482 k hw s722)
    have s981 : (v k 1296 4776) = 1 := Classical.byContradiction (fun hw => l981 k s2473 hw s2482 s2659)
    have s2477 : (v k 648 2388) ≠ 1 := (fun hw => l2477 k s981 hw)
    have s2221 : (v k 648 2388) ≠ 0 := (fun hw => l2221 k hw s827)
    have s2237 : (v k 648 2388) ≠ 3 := (fun hw => l2237 k hw s2212 a0 s1695)
    have s2232 : (v k 648 2388) ≠ 2 := (fun hw => l2232 k hw s2212 a0 s1695)
    exact l834 k s2221 s2477 s2232 s2237

private theorem l2779 (k : Nat) : ((v k 54 199) ≠ 1) → ((v k 108 398) ≠ 1) → ((v k 108 397) ≠ 1) → False := by
    intro a0 a1 a2
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s1441 : (v k 108 398) ≠ 2 := (fun hw => l1441 k hw a2 a0)
    have s1445 : (v k 108 398) ≠ 3 := (fun hw => l1445 k hw a2 a0)
    exact l302 k s2711 a1 s1441 s1445

private theorem l2780 (k : Nat) : ((v k 324 1192) ≠ 1) → ((v k 324 1192) ≠ 3) → ((v k 324 1192) ≠ 2) → ((v k 324 1193) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s1818 : (v k 324 1193) ≠ 2 := (fun hw => l1818 k hw a0)
    have s1821 : (v k 324 1193) ≠ 3 := (fun hw => l1821 k hw a0)
    have s575 : (v k 324 1193) = 0 := Classical.byContradiction (fun hw => l575 k hw a3 s1818 s1821)
    have s1813 : (v k 324 1192) ≠ 0 := (fun hw => l1813 k s575 hw)
    exact l568 k s1813 a0 a2 a1

private theorem l2781 (k : Nat) (h : Excluded k) : ((v k 216 795) ≠ 0) → ((v k 648 2386) = 1) → False := by
    intro a0 a1
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s2738 : (v k 36 133) ≠ 2 := (fun hw => l2738 k hw)
    have s2740 : (v k 36 133) ≠ 3 := (fun hw => l2740 k hw)
    have s2200 : (v k 324 1193) ≠ 1 := (fun hw => l2200 k a1 hw)
    have s1695 : (v k 216 796) ≠ 1 := (fun hw => l1695 k hw a0 s2711)
    have s2722 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l2722 k a0 s1695 hw)
    have s1705 : (v k 216 797) ≠ 0 := (fun hw => l1705 k hw s2722)
    have s2776 : (v k 36 133) ≠ 0 := (fun hw => l2776 k h hw s1705)
    have s127 : (v k 36 133) = 1 := Classical.byContradiction (fun hw => l127 k s2776 hw s2738 s2740)
    have s1223 : (v k 36 132) = 0 := Classical.byContradiction (fun hw => l1223 k s127 hw)
    have s1407 : (v k 108 396) ≠ 0 := (fun hw => l1407 k hw s1223)
    have s1425 : (v k 108 397) ≠ 1 := (fun hw => l1425 k hw s1407)
    have s2717 : (v k 108 397) = 0 := Classical.byContradiction (fun hw => l2717 k s1407 hw)
    have s1786 : (v k 324 1191) ≠ 0 := (fun hw => l1786 k hw s2717)
    have s2778 : (v k 324 1194) = 1 := Classical.byContradiction (fun hw => l2778 k h hw a0 a1)
    have s1828 : (v k 108 398) ≠ 1 := (fun hw => l1828 k s2778 hw)
    have s2779 : (v k 54 199) = 1 := Classical.byContradiction (fun hw => l2779 k hw s1828 s1425)
    have s1275 : (v k 54 198) = 0 := Classical.byContradiction (fun hw => l1275 k s2779 hw)
    have s1595 : (v k 162 594) ≠ 0 := (fun hw => l1595 k hw s1275)
    have s2712 : (v k 162 595) = 0 := Classical.byContradiction (fun hw => l2712 k s1595 hw)
    have s1621 : (v k 162 596) ≠ 0 := (fun hw => l1621 k hw s2712)
    have s1806 : (v k 324 1192) ≠ 2 := (fun hw => l1806 k hw s1786 s1621)
    have s1810 : (v k 324 1192) ≠ 3 := (fun hw => l1810 k hw s1786 s1621)
    have s2780 : (v k 324 1192) = 1 := Classical.byContradiction (fun hw => l2780 k hw s1810 s1806 s2200)
    exact l2715 k s2778 s2780

private theorem l2783 (k : Nat) : ((v k 324 1192) = 3) → ((v k 162 596) ≠ 0) → False := by
    intro a0 a1
    have s1810 : (v k 324 1191) = 0 := Classical.byContradiction (fun hw => l1810 k a0 hw a1)
    have s562 : (v k 324 1191) ≠ 1 := (fun hw => l562 k s1810 hw)
    have s563 : (v k 324 1191) ≠ 2 := (fun hw => l563 k s1810 hw)
    have s1811 : (v k 162 596) = 1 := Classical.byContradiction (fun hw => l1811 k a0 s562 hw)
    have s1812 : (v k 162 596) = 2 := Classical.byContradiction (fun hw => l1812 k a0 s563 hw)
    exact l432 k s1811 s1812

private theorem l2787 (k : Nat) : ((v k 36 129) = 3) → ((v k 12 43) ≠ 0) → False := by
    intro a0 a1
    have s1176 : (v k 36 128) = 0 := Classical.byContradiction (fun hw => l1176 k a0 hw a1)
    have s93 : (v k 36 128) ≠ 1 := (fun hw => l93 k s1176 hw)
    have s94 : (v k 36 128) ≠ 2 := (fun hw => l94 k s1176 hw)
    have s1177 : (v k 12 43) = 1 := Classical.byContradiction (fun hw => l1177 k a0 s93 hw)
    have s1178 : (v k 12 43) = 2 := Classical.byContradiction (fun hw => l1178 k a0 s94 hw)
    exact l12 k s1177 s1178

private theorem l2788 (k : Nat) : ((v k 18 64) ≠ 0) → ((v k 18 65) ≠ 0) → False := by
    intro a0 a1
    have s1109 : (v k 18 65) ≠ 1 := (fun hw => l1109 k hw a0)
    have s1111 : (v k 18 65) ≠ 2 := (fun hw => l1111 k hw a0)
    have s1114 : (v k 18 65) ≠ 3 := (fun hw => l1114 k hw a0)
    exact l29 k a1 s1109 s1111 s1114

private theorem l2789 (k : Nat) : ((v k 12 43) ≠ 0) → ((v k 36 130) = 0) → False := by
    intro a0 a1
    have s1180 : (v k 18 65) ≠ 0 := (fun hw => l1180 k a1 hw)
    have s2788 : (v k 18 64) = 0 := Classical.byContradiction (fun hw => l2788 k hw s1180)
    have s1152 : (v k 36 128) ≠ 0 := (fun hw => l1152 k hw s2788)
    have s1179 : (v k 36 129) ≠ 0 := (fun hw => l1179 k a1 hw)
    have s2787 : (v k 36 129) ≠ 3 := (fun hw => l2787 k hw a0)
    have s1169 : (v k 36 129) ≠ 1 := (fun hw => l1169 k hw s1152 a0)
    have s1172 : (v k 36 129) ≠ 2 := (fun hw => l1172 k hw s1152 a0)
    exact l99 k s1179 s1169 s1172 s2787

private theorem l2790 (k : Nat) : ((v k 18 66) ≠ 0) → ((v k 72 264) = 0) → False := by
    intro a0 a1
    have s2751 : (v k 72 263) ≠ 2 := (fun hw => l2751 k hw)
    have s2750 : (v k 72 263) ≠ 3 := (fun hw => l2750 k hw)
    have s1363 : (v k 72 263) ≠ 0 := (fun hw => l1363 k a1 hw)
    have s232 : (v k 72 263) = 1 := Classical.byContradiction (fun hw => l232 k s1363 hw s2751 s2750)
    have s1355 : (v k 72 262) = 0 := Classical.byContradiction (fun hw => l1355 k s232 hw)
    have s1340 : (v k 36 131) ≠ 0 := (fun hw => l1340 k s1355 hw)
    have s2753 : (v k 36 130) = 0 := Classical.byContradiction (fun hw => l2753 k hw s1340)
    have s2789 : (v k 12 43) = 0 := Classical.byContradiction (fun hw => l2789 k hw s2753)
    have s1093 : (v k 12 44) ≠ 0 := (fun hw => l1093 k hw s2789)
    have s107 : (v k 36 130) ≠ 1 := (fun hw => l107 k s2753 hw)
    have s1201 : (v k 36 131) ≠ 3 := (fun hw => l1201 k hw s107)
    have s1198 : (v k 36 131) ≠ 2 := (fun hw => l1198 k hw s107)
    have s113 : (v k 36 131) = 1 := Classical.byContradiction (fun hw => l113 k s1340 hw s1198 s1201)
    have s1206 : (v k 36 132) ≠ 1 := (fun hw => l1206 k hw s113)
    have s1364 : (v k 36 132) ≠ 0 := (fun hw => l1364 k a1 hw)
    have s1213 : (v k 36 132) ≠ 2 := (fun hw => l1213 k hw s1340 a0 s1093)
    have s1218 : (v k 36 132) ≠ 3 := (fun hw => l1218 k hw s1340 a0 s1093)
    exact l120 k s1364 s1206 s1213 s1218

private theorem l2791 (k : Nat) (h : Excluded k) : ((v k 54 200) ≠ 0) → ((v k 72 264) = 0) → False := by
    intro a0 a1
    have s2740 : (v k 36 133) ≠ 3 := (fun hw => l2740 k hw)
    have s2738 : (v k 36 133) ≠ 2 := (fun hw => l2738 k hw)
    have s2708 : (v k 324 1201) ≠ 3 := (fun hw => l2708 k hw)
    have s2706 : (v k 324 1205) ≠ 3 := (fun hw => l2706 k hw)
    have s2790 : (v k 18 66) = 0 := Classical.byContradiction (fun hw => l2790 k hw a1)
    have s1117 : (v k 18 67) ≠ 0 := (fun hw => l1117 k hw s2790)
    have s1365 : (v k 24 88) ≠ 0 := (fun hw => l1365 k a1 hw)
    have s2726 : (v k 24 89) = 0 := Classical.byContradiction (fun hw => l2726 k s1365 hw)
    have s1232 : (v k 48 178) ≠ 0 := (fun hw => l1232 k hw s2726)
    have s2725 : (v k 48 179) = 0 := Classical.byContradiction (fun hw => l2725 k s1232 hw)
    have s1580 : (v k 144 537) ≠ 0 := (fun hw => l1580 k hw s2725)
    have s1364 : (v k 36 132) ≠ 0 := (fun hw => l1364 k a1 hw)
    have s1223 : (v k 36 133) ≠ 1 := (fun hw => l1223 k hw s1364)
    have s127 : (v k 36 133) = 0 := Classical.byContradiction (fun hw => l127 k hw s1223 s2738 s2740)
    have s1448 : (v k 108 399) ≠ 0 := (fun hw => l1448 k hw s127)
    have s1465 : (v k 108 400) ≠ 1 := (fun hw => l1465 k hw s1448 a0)
    have s1468 : (v k 108 400) ≠ 2 := (fun hw => l1468 k hw s1448 a0)
    have s1472 : (v k 108 400) ≠ 3 := (fun hw => l1472 k hw s1448 a0)
    have s1480 : (v k 108 401) ≠ 2 := (fun hw => l1480 k hw s1465)
    have s1483 : (v k 108 401) ≠ 3 := (fun hw => l1483 k hw s1465)
    have s316 : (v k 108 400) = 0 := Classical.byContradiction (fun hw => l316 k hw s1465 s1468 s1472)
    have s1475 : (v k 108 401) ≠ 0 := (fun hw => l1475 k hw s316)
    have s1843 : (v k 324 1200) ≠ 0 := (fun hw => l1843 k hw s316)
    have s323 : (v k 108 401) = 1 := Classical.byContradiction (fun hw => l323 k s1475 hw s1480 s1483)
    have s1861 : (v k 324 1201) ≠ 1 := (fun hw => l1861 k hw s1843)
    have s1863 : (v k 324 1201) ≠ 2 := (fun hw => l1863 k hw s1843)
    have s1886 : (v k 324 1203) ≠ 1 := (fun hw => l1886 k hw s323)
    have s617 : (v k 324 1201) = 0 := Classical.byContradiction (fun hw => l617 k hw s1861 s1863 s2708)
    have s1869 : (v k 324 1202) ≠ 0 := (fun hw => l1869 k hw s617)
    have s1890 : (v k 324 1203) ≠ 2 := (fun hw => l1890 k hw s1869 s1475)
    have s1894 : (v k 324 1203) ≠ 3 := (fun hw => l1894 k hw s1869 s1475)
    have s631 : (v k 324 1203) = 0 := Classical.byContradiction (fun hw => l631 k hw s1886 s1890 s1894)
    have s1897 : (v k 324 1204) ≠ 0 := (fun hw => l1897 k hw s631)
    have s1913 : (v k 324 1205) ≠ 1 := (fun hw => l1913 k hw s1897)
    have s1915 : (v k 324 1205) ≠ 2 := (fun hw => l1915 k hw s1897)
    have s645 : (v k 324 1205) = 0 := Classical.byContradiction (fun hw => l645 k hw s1913 s1915 s2706)
    have s1921 : (v k 324 1206) ≠ 0 := (fun hw => l1921 k hw s645)
    have s1941 : (v k 324 1207) ≠ 1 := (fun hw => l1941 k hw s1921)
    have s1943 : (v k 324 1207) ≠ 2 := (fun hw => l1943 k hw s1921)
    have s1946 : (v k 324 1207) ≠ 3 := (fun hw => l1946 k hw s1921)
    have s659 : (v k 324 1207) = 0 := Classical.byContradiction (fun hw => l659 k hw s1941 s1943 s1946)
    have s1949 : (v k 324 1208) ≠ 0 := (fun hw => l1949 k hw s659)
    have s2767 : (v k 648 2416) = 0 := Classical.byContradiction (fun hw => l2767 k h s1949 hw)
    have s2365 : (v k 648 2417) ≠ 0 := (fun hw => l2365 k hw s2767)
    have s2765 : (v k 108 403) = 1 := Classical.byContradiction (fun hw => l2765 k h s2365 s1580 hw)
    have s1505 : (v k 108 402) = 0 := Classical.byContradiction (fun hw => l1505 k s2765 hw)
    have s1486 : (v k 54 201) ≠ 0 := (fun hw => l1486 k s1505 hw)
    have s1301 : (v k 54 201) ≠ 1 := (fun hw => l1301 k hw a0 s1117)
    have s1304 : (v k 54 201) ≠ 2 := (fun hw => l1304 k hw a0 s1117)
    have s1308 : (v k 54 201) ≠ 3 := (fun hw => l1308 k hw a0 s1117)
    exact l197 k s1486 s1301 s1304 s1308

private theorem l2792 (k : Nat) (h : Excluded k) : ((v k 72 264) = 0) → False := by
    intro a0
    have s2790 : (v k 18 66) = 0 := Classical.byContradiction (fun hw => l2790 k hw a0)
    have s2791 : (v k 54 200) = 0 := Classical.byContradiction (fun hw => l2791 k h hw a0)
    have s1257 : (v k 54 198) ≠ 0 := (fun hw => l1257 k hw s2790)
    have s1283 : (v k 54 199) ≠ 0 := (fun hw => l1283 k s2791 hw)
    exact l2710 k s1257 s1283

private theorem l2793 (k : Nat) (h : Excluded k) : ((v k 72 265) = 1) → False := by
    intro a0
    have s2792 : (v k 72 264) ≠ 0 := (fun hw => l2792 k h hw)
    exact l1383 k a0 s2792

private theorem l2794 (k : Nat) (h : Excluded k) : ((v k 72 265) ≠ 0) → False := by
    intro a0
    have s2793 : (v k 72 265) ≠ 1 := (fun hw => l2793 k h hw)
    have s2730 : (v k 72 265) ≠ 3 := (fun hw => l2730 k hw)
    have s2729 : (v k 72 265) ≠ 2 := (fun hw => l2729 k hw)
    exact l246 k a0 s2793 s2729 s2730

private theorem l2798 (k : Nat) (h : Excluded k) : ((v k 216 795) = 0) → False := by
    intro a0
    have s2794 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l2794 k h hw)
    exact l1678 k a0 s2794

private theorem l2799 (k : Nat) (h : Excluded k) : ((v k 108 399) ≠ 0) → False := by
    intro a0
    have s2794 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l2794 k h hw)
    exact l2728 k h s2794 a0

private theorem l2800 (k : Nat) (h : Excluded k) : ((v k 432 1590) ≠ 0) → False := by
    intro a0
    have s2794 : (v k 72 265) = 0 := Classical.byContradiction (fun hw => l2794 k h hw)
    have s2798 : (v k 216 795) ≠ 0 := (fun hw => l2798 k h hw)
    exact l2773 k h s2794 a0 s2798

private theorem l2801 (k : Nat) (h : Excluded k) : ((v k 216 796) = 1) → False := by
    intro a0
    have s2798 : (v k 216 795) ≠ 0 := (fun hw => l2798 k h hw)
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    exact l1695 k a0 s2798 s2711

private theorem l2802 (k : Nat) (h : Excluded k) : ((v k 216 796) = 2) → False := by
    intro a0
    have s2798 : (v k 216 795) ≠ 0 := (fun hw => l2798 k h hw)
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    exact l1698 k a0 s2798 s2711

private theorem l2804 (k : Nat) (h : Excluded k) : ((v k 648 2386) = 1) → False := by
    intro a0
    have s2798 : (v k 216 795) ≠ 0 := (fun hw => l2798 k h hw)
    exact l2781 k h s2798 a0

private theorem l2808 (k : Nat) (h : Excluded k) : ((v k 36 133) = 0) → False := by
    intro a0
    have s2799 : (v k 108 399) = 0 := Classical.byContradiction (fun hw => l2799 k h hw)
    exact l1448 k s2799 a0

private theorem l2811 (k : Nat) (h : Excluded k) : ((v k 432 1590) = 1) → False := by
    intro a0
    have s2800 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l2800 k h hw)
    exact l709 k s2800 a0

private theorem l2815 (k : Nat) (h : Excluded k) : ((v k 432 1591) = 0) → False := by
    intro a0
    have s2800 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l2800 k h hw)
    exact l2033 k a0 s2800

private theorem l2816 (k : Nat) (h : Excluded k) : ((v k 1296 4770) = 0) → False := by
    intro a0
    have s2800 : (v k 432 1590) = 0 := Classical.byContradiction (fun hw => l2800 k h hw)
    exact l2395 k a0 s2800

private theorem l2819 (k : Nat) (h : Excluded k) : ((v k 216 796) ≠ 0) → False := by
    intro a0
    have s2801 : (v k 216 796) ≠ 1 := (fun hw => l2801 k h hw)
    have s2798 : (v k 216 795) ≠ 0 := (fun hw => l2798 k h hw)
    exact l2722 k s2798 s2801 a0

private theorem l2820 (k : Nat) (h : Excluded k) : ((v k 648 2387) = 2) → False := by
    intro a0
    have s2804 : (v k 648 2386) ≠ 1 := (fun hw => l2804 k h hw)
    exact l2216 k a0 s2804

private theorem l2822 (k : Nat) (h : Excluded k) : ((v k 36 133) ≠ 1) → False := by
    intro a0
    have s2808 : (v k 36 133) ≠ 0 := (fun hw => l2808 k h hw)
    have s2740 : (v k 36 133) ≠ 3 := (fun hw => l2740 k hw)
    have s2738 : (v k 36 133) ≠ 2 := (fun hw => l2738 k hw)
    exact l127 k s2808 a0 s2738 s2740

private theorem l2830 (k : Nat) (h : Excluded k) : ((v k 432 1591) = 2) → False := by
    intro a0
    have s2811 : (v k 432 1590) ≠ 1 := (fun hw => l2811 k h hw)
    exact l2038 k a0 s2811

private theorem l2832 (k : Nat) (h : Excluded k) : ((v k 432 1591) ≠ 1) → False := by
    intro a0
    have s2815 : (v k 432 1591) ≠ 0 := (fun hw => l2815 k h hw)
    exact l2694 k a0 s2815

private theorem l2833 (k : Nat) (h : Excluded k) : ((v k 1296 4771) = 1) → False := by
    intro a0
    have s2816 : (v k 1296 4770) ≠ 0 := (fun hw => l2816 k h hw)
    exact l2413 k a0 s2816

private theorem l2834 (k : Nat) (h : Excluded k) : ((v k 1296 4771) = 2) → False := by
    intro a0
    have s2816 : (v k 1296 4770) ≠ 0 := (fun hw => l2816 k h hw)
    exact l2415 k a0 s2816

private theorem l2835 (k : Nat) (h : Excluded k) : ((v k 1296 4771) = 3) → False := by
    intro a0
    have s2816 : (v k 1296 4770) ≠ 0 := (fun hw => l2816 k h hw)
    exact l2418 k a0 s2816

private theorem l2837 (k : Nat) (h : Excluded k) : ((v k 432 1592) = 0) → False := by
    intro a0
    have s2819 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l2819 k h hw)
    exact l2044 k a0 s2819

private theorem l2838 (k : Nat) (h : Excluded k) : ((v k 648 2388) = 0) → False := by
    intro a0
    have s2819 : (v k 216 796) = 0 := Classical.byContradiction (fun hw => l2819 k h hw)
    exact l2223 k a0 s2819

private theorem l2840 (k : Nat) (h : Excluded k) : ((v k 36 132) ≠ 0) → False := by
    intro a0
    have s2822 : (v k 36 133) = 1 := Classical.byContradiction (fun hw => l2822 k h hw)
    exact l1223 k s2822 a0

private theorem l2846 (k : Nat) (h : Excluded k) : ((v k 432 1592) = 3) → False := by
    intro a0
    have s2830 : (v k 432 1591) ≠ 2 := (fun hw => l2830 k h hw)
    have s2802 : (v k 216 796) ≠ 2 := (fun hw => l2802 k h hw)
    exact l2056 k a0 s2830 s2802

private theorem l2847 (k : Nat) (h : Excluded k) : ((v k 432 1592) = 1) → False := by
    intro a0
    have s2832 : (v k 432 1591) = 1 := Classical.byContradiction (fun hw => l2832 k h hw)
    exact l2045 k a0 s2832

private theorem l2848 (k : Nat) (h : Excluded k) : ((v k 1296 4773) = 1) → False := by
    intro a0
    have s2832 : (v k 432 1591) = 1 := Classical.byContradiction (fun hw => l2832 k h hw)
    exact l2438 k a0 s2832

private theorem l2849 (k : Nat) (h : Excluded k) : ((v k 1296 4771) ≠ 0) → False := by
    intro a0
    have s2833 : (v k 1296 4771) ≠ 1 := (fun hw => l2833 k h hw)
    have s2834 : (v k 1296 4771) ≠ 2 := (fun hw => l2834 k h hw)
    have s2835 : (v k 1296 4771) ≠ 3 := (fun hw => l2835 k h hw)
    exact l946 k a0 s2833 s2834 s2835

private theorem l2850 (k : Nat) (h : Excluded k) : ((v k 1296 4772) = 2) → False := by
    intro a0
    have s2833 : (v k 1296 4771) ≠ 1 := (fun hw => l2833 k h hw)
    have s2804 : (v k 648 2386) ≠ 1 := (fun hw => l2804 k h hw)
    exact l2429 k a0 s2833 s2804

private theorem l2858 (k : Nat) (h : Excluded k) : ((v k 108 396) = 0) → False := by
    intro a0
    have s2840 : (v k 36 132) = 0 := Classical.byContradiction (fun hw => l2840 k h hw)
    exact l1407 k a0 s2840

private theorem l2863 (k : Nat) (h : Excluded k) : ((v k 432 1592) ≠ 2) → False := by
    intro a0
    have s2847 : (v k 432 1592) ≠ 1 := (fun hw => l2847 k h hw)
    have s2846 : (v k 432 1592) ≠ 3 := (fun hw => l2846 k h hw)
    have s2837 : (v k 432 1592) ≠ 0 := (fun hw => l2837 k h hw)
    exact l722 k s2837 s2847 a0 s2846

private theorem l2864 (k : Nat) (h : Excluded k) : ((v k 1296 4772) = 0) → False := by
    intro a0
    have s2849 : (v k 1296 4771) = 0 := Classical.byContradiction (fun hw => l2849 k h hw)
    exact l2421 k a0 s2849

private theorem l2865 (k : Nat) (h : Excluded k) : ((v k 1296 4773) = 3) → False := by
    intro a0
    have s2850 : (v k 1296 4772) ≠ 2 := (fun hw => l2850 k h hw)
    have s2830 : (v k 432 1591) ≠ 2 := (fun hw => l2830 k h hw)
    exact l2448 k a0 s2850 s2830

private theorem l2872 (k : Nat) (h : Excluded k) : ((v k 108 397) = 1) → False := by
    intro a0
    have s2858 : (v k 108 396) ≠ 0 := (fun hw => l2858 k h hw)
    exact l1425 k a0 s2858

private theorem l2873 (k : Nat) (h : Excluded k) : ((v k 108 397) = 2) → False := by
    intro a0
    have s2858 : (v k 108 396) ≠ 0 := (fun hw => l2858 k h hw)
    exact l1427 k a0 s2858

private theorem l2875 (k : Nat) (h : Excluded k) : ((v k 108 397) ≠ 0) → False := by
    intro a0
    have s2858 : (v k 108 396) ≠ 0 := (fun hw => l2858 k h hw)
    exact l2717 k s2858 a0

private theorem l2879 (k : Nat) (h : Excluded k) : ((v k 1296 4776) = 2) → False := by
    intro a0
    have s2863 : (v k 432 1592) = 2 := Classical.byContradiction (fun hw => l2863 k h hw)
    exact l2482 k a0 s2863

private theorem l2880 (k : Nat) (h : Excluded k) : ((v k 1296 4773) = 2) → False := by
    intro a0
    have s2864 : (v k 1296 4772) ≠ 0 := (fun hw => l2864 k h hw)
    have s2815 : (v k 432 1591) ≠ 0 := (fun hw => l2815 k h hw)
    exact l2442 k a0 s2864 s2815

private theorem l2881 (k : Nat) (h : Excluded k) : ((v k 1296 4773) ≠ 0) → False := by
    intro a0
    have s2865 : (v k 1296 4773) ≠ 3 := (fun hw => l2865 k h hw)
    have s2880 : (v k 1296 4773) ≠ 2 := (fun hw => l2880 k h hw)
    have s2848 : (v k 1296 4773) ≠ 1 := (fun hw => l2848 k h hw)
    exact l960 k a0 s2848 s2880 s2865

private theorem l2893 (k : Nat) (h : Excluded k) : ((v k 324 1191) = 0) → False := by
    intro a0
    have s2875 : (v k 108 397) = 0 := Classical.byContradiction (fun hw => l2875 k h hw)
    exact l1786 k a0 s2875

private theorem l2897 (k : Nat) (h : Excluded k) : ((v k 1296 4774) = 0) → False := by
    intro a0
    have s2881 : (v k 1296 4773) = 0 := Classical.byContradiction (fun hw => l2881 k h hw)
    exact l2449 k a0 s2881

private theorem l2909 (k : Nat) (h : Excluded k) : ((v k 1296 4775) = 1) → False := by
    intro a0
    have s2897 : (v k 1296 4774) ≠ 0 := (fun hw => l2897 k h hw)
    exact l2465 k a0 s2897

private theorem l2910 (k : Nat) (h : Excluded k) : ((v k 1296 4775) = 2) → False := by
    intro a0
    have s2897 : (v k 1296 4774) ≠ 0 := (fun hw => l2897 k h hw)
    exact l2467 k a0 s2897

private theorem l2917 (k : Nat) (h : Excluded k) : ((v k 1296 4775) ≠ 0) → False := by
    intro a0
    have s2909 : (v k 1296 4775) ≠ 1 := (fun hw => l2909 k h hw)
    have s2910 : (v k 1296 4775) ≠ 2 := (fun hw => l2910 k h hw)
    have s2691 : (v k 1296 4775) ≠ 3 := (fun hw => l2691 k hw)
    exact l974 k a0 s2909 s2910 s2691

private theorem l2925 (k : Nat) (h : Excluded k) : ((v k 1296 4776) = 0) → False := by
    intro a0
    have s2917 : (v k 1296 4775) = 0 := Classical.byContradiction (fun hw => l2917 k h hw)
    exact l2473 k a0 s2917

private theorem l2928 (k : Nat) (h : Excluded k) : ((v k 1296 4776) ≠ 1) → False := by
    intro a0
    have s2925 : (v k 1296 4776) ≠ 0 := (fun hw => l2925 k h hw)
    have s2879 : (v k 1296 4776) ≠ 2 := (fun hw => l2879 k h hw)
    have s2659 : (v k 1296 4776) ≠ 3 := (fun hw => l2659 k h hw)
    exact l981 k s2925 a0 s2879 s2659

private theorem l2931 (k : Nat) (h : Excluded k) : ((v k 648 2388) = 1) → False := by
    intro a0
    have s2928 : (v k 1296 4776) = 1 := Classical.byContradiction (fun hw => l2928 k h hw)
    exact l2477 k s2928 a0

private theorem l3005 (k : Nat) (h : Excluded k) : ((v k 54 199) ≠ 0) → False := by
    intro a0
    have s2873 : (v k 108 397) ≠ 2 := (fun hw => l2873 k h hw)
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s2893 : (v k 324 1191) ≠ 0 := (fun hw => l2893 k h hw)
    have s2802 : (v k 216 796) ≠ 2 := (fun hw => l2802 k h hw)
    have s2820 : (v k 648 2387) ≠ 2 := (fun hw => l2820 k h hw)
    have s2838 : (v k 648 2388) ≠ 0 := (fun hw => l2838 k h hw)
    have s2931 : (v k 648 2388) ≠ 1 := (fun hw => l2931 k h hw)
    have s2798 : (v k 216 795) ≠ 0 := (fun hw => l2798 k h hw)
    have s2801 : (v k 216 796) ≠ 1 := (fun hw => l2801 k h hw)
    have s2710 : (v k 54 198) = 0 := Classical.byContradiction (fun hw => l2710 k hw a0)
    have s177 : (v k 54 198) ≠ 1 := (fun hw => l177 k s2710 hw)
    have s1595 : (v k 162 594) ≠ 0 := (fun hw => l1595 k hw s2710)
    have s2716 : (v k 324 1192) ≠ 1 := (fun hw => l2716 k s2710 hw)
    have s1278 : (v k 54 199) ≠ 2 := (fun hw => l1278 k hw s177)
    have s1281 : (v k 54 199) ≠ 3 := (fun hw => l1281 k hw s177)
    have s2712 : (v k 162 595) = 0 := Classical.byContradiction (fun hw => l2712 k s1595 hw)
    have s183 : (v k 54 199) = 1 := Classical.byContradiction (fun hw => l183 k a0 hw s1278 s1281)
    have s1446 : (v k 108 398) ≠ 3 := (fun hw => l1446 k hw s2873 s1278)
    have s1621 : (v k 162 596) ≠ 0 := (fun hw => l1621 k hw s2712)
    have s1436 : (v k 108 398) ≠ 1 := (fun hw => l1436 k hw s183)
    have s302 : (v k 108 398) = 2 := Classical.byContradiction (fun hw => l302 k s2711 s1436 hw s1446)
    have s2783 : (v k 324 1192) ≠ 3 := (fun hw => l2783 k hw s1621)
    have s1806 : (v k 324 1192) ≠ 2 := (fun hw => l1806 k hw s2893 s1621)
    have s1832 : (v k 324 1194) ≠ 2 := (fun hw => l1832 k hw s302)
    have s568 : (v k 324 1192) = 0 := Classical.byContradiction (fun hw => l568 k hw s2716 s1806 s2783)
    have s2780 : (v k 324 1193) = 1 := Classical.byContradiction (fun hw => l2780 k s2716 s2783 s1806 hw)
    have s2238 : (v k 648 2388) ≠ 3 := (fun hw => l2238 k hw s2820 s1832 s2802)
    have s2170 : (v k 648 2384) ≠ 0 := (fun hw => l2170 k hw s568)
    have s1826 : (v k 324 1194) ≠ 1 := (fun hw => l1826 k hw s2780)
    have s834 : (v k 648 2388) = 2 := Classical.byContradiction (fun hw => l834 k s2838 s2931 hw s2238)
    have s2187 : (v k 648 2385) ≠ 1 := (fun hw => l2187 k hw s2170 s2798)
    have s2741 : (v k 648 2385) = 0 := Classical.byContradiction (fun hw => l2741 k s2170 hw s2187 s2798)
    have s2232 : (v k 648 2387) = 1 := Classical.byContradiction (fun hw => l2232 k s834 hw s1826 s2801)
    have s2197 : (v k 648 2386) ≠ 0 := (fun hw => l2197 k hw s2741)
    exact l2213 k s2232 s2197

private theorem l3006 (k : Nat) (h : Excluded k) : ((v k 54 199) = 1) → False := by
    intro a0
    have s3005 : (v k 54 199) = 0 := Classical.byContradiction (fun hw => l3005 k h hw)
    exact l184 k s3005 a0

private theorem l3011 (k : Nat) (h : Excluded k) : ((v k 162 597) = 0) → False := by
    intro a0
    have s3005 : (v k 54 199) = 0 := Classical.byContradiction (fun hw => l3005 k h hw)
    exact l1636 k a0 s3005

private theorem l3014 (k : Nat) (h : Excluded k) : ((v k 108 398) ≠ 1) → False := by
    intro a0
    have s3006 : (v k 54 199) ≠ 1 := (fun hw => l3006 k h hw)
    have s2872 : (v k 108 397) ≠ 1 := (fun hw => l2872 k h hw)
    exact l2779 k s3006 a0 s2872

private theorem l3015 (k : Nat) (h : Excluded k) : ((v k 324 1194) = 1) → False := by
    intro a0
    have s3014 : (v k 108 398) = 1 := Classical.byContradiction (fun hw => l3014 k h hw)
    exact l1828 k a0 s3014

private theorem l3018 (k : Nat) (h : Excluded k) : ((v k 324 1192) = 0) → False := by
    intro a0
    have s2711 : (v k 108 398) ≠ 0 := (fun hw => l2711 k hw)
    have s3011 : (v k 162 597) ≠ 0 := (fun hw => l3011 k h hw)
    have s2798 : (v k 216 795) ≠ 0 := (fun hw => l2798 k h hw)
    have s2802 : (v k 216 796) ≠ 2 := (fun hw => l2802 k h hw)
    have s2820 : (v k 648 2387) ≠ 2 := (fun hw => l2820 k h hw)
    have s2838 : (v k 648 2388) ≠ 0 := (fun hw => l2838 k h hw)
    have s2931 : (v k 648 2388) ≠ 1 := (fun hw => l2931 k h hw)
    have s2801 : (v k 216 796) ≠ 1 := (fun hw => l2801 k h hw)
    have s3015 : (v k 324 1194) ≠ 1 := (fun hw => l3015 k h hw)
    have s1813 : (v k 324 1193) ≠ 0 := (fun hw => l1813 k hw a0)
    have s2170 : (v k 648 2384) ≠ 0 := (fun hw => l2170 k hw a0)
    have s1833 : (v k 324 1194) ≠ 2 := (fun hw => l1833 k hw s1813 s3011 s2711)
    have s2187 : (v k 648 2385) ≠ 1 := (fun hw => l2187 k hw s2170 s2798)
    have s2741 : (v k 648 2385) = 0 := Classical.byContradiction (fun hw => l2741 k s2170 hw s2187 s2798)
    have s2238 : (v k 648 2388) ≠ 3 := (fun hw => l2238 k hw s2820 s1833 s2802)
    have s2197 : (v k 648 2386) ≠ 0 := (fun hw => l2197 k hw s2741)
    have s834 : (v k 648 2388) = 2 := Classical.byContradiction (fun hw => l834 k s2838 s2931 hw s2238)
    have s2213 : (v k 648 2387) ≠ 1 := (fun hw => l2213 k hw s2197)
    exact l2232 k s834 s2213 s3015 s2801

private theorem l3019 (k : Nat) (h : Excluded k) : ((v k 324 1193) = 1) → False := by
    intro a0
    have s3018 : (v k 324 1192) ≠ 0 := (fun hw => l3018 k h hw)
    exact l1815 k a0 s3018

private theorem l3020 (k : Nat) (h : Excluded k) : ((v k 324 1193) = 2) → False := by
    intro a0
    have s3018 : (v k 324 1192) ≠ 0 := (fun hw => l3018 k h hw)
    exact l1817 k a0 s3018

private theorem l3021 (k : Nat) (h : Excluded k) : ((v k 324 1193) = 3) → False := by
    intro a0
    have s3018 : (v k 324 1192) ≠ 0 := (fun hw => l3018 k h hw)
    exact l1820 k a0 s3018

private theorem l3022 (k : Nat) (h : Excluded k) : ((v k 324 1193) ≠ 0) → False := by
    intro a0
    have s3019 : (v k 324 1193) ≠ 1 := (fun hw => l3019 k h hw)
    have s3021 : (v k 324 1193) ≠ 3 := (fun hw => l3021 k h hw)
    have s3020 : (v k 324 1193) ≠ 2 := (fun hw => l3020 k h hw)
    exact l575 k a0 s3019 s3020 s3021

private theorem l3024 (k : Nat) (h : Excluded k) : ((v k 648 2386) = 0) → False := by
    intro a0
    have s3022 : (v k 324 1193) = 0 := Classical.byContradiction (fun hw => l3022 k h hw)
    exact l2198 k a0 s3022

private theorem l3025 (k : Nat) (h : Excluded k) : ((v k 648 2387) = 1) → False := by
    intro a0
    have s3024 : (v k 648 2386) ≠ 0 := (fun hw => l3024 k h hw)
    exact l2213 k a0 s3024

private theorem l3028 (k : Nat) (h : Excluded k) : ((v k 648 2388) = 2) → False := by
    intro a0
    have s3025 : (v k 648 2387) ≠ 1 := (fun hw => l3025 k h hw)
    have s3015 : (v k 324 1194) ≠ 1 := (fun hw => l3015 k h hw)
    have s2801 : (v k 216 796) ≠ 1 := (fun hw => l2801 k h hw)
    exact l2232 k a0 s3025 s3015 s2801

private theorem l3029 (k : Nat) (h : Excluded k) : ((v k 648 2388) = 3) → False := by
    intro a0
    have s3025 : (v k 648 2387) ≠ 1 := (fun hw => l3025 k h hw)
    have s3015 : (v k 324 1194) ≠ 1 := (fun hw => l3015 k h hw)
    have s2801 : (v k 216 796) ≠ 1 := (fun hw => l2801 k h hw)
    exact l2237 k a0 s3025 s3015 s2801

private theorem l3031 (k : Nat) (h : Excluded k) : False := by
    have s3029 : (v k 648 2388) ≠ 3 := (fun hw => l3029 k h hw)
    have s3028 : (v k 648 2388) ≠ 2 := (fun hw => l3028 k h hw)
    have s2931 : (v k 648 2388) ≠ 1 := (fun hw => l2931 k h hw)
    have s2838 : (v k 648 2388) ≠ 0 := (fun hw => l2838 k h hw)
    exact l834 k s2838 s2931 s3028 s3029

end W07

/-- A certified window for indices in [4620,4776), modulo translation by 1296. -/

theorem window07 (k n : Nat) (lo : 1296*k+4620 ≤ n) (hi : n < 1296*k+4776) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W07.l3031 k
  exact ⟨avoid 4776 (by omega) (by omega),
    avoid 4794 (by omega) (by omega),
    avoid 4830 (by omega) (by omega),
    avoid 4836 (by omega) (by omega)⟩

end IMark

end NHLocal
