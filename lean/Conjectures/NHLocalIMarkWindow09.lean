import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow09

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow09.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W09

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4956 ≠ 3 ∧ v k 1296 5010 ≠ 3 ∧ v k 1296 5052 ≠ 3 ∧ v k 1296 5064 ≠ 3

private theorem l23 (k : Nat) : ((v k 36 136) = 0) → ((v k 36 136) = 1) → False := distinct01 (v k 36 136)

private theorem l24 (k : Nat) : ((v k 36 136) = 0) → ((v k 36 136) = 2) → False := distinct02 (v k 36 136)

private theorem l29 (k : Nat) : ((v k 36 137) ≠ 0) → ((v k 36 137) ≠ 1) → ((v k 36 137) ≠ 2) → ((v k 36 137) ≠ 3) → False := allVals (v k 36 137)

private theorem l33 (k : Nat) : ((v k 36 137) = 1) → ((v k 36 137) = 2) → False := distinct12 (v k 36 137)

private theorem l71 (k : Nat) : ((v k 48 187) ≠ 0) → ((v k 48 187) ≠ 1) → ((v k 48 187) ≠ 2) → ((v k 48 187) ≠ 3) → False := allVals (v k 48 187)

private theorem l106 (k : Nat) : ((v k 54 209) ≠ 0) → ((v k 54 209) ≠ 1) → ((v k 54 209) ≠ 2) → ((v k 54 209) ≠ 3) → False := allVals (v k 54 209)

private theorem l120 (k : Nat) : ((v k 54 211) ≠ 0) → ((v k 54 211) ≠ 1) → ((v k 54 211) ≠ 2) → ((v k 54 211) ≠ 3) → False := allVals (v k 54 211)

private theorem l135 (k : Nat) : ((v k 72 274) = 0) → ((v k 72 274) = 1) → False := distinct01 (v k 72 274)

private theorem l141 (k : Nat) : ((v k 72 275) ≠ 0) → ((v k 72 275) ≠ 1) → ((v k 72 275) ≠ 2) → ((v k 72 275) ≠ 3) → False := allVals (v k 72 275)

private theorem l149 (k : Nat) : ((v k 72 276) = 0) → ((v k 72 276) = 1) → False := distinct01 (v k 72 276)

private theorem l150 (k : Nat) : ((v k 72 276) = 0) → ((v k 72 276) = 2) → False := distinct02 (v k 72 276)

private theorem l155 (k : Nat) : ((v k 72 277) ≠ 0) → ((v k 72 277) ≠ 1) → ((v k 72 277) ≠ 2) → ((v k 72 277) ≠ 3) → False := allVals (v k 72 277)

private theorem l169 (k : Nat) : ((v k 72 279) ≠ 0) → ((v k 72 279) ≠ 1) → ((v k 72 279) ≠ 2) → ((v k 72 279) ≠ 3) → False := allVals (v k 72 279)

private theorem l177 (k : Nat) : ((v k 72 280) = 0) → ((v k 72 280) = 1) → False := distinct01 (v k 72 280)

private theorem l178 (k : Nat) : ((v k 72 280) = 0) → ((v k 72 280) = 2) → False := distinct02 (v k 72 280)

private theorem l183 (k : Nat) : ((v k 72 281) ≠ 0) → ((v k 72 281) ≠ 1) → ((v k 72 281) ≠ 2) → ((v k 72 281) ≠ 3) → False := allVals (v k 72 281)

private theorem l218 (k : Nat) : ((v k 108 409) ≠ 0) → ((v k 108 409) ≠ 1) → ((v k 108 409) ≠ 2) → ((v k 108 409) ≠ 3) → False := allVals (v k 108 409)

private theorem l226 (k : Nat) : ((v k 108 410) = 0) → ((v k 108 410) = 1) → False := distinct01 (v k 108 410)

private theorem l227 (k : Nat) : ((v k 108 410) = 0) → ((v k 108 410) = 2) → False := distinct02 (v k 108 410)

private theorem l232 (k : Nat) : ((v k 108 411) ≠ 0) → ((v k 108 411) ≠ 1) → ((v k 108 411) ≠ 2) → ((v k 108 411) ≠ 3) → False := allVals (v k 108 411)

private theorem l246 (k : Nat) : ((v k 108 413) ≠ 0) → ((v k 108 413) ≠ 1) → ((v k 108 413) ≠ 2) → ((v k 108 413) ≠ 3) → False := allVals (v k 108 413)

private theorem l275 (k : Nat) : ((v k 108 418) = 0) → ((v k 108 418) = 1) → False := distinct01 (v k 108 418)

private theorem l281 (k : Nat) : ((v k 108 419) ≠ 0) → ((v k 108 419) ≠ 1) → ((v k 108 419) ≠ 2) → ((v k 108 419) ≠ 3) → False := allVals (v k 108 419)

private theorem l289 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 420) = 1) → False := distinct01 (v k 108 420)

private theorem l290 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 420) = 2) → False := distinct02 (v k 108 420)

private theorem l295 (k : Nat) : ((v k 108 421) ≠ 0) → ((v k 108 421) ≠ 1) → ((v k 108 421) ≠ 2) → ((v k 108 421) ≠ 3) → False := allVals (v k 108 421)

private theorem l302 (k : Nat) : ((v k 108 422) ≠ 0) → ((v k 108 422) ≠ 1) → ((v k 108 422) ≠ 2) → ((v k 108 422) ≠ 3) → False := allVals (v k 108 422)

private theorem l332 (k : Nat) : ((v k 144 561) = 0) → ((v k 144 561) = 2) → False := distinct02 (v k 144 561)

private theorem l345 (k : Nat) : ((v k 162 618) = 0) → ((v k 162 618) = 1) → False := distinct01 (v k 162 618)

private theorem l351 (k : Nat) : ((v k 162 619) ≠ 0) → ((v k 162 619) ≠ 1) → ((v k 162 619) ≠ 2) → ((v k 162 619) ≠ 3) → False := allVals (v k 162 619)

private theorem l366 (k : Nat) : ((v k 162 630) = 0) → ((v k 162 630) = 1) → False := distinct01 (v k 162 630)

private theorem l367 (k : Nat) : ((v k 162 630) = 0) → ((v k 162 630) = 2) → False := distinct02 (v k 162 630)

private theorem l372 (k : Nat) : ((v k 162 631) ≠ 0) → ((v k 162 631) ≠ 1) → ((v k 162 631) ≠ 2) → ((v k 162 631) ≠ 3) → False := allVals (v k 162 631)

private theorem l402 (k : Nat) : ((v k 216 822) = 0) → ((v k 216 822) = 2) → False := distinct02 (v k 216 822)

private theorem l407 (k : Nat) : ((v k 216 823) ≠ 0) → ((v k 216 823) ≠ 1) → ((v k 216 823) ≠ 2) → ((v k 216 823) ≠ 3) → False := allVals (v k 216 823)

private theorem l421 (k : Nat) : ((v k 216 825) ≠ 0) → ((v k 216 825) ≠ 1) → ((v k 216 825) ≠ 2) → ((v k 216 825) ≠ 3) → False := allVals (v k 216 825)

private theorem l428 (k : Nat) : ((v k 216 826) ≠ 0) → ((v k 216 826) ≠ 1) → ((v k 216 826) ≠ 2) → ((v k 216 826) ≠ 3) → False := allVals (v k 216 826)

private theorem l449 (k : Nat) : ((v k 216 832) ≠ 0) → ((v k 216 832) ≠ 1) → ((v k 216 832) ≠ 2) → ((v k 216 832) ≠ 3) → False := allVals (v k 216 832)

private theorem l463 (k : Nat) : ((v k 216 834) ≠ 0) → ((v k 216 834) ≠ 1) → ((v k 216 834) ≠ 2) → ((v k 216 834) ≠ 3) → False := allVals (v k 216 834)

private theorem l464 (k : Nat) : ((v k 216 834) = 0) → ((v k 216 834) = 1) → False := distinct01 (v k 216 834)

private theorem l470 (k : Nat) : ((v k 216 835) ≠ 0) → ((v k 216 835) ≠ 1) → ((v k 216 835) ≠ 2) → ((v k 216 835) ≠ 3) → False := allVals (v k 216 835)

private theorem l491 (k : Nat) : ((v k 216 839) ≠ 0) → ((v k 216 839) ≠ 1) → ((v k 216 839) ≠ 2) → ((v k 216 839) ≠ 3) → False := allVals (v k 216 839)

private theorem l499 (k : Nat) : ((v k 216 840) = 0) → ((v k 216 840) = 1) → False := distinct01 (v k 216 840)

private theorem l500 (k : Nat) : ((v k 216 840) = 0) → ((v k 216 840) = 2) → False := distinct02 (v k 216 840)

private theorem l505 (k : Nat) : ((v k 216 841) ≠ 0) → ((v k 216 841) ≠ 1) → ((v k 216 841) ≠ 2) → ((v k 216 841) ≠ 3) → False := allVals (v k 216 841)

private theorem l512 (k : Nat) : ((v k 216 842) ≠ 0) → ((v k 216 842) ≠ 1) → ((v k 216 842) ≠ 2) → ((v k 216 842) ≠ 3) → False := allVals (v k 216 842)

private theorem l519 (k : Nat) : ((v k 216 843) ≠ 0) → ((v k 216 843) ≠ 1) → ((v k 216 843) ≠ 2) → ((v k 216 843) ≠ 3) → False := allVals (v k 216 843)

private theorem l526 (k : Nat) : ((v k 216 844) ≠ 0) → ((v k 216 844) ≠ 1) → ((v k 216 844) ≠ 2) → ((v k 216 844) ≠ 3) → False := allVals (v k 216 844)

private theorem l541 (k : Nat) : ((v k 324 1236) = 0) → ((v k 324 1236) = 1) → False := distinct01 (v k 324 1236)

private theorem l547 (k : Nat) : ((v k 324 1237) ≠ 0) → ((v k 324 1237) ≠ 1) → ((v k 324 1237) ≠ 2) → ((v k 324 1237) ≠ 3) → False := allVals (v k 324 1237)

private theorem l575 (k : Nat) : ((v k 324 1251) ≠ 0) → ((v k 324 1251) ≠ 1) → ((v k 324 1251) ≠ 2) → ((v k 324 1251) ≠ 3) → False := allVals (v k 324 1251)

private theorem l603 (k : Nat) : ((v k 324 1261) ≠ 0) → ((v k 324 1261) ≠ 1) → ((v k 324 1261) ≠ 2) → ((v k 324 1261) ≠ 3) → False := allVals (v k 324 1261)

private theorem l610 (k : Nat) : ((v k 324 1262) ≠ 0) → ((v k 324 1262) ≠ 1) → ((v k 324 1262) ≠ 2) → ((v k 324 1262) ≠ 3) → False := allVals (v k 324 1262)

private theorem l617 (k : Nat) : ((v k 324 1263) ≠ 0) → ((v k 324 1263) ≠ 1) → ((v k 324 1263) ≠ 2) → ((v k 324 1263) ≠ 3) → False := allVals (v k 324 1263)

private theorem l624 (k : Nat) : ((v k 324 1264) ≠ 0) → ((v k 324 1264) ≠ 1) → ((v k 324 1264) ≠ 2) → ((v k 324 1264) ≠ 3) → False := allVals (v k 324 1264)

private theorem l625 (k : Nat) : ((v k 324 1264) = 0) → ((v k 324 1264) = 1) → False := distinct01 (v k 324 1264)

private theorem l631 (k : Nat) : ((v k 324 1265) ≠ 0) → ((v k 324 1265) ≠ 1) → ((v k 324 1265) ≠ 2) → ((v k 324 1265) ≠ 3) → False := allVals (v k 324 1265)

private theorem l659 (k : Nat) : ((v k 432 1651) ≠ 0) → ((v k 432 1651) ≠ 1) → ((v k 432 1651) ≠ 2) → ((v k 432 1651) ≠ 3) → False := allVals (v k 432 1651)

private theorem l666 (k : Nat) : ((v k 432 1652) ≠ 0) → ((v k 432 1652) ≠ 1) → ((v k 432 1652) ≠ 2) → ((v k 432 1652) ≠ 3) → False := allVals (v k 432 1652)

private theorem l681 (k : Nat) : ((v k 432 1668) = 0) → ((v k 432 1668) = 1) → False := distinct01 (v k 432 1668)

private theorem l682 (k : Nat) : ((v k 432 1668) = 0) → ((v k 432 1668) = 2) → False := distinct02 (v k 432 1668)

private theorem l687 (k : Nat) : ((v k 432 1669) ≠ 0) → ((v k 432 1669) ≠ 1) → ((v k 432 1669) ≠ 2) → ((v k 432 1669) ≠ 3) → False := allVals (v k 432 1669)

private theorem l694 (k : Nat) : ((v k 432 1670) ≠ 0) → ((v k 432 1670) ≠ 1) → ((v k 432 1670) ≠ 2) → ((v k 432 1670) ≠ 3) → False := allVals (v k 432 1670)

private theorem l715 (k : Nat) : ((v k 432 1679) ≠ 0) → ((v k 432 1679) ≠ 1) → ((v k 432 1679) ≠ 2) → ((v k 432 1679) ≠ 3) → False := allVals (v k 432 1679)

private theorem l736 (k : Nat) : ((v k 432 1682) ≠ 0) → ((v k 432 1682) ≠ 1) → ((v k 432 1682) ≠ 2) → ((v k 432 1682) ≠ 3) → False := allVals (v k 432 1682)

private theorem l743 (k : Nat) : ((v k 432 1683) ≠ 0) → ((v k 432 1683) ≠ 1) → ((v k 432 1683) ≠ 2) → ((v k 432 1683) ≠ 3) → False := allVals (v k 432 1683)

private theorem l745 (k : Nat) : ((v k 432 1683) = 0) → ((v k 432 1683) = 2) → False := distinct02 (v k 432 1683)

private theorem l750 (k : Nat) : ((v k 432 1684) ≠ 0) → ((v k 432 1684) ≠ 1) → ((v k 432 1684) ≠ 2) → ((v k 432 1684) ≠ 3) → False := allVals (v k 432 1684)

private theorem l757 (k : Nat) : ((v k 432 1685) ≠ 0) → ((v k 432 1685) ≠ 1) → ((v k 432 1685) ≠ 2) → ((v k 432 1685) ≠ 3) → False := allVals (v k 432 1685)

private theorem l764 (k : Nat) : ((v k 432 1686) ≠ 0) → ((v k 432 1686) ≠ 1) → ((v k 432 1686) ≠ 2) → ((v k 432 1686) ≠ 3) → False := allVals (v k 432 1686)

private theorem l765 (k : Nat) : ((v k 432 1686) = 0) → ((v k 432 1686) = 1) → False := distinct01 (v k 432 1686)

private theorem l771 (k : Nat) : ((v k 432 1687) ≠ 0) → ((v k 432 1687) ≠ 1) → ((v k 432 1687) ≠ 2) → ((v k 432 1687) ≠ 3) → False := allVals (v k 432 1687)

private theorem l778 (k : Nat) : ((v k 432 1688) ≠ 0) → ((v k 432 1688) ≠ 1) → ((v k 432 1688) ≠ 2) → ((v k 432 1688) ≠ 3) → False := allVals (v k 432 1688)

private theorem l799 (k : Nat) : ((v k 648 2476) ≠ 0) → ((v k 648 2476) ≠ 1) → ((v k 648 2476) ≠ 2) → ((v k 648 2476) ≠ 3) → False := allVals (v k 648 2476)

private theorem l806 (k : Nat) : ((v k 648 2477) ≠ 0) → ((v k 648 2477) ≠ 1) → ((v k 648 2477) ≠ 2) → ((v k 648 2477) ≠ 3) → False := allVals (v k 648 2477)

private theorem l813 (k : Nat) : ((v k 648 2478) ≠ 0) → ((v k 648 2478) ≠ 1) → ((v k 648 2478) ≠ 2) → ((v k 648 2478) ≠ 3) → False := allVals (v k 648 2478)

private theorem l829 (k : Nat) : ((v k 648 2500) = 0) → ((v k 648 2500) = 2) → False := distinct02 (v k 648 2500)

private theorem l834 (k : Nat) : ((v k 648 2501) ≠ 0) → ((v k 648 2501) ≠ 1) → ((v k 648 2501) ≠ 2) → ((v k 648 2501) ≠ 3) → False := allVals (v k 648 2501)

private theorem l843 (k : Nat) : ((v k 648 2502) = 0) → ((v k 648 2502) = 2) → False := distinct02 (v k 648 2502)

private theorem l848 (k : Nat) : ((v k 648 2503) ≠ 0) → ((v k 648 2503) ≠ 1) → ((v k 648 2503) ≠ 2) → ((v k 648 2503) ≠ 3) → False := allVals (v k 648 2503)

private theorem l862 (k : Nat) : ((v k 648 2505) ≠ 0) → ((v k 648 2505) ≠ 1) → ((v k 648 2505) ≠ 2) → ((v k 648 2505) ≠ 3) → False := allVals (v k 648 2505)

private theorem l883 (k : Nat) : ((v k 648 2524) ≠ 0) → ((v k 648 2524) ≠ 1) → ((v k 648 2524) ≠ 2) → ((v k 648 2524) ≠ 3) → False := allVals (v k 648 2524)

private theorem l897 (k : Nat) : ((v k 648 2526) ≠ 0) → ((v k 648 2526) ≠ 1) → ((v k 648 2526) ≠ 2) → ((v k 648 2526) ≠ 3) → False := allVals (v k 648 2526)

private theorem l904 (k : Nat) : ((v k 648 2527) ≠ 0) → ((v k 648 2527) ≠ 1) → ((v k 648 2527) ≠ 2) → ((v k 648 2527) ≠ 3) → False := allVals (v k 648 2527)

private theorem l905 (k : Nat) : ((v k 648 2527) = 0) → ((v k 648 2527) = 1) → False := distinct01 (v k 648 2527)

private theorem l911 (k : Nat) : ((v k 648 2528) ≠ 0) → ((v k 648 2528) ≠ 1) → ((v k 648 2528) ≠ 2) → ((v k 648 2528) ≠ 3) → False := allVals (v k 648 2528)

private theorem l918 (k : Nat) : ((v k 648 2529) ≠ 0) → ((v k 648 2529) ≠ 1) → ((v k 648 2529) ≠ 2) → ((v k 648 2529) ≠ 3) → False := allVals (v k 648 2529)

private theorem l939 (k : Nat) : ((v k 648 2532) ≠ 0) → ((v k 648 2532) ≠ 1) → ((v k 648 2532) ≠ 2) → ((v k 648 2532) ≠ 3) → False := allVals (v k 648 2532)

private theorem l960 (k : Nat) : ((v k 1296 4954) ≠ 0) → ((v k 1296 4954) ≠ 1) → ((v k 1296 4954) ≠ 2) → ((v k 1296 4954) ≠ 3) → False := allVals (v k 1296 4954)

private theorem l962 (k : Nat) : ((v k 1296 4954) = 0) → ((v k 1296 4954) = 2) → False := distinct02 (v k 1296 4954)

private theorem l967 (k : Nat) : ((v k 1296 4955) ≠ 0) → ((v k 1296 4955) ≠ 1) → ((v k 1296 4955) ≠ 2) → ((v k 1296 4955) ≠ 3) → False := allVals (v k 1296 4955)

private theorem l974 (k : Nat) : ((v k 1296 4956) ≠ 0) → ((v k 1296 4956) ≠ 1) → ((v k 1296 4956) ≠ 2) → ((v k 1296 4956) ≠ 3) → False := allVals (v k 1296 4956)

private theorem l995 (k : Nat) : ((v k 1296 5008) ≠ 0) → ((v k 1296 5008) ≠ 1) → ((v k 1296 5008) ≠ 2) → ((v k 1296 5008) ≠ 3) → False := allVals (v k 1296 5008)

private theorem l997 (k : Nat) : ((v k 1296 5008) = 0) → ((v k 1296 5008) = 2) → False := distinct02 (v k 1296 5008)

private theorem l1002 (k : Nat) : ((v k 1296 5009) ≠ 0) → ((v k 1296 5009) ≠ 1) → ((v k 1296 5009) ≠ 2) → ((v k 1296 5009) ≠ 3) → False := allVals (v k 1296 5009)

private theorem l1009 (k : Nat) : ((v k 1296 5010) ≠ 0) → ((v k 1296 5010) ≠ 1) → ((v k 1296 5010) ≠ 2) → ((v k 1296 5010) ≠ 3) → False := allVals (v k 1296 5010)

private theorem l1030 (k : Nat) : ((v k 1296 5050) ≠ 0) → ((v k 1296 5050) ≠ 1) → ((v k 1296 5050) ≠ 2) → ((v k 1296 5050) ≠ 3) → False := allVals (v k 1296 5050)

private theorem l1032 (k : Nat) : ((v k 1296 5050) = 0) → ((v k 1296 5050) = 2) → False := distinct02 (v k 1296 5050)

private theorem l1037 (k : Nat) : ((v k 1296 5051) ≠ 0) → ((v k 1296 5051) ≠ 1) → ((v k 1296 5051) ≠ 2) → ((v k 1296 5051) ≠ 3) → False := allVals (v k 1296 5051)

private theorem l1044 (k : Nat) : ((v k 1296 5052) ≠ 0) → ((v k 1296 5052) ≠ 1) → ((v k 1296 5052) ≠ 2) → ((v k 1296 5052) ≠ 3) → False := allVals (v k 1296 5052)

private theorem l1051 (k : Nat) : ((v k 1296 5053) ≠ 0) → ((v k 1296 5053) ≠ 1) → ((v k 1296 5053) ≠ 2) → ((v k 1296 5053) ≠ 3) → False := allVals (v k 1296 5053)

private theorem l1058 (k : Nat) : ((v k 1296 5054) ≠ 0) → ((v k 1296 5054) ≠ 1) → ((v k 1296 5054) ≠ 2) → ((v k 1296 5054) ≠ 3) → False := allVals (v k 1296 5054)

private theorem l1065 (k : Nat) : ((v k 1296 5055) ≠ 0) → ((v k 1296 5055) ≠ 1) → ((v k 1296 5055) ≠ 2) → ((v k 1296 5055) ≠ 3) → False := allVals (v k 1296 5055)

private theorem l1074 (k : Nat) : ((v k 1296 5056) = 0) → ((v k 1296 5056) = 2) → False := distinct02 (v k 1296 5056)

private theorem l1079 (k : Nat) : ((v k 1296 5057) ≠ 0) → ((v k 1296 5057) ≠ 1) → ((v k 1296 5057) ≠ 2) → ((v k 1296 5057) ≠ 3) → False := allVals (v k 1296 5057)

private theorem l1093 (k : Nat) : ((v k 1296 5059) ≠ 0) → ((v k 1296 5059) ≠ 1) → ((v k 1296 5059) ≠ 2) → ((v k 1296 5059) ≠ 3) → False := allVals (v k 1296 5059)

private theorem l1100 (k : Nat) : ((v k 1296 5060) ≠ 0) → ((v k 1296 5060) ≠ 1) → ((v k 1296 5060) ≠ 2) → ((v k 1296 5060) ≠ 3) → False := allVals (v k 1296 5060)

private theorem l1101 (k : Nat) : ((v k 1296 5060) = 0) → ((v k 1296 5060) = 1) → False := distinct01 (v k 1296 5060)

private theorem l1107 (k : Nat) : ((v k 1296 5061) ≠ 0) → ((v k 1296 5061) ≠ 1) → ((v k 1296 5061) ≠ 2) → ((v k 1296 5061) ≠ 3) → False := allVals (v k 1296 5061)

private theorem l1116 (k : Nat) : ((v k 1296 5062) = 0) → ((v k 1296 5062) = 2) → False := distinct02 (v k 1296 5062)

private theorem l1121 (k : Nat) : ((v k 1296 5063) ≠ 0) → ((v k 1296 5063) ≠ 1) → ((v k 1296 5063) ≠ 2) → ((v k 1296 5063) ≠ 3) → False := allVals (v k 1296 5063)

private theorem l1128 (k : Nat) : ((v k 1296 5064) ≠ 0) → ((v k 1296 5064) ≠ 1) → ((v k 1296 5064) ≠ 2) → ((v k 1296 5064) ≠ 3) → False := allVals (v k 1296 5064)

private theorem l1137 (k : Nat) : ((v k 36 137) = 1) → ((v k 36 136) ≠ 0) → False := money10 (v k 36 136) (eqAt k 6 136)

private theorem l1139 (k : Nat) : ((v k 36 137) = 2) → ((v k 36 136) ≠ 0) → False := money20 (v k 36 136) (eqAt k 6 136)

private theorem l1140 (k : Nat) : ((v k 36 137) = 2) → ((v k 36 136) ≠ 1) → False := money21 (v k 36 136) (eqAt k 6 136)

private theorem l1142 (k : Nat) : ((v k 36 137) = 3) → ((v k 36 136) ≠ 0) → False := money30 (v k 36 136) (eqAt k 6 136)

private theorem l1144 (k : Nat) : ((v k 36 137) = 3) → ((v k 36 136) ≠ 2) → False := money32 (v k 36 136) (eqAt k 6 136)

private theorem l1146 (k : Nat) : ((v k 48 186) = 0) → ((v k 24 93) = 0) → False := m23x01 (v k 48 185) (v k 24 93) (v k 16 62) (eqAt k 8 185)

private theorem l1165 (k : Nat) : ((v k 48 187) = 1) → ((v k 48 186) ≠ 0) → False := money10 (v k 48 186) (eqAt k 8 186)

private theorem l1167 (k : Nat) : ((v k 48 187) = 2) → ((v k 48 186) ≠ 0) → False := money20 (v k 48 186) (eqAt k 8 186)

private theorem l1170 (k : Nat) : ((v k 48 187) = 3) → ((v k 48 186) ≠ 0) → False := money30 (v k 48 186) (eqAt k 8 186)

private theorem l1175 (k : Nat) : ((v k 54 209) = 1) → ((v k 54 208) ≠ 0) → False := money10 (v k 54 208) (eqAt k 9 208)

private theorem l1177 (k : Nat) : ((v k 54 209) = 2) → ((v k 54 208) ≠ 0) → False := money20 (v k 54 208) (eqAt k 9 208)

private theorem l1180 (k : Nat) : ((v k 54 209) = 3) → ((v k 54 208) ≠ 0) → False := money30 (v k 54 208) (eqAt k 9 208)

private theorem l1185 (k : Nat) : ((v k 54 211) = 1) → ((v k 54 210) ≠ 0) → False := money10 (v k 54 210) (eqAt k 9 210)

private theorem l1187 (k : Nat) : ((v k 54 211) = 2) → ((v k 54 210) ≠ 0) → False := money20 (v k 54 210) (eqAt k 9 210)

private theorem l1190 (k : Nat) : ((v k 54 211) = 3) → ((v k 54 210) ≠ 0) → False := money30 (v k 54 210) (eqAt k 9 210)

private theorem l1194 (k : Nat) : ((v k 72 274) = 0) → ((v k 36 137) = 0) → False := m2x01 (v k 72 273) (v k 36 137) (eqAt k 12 273)

private theorem l1209 (k : Nat) : ((v k 72 275) = 1) → ((v k 72 274) ≠ 0) → False := money10 (v k 72 274) (eqAt k 12 274)

private theorem l1211 (k : Nat) : ((v k 72 275) = 2) → ((v k 72 274) ≠ 0) → False := money20 (v k 72 274) (eqAt k 12 274)

private theorem l1212 (k : Nat) : ((v k 72 275) = 2) → ((v k 72 274) ≠ 1) → False := money21 (v k 72 274) (eqAt k 12 274)

private theorem l1214 (k : Nat) : ((v k 72 275) = 3) → ((v k 72 274) ≠ 0) → False := money30 (v k 72 274) (eqAt k 12 274)

private theorem l1215 (k : Nat) : ((v k 72 275) = 3) → ((v k 72 274) ≠ 1) → False := money31 (v k 72 274) (eqAt k 12 274)

private theorem l1217 (k : Nat) : ((v k 72 276) = 0) → ((v k 72 275) = 0) → False := m23x00 (v k 72 275) (v k 36 138) (v k 24 92) (eqAt k 12 275)

private theorem l1237 (k : Nat) : ((v k 72 277) = 1) → ((v k 72 276) ≠ 0) → False := money10 (v k 72 276) (eqAt k 12 276)

private theorem l1239 (k : Nat) : ((v k 72 277) = 2) → ((v k 72 276) ≠ 0) → False := money20 (v k 72 276) (eqAt k 12 276)

private theorem l1240 (k : Nat) : ((v k 72 277) = 2) → ((v k 72 276) ≠ 1) → False := money21 (v k 72 276) (eqAt k 12 276)

private theorem l1242 (k : Nat) : ((v k 72 277) = 3) → ((v k 72 276) ≠ 0) → False := money30 (v k 72 276) (eqAt k 12 276)

private theorem l1244 (k : Nat) : ((v k 72 277) = 3) → ((v k 72 276) ≠ 2) → False := money32 (v k 72 276) (eqAt k 12 276)

private theorem l1245 (k : Nat) : ((v k 72 278) = 0) → ((v k 72 277) = 0) → False := m2x00 (v k 72 277) (v k 36 139) (eqAt k 12 277)

private theorem l1263 (k : Nat) : ((v k 72 279) = 1) → ((v k 72 278) ≠ 0) → ((v k 24 93) ≠ 0) → False := m3y10 (v k 72 278) (v k 24 93) (eqAt k 12 278)

private theorem l1266 (k : Nat) : ((v k 72 279) = 2) → ((v k 72 278) ≠ 0) → ((v k 24 93) ≠ 0) → False := m3y20 (v k 72 278) (v k 24 93) (eqAt k 12 278)

private theorem l1270 (k : Nat) : ((v k 72 279) = 3) → ((v k 72 278) ≠ 0) → ((v k 24 93) ≠ 0) → False := m3y30 (v k 72 278) (v k 24 93) (eqAt k 12 278)

private theorem l1273 (k : Nat) : ((v k 72 280) = 0) → ((v k 72 279) = 0) → False := m2x00 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l1289 (k : Nat) : ((v k 72 281) = 1) → ((v k 72 280) ≠ 0) → False := money10 (v k 72 280) (eqAt k 12 280)

private theorem l1291 (k : Nat) : ((v k 72 281) = 2) → ((v k 72 280) ≠ 0) → False := money20 (v k 72 280) (eqAt k 12 280)

private theorem l1292 (k : Nat) : ((v k 72 281) = 2) → ((v k 72 280) ≠ 1) → False := money21 (v k 72 280) (eqAt k 12 280)

private theorem l1294 (k : Nat) : ((v k 72 281) = 3) → ((v k 72 280) ≠ 0) → False := money30 (v k 72 280) (eqAt k 12 280)

private theorem l1296 (k : Nat) : ((v k 72 281) = 3) → ((v k 72 280) ≠ 2) → False := money32 (v k 72 280) (eqAt k 12 280)

private theorem l1299 (k : Nat) : ((v k 108 408) = 0) → ((v k 36 136) = 0) → False := m23x02 (v k 108 407) (v k 54 204) (v k 36 136) (eqAt k 18 407)

private theorem l1317 (k : Nat) : ((v k 108 409) = 1) → ((v k 108 408) ≠ 0) → False := money10 (v k 108 408) (eqAt k 18 408)

private theorem l1319 (k : Nat) : ((v k 108 409) = 2) → ((v k 108 408) ≠ 0) → False := money20 (v k 108 408) (eqAt k 18 408)

private theorem l1322 (k : Nat) : ((v k 108 409) = 3) → ((v k 108 408) ≠ 0) → False := money30 (v k 108 408) (eqAt k 18 408)

private theorem l1325 (k : Nat) : ((v k 108 410) = 0) → ((v k 108 409) = 0) → False := m2x00 (v k 108 409) (v k 54 205) (eqAt k 18 409)

private theorem l1342 (k : Nat) : ((v k 108 411) = 1) → ((v k 36 137) = 1) → False := m3x11 (v k 108 410) (v k 36 137) (eqAt k 18 410)

private theorem l1346 (k : Nat) : ((v k 108 411) = 2) → ((v k 108 410) ≠ 0) → ((v k 36 137) ≠ 0) → False := m3y20 (v k 108 410) (v k 36 137) (eqAt k 18 410)

private theorem l1350 (k : Nat) : ((v k 108 411) = 3) → ((v k 108 410) ≠ 0) → ((v k 36 137) ≠ 0) → False := m3y30 (v k 108 410) (v k 36 137) (eqAt k 18 410)

private theorem l1351 (k : Nat) : ((v k 108 411) = 3) → ((v k 108 410) ≠ 1) → ((v k 36 137) ≠ 1) → False := m3y31 (v k 108 410) (v k 36 137) (eqAt k 18 410)

private theorem l1352 (k : Nat) : ((v k 108 411) = 3) → ((v k 108 410) ≠ 2) → ((v k 36 137) ≠ 2) → False := m3y32 (v k 108 410) (v k 36 137) (eqAt k 18 410)

private theorem l1353 (k : Nat) : ((v k 108 412) = 0) → ((v k 108 411) = 0) → False := m2x00 (v k 108 411) (v k 54 206) (eqAt k 18 411)

private theorem l1369 (k : Nat) : ((v k 108 413) = 1) → ((v k 108 412) ≠ 0) → False := money10 (v k 108 412) (eqAt k 18 412)

private theorem l1371 (k : Nat) : ((v k 108 413) = 2) → ((v k 108 412) ≠ 0) → False := money20 (v k 108 412) (eqAt k 18 412)

private theorem l1374 (k : Nat) : ((v k 108 413) = 3) → ((v k 108 412) ≠ 0) → False := money30 (v k 108 412) (eqAt k 18 412)

private theorem l1378 (k : Nat) : ((v k 108 416) = 0) → ((v k 54 208) = 0) → False := m2x01 (v k 108 415) (v k 54 208) (eqAt k 18 415)

private theorem l1391 (k : Nat) : ((v k 108 418) = 0) → ((v k 108 417) = 0) → False := m2x00 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l1392 (k : Nat) : ((v k 108 418) = 0) → ((v k 54 209) = 0) → False := m2x01 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l1407 (k : Nat) : ((v k 108 419) = 1) → ((v k 108 418) ≠ 0) → False := money10 (v k 108 418) (eqAt k 18 418)

private theorem l1409 (k : Nat) : ((v k 108 419) = 2) → ((v k 108 418) ≠ 0) → False := money20 (v k 108 418) (eqAt k 18 418)

private theorem l1410 (k : Nat) : ((v k 108 419) = 2) → ((v k 108 418) ≠ 1) → False := money21 (v k 108 418) (eqAt k 18 418)

private theorem l1412 (k : Nat) : ((v k 108 419) = 3) → ((v k 108 418) ≠ 0) → False := money30 (v k 108 418) (eqAt k 18 418)

private theorem l1413 (k : Nat) : ((v k 108 419) = 3) → ((v k 108 418) ≠ 1) → False := money31 (v k 108 418) (eqAt k 18 418)

private theorem l1415 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 419) = 0) → False := m23x00 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l1416 (k : Nat) : ((v k 108 420) = 0) → ((v k 54 210) = 0) → False := m23x01 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l1435 (k : Nat) : ((v k 108 421) = 1) → ((v k 108 420) ≠ 0) → False := money10 (v k 108 420) (eqAt k 18 420)

private theorem l1437 (k : Nat) : ((v k 108 421) = 2) → ((v k 108 420) ≠ 0) → False := money20 (v k 108 420) (eqAt k 18 420)

private theorem l1438 (k : Nat) : ((v k 108 421) = 2) → ((v k 108 420) ≠ 1) → False := money21 (v k 108 420) (eqAt k 18 420)

private theorem l1440 (k : Nat) : ((v k 108 421) = 3) → ((v k 108 420) ≠ 0) → False := money30 (v k 108 420) (eqAt k 18 420)

private theorem l1442 (k : Nat) : ((v k 108 421) = 3) → ((v k 108 420) ≠ 2) → False := money32 (v k 108 420) (eqAt k 18 420)

private theorem l1443 (k : Nat) : ((v k 108 422) = 0) → ((v k 108 421) = 0) → False := m2x00 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l1444 (k : Nat) : ((v k 108 422) = 0) → ((v k 54 211) = 0) → False := m2x01 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l1451 (k : Nat) : ((v k 108 422) = 2) → ((v k 108 421) ≠ 1) → ((v k 54 211) ≠ 1) → False := m2y21 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l1455 (k : Nat) : ((v k 108 422) = 3) → ((v k 108 421) ≠ 1) → ((v k 54 211) ≠ 1) → False := m2y31 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l1458 (k : Nat) : ((v k 144 561) = 0) → ((v k 48 187) = 0) → False := m3x01 (v k 144 560) (v k 48 187) (eqAt k 24 560)

private theorem l1471 (k : Nat) : ((v k 144 562) = 0) → ((v k 144 561) = 0) → False := m2x00 (v k 144 561) (v k 72 281) (eqAt k 24 561)

private theorem l1472 (k : Nat) : ((v k 144 562) = 0) → ((v k 72 281) = 0) → False := m2x01 (v k 144 561) (v k 72 281) (eqAt k 24 561)

private theorem l1487 (k : Nat) : ((v k 162 619) = 1) → ((v k 162 618) ≠ 0) → False := money10 (v k 162 618) (eqAt k 27 618)

private theorem l1489 (k : Nat) : ((v k 162 619) = 2) → ((v k 162 618) ≠ 0) → False := money20 (v k 162 618) (eqAt k 27 618)

private theorem l1490 (k : Nat) : ((v k 162 619) = 2) → ((v k 162 618) ≠ 1) → False := money21 (v k 162 618) (eqAt k 27 618)

private theorem l1492 (k : Nat) : ((v k 162 619) = 3) → ((v k 162 618) ≠ 0) → False := money30 (v k 162 618) (eqAt k 27 618)

private theorem l1497 (k : Nat) : ((v k 162 630) = 0) → ((v k 54 210) = 0) → False := m23x02 (v k 162 629) (v k 81 315) (v k 54 210) (eqAt k 27 629)

private theorem l1515 (k : Nat) : ((v k 162 631) = 1) → ((v k 162 630) ≠ 0) → False := money10 (v k 162 630) (eqAt k 27 630)

private theorem l1517 (k : Nat) : ((v k 162 631) = 2) → ((v k 162 630) ≠ 0) → False := money20 (v k 162 630) (eqAt k 27 630)

private theorem l1518 (k : Nat) : ((v k 162 631) = 2) → ((v k 162 630) ≠ 1) → False := money21 (v k 162 630) (eqAt k 27 630)

private theorem l1520 (k : Nat) : ((v k 162 631) = 3) → ((v k 162 630) ≠ 0) → False := money30 (v k 162 630) (eqAt k 27 630)

private theorem l1522 (k : Nat) : ((v k 162 631) = 3) → ((v k 162 630) ≠ 2) → False := money32 (v k 162 630) (eqAt k 27 630)

private theorem l1523 (k : Nat) : ((v k 162 632) = 0) → ((v k 162 631) = 0) → False := m2x00 (v k 162 631) (v k 81 316) (eqAt k 27 631)

private theorem l1539 (k : Nat) : ((v k 216 822) = 0) → ((v k 72 274) = 0) → False := m23x02 (v k 216 821) (v k 108 411) (v k 72 274) (eqAt k 36 821)

private theorem l1557 (k : Nat) : ((v k 216 823) = 1) → ((v k 216 822) ≠ 0) → False := money10 (v k 216 822) (eqAt k 36 822)

private theorem l1559 (k : Nat) : ((v k 216 823) = 2) → ((v k 216 822) ≠ 0) → False := money20 (v k 216 822) (eqAt k 36 822)

private theorem l1562 (k : Nat) : ((v k 216 823) = 3) → ((v k 216 822) ≠ 0) → False := money30 (v k 216 822) (eqAt k 36 822)

private theorem l1564 (k : Nat) : ((v k 216 823) = 3) → ((v k 216 822) ≠ 2) → False := money32 (v k 216 822) (eqAt k 36 822)

private theorem l1565 (k : Nat) : ((v k 216 824) = 0) → ((v k 216 823) = 0) → False := m2x00 (v k 216 823) (v k 108 412) (eqAt k 36 823)

private theorem l1582 (k : Nat) : ((v k 216 825) = 1) → ((v k 72 275) = 1) → False := m3x11 (v k 216 824) (v k 72 275) (eqAt k 36 824)

private theorem l1586 (k : Nat) : ((v k 216 825) = 2) → ((v k 216 824) ≠ 0) → ((v k 72 275) ≠ 0) → False := m3y20 (v k 216 824) (v k 72 275) (eqAt k 36 824)

private theorem l1590 (k : Nat) : ((v k 216 825) = 3) → ((v k 216 824) ≠ 0) → ((v k 72 275) ≠ 0) → False := m3y30 (v k 216 824) (v k 72 275) (eqAt k 36 824)

private theorem l1593 (k : Nat) : ((v k 216 826) = 0) → ((v k 216 825) = 0) → False := m2x00 (v k 216 825) (v k 108 413) (eqAt k 36 825)

private theorem l1601 (k : Nat) : ((v k 216 826) = 2) → ((v k 216 825) ≠ 1) → ((v k 108 413) ≠ 1) → False := m2y21 (v k 216 825) (v k 108 413) (eqAt k 36 825)

private theorem l1605 (k : Nat) : ((v k 216 826) = 3) → ((v k 216 825) ≠ 1) → ((v k 108 413) ≠ 1) → False := m2y31 (v k 216 825) (v k 108 413) (eqAt k 36 825)

private theorem l1608 (k : Nat) : ((v k 216 831) = 0) → ((v k 72 277) = 0) → False := m3x01 (v k 216 830) (v k 72 277) (eqAt k 36 830)

private theorem l1625 (k : Nat) : ((v k 216 832) = 1) → ((v k 216 831) ≠ 0) → ((v k 108 416) ≠ 0) → False := m2y10 (v k 216 831) (v k 108 416) (eqAt k 36 831)

private theorem l1628 (k : Nat) : ((v k 216 832) = 2) → ((v k 216 831) ≠ 0) → ((v k 108 416) ≠ 0) → False := m2y20 (v k 216 831) (v k 108 416) (eqAt k 36 831)

private theorem l1632 (k : Nat) : ((v k 216 832) = 3) → ((v k 216 831) ≠ 0) → ((v k 108 416) ≠ 0) → False := m2y30 (v k 216 831) (v k 108 416) (eqAt k 36 831)

private theorem l1635 (k : Nat) : ((v k 216 833) = 0) → ((v k 216 832) = 0) → False := monex00 (v k 216 832) (eqAt k 36 832)

private theorem l1651 (k : Nat) : ((v k 216 834) = 1) → ((v k 216 833) ≠ 0) → ((v k 108 417) ≠ 0) → ((v k 72 278) ≠ 0) → False := m23y10 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l1655 (k : Nat) : ((v k 216 834) = 2) → ((v k 216 833) ≠ 0) → ((v k 108 417) ≠ 0) → ((v k 72 278) ≠ 0) → False := m23y20 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l1660 (k : Nat) : ((v k 216 834) = 3) → ((v k 216 833) ≠ 0) → ((v k 108 417) ≠ 0) → ((v k 72 278) ≠ 0) → False := m23y30 (v k 216 833) (v k 108 417) (v k 72 278) (eqAt k 36 833)

private theorem l1663 (k : Nat) : ((v k 216 835) = 0) → ((v k 216 834) = 0) → False := monex00 (v k 216 834) (eqAt k 36 834)

private theorem l1668 (k : Nat) : ((v k 216 835) = 2) → ((v k 216 834) ≠ 1) → False := money21 (v k 216 834) (eqAt k 36 834)

private theorem l1671 (k : Nat) : ((v k 216 835) = 3) → ((v k 216 834) ≠ 1) → False := money31 (v k 216 834) (eqAt k 36 834)

private theorem l1674 (k : Nat) : ((v k 216 838) = 0) → ((v k 108 419) = 0) → False := m2x01 (v k 216 837) (v k 108 419) (eqAt k 36 837)

private theorem l1689 (k : Nat) : ((v k 216 839) = 1) → ((v k 216 838) ≠ 0) → False := money10 (v k 216 838) (eqAt k 36 838)

private theorem l1691 (k : Nat) : ((v k 216 839) = 2) → ((v k 216 838) ≠ 0) → False := money20 (v k 216 838) (eqAt k 36 838)

private theorem l1694 (k : Nat) : ((v k 216 839) = 3) → ((v k 216 838) ≠ 0) → False := money30 (v k 216 838) (eqAt k 36 838)

private theorem l1697 (k : Nat) : ((v k 216 840) = 0) → ((v k 216 839) = 0) → False := m23x00 (v k 216 839) (v k 108 420) (v k 72 280) (eqAt k 36 839)

private theorem l1717 (k : Nat) : ((v k 216 841) = 1) → ((v k 216 840) ≠ 0) → False := money10 (v k 216 840) (eqAt k 36 840)

private theorem l1719 (k : Nat) : ((v k 216 841) = 2) → ((v k 216 840) ≠ 0) → False := money20 (v k 216 840) (eqAt k 36 840)

private theorem l1720 (k : Nat) : ((v k 216 841) = 2) → ((v k 216 840) ≠ 1) → False := money21 (v k 216 840) (eqAt k 36 840)

private theorem l1722 (k : Nat) : ((v k 216 841) = 3) → ((v k 216 840) ≠ 0) → False := money30 (v k 216 840) (eqAt k 36 840)

private theorem l1724 (k : Nat) : ((v k 216 841) = 3) → ((v k 216 840) ≠ 2) → False := money32 (v k 216 840) (eqAt k 36 840)

private theorem l1726 (k : Nat) : ((v k 216 842) = 0) → ((v k 108 421) = 0) → False := m2x01 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l1733 (k : Nat) : ((v k 216 842) = 2) → ((v k 216 841) ≠ 1) → ((v k 108 421) ≠ 1) → False := m2y21 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l1738 (k : Nat) : ((v k 216 842) = 3) → ((v k 216 841) ≠ 2) → ((v k 108 421) ≠ 2) → False := m2y32 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l1740 (k : Nat) : ((v k 216 843) = 0) → ((v k 72 281) = 0) → False := m3x01 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l1741 (k : Nat) : ((v k 216 843) = 1) → ((v k 216 842) = 1) → False := m3x10 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l1746 (k : Nat) : ((v k 216 843) = 2) → ((v k 216 842) ≠ 0) → ((v k 72 281) ≠ 0) → False := m3y20 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l1750 (k : Nat) : ((v k 216 843) = 3) → ((v k 216 842) ≠ 0) → ((v k 72 281) ≠ 0) → False := m3y30 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l1757 (k : Nat) : ((v k 216 844) = 1) → ((v k 216 843) ≠ 0) → ((v k 108 422) ≠ 0) → False := m2y10 (v k 216 843) (v k 108 422) (eqAt k 36 843)

private theorem l1760 (k : Nat) : ((v k 216 844) = 2) → ((v k 216 843) ≠ 0) → ((v k 108 422) ≠ 0) → False := m2y20 (v k 216 843) (v k 108 422) (eqAt k 36 843)

private theorem l1764 (k : Nat) : ((v k 216 844) = 3) → ((v k 216 843) ≠ 0) → ((v k 108 422) ≠ 0) → False := m2y30 (v k 216 843) (v k 108 422) (eqAt k 36 843)

private theorem l1768 (k : Nat) : ((v k 324 1236) = 0) → ((v k 162 618) = 0) → False := m23x01 (v k 324 1235) (v k 162 618) (v k 108 412) (eqAt k 54 1235)

private theorem l1787 (k : Nat) : ((v k 324 1237) = 1) → ((v k 324 1236) ≠ 0) → False := money10 (v k 324 1236) (eqAt k 54 1236)

private theorem l1789 (k : Nat) : ((v k 324 1237) = 2) → ((v k 324 1236) ≠ 0) → False := money20 (v k 324 1236) (eqAt k 54 1236)

private theorem l1790 (k : Nat) : ((v k 324 1237) = 2) → ((v k 324 1236) ≠ 1) → False := money21 (v k 324 1236) (eqAt k 54 1236)

private theorem l1792 (k : Nat) : ((v k 324 1237) = 3) → ((v k 324 1236) ≠ 0) → False := money30 (v k 324 1236) (eqAt k 54 1236)

private theorem l1795 (k : Nat) : ((v k 324 1238) = 0) → ((v k 324 1237) = 0) → False := m2x00 (v k 324 1237) (v k 162 619) (eqAt k 54 1237)

private theorem l1796 (k : Nat) : ((v k 324 1238) = 0) → ((v k 162 619) = 0) → False := m2x01 (v k 324 1237) (v k 162 619) (eqAt k 54 1237)

private theorem l1810 (k : Nat) : ((v k 324 1239) = 0) → ((v k 108 413) = 0) → False := m3x01 (v k 324 1238) (v k 108 413) (eqAt k 54 1238)

private theorem l1827 (k : Nat) : ((v k 324 1251) = 1) → ((v k 324 1250) ≠ 0) → ((v k 108 417) ≠ 0) → False := m3y10 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l1830 (k : Nat) : ((v k 324 1251) = 2) → ((v k 324 1250) ≠ 0) → ((v k 108 417) ≠ 0) → False := m3y20 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l1834 (k : Nat) : ((v k 324 1251) = 3) → ((v k 324 1250) ≠ 0) → ((v k 108 417) ≠ 0) → False := m3y30 (v k 324 1250) (v k 108 417) (eqAt k 54 1250)

private theorem l1838 (k : Nat) : ((v k 324 1260) = 0) → ((v k 162 630) = 0) → False := m23x01 (v k 324 1259) (v k 162 630) (v k 108 420) (eqAt k 54 1259)

private theorem l1857 (k : Nat) : ((v k 324 1261) = 1) → ((v k 324 1260) ≠ 0) → False := money10 (v k 324 1260) (eqAt k 54 1260)

private theorem l1859 (k : Nat) : ((v k 324 1261) = 2) → ((v k 324 1260) ≠ 0) → False := money20 (v k 324 1260) (eqAt k 54 1260)

private theorem l1862 (k : Nat) : ((v k 324 1261) = 3) → ((v k 324 1260) ≠ 0) → False := money30 (v k 324 1260) (eqAt k 54 1260)

private theorem l1865 (k : Nat) : ((v k 324 1262) = 0) → ((v k 324 1261) = 0) → False := m2x00 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l1866 (k : Nat) : ((v k 324 1262) = 0) → ((v k 162 631) = 0) → False := m2x01 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l1868 (k : Nat) : ((v k 324 1262) = 1) → ((v k 162 631) = 1) → False := m2x11 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l1878 (k : Nat) : ((v k 324 1262) = 3) → ((v k 324 1261) ≠ 2) → ((v k 162 631) ≠ 2) → False := m2y32 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l1880 (k : Nat) : ((v k 324 1263) = 0) → ((v k 108 421) = 0) → False := m3x01 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l1887 (k : Nat) : ((v k 324 1263) = 2) → ((v k 324 1262) ≠ 1) → ((v k 108 421) ≠ 1) → False := m3y21 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l1891 (k : Nat) : ((v k 324 1263) = 3) → ((v k 324 1262) ≠ 1) → ((v k 108 421) ≠ 1) → False := m3y31 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l1895 (k : Nat) : ((v k 324 1264) = 1) → ((v k 324 1263) = 1) → False := m2x10 (v k 324 1263) (v k 162 632) (eqAt k 54 1263)

private theorem l1897 (k : Nat) : ((v k 324 1264) = 1) → ((v k 324 1263) ≠ 0) → ((v k 162 632) ≠ 0) → False := m2y10 (v k 324 1263) (v k 162 632) (eqAt k 54 1263)

private theorem l1900 (k : Nat) : ((v k 324 1264) = 2) → ((v k 324 1263) ≠ 0) → ((v k 162 632) ≠ 0) → False := m2y20 (v k 324 1263) (v k 162 632) (eqAt k 54 1263)

private theorem l1904 (k : Nat) : ((v k 324 1264) = 3) → ((v k 324 1263) ≠ 0) → ((v k 162 632) ≠ 0) → False := m2y30 (v k 324 1263) (v k 162 632) (eqAt k 54 1263)

private theorem l1907 (k : Nat) : ((v k 324 1265) = 0) → ((v k 324 1264) = 0) → False := monex00 (v k 324 1264) (eqAt k 54 1264)

private theorem l1909 (k : Nat) : ((v k 324 1265) = 1) → ((v k 324 1264) ≠ 0) → False := money10 (v k 324 1264) (eqAt k 54 1264)

private theorem l1911 (k : Nat) : ((v k 324 1265) = 2) → ((v k 324 1264) ≠ 0) → False := money20 (v k 324 1264) (eqAt k 54 1264)

private theorem l1912 (k : Nat) : ((v k 324 1265) = 2) → ((v k 324 1264) ≠ 1) → False := money21 (v k 324 1264) (eqAt k 54 1264)

private theorem l1915 (k : Nat) : ((v k 324 1265) = 3) → ((v k 324 1264) ≠ 1) → False := money31 (v k 324 1264) (eqAt k 54 1264)

private theorem l1920 (k : Nat) : ((v k 324 1266) = 1) → ((v k 324 1265) = 1) → False := m23x10 (v k 324 1265) (v k 162 633) (v k 108 422) (eqAt k 54 1265)

private theorem l1922 (k : Nat) : ((v k 324 1266) = 1) → ((v k 108 422) = 1) → False := m23x12 (v k 324 1265) (v k 162 633) (v k 108 422) (eqAt k 54 1265)

private theorem l1936 (k : Nat) : ((v k 432 1650) = 0) → ((v k 216 825) = 0) → False := m23x01 (v k 432 1649) (v k 216 825) (v k 144 550) (eqAt k 72 1649)

private theorem l1955 (k : Nat) : ((v k 432 1651) = 1) → ((v k 432 1650) ≠ 0) → False := money10 (v k 432 1650) (eqAt k 72 1650)

private theorem l1957 (k : Nat) : ((v k 432 1651) = 2) → ((v k 432 1650) ≠ 0) → False := money20 (v k 432 1650) (eqAt k 72 1650)

private theorem l1960 (k : Nat) : ((v k 432 1651) = 3) → ((v k 432 1650) ≠ 0) → False := money30 (v k 432 1650) (eqAt k 72 1650)

private theorem l1963 (k : Nat) : ((v k 432 1652) = 0) → ((v k 432 1651) = 0) → False := m2x00 (v k 432 1651) (v k 216 826) (eqAt k 72 1651)

private theorem l1966 (k : Nat) : ((v k 432 1652) = 1) → ((v k 216 826) = 1) → False := m2x11 (v k 432 1651) (v k 216 826) (eqAt k 72 1651)

private theorem l1976 (k : Nat) : ((v k 432 1652) = 3) → ((v k 432 1651) ≠ 2) → ((v k 216 826) ≠ 2) → False := m2y32 (v k 432 1651) (v k 216 826) (eqAt k 72 1651)

private theorem l1978 (k : Nat) : ((v k 432 1668) = 0) → ((v k 216 834) = 0) → False := m23x01 (v k 432 1667) (v k 216 834) (v k 144 556) (eqAt k 72 1667)

private theorem l1997 (k : Nat) : ((v k 432 1669) = 1) → ((v k 432 1668) ≠ 0) → False := money10 (v k 432 1668) (eqAt k 72 1668)

private theorem l1999 (k : Nat) : ((v k 432 1669) = 2) → ((v k 432 1668) ≠ 0) → False := money20 (v k 432 1668) (eqAt k 72 1668)

private theorem l2000 (k : Nat) : ((v k 432 1669) = 2) → ((v k 432 1668) ≠ 1) → False := money21 (v k 432 1668) (eqAt k 72 1668)

private theorem l2002 (k : Nat) : ((v k 432 1669) = 3) → ((v k 432 1668) ≠ 0) → False := money30 (v k 432 1668) (eqAt k 72 1668)

private theorem l2004 (k : Nat) : ((v k 432 1669) = 3) → ((v k 432 1668) ≠ 2) → False := money32 (v k 432 1668) (eqAt k 72 1668)

private theorem l2005 (k : Nat) : ((v k 432 1670) = 0) → ((v k 432 1669) = 0) → False := m2x00 (v k 432 1669) (v k 216 835) (eqAt k 72 1669)

private theorem l2008 (k : Nat) : ((v k 432 1670) = 1) → ((v k 216 835) = 1) → False := m2x11 (v k 432 1669) (v k 216 835) (eqAt k 72 1669)

private theorem l2018 (k : Nat) : ((v k 432 1670) = 3) → ((v k 432 1669) ≠ 2) → ((v k 216 835) ≠ 2) → False := m2y32 (v k 432 1669) (v k 216 835) (eqAt k 72 1669)

private theorem l2020 (k : Nat) : ((v k 432 1678) = 0) → ((v k 216 839) = 0) → False := m2x01 (v k 432 1677) (v k 216 839) (eqAt k 72 1677)

private theorem l2035 (k : Nat) : ((v k 432 1679) = 1) → ((v k 432 1678) ≠ 0) → False := money10 (v k 432 1678) (eqAt k 72 1678)

private theorem l2037 (k : Nat) : ((v k 432 1679) = 2) → ((v k 432 1678) ≠ 0) → False := money20 (v k 432 1678) (eqAt k 72 1678)

private theorem l2040 (k : Nat) : ((v k 432 1679) = 3) → ((v k 432 1678) ≠ 0) → False := money30 (v k 432 1678) (eqAt k 72 1678)

private theorem l2043 (k : Nat) : ((v k 432 1680) = 0) → ((v k 432 1679) = 0) → False := m23x00 (v k 432 1679) (v k 216 840) (v k 144 560) (eqAt k 72 1679)

private theorem l2063 (k : Nat) : ((v k 432 1681) = 1) → ((v k 432 1680) ≠ 0) → False := money10 (v k 432 1680) (eqAt k 72 1680)

private theorem l2072 (k : Nat) : ((v k 432 1682) = 0) → ((v k 216 841) = 0) → False := m2x01 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l2079 (k : Nat) : ((v k 432 1682) = 2) → ((v k 432 1681) ≠ 1) → ((v k 216 841) ≠ 1) → False := m2y21 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l2083 (k : Nat) : ((v k 432 1682) = 3) → ((v k 432 1681) ≠ 1) → ((v k 216 841) ≠ 1) → False := m2y31 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l2087 (k : Nat) : ((v k 432 1683) = 1) → ((v k 432 1682) = 1) → False := m3x10 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l2092 (k : Nat) : ((v k 432 1683) = 2) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y20 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l2096 (k : Nat) : ((v k 432 1683) = 3) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y30 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l2098 (k : Nat) : ((v k 432 1683) = 3) → ((v k 432 1682) ≠ 2) → ((v k 144 561) ≠ 2) → False := m3y32 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l2099 (k : Nat) : ((v k 432 1684) = 0) → ((v k 432 1683) = 0) → False := m2x00 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l2102 (k : Nat) : ((v k 432 1684) = 1) → ((v k 216 842) = 1) → False := m2x11 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l2106 (k : Nat) : ((v k 432 1684) = 2) → ((v k 432 1683) ≠ 0) → ((v k 216 842) ≠ 0) → False := m2y20 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l2110 (k : Nat) : ((v k 432 1684) = 3) → ((v k 432 1683) ≠ 0) → ((v k 216 842) ≠ 0) → False := m2y30 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l2112 (k : Nat) : ((v k 432 1684) = 3) → ((v k 432 1683) ≠ 2) → ((v k 216 842) ≠ 2) → False := m2y32 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l2113 (k : Nat) : ((v k 432 1685) = 0) → ((v k 432 1684) = 0) → False := monex00 (v k 432 1684) (eqAt k 72 1684)

private theorem l2118 (k : Nat) : ((v k 432 1685) = 2) → ((v k 432 1684) ≠ 1) → False := money21 (v k 432 1684) (eqAt k 72 1684)

private theorem l2121 (k : Nat) : ((v k 432 1685) = 3) → ((v k 432 1684) ≠ 1) → False := money31 (v k 432 1684) (eqAt k 72 1684)

private theorem l2126 (k : Nat) : ((v k 432 1686) = 1) → ((v k 432 1685) = 1) → False := m23x10 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l2129 (k : Nat) : ((v k 432 1686) = 1) → ((v k 432 1685) ≠ 0) → ((v k 216 843) ≠ 0) → ((v k 144 562) ≠ 0) → False := m23y10 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l2133 (k : Nat) : ((v k 432 1686) = 2) → ((v k 432 1685) ≠ 0) → ((v k 216 843) ≠ 0) → ((v k 144 562) ≠ 0) → False := m23y20 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l2138 (k : Nat) : ((v k 432 1686) = 3) → ((v k 432 1685) ≠ 0) → ((v k 216 843) ≠ 0) → ((v k 144 562) ≠ 0) → False := m23y30 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l2141 (k : Nat) : ((v k 432 1687) = 0) → ((v k 432 1686) = 0) → False := monex00 (v k 432 1686) (eqAt k 72 1686)

private theorem l2145 (k : Nat) : ((v k 432 1687) = 2) → ((v k 432 1686) ≠ 0) → False := money20 (v k 432 1686) (eqAt k 72 1686)

private theorem l2146 (k : Nat) : ((v k 432 1687) = 2) → ((v k 432 1686) ≠ 1) → False := money21 (v k 432 1686) (eqAt k 72 1686)

private theorem l2148 (k : Nat) : ((v k 432 1687) = 3) → ((v k 432 1686) ≠ 0) → False := money30 (v k 432 1686) (eqAt k 72 1686)

private theorem l2149 (k : Nat) : ((v k 432 1687) = 3) → ((v k 432 1686) ≠ 1) → False := money31 (v k 432 1686) (eqAt k 72 1686)

private theorem l2152 (k : Nat) : ((v k 432 1688) = 0) → ((v k 216 844) = 0) → False := m2x01 (v k 432 1687) (v k 216 844) (eqAt k 72 1687)

private theorem l2153 (k : Nat) : ((v k 432 1688) = 1) → ((v k 432 1687) = 1) → False := m2x10 (v k 432 1687) (v k 216 844) (eqAt k 72 1687)

private theorem l2164 (k : Nat) : ((v k 432 1688) = 3) → ((v k 432 1687) ≠ 2) → ((v k 216 844) ≠ 2) → False := m2y32 (v k 432 1687) (v k 216 844) (eqAt k 72 1687)

private theorem l2166 (k : Nat) : ((v k 648 2475) = 0) → ((v k 216 825) = 0) → False := m3x01 (v k 648 2474) (v k 216 825) (eqAt k 108 2474)

private theorem l2183 (k : Nat) : ((v k 648 2476) = 1) → ((v k 648 2475) ≠ 0) → ((v k 324 1238) ≠ 0) → False := m2y10 (v k 648 2475) (v k 324 1238) (eqAt k 108 2475)

private theorem l2186 (k : Nat) : ((v k 648 2476) = 2) → ((v k 648 2475) ≠ 0) → ((v k 324 1238) ≠ 0) → False := m2y20 (v k 648 2475) (v k 324 1238) (eqAt k 108 2475)

private theorem l2190 (k : Nat) : ((v k 648 2476) = 3) → ((v k 648 2475) ≠ 0) → ((v k 324 1238) ≠ 0) → False := m2y30 (v k 648 2475) (v k 324 1238) (eqAt k 108 2475)

private theorem l2193 (k : Nat) : ((v k 648 2477) = 0) → ((v k 648 2476) = 0) → False := monex00 (v k 648 2476) (eqAt k 108 2476)

private theorem l2198 (k : Nat) : ((v k 648 2477) = 2) → ((v k 648 2476) ≠ 1) → False := money21 (v k 648 2476) (eqAt k 108 2476)

private theorem l2201 (k : Nat) : ((v k 648 2477) = 3) → ((v k 648 2476) ≠ 1) → False := money31 (v k 648 2476) (eqAt k 108 2476)

private theorem l2206 (k : Nat) : ((v k 648 2478) = 1) → ((v k 648 2477) = 1) → False := m23x10 (v k 648 2477) (v k 324 1239) (v k 216 826) (eqAt k 108 2477)

private theorem l2213 (k : Nat) : ((v k 648 2478) = 2) → ((v k 648 2477) ≠ 0) → ((v k 324 1239) ≠ 0) → ((v k 216 826) ≠ 0) → False := m23y20 (v k 648 2477) (v k 324 1239) (v k 216 826) (eqAt k 108 2477)

private theorem l2218 (k : Nat) : ((v k 648 2478) = 3) → ((v k 648 2477) ≠ 0) → ((v k 324 1239) ≠ 0) → ((v k 216 826) ≠ 0) → False := m23y30 (v k 648 2477) (v k 324 1239) (v k 216 826) (eqAt k 108 2477)

private theorem l2222 (k : Nat) : ((v k 648 2500) = 0) → ((v k 324 1250) = 0) → False := m2x01 (v k 648 2499) (v k 324 1250) (eqAt k 108 2499)

private theorem l2237 (k : Nat) : ((v k 648 2501) = 1) → ((v k 648 2500) ≠ 0) → False := money10 (v k 648 2500) (eqAt k 108 2500)

private theorem l2239 (k : Nat) : ((v k 648 2501) = 2) → ((v k 648 2500) ≠ 0) → False := money20 (v k 648 2500) (eqAt k 108 2500)

private theorem l2242 (k : Nat) : ((v k 648 2501) = 3) → ((v k 648 2500) ≠ 0) → False := money30 (v k 648 2500) (eqAt k 108 2500)

private theorem l2244 (k : Nat) : ((v k 648 2501) = 3) → ((v k 648 2500) ≠ 2) → False := money32 (v k 648 2500) (eqAt k 108 2500)

private theorem l2245 (k : Nat) : ((v k 648 2502) = 0) → ((v k 648 2501) = 0) → False := m23x00 (v k 648 2501) (v k 324 1251) (v k 216 834) (eqAt k 108 2501)

private theorem l2246 (k : Nat) : ((v k 648 2502) = 0) → ((v k 324 1251) = 0) → False := m23x01 (v k 648 2501) (v k 324 1251) (v k 216 834) (eqAt k 108 2501)

private theorem l2265 (k : Nat) : ((v k 648 2503) = 1) → ((v k 648 2502) ≠ 0) → False := money10 (v k 648 2502) (eqAt k 108 2502)

private theorem l2267 (k : Nat) : ((v k 648 2503) = 2) → ((v k 648 2502) ≠ 0) → False := money20 (v k 648 2502) (eqAt k 108 2502)

private theorem l2270 (k : Nat) : ((v k 648 2503) = 3) → ((v k 648 2502) ≠ 0) → False := money30 (v k 648 2502) (eqAt k 108 2502)

private theorem l2272 (k : Nat) : ((v k 648 2503) = 3) → ((v k 648 2502) ≠ 2) → False := money32 (v k 648 2502) (eqAt k 108 2502)

private theorem l2273 (k : Nat) : ((v k 648 2504) = 0) → ((v k 648 2503) = 0) → False := m2x00 (v k 648 2503) (v k 324 1252) (eqAt k 108 2503)

private theorem l2291 (k : Nat) : ((v k 648 2505) = 1) → ((v k 648 2504) ≠ 0) → ((v k 216 835) ≠ 0) → False := m3y10 (v k 648 2504) (v k 216 835) (eqAt k 108 2504)

private theorem l2294 (k : Nat) : ((v k 648 2505) = 2) → ((v k 648 2504) ≠ 0) → ((v k 216 835) ≠ 0) → False := m3y20 (v k 648 2504) (v k 216 835) (eqAt k 108 2504)

private theorem l2298 (k : Nat) : ((v k 648 2505) = 3) → ((v k 648 2504) ≠ 0) → ((v k 216 835) ≠ 0) → False := m3y30 (v k 648 2504) (v k 216 835) (eqAt k 108 2504)

private theorem l2302 (k : Nat) : ((v k 648 2523) = 0) → ((v k 216 841) = 0) → False := m3x01 (v k 648 2522) (v k 216 841) (eqAt k 108 2522)

private theorem l2319 (k : Nat) : ((v k 648 2524) = 1) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y10 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l2321 (k : Nat) : ((v k 648 2524) = 2) → ((v k 324 1262) = 2) → False := m2x21 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l2322 (k : Nat) : ((v k 648 2524) = 2) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y20 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l2326 (k : Nat) : ((v k 648 2524) = 3) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y30 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l2329 (k : Nat) : ((v k 648 2525) = 0) → ((v k 648 2524) = 0) → False := monex00 (v k 648 2524) (eqAt k 108 2524)

private theorem l2334 (k : Nat) : ((v k 648 2525) = 2) → ((v k 648 2524) ≠ 1) → False := money21 (v k 648 2524) (eqAt k 108 2524)

private theorem l2339 (k : Nat) : ((v k 648 2526) = 0) → ((v k 648 2525) = 0) → False := m23x00 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l2343 (k : Nat) : ((v k 648 2526) = 1) → ((v k 324 1263) = 1) → False := m23x11 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l2344 (k : Nat) : ((v k 648 2526) = 1) → ((v k 216 842) = 1) → False := m23x12 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l2349 (k : Nat) : ((v k 648 2526) = 2) → ((v k 648 2525) ≠ 0) → ((v k 324 1263) ≠ 0) → ((v k 216 842) ≠ 0) → False := m23y20 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l2354 (k : Nat) : ((v k 648 2526) = 3) → ((v k 648 2525) ≠ 0) → ((v k 324 1263) ≠ 0) → ((v k 216 842) ≠ 0) → False := m23y30 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l2356 (k : Nat) : ((v k 648 2526) = 3) → ((v k 648 2525) ≠ 2) → ((v k 324 1263) ≠ 2) → ((v k 216 842) ≠ 2) → False := m23y32 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l2357 (k : Nat) : ((v k 648 2527) = 0) → ((v k 648 2526) = 0) → False := monex00 (v k 648 2526) (eqAt k 108 2526)

private theorem l2362 (k : Nat) : ((v k 648 2527) = 2) → ((v k 648 2526) ≠ 1) → False := money21 (v k 648 2526) (eqAt k 108 2526)

private theorem l2365 (k : Nat) : ((v k 648 2527) = 3) → ((v k 648 2526) ≠ 1) → False := money31 (v k 648 2526) (eqAt k 108 2526)

private theorem l2368 (k : Nat) : ((v k 648 2528) = 0) → ((v k 324 1264) = 0) → False := m2x01 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l2369 (k : Nat) : ((v k 648 2528) = 1) → ((v k 648 2527) = 1) → False := m2x10 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l2371 (k : Nat) : ((v k 648 2528) = 1) → ((v k 648 2527) ≠ 0) → ((v k 324 1264) ≠ 0) → False := m2y10 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l2374 (k : Nat) : ((v k 648 2528) = 2) → ((v k 648 2527) ≠ 0) → ((v k 324 1264) ≠ 0) → False := m2y20 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l2378 (k : Nat) : ((v k 648 2528) = 3) → ((v k 648 2527) ≠ 0) → ((v k 324 1264) ≠ 0) → False := m2y30 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l2379 (k : Nat) : ((v k 648 2528) = 3) → ((v k 648 2527) ≠ 1) → ((v k 324 1264) ≠ 1) → False := m2y31 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l2381 (k : Nat) : ((v k 648 2529) = 0) → ((v k 648 2528) = 0) → False := m3x00 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l2385 (k : Nat) : ((v k 648 2529) = 1) → ((v k 648 2528) ≠ 0) → ((v k 216 843) ≠ 0) → False := m3y10 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l2389 (k : Nat) : ((v k 648 2529) = 2) → ((v k 648 2528) ≠ 1) → ((v k 216 843) ≠ 1) → False := m3y21 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l2393 (k : Nat) : ((v k 648 2529) = 3) → ((v k 648 2528) ≠ 1) → ((v k 216 843) ≠ 1) → False := m3y31 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l2395 (k : Nat) : ((v k 648 2530) = 0) → ((v k 648 2529) = 0) → False := m2x00 (v k 648 2529) (v k 324 1265) (eqAt k 108 2529)

private theorem l2396 (k : Nat) : ((v k 648 2530) = 0) → ((v k 324 1265) = 0) → False := m2x01 (v k 648 2529) (v k 324 1265) (eqAt k 108 2529)

private theorem l2397 (k : Nat) : ((v k 648 2530) = 1) → ((v k 648 2529) = 1) → False := m2x10 (v k 648 2529) (v k 324 1265) (eqAt k 108 2529)

private theorem l2398 (k : Nat) : ((v k 648 2530) = 1) → ((v k 324 1265) = 1) → False := m2x11 (v k 648 2529) (v k 324 1265) (eqAt k 108 2529)

private theorem l2411 (k : Nat) : ((v k 648 2531) = 1) → ((v k 648 2530) ≠ 0) → False := money10 (v k 648 2530) (eqAt k 108 2530)

private theorem l2421 (k : Nat) : ((v k 648 2532) = 0) → ((v k 216 844) = 0) → False := m23x02 (v k 648 2531) (v k 324 1266) (v k 216 844) (eqAt k 108 2531)

private theorem l2430 (k : Nat) : ((v k 648 2532) = 2) → ((v k 648 2531) ≠ 1) → ((v k 324 1266) ≠ 1) → ((v k 216 844) ≠ 1) → False := m23y21 (v k 648 2531) (v k 324 1266) (v k 216 844) (eqAt k 108 2531)

private theorem l2435 (k : Nat) : ((v k 648 2532) = 3) → ((v k 648 2531) ≠ 1) → ((v k 324 1266) ≠ 1) → ((v k 216 844) ≠ 1) → False := m23y31 (v k 648 2531) (v k 324 1266) (v k 216 844) (eqAt k 108 2531)

private theorem l2438 (k : Nat) : ((v k 1296 4953) = 0) → ((v k 432 1651) = 0) → False := m3x01 (v k 1296 4952) (v k 432 1651) (eqAt k 216 4952)

private theorem l2455 (k : Nat) : ((v k 1296 4954) = 1) → ((v k 1296 4953) ≠ 0) → ((v k 648 2477) ≠ 0) → False := m2y10 (v k 1296 4953) (v k 648 2477) (eqAt k 216 4953)

private theorem l2458 (k : Nat) : ((v k 1296 4954) = 2) → ((v k 1296 4953) ≠ 0) → ((v k 648 2477) ≠ 0) → False := m2y20 (v k 1296 4953) (v k 648 2477) (eqAt k 216 4953)

private theorem l2462 (k : Nat) : ((v k 1296 4954) = 3) → ((v k 1296 4953) ≠ 0) → ((v k 648 2477) ≠ 0) → False := m2y30 (v k 1296 4953) (v k 648 2477) (eqAt k 216 4953)

private theorem l2465 (k : Nat) : ((v k 1296 4955) = 0) → ((v k 1296 4954) = 0) → False := monex00 (v k 1296 4954) (eqAt k 216 4954)

private theorem l2470 (k : Nat) : ((v k 1296 4955) = 2) → ((v k 1296 4954) ≠ 1) → False := money21 (v k 1296 4954) (eqAt k 216 4954)

private theorem l2472 (k : Nat) : ((v k 1296 4955) = 3) → ((v k 1296 4954) ≠ 0) → False := money30 (v k 1296 4954) (eqAt k 216 4954)

private theorem l2474 (k : Nat) : ((v k 1296 4955) = 3) → ((v k 1296 4954) ≠ 2) → False := money32 (v k 1296 4954) (eqAt k 216 4954)

private theorem l2476 (k : Nat) : ((v k 1296 4956) = 0) → ((v k 648 2478) = 0) → False := m23x01 (v k 1296 4955) (v k 648 2478) (v k 432 1652) (eqAt k 216 4955)

private theorem l2478 (k : Nat) : ((v k 1296 4956) = 1) → ((v k 1296 4955) = 1) → False := m23x10 (v k 1296 4955) (v k 648 2478) (v k 432 1652) (eqAt k 216 4955)

private theorem l2484 (k : Nat) : ((v k 1296 4956) = 2) → ((v k 432 1652) = 2) → False := m23x22 (v k 1296 4955) (v k 648 2478) (v k 432 1652) (eqAt k 216 4955)

private theorem l2494 (k : Nat) : ((v k 1296 5007) = 0) → ((v k 432 1669) = 0) → False := m3x01 (v k 1296 5006) (v k 432 1669) (eqAt k 216 5006)

private theorem l2511 (k : Nat) : ((v k 1296 5008) = 1) → ((v k 1296 5007) ≠ 0) → ((v k 648 2504) ≠ 0) → False := m2y10 (v k 1296 5007) (v k 648 2504) (eqAt k 216 5007)

private theorem l2514 (k : Nat) : ((v k 1296 5008) = 2) → ((v k 1296 5007) ≠ 0) → ((v k 648 2504) ≠ 0) → False := m2y20 (v k 1296 5007) (v k 648 2504) (eqAt k 216 5007)

private theorem l2518 (k : Nat) : ((v k 1296 5008) = 3) → ((v k 1296 5007) ≠ 0) → ((v k 648 2504) ≠ 0) → False := m2y30 (v k 1296 5007) (v k 648 2504) (eqAt k 216 5007)

private theorem l2521 (k : Nat) : ((v k 1296 5009) = 0) → ((v k 1296 5008) = 0) → False := monex00 (v k 1296 5008) (eqAt k 216 5008)

private theorem l2526 (k : Nat) : ((v k 1296 5009) = 2) → ((v k 1296 5008) ≠ 1) → False := money21 (v k 1296 5008) (eqAt k 216 5008)

private theorem l2528 (k : Nat) : ((v k 1296 5009) = 3) → ((v k 1296 5008) ≠ 0) → False := money30 (v k 1296 5008) (eqAt k 216 5008)

private theorem l2530 (k : Nat) : ((v k 1296 5009) = 3) → ((v k 1296 5008) ≠ 2) → False := money32 (v k 1296 5008) (eqAt k 216 5008)

private theorem l2532 (k : Nat) : ((v k 1296 5010) = 0) → ((v k 648 2505) = 0) → False := m23x01 (v k 1296 5009) (v k 648 2505) (v k 432 1670) (eqAt k 216 5009)

private theorem l2534 (k : Nat) : ((v k 1296 5010) = 1) → ((v k 1296 5009) = 1) → False := m23x10 (v k 1296 5009) (v k 648 2505) (v k 432 1670) (eqAt k 216 5009)

private theorem l2540 (k : Nat) : ((v k 1296 5010) = 2) → ((v k 432 1670) = 2) → False := m23x22 (v k 1296 5009) (v k 648 2505) (v k 432 1670) (eqAt k 216 5009)

private theorem l2550 (k : Nat) : ((v k 1296 5049) = 0) → ((v k 432 1683) = 0) → False := m3x01 (v k 1296 5048) (v k 432 1683) (eqAt k 216 5048)

private theorem l2567 (k : Nat) : ((v k 1296 5050) = 1) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y10 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l2570 (k : Nat) : ((v k 1296 5050) = 2) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y20 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l2574 (k : Nat) : ((v k 1296 5050) = 3) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y30 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l2577 (k : Nat) : ((v k 1296 5051) = 0) → ((v k 1296 5050) = 0) → False := monex00 (v k 1296 5050) (eqAt k 216 5050)

private theorem l2582 (k : Nat) : ((v k 1296 5051) = 2) → ((v k 1296 5050) ≠ 1) → False := money21 (v k 1296 5050) (eqAt k 216 5050)

private theorem l2584 (k : Nat) : ((v k 1296 5051) = 3) → ((v k 1296 5050) ≠ 0) → False := money30 (v k 1296 5050) (eqAt k 216 5050)

private theorem l2586 (k : Nat) : ((v k 1296 5051) = 3) → ((v k 1296 5050) ≠ 2) → False := money32 (v k 1296 5050) (eqAt k 216 5050)

private theorem l2588 (k : Nat) : ((v k 1296 5052) = 0) → ((v k 648 2526) = 0) → False := m23x01 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l2590 (k : Nat) : ((v k 1296 5052) = 1) → ((v k 1296 5051) = 1) → False := m23x10 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l2596 (k : Nat) : ((v k 1296 5052) = 2) → ((v k 432 1684) = 2) → False := m23x22 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l2607 (k : Nat) : ((v k 1296 5053) = 1) → ((v k 1296 5052) ≠ 0) → False := money10 (v k 1296 5052) (eqAt k 216 5052)

private theorem l2609 (k : Nat) : ((v k 1296 5053) = 2) → ((v k 1296 5052) ≠ 0) → False := money20 (v k 1296 5052) (eqAt k 216 5052)

private theorem l2612 (k : Nat) : ((v k 1296 5053) = 3) → ((v k 1296 5052) ≠ 0) → False := money30 (v k 1296 5052) (eqAt k 216 5052)

private theorem l2615 (k : Nat) : ((v k 1296 5054) = 0) → ((v k 1296 5053) = 0) → False := m2x00 (v k 1296 5053) (v k 648 2527) (eqAt k 216 5053)

private theorem l2618 (k : Nat) : ((v k 1296 5054) = 1) → ((v k 648 2527) = 1) → False := m2x11 (v k 1296 5053) (v k 648 2527) (eqAt k 216 5053)

private theorem l2628 (k : Nat) : ((v k 1296 5054) = 3) → ((v k 1296 5053) ≠ 2) → ((v k 648 2527) ≠ 2) → False := m2y32 (v k 1296 5053) (v k 648 2527) (eqAt k 216 5053)

private theorem l2633 (k : Nat) : ((v k 1296 5055) = 1) → ((v k 1296 5054) ≠ 0) → ((v k 432 1685) ≠ 0) → False := m3y10 (v k 1296 5054) (v k 432 1685) (eqAt k 216 5054)

private theorem l2634 (k : Nat) : ((v k 1296 5055) = 2) → ((v k 1296 5054) = 2) → False := m3x20 (v k 1296 5054) (v k 432 1685) (eqAt k 216 5054)

private theorem l2640 (k : Nat) : ((v k 1296 5055) = 3) → ((v k 1296 5054) ≠ 0) → ((v k 432 1685) ≠ 0) → False := m3y30 (v k 1296 5054) (v k 432 1685) (eqAt k 216 5054)

private theorem l2643 (k : Nat) : ((v k 1296 5056) = 0) → ((v k 1296 5055) = 0) → False := m2x00 (v k 1296 5055) (v k 648 2528) (eqAt k 216 5055)

private theorem l2659 (k : Nat) : ((v k 1296 5057) = 1) → ((v k 1296 5056) ≠ 0) → False := money10 (v k 1296 5056) (eqAt k 216 5056)

private theorem l2661 (k : Nat) : ((v k 1296 5057) = 2) → ((v k 1296 5056) ≠ 0) → False := money20 (v k 1296 5056) (eqAt k 216 5056)

private theorem l2664 (k : Nat) : ((v k 1296 5057) = 3) → ((v k 1296 5056) ≠ 0) → False := money30 (v k 1296 5056) (eqAt k 216 5056)

private theorem l2666 (k : Nat) : ((v k 1296 5057) = 3) → ((v k 1296 5056) ≠ 2) → False := money32 (v k 1296 5056) (eqAt k 216 5056)

private theorem l2667 (k : Nat) : ((v k 1296 5058) = 0) → ((v k 1296 5057) = 0) → False := m23x00 (v k 1296 5057) (v k 648 2529) (v k 432 1686) (eqAt k 216 5057)

private theorem l2687 (k : Nat) : ((v k 1296 5059) = 1) → ((v k 1296 5058) ≠ 0) → False := money10 (v k 1296 5058) (eqAt k 216 5058)

private theorem l2689 (k : Nat) : ((v k 1296 5059) = 2) → ((v k 1296 5058) ≠ 0) → False := money20 (v k 1296 5058) (eqAt k 216 5058)

private theorem l2692 (k : Nat) : ((v k 1296 5059) = 3) → ((v k 1296 5058) ≠ 0) → False := money30 (v k 1296 5058) (eqAt k 216 5058)

private theorem l2695 (k : Nat) : ((v k 1296 5060) = 0) → ((v k 1296 5059) = 0) → False := m2x00 (v k 1296 5059) (v k 648 2530) (eqAt k 216 5059)

private theorem l2703 (k : Nat) : ((v k 1296 5060) = 2) → ((v k 1296 5059) ≠ 1) → ((v k 648 2530) ≠ 1) → False := m2y21 (v k 1296 5059) (v k 648 2530) (eqAt k 216 5059)

private theorem l2707 (k : Nat) : ((v k 1296 5060) = 3) → ((v k 1296 5059) ≠ 1) → ((v k 648 2530) ≠ 1) → False := m2y31 (v k 1296 5059) (v k 648 2530) (eqAt k 216 5059)

private theorem l2711 (k : Nat) : ((v k 1296 5061) = 1) → ((v k 1296 5060) = 1) → False := m3x10 (v k 1296 5060) (v k 432 1687) (eqAt k 216 5060)

private theorem l2716 (k : Nat) : ((v k 1296 5061) = 2) → ((v k 1296 5060) ≠ 0) → ((v k 432 1687) ≠ 0) → False := m3y20 (v k 1296 5060) (v k 432 1687) (eqAt k 216 5060)

private theorem l2722 (k : Nat) : ((v k 1296 5061) = 3) → ((v k 1296 5060) ≠ 2) → ((v k 432 1687) ≠ 2) → False := m3y32 (v k 1296 5060) (v k 432 1687) (eqAt k 216 5060)

private theorem l2723 (k : Nat) : ((v k 1296 5062) = 0) → ((v k 1296 5061) = 0) → False := m2x00 (v k 1296 5061) (v k 648 2531) (eqAt k 216 5061)

private theorem l2739 (k : Nat) : ((v k 1296 5063) = 1) → ((v k 1296 5062) ≠ 0) → False := money10 (v k 1296 5062) (eqAt k 216 5062)

private theorem l2741 (k : Nat) : ((v k 1296 5063) = 2) → ((v k 1296 5062) ≠ 0) → False := money20 (v k 1296 5062) (eqAt k 216 5062)

private theorem l2744 (k : Nat) : ((v k 1296 5063) = 3) → ((v k 1296 5062) ≠ 0) → False := money30 (v k 1296 5062) (eqAt k 216 5062)

private theorem l2746 (k : Nat) : ((v k 1296 5063) = 3) → ((v k 1296 5062) ≠ 2) → False := money32 (v k 1296 5062) (eqAt k 216 5062)

private theorem l2747 (k : Nat) : ((v k 1296 5064) = 0) → ((v k 1296 5063) = 0) → False := m23x00 (v k 1296 5063) (v k 648 2532) (v k 432 1688) (eqAt k 216 5063)

private theorem l2751 (k : Nat) : ((v k 1296 5064) = 1) → ((v k 648 2532) = 1) → False := m23x11 (v k 1296 5063) (v k 648 2532) (v k 432 1688) (eqAt k 216 5063)

private theorem l2756 (k : Nat) : ((v k 1296 5064) = 2) → ((v k 432 1688) = 2) → False := m23x22 (v k 1296 5063) (v k 648 2532) (v k 432 1688) (eqAt k 216 5063)

private theorem l2765 (k : Nat) (h : Excluded k) : ((v k 1296 4956) = 3) → False := h.1

private theorem l2766 (k : Nat) (h : Excluded k) : ((v k 1296 5010) = 3) → False := h.2.1

private theorem l2767 (k : Nat) (h : Excluded k) : ((v k 1296 5052) = 3) → False := h.2.2.1

private theorem l2768 (k : Nat) (h : Excluded k) : ((v k 1296 5064) = 3) → False := h.2.2.2

private theorem l2769 (k : Nat) : ((v k 1296 5063) = 3) → False := by
    intro a0
    have s2744 : (v k 1296 5062) = 0 := Classical.byContradiction (fun hw => l2744 k a0 hw)
    have s2746 : (v k 1296 5062) = 2 := Classical.byContradiction (fun hw => l2746 k a0 hw)
    exact l1116 k s2744 s2746

private theorem l2771 (k : Nat) : ((v k 432 1686) ≠ 0) → ((v k 432 1687) ≠ 1) → ((v k 432 1687) ≠ 0) → False := by
    intro a0 a1 a2
    have s2145 : (v k 432 1687) ≠ 2 := (fun hw => l2145 k hw a0)
    have s2148 : (v k 432 1687) ≠ 3 := (fun hw => l2148 k hw a0)
    exact l771 k a2 a1 s2145 s2148

private theorem l2772 (k : Nat) : ((v k 432 1687) ≠ 1) → ((v k 432 1687) ≠ 0) → False := by
    intro a0 a1
    have s2771 : (v k 432 1686) = 0 := Classical.byContradiction (fun hw => l2771 k hw a0 a1)
    have s765 : (v k 432 1686) ≠ 1 := (fun hw => l765 k s2771 hw)
    have s2146 : (v k 432 1687) ≠ 2 := (fun hw => l2146 k hw s765)
    have s2149 : (v k 432 1687) ≠ 3 := (fun hw => l2149 k hw s765)
    exact l771 k a1 a0 s2146 s2149

private theorem l2774 (k : Nat) : ((v k 1296 5057) = 3) → False := by
    intro a0
    have s2664 : (v k 1296 5056) = 0 := Classical.byContradiction (fun hw => l2664 k a0 hw)
    have s2666 : (v k 1296 5056) = 2 := Classical.byContradiction (fun hw => l2666 k a0 hw)
    exact l1074 k s2664 s2666

private theorem l2778 (k : Nat) : ((v k 1296 5051) = 3) → False := by
    intro a0
    have s2584 : (v k 1296 5050) = 0 := Classical.byContradiction (fun hw => l2584 k a0 hw)
    have s2586 : (v k 1296 5050) = 2 := Classical.byContradiction (fun hw => l2586 k a0 hw)
    exact l1032 k s2584 s2586

private theorem l2779 (k : Nat) : ((v k 432 1683) ≠ 0) → ((v k 432 1684) ≠ 1) → ((v k 216 842) ≠ 0) → ((v k 432 1684) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2106 : (v k 432 1684) ≠ 2 := (fun hw => l2106 k hw a0 a2)
    have s2110 : (v k 432 1684) ≠ 3 := (fun hw => l2110 k hw a0 a2)
    exact l750 k a3 a1 s2106 s2110

private theorem l2781 (k : Nat) : ((v k 1296 5009) = 3) → False := by
    intro a0
    have s2528 : (v k 1296 5008) = 0 := Classical.byContradiction (fun hw => l2528 k a0 hw)
    have s2530 : (v k 1296 5008) = 2 := Classical.byContradiction (fun hw => l2530 k a0 hw)
    exact l997 k s2528 s2530

private theorem l2784 (k : Nat) : ((v k 1296 4955) = 3) → False := by
    intro a0
    have s2472 : (v k 1296 4954) = 0 := Classical.byContradiction (fun hw => l2472 k a0 hw)
    have s2474 : (v k 1296 4954) = 2 := Classical.byContradiction (fun hw => l2474 k a0 hw)
    exact l962 k s2472 s2474

private theorem l2790 (k : Nat) : ((v k 54 210) ≠ 0) → ((v k 54 211) ≠ 0) → False := by
    intro a0 a1
    have s1185 : (v k 54 211) ≠ 1 := (fun hw => l1185 k hw a0)
    have s1187 : (v k 54 211) ≠ 2 := (fun hw => l1187 k hw a0)
    have s1190 : (v k 54 211) ≠ 3 := (fun hw => l1190 k hw a0)
    exact l120 k a1 s1185 s1187 s1190

private theorem l2791 (k : Nat) : ((v k 108 422) = 0) → False := by
    intro a0
    have s1443 : (v k 108 421) ≠ 0 := (fun hw => l1443 k a0 hw)
    have s1444 : (v k 54 211) ≠ 0 := (fun hw => l1444 k a0 hw)
    have s2790 : (v k 54 210) = 0 := Classical.byContradiction (fun hw => l2790 k hw s1444)
    have s1416 : (v k 108 420) ≠ 0 := (fun hw => l1416 k hw s2790)
    have s1435 : (v k 108 421) ≠ 1 := (fun hw => l1435 k hw s1416)
    have s1437 : (v k 108 421) ≠ 2 := (fun hw => l1437 k hw s1416)
    have s1440 : (v k 108 421) ≠ 3 := (fun hw => l1440 k hw s1416)
    exact l295 k s1443 s1435 s1437 s1440

private theorem l2798 (k : Nat) : ((v k 648 2530) ≠ 1) → ((v k 1296 5058) ≠ 0) → ((v k 1296 5060) ≠ 1) → False := by
    intro a0 a1 a2
    have s2692 : (v k 1296 5059) ≠ 3 := (fun hw => l2692 k hw a1)
    have s2689 : (v k 1296 5059) ≠ 2 := (fun hw => l2689 k hw a1)
    have s2687 : (v k 1296 5059) ≠ 1 := (fun hw => l2687 k hw a1)
    have s1093 : (v k 1296 5059) = 0 := Classical.byContradiction (fun hw => l1093 k hw s2687 s2689 s2692)
    have s2695 : (v k 1296 5060) ≠ 0 := (fun hw => l2695 k hw s1093)
    have s2703 : (v k 1296 5060) ≠ 2 := (fun hw => l2703 k hw s2687 a0)
    have s2707 : (v k 1296 5060) ≠ 3 := (fun hw => l2707 k hw s2687 a0)
    exact l1100 k s2695 a2 s2703 s2707

private theorem l2799 (k : Nat) : ((v k 324 1265) = 2) → False := by
    intro a0
    have s1911 : (v k 324 1264) = 0 := Classical.byContradiction (fun hw => l1911 k a0 hw)
    have s1912 : (v k 324 1264) = 1 := Classical.byContradiction (fun hw => l1912 k a0 hw)
    exact l625 k s1911 s1912

private theorem l2800 (k : Nat) : ((v k 324 1262) ≠ 1) → ((v k 324 1263) ≠ 0) → ((v k 324 1263) ≠ 1) → ((v k 108 421) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s1887 : (v k 324 1263) ≠ 2 := (fun hw => l1887 k hw a0 a3)
    have s1891 : (v k 324 1263) ≠ 3 := (fun hw => l1891 k hw a0 a3)
    exact l617 k a1 a2 s1887 s1891

private theorem l2801 (k : Nat) : ((v k 162 631) = 2) → False := by
    intro a0
    have s1517 : (v k 162 630) = 0 := Classical.byContradiction (fun hw => l1517 k a0 hw)
    have s1518 : (v k 162 630) = 1 := Classical.byContradiction (fun hw => l1518 k a0 hw)
    exact l366 k s1517 s1518

private theorem l2802 (k : Nat) : ((v k 162 631) = 3) → False := by
    intro a0
    have s1520 : (v k 162 630) = 0 := Classical.byContradiction (fun hw => l1520 k a0 hw)
    have s1522 : (v k 162 630) = 2 := Classical.byContradiction (fun hw => l1522 k a0 hw)
    exact l367 k s1520 s1522

private theorem l2803 (k : Nat) : ((v k 324 1263) ≠ 0) → ((v k 324 1264) = 1) → ((v k 108 421) ≠ 1) → False := by
    intro a0 a1 a2
    have s2802 : (v k 162 631) ≠ 3 := (fun hw => l2802 k hw)
    have s2801 : (v k 162 631) ≠ 2 := (fun hw => l2801 k hw)
    have s1895 : (v k 324 1263) ≠ 1 := (fun hw => l1895 k a1 hw)
    have s1897 : (v k 162 632) = 0 := Classical.byContradiction (fun hw => l1897 k a1 a0 hw)
    have s2800 : (v k 324 1262) = 1 := Classical.byContradiction (fun hw => l2800 k hw a0 s1895 a2)
    have s1523 : (v k 162 631) ≠ 0 := (fun hw => l1523 k s1897 hw)
    have s1868 : (v k 162 631) ≠ 1 := (fun hw => l1868 k s2800 hw)
    exact l372 k s1523 s1868 s2801 s2802

private theorem l2804 (k : Nat) : ((v k 108 421) = 3) → False := by
    intro a0
    have s1440 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l1440 k a0 hw)
    have s1442 : (v k 108 420) = 2 := Classical.byContradiction (fun hw => l1442 k a0 hw)
    exact l290 k s1440 s1442

private theorem l2805 (k : Nat) : ((v k 108 421) = 2) → False := by
    intro a0
    have s1437 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l1437 k a0 hw)
    have s1438 : (v k 108 420) = 1 := Classical.byContradiction (fun hw => l1438 k a0 hw)
    exact l289 k s1437 s1438

private theorem l2806 (k : Nat) : ((v k 162 632) ≠ 0) → ((v k 324 1264) ≠ 0) → ((v k 324 1264) ≠ 1) → ((v k 324 1263) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1900 : (v k 324 1264) ≠ 2 := (fun hw => l1900 k hw a3 a0)
    have s1904 : (v k 324 1264) ≠ 3 := (fun hw => l1904 k hw a3 a0)
    exact l624 k a1 a2 s1900 s1904

private theorem l2807 (k : Nat) : ((v k 648 2528) = 3) → ((v k 324 1264) ≠ 0) → ((v k 324 1264) ≠ 1) → False := by
    intro a0 a1 a2
    have s2378 : (v k 648 2527) = 0 := Classical.byContradiction (fun hw => l2378 k a0 hw a1)
    have s2379 : (v k 648 2527) = 1 := Classical.byContradiction (fun hw => l2379 k a0 hw a2)
    exact l905 k s2378 s2379

private theorem l2808 (k : Nat) : ((v k 72 281) ≠ 0) → ((v k 216 843) ≠ 1) → ((v k 216 842) ≠ 0) → ((v k 216 843) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1746 : (v k 216 843) ≠ 2 := (fun hw => l1746 k hw a2 a0)
    have s1750 : (v k 216 843) ≠ 3 := (fun hw => l1750 k hw a2 a0)
    exact l519 k a3 a1 s1746 s1750

private theorem l2809 (k : Nat) : ((v k 432 1685) ≠ 0) → ((v k 432 1684) ≠ 1) → ((v k 144 562) ≠ 0) → ((v k 216 843) ≠ 0) → ((v k 432 1686) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s2121 : (v k 432 1685) ≠ 3 := (fun hw => l2121 k hw a1)
    have s2118 : (v k 432 1685) ≠ 2 := (fun hw => l2118 k hw a1)
    have s757 : (v k 432 1685) = 1 := Classical.byContradiction (fun hw => l757 k a0 hw s2118 s2121)
    have s2126 : (v k 432 1686) ≠ 1 := (fun hw => l2126 k hw s757)
    have s2133 : (v k 432 1686) ≠ 2 := (fun hw => l2133 k hw a0 a3 a2)
    have s2138 : (v k 432 1686) ≠ 3 := (fun hw => l2138 k hw a0 a3 a2)
    exact l764 k a4 s2126 s2133 s2138

private theorem l2810 (k : Nat) : ((v k 648 2523) ≠ 0) → ((v k 648 2524) ≠ 0) → ((v k 162 631) = 1) → False := by
    intro a0 a1 a2
    have s2801 : (v k 162 631) ≠ 2 := (fun hw => l2801 k hw)
    have s1868 : (v k 324 1262) ≠ 1 := (fun hw => l1868 k hw a2)
    have s1515 : (v k 162 630) = 0 := Classical.byContradiction (fun hw => l1515 k a2 hw)
    have s1838 : (v k 324 1260) ≠ 0 := (fun hw => l1838 k hw s1515)
    have s1862 : (v k 324 1261) ≠ 3 := (fun hw => l1862 k hw s1838)
    have s1857 : (v k 324 1261) ≠ 1 := (fun hw => l1857 k hw s1838)
    have s1859 : (v k 324 1261) ≠ 2 := (fun hw => l1859 k hw s1838)
    have s603 : (v k 324 1261) = 0 := Classical.byContradiction (fun hw => l603 k hw s1857 s1859 s1862)
    have s1865 : (v k 324 1262) ≠ 0 := (fun hw => l1865 k hw s603)
    have s1878 : (v k 324 1262) ≠ 3 := (fun hw => l1878 k hw s1859 s2801)
    have s610 : (v k 324 1262) = 2 := Classical.byContradiction (fun hw => l610 k s1865 s1868 hw s1878)
    have s2321 : (v k 648 2524) ≠ 2 := (fun hw => l2321 k hw s610)
    have s2319 : (v k 648 2524) ≠ 1 := (fun hw => l2319 k hw a0 s1865)
    have s2326 : (v k 648 2524) ≠ 3 := (fun hw => l2326 k hw a0 s1865)
    exact l883 k a1 s2319 s2321 s2326

private theorem l2811 (k : Nat) : ((v k 216 841) = 3) → False := by
    intro a0
    have s1722 : (v k 216 840) = 0 := Classical.byContradiction (fun hw => l1722 k a0 hw)
    have s1724 : (v k 216 840) = 2 := Classical.byContradiction (fun hw => l1724 k a0 hw)
    exact l500 k s1722 s1724

private theorem l2812 (k : Nat) : ((v k 216 841) = 2) → False := by
    intro a0
    have s1719 : (v k 216 840) = 0 := Classical.byContradiction (fun hw => l1719 k a0 hw)
    have s1720 : (v k 216 840) = 1 := Classical.byContradiction (fun hw => l1720 k a0 hw)
    exact l499 k s1719 s1720

private theorem l2813 (k : Nat) : ((v k 216 842) = 3) → False := by
    intro a0
    have s2812 : (v k 216 841) ≠ 2 := (fun hw => l2812 k hw)
    have s2805 : (v k 108 421) ≠ 2 := (fun hw => l2805 k hw)
    exact l1738 k a0 s2812 s2805

private theorem l2814 (k : Nat) : ((v k 648 2503) = 3) → False := by
    intro a0
    have s2270 : (v k 648 2502) = 0 := Classical.byContradiction (fun hw => l2270 k a0 hw)
    have s2272 : (v k 648 2502) = 2 := Classical.byContradiction (fun hw => l2272 k a0 hw)
    exact l843 k s2270 s2272

private theorem l2815 (k : Nat) : ((v k 648 2501) = 3) → False := by
    intro a0
    have s2242 : (v k 648 2500) = 0 := Classical.byContradiction (fun hw => l2242 k a0 hw)
    have s2244 : (v k 648 2500) = 2 := Classical.byContradiction (fun hw => l2244 k a0 hw)
    exact l829 k s2242 s2244

private theorem l2816 (k : Nat) : ((v k 432 1669) = 2) → False := by
    intro a0
    have s1999 : (v k 432 1668) = 0 := Classical.byContradiction (fun hw => l1999 k a0 hw)
    have s2000 : (v k 432 1668) = 1 := Classical.byContradiction (fun hw => l2000 k a0 hw)
    exact l681 k s1999 s2000

private theorem l2817 (k : Nat) : ((v k 432 1669) = 3) → False := by
    intro a0
    have s2002 : (v k 432 1668) = 0 := Classical.byContradiction (fun hw => l2002 k a0 hw)
    have s2004 : (v k 432 1668) = 2 := Classical.byContradiction (fun hw => l2004 k a0 hw)
    exact l682 k s2002 s2004

private theorem l2819 (k : Nat) : ((v k 216 838) ≠ 0) → ((v k 216 839) ≠ 0) → False := by
    intro a0 a1
    have s1689 : (v k 216 839) ≠ 1 := (fun hw => l1689 k hw a0)
    have s1691 : (v k 216 839) ≠ 2 := (fun hw => l1691 k hw a0)
    have s1694 : (v k 216 839) ≠ 3 := (fun hw => l1694 k hw a0)
    exact l491 k a1 s1689 s1691 s1694

private theorem l2820 (k : Nat) : ((v k 108 418) ≠ 0) → ((v k 108 419) ≠ 1) → ((v k 108 419) ≠ 0) → False := by
    intro a0 a1 a2
    have s1409 : (v k 108 419) ≠ 2 := (fun hw => l1409 k hw a0)
    have s1412 : (v k 108 419) ≠ 3 := (fun hw => l1412 k hw a0)
    exact l281 k a2 a1 s1409 s1412

private theorem l2821 (k : Nat) : ((v k 108 419) ≠ 1) → ((v k 108 419) ≠ 0) → False := by
    intro a0 a1
    have s2820 : (v k 108 418) = 0 := Classical.byContradiction (fun hw => l2820 k hw a0 a1)
    have s275 : (v k 108 418) ≠ 1 := (fun hw => l275 k s2820 hw)
    have s1410 : (v k 108 419) ≠ 2 := (fun hw => l1410 k hw s275)
    have s1413 : (v k 108 419) ≠ 3 := (fun hw => l1413 k hw s275)
    exact l281 k a1 a0 s1410 s1413

private theorem l2822 (k : Nat) : ((v k 324 1250) ≠ 0) → ((v k 324 1251) ≠ 0) → ((v k 108 417) ≠ 0) → False := by
    intro a0 a1 a2
    have s1827 : (v k 324 1251) ≠ 1 := (fun hw => l1827 k hw a0 a2)
    have s1830 : (v k 324 1251) ≠ 2 := (fun hw => l1830 k hw a0 a2)
    have s575 : (v k 324 1251) = 3 := Classical.byContradiction (fun hw => l575 k a1 s1827 s1830 hw)
    exact l1834 k s575 a0 a2

private theorem l2823 (k : Nat) : ((v k 648 2502) = 0) → ((v k 108 417) ≠ 0) → False := by
    intro a0 a1
    have s2815 : (v k 648 2501) ≠ 3 := (fun hw => l2815 k hw)
    have s2245 : (v k 648 2501) ≠ 0 := (fun hw => l2245 k a0 hw)
    have s2246 : (v k 324 1251) ≠ 0 := (fun hw => l2246 k a0 hw)
    have s2822 : (v k 324 1250) = 0 := Classical.byContradiction (fun hw => l2822 k hw s2246 a1)
    have s2222 : (v k 648 2500) ≠ 0 := (fun hw => l2222 k hw s2822)
    have s2237 : (v k 648 2501) ≠ 1 := (fun hw => l2237 k hw s2222)
    have s2239 : (v k 648 2501) ≠ 2 := (fun hw => l2239 k hw s2222)
    exact l834 k s2245 s2237 s2239 s2815

private theorem l2825 (k : Nat) : ((v k 324 1237) = 2) → False := by
    intro a0
    have s1789 : (v k 324 1236) = 0 := Classical.byContradiction (fun hw => l1789 k a0 hw)
    have s1790 : (v k 324 1236) = 1 := Classical.byContradiction (fun hw => l1790 k a0 hw)
    exact l541 k s1789 s1790

private theorem l2826 (k : Nat) : ((v k 162 619) = 2) → False := by
    intro a0
    have s1489 : (v k 162 618) = 0 := Classical.byContradiction (fun hw => l1489 k a0 hw)
    have s1490 : (v k 162 618) = 1 := Classical.byContradiction (fun hw => l1490 k a0 hw)
    exact l345 k s1489 s1490

private theorem l2830 (k : Nat) : ((v k 72 277) = 2) → False := by
    intro a0
    have s1239 : (v k 72 276) = 0 := Classical.byContradiction (fun hw => l1239 k a0 hw)
    have s1240 : (v k 72 276) = 1 := Classical.byContradiction (fun hw => l1240 k a0 hw)
    exact l149 k s1239 s1240

private theorem l2831 (k : Nat) : ((v k 72 277) = 3) → False := by
    intro a0
    have s1242 : (v k 72 276) = 0 := Classical.byContradiction (fun hw => l1242 k a0 hw)
    have s1244 : (v k 72 276) = 2 := Classical.byContradiction (fun hw => l1244 k a0 hw)
    exact l150 k s1242 s1244

private theorem l2832 (k : Nat) : ((v k 54 208) ≠ 0) → ((v k 54 209) ≠ 0) → False := by
    intro a0 a1
    have s1175 : (v k 54 209) ≠ 1 := (fun hw => l1175 k hw a0)
    have s1177 : (v k 54 209) ≠ 2 := (fun hw => l1177 k hw a0)
    have s1180 : (v k 54 209) ≠ 3 := (fun hw => l1180 k hw a0)
    exact l106 k a1 s1175 s1177 s1180

private theorem l2834 (k : Nat) : ((v k 72 277) = 0) → ((v k 216 834) ≠ 0) → ((v k 108 418) = 0) → False := by
    intro a0 a1 a2
    have s1392 : (v k 54 209) ≠ 0 := (fun hw => l1392 k a2 hw)
    have s2832 : (v k 54 208) = 0 := Classical.byContradiction (fun hw => l2832 k hw s1392)
    have s1378 : (v k 108 416) ≠ 0 := (fun hw => l1378 k hw s2832)
    have s1391 : (v k 108 417) ≠ 0 := (fun hw => l1391 k a2 hw)
    have s1245 : (v k 72 278) ≠ 0 := (fun hw => l1245 k hw a0)
    have s1608 : (v k 216 831) ≠ 0 := (fun hw => l1608 k hw a0)
    have s1625 : (v k 216 832) ≠ 1 := (fun hw => l1625 k hw s1608 s1378)
    have s1628 : (v k 216 832) ≠ 2 := (fun hw => l1628 k hw s1608 s1378)
    have s1632 : (v k 216 832) ≠ 3 := (fun hw => l1632 k hw s1608 s1378)
    have s449 : (v k 216 832) = 0 := Classical.byContradiction (fun hw => l449 k hw s1625 s1628 s1632)
    have s1635 : (v k 216 833) ≠ 0 := (fun hw => l1635 k hw s449)
    have s1651 : (v k 216 834) ≠ 1 := (fun hw => l1651 k hw s1635 s1391 s1245)
    have s1660 : (v k 216 834) ≠ 3 := (fun hw => l1660 k hw s1635 s1391 s1245)
    have s1655 : (v k 216 834) ≠ 2 := (fun hw => l1655 k hw s1635 s1391 s1245)
    exact l463 k a1 s1651 s1655 s1660

private theorem l2836 (k : Nat) : ((v k 216 823) = 3) → False := by
    intro a0
    have s1562 : (v k 216 822) = 0 := Classical.byContradiction (fun hw => l1562 k a0 hw)
    have s1564 : (v k 216 822) = 2 := Classical.byContradiction (fun hw => l1564 k a0 hw)
    exact l402 k s1562 s1564

private theorem l2837 (k : Nat) : ((v k 72 274) ≠ 0) → ((v k 72 275) ≠ 0) → ((v k 72 275) ≠ 1) → False := by
    intro a0 a1 a2
    have s1211 : (v k 72 275) ≠ 2 := (fun hw => l1211 k hw a0)
    have s1214 : (v k 72 275) ≠ 3 := (fun hw => l1214 k hw a0)
    exact l141 k a1 a2 s1211 s1214

private theorem l2838 (k : Nat) : ((v k 72 275) ≠ 0) → ((v k 72 275) ≠ 1) → False := by
    intro a0 a1
    have s2837 : (v k 72 274) = 0 := Classical.byContradiction (fun hw => l2837 k hw a0 a1)
    have s135 : (v k 72 274) ≠ 1 := (fun hw => l135 k s2837 hw)
    have s1212 : (v k 72 275) ≠ 2 := (fun hw => l1212 k hw s135)
    have s1215 : (v k 72 275) ≠ 3 := (fun hw => l1215 k hw s135)
    exact l141 k a0 a1 s1212 s1215

private theorem l2839 (k : Nat) (h : Excluded k) : ((v k 216 834) = 0) → ((v k 648 2504) ≠ 0) → False := by
    intro a0 a1
    have s2816 : (v k 432 1669) ≠ 2 := (fun hw => l2816 k hw)
    have s2817 : (v k 432 1669) ≠ 3 := (fun hw => l2817 k hw)
    have s2766 : (v k 1296 5010) ≠ 3 := (fun hw => l2766 k h hw)
    have s2781 : (v k 1296 5009) ≠ 3 := (fun hw => l2781 k hw)
    have s464 : (v k 216 834) ≠ 1 := (fun hw => l464 k a0 hw)
    have s1663 : (v k 216 835) ≠ 0 := (fun hw => l1663 k hw a0)
    have s1978 : (v k 432 1668) ≠ 0 := (fun hw => l1978 k hw a0)
    have s1668 : (v k 216 835) ≠ 2 := (fun hw => l1668 k hw s464)
    have s1671 : (v k 216 835) ≠ 3 := (fun hw => l1671 k hw s464)
    have s2298 : (v k 648 2505) ≠ 3 := (fun hw => l2298 k hw a1 s1663)
    have s2291 : (v k 648 2505) ≠ 1 := (fun hw => l2291 k hw a1 s1663)
    have s2294 : (v k 648 2505) ≠ 2 := (fun hw => l2294 k hw a1 s1663)
    have s1997 : (v k 432 1669) ≠ 1 := (fun hw => l1997 k hw s1978)
    have s2018 : (v k 432 1670) ≠ 3 := (fun hw => l2018 k hw s2816 s1668)
    have s470 : (v k 216 835) = 1 := Classical.byContradiction (fun hw => l470 k s1663 hw s1668 s1671)
    have s862 : (v k 648 2505) = 0 := Classical.byContradiction (fun hw => l862 k hw s2291 s2294 s2298)
    have s687 : (v k 432 1669) = 0 := Classical.byContradiction (fun hw => l687 k hw s1997 s2816 s2817)
    have s2008 : (v k 432 1670) ≠ 1 := (fun hw => l2008 k hw s470)
    have s2532 : (v k 1296 5010) ≠ 0 := (fun hw => l2532 k hw s862)
    have s2005 : (v k 432 1670) ≠ 0 := (fun hw => l2005 k hw s687)
    have s2494 : (v k 1296 5007) ≠ 0 := (fun hw => l2494 k hw s687)
    have s694 : (v k 432 1670) = 2 := Classical.byContradiction (fun hw => l694 k s2005 s2008 hw s2018)
    have s2511 : (v k 1296 5008) ≠ 1 := (fun hw => l2511 k hw s2494 a1)
    have s2514 : (v k 1296 5008) ≠ 2 := (fun hw => l2514 k hw s2494 a1)
    have s2518 : (v k 1296 5008) ≠ 3 := (fun hw => l2518 k hw s2494 a1)
    have s2540 : (v k 1296 5010) ≠ 2 := (fun hw => l2540 k hw s694)
    have s2526 : (v k 1296 5009) ≠ 2 := (fun hw => l2526 k hw s2511)
    have s995 : (v k 1296 5008) = 0 := Classical.byContradiction (fun hw => l995 k hw s2511 s2514 s2518)
    have s1009 : (v k 1296 5010) = 1 := Classical.byContradiction (fun hw => l1009 k s2532 hw s2540 s2766)
    have s2521 : (v k 1296 5009) ≠ 0 := (fun hw => l2521 k hw s995)
    have s2534 : (v k 1296 5009) ≠ 1 := (fun hw => l2534 k s1009 hw)
    exact l1002 k s2521 s2534 s2526 s2781

private theorem l2841 (k : Nat) : ((v k 324 1238) ≠ 0) → ((v k 648 2476) ≠ 0) → ((v k 648 2475) ≠ 0) → False := by
    intro a0 a1 a2
    have s2183 : (v k 648 2476) ≠ 1 := (fun hw => l2183 k hw a2 a0)
    have s2186 : (v k 648 2476) ≠ 2 := (fun hw => l2186 k hw a2 a0)
    have s2190 : (v k 648 2476) ≠ 3 := (fun hw => l2190 k hw a2 a0)
    exact l799 k a1 s2183 s2186 s2190

private theorem l2842 (k : Nat) : ((v k 324 1236) ≠ 0) → ((v k 324 1237) ≠ 0) → False := by
    intro a0 a1
    have s2825 : (v k 324 1237) ≠ 2 := (fun hw => l2825 k hw)
    have s1787 : (v k 324 1237) ≠ 1 := (fun hw => l1787 k hw a0)
    have s1792 : (v k 324 1237) ≠ 3 := (fun hw => l1792 k hw a0)
    exact l547 k a1 s1787 s2825 s1792

private theorem l2843 (k : Nat) : ((v k 324 1238) = 0) → False := by
    intro a0
    have s2826 : (v k 162 619) ≠ 2 := (fun hw => l2826 k hw)
    have s1795 : (v k 324 1237) ≠ 0 := (fun hw => l1795 k a0 hw)
    have s1796 : (v k 162 619) ≠ 0 := (fun hw => l1796 k a0 hw)
    have s2842 : (v k 324 1236) = 0 := Classical.byContradiction (fun hw => l2842 k hw s1795)
    have s1768 : (v k 162 618) ≠ 0 := (fun hw => l1768 k s2842 hw)
    have s1487 : (v k 162 619) ≠ 1 := (fun hw => l1487 k hw s1768)
    have s1492 : (v k 162 619) ≠ 3 := (fun hw => l1492 k hw s1768)
    exact l351 k s1796 s1487 s2826 s1492

private theorem l2844 (k : Nat) (h : Excluded k) : ((v k 108 412) ≠ 0) → ((v k 72 275) ≠ 0) → False := by
    intro a0 a1
    have s2843 : (v k 324 1238) ≠ 0 := (fun hw => l2843 k hw)
    have s2836 : (v k 216 823) ≠ 3 := (fun hw => l2836 k hw)
    have s2784 : (v k 1296 4955) ≠ 3 := (fun hw => l2784 k hw)
    have s2765 : (v k 1296 4956) ≠ 3 := (fun hw => l2765 k h hw)
    have s2838 : (v k 72 275) = 1 := Classical.byContradiction (fun hw => l2838 k a1 hw)
    have s1209 : (v k 72 274) = 0 := Classical.byContradiction (fun hw => l1209 k s2838 hw)
    have s1539 : (v k 216 822) ≠ 0 := (fun hw => l1539 k hw s1209)
    have s1557 : (v k 216 823) ≠ 1 := (fun hw => l1557 k hw s1539)
    have s1559 : (v k 216 823) ≠ 2 := (fun hw => l1559 k hw s1539)
    have s407 : (v k 216 823) = 0 := Classical.byContradiction (fun hw => l407 k hw s1557 s1559 s2836)
    have s1565 : (v k 216 824) ≠ 0 := (fun hw => l1565 k hw s407)
    have s1590 : (v k 216 825) ≠ 3 := (fun hw => l1590 k hw s1565 a1)
    have s1582 : (v k 216 825) ≠ 1 := (fun hw => l1582 k hw s2838)
    have s1586 : (v k 216 825) ≠ 2 := (fun hw => l1586 k hw s1565 a1)
    have s421 : (v k 216 825) = 0 := Classical.byContradiction (fun hw => l421 k hw s1582 s1586 s1590)
    have s2166 : (v k 648 2475) ≠ 0 := (fun hw => l2166 k hw s421)
    have s2841 : (v k 648 2476) = 0 := Classical.byContradiction (fun hw => l2841 k s2843 hw s2166)
    have s2193 : (v k 648 2477) ≠ 0 := (fun hw => l2193 k hw s2841)
    have s1936 : (v k 432 1650) ≠ 0 := (fun hw => l1936 k hw s421)
    have s1955 : (v k 432 1651) ≠ 1 := (fun hw => l1955 k hw s1936)
    have s1957 : (v k 432 1651) ≠ 2 := (fun hw => l1957 k hw s1936)
    have s1960 : (v k 432 1651) ≠ 3 := (fun hw => l1960 k hw s1936)
    have s659 : (v k 432 1651) = 0 := Classical.byContradiction (fun hw => l659 k hw s1955 s1957 s1960)
    have s2438 : (v k 1296 4953) ≠ 0 := (fun hw => l2438 k hw s659)
    have s2455 : (v k 1296 4954) ≠ 1 := (fun hw => l2455 k hw s2438 s2193)
    have s2470 : (v k 1296 4955) ≠ 2 := (fun hw => l2470 k hw s2455)
    have s2462 : (v k 1296 4954) ≠ 3 := (fun hw => l2462 k hw s2438 s2193)
    have s2458 : (v k 1296 4954) ≠ 2 := (fun hw => l2458 k hw s2438 s2193)
    have s960 : (v k 1296 4954) = 0 := Classical.byContradiction (fun hw => l960 k hw s2455 s2458 s2462)
    have s2465 : (v k 1296 4955) ≠ 0 := (fun hw => l2465 k hw s960)
    have s967 : (v k 1296 4955) = 1 := Classical.byContradiction (fun hw => l967 k s2465 hw s2470 s2784)
    have s2478 : (v k 1296 4956) ≠ 1 := (fun hw => l2478 k hw s967)
    have s2183 : (v k 648 2476) ≠ 1 := (fun hw => l2183 k hw s2166 s2843)
    have s2201 : (v k 648 2477) ≠ 3 := (fun hw => l2201 k hw s2183)
    have s2198 : (v k 648 2477) ≠ 2 := (fun hw => l2198 k hw s2183)
    have s806 : (v k 648 2477) = 1 := Classical.byContradiction (fun hw => l806 k s2193 hw s2198 s2201)
    have s2206 : (v k 648 2478) ≠ 1 := (fun hw => l2206 k hw s806)
    have s1963 : (v k 432 1652) ≠ 0 := (fun hw => l1963 k hw s659)
    have s1593 : (v k 216 826) ≠ 0 := (fun hw => l1593 k hw s421)
    have s1369 : (v k 108 413) ≠ 1 := (fun hw => l1369 k hw a0)
    have s1371 : (v k 108 413) ≠ 2 := (fun hw => l1371 k hw a0)
    have s1374 : (v k 108 413) ≠ 3 := (fun hw => l1374 k hw a0)
    have s1601 : (v k 216 826) ≠ 2 := (fun hw => l1601 k hw s1582 s1369)
    have s1605 : (v k 216 826) ≠ 3 := (fun hw => l1605 k hw s1582 s1369)
    have s246 : (v k 108 413) = 0 := Classical.byContradiction (fun hw => l246 k hw s1369 s1371 s1374)
    have s1976 : (v k 432 1652) ≠ 3 := (fun hw => l1976 k hw s1957 s1601)
    have s428 : (v k 216 826) = 1 := Classical.byContradiction (fun hw => l428 k s1593 hw s1601 s1605)
    have s1810 : (v k 324 1239) ≠ 0 := (fun hw => l1810 k hw s246)
    have s1966 : (v k 432 1652) ≠ 1 := (fun hw => l1966 k hw s428)
    have s2218 : (v k 648 2478) ≠ 3 := (fun hw => l2218 k hw s2193 s1810 s1593)
    have s2213 : (v k 648 2478) ≠ 2 := (fun hw => l2213 k hw s2193 s1810 s1593)
    have s666 : (v k 432 1652) = 2 := Classical.byContradiction (fun hw => l666 k s1963 s1966 hw s1976)
    have s813 : (v k 648 2478) = 0 := Classical.byContradiction (fun hw => l813 k hw s2206 s2213 s2218)
    have s2484 : (v k 1296 4956) ≠ 2 := (fun hw => l2484 k hw s666)
    have s2476 : (v k 1296 4956) ≠ 0 := (fun hw => l2476 k hw s813)
    exact l974 k s2476 s2478 s2484 s2765

private theorem l2846 (k : Nat) : ((v k 108 411) = 3) → ((v k 36 137) ≠ 0) → False := by
    intro a0 a1
    have s1350 : (v k 108 410) = 0 := Classical.byContradiction (fun hw => l1350 k a0 hw a1)
    have s226 : (v k 108 410) ≠ 1 := (fun hw => l226 k s1350 hw)
    have s227 : (v k 108 410) ≠ 2 := (fun hw => l227 k s1350 hw)
    have s1351 : (v k 36 137) = 1 := Classical.byContradiction (fun hw => l1351 k a0 s226 hw)
    have s1352 : (v k 36 137) = 2 := Classical.byContradiction (fun hw => l1352 k a0 s227 hw)
    exact l33 k s1351 s1352

private theorem l2847 (k : Nat) : ((v k 36 137) = 2) → False := by
    intro a0
    have s1139 : (v k 36 136) = 0 := Classical.byContradiction (fun hw => l1139 k a0 hw)
    have s1140 : (v k 36 136) = 1 := Classical.byContradiction (fun hw => l1140 k a0 hw)
    exact l23 k s1139 s1140

private theorem l2848 (k : Nat) : ((v k 36 137) = 3) → False := by
    intro a0
    have s1142 : (v k 36 136) = 0 := Classical.byContradiction (fun hw => l1142 k a0 hw)
    have s1144 : (v k 36 136) = 2 := Classical.byContradiction (fun hw => l1144 k a0 hw)
    exact l24 k s1142 s1144

private theorem l2849 (k : Nat) (h : Excluded k) : ((v k 72 275) ≠ 0) → False := by
    intro a0
    have s2847 : (v k 36 137) ≠ 2 := (fun hw => l2847 k hw)
    have s2848 : (v k 36 137) ≠ 3 := (fun hw => l2848 k hw)
    have s2838 : (v k 72 275) = 1 := Classical.byContradiction (fun hw => l2838 k a0 hw)
    have s1209 : (v k 72 274) = 0 := Classical.byContradiction (fun hw => l1209 k s2838 hw)
    have s1194 : (v k 36 137) ≠ 0 := (fun hw => l1194 k s1209 hw)
    have s2844 : (v k 108 412) = 0 := Classical.byContradiction (fun hw => l2844 k h hw a0)
    have s1353 : (v k 108 411) ≠ 0 := (fun hw => l1353 k s2844 hw)
    have s2846 : (v k 108 411) ≠ 3 := (fun hw => l2846 k hw s1194)
    have s29 : (v k 36 137) = 1 := Classical.byContradiction (fun hw => l29 k s1194 hw s2847 s2848)
    have s1137 : (v k 36 136) = 0 := Classical.byContradiction (fun hw => l1137 k s29 hw)
    have s1342 : (v k 108 411) ≠ 1 := (fun hw => l1342 k hw s29)
    have s1299 : (v k 108 408) ≠ 0 := (fun hw => l1299 k hw s1137)
    have s232 : (v k 108 411) = 2 := Classical.byContradiction (fun hw => l232 k s1353 s1342 hw s2846)
    have s1317 : (v k 108 409) ≠ 1 := (fun hw => l1317 k hw s1299)
    have s1319 : (v k 108 409) ≠ 2 := (fun hw => l1319 k hw s1299)
    have s1322 : (v k 108 409) ≠ 3 := (fun hw => l1322 k hw s1299)
    have s1346 : (v k 108 410) = 0 := Classical.byContradiction (fun hw => l1346 k s232 hw s1194)
    have s218 : (v k 108 409) = 0 := Classical.byContradiction (fun hw => l218 k hw s1317 s1319 s1322)
    exact l1325 k s1346 s218

private theorem l2854 (k : Nat) (h : Excluded k) : ((v k 72 276) = 0) → False := by
    intro a0
    have s2849 : (v k 72 275) = 0 := Classical.byContradiction (fun hw => l2849 k h hw)
    exact l1217 k a0 s2849

private theorem l2856 (k : Nat) (h : Excluded k) : ((v k 72 277) = 1) → False := by
    intro a0
    have s2854 : (v k 72 276) ≠ 0 := (fun hw => l2854 k h hw)
    exact l1237 k a0 s2854

private theorem l2858 (k : Nat) (h : Excluded k) : ((v k 72 277) ≠ 0) → False := by
    intro a0
    have s2856 : (v k 72 277) ≠ 1 := (fun hw => l2856 k h hw)
    have s2831 : (v k 72 277) ≠ 3 := (fun hw => l2831 k hw)
    have s2830 : (v k 72 277) ≠ 2 := (fun hw => l2830 k hw)
    exact l155 k a0 s2856 s2830 s2831

private theorem l2859 (k : Nat) (h : Excluded k) : ((v k 72 278) = 0) → False := by
    intro a0
    have s2858 : (v k 72 277) = 0 := Classical.byContradiction (fun hw => l2858 k h hw)
    exact l1245 k a0 s2858

private theorem l2862 (k : Nat) : ((v k 216 841) ≠ 1) → ((v k 648 2526) ≠ 0) → ((v k 162 631) = 1) → ((v k 108 421) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s2805 : (v k 108 421) ≠ 2 := (fun hw => l2805 k hw)
    have s2804 : (v k 108 421) ≠ 3 := (fun hw => l2804 k hw)
    have s2811 : (v k 216 841) ≠ 3 := (fun hw => l2811 k hw)
    have s2812 : (v k 216 841) ≠ 2 := (fun hw => l2812 k hw)
    have s1515 : (v k 162 630) = 0 := Classical.byContradiction (fun hw => l1515 k a2 hw)
    have s1838 : (v k 324 1260) ≠ 0 := (fun hw => l1838 k hw s1515)
    have s1862 : (v k 324 1261) ≠ 3 := (fun hw => l1862 k hw s1838)
    have s1857 : (v k 324 1261) ≠ 1 := (fun hw => l1857 k hw s1838)
    have s1859 : (v k 324 1261) ≠ 2 := (fun hw => l1859 k hw s1838)
    have s603 : (v k 324 1261) = 0 := Classical.byContradiction (fun hw => l603 k hw s1857 s1859 s1862)
    have s1865 : (v k 324 1262) ≠ 0 := (fun hw => l1865 k hw s603)
    have s295 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l295 k hw a3 s2805 s2804)
    have s1880 : (v k 324 1263) ≠ 0 := (fun hw => l1880 k hw s295)
    have s1868 : (v k 324 1262) ≠ 1 := (fun hw => l1868 k hw a2)
    have s2800 : (v k 324 1263) = 1 := Classical.byContradiction (fun hw => l2800 k s1868 s1880 hw a3)
    have s2343 : (v k 648 2526) ≠ 1 := (fun hw => l2343 k hw s2800)
    have s1887 : (v k 324 1263) ≠ 2 := (fun hw => l1887 k hw s1868 a3)
    have s1726 : (v k 216 842) ≠ 0 := (fun hw => l1726 k hw s295)
    have s1733 : (v k 216 842) ≠ 2 := (fun hw => l1733 k hw a0 a3)
    have s505 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l505 k hw a0 s2812 s2811)
    have s2302 : (v k 648 2523) ≠ 0 := (fun hw => l2302 k hw s505)
    have s2319 : (v k 648 2524) ≠ 1 := (fun hw => l2319 k hw s2302 s1865)
    have s2810 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l2810 k s2302 hw a2)
    have s2334 : (v k 648 2525) ≠ 2 := (fun hw => l2334 k hw s2319)
    have s2329 : (v k 648 2525) ≠ 0 := (fun hw => l2329 k hw s2810)
    have s2356 : (v k 648 2526) ≠ 3 := (fun hw => l2356 k hw s2334 s1887 s1733)
    have s2349 : (v k 648 2526) ≠ 2 := (fun hw => l2349 k hw s2329 s1880 s1726)
    exact l897 k a1 s2343 s2349 s2356

private theorem l2863 (k : Nat) (h : Excluded k) : ((v k 108 418) = 0) → False := by
    intro a0
    have s2858 : (v k 72 277) = 0 := Classical.byContradiction (fun hw => l2858 k h hw)
    have s2814 : (v k 648 2503) ≠ 3 := (fun hw => l2814 k hw)
    have s1391 : (v k 108 417) ≠ 0 := (fun hw => l1391 k a0 hw)
    have s2834 : (v k 216 834) = 0 := Classical.byContradiction (fun hw => l2834 k s2858 hw a0)
    have s2823 : (v k 648 2502) ≠ 0 := (fun hw => l2823 k hw s1391)
    have s2839 : (v k 648 2504) = 0 := Classical.byContradiction (fun hw => l2839 k h s2834 hw)
    have s2265 : (v k 648 2503) ≠ 1 := (fun hw => l2265 k hw s2823)
    have s2267 : (v k 648 2503) ≠ 2 := (fun hw => l2267 k hw s2823)
    have s2273 : (v k 648 2503) ≠ 0 := (fun hw => l2273 k s2839 hw)
    exact l848 k s2273 s2265 s2267 s2814

private theorem l2864 (k : Nat) (h : Excluded k) : ((v k 108 419) = 1) → False := by
    intro a0
    have s2863 : (v k 108 418) ≠ 0 := (fun hw => l2863 k h hw)
    exact l1407 k a0 s2863

private theorem l2867 (k : Nat) (h : Excluded k) : ((v k 108 419) ≠ 0) → False := by
    intro a0
    have s2864 : (v k 108 419) ≠ 1 := (fun hw => l2864 k h hw)
    exact l2821 k s2864 a0

private theorem l2868 (k : Nat) (h : Excluded k) : ((v k 108 420) = 0) → False := by
    intro a0
    have s2867 : (v k 108 419) = 0 := Classical.byContradiction (fun hw => l2867 k h hw)
    exact l1415 k a0 s2867

private theorem l2869 (k : Nat) (h : Excluded k) : ((v k 216 838) = 0) → False := by
    intro a0
    have s2867 : (v k 108 419) = 0 := Classical.byContradiction (fun hw => l2867 k h hw)
    exact l1674 k a0 s2867

private theorem l2870 (k : Nat) (h : Excluded k) : ((v k 108 421) = 1) → False := by
    intro a0
    have s2868 : (v k 108 420) ≠ 0 := (fun hw => l2868 k h hw)
    exact l1435 k a0 s2868

private theorem l2874 (k : Nat) (h : Excluded k) : ((v k 216 839) ≠ 0) → False := by
    intro a0
    have s2869 : (v k 216 838) ≠ 0 := (fun hw => l2869 k h hw)
    exact l2819 k s2869 a0

private theorem l2875 (k : Nat) (h : Excluded k) : ((v k 108 421) ≠ 0) → False := by
    intro a0
    have s2870 : (v k 108 421) ≠ 1 := (fun hw => l2870 k h hw)
    have s2804 : (v k 108 421) ≠ 3 := (fun hw => l2804 k hw)
    have s2805 : (v k 108 421) ≠ 2 := (fun hw => l2805 k hw)
    exact l295 k a0 s2870 s2805 s2804

private theorem l2876 (k : Nat) (h : Excluded k) : ((v k 216 840) = 0) → False := by
    intro a0
    have s2874 : (v k 216 839) = 0 := Classical.byContradiction (fun hw => l2874 k h hw)
    exact l1697 k a0 s2874

private theorem l2877 (k : Nat) (h : Excluded k) : ((v k 432 1678) = 0) → False := by
    intro a0
    have s2874 : (v k 216 839) = 0 := Classical.byContradiction (fun hw => l2874 k h hw)
    exact l2020 k a0 s2874

private theorem l2878 (k : Nat) (h : Excluded k) : ((v k 216 842) = 0) → False := by
    intro a0
    have s2875 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l2875 k h hw)
    exact l1726 k a0 s2875

private theorem l2879 (k : Nat) (h : Excluded k) : ((v k 324 1263) = 0) → False := by
    intro a0
    have s2875 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l2875 k h hw)
    exact l1880 k a0 s2875

private theorem l2880 (k : Nat) (h : Excluded k) : ((v k 216 841) = 1) → False := by
    intro a0
    have s2876 : (v k 216 840) ≠ 0 := (fun hw => l2876 k h hw)
    exact l1717 k a0 s2876

private theorem l2881 (k : Nat) (h : Excluded k) : ((v k 432 1679) = 1) → False := by
    intro a0
    have s2877 : (v k 432 1678) ≠ 0 := (fun hw => l2877 k h hw)
    exact l2035 k a0 s2877

private theorem l2882 (k : Nat) (h : Excluded k) : ((v k 432 1679) = 2) → False := by
    intro a0
    have s2877 : (v k 432 1678) ≠ 0 := (fun hw => l2877 k h hw)
    exact l2037 k a0 s2877

private theorem l2883 (k : Nat) (h : Excluded k) : ((v k 432 1679) = 3) → False := by
    intro a0
    have s2877 : (v k 432 1678) ≠ 0 := (fun hw => l2877 k h hw)
    exact l2040 k a0 s2877

private theorem l2884 (k : Nat) (h : Excluded k) : ((v k 324 1264) = 1) → False := by
    intro a0
    have s2879 : (v k 324 1263) ≠ 0 := (fun hw => l2879 k h hw)
    have s2870 : (v k 108 421) ≠ 1 := (fun hw => l2870 k h hw)
    exact l2803 k s2879 a0 s2870

private theorem l2885 (k : Nat) (h : Excluded k) : ((v k 216 842) = 2) → False := by
    intro a0
    have s2880 : (v k 216 841) ≠ 1 := (fun hw => l2880 k h hw)
    have s2870 : (v k 108 421) ≠ 1 := (fun hw => l2870 k h hw)
    exact l1733 k a0 s2880 s2870

private theorem l2886 (k : Nat) (h : Excluded k) : ((v k 216 841) ≠ 0) → False := by
    intro a0
    have s2880 : (v k 216 841) ≠ 1 := (fun hw => l2880 k h hw)
    have s2812 : (v k 216 841) ≠ 2 := (fun hw => l2812 k hw)
    have s2811 : (v k 216 841) ≠ 3 := (fun hw => l2811 k hw)
    exact l505 k a0 s2880 s2812 s2811

private theorem l2887 (k : Nat) (h : Excluded k) : ((v k 432 1679) ≠ 0) → False := by
    intro a0
    have s2881 : (v k 432 1679) ≠ 1 := (fun hw => l2881 k h hw)
    have s2882 : (v k 432 1679) ≠ 2 := (fun hw => l2882 k h hw)
    have s2883 : (v k 432 1679) ≠ 3 := (fun hw => l2883 k h hw)
    exact l715 k a0 s2881 s2882 s2883

private theorem l2888 (k : Nat) (h : Excluded k) : ((v k 324 1265) = 3) → False := by
    intro a0
    have s2884 : (v k 324 1264) ≠ 1 := (fun hw => l2884 k h hw)
    exact l1915 k a0 s2884

private theorem l2889 (k : Nat) (h : Excluded k) : ((v k 216 842) ≠ 1) → False := by
    intro a0
    have s2885 : (v k 216 842) ≠ 2 := (fun hw => l2885 k h hw)
    have s2813 : (v k 216 842) ≠ 3 := (fun hw => l2813 k hw)
    have s2878 : (v k 216 842) ≠ 0 := (fun hw => l2878 k h hw)
    exact l512 k s2878 a0 s2885 s2813

private theorem l2890 (k : Nat) (h : Excluded k) : ((v k 432 1682) = 0) → False := by
    intro a0
    have s2886 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l2886 k h hw)
    exact l2072 k a0 s2886

private theorem l2891 (k : Nat) (h : Excluded k) : ((v k 648 2523) = 0) → False := by
    intro a0
    have s2886 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l2886 k h hw)
    exact l2302 k a0 s2886

private theorem l2892 (k : Nat) (h : Excluded k) : ((v k 432 1680) = 0) → False := by
    intro a0
    have s2887 : (v k 432 1679) = 0 := Classical.byContradiction (fun hw => l2887 k h hw)
    exact l2043 k a0 s2887

private theorem l2893 (k : Nat) (h : Excluded k) : ((v k 216 843) = 1) → False := by
    intro a0
    have s2889 : (v k 216 842) = 1 := Classical.byContradiction (fun hw => l2889 k h hw)
    exact l1741 k a0 s2889

private theorem l2894 (k : Nat) (h : Excluded k) : ((v k 432 1684) = 1) → False := by
    intro a0
    have s2889 : (v k 216 842) = 1 := Classical.byContradiction (fun hw => l2889 k h hw)
    exact l2102 k a0 s2889

private theorem l2895 (k : Nat) (h : Excluded k) : ((v k 648 2526) = 1) → False := by
    intro a0
    have s2889 : (v k 216 842) = 1 := Classical.byContradiction (fun hw => l2889 k h hw)
    exact l2344 k a0 s2889

private theorem l2896 (k : Nat) (h : Excluded k) : ((v k 432 1681) = 1) → False := by
    intro a0
    have s2892 : (v k 432 1680) ≠ 0 := (fun hw => l2892 k h hw)
    exact l2063 k a0 s2892

private theorem l2899 (k : Nat) (h : Excluded k) : ((v k 432 1685) = 2) → False := by
    intro a0
    have s2894 : (v k 432 1684) ≠ 1 := (fun hw => l2894 k h hw)
    exact l2118 k a0 s2894

private theorem l2900 (k : Nat) (h : Excluded k) : ((v k 432 1685) = 3) → False := by
    intro a0
    have s2894 : (v k 432 1684) ≠ 1 := (fun hw => l2894 k h hw)
    exact l2121 k a0 s2894

private theorem l2901 (k : Nat) (h : Excluded k) : ((v k 648 2527) = 2) → False := by
    intro a0
    have s2895 : (v k 648 2526) ≠ 1 := (fun hw => l2895 k h hw)
    exact l2362 k a0 s2895

private theorem l2902 (k : Nat) (h : Excluded k) : ((v k 648 2527) = 3) → False := by
    intro a0
    have s2895 : (v k 648 2526) ≠ 1 := (fun hw => l2895 k h hw)
    exact l2365 k a0 s2895

private theorem l2904 (k : Nat) (h : Excluded k) : ((v k 432 1682) = 2) → False := by
    intro a0
    have s2896 : (v k 432 1681) ≠ 1 := (fun hw => l2896 k h hw)
    have s2880 : (v k 216 841) ≠ 1 := (fun hw => l2880 k h hw)
    exact l2079 k a0 s2896 s2880

private theorem l2905 (k : Nat) (h : Excluded k) : ((v k 432 1682) = 3) → False := by
    intro a0
    have s2896 : (v k 432 1681) ≠ 1 := (fun hw => l2896 k h hw)
    have s2880 : (v k 216 841) ≠ 1 := (fun hw => l2880 k h hw)
    exact l2083 k a0 s2896 s2880

private theorem l2906 (k : Nat) (h : Excluded k) : ((v k 432 1682) ≠ 1) → False := by
    intro a0
    have s2905 : (v k 432 1682) ≠ 3 := (fun hw => l2905 k h hw)
    have s2890 : (v k 432 1682) ≠ 0 := (fun hw => l2890 k h hw)
    have s2904 : (v k 432 1682) ≠ 2 := (fun hw => l2904 k h hw)
    exact l736 k s2890 a0 s2904 s2905

private theorem l2907 (k : Nat) (h : Excluded k) : ((v k 432 1683) = 1) → False := by
    intro a0
    have s2906 : (v k 432 1682) = 1 := Classical.byContradiction (fun hw => l2906 k h hw)
    exact l2087 k a0 s2906

private theorem l2908 (k : Nat) (h : Excluded k) : ((v k 648 2530) = 1) → False := by
    intro a0
    have s2799 : (v k 324 1265) ≠ 2 := (fun hw => l2799 k hw)
    have s2888 : (v k 324 1265) ≠ 3 := (fun hw => l2888 k h hw)
    have s2879 : (v k 324 1263) ≠ 0 := (fun hw => l2879 k h hw)
    have s2884 : (v k 324 1264) ≠ 1 := (fun hw => l2884 k h hw)
    have s2802 : (v k 162 631) ≠ 3 := (fun hw => l2802 k hw)
    have s2801 : (v k 162 631) ≠ 2 := (fun hw => l2801 k hw)
    have s2870 : (v k 108 421) ≠ 1 := (fun hw => l2870 k h hw)
    have s2880 : (v k 216 841) ≠ 1 := (fun hw => l2880 k h hw)
    have s2893 : (v k 216 843) ≠ 1 := (fun hw => l2893 k h hw)
    have s2397 : (v k 648 2529) ≠ 1 := (fun hw => l2397 k a0 hw)
    have s2398 : (v k 324 1265) ≠ 1 := (fun hw => l2398 k a0 hw)
    have s631 : (v k 324 1265) = 0 := Classical.byContradiction (fun hw => l631 k hw s2398 s2799 s2888)
    have s1907 : (v k 324 1264) ≠ 0 := (fun hw => l1907 k s631 hw)
    have s2806 : (v k 162 632) = 0 := Classical.byContradiction (fun hw => l2806 k hw s1907 s2884 s2879)
    have s2807 : (v k 648 2528) ≠ 3 := (fun hw => l2807 k hw s1907 s2884)
    have s1523 : (v k 162 631) ≠ 0 := (fun hw => l1523 k s2806 hw)
    have s372 : (v k 162 631) = 1 := Classical.byContradiction (fun hw => l372 k s1523 hw s2801 s2802)
    have s2862 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l2862 k s2880 hw s372 s2870)
    have s2357 : (v k 648 2527) ≠ 0 := (fun hw => l2357 k hw s2862)
    have s2371 : (v k 648 2528) ≠ 1 := (fun hw => l2371 k hw s2357 s1907)
    have s2374 : (v k 648 2528) ≠ 2 := (fun hw => l2374 k hw s2357 s1907)
    have s911 : (v k 648 2528) = 0 := Classical.byContradiction (fun hw => l911 k hw s2371 s2374 s2807)
    have s2389 : (v k 648 2529) ≠ 2 := (fun hw => l2389 k hw s2371 s2893)
    have s2393 : (v k 648 2529) ≠ 3 := (fun hw => l2393 k hw s2371 s2893)
    have s2381 : (v k 648 2529) ≠ 0 := (fun hw => l2381 k hw s911)
    exact l918 k s2381 s2397 s2389 s2393

private theorem l2909 (k : Nat) : ((v k 1296 5056) ≠ 0) → ((v k 1296 5057) ≠ 0) → False := by
    intro a0 a1
    have s2774 : (v k 1296 5057) ≠ 3 := (fun hw => l2774 k hw)
    have s2659 : (v k 1296 5057) ≠ 1 := (fun hw => l2659 k hw a0)
    have s2661 : (v k 1296 5057) ≠ 2 := (fun hw => l2661 k hw a0)
    exact l1079 k a1 s2659 s2661 s2774

private theorem l2915 (k : Nat) (h : Excluded k) : ((v k 648 2526) ≠ 0) → False := by
    intro a0
    have s2870 : (v k 108 421) ≠ 1 := (fun hw => l2870 k h hw)
    have s2880 : (v k 216 841) ≠ 1 := (fun hw => l2880 k h hw)
    have s2802 : (v k 162 631) ≠ 3 := (fun hw => l2802 k hw)
    have s2801 : (v k 162 631) ≠ 2 := (fun hw => l2801 k hw)
    have s2891 : (v k 648 2523) ≠ 0 := (fun hw => l2891 k h hw)
    have s2878 : (v k 216 842) ≠ 0 := (fun hw => l2878 k h hw)
    have s2879 : (v k 324 1263) ≠ 0 := (fun hw => l2879 k h hw)
    have s2895 : (v k 648 2526) ≠ 1 := (fun hw => l2895 k h hw)
    have s2862 : (v k 162 631) ≠ 1 := (fun hw => l2862 k s2880 a0 hw s2870)
    have s372 : (v k 162 631) = 0 := Classical.byContradiction (fun hw => l372 k hw s2862 s2801 s2802)
    have s1866 : (v k 324 1262) ≠ 0 := (fun hw => l1866 k hw s372)
    have s2319 : (v k 648 2524) ≠ 1 := (fun hw => l2319 k hw s2891 s1866)
    have s2322 : (v k 648 2524) ≠ 2 := (fun hw => l2322 k hw s2891 s1866)
    have s2326 : (v k 648 2524) ≠ 3 := (fun hw => l2326 k hw s2891 s1866)
    have s883 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l883 k hw s2319 s2322 s2326)
    have s2329 : (v k 648 2525) ≠ 0 := (fun hw => l2329 k hw s883)
    have s2349 : (v k 648 2526) ≠ 2 := (fun hw => l2349 k hw s2329 s2879 s2878)
    have s2354 : (v k 648 2526) ≠ 3 := (fun hw => l2354 k hw s2329 s2879 s2878)
    exact l897 k a0 s2895 s2349 s2354

private theorem l2918 (k : Nat) (h : Excluded k) : ((v k 648 2525) = 0) → False := by
    intro a0
    have s2915 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l2915 k h hw)
    exact l2339 k s2915 a0

private theorem l2919 (k : Nat) (h : Excluded k) : ((v k 648 2527) = 0) → False := by
    intro a0
    have s2915 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l2915 k h hw)
    exact l2357 k a0 s2915

private theorem l2920 (k : Nat) (h : Excluded k) : ((v k 1296 5052) = 0) → False := by
    intro a0
    have s2915 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l2915 k h hw)
    exact l2588 k a0 s2915

private theorem l2921 (k : Nat) (h : Excluded k) : ((v k 648 2527) ≠ 1) → False := by
    intro a0
    have s2919 : (v k 648 2527) ≠ 0 := (fun hw => l2919 k h hw)
    have s2902 : (v k 648 2527) ≠ 3 := (fun hw => l2902 k h hw)
    have s2901 : (v k 648 2527) ≠ 2 := (fun hw => l2901 k h hw)
    exact l904 k s2919 a0 s2901 s2902

private theorem l2922 (k : Nat) (h : Excluded k) : ((v k 1296 5053) = 1) → False := by
    intro a0
    have s2920 : (v k 1296 5052) ≠ 0 := (fun hw => l2920 k h hw)
    exact l2607 k a0 s2920

private theorem l2923 (k : Nat) (h : Excluded k) : ((v k 1296 5053) = 2) → False := by
    intro a0
    have s2920 : (v k 1296 5052) ≠ 0 := (fun hw => l2920 k h hw)
    exact l2609 k a0 s2920

private theorem l2924 (k : Nat) (h : Excluded k) : ((v k 1296 5053) = 3) → False := by
    intro a0
    have s2920 : (v k 1296 5052) ≠ 0 := (fun hw => l2920 k h hw)
    exact l2612 k a0 s2920

private theorem l2925 (k : Nat) (h : Excluded k) : ((v k 648 2528) = 1) → False := by
    intro a0
    have s2921 : (v k 648 2527) = 1 := Classical.byContradiction (fun hw => l2921 k h hw)
    exact l2369 k a0 s2921

private theorem l2926 (k : Nat) (h : Excluded k) : ((v k 1296 5054) = 1) → False := by
    intro a0
    have s2921 : (v k 648 2527) = 1 := Classical.byContradiction (fun hw => l2921 k h hw)
    exact l2618 k a0 s2921

private theorem l2927 (k : Nat) (h : Excluded k) : ((v k 1296 5053) ≠ 0) → False := by
    intro a0
    have s2922 : (v k 1296 5053) ≠ 1 := (fun hw => l2922 k h hw)
    have s2923 : (v k 1296 5053) ≠ 2 := (fun hw => l2923 k h hw)
    have s2924 : (v k 1296 5053) ≠ 3 := (fun hw => l2924 k h hw)
    exact l1051 k a0 s2922 s2923 s2924

private theorem l2928 (k : Nat) (h : Excluded k) : ((v k 1296 5054) = 3) → False := by
    intro a0
    have s2923 : (v k 1296 5053) ≠ 2 := (fun hw => l2923 k h hw)
    have s2901 : (v k 648 2527) ≠ 2 := (fun hw => l2901 k h hw)
    exact l2628 k a0 s2923 s2901

private theorem l2929 (k : Nat) (h : Excluded k) : ((v k 1296 5054) = 0) → False := by
    intro a0
    have s2927 : (v k 1296 5053) = 0 := Classical.byContradiction (fun hw => l2927 k h hw)
    exact l2615 k a0 s2927

private theorem l2930 (k : Nat) (h : Excluded k) : ((v k 1296 5054) ≠ 2) → False := by
    intro a0
    have s2929 : (v k 1296 5054) ≠ 0 := (fun hw => l2929 k h hw)
    have s2928 : (v k 1296 5054) ≠ 3 := (fun hw => l2928 k h hw)
    have s2926 : (v k 1296 5054) ≠ 1 := (fun hw => l2926 k h hw)
    exact l1058 k s2929 s2926 a0 s2928

private theorem l2931 (k : Nat) (h : Excluded k) : ((v k 1296 5055) = 2) → False := by
    intro a0
    have s2930 : (v k 1296 5054) = 2 := Classical.byContradiction (fun hw => l2930 k h hw)
    exact l2634 k a0 s2930

private theorem l2935 (k : Nat) (h : Excluded k) : ((v k 432 1684) ≠ 0) → ((v k 1296 5050) ≠ 1) → False := by
    intro a0 a1
    have s2878 : (v k 216 842) ≠ 0 := (fun hw => l2878 k h hw)
    have s2885 : (v k 216 842) ≠ 2 := (fun hw => l2885 k h hw)
    have s2918 : (v k 648 2525) ≠ 0 := (fun hw => l2918 k h hw)
    have s2894 : (v k 432 1684) ≠ 1 := (fun hw => l2894 k h hw)
    have s2767 : (v k 1296 5052) ≠ 3 := (fun hw => l2767 k h hw)
    have s2920 : (v k 1296 5052) ≠ 0 := (fun hw => l2920 k h hw)
    have s2778 : (v k 1296 5051) ≠ 3 := (fun hw => l2778 k hw)
    have s2582 : (v k 1296 5051) ≠ 2 := (fun hw => l2582 k hw a1)
    have s2779 : (v k 432 1683) = 0 := Classical.byContradiction (fun hw => l2779 k hw s2894 s2878 a0)
    have s745 : (v k 432 1683) ≠ 2 := (fun hw => l745 k s2779 hw)
    have s2550 : (v k 1296 5049) ≠ 0 := (fun hw => l2550 k hw s2779)
    have s2112 : (v k 432 1684) ≠ 3 := (fun hw => l2112 k hw s745 s2885)
    have s2570 : (v k 1296 5050) ≠ 2 := (fun hw => l2570 k hw s2550 s2918)
    have s2574 : (v k 1296 5050) ≠ 3 := (fun hw => l2574 k hw s2550 s2918)
    have s750 : (v k 432 1684) = 2 := Classical.byContradiction (fun hw => l750 k a0 s2894 hw s2112)
    have s1030 : (v k 1296 5050) = 0 := Classical.byContradiction (fun hw => l1030 k hw a1 s2570 s2574)
    have s2596 : (v k 1296 5052) ≠ 2 := (fun hw => l2596 k hw s750)
    have s2577 : (v k 1296 5051) ≠ 0 := (fun hw => l2577 k hw s1030)
    have s1044 : (v k 1296 5052) = 1 := Classical.byContradiction (fun hw => l1044 k s2920 hw s2596 s2767)
    have s1037 : (v k 1296 5051) = 1 := Classical.byContradiction (fun hw => l1037 k s2577 hw s2582 s2778)
    exact l2590 k s1044 s1037

private theorem l2936 (k : Nat) (h : Excluded k) : ((v k 432 1685) ≠ 0) → ((v k 1296 5055) ≠ 0) → False := by
    intro a0 a1
    have s2929 : (v k 1296 5054) ≠ 0 := (fun hw => l2929 k h hw)
    have s2931 : (v k 1296 5055) ≠ 2 := (fun hw => l2931 k h hw)
    have s2640 : (v k 1296 5055) ≠ 3 := (fun hw => l2640 k hw s2929 a0)
    have s2633 : (v k 1296 5055) ≠ 1 := (fun hw => l2633 k hw s2929 a0)
    exact l1065 k a1 s2633 s2931 s2640

private theorem l2937 (k : Nat) (h : Excluded k) : ((v k 432 1684) ≠ 0) → False := by
    intro a0
    have s2894 : (v k 432 1684) ≠ 1 := (fun hw => l2894 k h hw)
    have s2878 : (v k 216 842) ≠ 0 := (fun hw => l2878 k h hw)
    have s2918 : (v k 648 2525) ≠ 0 := (fun hw => l2918 k h hw)
    have s2779 : (v k 432 1683) = 0 := Classical.byContradiction (fun hw => l2779 k hw s2894 s2878 a0)
    have s2935 : (v k 1296 5050) = 1 := Classical.byContradiction (fun hw => l2935 k h a0 hw)
    have s2550 : (v k 1296 5049) ≠ 0 := (fun hw => l2550 k hw s2779)
    exact l2567 k s2935 s2550 s2918

private theorem l2940 (k : Nat) (h : Excluded k) : ((v k 432 1683) = 0) → False := by
    intro a0
    have s2937 : (v k 432 1684) = 0 := Classical.byContradiction (fun hw => l2937 k h hw)
    exact l2099 k s2937 a0

private theorem l2941 (k : Nat) (h : Excluded k) : ((v k 432 1685) = 0) → False := by
    intro a0
    have s2937 : (v k 432 1684) = 0 := Classical.byContradiction (fun hw => l2937 k h hw)
    exact l2113 k a0 s2937

private theorem l2944 (k : Nat) (h : Excluded k) : ((v k 432 1685) ≠ 1) → False := by
    intro a0
    have s2941 : (v k 432 1685) ≠ 0 := (fun hw => l2941 k h hw)
    have s2899 : (v k 432 1685) ≠ 2 := (fun hw => l2899 k h hw)
    have s2900 : (v k 432 1685) ≠ 3 := (fun hw => l2900 k h hw)
    exact l757 k s2941 a0 s2899 s2900

private theorem l2945 (k : Nat) (h : Excluded k) : ((v k 1296 5055) ≠ 0) → False := by
    intro a0
    have s2941 : (v k 432 1685) ≠ 0 := (fun hw => l2941 k h hw)
    exact l2936 k h s2941 a0

private theorem l2947 (k : Nat) (h : Excluded k) : ((v k 1296 5056) = 0) → False := by
    intro a0
    have s2945 : (v k 1296 5055) = 0 := Classical.byContradiction (fun hw => l2945 k h hw)
    exact l2643 k a0 s2945

private theorem l2950 (k : Nat) (h : Excluded k) : ((v k 1296 5057) ≠ 0) → False := by
    intro a0
    have s2947 : (v k 1296 5056) ≠ 0 := (fun hw => l2947 k h hw)
    exact l2909 k s2947 a0

private theorem l2951 (k : Nat) (h : Excluded k) : ((v k 216 843) ≠ 0) → ((v k 432 1688) ≠ 2) → False := by
    intro a0 a1
    have s2791 : (v k 108 422) ≠ 0 := (fun hw => l2791 k hw)
    have s2893 : (v k 216 843) ≠ 1 := (fun hw => l2893 k h hw)
    have s2878 : (v k 216 842) ≠ 0 := (fun hw => l2878 k h hw)
    have s2894 : (v k 432 1684) ≠ 1 := (fun hw => l2894 k h hw)
    have s2941 : (v k 432 1685) ≠ 0 := (fun hw => l2941 k h hw)
    have s1760 : (v k 216 844) ≠ 2 := (fun hw => l1760 k hw a0 s2791)
    have s1764 : (v k 216 844) ≠ 3 := (fun hw => l1764 k hw a0 s2791)
    have s1757 : (v k 216 844) ≠ 1 := (fun hw => l1757 k hw a0 s2791)
    have s2808 : (v k 72 281) = 0 := Classical.byContradiction (fun hw => l2808 k hw s2893 s2878 a0)
    have s526 : (v k 216 844) = 0 := Classical.byContradiction (fun hw => l526 k hw s1757 s1760 s1764)
    have s1472 : (v k 144 562) ≠ 0 := (fun hw => l1472 k hw s2808)
    have s2152 : (v k 432 1688) ≠ 0 := (fun hw => l2152 k hw s526)
    have s2809 : (v k 432 1686) = 0 := Classical.byContradiction (fun hw => l2809 k s2941 s2894 s1472 a0 hw)
    have s2129 : (v k 432 1686) ≠ 1 := (fun hw => l2129 k hw s2941 a0 s1472)
    have s2141 : (v k 432 1687) ≠ 0 := (fun hw => l2141 k hw s2809)
    have s2146 : (v k 432 1687) ≠ 2 := (fun hw => l2146 k hw s2129)
    have s2772 : (v k 432 1687) = 1 := Classical.byContradiction (fun hw => l2772 k hw s2141)
    have s2164 : (v k 432 1688) ≠ 3 := (fun hw => l2164 k hw s2146 s1760)
    have s2153 : (v k 432 1688) ≠ 1 := (fun hw => l2153 k hw s2772)
    exact l778 k s2152 s2153 a1 s2164

private theorem l2952 (k : Nat) (h : Excluded k) : ((v k 648 2529) = 2) → False := by
    intro a0
    have s2925 : (v k 648 2528) ≠ 1 := (fun hw => l2925 k h hw)
    have s2893 : (v k 216 843) ≠ 1 := (fun hw => l2893 k h hw)
    exact l2389 k a0 s2925 s2893

private theorem l2953 (k : Nat) (h : Excluded k) : ((v k 648 2529) = 3) → False := by
    intro a0
    have s2925 : (v k 648 2528) ≠ 1 := (fun hw => l2925 k h hw)
    have s2893 : (v k 216 843) ≠ 1 := (fun hw => l2893 k h hw)
    exact l2393 k a0 s2925 s2893

private theorem l2955 (k : Nat) (h : Excluded k) : ((v k 432 1686) = 1) → False := by
    intro a0
    have s2944 : (v k 432 1685) = 1 := Classical.byContradiction (fun hw => l2944 k h hw)
    exact l2126 k a0 s2944

private theorem l2957 (k : Nat) (h : Excluded k) : ((v k 1296 5058) = 0) → False := by
    intro a0
    have s2950 : (v k 1296 5057) = 0 := Classical.byContradiction (fun hw => l2950 k h hw)
    exact l2667 k a0 s2950

private theorem l2959 (k : Nat) (h : Excluded k) : ((v k 432 1687) = 2) → False := by
    intro a0
    have s2955 : (v k 432 1686) ≠ 1 := (fun hw => l2955 k h hw)
    exact l2146 k a0 s2955

private theorem l2961 (k : Nat) (h : Excluded k) : ((v k 1296 5059) = 1) → False := by
    intro a0
    have s2957 : (v k 1296 5058) ≠ 0 := (fun hw => l2957 k h hw)
    exact l2687 k a0 s2957

private theorem l2964 (k : Nat) (h : Excluded k) : ((v k 1296 5060) ≠ 1) → False := by
    intro a0
    have s2957 : (v k 1296 5058) ≠ 0 := (fun hw => l2957 k h hw)
    have s2908 : (v k 648 2530) ≠ 1 := (fun hw => l2908 k h hw)
    exact l2798 k s2908 s2957 a0

private theorem l2966 (k : Nat) (h : Excluded k) : ((v k 1296 5060) = 2) → False := by
    intro a0
    have s2961 : (v k 1296 5059) ≠ 1 := (fun hw => l2961 k h hw)
    have s2908 : (v k 648 2530) ≠ 1 := (fun hw => l2908 k h hw)
    exact l2703 k a0 s2961 s2908

private theorem l2968 (k : Nat) (h : Excluded k) : ((v k 1296 5060) = 0) → False := by
    intro a0
    have s2964 : (v k 1296 5060) = 1 := Classical.byContradiction (fun hw => l2964 k h hw)
    exact l1101 k a0 s2964

private theorem l2969 (k : Nat) (h : Excluded k) : ((v k 1296 5061) = 3) → False := by
    intro a0
    have s2966 : (v k 1296 5060) ≠ 2 := (fun hw => l2966 k h hw)
    have s2959 : (v k 432 1687) ≠ 2 := (fun hw => l2959 k h hw)
    exact l2722 k a0 s2966 s2959

private theorem l2971 (k : Nat) (h : Excluded k) : ((v k 432 1683) = 3) → False := by
    intro a0
    have s2890 : (v k 432 1682) ≠ 0 := (fun hw => l2890 k h hw)
    have s2904 : (v k 432 1682) ≠ 2 := (fun hw => l2904 k h hw)
    have s2096 : (v k 144 561) = 0 := Classical.byContradiction (fun hw => l2096 k a0 s2890 hw)
    have s2098 : (v k 144 561) = 2 := Classical.byContradiction (fun hw => l2098 k a0 s2904 hw)
    exact l332 k s2096 s2098

private theorem l2972 (k : Nat) (h : Excluded k) : ((v k 432 1683) ≠ 2) → False := by
    intro a0
    have s2971 : (v k 432 1683) ≠ 3 := (fun hw => l2971 k h hw)
    have s2907 : (v k 432 1683) ≠ 1 := (fun hw => l2907 k h hw)
    have s2940 : (v k 432 1683) ≠ 0 := (fun hw => l2940 k h hw)
    exact l743 k s2940 s2907 a0 s2971

private theorem l2974 (k : Nat) (h : Excluded k) : ((v k 144 561) ≠ 0) → False := by
    intro a0
    have s2972 : (v k 432 1683) = 2 := Classical.byContradiction (fun hw => l2972 k h hw)
    have s2890 : (v k 432 1682) ≠ 0 := (fun hw => l2890 k h hw)
    exact l2092 k s2972 s2890 a0

private theorem l2979 (k : Nat) (h : Excluded k) : ((v k 48 187) = 0) → False := by
    intro a0
    have s2974 : (v k 144 561) = 0 := Classical.byContradiction (fun hw => l2974 k h hw)
    exact l1458 k s2974 a0

private theorem l2980 (k : Nat) (h : Excluded k) : ((v k 144 562) = 0) → False := by
    intro a0
    have s2974 : (v k 144 561) = 0 := Classical.byContradiction (fun hw => l2974 k h hw)
    exact l1471 k a0 s2974

private theorem l2982 (k : Nat) : ((v k 72 281) = 2) → False := by
    intro a0
    have s1291 : (v k 72 280) = 0 := Classical.byContradiction (fun hw => l1291 k a0 hw)
    have s1292 : (v k 72 280) = 1 := Classical.byContradiction (fun hw => l1292 k a0 hw)
    exact l177 k s1291 s1292

private theorem l2984 (k : Nat) : ((v k 72 281) = 3) → False := by
    intro a0
    have s1294 : (v k 72 280) = 0 := Classical.byContradiction (fun hw => l1294 k a0 hw)
    have s1296 : (v k 72 280) = 2 := Classical.byContradiction (fun hw => l1296 k a0 hw)
    exact l178 k s1294 s1296

private theorem l2987 (k : Nat) (h : Excluded k) : ((v k 48 186) ≠ 0) → False := by
    intro a0
    have s2979 : (v k 48 187) ≠ 0 := (fun hw => l2979 k h hw)
    have s1165 : (v k 48 187) ≠ 1 := (fun hw => l1165 k hw a0)
    have s1167 : (v k 48 187) ≠ 2 := (fun hw => l1167 k hw a0)
    have s1170 : (v k 48 187) ≠ 3 := (fun hw => l1170 k hw a0)
    exact l71 k s2979 s1165 s1167 s1170

private theorem l2992 (k : Nat) (h : Excluded k) : ((v k 24 93) = 0) → False := by
    intro a0
    have s2987 : (v k 48 186) = 0 := Classical.byContradiction (fun hw => l2987 k h hw)
    exact l1146 k s2987 a0

private theorem l2996 (k : Nat) (h : Excluded k) : ((v k 72 279) = 2) → False := by
    intro a0
    have s2992 : (v k 24 93) ≠ 0 := (fun hw => l2992 k h hw)
    have s2859 : (v k 72 278) ≠ 0 := (fun hw => l2859 k h hw)
    exact l1266 k a0 s2859 s2992

private theorem l2997 (k : Nat) (h : Excluded k) : ((v k 72 279) = 3) → False := by
    intro a0
    have s2992 : (v k 24 93) ≠ 0 := (fun hw => l2992 k h hw)
    have s2859 : (v k 72 278) ≠ 0 := (fun hw => l2859 k h hw)
    exact l1270 k a0 s2859 s2992

private theorem l2998 (k : Nat) (h : Excluded k) : ((v k 72 279) = 1) → False := by
    intro a0
    have s2992 : (v k 24 93) ≠ 0 := (fun hw => l2992 k h hw)
    have s2859 : (v k 72 278) ≠ 0 := (fun hw => l2859 k h hw)
    exact l1263 k a0 s2859 s2992

private theorem l3000 (k : Nat) (h : Excluded k) : ((v k 72 279) ≠ 0) → False := by
    intro a0
    have s2997 : (v k 72 279) ≠ 3 := (fun hw => l2997 k h hw)
    have s2996 : (v k 72 279) ≠ 2 := (fun hw => l2996 k h hw)
    have s2998 : (v k 72 279) ≠ 1 := (fun hw => l2998 k h hw)
    exact l169 k a0 s2998 s2996 s2997

private theorem l3001 (k : Nat) (h : Excluded k) : ((v k 1296 5061) = 1) → False := by
    intro a0
    have s2964 : (v k 1296 5060) = 1 := Classical.byContradiction (fun hw => l2964 k h hw)
    exact l2711 k a0 s2964

private theorem l3003 (k : Nat) (h : Excluded k) : ((v k 72 280) = 0) → False := by
    intro a0
    have s3000 : (v k 72 279) = 0 := Classical.byContradiction (fun hw => l3000 k h hw)
    exact l1273 k a0 s3000

private theorem l3004 (k : Nat) (h : Excluded k) : ((v k 72 281) = 1) → False := by
    intro a0
    have s3003 : (v k 72 280) ≠ 0 := (fun hw => l3003 k h hw)
    exact l1289 k a0 s3003

private theorem l3006 (k : Nat) (h : Excluded k) : ((v k 72 281) ≠ 0) → False := by
    intro a0
    have s3004 : (v k 72 281) ≠ 1 := (fun hw => l3004 k h hw)
    have s2982 : (v k 72 281) ≠ 2 := (fun hw => l2982 k hw)
    have s2984 : (v k 72 281) ≠ 3 := (fun hw => l2984 k hw)
    exact l183 k a0 s3004 s2982 s2984

private theorem l3008 (k : Nat) (h : Excluded k) : ((v k 216 843) = 0) → False := by
    intro a0
    have s3006 : (v k 72 281) = 0 := Classical.byContradiction (fun hw => l3006 k h hw)
    exact l1740 k a0 s3006

private theorem l3009 (k : Nat) (h : Excluded k) : ((v k 216 844) = 2) → False := by
    intro a0
    have s3008 : (v k 216 843) ≠ 0 := (fun hw => l3008 k h hw)
    have s2791 : (v k 108 422) ≠ 0 := (fun hw => l2791 k hw)
    exact l1760 k a0 s3008 s2791

private theorem l3010 (k : Nat) (h : Excluded k) : ((v k 216 844) = 3) → False := by
    intro a0
    have s3008 : (v k 216 843) ≠ 0 := (fun hw => l3008 k h hw)
    have s2791 : (v k 108 422) ≠ 0 := (fun hw => l2791 k hw)
    exact l1764 k a0 s3008 s2791

private theorem l3011 (k : Nat) (h : Excluded k) : ((v k 216 844) = 1) → False := by
    intro a0
    have s3008 : (v k 216 843) ≠ 0 := (fun hw => l3008 k h hw)
    have s2791 : (v k 108 422) ≠ 0 := (fun hw => l2791 k hw)
    exact l1757 k a0 s3008 s2791

private theorem l3012 (k : Nat) (h : Excluded k) : ((v k 432 1688) ≠ 2) → False := by
    intro a0
    have s3008 : (v k 216 843) ≠ 0 := (fun hw => l3008 k h hw)
    exact l2951 k h s3008 a0

private theorem l3013 (k : Nat) (h : Excluded k) : ((v k 432 1686) ≠ 0) → False := by
    intro a0
    have s3008 : (v k 216 843) ≠ 0 := (fun hw => l3008 k h hw)
    have s2894 : (v k 432 1684) ≠ 1 := (fun hw => l2894 k h hw)
    have s2980 : (v k 144 562) ≠ 0 := (fun hw => l2980 k h hw)
    have s2941 : (v k 432 1685) ≠ 0 := (fun hw => l2941 k h hw)
    exact l2809 k s2941 s2894 s2980 s3008 a0

private theorem l3018 (k : Nat) (h : Excluded k) : ((v k 216 844) ≠ 0) → False := by
    intro a0
    have s3010 : (v k 216 844) ≠ 3 := (fun hw => l3010 k h hw)
    have s3011 : (v k 216 844) ≠ 1 := (fun hw => l3011 k h hw)
    have s3009 : (v k 216 844) ≠ 2 := (fun hw => l3009 k h hw)
    exact l526 k a0 s3011 s3009 s3010

private theorem l3022 (k : Nat) (h : Excluded k) : ((v k 1296 5064) = 2) → False := by
    intro a0
    have s3012 : (v k 432 1688) = 2 := Classical.byContradiction (fun hw => l3012 k h hw)
    exact l2756 k a0 s3012

private theorem l3023 (k : Nat) (h : Excluded k) : ((v k 432 1687) = 0) → False := by
    intro a0
    have s3013 : (v k 432 1686) = 0 := Classical.byContradiction (fun hw => l3013 k h hw)
    exact l2141 k a0 s3013

private theorem l3025 (k : Nat) (h : Excluded k) : ((v k 648 2532) = 0) → False := by
    intro a0
    have s3018 : (v k 216 844) = 0 := Classical.byContradiction (fun hw => l3018 k h hw)
    exact l2421 k a0 s3018

private theorem l3026 (k : Nat) (h : Excluded k) : ((v k 1296 5061) = 2) → False := by
    intro a0
    have s3023 : (v k 432 1687) ≠ 0 := (fun hw => l3023 k h hw)
    have s2968 : (v k 1296 5060) ≠ 0 := (fun hw => l2968 k h hw)
    exact l2716 k a0 s2968 s3023

private theorem l3027 (k : Nat) (h : Excluded k) : ((v k 1296 5061) ≠ 0) → False := by
    intro a0
    have s3026 : (v k 1296 5061) ≠ 2 := (fun hw => l3026 k h hw)
    have s2969 : (v k 1296 5061) ≠ 3 := (fun hw => l2969 k h hw)
    have s3001 : (v k 1296 5061) ≠ 1 := (fun hw => l3001 k h hw)
    exact l1107 k a0 s3001 s3026 s2969

private theorem l3029 (k : Nat) (h : Excluded k) : ((v k 1296 5062) = 0) → False := by
    intro a0
    have s3027 : (v k 1296 5061) = 0 := Classical.byContradiction (fun hw => l3027 k h hw)
    exact l2723 k a0 s3027

private theorem l3030 (k : Nat) (h : Excluded k) : ((v k 1296 5063) = 1) → False := by
    intro a0
    have s3029 : (v k 1296 5062) ≠ 0 := (fun hw => l3029 k h hw)
    exact l2739 k a0 s3029

private theorem l3031 (k : Nat) (h : Excluded k) : ((v k 1296 5063) = 2) → False := by
    intro a0
    have s3029 : (v k 1296 5062) ≠ 0 := (fun hw => l3029 k h hw)
    exact l2741 k a0 s3029

private theorem l3032 (k : Nat) (h : Excluded k) : ((v k 1296 5063) ≠ 0) → False := by
    intro a0
    have s3030 : (v k 1296 5063) ≠ 1 := (fun hw => l3030 k h hw)
    have s3031 : (v k 1296 5063) ≠ 2 := (fun hw => l3031 k h hw)
    have s2769 : (v k 1296 5063) ≠ 3 := (fun hw => l2769 k hw)
    exact l1121 k a0 s3030 s3031 s2769

private theorem l3033 (k : Nat) (h : Excluded k) : ((v k 1296 5064) = 0) → False := by
    intro a0
    have s3032 : (v k 1296 5063) = 0 := Classical.byContradiction (fun hw => l3032 k h hw)
    exact l2747 k a0 s3032

private theorem l3034 (k : Nat) (h : Excluded k) : ((v k 1296 5064) ≠ 1) → False := by
    intro a0
    have s3033 : (v k 1296 5064) ≠ 0 := (fun hw => l3033 k h hw)
    have s3022 : (v k 1296 5064) ≠ 2 := (fun hw => l3022 k h hw)
    have s2768 : (v k 1296 5064) ≠ 3 := (fun hw => l2768 k h hw)
    exact l1128 k s3033 a0 s3022 s2768

private theorem l3035 (k : Nat) (h : Excluded k) : ((v k 648 2532) = 1) → False := by
    intro a0
    have s3034 : (v k 1296 5064) = 1 := Classical.byContradiction (fun hw => l3034 k h hw)
    exact l2751 k s3034 a0

private theorem l3036 (k : Nat) (h : Excluded k) : ((v k 324 1266) ≠ 1) → ((v k 648 2531) ≠ 1) → False := by
    intro a0 a1
    have s3025 : (v k 648 2532) ≠ 0 := (fun hw => l3025 k h hw)
    have s3035 : (v k 648 2532) ≠ 1 := (fun hw => l3035 k h hw)
    have s3011 : (v k 216 844) ≠ 1 := (fun hw => l3011 k h hw)
    have s2435 : (v k 648 2532) ≠ 3 := (fun hw => l2435 k hw a1 a0 s3011)
    have s2430 : (v k 648 2532) ≠ 2 := (fun hw => l2430 k hw a1 a0 s3011)
    exact l939 k s3025 s3035 s2430 s2435

private theorem l3037 (k : Nat) (h : Excluded k) : ((v k 324 1264) ≠ 0) → False := by
    intro a0
    have s2879 : (v k 324 1263) ≠ 0 := (fun hw => l2879 k h hw)
    have s2884 : (v k 324 1264) ≠ 1 := (fun hw => l2884 k h hw)
    have s2799 : (v k 324 1265) ≠ 2 := (fun hw => l2799 k hw)
    have s2888 : (v k 324 1265) ≠ 3 := (fun hw => l2888 k h hw)
    have s2802 : (v k 162 631) ≠ 3 := (fun hw => l2802 k hw)
    have s2801 : (v k 162 631) ≠ 2 := (fun hw => l2801 k hw)
    have s2870 : (v k 108 421) ≠ 1 := (fun hw => l2870 k h hw)
    have s2791 : (v k 108 422) ≠ 0 := (fun hw => l2791 k hw)
    have s1909 : (v k 324 1265) ≠ 1 := (fun hw => l1909 k hw a0)
    have s2806 : (v k 162 632) = 0 := Classical.byContradiction (fun hw => l2806 k hw a0 s2884 s2879)
    have s631 : (v k 324 1265) = 0 := Classical.byContradiction (fun hw => l631 k hw s1909 s2799 s2888)
    have s1523 : (v k 162 631) ≠ 0 := (fun hw => l1523 k s2806 hw)
    have s2396 : (v k 648 2530) ≠ 0 := (fun hw => l2396 k hw s631)
    have s372 : (v k 162 631) = 1 := Classical.byContradiction (fun hw => l372 k s1523 hw s2801 s2802)
    have s2411 : (v k 648 2531) ≠ 1 := (fun hw => l2411 k hw s2396)
    have s1515 : (v k 162 630) = 0 := Classical.byContradiction (fun hw => l1515 k s372 hw)
    have s1497 : (v k 54 210) ≠ 0 := (fun hw => l1497 k s1515 hw)
    have s1185 : (v k 54 211) ≠ 1 := (fun hw => l1185 k hw s1497)
    have s1451 : (v k 108 422) ≠ 2 := (fun hw => l1451 k hw s2870 s1185)
    have s1455 : (v k 108 422) ≠ 3 := (fun hw => l1455 k hw s2870 s1185)
    have s302 : (v k 108 422) = 1 := Classical.byContradiction (fun hw => l302 k s2791 hw s1451 s1455)
    have s1922 : (v k 324 1266) ≠ 1 := (fun hw => l1922 k hw s302)
    exact l3036 k h s1922 s2411

private theorem l3041 (k : Nat) (h : Excluded k) : ((v k 324 1265) = 0) → False := by
    intro a0
    have s3037 : (v k 324 1264) = 0 := Classical.byContradiction (fun hw => l3037 k h hw)
    exact l1907 k a0 s3037

private theorem l3042 (k : Nat) (h : Excluded k) : ((v k 648 2528) = 0) → False := by
    intro a0
    have s3037 : (v k 324 1264) = 0 := Classical.byContradiction (fun hw => l3037 k h hw)
    exact l2368 k a0 s3037

private theorem l3044 (k : Nat) (h : Excluded k) : ((v k 324 1265) ≠ 1) → False := by
    intro a0
    have s3041 : (v k 324 1265) ≠ 0 := (fun hw => l3041 k h hw)
    have s2888 : (v k 324 1265) ≠ 3 := (fun hw => l2888 k h hw)
    have s2799 : (v k 324 1265) ≠ 2 := (fun hw => l2799 k hw)
    exact l631 k s3041 a0 s2799 s2888

private theorem l3045 (k : Nat) (h : Excluded k) : ((v k 648 2529) = 1) → False := by
    intro a0
    have s3042 : (v k 648 2528) ≠ 0 := (fun hw => l3042 k h hw)
    have s3008 : (v k 216 843) ≠ 0 := (fun hw => l3008 k h hw)
    exact l2385 k a0 s3042 s3008

private theorem l3047 (k : Nat) (h : Excluded k) : ((v k 324 1266) = 1) → False := by
    intro a0
    have s3044 : (v k 324 1265) = 1 := Classical.byContradiction (fun hw => l3044 k h hw)
    exact l1920 k a0 s3044

private theorem l3049 (k : Nat) (h : Excluded k) : ((v k 648 2529) ≠ 0) → False := by
    intro a0
    have s3045 : (v k 648 2529) ≠ 1 := (fun hw => l3045 k h hw)
    have s2953 : (v k 648 2529) ≠ 3 := (fun hw => l2953 k h hw)
    have s2952 : (v k 648 2529) ≠ 2 := (fun hw => l2952 k h hw)
    exact l918 k a0 s3045 s2952 s2953

private theorem l3050 (k : Nat) (h : Excluded k) : ((v k 648 2531) ≠ 1) → False := by
    intro a0
    have s3047 : (v k 324 1266) ≠ 1 := (fun hw => l3047 k h hw)
    exact l3036 k h s3047 a0

private theorem l3052 (k : Nat) (h : Excluded k) : ((v k 648 2530) = 0) → False := by
    intro a0
    have s3049 : (v k 648 2529) = 0 := Classical.byContradiction (fun hw => l3049 k h hw)
    exact l2395 k a0 s3049

private theorem l3055 (k : Nat) (h : Excluded k) : False := by
    have s3050 : (v k 648 2531) = 1 := Classical.byContradiction (fun hw => l3050 k h hw)
    have s3052 : (v k 648 2530) ≠ 0 := (fun hw => l3052 k h hw)
    exact l2411 k s3050 s3052

end W09

/-- A certified window for indices in [4884,4956), modulo translation by 1296. -/

theorem window09 (k n : Nat) (lo : 1296*k+4884 ≤ n) (hi : n < 1296*k+4956) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W09.l3055 k
  exact ⟨avoid 4956 (by omega) (by omega),
    avoid 5010 (by omega) (by omega),
    avoid 5052 (by omega) (by omega),
    avoid 5064 (by omega) (by omega)⟩

end IMark

end NHLocal
