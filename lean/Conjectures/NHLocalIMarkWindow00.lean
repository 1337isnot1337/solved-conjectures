import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow00

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow00.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W00

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4044 ≠ 3 ∧ v k 1296 4056 ≠ 3 ∧ v k 1296 4074 ≠ 3 ∧ v k 1296 4092 ≠ 3 ∧ v k 1296 4110 ≠ 3

private theorem l15 (k : Nat) : ((v k 6 19) ≠ 0) → ((v k 6 19) ≠ 1) → ((v k 6 19) ≠ 2) → ((v k 6 19) ≠ 3) → False := allVals (v k 6 19)

private theorem l31 (k : Nat) : ((v k 12 36) = 0) → ((v k 12 36) = 2) → False := distinct02 (v k 12 36)

private theorem l36 (k : Nat) : ((v k 12 37) ≠ 0) → ((v k 12 37) ≠ 1) → ((v k 12 37) ≠ 2) → ((v k 12 37) ≠ 3) → False := allVals (v k 12 37)

private theorem l44 (k : Nat) : ((v k 18 56) = 0) → ((v k 18 56) = 1) → False := distinct01 (v k 18 56)

private theorem l45 (k : Nat) : ((v k 18 56) = 0) → ((v k 18 56) = 2) → False := distinct02 (v k 18 56)

private theorem l89 (k : Nat) : ((v k 36 111) = 1) → ((v k 36 111) = 2) → False := distinct12 (v k 36 111)

private theorem l92 (k : Nat) : ((v k 36 112) ≠ 0) → ((v k 36 112) ≠ 1) → ((v k 36 112) ≠ 2) → ((v k 36 112) ≠ 3) → False := allVals (v k 36 112)

private theorem l93 (k : Nat) : ((v k 36 112) = 0) → ((v k 36 112) = 1) → False := distinct01 (v k 36 112)

private theorem l94 (k : Nat) : ((v k 36 112) = 0) → ((v k 36 112) = 2) → False := distinct02 (v k 36 112)

private theorem l99 (k : Nat) : ((v k 36 113) ≠ 0) → ((v k 36 113) ≠ 1) → ((v k 36 113) ≠ 2) → ((v k 36 113) ≠ 3) → False := allVals (v k 36 113)

private theorem l127 (k : Nat) : ((v k 54 167) ≠ 0) → ((v k 54 167) ≠ 1) → ((v k 54 167) ≠ 2) → ((v k 54 167) ≠ 3) → False := allVals (v k 54 167)

private theorem l135 (k : Nat) : ((v k 54 168) = 0) → ((v k 54 168) = 1) → False := distinct01 (v k 54 168)

private theorem l136 (k : Nat) : ((v k 54 168) = 0) → ((v k 54 168) = 2) → False := distinct02 (v k 54 168)

private theorem l141 (k : Nat) : ((v k 54 169) ≠ 0) → ((v k 54 169) ≠ 1) → ((v k 54 169) ≠ 2) → ((v k 54 169) ≠ 3) → False := allVals (v k 54 169)

private theorem l155 (k : Nat) : ((v k 54 171) ≠ 0) → ((v k 54 171) ≠ 1) → ((v k 54 171) ≠ 2) → ((v k 54 171) ≠ 3) → False := allVals (v k 54 171)

private theorem l170 (k : Nat) : ((v k 72 225) = 0) → ((v k 72 225) = 1) → False := distinct01 (v k 72 225)

private theorem l171 (k : Nat) : ((v k 72 225) = 0) → ((v k 72 225) = 2) → False := distinct02 (v k 72 225)

private theorem l176 (k : Nat) : ((v k 72 226) ≠ 0) → ((v k 72 226) ≠ 1) → ((v k 72 226) ≠ 2) → ((v k 72 226) ≠ 3) → False := allVals (v k 72 226)

private theorem l178 (k : Nat) : ((v k 72 226) = 0) → ((v k 72 226) = 2) → False := distinct02 (v k 72 226)

private theorem l183 (k : Nat) : ((v k 72 227) ≠ 0) → ((v k 72 227) ≠ 1) → ((v k 72 227) ≠ 2) → ((v k 72 227) ≠ 3) → False := allVals (v k 72 227)

private theorem l219 (k : Nat) : ((v k 108 332) = 0) → ((v k 108 332) = 1) → False := distinct01 (v k 108 332)

private theorem l220 (k : Nat) : ((v k 108 332) = 0) → ((v k 108 332) = 2) → False := distinct02 (v k 108 332)

private theorem l225 (k : Nat) : ((v k 108 333) ≠ 0) → ((v k 108 333) ≠ 1) → ((v k 108 333) ≠ 2) → ((v k 108 333) ≠ 3) → False := allVals (v k 108 333)

private theorem l233 (k : Nat) : ((v k 108 334) = 0) → ((v k 108 334) = 1) → False := distinct01 (v k 108 334)

private theorem l234 (k : Nat) : ((v k 108 334) = 0) → ((v k 108 334) = 2) → False := distinct02 (v k 108 334)

private theorem l239 (k : Nat) : ((v k 108 335) ≠ 0) → ((v k 108 335) ≠ 1) → ((v k 108 335) ≠ 2) → ((v k 108 335) ≠ 3) → False := allVals (v k 108 335)

private theorem l246 (k : Nat) : ((v k 108 336) ≠ 0) → ((v k 108 336) ≠ 1) → ((v k 108 336) ≠ 2) → ((v k 108 336) ≠ 3) → False := allVals (v k 108 336)

private theorem l253 (k : Nat) : ((v k 108 337) ≠ 0) → ((v k 108 337) ≠ 1) → ((v k 108 337) ≠ 2) → ((v k 108 337) ≠ 3) → False := allVals (v k 108 337)

private theorem l260 (k : Nat) : ((v k 108 338) ≠ 0) → ((v k 108 338) ≠ 1) → ((v k 108 338) ≠ 2) → ((v k 108 338) ≠ 3) → False := allVals (v k 108 338)

private theorem l267 (k : Nat) : ((v k 108 339) ≠ 0) → ((v k 108 339) ≠ 1) → ((v k 108 339) ≠ 2) → ((v k 108 339) ≠ 3) → False := allVals (v k 108 339)

private theorem l269 (k : Nat) : ((v k 108 339) = 0) → ((v k 108 339) = 2) → False := distinct02 (v k 108 339)

private theorem l274 (k : Nat) : ((v k 108 340) ≠ 0) → ((v k 108 340) ≠ 1) → ((v k 108 340) ≠ 2) → ((v k 108 340) ≠ 3) → False := allVals (v k 108 340)

private theorem l281 (k : Nat) : ((v k 108 341) ≠ 0) → ((v k 108 341) ≠ 1) → ((v k 108 341) ≠ 2) → ((v k 108 341) ≠ 3) → False := allVals (v k 108 341)

private theorem l282 (k : Nat) : ((v k 108 341) = 0) → ((v k 108 341) = 1) → False := distinct01 (v k 108 341)

private theorem l304 (k : Nat) : ((v k 144 450) = 0) → ((v k 144 450) = 2) → False := distinct02 (v k 144 450)

private theorem l344 (k : Nat) : ((v k 162 505) ≠ 0) → ((v k 162 505) ≠ 1) → ((v k 162 505) ≠ 2) → ((v k 162 505) ≠ 3) → False := allVals (v k 162 505)

private theorem l358 (k : Nat) : ((v k 162 507) ≠ 0) → ((v k 162 507) ≠ 1) → ((v k 162 507) ≠ 2) → ((v k 162 507) ≠ 3) → False := allVals (v k 162 507)

private theorem l366 (k : Nat) : ((v k 162 510) = 0) → ((v k 162 510) = 1) → False := distinct01 (v k 162 510)

private theorem l372 (k : Nat) : ((v k 162 511) ≠ 0) → ((v k 162 511) ≠ 1) → ((v k 162 511) ≠ 2) → ((v k 162 511) ≠ 3) → False := allVals (v k 162 511)

private theorem l402 (k : Nat) : ((v k 216 670) = 0) → ((v k 216 670) = 2) → False := distinct02 (v k 216 670)

private theorem l407 (k : Nat) : ((v k 216 671) ≠ 0) → ((v k 216 671) ≠ 1) → ((v k 216 671) ≠ 2) → ((v k 216 671) ≠ 3) → False := allVals (v k 216 671)

private theorem l421 (k : Nat) : ((v k 216 673) ≠ 0) → ((v k 216 673) ≠ 1) → ((v k 216 673) ≠ 2) → ((v k 216 673) ≠ 3) → False := allVals (v k 216 673)

private theorem l428 (k : Nat) : ((v k 216 674) ≠ 0) → ((v k 216 674) ≠ 1) → ((v k 216 674) ≠ 2) → ((v k 216 674) ≠ 3) → False := allVals (v k 216 674)

private theorem l435 (k : Nat) : ((v k 216 675) ≠ 0) → ((v k 216 675) ≠ 1) → ((v k 216 675) ≠ 2) → ((v k 216 675) ≠ 3) → False := allVals (v k 216 675)

private theorem l436 (k : Nat) : ((v k 216 675) = 0) → ((v k 216 675) = 1) → False := distinct01 (v k 216 675)

private theorem l442 (k : Nat) : ((v k 216 676) ≠ 0) → ((v k 216 676) ≠ 1) → ((v k 216 676) ≠ 2) → ((v k 216 676) ≠ 3) → False := allVals (v k 216 676)

private theorem l449 (k : Nat) : ((v k 216 677) ≠ 0) → ((v k 216 677) ≠ 1) → ((v k 216 677) ≠ 2) → ((v k 216 677) ≠ 3) → False := allVals (v k 216 677)

private theorem l450 (k : Nat) : ((v k 216 677) = 0) → ((v k 216 677) = 1) → False := distinct01 (v k 216 677)

private theorem l453 (k : Nat) : ((v k 216 677) = 1) → ((v k 216 677) = 2) → False := distinct12 (v k 216 677)

private theorem l456 (k : Nat) : ((v k 216 678) ≠ 0) → ((v k 216 678) ≠ 1) → ((v k 216 678) ≠ 2) → ((v k 216 678) ≠ 3) → False := allVals (v k 216 678)

private theorem l463 (k : Nat) : ((v k 216 679) ≠ 0) → ((v k 216 679) ≠ 1) → ((v k 216 679) ≠ 2) → ((v k 216 679) ≠ 3) → False := allVals (v k 216 679)

private theorem l477 (k : Nat) : ((v k 216 681) ≠ 0) → ((v k 216 681) ≠ 1) → ((v k 216 681) ≠ 2) → ((v k 216 681) ≠ 3) → False := allVals (v k 216 681)

private theorem l484 (k : Nat) : ((v k 216 682) ≠ 0) → ((v k 216 682) ≠ 1) → ((v k 216 682) ≠ 2) → ((v k 216 682) ≠ 3) → False := allVals (v k 216 682)

private theorem l491 (k : Nat) : ((v k 216 683) ≠ 0) → ((v k 216 683) ≠ 1) → ((v k 216 683) ≠ 2) → ((v k 216 683) ≠ 3) → False := allVals (v k 216 683)

private theorem l498 (k : Nat) : ((v k 216 684) ≠ 0) → ((v k 216 684) ≠ 1) → ((v k 216 684) ≠ 2) → ((v k 216 684) ≠ 3) → False := allVals (v k 216 684)

private theorem l499 (k : Nat) : ((v k 216 684) = 0) → ((v k 216 684) = 1) → False := distinct01 (v k 216 684)

private theorem l500 (k : Nat) : ((v k 216 684) = 0) → ((v k 216 684) = 2) → False := distinct02 (v k 216 684)

private theorem l505 (k : Nat) : ((v k 216 685) ≠ 0) → ((v k 216 685) ≠ 1) → ((v k 216 685) ≠ 2) → ((v k 216 685) ≠ 3) → False := allVals (v k 216 685)

private theorem l526 (k : Nat) : ((v k 324 1009) ≠ 0) → ((v k 324 1009) ≠ 1) → ((v k 324 1009) ≠ 2) → ((v k 324 1009) ≠ 3) → False := allVals (v k 324 1009)

private theorem l547 (k : Nat) : ((v k 324 1012) ≠ 0) → ((v k 324 1012) ≠ 1) → ((v k 324 1012) ≠ 2) → ((v k 324 1012) ≠ 3) → False := allVals (v k 324 1012)

private theorem l548 (k : Nat) : ((v k 324 1012) = 0) → ((v k 324 1012) = 1) → False := distinct01 (v k 324 1012)

private theorem l554 (k : Nat) : ((v k 324 1013) ≠ 0) → ((v k 324 1013) ≠ 1) → ((v k 324 1013) ≠ 2) → ((v k 324 1013) ≠ 3) → False := allVals (v k 324 1013)

private theorem l561 (k : Nat) : ((v k 324 1014) ≠ 0) → ((v k 324 1014) ≠ 1) → ((v k 324 1014) ≠ 2) → ((v k 324 1014) ≠ 3) → False := allVals (v k 324 1014)

private theorem l596 (k : Nat) : ((v k 324 1021) ≠ 0) → ((v k 324 1021) ≠ 1) → ((v k 324 1021) ≠ 2) → ((v k 324 1021) ≠ 3) → False := allVals (v k 324 1021)

private theorem l610 (k : Nat) : ((v k 324 1023) ≠ 0) → ((v k 324 1023) ≠ 1) → ((v k 324 1023) ≠ 2) → ((v k 324 1023) ≠ 3) → False := allVals (v k 324 1023)

private theorem l624 (k : Nat) : ((v k 324 1025) ≠ 0) → ((v k 324 1025) ≠ 1) → ((v k 324 1025) ≠ 2) → ((v k 324 1025) ≠ 3) → False := allVals (v k 324 1025)

private theorem l638 (k : Nat) : ((v k 324 1027) ≠ 0) → ((v k 324 1027) ≠ 1) → ((v k 324 1027) ≠ 2) → ((v k 324 1027) ≠ 3) → False := allVals (v k 324 1027)

private theorem l647 (k : Nat) : ((v k 432 1347) = 0) → ((v k 432 1347) = 2) → False := distinct02 (v k 432 1347)

private theorem l652 (k : Nat) : ((v k 432 1348) ≠ 0) → ((v k 432 1348) ≠ 1) → ((v k 432 1348) ≠ 2) → ((v k 432 1348) ≠ 3) → False := allVals (v k 432 1348)

private theorem l653 (k : Nat) : ((v k 432 1348) = 0) → ((v k 432 1348) = 1) → False := distinct01 (v k 432 1348)

private theorem l659 (k : Nat) : ((v k 432 1349) ≠ 0) → ((v k 432 1349) ≠ 1) → ((v k 432 1349) ≠ 2) → ((v k 432 1349) ≠ 3) → False := allVals (v k 432 1349)

private theorem l666 (k : Nat) : ((v k 432 1350) ≠ 0) → ((v k 432 1350) ≠ 1) → ((v k 432 1350) ≠ 2) → ((v k 432 1350) ≠ 3) → False := allVals (v k 432 1350)

private theorem l667 (k : Nat) : ((v k 432 1350) = 0) → ((v k 432 1350) = 1) → False := distinct01 (v k 432 1350)

private theorem l668 (k : Nat) : ((v k 432 1350) = 0) → ((v k 432 1350) = 2) → False := distinct02 (v k 432 1350)

private theorem l673 (k : Nat) : ((v k 432 1351) ≠ 0) → ((v k 432 1351) ≠ 1) → ((v k 432 1351) ≠ 2) → ((v k 432 1351) ≠ 3) → False := allVals (v k 432 1351)

private theorem l680 (k : Nat) : ((v k 432 1352) ≠ 0) → ((v k 432 1352) ≠ 1) → ((v k 432 1352) ≠ 2) → ((v k 432 1352) ≠ 3) → False := allVals (v k 432 1352)

private theorem l695 (k : Nat) : ((v k 432 1356) = 0) → ((v k 432 1356) = 1) → False := distinct01 (v k 432 1356)

private theorem l696 (k : Nat) : ((v k 432 1356) = 0) → ((v k 432 1356) = 2) → False := distinct02 (v k 432 1356)

private theorem l701 (k : Nat) : ((v k 432 1357) ≠ 0) → ((v k 432 1357) ≠ 1) → ((v k 432 1357) ≠ 2) → ((v k 432 1357) ≠ 3) → False := allVals (v k 432 1357)

private theorem l708 (k : Nat) : ((v k 432 1358) ≠ 0) → ((v k 432 1358) ≠ 1) → ((v k 432 1358) ≠ 2) → ((v k 432 1358) ≠ 3) → False := allVals (v k 432 1358)

private theorem l729 (k : Nat) : ((v k 432 1363) ≠ 0) → ((v k 432 1363) ≠ 1) → ((v k 432 1363) ≠ 2) → ((v k 432 1363) ≠ 3) → False := allVals (v k 432 1363)

private theorem l736 (k : Nat) : ((v k 432 1364) ≠ 0) → ((v k 432 1364) ≠ 1) → ((v k 432 1364) ≠ 2) → ((v k 432 1364) ≠ 3) → False := allVals (v k 432 1364)

private theorem l751 (k : Nat) : ((v k 432 1368) = 0) → ((v k 432 1368) = 1) → False := distinct01 (v k 432 1368)

private theorem l752 (k : Nat) : ((v k 432 1368) = 0) → ((v k 432 1368) = 2) → False := distinct02 (v k 432 1368)

private theorem l757 (k : Nat) : ((v k 432 1369) ≠ 0) → ((v k 432 1369) ≠ 1) → ((v k 432 1369) ≠ 2) → ((v k 432 1369) ≠ 3) → False := allVals (v k 432 1369)

private theorem l764 (k : Nat) : ((v k 432 1370) ≠ 0) → ((v k 432 1370) ≠ 1) → ((v k 432 1370) ≠ 2) → ((v k 432 1370) ≠ 3) → False := allVals (v k 432 1370)

private theorem l785 (k : Nat) : ((v k 648 2020) ≠ 0) → ((v k 648 2020) ≠ 1) → ((v k 648 2020) ≠ 2) → ((v k 648 2020) ≠ 3) → False := allVals (v k 648 2020)

private theorem l792 (k : Nat) : ((v k 648 2021) ≠ 0) → ((v k 648 2021) ≠ 1) → ((v k 648 2021) ≠ 2) → ((v k 648 2021) ≠ 3) → False := allVals (v k 648 2021)

private theorem l799 (k : Nat) : ((v k 648 2022) ≠ 0) → ((v k 648 2022) ≠ 1) → ((v k 648 2022) ≠ 2) → ((v k 648 2022) ≠ 3) → False := allVals (v k 648 2022)

private theorem l806 (k : Nat) : ((v k 648 2023) ≠ 0) → ((v k 648 2023) ≠ 1) → ((v k 648 2023) ≠ 2) → ((v k 648 2023) ≠ 3) → False := allVals (v k 648 2023)

private theorem l820 (k : Nat) : ((v k 648 2025) ≠ 0) → ((v k 648 2025) ≠ 1) → ((v k 648 2025) ≠ 2) → ((v k 648 2025) ≠ 3) → False := allVals (v k 648 2025)

private theorem l827 (k : Nat) : ((v k 648 2026) ≠ 0) → ((v k 648 2026) ≠ 1) → ((v k 648 2026) ≠ 2) → ((v k 648 2026) ≠ 3) → False := allVals (v k 648 2026)

private theorem l834 (k : Nat) : ((v k 648 2027) ≠ 0) → ((v k 648 2027) ≠ 1) → ((v k 648 2027) ≠ 2) → ((v k 648 2027) ≠ 3) → False := allVals (v k 648 2027)

private theorem l841 (k : Nat) : ((v k 648 2028) ≠ 0) → ((v k 648 2028) ≠ 1) → ((v k 648 2028) ≠ 2) → ((v k 648 2028) ≠ 3) → False := allVals (v k 648 2028)

private theorem l857 (k : Nat) : ((v k 648 2034) = 0) → ((v k 648 2034) = 2) → False := distinct02 (v k 648 2034)

private theorem l862 (k : Nat) : ((v k 648 2035) ≠ 0) → ((v k 648 2035) ≠ 1) → ((v k 648 2035) ≠ 2) → ((v k 648 2035) ≠ 3) → False := allVals (v k 648 2035)

private theorem l876 (k : Nat) : ((v k 648 2037) ≠ 0) → ((v k 648 2037) ≠ 1) → ((v k 648 2037) ≠ 2) → ((v k 648 2037) ≠ 3) → False := allVals (v k 648 2037)

private theorem l897 (k : Nat) : ((v k 648 2044) ≠ 0) → ((v k 648 2044) ≠ 1) → ((v k 648 2044) ≠ 2) → ((v k 648 2044) ≠ 3) → False := allVals (v k 648 2044)

private theorem l911 (k : Nat) : ((v k 648 2046) ≠ 0) → ((v k 648 2046) ≠ 1) → ((v k 648 2046) ≠ 2) → ((v k 648 2046) ≠ 3) → False := allVals (v k 648 2046)

private theorem l932 (k : Nat) : ((v k 648 2051) ≠ 0) → ((v k 648 2051) ≠ 1) → ((v k 648 2051) ≠ 2) → ((v k 648 2051) ≠ 3) → False := allVals (v k 648 2051)

private theorem l941 (k : Nat) : ((v k 648 2052) = 0) → ((v k 648 2052) = 2) → False := distinct02 (v k 648 2052)

private theorem l946 (k : Nat) : ((v k 648 2053) ≠ 0) → ((v k 648 2053) ≠ 1) → ((v k 648 2053) ≠ 2) → ((v k 648 2053) ≠ 3) → False := allVals (v k 648 2053)

private theorem l953 (k : Nat) : ((v k 648 2054) ≠ 0) → ((v k 648 2054) ≠ 1) → ((v k 648 2054) ≠ 2) → ((v k 648 2054) ≠ 3) → False := allVals (v k 648 2054)

private theorem l960 (k : Nat) : ((v k 648 2055) ≠ 0) → ((v k 648 2055) ≠ 1) → ((v k 648 2055) ≠ 2) → ((v k 648 2055) ≠ 3) → False := allVals (v k 648 2055)

private theorem l981 (k : Nat) : ((v k 1296 4042) ≠ 0) → ((v k 1296 4042) ≠ 1) → ((v k 1296 4042) ≠ 2) → ((v k 1296 4042) ≠ 3) → False := allVals (v k 1296 4042)

private theorem l983 (k : Nat) : ((v k 1296 4042) = 0) → ((v k 1296 4042) = 2) → False := distinct02 (v k 1296 4042)

private theorem l988 (k : Nat) : ((v k 1296 4043) ≠ 0) → ((v k 1296 4043) ≠ 1) → ((v k 1296 4043) ≠ 2) → ((v k 1296 4043) ≠ 3) → False := allVals (v k 1296 4043)

private theorem l995 (k : Nat) : ((v k 1296 4044) ≠ 0) → ((v k 1296 4044) ≠ 1) → ((v k 1296 4044) ≠ 2) → ((v k 1296 4044) ≠ 3) → False := allVals (v k 1296 4044)

private theorem l1002 (k : Nat) : ((v k 1296 4045) ≠ 0) → ((v k 1296 4045) ≠ 1) → ((v k 1296 4045) ≠ 2) → ((v k 1296 4045) ≠ 3) → False := allVals (v k 1296 4045)

private theorem l1016 (k : Nat) : ((v k 1296 4047) ≠ 0) → ((v k 1296 4047) ≠ 1) → ((v k 1296 4047) ≠ 2) → ((v k 1296 4047) ≠ 3) → False := allVals (v k 1296 4047)

private theorem l1025 (k : Nat) : ((v k 1296 4048) = 0) → ((v k 1296 4048) = 2) → False := distinct02 (v k 1296 4048)

private theorem l1030 (k : Nat) : ((v k 1296 4049) ≠ 0) → ((v k 1296 4049) ≠ 1) → ((v k 1296 4049) ≠ 2) → ((v k 1296 4049) ≠ 3) → False := allVals (v k 1296 4049)

private theorem l1044 (k : Nat) : ((v k 1296 4051) ≠ 0) → ((v k 1296 4051) ≠ 1) → ((v k 1296 4051) ≠ 2) → ((v k 1296 4051) ≠ 3) → False := allVals (v k 1296 4051)

private theorem l1051 (k : Nat) : ((v k 1296 4052) ≠ 0) → ((v k 1296 4052) ≠ 1) → ((v k 1296 4052) ≠ 2) → ((v k 1296 4052) ≠ 3) → False := allVals (v k 1296 4052)

private theorem l1058 (k : Nat) : ((v k 1296 4053) ≠ 0) → ((v k 1296 4053) ≠ 1) → ((v k 1296 4053) ≠ 2) → ((v k 1296 4053) ≠ 3) → False := allVals (v k 1296 4053)

private theorem l1065 (k : Nat) : ((v k 1296 4054) ≠ 0) → ((v k 1296 4054) ≠ 1) → ((v k 1296 4054) ≠ 2) → ((v k 1296 4054) ≠ 3) → False := allVals (v k 1296 4054)

private theorem l1067 (k : Nat) : ((v k 1296 4054) = 0) → ((v k 1296 4054) = 2) → False := distinct02 (v k 1296 4054)

private theorem l1072 (k : Nat) : ((v k 1296 4055) ≠ 0) → ((v k 1296 4055) ≠ 1) → ((v k 1296 4055) ≠ 2) → ((v k 1296 4055) ≠ 3) → False := allVals (v k 1296 4055)

private theorem l1079 (k : Nat) : ((v k 1296 4056) ≠ 0) → ((v k 1296 4056) ≠ 1) → ((v k 1296 4056) ≠ 2) → ((v k 1296 4056) ≠ 3) → False := allVals (v k 1296 4056)

private theorem l1100 (k : Nat) : ((v k 1296 4072) ≠ 0) → ((v k 1296 4072) ≠ 1) → ((v k 1296 4072) ≠ 2) → ((v k 1296 4072) ≠ 3) → False := allVals (v k 1296 4072)

private theorem l1102 (k : Nat) : ((v k 1296 4072) = 0) → ((v k 1296 4072) = 2) → False := distinct02 (v k 1296 4072)

private theorem l1107 (k : Nat) : ((v k 1296 4073) ≠ 0) → ((v k 1296 4073) ≠ 1) → ((v k 1296 4073) ≠ 2) → ((v k 1296 4073) ≠ 3) → False := allVals (v k 1296 4073)

private theorem l1114 (k : Nat) : ((v k 1296 4074) ≠ 0) → ((v k 1296 4074) ≠ 1) → ((v k 1296 4074) ≠ 2) → ((v k 1296 4074) ≠ 3) → False := allVals (v k 1296 4074)

private theorem l1135 (k : Nat) : ((v k 1296 4090) ≠ 0) → ((v k 1296 4090) ≠ 1) → ((v k 1296 4090) ≠ 2) → ((v k 1296 4090) ≠ 3) → False := allVals (v k 1296 4090)

private theorem l1137 (k : Nat) : ((v k 1296 4090) = 0) → ((v k 1296 4090) = 2) → False := distinct02 (v k 1296 4090)

private theorem l1142 (k : Nat) : ((v k 1296 4091) ≠ 0) → ((v k 1296 4091) ≠ 1) → ((v k 1296 4091) ≠ 2) → ((v k 1296 4091) ≠ 3) → False := allVals (v k 1296 4091)

private theorem l1149 (k : Nat) : ((v k 1296 4092) ≠ 0) → ((v k 1296 4092) ≠ 1) → ((v k 1296 4092) ≠ 2) → ((v k 1296 4092) ≠ 3) → False := allVals (v k 1296 4092)

private theorem l1170 (k : Nat) : ((v k 1296 4108) ≠ 0) → ((v k 1296 4108) ≠ 1) → ((v k 1296 4108) ≠ 2) → ((v k 1296 4108) ≠ 3) → False := allVals (v k 1296 4108)

private theorem l1172 (k : Nat) : ((v k 1296 4108) = 0) → ((v k 1296 4108) = 2) → False := distinct02 (v k 1296 4108)

private theorem l1177 (k : Nat) : ((v k 1296 4109) ≠ 0) → ((v k 1296 4109) ≠ 1) → ((v k 1296 4109) ≠ 2) → ((v k 1296 4109) ≠ 3) → False := allVals (v k 1296 4109)

private theorem l1178 (k : Nat) : ((v k 1296 4109) = 0) → ((v k 1296 4109) = 1) → False := distinct01 (v k 1296 4109)

private theorem l1184 (k : Nat) : ((v k 1296 4110) ≠ 0) → ((v k 1296 4110) ≠ 1) → ((v k 1296 4110) ≠ 2) → ((v k 1296 4110) ≠ 3) → False := allVals (v k 1296 4110)

private theorem l1193 (k : Nat) : ((v k 6 19) = 1) → ((v k 6 18) ≠ 0) → False := money10 (v k 6 18) (eqAt k 1 18)

private theorem l1195 (k : Nat) : ((v k 6 19) = 2) → ((v k 6 18) ≠ 0) → False := money20 (v k 6 18) (eqAt k 1 18)

private theorem l1198 (k : Nat) : ((v k 6 19) = 3) → ((v k 6 18) ≠ 0) → False := money30 (v k 6 18) (eqAt k 1 18)

private theorem l1202 (k : Nat) : ((v k 12 36) = 0) → ((v k 6 18) = 0) → False := m23x01 (v k 12 35) (v k 6 18) (v k 4 12) (eqAt k 2 35)

private theorem l1221 (k : Nat) : ((v k 12 37) = 1) → ((v k 12 36) ≠ 0) → False := money10 (v k 12 36) (eqAt k 2 36)

private theorem l1223 (k : Nat) : ((v k 12 37) = 2) → ((v k 12 36) ≠ 0) → False := money20 (v k 12 36) (eqAt k 2 36)

private theorem l1226 (k : Nat) : ((v k 12 37) = 3) → ((v k 12 36) ≠ 0) → False := money30 (v k 12 36) (eqAt k 2 36)

private theorem l1228 (k : Nat) : ((v k 12 37) = 3) → ((v k 12 36) ≠ 2) → False := money32 (v k 12 36) (eqAt k 2 36)

private theorem l1229 (k : Nat) : ((v k 18 57) = 0) → ((v k 18 56) = 0) → False := m3x00 (v k 18 56) (v k 6 19) (eqAt k 3 56)

private theorem l1230 (k : Nat) : ((v k 18 57) = 0) → ((v k 6 19) = 0) → False := m3x01 (v k 18 56) (v k 6 19) (eqAt k 3 56)

private theorem l1244 (k : Nat) : ((v k 36 111) = 0) → ((v k 12 37) = 0) → False := m3x01 (v k 36 110) (v k 12 37) (eqAt k 6 110)

private theorem l1257 (k : Nat) : ((v k 36 112) = 0) → ((v k 36 111) = 0) → False := m2x00 (v k 36 111) (v k 18 56) (eqAt k 6 111)

private theorem l1261 (k : Nat) : ((v k 36 112) = 1) → ((v k 36 111) ≠ 0) → ((v k 18 56) ≠ 0) → False := m2y10 (v k 36 111) (v k 18 56) (eqAt k 6 111)

private theorem l1264 (k : Nat) : ((v k 36 112) = 2) → ((v k 36 111) ≠ 0) → ((v k 18 56) ≠ 0) → False := m2y20 (v k 36 111) (v k 18 56) (eqAt k 6 111)

private theorem l1268 (k : Nat) : ((v k 36 112) = 3) → ((v k 36 111) ≠ 0) → ((v k 18 56) ≠ 0) → False := m2y30 (v k 36 111) (v k 18 56) (eqAt k 6 111)

private theorem l1269 (k : Nat) : ((v k 36 112) = 3) → ((v k 36 111) ≠ 1) → ((v k 18 56) ≠ 1) → False := m2y31 (v k 36 111) (v k 18 56) (eqAt k 6 111)

private theorem l1270 (k : Nat) : ((v k 36 112) = 3) → ((v k 36 111) ≠ 2) → ((v k 18 56) ≠ 2) → False := m2y32 (v k 36 111) (v k 18 56) (eqAt k 6 111)

private theorem l1271 (k : Nat) : ((v k 36 113) = 0) → ((v k 36 112) = 0) → False := monex00 (v k 36 112) (eqAt k 6 112)

private theorem l1272 (k : Nat) : ((v k 36 113) = 1) → ((v k 36 112) = 1) → False := monex10 (v k 36 112) (eqAt k 6 112)

private theorem l1273 (k : Nat) : ((v k 36 113) = 1) → ((v k 36 112) ≠ 0) → False := money10 (v k 36 112) (eqAt k 6 112)

private theorem l1275 (k : Nat) : ((v k 36 113) = 2) → ((v k 36 112) ≠ 0) → False := money20 (v k 36 112) (eqAt k 6 112)

private theorem l1276 (k : Nat) : ((v k 36 113) = 2) → ((v k 36 112) ≠ 1) → False := money21 (v k 36 112) (eqAt k 6 112)

private theorem l1278 (k : Nat) : ((v k 36 113) = 3) → ((v k 36 112) ≠ 0) → False := money30 (v k 36 112) (eqAt k 6 112)

private theorem l1279 (k : Nat) : ((v k 36 113) = 3) → ((v k 36 112) ≠ 1) → False := money31 (v k 36 112) (eqAt k 6 112)

private theorem l1283 (k : Nat) : ((v k 54 167) = 1) → ((v k 54 166) ≠ 0) → False := money10 (v k 54 166) (eqAt k 9 166)

private theorem l1285 (k : Nat) : ((v k 54 167) = 2) → ((v k 54 166) ≠ 0) → False := money20 (v k 54 166) (eqAt k 9 166)

private theorem l1288 (k : Nat) : ((v k 54 167) = 3) → ((v k 54 166) ≠ 0) → False := money30 (v k 54 166) (eqAt k 9 166)

private theorem l1291 (k : Nat) : ((v k 54 168) = 0) → ((v k 54 167) = 0) → False := m23x00 (v k 54 167) (v k 27 84) (v k 18 56) (eqAt k 9 167)

private theorem l1310 (k : Nat) : ((v k 54 169) = 1) → ((v k 54 168) = 1) → False := monex10 (v k 54 168) (eqAt k 9 168)

private theorem l1311 (k : Nat) : ((v k 54 169) = 1) → ((v k 54 168) ≠ 0) → False := money10 (v k 54 168) (eqAt k 9 168)

private theorem l1313 (k : Nat) : ((v k 54 169) = 2) → ((v k 54 168) ≠ 0) → False := money20 (v k 54 168) (eqAt k 9 168)

private theorem l1314 (k : Nat) : ((v k 54 169) = 2) → ((v k 54 168) ≠ 1) → False := money21 (v k 54 168) (eqAt k 9 168)

private theorem l1316 (k : Nat) : ((v k 54 169) = 3) → ((v k 54 168) ≠ 0) → False := money30 (v k 54 168) (eqAt k 9 168)

private theorem l1317 (k : Nat) : ((v k 54 169) = 3) → ((v k 54 168) ≠ 1) → False := money31 (v k 54 168) (eqAt k 9 168)

private theorem l1319 (k : Nat) : ((v k 54 170) = 0) → ((v k 54 169) = 0) → False := m2x00 (v k 54 169) (v k 27 85) (eqAt k 9 169)

private theorem l1337 (k : Nat) : ((v k 54 171) = 1) → ((v k 54 170) ≠ 0) → ((v k 18 57) ≠ 0) → False := m3y10 (v k 54 170) (v k 18 57) (eqAt k 9 170)

private theorem l1340 (k : Nat) : ((v k 54 171) = 2) → ((v k 54 170) ≠ 0) → ((v k 18 57) ≠ 0) → False := m3y20 (v k 54 170) (v k 18 57) (eqAt k 9 170)

private theorem l1344 (k : Nat) : ((v k 54 171) = 3) → ((v k 54 170) ≠ 0) → ((v k 18 57) ≠ 0) → False := m3y30 (v k 54 170) (v k 18 57) (eqAt k 9 170)

private theorem l1347 (k : Nat) : ((v k 72 226) = 0) → ((v k 72 225) = 0) → False := m2x00 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1348 (k : Nat) : ((v k 72 226) = 0) → ((v k 36 113) = 0) → False := m2x01 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1350 (k : Nat) : ((v k 72 226) = 1) → ((v k 36 113) = 1) → False := m2x11 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1352 (k : Nat) : ((v k 72 226) = 2) → ((v k 72 225) = 2) → False := m2x20 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1354 (k : Nat) : ((v k 72 226) = 2) → ((v k 72 225) ≠ 0) → ((v k 36 113) ≠ 0) → False := m2y20 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1355 (k : Nat) : ((v k 72 226) = 2) → ((v k 72 225) ≠ 1) → ((v k 36 113) ≠ 1) → False := m2y21 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1358 (k : Nat) : ((v k 72 226) = 3) → ((v k 72 225) ≠ 0) → ((v k 36 113) ≠ 0) → False := m2y30 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1360 (k : Nat) : ((v k 72 226) = 3) → ((v k 72 225) ≠ 2) → ((v k 36 113) ≠ 2) → False := m2y32 (v k 72 225) (v k 36 113) (eqAt k 12 225)

private theorem l1361 (k : Nat) : ((v k 72 227) = 0) → ((v k 72 226) = 0) → False := monex00 (v k 72 226) (eqAt k 12 226)

private theorem l1363 (k : Nat) : ((v k 72 227) = 1) → ((v k 72 226) ≠ 0) → False := money10 (v k 72 226) (eqAt k 12 226)

private theorem l1365 (k : Nat) : ((v k 72 227) = 2) → ((v k 72 226) ≠ 0) → False := money20 (v k 72 226) (eqAt k 12 226)

private theorem l1368 (k : Nat) : ((v k 72 227) = 3) → ((v k 72 226) ≠ 0) → False := money30 (v k 72 226) (eqAt k 12 226)

private theorem l1371 (k : Nat) : ((v k 72 228) = 0) → ((v k 72 227) = 0) → False := m23x00 (v k 72 227) (v k 36 114) (v k 24 76) (eqAt k 12 227)

private theorem l1390 (k : Nat) : ((v k 108 332) = 0) → ((v k 54 166) = 0) → False := m2x01 (v k 108 331) (v k 54 166) (eqAt k 18 331)

private theorem l1407 (k : Nat) : ((v k 108 333) = 1) → ((v k 108 332) ≠ 0) → ((v k 36 111) ≠ 0) → False := m3y10 (v k 108 332) (v k 36 111) (eqAt k 18 332)

private theorem l1410 (k : Nat) : ((v k 108 333) = 2) → ((v k 108 332) ≠ 0) → ((v k 36 111) ≠ 0) → False := m3y20 (v k 108 332) (v k 36 111) (eqAt k 18 332)

private theorem l1414 (k : Nat) : ((v k 108 333) = 3) → ((v k 108 332) ≠ 0) → ((v k 36 111) ≠ 0) → False := m3y30 (v k 108 332) (v k 36 111) (eqAt k 18 332)

private theorem l1415 (k : Nat) : ((v k 108 333) = 3) → ((v k 108 332) ≠ 1) → ((v k 36 111) ≠ 1) → False := m3y31 (v k 108 332) (v k 36 111) (eqAt k 18 332)

private theorem l1416 (k : Nat) : ((v k 108 333) = 3) → ((v k 108 332) ≠ 2) → ((v k 36 111) ≠ 2) → False := m3y32 (v k 108 332) (v k 36 111) (eqAt k 18 332)

private theorem l1417 (k : Nat) : ((v k 108 334) = 0) → ((v k 108 333) = 0) → False := m2x00 (v k 108 333) (v k 54 167) (eqAt k 18 333)

private theorem l1418 (k : Nat) : ((v k 108 334) = 0) → ((v k 54 167) = 0) → False := m2x01 (v k 108 333) (v k 54 167) (eqAt k 18 333)

private theorem l1433 (k : Nat) : ((v k 108 335) = 1) → ((v k 108 334) ≠ 0) → False := money10 (v k 108 334) (eqAt k 18 334)

private theorem l1435 (k : Nat) : ((v k 108 335) = 2) → ((v k 108 334) ≠ 0) → False := money20 (v k 108 334) (eqAt k 18 334)

private theorem l1436 (k : Nat) : ((v k 108 335) = 2) → ((v k 108 334) ≠ 1) → False := money21 (v k 108 334) (eqAt k 18 334)

private theorem l1438 (k : Nat) : ((v k 108 335) = 3) → ((v k 108 334) ≠ 0) → False := money30 (v k 108 334) (eqAt k 18 334)

private theorem l1440 (k : Nat) : ((v k 108 335) = 3) → ((v k 108 334) ≠ 2) → False := money32 (v k 108 334) (eqAt k 18 334)

private theorem l1442 (k : Nat) : ((v k 108 336) = 0) → ((v k 54 168) = 0) → False := m23x01 (v k 108 335) (v k 54 168) (v k 36 112) (eqAt k 18 335)

private theorem l1443 (k : Nat) : ((v k 108 336) = 0) → ((v k 36 112) = 0) → False := m23x02 (v k 108 335) (v k 54 168) (v k 36 112) (eqAt k 18 335)

private theorem l1452 (k : Nat) : ((v k 108 336) = 2) → ((v k 108 335) ≠ 1) → ((v k 54 168) ≠ 1) → ((v k 36 112) ≠ 1) → False := m23y21 (v k 108 335) (v k 54 168) (v k 36 112) (eqAt k 18 335)

private theorem l1458 (k : Nat) : ((v k 108 336) = 3) → ((v k 108 335) ≠ 2) → ((v k 54 168) ≠ 2) → ((v k 36 112) ≠ 2) → False := m23y32 (v k 108 335) (v k 54 168) (v k 36 112) (eqAt k 18 335)

private theorem l1459 (k : Nat) : ((v k 108 337) = 0) → ((v k 108 336) = 0) → False := monex00 (v k 108 336) (eqAt k 18 336)

private theorem l1461 (k : Nat) : ((v k 108 337) = 1) → ((v k 108 336) ≠ 0) → False := money10 (v k 108 336) (eqAt k 18 336)

private theorem l1463 (k : Nat) : ((v k 108 337) = 2) → ((v k 108 336) ≠ 0) → False := money20 (v k 108 336) (eqAt k 18 336)

private theorem l1466 (k : Nat) : ((v k 108 337) = 3) → ((v k 108 336) ≠ 0) → False := money30 (v k 108 336) (eqAt k 18 336)

private theorem l1469 (k : Nat) : ((v k 108 338) = 0) → ((v k 108 337) = 0) → False := m2x00 (v k 108 337) (v k 54 169) (eqAt k 18 337)

private theorem l1470 (k : Nat) : ((v k 108 338) = 0) → ((v k 54 169) = 0) → False := m2x01 (v k 108 337) (v k 54 169) (eqAt k 18 337)

private theorem l1472 (k : Nat) : ((v k 108 338) = 1) → ((v k 54 169) = 1) → False := m2x11 (v k 108 337) (v k 54 169) (eqAt k 18 337)

private theorem l1477 (k : Nat) : ((v k 108 338) = 2) → ((v k 108 337) ≠ 1) → ((v k 54 169) ≠ 1) → False := m2y21 (v k 108 337) (v k 54 169) (eqAt k 18 337)

private theorem l1481 (k : Nat) : ((v k 108 338) = 3) → ((v k 108 337) ≠ 1) → ((v k 54 169) ≠ 1) → False := m2y31 (v k 108 337) (v k 54 169) (eqAt k 18 337)

private theorem l1482 (k : Nat) : ((v k 108 338) = 3) → ((v k 108 337) ≠ 2) → ((v k 54 169) ≠ 2) → False := m2y32 (v k 108 337) (v k 54 169) (eqAt k 18 337)

private theorem l1484 (k : Nat) : ((v k 108 339) = 0) → ((v k 36 113) = 0) → False := m3x01 (v k 108 338) (v k 36 113) (eqAt k 18 338)

private theorem l1487 (k : Nat) : ((v k 108 339) = 1) → ((v k 108 338) ≠ 0) → ((v k 36 113) ≠ 0) → False := m3y10 (v k 108 338) (v k 36 113) (eqAt k 18 338)

private theorem l1490 (k : Nat) : ((v k 108 339) = 2) → ((v k 108 338) ≠ 0) → ((v k 36 113) ≠ 0) → False := m3y20 (v k 108 338) (v k 36 113) (eqAt k 18 338)

private theorem l1494 (k : Nat) : ((v k 108 339) = 3) → ((v k 108 338) ≠ 0) → ((v k 36 113) ≠ 0) → False := m3y30 (v k 108 338) (v k 36 113) (eqAt k 18 338)

private theorem l1497 (k : Nat) : ((v k 108 340) = 0) → ((v k 108 339) = 0) → False := m2x00 (v k 108 339) (v k 54 170) (eqAt k 18 339)

private theorem l1501 (k : Nat) : ((v k 108 340) = 1) → ((v k 108 339) ≠ 0) → ((v k 54 170) ≠ 0) → False := m2y10 (v k 108 339) (v k 54 170) (eqAt k 18 339)

private theorem l1504 (k : Nat) : ((v k 108 340) = 2) → ((v k 108 339) ≠ 0) → ((v k 54 170) ≠ 0) → False := m2y20 (v k 108 339) (v k 54 170) (eqAt k 18 339)

private theorem l1508 (k : Nat) : ((v k 108 340) = 3) → ((v k 108 339) ≠ 0) → ((v k 54 170) ≠ 0) → False := m2y30 (v k 108 339) (v k 54 170) (eqAt k 18 339)

private theorem l1511 (k : Nat) : ((v k 108 341) = 0) → ((v k 108 340) = 0) → False := monex00 (v k 108 340) (eqAt k 18 340)

private theorem l1513 (k : Nat) : ((v k 108 341) = 1) → ((v k 108 340) ≠ 0) → False := money10 (v k 108 340) (eqAt k 18 340)

private theorem l1515 (k : Nat) : ((v k 108 341) = 2) → ((v k 108 340) ≠ 0) → False := money20 (v k 108 340) (eqAt k 18 340)

private theorem l1516 (k : Nat) : ((v k 108 341) = 2) → ((v k 108 340) ≠ 1) → False := money21 (v k 108 340) (eqAt k 18 340)

private theorem l1518 (k : Nat) : ((v k 108 341) = 3) → ((v k 108 340) ≠ 0) → False := money30 (v k 108 340) (eqAt k 18 340)

private theorem l1519 (k : Nat) : ((v k 108 341) = 3) → ((v k 108 340) ≠ 1) → False := money31 (v k 108 340) (eqAt k 18 340)

private theorem l1522 (k : Nat) : ((v k 108 342) = 0) → ((v k 54 171) = 0) → False := m23x01 (v k 108 341) (v k 54 171) (v k 36 114) (eqAt k 18 341)

private theorem l1540 (k : Nat) : ((v k 144 450) = 0) → ((v k 72 225) = 0) → False := m23x01 (v k 144 449) (v k 72 225) (v k 48 150) (eqAt k 24 449)

private theorem l1559 (k : Nat) : ((v k 162 504) = 0) → ((v k 54 168) = 0) → False := m23x02 (v k 162 503) (v k 81 252) (v k 54 168) (eqAt k 27 503)

private theorem l1577 (k : Nat) : ((v k 162 505) = 1) → ((v k 162 504) ≠ 0) → False := money10 (v k 162 504) (eqAt k 27 504)

private theorem l1579 (k : Nat) : ((v k 162 505) = 2) → ((v k 162 504) ≠ 0) → False := money20 (v k 162 504) (eqAt k 27 504)

private theorem l1582 (k : Nat) : ((v k 162 505) = 3) → ((v k 162 504) ≠ 0) → False := money30 (v k 162 504) (eqAt k 27 504)

private theorem l1585 (k : Nat) : ((v k 162 506) = 0) → ((v k 162 505) = 0) → False := m2x00 (v k 162 505) (v k 81 253) (eqAt k 27 505)

private theorem l1602 (k : Nat) : ((v k 162 507) = 1) → ((v k 54 169) = 1) → False := m3x11 (v k 162 506) (v k 54 169) (eqAt k 27 506)

private theorem l1606 (k : Nat) : ((v k 162 507) = 2) → ((v k 162 506) ≠ 0) → ((v k 54 169) ≠ 0) → False := m3y20 (v k 162 506) (v k 54 169) (eqAt k 27 506)

private theorem l1610 (k : Nat) : ((v k 162 507) = 3) → ((v k 162 506) ≠ 0) → ((v k 54 169) ≠ 0) → False := m3y30 (v k 162 506) (v k 54 169) (eqAt k 27 506)

private theorem l1615 (k : Nat) : ((v k 162 511) = 1) → ((v k 162 510) ≠ 0) → False := money10 (v k 162 510) (eqAt k 27 510)

private theorem l1617 (k : Nat) : ((v k 162 511) = 2) → ((v k 162 510) ≠ 0) → False := money20 (v k 162 510) (eqAt k 27 510)

private theorem l1618 (k : Nat) : ((v k 162 511) = 2) → ((v k 162 510) ≠ 1) → False := money21 (v k 162 510) (eqAt k 27 510)

private theorem l1620 (k : Nat) : ((v k 162 511) = 3) → ((v k 162 510) ≠ 0) → False := money30 (v k 162 510) (eqAt k 27 510)

private theorem l1624 (k : Nat) : ((v k 216 670) = 0) → ((v k 108 335) = 0) → False := m2x01 (v k 216 669) (v k 108 335) (eqAt k 36 669)

private theorem l1639 (k : Nat) : ((v k 216 671) = 1) → ((v k 216 670) ≠ 0) → False := money10 (v k 216 670) (eqAt k 36 670)

private theorem l1641 (k : Nat) : ((v k 216 671) = 2) → ((v k 216 670) ≠ 0) → False := money20 (v k 216 670) (eqAt k 36 670)

private theorem l1644 (k : Nat) : ((v k 216 671) = 3) → ((v k 216 670) ≠ 0) → False := money30 (v k 216 670) (eqAt k 36 670)

private theorem l1646 (k : Nat) : ((v k 216 671) = 3) → ((v k 216 670) ≠ 2) → False := money32 (v k 216 670) (eqAt k 36 670)

private theorem l1647 (k : Nat) : ((v k 216 672) = 0) → ((v k 216 671) = 0) → False := m23x00 (v k 216 671) (v k 108 336) (v k 72 224) (eqAt k 36 671)

private theorem l1651 (k : Nat) : ((v k 216 672) = 1) → ((v k 108 336) = 1) → False := m23x11 (v k 216 671) (v k 108 336) (v k 72 224) (eqAt k 36 671)

private theorem l1667 (k : Nat) : ((v k 216 673) = 1) → ((v k 216 672) ≠ 0) → False := money10 (v k 216 672) (eqAt k 36 672)

private theorem l1669 (k : Nat) : ((v k 216 673) = 2) → ((v k 216 672) ≠ 0) → False := money20 (v k 216 672) (eqAt k 36 672)

private theorem l1670 (k : Nat) : ((v k 216 673) = 2) → ((v k 216 672) ≠ 1) → False := money21 (v k 216 672) (eqAt k 36 672)

private theorem l1672 (k : Nat) : ((v k 216 673) = 3) → ((v k 216 672) ≠ 0) → False := money30 (v k 216 672) (eqAt k 36 672)

private theorem l1673 (k : Nat) : ((v k 216 673) = 3) → ((v k 216 672) ≠ 1) → False := money31 (v k 216 672) (eqAt k 36 672)

private theorem l1676 (k : Nat) : ((v k 216 674) = 0) → ((v k 108 337) = 0) → False := m2x01 (v k 216 673) (v k 108 337) (eqAt k 36 673)

private theorem l1683 (k : Nat) : ((v k 216 674) = 2) → ((v k 216 673) ≠ 1) → ((v k 108 337) ≠ 1) → False := m2y21 (v k 216 673) (v k 108 337) (eqAt k 36 673)

private theorem l1687 (k : Nat) : ((v k 216 674) = 3) → ((v k 216 673) ≠ 1) → ((v k 108 337) ≠ 1) → False := m2y31 (v k 216 673) (v k 108 337) (eqAt k 36 673)

private theorem l1688 (k : Nat) : ((v k 216 674) = 3) → ((v k 216 673) ≠ 2) → ((v k 108 337) ≠ 2) → False := m2y32 (v k 216 673) (v k 108 337) (eqAt k 36 673)

private theorem l1690 (k : Nat) : ((v k 216 675) = 0) → ((v k 72 225) = 0) → False := m3x01 (v k 216 674) (v k 72 225) (eqAt k 36 674)

private theorem l1691 (k : Nat) : ((v k 216 675) = 1) → ((v k 216 674) = 1) → False := m3x10 (v k 216 674) (v k 72 225) (eqAt k 36 674)

private theorem l1693 (k : Nat) : ((v k 216 675) = 1) → ((v k 216 674) ≠ 0) → ((v k 72 225) ≠ 0) → False := m3y10 (v k 216 674) (v k 72 225) (eqAt k 36 674)

private theorem l1696 (k : Nat) : ((v k 216 675) = 2) → ((v k 216 674) ≠ 0) → ((v k 72 225) ≠ 0) → False := m3y20 (v k 216 674) (v k 72 225) (eqAt k 36 674)

private theorem l1700 (k : Nat) : ((v k 216 675) = 3) → ((v k 216 674) ≠ 0) → ((v k 72 225) ≠ 0) → False := m3y30 (v k 216 674) (v k 72 225) (eqAt k 36 674)

private theorem l1702 (k : Nat) : ((v k 216 675) = 3) → ((v k 216 674) ≠ 2) → ((v k 72 225) ≠ 2) → False := m3y32 (v k 216 674) (v k 72 225) (eqAt k 36 674)

private theorem l1703 (k : Nat) : ((v k 216 676) = 0) → ((v k 216 675) = 0) → False := m2x00 (v k 216 675) (v k 108 338) (eqAt k 36 675)

private theorem l1707 (k : Nat) : ((v k 216 676) = 1) → ((v k 216 675) ≠ 0) → ((v k 108 338) ≠ 0) → False := m2y10 (v k 216 675) (v k 108 338) (eqAt k 36 675)

private theorem l1709 (k : Nat) : ((v k 216 676) = 2) → ((v k 108 338) = 2) → False := m2x21 (v k 216 675) (v k 108 338) (eqAt k 36 675)

private theorem l1710 (k : Nat) : ((v k 216 676) = 2) → ((v k 216 675) ≠ 0) → ((v k 108 338) ≠ 0) → False := m2y20 (v k 216 675) (v k 108 338) (eqAt k 36 675)

private theorem l1714 (k : Nat) : ((v k 216 676) = 3) → ((v k 216 675) ≠ 0) → ((v k 108 338) ≠ 0) → False := m2y30 (v k 216 675) (v k 108 338) (eqAt k 36 675)

private theorem l1715 (k : Nat) : ((v k 216 676) = 3) → ((v k 216 675) ≠ 1) → ((v k 108 338) ≠ 1) → False := m2y31 (v k 216 675) (v k 108 338) (eqAt k 36 675)

private theorem l1717 (k : Nat) : ((v k 216 677) = 0) → ((v k 216 676) = 0) → False := monex00 (v k 216 676) (eqAt k 36 676)

private theorem l1718 (k : Nat) : ((v k 216 677) = 1) → ((v k 216 676) = 1) → False := monex10 (v k 216 676) (eqAt k 36 676)

private theorem l1719 (k : Nat) : ((v k 216 677) = 1) → ((v k 216 676) ≠ 0) → False := money10 (v k 216 676) (eqAt k 36 676)

private theorem l1722 (k : Nat) : ((v k 216 677) = 2) → ((v k 216 676) ≠ 1) → False := money21 (v k 216 676) (eqAt k 36 676)

private theorem l1726 (k : Nat) : ((v k 216 677) = 3) → ((v k 216 676) ≠ 2) → False := money32 (v k 216 676) (eqAt k 36 676)

private theorem l1728 (k : Nat) : ((v k 216 678) = 0) → ((v k 108 339) = 0) → False := m23x01 (v k 216 677) (v k 108 339) (v k 72 226) (eqAt k 36 677)

private theorem l1730 (k : Nat) : ((v k 216 678) = 1) → ((v k 216 677) = 1) → False := m23x10 (v k 216 677) (v k 108 339) (v k 72 226) (eqAt k 36 677)

private theorem l1736 (k : Nat) : ((v k 216 678) = 2) → ((v k 72 226) = 2) → False := m23x22 (v k 216 677) (v k 108 339) (v k 72 226) (eqAt k 36 677)

private theorem l1737 (k : Nat) : ((v k 216 678) = 2) → ((v k 216 677) ≠ 0) → ((v k 108 339) ≠ 0) → ((v k 72 226) ≠ 0) → False := m23y20 (v k 216 677) (v k 108 339) (v k 72 226) (eqAt k 36 677)

private theorem l1742 (k : Nat) : ((v k 216 678) = 3) → ((v k 216 677) ≠ 0) → ((v k 108 339) ≠ 0) → ((v k 72 226) ≠ 0) → False := m23y30 (v k 216 677) (v k 108 339) (v k 72 226) (eqAt k 36 677)

private theorem l1744 (k : Nat) : ((v k 216 678) = 3) → ((v k 216 677) ≠ 2) → ((v k 108 339) ≠ 2) → ((v k 72 226) ≠ 2) → False := m23y32 (v k 216 677) (v k 108 339) (v k 72 226) (eqAt k 36 677)

private theorem l1745 (k : Nat) : ((v k 216 679) = 0) → ((v k 216 678) = 0) → False := monex00 (v k 216 678) (eqAt k 36 678)

private theorem l1747 (k : Nat) : ((v k 216 679) = 1) → ((v k 216 678) ≠ 0) → False := money10 (v k 216 678) (eqAt k 36 678)

private theorem l1749 (k : Nat) : ((v k 216 679) = 2) → ((v k 216 678) ≠ 0) → False := money20 (v k 216 678) (eqAt k 36 678)

private theorem l1750 (k : Nat) : ((v k 216 679) = 2) → ((v k 216 678) ≠ 1) → False := money21 (v k 216 678) (eqAt k 36 678)

private theorem l1752 (k : Nat) : ((v k 216 679) = 3) → ((v k 216 678) ≠ 0) → False := money30 (v k 216 678) (eqAt k 36 678)

private theorem l1753 (k : Nat) : ((v k 216 679) = 3) → ((v k 216 678) ≠ 1) → False := money31 (v k 216 678) (eqAt k 36 678)

private theorem l1755 (k : Nat) : ((v k 216 680) = 0) → ((v k 216 679) = 0) → False := m2x00 (v k 216 679) (v k 108 340) (eqAt k 36 679)

private theorem l1770 (k : Nat) : ((v k 216 681) = 0) → ((v k 72 227) = 0) → False := m3x01 (v k 216 680) (v k 72 227) (eqAt k 36 680)

private theorem l1773 (k : Nat) : ((v k 216 681) = 1) → ((v k 216 680) ≠ 0) → ((v k 72 227) ≠ 0) → False := m3y10 (v k 216 680) (v k 72 227) (eqAt k 36 680)

private theorem l1776 (k : Nat) : ((v k 216 681) = 2) → ((v k 216 680) ≠ 0) → ((v k 72 227) ≠ 0) → False := m3y20 (v k 216 680) (v k 72 227) (eqAt k 36 680)

private theorem l1780 (k : Nat) : ((v k 216 681) = 3) → ((v k 216 680) ≠ 0) → ((v k 72 227) ≠ 0) → False := m3y30 (v k 216 680) (v k 72 227) (eqAt k 36 680)

private theorem l1784 (k : Nat) : ((v k 216 682) = 0) → ((v k 108 341) = 0) → False := m2x01 (v k 216 681) (v k 108 341) (eqAt k 36 681)

private theorem l1786 (k : Nat) : ((v k 216 682) = 1) → ((v k 108 341) = 1) → False := m2x11 (v k 216 681) (v k 108 341) (eqAt k 36 681)

private theorem l1790 (k : Nat) : ((v k 216 682) = 2) → ((v k 216 681) ≠ 0) → ((v k 108 341) ≠ 0) → False := m2y20 (v k 216 681) (v k 108 341) (eqAt k 36 681)

private theorem l1791 (k : Nat) : ((v k 216 682) = 2) → ((v k 216 681) ≠ 1) → ((v k 108 341) ≠ 1) → False := m2y21 (v k 216 681) (v k 108 341) (eqAt k 36 681)

private theorem l1794 (k : Nat) : ((v k 216 682) = 3) → ((v k 216 681) ≠ 0) → ((v k 108 341) ≠ 0) → False := m2y30 (v k 216 681) (v k 108 341) (eqAt k 36 681)

private theorem l1795 (k : Nat) : ((v k 216 682) = 3) → ((v k 216 681) ≠ 1) → ((v k 108 341) ≠ 1) → False := m2y31 (v k 216 681) (v k 108 341) (eqAt k 36 681)

private theorem l1797 (k : Nat) : ((v k 216 683) = 0) → ((v k 216 682) = 0) → False := monex00 (v k 216 682) (eqAt k 36 682)

private theorem l1802 (k : Nat) : ((v k 216 683) = 2) → ((v k 216 682) ≠ 1) → False := money21 (v k 216 682) (eqAt k 36 682)

private theorem l1805 (k : Nat) : ((v k 216 683) = 3) → ((v k 216 682) ≠ 1) → False := money31 (v k 216 682) (eqAt k 36 682)

private theorem l1810 (k : Nat) : ((v k 216 684) = 1) → ((v k 216 683) = 1) → False := m23x10 (v k 216 683) (v k 108 342) (v k 72 228) (eqAt k 36 683)

private theorem l1817 (k : Nat) : ((v k 216 684) = 2) → ((v k 216 683) ≠ 0) → ((v k 108 342) ≠ 0) → ((v k 72 228) ≠ 0) → False := m23y20 (v k 216 683) (v k 108 342) (v k 72 228) (eqAt k 36 683)

private theorem l1822 (k : Nat) : ((v k 216 684) = 3) → ((v k 216 683) ≠ 0) → ((v k 108 342) ≠ 0) → ((v k 72 228) ≠ 0) → False := m23y30 (v k 216 683) (v k 108 342) (v k 72 228) (eqAt k 36 683)

private theorem l1825 (k : Nat) : ((v k 216 685) = 0) → ((v k 216 684) = 0) → False := monex00 (v k 216 684) (eqAt k 36 684)

private theorem l1827 (k : Nat) : ((v k 216 685) = 1) → ((v k 216 684) ≠ 0) → False := money10 (v k 216 684) (eqAt k 36 684)

private theorem l1829 (k : Nat) : ((v k 216 685) = 2) → ((v k 216 684) ≠ 0) → False := money20 (v k 216 684) (eqAt k 36 684)

private theorem l1830 (k : Nat) : ((v k 216 685) = 2) → ((v k 216 684) ≠ 1) → False := money21 (v k 216 684) (eqAt k 36 684)

private theorem l1832 (k : Nat) : ((v k 216 685) = 3) → ((v k 216 684) ≠ 0) → False := money30 (v k 216 684) (eqAt k 36 684)

private theorem l1834 (k : Nat) : ((v k 216 685) = 3) → ((v k 216 684) ≠ 2) → False := money32 (v k 216 684) (eqAt k 36 684)

private theorem l1836 (k : Nat) : ((v k 324 1008) = 0) → ((v k 162 504) = 0) → False := m23x01 (v k 324 1007) (v k 162 504) (v k 108 336) (eqAt k 54 1007)

private theorem l1855 (k : Nat) : ((v k 324 1009) = 1) → ((v k 324 1008) ≠ 0) → False := money10 (v k 324 1008) (eqAt k 54 1008)

private theorem l1857 (k : Nat) : ((v k 324 1009) = 2) → ((v k 324 1008) ≠ 0) → False := money20 (v k 324 1008) (eqAt k 54 1008)

private theorem l1860 (k : Nat) : ((v k 324 1009) = 3) → ((v k 324 1008) ≠ 0) → False := money30 (v k 324 1008) (eqAt k 54 1008)

private theorem l1863 (k : Nat) : ((v k 324 1010) = 0) → ((v k 324 1009) = 0) → False := m2x00 (v k 324 1009) (v k 162 505) (eqAt k 54 1009)

private theorem l1864 (k : Nat) : ((v k 324 1010) = 0) → ((v k 162 505) = 0) → False := m2x01 (v k 324 1009) (v k 162 505) (eqAt k 54 1009)

private theorem l1878 (k : Nat) : ((v k 324 1011) = 0) → ((v k 108 337) = 0) → False := m3x01 (v k 324 1010) (v k 108 337) (eqAt k 54 1010)

private theorem l1895 (k : Nat) : ((v k 324 1012) = 1) → ((v k 324 1011) ≠ 0) → ((v k 162 506) ≠ 0) → False := m2y10 (v k 324 1011) (v k 162 506) (eqAt k 54 1011)

private theorem l1898 (k : Nat) : ((v k 324 1012) = 2) → ((v k 324 1011) ≠ 0) → ((v k 162 506) ≠ 0) → False := m2y20 (v k 324 1011) (v k 162 506) (eqAt k 54 1011)

private theorem l1902 (k : Nat) : ((v k 324 1012) = 3) → ((v k 324 1011) ≠ 0) → ((v k 162 506) ≠ 0) → False := m2y30 (v k 324 1011) (v k 162 506) (eqAt k 54 1011)

private theorem l1905 (k : Nat) : ((v k 324 1013) = 0) → ((v k 324 1012) = 0) → False := monex00 (v k 324 1012) (eqAt k 54 1012)

private theorem l1907 (k : Nat) : ((v k 324 1013) = 1) → ((v k 324 1012) ≠ 0) → False := money10 (v k 324 1012) (eqAt k 54 1012)

private theorem l1909 (k : Nat) : ((v k 324 1013) = 2) → ((v k 324 1012) ≠ 0) → False := money20 (v k 324 1012) (eqAt k 54 1012)

private theorem l1910 (k : Nat) : ((v k 324 1013) = 2) → ((v k 324 1012) ≠ 1) → False := money21 (v k 324 1012) (eqAt k 54 1012)

private theorem l1912 (k : Nat) : ((v k 324 1013) = 3) → ((v k 324 1012) ≠ 0) → False := money30 (v k 324 1012) (eqAt k 54 1012)

private theorem l1913 (k : Nat) : ((v k 324 1013) = 3) → ((v k 324 1012) ≠ 1) → False := money31 (v k 324 1012) (eqAt k 54 1012)

private theorem l1916 (k : Nat) : ((v k 324 1014) = 0) → ((v k 162 507) = 0) → False := m23x01 (v k 324 1013) (v k 162 507) (v k 108 338) (eqAt k 54 1013)

private theorem l1918 (k : Nat) : ((v k 324 1014) = 1) → ((v k 324 1013) = 1) → False := m23x10 (v k 324 1013) (v k 162 507) (v k 108 338) (eqAt k 54 1013)

private theorem l1920 (k : Nat) : ((v k 324 1014) = 1) → ((v k 108 338) = 1) → False := m23x12 (v k 324 1013) (v k 162 507) (v k 108 338) (eqAt k 54 1013)

private theorem l1924 (k : Nat) : ((v k 324 1014) = 2) → ((v k 108 338) = 2) → False := m23x22 (v k 324 1013) (v k 162 507) (v k 108 338) (eqAt k 54 1013)

private theorem l1934 (k : Nat) : ((v k 324 1020) = 0) → ((v k 162 510) = 0) → False := m23x01 (v k 324 1019) (v k 162 510) (v k 108 340) (eqAt k 54 1019)

private theorem l1953 (k : Nat) : ((v k 324 1021) = 1) → ((v k 324 1020) ≠ 0) → False := money10 (v k 324 1020) (eqAt k 54 1020)

private theorem l1955 (k : Nat) : ((v k 324 1021) = 2) → ((v k 324 1020) ≠ 0) → False := money20 (v k 324 1020) (eqAt k 54 1020)

private theorem l1958 (k : Nat) : ((v k 324 1021) = 3) → ((v k 324 1020) ≠ 0) → False := money30 (v k 324 1020) (eqAt k 54 1020)

private theorem l1961 (k : Nat) : ((v k 324 1022) = 0) → ((v k 324 1021) = 0) → False := m2x00 (v k 324 1021) (v k 162 511) (eqAt k 54 1021)

private theorem l1962 (k : Nat) : ((v k 324 1022) = 0) → ((v k 162 511) = 0) → False := m2x01 (v k 324 1021) (v k 162 511) (eqAt k 54 1021)

private theorem l1976 (k : Nat) : ((v k 324 1023) = 0) → ((v k 108 341) = 0) → False := m3x01 (v k 324 1022) (v k 108 341) (eqAt k 54 1022)

private theorem l1978 (k : Nat) : ((v k 324 1023) = 1) → ((v k 108 341) = 1) → False := m3x11 (v k 324 1022) (v k 108 341) (eqAt k 54 1022)

private theorem l1982 (k : Nat) : ((v k 324 1023) = 2) → ((v k 324 1022) ≠ 0) → ((v k 108 341) ≠ 0) → False := m3y20 (v k 324 1022) (v k 108 341) (eqAt k 54 1022)

private theorem l1986 (k : Nat) : ((v k 324 1023) = 3) → ((v k 324 1022) ≠ 0) → ((v k 108 341) ≠ 0) → False := m3y30 (v k 324 1022) (v k 108 341) (eqAt k 54 1022)

private theorem l1989 (k : Nat) : ((v k 324 1024) = 0) → ((v k 324 1023) = 0) → False := m2x00 (v k 324 1023) (v k 162 512) (eqAt k 54 1023)

private theorem l2005 (k : Nat) : ((v k 324 1025) = 1) → ((v k 324 1024) ≠ 0) → False := money10 (v k 324 1024) (eqAt k 54 1024)

private theorem l2007 (k : Nat) : ((v k 324 1025) = 2) → ((v k 324 1024) ≠ 0) → False := money20 (v k 324 1024) (eqAt k 54 1024)

private theorem l2010 (k : Nat) : ((v k 324 1025) = 3) → ((v k 324 1024) ≠ 0) → False := money30 (v k 324 1024) (eqAt k 54 1024)

private theorem l2013 (k : Nat) : ((v k 324 1026) = 0) → ((v k 324 1025) = 0) → False := m23x00 (v k 324 1025) (v k 162 513) (v k 108 342) (eqAt k 54 1025)

private theorem l2033 (k : Nat) : ((v k 324 1027) = 1) → ((v k 324 1026) ≠ 0) → False := money10 (v k 324 1026) (eqAt k 54 1026)

private theorem l2035 (k : Nat) : ((v k 324 1027) = 2) → ((v k 324 1026) ≠ 0) → False := money20 (v k 324 1026) (eqAt k 54 1026)

private theorem l2038 (k : Nat) : ((v k 324 1027) = 3) → ((v k 324 1026) ≠ 0) → False := money30 (v k 324 1026) (eqAt k 54 1026)

private theorem l2042 (k : Nat) : ((v k 432 1348) = 0) → ((v k 216 674) = 0) → False := m2x01 (v k 432 1347) (v k 216 674) (eqAt k 72 1347)

private theorem l2044 (k : Nat) : ((v k 432 1348) = 1) → ((v k 216 674) = 1) → False := m2x11 (v k 432 1347) (v k 216 674) (eqAt k 72 1347)

private theorem l2048 (k : Nat) : ((v k 432 1348) = 2) → ((v k 432 1347) ≠ 0) → ((v k 216 674) ≠ 0) → False := m2y20 (v k 432 1347) (v k 216 674) (eqAt k 72 1347)

private theorem l2052 (k : Nat) : ((v k 432 1348) = 3) → ((v k 432 1347) ≠ 0) → ((v k 216 674) ≠ 0) → False := m2y30 (v k 432 1347) (v k 216 674) (eqAt k 72 1347)

private theorem l2054 (k : Nat) : ((v k 432 1348) = 3) → ((v k 432 1347) ≠ 2) → ((v k 216 674) ≠ 2) → False := m2y32 (v k 432 1347) (v k 216 674) (eqAt k 72 1347)

private theorem l2055 (k : Nat) : ((v k 432 1349) = 0) → ((v k 432 1348) = 0) → False := monex00 (v k 432 1348) (eqAt k 72 1348)

private theorem l2057 (k : Nat) : ((v k 432 1349) = 1) → ((v k 432 1348) ≠ 0) → False := money10 (v k 432 1348) (eqAt k 72 1348)

private theorem l2059 (k : Nat) : ((v k 432 1349) = 2) → ((v k 432 1348) ≠ 0) → False := money20 (v k 432 1348) (eqAt k 72 1348)

private theorem l2060 (k : Nat) : ((v k 432 1349) = 2) → ((v k 432 1348) ≠ 1) → False := money21 (v k 432 1348) (eqAt k 72 1348)

private theorem l2062 (k : Nat) : ((v k 432 1349) = 3) → ((v k 432 1348) ≠ 0) → False := money30 (v k 432 1348) (eqAt k 72 1348)

private theorem l2063 (k : Nat) : ((v k 432 1349) = 3) → ((v k 432 1348) ≠ 1) → False := money31 (v k 432 1348) (eqAt k 72 1348)

private theorem l2065 (k : Nat) : ((v k 432 1350) = 0) → ((v k 432 1349) = 0) → False := m23x00 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2066 (k : Nat) : ((v k 432 1350) = 0) → ((v k 216 675) = 0) → False := m23x01 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2067 (k : Nat) : ((v k 432 1350) = 0) → ((v k 144 450) = 0) → False := m23x02 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2068 (k : Nat) : ((v k 432 1350) = 1) → ((v k 432 1349) = 1) → False := m23x10 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2069 (k : Nat) : ((v k 432 1350) = 1) → ((v k 216 675) = 1) → False := m23x11 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2071 (k : Nat) : ((v k 432 1350) = 1) → ((v k 432 1349) ≠ 0) → ((v k 216 675) ≠ 0) → ((v k 144 450) ≠ 0) → False := m23y10 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2073 (k : Nat) : ((v k 432 1350) = 2) → ((v k 216 675) = 2) → False := m23x21 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2075 (k : Nat) : ((v k 432 1350) = 2) → ((v k 432 1349) ≠ 0) → ((v k 216 675) ≠ 0) → ((v k 144 450) ≠ 0) → False := m23y20 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2080 (k : Nat) : ((v k 432 1350) = 3) → ((v k 432 1349) ≠ 0) → ((v k 216 675) ≠ 0) → ((v k 144 450) ≠ 0) → False := m23y30 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2082 (k : Nat) : ((v k 432 1350) = 3) → ((v k 432 1349) ≠ 2) → ((v k 216 675) ≠ 2) → ((v k 144 450) ≠ 2) → False := m23y32 (v k 432 1349) (v k 216 675) (v k 144 450) (eqAt k 72 1349)

private theorem l2083 (k : Nat) : ((v k 432 1351) = 0) → ((v k 432 1350) = 0) → False := monex00 (v k 432 1350) (eqAt k 72 1350)

private theorem l2085 (k : Nat) : ((v k 432 1351) = 1) → ((v k 432 1350) ≠ 0) → False := money10 (v k 432 1350) (eqAt k 72 1350)

private theorem l2087 (k : Nat) : ((v k 432 1351) = 2) → ((v k 432 1350) ≠ 0) → False := money20 (v k 432 1350) (eqAt k 72 1350)

private theorem l2088 (k : Nat) : ((v k 432 1351) = 2) → ((v k 432 1350) ≠ 1) → False := money21 (v k 432 1350) (eqAt k 72 1350)

private theorem l2090 (k : Nat) : ((v k 432 1351) = 3) → ((v k 432 1350) ≠ 0) → False := money30 (v k 432 1350) (eqAt k 72 1350)

private theorem l2091 (k : Nat) : ((v k 432 1351) = 3) → ((v k 432 1350) ≠ 1) → False := money31 (v k 432 1350) (eqAt k 72 1350)

private theorem l2093 (k : Nat) : ((v k 432 1352) = 0) → ((v k 432 1351) = 0) → False := m2x00 (v k 432 1351) (v k 216 676) (eqAt k 72 1351)

private theorem l2094 (k : Nat) : ((v k 432 1352) = 0) → ((v k 216 676) = 0) → False := m2x01 (v k 432 1351) (v k 216 676) (eqAt k 72 1351)

private theorem l2095 (k : Nat) : ((v k 432 1352) = 1) → ((v k 432 1351) = 1) → False := m2x10 (v k 432 1351) (v k 216 676) (eqAt k 72 1351)

private theorem l2096 (k : Nat) : ((v k 432 1352) = 1) → ((v k 216 676) = 1) → False := m2x11 (v k 432 1351) (v k 216 676) (eqAt k 72 1351)

private theorem l2101 (k : Nat) : ((v k 432 1352) = 2) → ((v k 432 1351) ≠ 1) → ((v k 216 676) ≠ 1) → False := m2y21 (v k 432 1351) (v k 216 676) (eqAt k 72 1351)

private theorem l2106 (k : Nat) : ((v k 432 1352) = 3) → ((v k 432 1351) ≠ 2) → ((v k 216 676) ≠ 2) → False := m2y32 (v k 432 1351) (v k 216 676) (eqAt k 72 1351)

private theorem l2108 (k : Nat) : ((v k 432 1356) = 0) → ((v k 216 678) = 0) → False := m23x01 (v k 432 1355) (v k 216 678) (v k 144 452) (eqAt k 72 1355)

private theorem l2127 (k : Nat) : ((v k 432 1357) = 1) → ((v k 432 1356) ≠ 0) → False := money10 (v k 432 1356) (eqAt k 72 1356)

private theorem l2129 (k : Nat) : ((v k 432 1357) = 2) → ((v k 432 1356) ≠ 0) → False := money20 (v k 432 1356) (eqAt k 72 1356)

private theorem l2130 (k : Nat) : ((v k 432 1357) = 2) → ((v k 432 1356) ≠ 1) → False := money21 (v k 432 1356) (eqAt k 72 1356)

private theorem l2132 (k : Nat) : ((v k 432 1357) = 3) → ((v k 432 1356) ≠ 0) → False := money30 (v k 432 1356) (eqAt k 72 1356)

private theorem l2134 (k : Nat) : ((v k 432 1357) = 3) → ((v k 432 1356) ≠ 2) → False := money32 (v k 432 1356) (eqAt k 72 1356)

private theorem l2135 (k : Nat) : ((v k 432 1358) = 0) → ((v k 432 1357) = 0) → False := m2x00 (v k 432 1357) (v k 216 679) (eqAt k 72 1357)

private theorem l2138 (k : Nat) : ((v k 432 1358) = 1) → ((v k 216 679) = 1) → False := m2x11 (v k 432 1357) (v k 216 679) (eqAt k 72 1357)

private theorem l2148 (k : Nat) : ((v k 432 1358) = 3) → ((v k 432 1357) ≠ 2) → ((v k 216 679) ≠ 2) → False := m2y32 (v k 432 1357) (v k 216 679) (eqAt k 72 1357)

private theorem l2150 (k : Nat) : ((v k 432 1362) = 0) → ((v k 216 681) = 0) → False := m23x01 (v k 432 1361) (v k 216 681) (v k 144 454) (eqAt k 72 1361)

private theorem l2169 (k : Nat) : ((v k 432 1363) = 1) → ((v k 432 1362) ≠ 0) → False := money10 (v k 432 1362) (eqAt k 72 1362)

private theorem l2171 (k : Nat) : ((v k 432 1363) = 2) → ((v k 432 1362) ≠ 0) → False := money20 (v k 432 1362) (eqAt k 72 1362)

private theorem l2174 (k : Nat) : ((v k 432 1363) = 3) → ((v k 432 1362) ≠ 0) → False := money30 (v k 432 1362) (eqAt k 72 1362)

private theorem l2177 (k : Nat) : ((v k 432 1364) = 0) → ((v k 432 1363) = 0) → False := m2x00 (v k 432 1363) (v k 216 682) (eqAt k 72 1363)

private theorem l2180 (k : Nat) : ((v k 432 1364) = 1) → ((v k 216 682) = 1) → False := m2x11 (v k 432 1363) (v k 216 682) (eqAt k 72 1363)

private theorem l2190 (k : Nat) : ((v k 432 1364) = 3) → ((v k 432 1363) ≠ 2) → ((v k 216 682) ≠ 2) → False := m2y32 (v k 432 1363) (v k 216 682) (eqAt k 72 1363)

private theorem l2192 (k : Nat) : ((v k 432 1368) = 0) → ((v k 216 684) = 0) → False := m23x01 (v k 432 1367) (v k 216 684) (v k 144 456) (eqAt k 72 1367)

private theorem l2211 (k : Nat) : ((v k 432 1369) = 1) → ((v k 432 1368) ≠ 0) → False := money10 (v k 432 1368) (eqAt k 72 1368)

private theorem l2213 (k : Nat) : ((v k 432 1369) = 2) → ((v k 432 1368) ≠ 0) → False := money20 (v k 432 1368) (eqAt k 72 1368)

private theorem l2214 (k : Nat) : ((v k 432 1369) = 2) → ((v k 432 1368) ≠ 1) → False := money21 (v k 432 1368) (eqAt k 72 1368)

private theorem l2216 (k : Nat) : ((v k 432 1369) = 3) → ((v k 432 1368) ≠ 0) → False := money30 (v k 432 1368) (eqAt k 72 1368)

private theorem l2218 (k : Nat) : ((v k 432 1369) = 3) → ((v k 432 1368) ≠ 2) → False := money32 (v k 432 1368) (eqAt k 72 1368)

private theorem l2219 (k : Nat) : ((v k 432 1370) = 0) → ((v k 432 1369) = 0) → False := m2x00 (v k 432 1369) (v k 216 685) (eqAt k 72 1369)

private theorem l2220 (k : Nat) : ((v k 432 1370) = 0) → ((v k 216 685) = 0) → False := m2x01 (v k 432 1369) (v k 216 685) (eqAt k 72 1369)

private theorem l2221 (k : Nat) : ((v k 432 1370) = 1) → ((v k 432 1369) = 1) → False := m2x10 (v k 432 1369) (v k 216 685) (eqAt k 72 1369)

private theorem l2222 (k : Nat) : ((v k 432 1370) = 1) → ((v k 216 685) = 1) → False := m2x11 (v k 432 1369) (v k 216 685) (eqAt k 72 1369)

private theorem l2232 (k : Nat) : ((v k 432 1370) = 3) → ((v k 432 1369) ≠ 2) → ((v k 216 685) ≠ 2) → False := m2y32 (v k 432 1369) (v k 216 685) (eqAt k 72 1369)

private theorem l2234 (k : Nat) : ((v k 648 2019) = 0) → ((v k 216 673) = 0) → False := m3x01 (v k 648 2018) (v k 216 673) (eqAt k 108 2018)

private theorem l2251 (k : Nat) : ((v k 648 2020) = 1) → ((v k 648 2019) ≠ 0) → ((v k 324 1010) ≠ 0) → False := m2y10 (v k 648 2019) (v k 324 1010) (eqAt k 108 2019)

private theorem l2254 (k : Nat) : ((v k 648 2020) = 2) → ((v k 648 2019) ≠ 0) → ((v k 324 1010) ≠ 0) → False := m2y20 (v k 648 2019) (v k 324 1010) (eqAt k 108 2019)

private theorem l2258 (k : Nat) : ((v k 648 2020) = 3) → ((v k 648 2019) ≠ 0) → ((v k 324 1010) ≠ 0) → False := m2y30 (v k 648 2019) (v k 324 1010) (eqAt k 108 2019)

private theorem l2261 (k : Nat) : ((v k 648 2021) = 0) → ((v k 648 2020) = 0) → False := monex00 (v k 648 2020) (eqAt k 108 2020)

private theorem l2266 (k : Nat) : ((v k 648 2021) = 2) → ((v k 648 2020) ≠ 1) → False := money21 (v k 648 2020) (eqAt k 108 2020)

private theorem l2269 (k : Nat) : ((v k 648 2021) = 3) → ((v k 648 2020) ≠ 1) → False := money31 (v k 648 2020) (eqAt k 108 2020)

private theorem l2276 (k : Nat) : ((v k 648 2022) = 1) → ((v k 216 674) = 1) → False := m23x12 (v k 648 2021) (v k 324 1011) (v k 216 674) (eqAt k 108 2021)

private theorem l2281 (k : Nat) : ((v k 648 2022) = 2) → ((v k 648 2021) ≠ 0) → ((v k 324 1011) ≠ 0) → ((v k 216 674) ≠ 0) → False := m23y20 (v k 648 2021) (v k 324 1011) (v k 216 674) (eqAt k 108 2021)

private theorem l2286 (k : Nat) : ((v k 648 2022) = 3) → ((v k 648 2021) ≠ 0) → ((v k 324 1011) ≠ 0) → ((v k 216 674) ≠ 0) → False := m23y30 (v k 648 2021) (v k 324 1011) (v k 216 674) (eqAt k 108 2021)

private theorem l2289 (k : Nat) : ((v k 648 2023) = 0) → ((v k 648 2022) = 0) → False := monex00 (v k 648 2022) (eqAt k 108 2022)

private theorem l2294 (k : Nat) : ((v k 648 2023) = 2) → ((v k 648 2022) ≠ 1) → False := money21 (v k 648 2022) (eqAt k 108 2022)

private theorem l2297 (k : Nat) : ((v k 648 2023) = 3) → ((v k 648 2022) ≠ 1) → False := money31 (v k 648 2022) (eqAt k 108 2022)

private theorem l2300 (k : Nat) : ((v k 648 2024) = 0) → ((v k 324 1012) = 0) → False := m2x01 (v k 648 2023) (v k 324 1012) (eqAt k 108 2023)

private theorem l2301 (k : Nat) : ((v k 648 2024) = 1) → ((v k 648 2023) = 1) → False := m2x10 (v k 648 2023) (v k 324 1012) (eqAt k 108 2023)

private theorem l2314 (k : Nat) : ((v k 648 2025) = 0) → ((v k 216 675) = 0) → False := m3x01 (v k 648 2024) (v k 216 675) (eqAt k 108 2024)

private theorem l2317 (k : Nat) : ((v k 648 2025) = 1) → ((v k 648 2024) ≠ 0) → ((v k 216 675) ≠ 0) → False := m3y10 (v k 648 2024) (v k 216 675) (eqAt k 108 2024)

private theorem l2320 (k : Nat) : ((v k 648 2025) = 2) → ((v k 648 2024) ≠ 0) → ((v k 216 675) ≠ 0) → False := m3y20 (v k 648 2024) (v k 216 675) (eqAt k 108 2024)

private theorem l2321 (k : Nat) : ((v k 648 2025) = 2) → ((v k 648 2024) ≠ 1) → ((v k 216 675) ≠ 1) → False := m3y21 (v k 648 2024) (v k 216 675) (eqAt k 108 2024)

private theorem l2324 (k : Nat) : ((v k 648 2025) = 3) → ((v k 648 2024) ≠ 0) → ((v k 216 675) ≠ 0) → False := m3y30 (v k 648 2024) (v k 216 675) (eqAt k 108 2024)

private theorem l2325 (k : Nat) : ((v k 648 2025) = 3) → ((v k 648 2024) ≠ 1) → ((v k 216 675) ≠ 1) → False := m3y31 (v k 648 2024) (v k 216 675) (eqAt k 108 2024)

private theorem l2327 (k : Nat) : ((v k 648 2026) = 0) → ((v k 648 2025) = 0) → False := m2x00 (v k 648 2025) (v k 324 1013) (eqAt k 108 2025)

private theorem l2328 (k : Nat) : ((v k 648 2026) = 0) → ((v k 324 1013) = 0) → False := m2x01 (v k 648 2025) (v k 324 1013) (eqAt k 108 2025)

private theorem l2330 (k : Nat) : ((v k 648 2026) = 1) → ((v k 324 1013) = 1) → False := m2x11 (v k 648 2025) (v k 324 1013) (eqAt k 108 2025)

private theorem l2334 (k : Nat) : ((v k 648 2026) = 2) → ((v k 648 2025) ≠ 0) → ((v k 324 1013) ≠ 0) → False := m2y20 (v k 648 2025) (v k 324 1013) (eqAt k 108 2025)

private theorem l2338 (k : Nat) : ((v k 648 2026) = 3) → ((v k 648 2025) ≠ 0) → ((v k 324 1013) ≠ 0) → False := m2y30 (v k 648 2025) (v k 324 1013) (eqAt k 108 2025)

private theorem l2341 (k : Nat) : ((v k 648 2027) = 0) → ((v k 648 2026) = 0) → False := monex00 (v k 648 2026) (eqAt k 108 2026)

private theorem l2343 (k : Nat) : ((v k 648 2027) = 1) → ((v k 648 2026) ≠ 0) → False := money10 (v k 648 2026) (eqAt k 108 2026)

private theorem l2346 (k : Nat) : ((v k 648 2027) = 2) → ((v k 648 2026) ≠ 1) → False := money21 (v k 648 2026) (eqAt k 108 2026)

private theorem l2349 (k : Nat) : ((v k 648 2027) = 3) → ((v k 648 2026) ≠ 1) → False := money31 (v k 648 2026) (eqAt k 108 2026)

private theorem l2353 (k : Nat) : ((v k 648 2028) = 0) → ((v k 216 676) = 0) → False := m23x02 (v k 648 2027) (v k 324 1014) (v k 216 676) (eqAt k 108 2027)

private theorem l2356 (k : Nat) : ((v k 648 2028) = 1) → ((v k 216 676) = 1) → False := m23x12 (v k 648 2027) (v k 324 1014) (v k 216 676) (eqAt k 108 2027)

private theorem l2361 (k : Nat) : ((v k 648 2028) = 2) → ((v k 648 2027) ≠ 0) → ((v k 324 1014) ≠ 0) → ((v k 216 676) ≠ 0) → False := m23y20 (v k 648 2027) (v k 324 1014) (v k 216 676) (eqAt k 108 2027)

private theorem l2362 (k : Nat) : ((v k 648 2028) = 2) → ((v k 648 2027) ≠ 1) → ((v k 324 1014) ≠ 1) → ((v k 216 676) ≠ 1) → False := m23y21 (v k 648 2027) (v k 324 1014) (v k 216 676) (eqAt k 108 2027)

private theorem l2364 (k : Nat) : ((v k 648 2028) = 3) → ((v k 324 1014) = 3) → False := m23x31 (v k 648 2027) (v k 324 1014) (v k 216 676) (eqAt k 108 2027)

private theorem l2367 (k : Nat) : ((v k 648 2028) = 3) → ((v k 648 2027) ≠ 1) → ((v k 324 1014) ≠ 1) → ((v k 216 676) ≠ 1) → False := m23y31 (v k 648 2027) (v k 324 1014) (v k 216 676) (eqAt k 108 2027)

private theorem l2371 (k : Nat) : ((v k 648 2034) = 0) → ((v k 216 678) = 0) → False := m23x02 (v k 648 2033) (v k 324 1017) (v k 216 678) (eqAt k 108 2033)

private theorem l2389 (k : Nat) : ((v k 648 2035) = 1) → ((v k 648 2034) ≠ 0) → False := money10 (v k 648 2034) (eqAt k 108 2034)

private theorem l2391 (k : Nat) : ((v k 648 2035) = 2) → ((v k 648 2034) ≠ 0) → False := money20 (v k 648 2034) (eqAt k 108 2034)

private theorem l2394 (k : Nat) : ((v k 648 2035) = 3) → ((v k 648 2034) ≠ 0) → False := money30 (v k 648 2034) (eqAt k 108 2034)

private theorem l2396 (k : Nat) : ((v k 648 2035) = 3) → ((v k 648 2034) ≠ 2) → False := money32 (v k 648 2034) (eqAt k 108 2034)

private theorem l2397 (k : Nat) : ((v k 648 2036) = 0) → ((v k 648 2035) = 0) → False := m2x00 (v k 648 2035) (v k 324 1018) (eqAt k 108 2035)

private theorem l2414 (k : Nat) : ((v k 648 2037) = 1) → ((v k 216 679) = 1) → False := m3x11 (v k 648 2036) (v k 216 679) (eqAt k 108 2036)

private theorem l2418 (k : Nat) : ((v k 648 2037) = 2) → ((v k 648 2036) ≠ 0) → ((v k 216 679) ≠ 0) → False := m3y20 (v k 648 2036) (v k 216 679) (eqAt k 108 2036)

private theorem l2422 (k : Nat) : ((v k 648 2037) = 3) → ((v k 648 2036) ≠ 0) → ((v k 216 679) ≠ 0) → False := m3y30 (v k 648 2036) (v k 216 679) (eqAt k 108 2036)

private theorem l2426 (k : Nat) : ((v k 648 2043) = 0) → ((v k 216 681) = 0) → False := m3x01 (v k 648 2042) (v k 216 681) (eqAt k 108 2042)

private theorem l2443 (k : Nat) : ((v k 648 2044) = 1) → ((v k 648 2043) ≠ 0) → ((v k 324 1022) ≠ 0) → False := m2y10 (v k 648 2043) (v k 324 1022) (eqAt k 108 2043)

private theorem l2446 (k : Nat) : ((v k 648 2044) = 2) → ((v k 648 2043) ≠ 0) → ((v k 324 1022) ≠ 0) → False := m2y20 (v k 648 2043) (v k 324 1022) (eqAt k 108 2043)

private theorem l2450 (k : Nat) : ((v k 648 2044) = 3) → ((v k 648 2043) ≠ 0) → ((v k 324 1022) ≠ 0) → False := m2y30 (v k 648 2043) (v k 324 1022) (eqAt k 108 2043)

private theorem l2453 (k : Nat) : ((v k 648 2045) = 0) → ((v k 648 2044) = 0) → False := monex00 (v k 648 2044) (eqAt k 108 2044)

private theorem l2468 (k : Nat) : ((v k 648 2046) = 1) → ((v k 216 682) = 1) → False := m23x12 (v k 648 2045) (v k 324 1023) (v k 216 682) (eqAt k 108 2045)

private theorem l2473 (k : Nat) : ((v k 648 2046) = 2) → ((v k 648 2045) ≠ 0) → ((v k 324 1023) ≠ 0) → ((v k 216 682) ≠ 0) → False := m23y20 (v k 648 2045) (v k 324 1023) (v k 216 682) (eqAt k 108 2045)

private theorem l2478 (k : Nat) : ((v k 648 2046) = 3) → ((v k 648 2045) ≠ 0) → ((v k 324 1023) ≠ 0) → ((v k 216 682) ≠ 0) → False := m23y30 (v k 648 2045) (v k 324 1023) (v k 216 682) (eqAt k 108 2045)

private theorem l2482 (k : Nat) : ((v k 648 2050) = 0) → ((v k 324 1025) = 0) → False := m2x01 (v k 648 2049) (v k 324 1025) (eqAt k 108 2049)

private theorem l2497 (k : Nat) : ((v k 648 2051) = 1) → ((v k 648 2050) ≠ 0) → False := money10 (v k 648 2050) (eqAt k 108 2050)

private theorem l2499 (k : Nat) : ((v k 648 2051) = 2) → ((v k 648 2050) ≠ 0) → False := money20 (v k 648 2050) (eqAt k 108 2050)

private theorem l2502 (k : Nat) : ((v k 648 2051) = 3) → ((v k 648 2050) ≠ 0) → False := money30 (v k 648 2050) (eqAt k 108 2050)

private theorem l2505 (k : Nat) : ((v k 648 2052) = 0) → ((v k 648 2051) = 0) → False := m23x00 (v k 648 2051) (v k 324 1026) (v k 216 684) (eqAt k 108 2051)

private theorem l2506 (k : Nat) : ((v k 648 2052) = 0) → ((v k 324 1026) = 0) → False := m23x01 (v k 648 2051) (v k 324 1026) (v k 216 684) (eqAt k 108 2051)

private theorem l2525 (k : Nat) : ((v k 648 2053) = 1) → ((v k 648 2052) ≠ 0) → False := money10 (v k 648 2052) (eqAt k 108 2052)

private theorem l2527 (k : Nat) : ((v k 648 2053) = 2) → ((v k 648 2052) ≠ 0) → False := money20 (v k 648 2052) (eqAt k 108 2052)

private theorem l2530 (k : Nat) : ((v k 648 2053) = 3) → ((v k 648 2052) ≠ 0) → False := money30 (v k 648 2052) (eqAt k 108 2052)

private theorem l2532 (k : Nat) : ((v k 648 2053) = 3) → ((v k 648 2052) ≠ 2) → False := money32 (v k 648 2052) (eqAt k 108 2052)

private theorem l2533 (k : Nat) : ((v k 648 2054) = 0) → ((v k 648 2053) = 0) → False := m2x00 (v k 648 2053) (v k 324 1027) (eqAt k 108 2053)

private theorem l2534 (k : Nat) : ((v k 648 2054) = 0) → ((v k 324 1027) = 0) → False := m2x01 (v k 648 2053) (v k 324 1027) (eqAt k 108 2053)

private theorem l2541 (k : Nat) : ((v k 648 2054) = 2) → ((v k 648 2053) ≠ 1) → ((v k 324 1027) ≠ 1) → False := m2y21 (v k 648 2053) (v k 324 1027) (eqAt k 108 2053)

private theorem l2545 (k : Nat) : ((v k 648 2054) = 3) → ((v k 648 2053) ≠ 1) → ((v k 324 1027) ≠ 1) → False := m2y31 (v k 648 2053) (v k 324 1027) (eqAt k 108 2053)

private theorem l2548 (k : Nat) : ((v k 648 2055) = 0) → ((v k 216 685) = 0) → False := m3x01 (v k 648 2054) (v k 216 685) (eqAt k 108 2054)

private theorem l2549 (k : Nat) : ((v k 648 2055) = 1) → ((v k 648 2054) = 1) → False := m3x10 (v k 648 2054) (v k 216 685) (eqAt k 108 2054)

private theorem l2551 (k : Nat) : ((v k 648 2055) = 1) → ((v k 648 2054) ≠ 0) → ((v k 216 685) ≠ 0) → False := m3y10 (v k 648 2054) (v k 216 685) (eqAt k 108 2054)

private theorem l2554 (k : Nat) : ((v k 648 2055) = 2) → ((v k 648 2054) ≠ 0) → ((v k 216 685) ≠ 0) → False := m3y20 (v k 648 2054) (v k 216 685) (eqAt k 108 2054)

private theorem l2560 (k : Nat) : ((v k 648 2055) = 3) → ((v k 648 2054) ≠ 2) → ((v k 216 685) ≠ 2) → False := m3y32 (v k 648 2054) (v k 216 685) (eqAt k 108 2054)

private theorem l2562 (k : Nat) : ((v k 1296 4041) = 0) → ((v k 432 1347) = 0) → False := m3x01 (v k 1296 4040) (v k 432 1347) (eqAt k 216 4040)

private theorem l2578 (k : Nat) : ((v k 1296 4042) = 1) → ((v k 648 2021) = 1) → False := m2x11 (v k 1296 4041) (v k 648 2021) (eqAt k 216 4041)

private theorem l2579 (k : Nat) : ((v k 1296 4042) = 1) → ((v k 1296 4041) ≠ 0) → ((v k 648 2021) ≠ 0) → False := m2y10 (v k 1296 4041) (v k 648 2021) (eqAt k 216 4041)

private theorem l2582 (k : Nat) : ((v k 1296 4042) = 2) → ((v k 1296 4041) ≠ 0) → ((v k 648 2021) ≠ 0) → False := m2y20 (v k 1296 4041) (v k 648 2021) (eqAt k 216 4041)

private theorem l2586 (k : Nat) : ((v k 1296 4042) = 3) → ((v k 1296 4041) ≠ 0) → ((v k 648 2021) ≠ 0) → False := m2y30 (v k 1296 4041) (v k 648 2021) (eqAt k 216 4041)

private theorem l2589 (k : Nat) : ((v k 1296 4043) = 0) → ((v k 1296 4042) = 0) → False := monex00 (v k 1296 4042) (eqAt k 216 4042)

private theorem l2594 (k : Nat) : ((v k 1296 4043) = 2) → ((v k 1296 4042) ≠ 1) → False := money21 (v k 1296 4042) (eqAt k 216 4042)

private theorem l2596 (k : Nat) : ((v k 1296 4043) = 3) → ((v k 1296 4042) ≠ 0) → False := money30 (v k 1296 4042) (eqAt k 216 4042)

private theorem l2598 (k : Nat) : ((v k 1296 4043) = 3) → ((v k 1296 4042) ≠ 2) → False := money32 (v k 1296 4042) (eqAt k 216 4042)

private theorem l2600 (k : Nat) : ((v k 1296 4044) = 0) → ((v k 648 2022) = 0) → False := m23x01 (v k 1296 4043) (v k 648 2022) (v k 432 1348) (eqAt k 216 4043)

private theorem l2601 (k : Nat) : ((v k 1296 4044) = 0) → ((v k 432 1348) = 0) → False := m23x02 (v k 1296 4043) (v k 648 2022) (v k 432 1348) (eqAt k 216 4043)

private theorem l2602 (k : Nat) : ((v k 1296 4044) = 1) → ((v k 1296 4043) = 1) → False := m23x10 (v k 1296 4043) (v k 648 2022) (v k 432 1348) (eqAt k 216 4043)

private theorem l2608 (k : Nat) : ((v k 1296 4044) = 2) → ((v k 432 1348) = 2) → False := m23x22 (v k 1296 4043) (v k 648 2022) (v k 432 1348) (eqAt k 216 4043)

private theorem l2619 (k : Nat) : ((v k 1296 4045) = 1) → ((v k 1296 4044) ≠ 0) → False := money10 (v k 1296 4044) (eqAt k 216 4044)

private theorem l2621 (k : Nat) : ((v k 1296 4045) = 2) → ((v k 1296 4044) ≠ 0) → False := money20 (v k 1296 4044) (eqAt k 216 4044)

private theorem l2624 (k : Nat) : ((v k 1296 4045) = 3) → ((v k 1296 4044) ≠ 0) → False := money30 (v k 1296 4044) (eqAt k 216 4044)

private theorem l2627 (k : Nat) : ((v k 1296 4046) = 0) → ((v k 1296 4045) = 0) → False := m2x00 (v k 1296 4045) (v k 648 2023) (eqAt k 216 4045)

private theorem l2644 (k : Nat) : ((v k 1296 4047) = 1) → ((v k 432 1349) = 1) → False := m3x11 (v k 1296 4046) (v k 432 1349) (eqAt k 216 4046)

private theorem l2648 (k : Nat) : ((v k 1296 4047) = 2) → ((v k 1296 4046) ≠ 0) → ((v k 432 1349) ≠ 0) → False := m3y20 (v k 1296 4046) (v k 432 1349) (eqAt k 216 4046)

private theorem l2652 (k : Nat) : ((v k 1296 4047) = 3) → ((v k 1296 4046) ≠ 0) → ((v k 432 1349) ≠ 0) → False := m3y30 (v k 1296 4046) (v k 432 1349) (eqAt k 216 4046)

private theorem l2655 (k : Nat) : ((v k 1296 4048) = 0) → ((v k 1296 4047) = 0) → False := m2x00 (v k 1296 4047) (v k 648 2024) (eqAt k 216 4047)

private theorem l2671 (k : Nat) : ((v k 1296 4049) = 1) → ((v k 1296 4048) ≠ 0) → False := money10 (v k 1296 4048) (eqAt k 216 4048)

private theorem l2673 (k : Nat) : ((v k 1296 4049) = 2) → ((v k 1296 4048) ≠ 0) → False := money20 (v k 1296 4048) (eqAt k 216 4048)

private theorem l2676 (k : Nat) : ((v k 1296 4049) = 3) → ((v k 1296 4048) ≠ 0) → False := money30 (v k 1296 4048) (eqAt k 216 4048)

private theorem l2678 (k : Nat) : ((v k 1296 4049) = 3) → ((v k 1296 4048) ≠ 2) → False := money32 (v k 1296 4048) (eqAt k 216 4048)

private theorem l2679 (k : Nat) : ((v k 1296 4050) = 0) → ((v k 1296 4049) = 0) → False := m23x00 (v k 1296 4049) (v k 648 2025) (v k 432 1350) (eqAt k 216 4049)

private theorem l2699 (k : Nat) : ((v k 1296 4051) = 1) → ((v k 1296 4050) ≠ 0) → False := money10 (v k 1296 4050) (eqAt k 216 4050)

private theorem l2701 (k : Nat) : ((v k 1296 4051) = 2) → ((v k 1296 4050) ≠ 0) → False := money20 (v k 1296 4050) (eqAt k 216 4050)

private theorem l2704 (k : Nat) : ((v k 1296 4051) = 3) → ((v k 1296 4050) ≠ 0) → False := money30 (v k 1296 4050) (eqAt k 216 4050)

private theorem l2707 (k : Nat) : ((v k 1296 4052) = 0) → ((v k 1296 4051) = 0) → False := m2x00 (v k 1296 4051) (v k 648 2026) (eqAt k 216 4051)

private theorem l2715 (k : Nat) : ((v k 1296 4052) = 2) → ((v k 1296 4051) ≠ 1) → ((v k 648 2026) ≠ 1) → False := m2y21 (v k 1296 4051) (v k 648 2026) (eqAt k 216 4051)

private theorem l2719 (k : Nat) : ((v k 1296 4052) = 3) → ((v k 1296 4051) ≠ 1) → ((v k 648 2026) ≠ 1) → False := m2y31 (v k 1296 4051) (v k 648 2026) (eqAt k 216 4051)

private theorem l2722 (k : Nat) : ((v k 1296 4053) = 0) → ((v k 432 1351) = 0) → False := m3x01 (v k 1296 4052) (v k 432 1351) (eqAt k 216 4052)

private theorem l2723 (k : Nat) : ((v k 1296 4053) = 1) → ((v k 1296 4052) = 1) → False := m3x10 (v k 1296 4052) (v k 432 1351) (eqAt k 216 4052)

private theorem l2724 (k : Nat) : ((v k 1296 4053) = 1) → ((v k 432 1351) = 1) → False := m3x11 (v k 1296 4052) (v k 432 1351) (eqAt k 216 4052)

private theorem l2728 (k : Nat) : ((v k 1296 4053) = 2) → ((v k 1296 4052) ≠ 0) → ((v k 432 1351) ≠ 0) → False := m3y20 (v k 1296 4052) (v k 432 1351) (eqAt k 216 4052)

private theorem l2732 (k : Nat) : ((v k 1296 4053) = 3) → ((v k 1296 4052) ≠ 0) → ((v k 432 1351) ≠ 0) → False := m3y30 (v k 1296 4052) (v k 432 1351) (eqAt k 216 4052)

private theorem l2734 (k : Nat) : ((v k 1296 4053) = 3) → ((v k 1296 4052) ≠ 2) → ((v k 432 1351) ≠ 2) → False := m3y32 (v k 1296 4052) (v k 432 1351) (eqAt k 216 4052)

private theorem l2735 (k : Nat) : ((v k 1296 4054) = 0) → ((v k 1296 4053) = 0) → False := m2x00 (v k 1296 4053) (v k 648 2027) (eqAt k 216 4053)

private theorem l2736 (k : Nat) : ((v k 1296 4054) = 0) → ((v k 648 2027) = 0) → False := m2x01 (v k 1296 4053) (v k 648 2027) (eqAt k 216 4053)

private theorem l2739 (k : Nat) : ((v k 1296 4054) = 1) → ((v k 1296 4053) ≠ 0) → ((v k 648 2027) ≠ 0) → False := m2y10 (v k 1296 4053) (v k 648 2027) (eqAt k 216 4053)

private theorem l2742 (k : Nat) : ((v k 1296 4054) = 2) → ((v k 1296 4053) ≠ 0) → ((v k 648 2027) ≠ 0) → False := m2y20 (v k 1296 4053) (v k 648 2027) (eqAt k 216 4053)

private theorem l2746 (k : Nat) : ((v k 1296 4054) = 3) → ((v k 1296 4053) ≠ 0) → ((v k 648 2027) ≠ 0) → False := m2y30 (v k 1296 4053) (v k 648 2027) (eqAt k 216 4053)

private theorem l2749 (k : Nat) : ((v k 1296 4055) = 0) → ((v k 1296 4054) = 0) → False := monex00 (v k 1296 4054) (eqAt k 216 4054)

private theorem l2751 (k : Nat) : ((v k 1296 4055) = 1) → ((v k 1296 4054) ≠ 0) → False := money10 (v k 1296 4054) (eqAt k 216 4054)

private theorem l2753 (k : Nat) : ((v k 1296 4055) = 2) → ((v k 1296 4054) ≠ 0) → False := money20 (v k 1296 4054) (eqAt k 216 4054)

private theorem l2754 (k : Nat) : ((v k 1296 4055) = 2) → ((v k 1296 4054) ≠ 1) → False := money21 (v k 1296 4054) (eqAt k 216 4054)

private theorem l2756 (k : Nat) : ((v k 1296 4055) = 3) → ((v k 1296 4054) ≠ 0) → False := money30 (v k 1296 4054) (eqAt k 216 4054)

private theorem l2758 (k : Nat) : ((v k 1296 4055) = 3) → ((v k 1296 4054) ≠ 2) → False := money32 (v k 1296 4054) (eqAt k 216 4054)

private theorem l2759 (k : Nat) : ((v k 1296 4056) = 0) → ((v k 1296 4055) = 0) → False := m23x00 (v k 1296 4055) (v k 648 2028) (v k 432 1352) (eqAt k 216 4055)

private theorem l2760 (k : Nat) : ((v k 1296 4056) = 0) → ((v k 648 2028) = 0) → False := m23x01 (v k 1296 4055) (v k 648 2028) (v k 432 1352) (eqAt k 216 4055)

private theorem l2762 (k : Nat) : ((v k 1296 4056) = 1) → ((v k 1296 4055) = 1) → False := m23x10 (v k 1296 4055) (v k 648 2028) (v k 432 1352) (eqAt k 216 4055)

private theorem l2763 (k : Nat) : ((v k 1296 4056) = 1) → ((v k 648 2028) = 1) → False := m23x11 (v k 1296 4055) (v k 648 2028) (v k 432 1352) (eqAt k 216 4055)

private theorem l2768 (k : Nat) : ((v k 1296 4056) = 2) → ((v k 432 1352) = 2) → False := m23x22 (v k 1296 4055) (v k 648 2028) (v k 432 1352) (eqAt k 216 4055)

private theorem l2778 (k : Nat) : ((v k 1296 4071) = 0) → ((v k 432 1357) = 0) → False := m3x01 (v k 1296 4070) (v k 432 1357) (eqAt k 216 4070)

private theorem l2795 (k : Nat) : ((v k 1296 4072) = 1) → ((v k 1296 4071) ≠ 0) → ((v k 648 2036) ≠ 0) → False := m2y10 (v k 1296 4071) (v k 648 2036) (eqAt k 216 4071)

private theorem l2798 (k : Nat) : ((v k 1296 4072) = 2) → ((v k 1296 4071) ≠ 0) → ((v k 648 2036) ≠ 0) → False := m2y20 (v k 1296 4071) (v k 648 2036) (eqAt k 216 4071)

private theorem l2802 (k : Nat) : ((v k 1296 4072) = 3) → ((v k 1296 4071) ≠ 0) → ((v k 648 2036) ≠ 0) → False := m2y30 (v k 1296 4071) (v k 648 2036) (eqAt k 216 4071)

private theorem l2805 (k : Nat) : ((v k 1296 4073) = 0) → ((v k 1296 4072) = 0) → False := monex00 (v k 1296 4072) (eqAt k 216 4072)

private theorem l2810 (k : Nat) : ((v k 1296 4073) = 2) → ((v k 1296 4072) ≠ 1) → False := money21 (v k 1296 4072) (eqAt k 216 4072)

private theorem l2812 (k : Nat) : ((v k 1296 4073) = 3) → ((v k 1296 4072) ≠ 0) → False := money30 (v k 1296 4072) (eqAt k 216 4072)

private theorem l2814 (k : Nat) : ((v k 1296 4073) = 3) → ((v k 1296 4072) ≠ 2) → False := money32 (v k 1296 4072) (eqAt k 216 4072)

private theorem l2816 (k : Nat) : ((v k 1296 4074) = 0) → ((v k 648 2037) = 0) → False := m23x01 (v k 1296 4073) (v k 648 2037) (v k 432 1358) (eqAt k 216 4073)

private theorem l2818 (k : Nat) : ((v k 1296 4074) = 1) → ((v k 1296 4073) = 1) → False := m23x10 (v k 1296 4073) (v k 648 2037) (v k 432 1358) (eqAt k 216 4073)

private theorem l2824 (k : Nat) : ((v k 1296 4074) = 2) → ((v k 432 1358) = 2) → False := m23x22 (v k 1296 4073) (v k 648 2037) (v k 432 1358) (eqAt k 216 4073)

private theorem l2834 (k : Nat) : ((v k 1296 4089) = 0) → ((v k 432 1363) = 0) → False := m3x01 (v k 1296 4088) (v k 432 1363) (eqAt k 216 4088)

private theorem l2851 (k : Nat) : ((v k 1296 4090) = 1) → ((v k 1296 4089) ≠ 0) → ((v k 648 2045) ≠ 0) → False := m2y10 (v k 1296 4089) (v k 648 2045) (eqAt k 216 4089)

private theorem l2854 (k : Nat) : ((v k 1296 4090) = 2) → ((v k 1296 4089) ≠ 0) → ((v k 648 2045) ≠ 0) → False := m2y20 (v k 1296 4089) (v k 648 2045) (eqAt k 216 4089)

private theorem l2858 (k : Nat) : ((v k 1296 4090) = 3) → ((v k 1296 4089) ≠ 0) → ((v k 648 2045) ≠ 0) → False := m2y30 (v k 1296 4089) (v k 648 2045) (eqAt k 216 4089)

private theorem l2861 (k : Nat) : ((v k 1296 4091) = 0) → ((v k 1296 4090) = 0) → False := monex00 (v k 1296 4090) (eqAt k 216 4090)

private theorem l2866 (k : Nat) : ((v k 1296 4091) = 2) → ((v k 1296 4090) ≠ 1) → False := money21 (v k 1296 4090) (eqAt k 216 4090)

private theorem l2868 (k : Nat) : ((v k 1296 4091) = 3) → ((v k 1296 4090) ≠ 0) → False := money30 (v k 1296 4090) (eqAt k 216 4090)

private theorem l2870 (k : Nat) : ((v k 1296 4091) = 3) → ((v k 1296 4090) ≠ 2) → False := money32 (v k 1296 4090) (eqAt k 216 4090)

private theorem l2872 (k : Nat) : ((v k 1296 4092) = 0) → ((v k 648 2046) = 0) → False := m23x01 (v k 1296 4091) (v k 648 2046) (v k 432 1364) (eqAt k 216 4091)

private theorem l2874 (k : Nat) : ((v k 1296 4092) = 1) → ((v k 1296 4091) = 1) → False := m23x10 (v k 1296 4091) (v k 648 2046) (v k 432 1364) (eqAt k 216 4091)

private theorem l2880 (k : Nat) : ((v k 1296 4092) = 2) → ((v k 432 1364) = 2) → False := m23x22 (v k 1296 4091) (v k 648 2046) (v k 432 1364) (eqAt k 216 4091)

private theorem l2890 (k : Nat) : ((v k 1296 4107) = 0) → ((v k 432 1369) = 0) → False := m3x01 (v k 1296 4106) (v k 432 1369) (eqAt k 216 4106)

private theorem l2906 (k : Nat) : ((v k 1296 4108) = 1) → ((v k 648 2054) = 1) → False := m2x11 (v k 1296 4107) (v k 648 2054) (eqAt k 216 4107)

private theorem l2907 (k : Nat) : ((v k 1296 4108) = 1) → ((v k 1296 4107) ≠ 0) → ((v k 648 2054) ≠ 0) → False := m2y10 (v k 1296 4107) (v k 648 2054) (eqAt k 216 4107)

private theorem l2910 (k : Nat) : ((v k 1296 4108) = 2) → ((v k 1296 4107) ≠ 0) → ((v k 648 2054) ≠ 0) → False := m2y20 (v k 1296 4107) (v k 648 2054) (eqAt k 216 4107)

private theorem l2914 (k : Nat) : ((v k 1296 4108) = 3) → ((v k 1296 4107) ≠ 0) → ((v k 648 2054) ≠ 0) → False := m2y30 (v k 1296 4107) (v k 648 2054) (eqAt k 216 4107)

private theorem l2917 (k : Nat) : ((v k 1296 4109) = 0) → ((v k 1296 4108) = 0) → False := monex00 (v k 1296 4108) (eqAt k 216 4108)

private theorem l2922 (k : Nat) : ((v k 1296 4109) = 2) → ((v k 1296 4108) ≠ 1) → False := money21 (v k 1296 4108) (eqAt k 216 4108)

private theorem l2924 (k : Nat) : ((v k 1296 4109) = 3) → ((v k 1296 4108) ≠ 0) → False := money30 (v k 1296 4108) (eqAt k 216 4108)

private theorem l2926 (k : Nat) : ((v k 1296 4109) = 3) → ((v k 1296 4108) ≠ 2) → False := money32 (v k 1296 4108) (eqAt k 216 4108)

private theorem l2928 (k : Nat) : ((v k 1296 4110) = 0) → ((v k 648 2055) = 0) → False := m23x01 (v k 1296 4109) (v k 648 2055) (v k 432 1370) (eqAt k 216 4109)

private theorem l2930 (k : Nat) : ((v k 1296 4110) = 1) → ((v k 1296 4109) = 1) → False := m23x10 (v k 1296 4109) (v k 648 2055) (v k 432 1370) (eqAt k 216 4109)

private theorem l2934 (k : Nat) : ((v k 1296 4110) = 2) → ((v k 1296 4109) = 2) → False := m23x20 (v k 1296 4109) (v k 648 2055) (v k 432 1370) (eqAt k 216 4109)

private theorem l2936 (k : Nat) : ((v k 1296 4110) = 2) → ((v k 432 1370) = 2) → False := m23x22 (v k 1296 4109) (v k 648 2055) (v k 432 1370) (eqAt k 216 4109)

private theorem l2937 (k : Nat) : ((v k 1296 4110) = 2) → ((v k 1296 4109) ≠ 0) → ((v k 648 2055) ≠ 0) → ((v k 432 1370) ≠ 0) → False := m23y20 (v k 1296 4109) (v k 648 2055) (v k 432 1370) (eqAt k 216 4109)

private theorem l2938 (k : Nat) : ((v k 1296 4110) = 2) → ((v k 1296 4109) ≠ 1) → ((v k 648 2055) ≠ 1) → ((v k 432 1370) ≠ 1) → False := m23y21 (v k 1296 4109) (v k 648 2055) (v k 432 1370) (eqAt k 216 4109)

private theorem l2945 (k : Nat) (h : Excluded k) : ((v k 1296 4044) = 3) → False := h.1

private theorem l2946 (k : Nat) (h : Excluded k) : ((v k 1296 4056) = 3) → False := h.2.1

private theorem l2947 (k : Nat) (h : Excluded k) : ((v k 1296 4074) = 3) → False := h.2.2.1

private theorem l2948 (k : Nat) (h : Excluded k) : ((v k 1296 4092) = 3) → False := h.2.2.2.1

private theorem l2949 (k : Nat) (h : Excluded k) : ((v k 1296 4110) = 3) → False := h.2.2.2.2

private theorem l2950 (k : Nat) : ((v k 1296 4109) = 3) → False := by
    intro a0
    have s2924 : (v k 1296 4108) = 0 := Classical.byContradiction (fun hw => l2924 k a0 hw)
    have s2926 : (v k 1296 4108) = 2 := Classical.byContradiction (fun hw => l2926 k a0 hw)
    exact l1172 k s2924 s2926

private theorem l2953 (k : Nat) : ((v k 1296 4091) = 3) → False := by
    intro a0
    have s2868 : (v k 1296 4090) = 0 := Classical.byContradiction (fun hw => l2868 k a0 hw)
    have s2870 : (v k 1296 4090) = 2 := Classical.byContradiction (fun hw => l2870 k a0 hw)
    exact l1137 k s2868 s2870

private theorem l2956 (k : Nat) : ((v k 1296 4073) = 3) → False := by
    intro a0
    have s2812 : (v k 1296 4072) = 0 := Classical.byContradiction (fun hw => l2812 k a0 hw)
    have s2814 : (v k 1296 4072) = 2 := Classical.byContradiction (fun hw => l2814 k a0 hw)
    exact l1102 k s2812 s2814

private theorem l2959 (k : Nat) : ((v k 1296 4055) = 3) → False := by
    intro a0
    have s2756 : (v k 1296 4054) = 0 := Classical.byContradiction (fun hw => l2756 k a0 hw)
    have s2758 : (v k 1296 4054) = 2 := Classical.byContradiction (fun hw => l2758 k a0 hw)
    exact l1067 k s2756 s2758

private theorem l2961 (k : Nat) : ((v k 432 1350) ≠ 0) → ((v k 432 1351) ≠ 1) → ((v k 432 1351) ≠ 0) → False := by
    intro a0 a1 a2
    have s2087 : (v k 432 1351) ≠ 2 := (fun hw => l2087 k hw a0)
    have s2090 : (v k 432 1351) ≠ 3 := (fun hw => l2090 k hw a0)
    exact l673 k a2 a1 s2087 s2090

private theorem l2962 (k : Nat) : ((v k 432 1351) ≠ 1) → ((v k 432 1351) ≠ 0) → False := by
    intro a0 a1
    have s2961 : (v k 432 1350) = 0 := Classical.byContradiction (fun hw => l2961 k hw a0 a1)
    have s667 : (v k 432 1350) ≠ 1 := (fun hw => l667 k s2961 hw)
    have s2088 : (v k 432 1351) ≠ 2 := (fun hw => l2088 k hw s667)
    have s2091 : (v k 432 1351) ≠ 3 := (fun hw => l2091 k hw s667)
    exact l673 k a1 a0 s2088 s2091

private theorem l2964 (k : Nat) : ((v k 1296 4049) = 3) → False := by
    intro a0
    have s2676 : (v k 1296 4048) = 0 := Classical.byContradiction (fun hw => l2676 k a0 hw)
    have s2678 : (v k 1296 4048) = 2 := Classical.byContradiction (fun hw => l2678 k a0 hw)
    exact l1025 k s2676 s2678

private theorem l2966 (k : Nat) : ((v k 432 1348) ≠ 0) → ((v k 432 1349) ≠ 0) → False := by
    intro a0 a1
    have s2057 : (v k 432 1349) ≠ 1 := (fun hw => l2057 k hw a0)
    have s2059 : (v k 432 1349) ≠ 2 := (fun hw => l2059 k hw a0)
    have s2062 : (v k 432 1349) ≠ 3 := (fun hw => l2062 k hw a0)
    exact l659 k a1 s2057 s2059 s2062

private theorem l2967 (k : Nat) : ((v k 432 1349) ≠ 0) → ((v k 216 675) = 1) → ((v k 432 1350) ≠ 0) → False := by
    intro a0 a1 a2
    have s2069 : (v k 432 1350) ≠ 1 := (fun hw => l2069 k hw a1)
    have s436 : (v k 216 675) ≠ 0 := (fun hw => l436 k hw a1)
    have s2966 : (v k 432 1348) = 0 := Classical.byContradiction (fun hw => l2966 k hw a0)
    have s2042 : (v k 216 674) ≠ 0 := (fun hw => l2042 k s2966 hw)
    have s1693 : (v k 72 225) = 0 := Classical.byContradiction (fun hw => l1693 k a1 s2042 hw)
    have s1540 : (v k 144 450) ≠ 0 := (fun hw => l1540 k hw s1693)
    have s2075 : (v k 432 1350) ≠ 2 := (fun hw => l2075 k hw a0 s436 s1540)
    have s2080 : (v k 432 1350) ≠ 3 := (fun hw => l2080 k hw a0 s436 s1540)
    exact l666 k a2 s2069 s2075 s2080

private theorem l2968 (k : Nat) : ((v k 1296 4043) = 3) → False := by
    intro a0
    have s2596 : (v k 1296 4042) = 0 := Classical.byContradiction (fun hw => l2596 k a0 hw)
    have s2598 : (v k 1296 4042) = 2 := Classical.byContradiction (fun hw => l2598 k a0 hw)
    exact l983 k s2596 s2598

private theorem l2969 (k : Nat) : ((v k 432 1347) ≠ 0) → ((v k 432 1348) ≠ 1) → ((v k 216 674) ≠ 0) → ((v k 432 1348) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2048 : (v k 432 1348) ≠ 2 := (fun hw => l2048 k hw a0 a2)
    have s2052 : (v k 432 1348) ≠ 3 := (fun hw => l2052 k hw a0 a2)
    exact l652 k a3 a1 s2048 s2052

private theorem l2971 (k : Nat) : ((v k 648 2053) = 3) → False := by
    intro a0
    have s2530 : (v k 648 2052) = 0 := Classical.byContradiction (fun hw => l2530 k a0 hw)
    have s2532 : (v k 648 2052) = 2 := Classical.byContradiction (fun hw => l2532 k a0 hw)
    exact l941 k s2530 s2532

private theorem l2972 (k : Nat) : ((v k 324 1026) ≠ 0) → ((v k 324 1027) ≠ 0) → False := by
    intro a0 a1
    have s2033 : (v k 324 1027) ≠ 1 := (fun hw => l2033 k hw a0)
    have s2035 : (v k 324 1027) ≠ 2 := (fun hw => l2035 k hw a0)
    have s2038 : (v k 324 1027) ≠ 3 := (fun hw => l2038 k hw a0)
    exact l638 k a1 s2033 s2035 s2038

private theorem l2973 (k : Nat) : ((v k 648 2054) = 0) → False := by
    intro a0
    have s2971 : (v k 648 2053) ≠ 3 := (fun hw => l2971 k hw)
    have s2533 : (v k 648 2053) ≠ 0 := (fun hw => l2533 k a0 hw)
    have s2534 : (v k 324 1027) ≠ 0 := (fun hw => l2534 k a0 hw)
    have s2972 : (v k 324 1026) = 0 := Classical.byContradiction (fun hw => l2972 k hw s2534)
    have s2506 : (v k 648 2052) ≠ 0 := (fun hw => l2506 k hw s2972)
    have s2525 : (v k 648 2053) ≠ 1 := (fun hw => l2525 k hw s2506)
    have s2527 : (v k 648 2053) ≠ 2 := (fun hw => l2527 k hw s2506)
    exact l946 k s2533 s2525 s2527 s2971

private theorem l2975 (k : Nat) : ((v k 648 2035) = 3) → False := by
    intro a0
    have s2394 : (v k 648 2034) = 0 := Classical.byContradiction (fun hw => l2394 k a0 hw)
    have s2396 : (v k 648 2034) = 2 := Classical.byContradiction (fun hw => l2396 k a0 hw)
    exact l857 k s2394 s2396

private theorem l2979 (k : Nat) : ((v k 54 168) ≠ 0) → ((v k 54 169) ≠ 0) → False := by
    intro a0 a1
    have s1311 : (v k 54 169) ≠ 1 := (fun hw => l1311 k hw a0)
    have s1313 : (v k 54 169) ≠ 2 := (fun hw => l1313 k hw a0)
    have s1316 : (v k 54 169) ≠ 3 := (fun hw => l1316 k hw a0)
    exact l141 k a1 s1311 s1313 s1316

private theorem l2980 (k : Nat) : ((v k 108 338) = 0) → False := by
    intro a0
    have s1469 : (v k 108 337) ≠ 0 := (fun hw => l1469 k a0 hw)
    have s1470 : (v k 54 169) ≠ 0 := (fun hw => l1470 k a0 hw)
    have s2979 : (v k 54 168) = 0 := Classical.byContradiction (fun hw => l2979 k hw s1470)
    have s1442 : (v k 108 336) ≠ 0 := (fun hw => l1442 k hw s2979)
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw s1442)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw s1442)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw s1442)
    exact l253 k s1469 s1461 s1463 s1466

private theorem l2981 (k : Nat) : ((v k 432 1369) = 2) → False := by
    intro a0
    have s2213 : (v k 432 1368) = 0 := Classical.byContradiction (fun hw => l2213 k a0 hw)
    have s2214 : (v k 432 1368) = 1 := Classical.byContradiction (fun hw => l2214 k a0 hw)
    exact l751 k s2213 s2214

private theorem l2982 (k : Nat) : ((v k 432 1369) = 3) → False := by
    intro a0
    have s2216 : (v k 432 1368) = 0 := Classical.byContradiction (fun hw => l2216 k a0 hw)
    have s2218 : (v k 432 1368) = 2 := Classical.byContradiction (fun hw => l2218 k a0 hw)
    exact l752 k s2216 s2218

private theorem l2983 (k : Nat) : ((v k 432 1369) = 1) → ((v k 1296 4109) ≠ 1) → ((v k 1296 4110) = 2) → False := by
    intro a0 a1 a2
    have s2973 : (v k 648 2054) ≠ 0 := (fun hw => l2973 k hw)
    have s2981 : (v k 432 1369) ≠ 2 := (fun hw => l2981 k hw)
    have s2936 : (v k 432 1370) ≠ 2 := (fun hw => l2936 k a2 hw)
    have s2211 : (v k 432 1368) = 0 := Classical.byContradiction (fun hw => l2211 k a0 hw)
    have s2221 : (v k 432 1370) ≠ 1 := (fun hw => l2221 k hw a0)
    have s2192 : (v k 216 684) ≠ 0 := (fun hw => l2192 k s2211 hw)
    have s2938 : (v k 648 2055) = 1 := Classical.byContradiction (fun hw => l2938 k a2 a1 hw s2221)
    have s1829 : (v k 216 685) ≠ 2 := (fun hw => l1829 k hw s2192)
    have s2551 : (v k 216 685) = 0 := Classical.byContradiction (fun hw => l2551 k s2938 s2973 hw)
    have s2232 : (v k 432 1370) ≠ 3 := (fun hw => l2232 k hw s2981 s1829)
    have s2220 : (v k 432 1370) ≠ 0 := (fun hw => l2220 k hw s2551)
    exact l764 k s2220 s2221 s2936 s2232

private theorem l2984 (k : Nat) : ((v k 1296 4109) ≠ 1) → ((v k 1296 4110) = 2) → False := by
    intro a0 a1
    have s2950 : (v k 1296 4109) ≠ 3 := (fun hw => l2950 k hw)
    have s2981 : (v k 432 1369) ≠ 2 := (fun hw => l2981 k hw)
    have s2982 : (v k 432 1369) ≠ 3 := (fun hw => l2982 k hw)
    have s2973 : (v k 648 2054) ≠ 0 := (fun hw => l2973 k hw)
    have s2934 : (v k 1296 4109) ≠ 2 := (fun hw => l2934 k a1 hw)
    have s1177 : (v k 1296 4109) = 0 := Classical.byContradiction (fun hw => l1177 k hw a0 s2934 s2950)
    have s2917 : (v k 1296 4108) ≠ 0 := (fun hw => l2917 k s1177 hw)
    have s2983 : (v k 432 1369) ≠ 1 := (fun hw => l2983 k hw a0 a1)
    have s757 : (v k 432 1369) = 0 := Classical.byContradiction (fun hw => l757 k hw s2983 s2981 s2982)
    have s2890 : (v k 1296 4107) ≠ 0 := (fun hw => l2890 k hw s757)
    have s2907 : (v k 1296 4108) ≠ 1 := (fun hw => l2907 k hw s2890 s2973)
    have s2910 : (v k 1296 4108) ≠ 2 := (fun hw => l2910 k hw s2890 s2973)
    have s1170 : (v k 1296 4108) = 3 := Classical.byContradiction (fun hw => l1170 k s2917 s2907 s2910 hw)
    exact l2914 k s1170 s2890 s2973

private theorem l2986 (k : Nat) : ((v k 216 685) = 2) → False := by
    intro a0
    have s1829 : (v k 216 684) = 0 := Classical.byContradiction (fun hw => l1829 k a0 hw)
    have s1830 : (v k 216 684) = 1 := Classical.byContradiction (fun hw => l1830 k a0 hw)
    exact l499 k s1829 s1830

private theorem l2987 (k : Nat) : ((v k 216 685) = 3) → False := by
    intro a0
    have s1832 : (v k 216 684) = 0 := Classical.byContradiction (fun hw => l1832 k a0 hw)
    have s1834 : (v k 216 684) = 2 := Classical.byContradiction (fun hw => l1834 k a0 hw)
    exact l500 k s1832 s1834

private theorem l2988 (k : Nat) : ((v k 432 1370) = 3) → False := by
    intro a0
    have s2986 : (v k 216 685) ≠ 2 := (fun hw => l2986 k hw)
    have s2981 : (v k 432 1369) ≠ 2 := (fun hw => l2981 k hw)
    exact l2232 k a0 s2981 s2986

private theorem l2989 (k : Nat) : ((v k 432 1370) ≠ 0) → ((v k 1296 4110) = 2) → False := by
    intro a0 a1
    have s2988 : (v k 432 1370) ≠ 3 := (fun hw => l2988 k hw)
    have s2986 : (v k 216 685) ≠ 2 := (fun hw => l2986 k hw)
    have s2987 : (v k 216 685) ≠ 3 := (fun hw => l2987 k hw)
    have s2984 : (v k 1296 4109) = 1 := Classical.byContradiction (fun hw => l2984 k hw a1)
    have s1178 : (v k 1296 4109) ≠ 0 := (fun hw => l1178 k hw s2984)
    have s2936 : (v k 432 1370) ≠ 2 := (fun hw => l2936 k a1 hw)
    have s2937 : (v k 648 2055) = 0 := Classical.byContradiction (fun hw => l2937 k a1 s1178 hw a0)
    have s764 : (v k 432 1370) = 1 := Classical.byContradiction (fun hw => l764 k a0 hw s2936 s2988)
    have s2548 : (v k 216 685) ≠ 0 := (fun hw => l2548 k s2937 hw)
    have s2222 : (v k 216 685) ≠ 1 := (fun hw => l2222 k s764 hw)
    exact l505 k s2548 s2222 s2986 s2987

private theorem l2990 (k : Nat) : ((v k 432 1370) = 0) → False := by
    intro a0
    have s2981 : (v k 432 1369) ≠ 2 := (fun hw => l2981 k hw)
    have s2982 : (v k 432 1369) ≠ 3 := (fun hw => l2982 k hw)
    have s2986 : (v k 216 685) ≠ 2 := (fun hw => l2986 k hw)
    have s2987 : (v k 216 685) ≠ 3 := (fun hw => l2987 k hw)
    have s2219 : (v k 432 1369) ≠ 0 := (fun hw => l2219 k a0 hw)
    have s2220 : (v k 216 685) ≠ 0 := (fun hw => l2220 k a0 hw)
    have s757 : (v k 432 1369) = 1 := Classical.byContradiction (fun hw => l757 k s2219 hw s2981 s2982)
    have s505 : (v k 216 685) = 1 := Classical.byContradiction (fun hw => l505 k s2220 hw s2986 s2987)
    have s2211 : (v k 432 1368) = 0 := Classical.byContradiction (fun hw => l2211 k s757 hw)
    have s1827 : (v k 216 684) = 0 := Classical.byContradiction (fun hw => l1827 k s505 hw)
    exact l2192 k s2211 s1827

private theorem l2991 (k : Nat) : ((v k 1296 4110) = 2) → False := by
    intro a0
    have s2990 : (v k 432 1370) ≠ 0 := (fun hw => l2990 k hw)
    exact l2989 k s2990 a0

private theorem l2994 (k : Nat) : ((v k 432 1357) = 2) → False := by
    intro a0
    have s2129 : (v k 432 1356) = 0 := Classical.byContradiction (fun hw => l2129 k a0 hw)
    have s2130 : (v k 432 1356) = 1 := Classical.byContradiction (fun hw => l2130 k a0 hw)
    exact l695 k s2129 s2130

private theorem l2995 (k : Nat) : ((v k 432 1357) = 3) → False := by
    intro a0
    have s2132 : (v k 432 1356) = 0 := Classical.byContradiction (fun hw => l2132 k a0 hw)
    have s2134 : (v k 432 1356) = 2 := Classical.byContradiction (fun hw => l2134 k a0 hw)
    exact l696 k s2132 s2134

private theorem l2997 (k : Nat) : ((v k 162 511) = 2) → False := by
    intro a0
    have s1617 : (v k 162 510) = 0 := Classical.byContradiction (fun hw => l1617 k a0 hw)
    have s1618 : (v k 162 510) = 1 := Classical.byContradiction (fun hw => l1618 k a0 hw)
    exact l366 k s1617 s1618

private theorem l2998 (k : Nat) : ((v k 216 671) = 3) → False := by
    intro a0
    have s1644 : (v k 216 670) = 0 := Classical.byContradiction (fun hw => l1644 k a0 hw)
    have s1646 : (v k 216 670) = 2 := Classical.byContradiction (fun hw => l1646 k a0 hw)
    exact l402 k s1644 s1646

private theorem l3000 (k : Nat) : ((v k 108 335) = 3) → False := by
    intro a0
    have s1438 : (v k 108 334) = 0 := Classical.byContradiction (fun hw => l1438 k a0 hw)
    have s1440 : (v k 108 334) = 2 := Classical.byContradiction (fun hw => l1440 k a0 hw)
    exact l234 k s1438 s1440

private theorem l3001 (k : Nat) : ((v k 108 335) = 2) → False := by
    intro a0
    have s1435 : (v k 108 334) = 0 := Classical.byContradiction (fun hw => l1435 k a0 hw)
    have s1436 : (v k 108 334) = 1 := Classical.byContradiction (fun hw => l1436 k a0 hw)
    exact l233 k s1435 s1436

private theorem l3002 (k : Nat) : ((v k 108 333) = 3) → ((v k 36 111) ≠ 0) → False := by
    intro a0 a1
    have s1414 : (v k 108 332) = 0 := Classical.byContradiction (fun hw => l1414 k a0 hw a1)
    have s219 : (v k 108 332) ≠ 1 := (fun hw => l219 k s1414 hw)
    have s220 : (v k 108 332) ≠ 2 := (fun hw => l220 k s1414 hw)
    have s1415 : (v k 36 111) = 1 := Classical.byContradiction (fun hw => l1415 k a0 s219 hw)
    have s1416 : (v k 36 111) = 2 := Classical.byContradiction (fun hw => l1416 k a0 s220 hw)
    exact l89 k s1415 s1416

private theorem l3003 (k : Nat) : ((v k 54 166) ≠ 0) → ((v k 54 167) ≠ 0) → False := by
    intro a0 a1
    have s1283 : (v k 54 167) ≠ 1 := (fun hw => l1283 k hw a0)
    have s1285 : (v k 54 167) ≠ 2 := (fun hw => l1285 k hw a0)
    have s1288 : (v k 54 167) ≠ 3 := (fun hw => l1288 k hw a0)
    exact l127 k a1 s1283 s1285 s1288

private theorem l3005 (k : Nat) : ((v k 432 1348) ≠ 0) → ((v k 432 1348) ≠ 2) → ((v k 432 1348) ≠ 1) → ((v k 216 674) ≠ 2) → ((v k 216 674) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s2969 : (v k 432 1347) = 0 := Classical.byContradiction (fun hw => l2969 k hw a2 a4 a0)
    have s652 : (v k 432 1348) = 3 := Classical.byContradiction (fun hw => l652 k a0 a2 a1 hw)
    have s647 : (v k 432 1347) ≠ 2 := (fun hw => l647 k s2969 hw)
    exact l2054 k s652 s647 a3

private theorem l3006 (k : Nat) : ((v k 432 1349) ≠ 0) → ((v k 432 1350) ≠ 2) → ((v k 432 1352) ≠ 2) → ((v k 144 450) ≠ 0) → ((v k 432 1352) ≠ 0) → ((v k 216 675) ≠ 0) → ((v k 216 676) ≠ 2) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s2071 : (v k 432 1350) ≠ 1 := (fun hw => l2071 k hw a0 a5 a3)
    have s2080 : (v k 432 1350) ≠ 3 := (fun hw => l2080 k hw a0 a5 a3)
    have s2088 : (v k 432 1351) ≠ 2 := (fun hw => l2088 k hw s2071)
    have s666 : (v k 432 1350) = 0 := Classical.byContradiction (fun hw => l666 k hw s2071 a1 s2080)
    have s2106 : (v k 432 1352) ≠ 3 := (fun hw => l2106 k hw s2088 a6)
    have s2083 : (v k 432 1351) ≠ 0 := (fun hw => l2083 k hw s666)
    have s680 : (v k 432 1352) = 1 := Classical.byContradiction (fun hw => l680 k a4 hw a2 s2106)
    have s2962 : (v k 432 1351) = 1 := Classical.byContradiction (fun hw => l2962 k hw s2083)
    exact l2095 k s680 s2962

private theorem l3007 (k : Nat) (h : Excluded k) : ((v k 216 677) = 1) → ((v k 216 678) = 3) → ((v k 108 332) ≠ 0) → ((v k 648 2028) ≠ 3) → ((v k 648 2027) ≠ 3) → ((v k 648 2027) ≠ 2) → ((v k 324 1014) ≠ 1) → ((v k 648 2024) ≠ 0) → ((v k 324 1010) ≠ 0) → ((v k 216 676) ≠ 2) → ((v k 108 339) ≠ 2) → ((v k 54 168) ≠ 2) → ((v k 54 168) ≠ 1) → ((v k 108 336) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    have s2959 : (v k 1296 4055) ≠ 3 := (fun hw => l2959 k hw)
    have s2946 : (v k 1296 4056) ≠ 3 := (fun hw => l2946 k h hw)
    have s3000 : (v k 108 335) ≠ 3 := (fun hw => l3000 k hw)
    have s3001 : (v k 108 335) ≠ 2 := (fun hw => l3001 k hw)
    have s2998 : (v k 216 671) ≠ 3 := (fun hw => l2998 k hw)
    have s2945 : (v k 1296 4044) ≠ 3 := (fun hw => l2945 k h hw)
    have s2968 : (v k 1296 4043) ≠ 3 := (fun hw => l2968 k hw)
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw a13)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw a13)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw a13)
    have s253 : (v k 108 337) = 0 := Classical.byContradiction (fun hw => l253 k hw s1461 s1463 s1466)
    have s1878 : (v k 324 1011) ≠ 0 := (fun hw => l1878 k hw s253)
    have s1676 : (v k 216 674) ≠ 0 := (fun hw => l1676 k hw s253)
    have s450 : (v k 216 677) ≠ 0 := (fun hw => l450 k hw a0)
    have s453 : (v k 216 677) ≠ 2 := (fun hw => l453 k a0 hw)
    have s1718 : (v k 216 676) ≠ 1 := (fun hw => l1718 k a0 hw)
    have s1719 : (v k 216 676) = 0 := Classical.byContradiction (fun hw => l1719 k a0 hw)
    have s1744 : (v k 72 226) = 2 := Classical.byContradiction (fun hw => l1744 k a1 s453 a10 hw)
    have s1703 : (v k 216 675) ≠ 0 := (fun hw => l1703 k s1719 hw)
    have s2094 : (v k 432 1352) ≠ 0 := (fun hw => l2094 k hw s1719)
    have s2353 : (v k 648 2028) ≠ 0 := (fun hw => l2353 k hw s1719)
    have s178 : (v k 72 226) ≠ 0 := (fun hw => l178 k hw s1744)
    have s1352 : (v k 72 225) ≠ 2 := (fun hw => l1352 k s1744 hw)
    have s2317 : (v k 648 2025) ≠ 1 := (fun hw => l2317 k hw a7 s1703)
    have s2320 : (v k 648 2025) ≠ 2 := (fun hw => l2320 k hw a7 s1703)
    have s2324 : (v k 648 2025) ≠ 3 := (fun hw => l2324 k hw a7 s1703)
    have s1742 : (v k 108 339) = 0 := Classical.byContradiction (fun hw => l1742 k a1 s450 hw s178)
    have s820 : (v k 648 2025) = 0 := Classical.byContradiction (fun hw => l820 k hw s2317 s2320 s2324)
    have s1484 : (v k 36 113) ≠ 0 := (fun hw => l1484 k s1742 hw)
    have s2327 : (v k 648 2026) ≠ 0 := (fun hw => l2327 k hw s820)
    have s1354 : (v k 72 225) = 0 := Classical.byContradiction (fun hw => l1354 k s1744 hw s1484)
    have s2343 : (v k 648 2027) ≠ 1 := (fun hw => l2343 k hw s2327)
    have s170 : (v k 72 225) ≠ 1 := (fun hw => l170 k s1354 hw)
    have s1540 : (v k 144 450) ≠ 0 := (fun hw => l1540 k hw s1354)
    have s834 : (v k 648 2027) = 0 := Classical.byContradiction (fun hw => l834 k hw s2343 a5 a4)
    have s2362 : (v k 648 2028) ≠ 2 := (fun hw => l2362 k hw s2343 a6 s1718)
    have s1355 : (v k 36 113) = 1 := Classical.byContradiction (fun hw => l1355 k s1744 s170 hw)
    have s2736 : (v k 1296 4054) ≠ 0 := (fun hw => l2736 k hw s834)
    have s841 : (v k 648 2028) = 1 := Classical.byContradiction (fun hw => l841 k s2353 hw s2362 a3)
    have s1272 : (v k 36 112) ≠ 1 := (fun hw => l1272 k s1355 hw)
    have s1273 : (v k 36 112) = 0 := Classical.byContradiction (fun hw => l1273 k s1355 hw)
    have s2751 : (v k 1296 4055) ≠ 1 := (fun hw => l2751 k hw s2736)
    have s2753 : (v k 1296 4055) ≠ 2 := (fun hw => l2753 k hw s2736)
    have s2763 : (v k 1296 4056) ≠ 1 := (fun hw => l2763 k hw s841)
    have s94 : (v k 36 112) ≠ 2 := (fun hw => l94 k s1273 hw)
    have s1257 : (v k 36 111) ≠ 0 := (fun hw => l1257 k s1273 hw)
    have s1072 : (v k 1296 4055) = 0 := Classical.byContradiction (fun hw => l1072 k hw s2751 s2753 s2959)
    have s1458 : (v k 108 336) ≠ 3 := (fun hw => l1458 k hw s3001 a11 s94)
    have s2759 : (v k 1296 4056) ≠ 0 := (fun hw => l2759 k hw s1072)
    have s1079 : (v k 1296 4056) = 2 := Classical.byContradiction (fun hw => l1079 k s2759 s2763 hw s2946)
    have s2768 : (v k 432 1352) ≠ 2 := (fun hw => l2768 k s1079 hw)
    have s3002 : (v k 108 333) ≠ 3 := (fun hw => l3002 k hw s1257)
    have s1407 : (v k 108 333) ≠ 1 := (fun hw => l1407 k hw a2 s1257)
    have s1410 : (v k 108 333) ≠ 2 := (fun hw => l1410 k hw a2 s1257)
    have s225 : (v k 108 333) = 0 := Classical.byContradiction (fun hw => l225 k hw s1407 s1410 s3002)
    have s1417 : (v k 108 334) ≠ 0 := (fun hw => l1417 k hw s225)
    have s1433 : (v k 108 335) ≠ 1 := (fun hw => l1433 k hw s1417)
    have s1452 : (v k 108 336) ≠ 2 := (fun hw => l1452 k hw s1433 a12 s1272)
    have s239 : (v k 108 335) = 0 := Classical.byContradiction (fun hw => l239 k hw s1433 s3001 s3000)
    have s246 : (v k 108 336) = 1 := Classical.byContradiction (fun hw => l246 k a13 hw s1452 s1458)
    have s1624 : (v k 216 670) ≠ 0 := (fun hw => l1624 k hw s239)
    have s1639 : (v k 216 671) ≠ 1 := (fun hw => l1639 k hw s1624)
    have s1641 : (v k 216 671) ≠ 2 := (fun hw => l1641 k hw s1624)
    have s407 : (v k 216 671) = 0 := Classical.byContradiction (fun hw => l407 k hw s1639 s1641 s2998)
    have s1651 : (v k 216 672) ≠ 1 := (fun hw => l1651 k hw s246)
    have s1647 : (v k 216 672) ≠ 0 := (fun hw => l1647 k hw s407)
    have s1670 : (v k 216 673) ≠ 2 := (fun hw => l1670 k hw s1651)
    have s1673 : (v k 216 673) ≠ 3 := (fun hw => l1673 k hw s1651)
    have s1667 : (v k 216 673) ≠ 1 := (fun hw => l1667 k hw s1647)
    have s1688 : (v k 216 674) ≠ 3 := (fun hw => l1688 k hw s1670 s1463)
    have s421 : (v k 216 673) = 0 := Classical.byContradiction (fun hw => l421 k hw s1667 s1670 s1673)
    have s1683 : (v k 216 674) ≠ 2 := (fun hw => l1683 k hw s1667 s1461)
    have s2234 : (v k 648 2019) ≠ 0 := (fun hw => l2234 k hw s421)
    have s428 : (v k 216 674) = 1 := Classical.byContradiction (fun hw => l428 k s1676 hw s1683 s1688)
    have s1702 : (v k 216 675) ≠ 3 := (fun hw => l1702 k hw s1683 s1352)
    have s2251 : (v k 648 2020) ≠ 1 := (fun hw => l2251 k hw s2234 a8)
    have s2258 : (v k 648 2020) ≠ 3 := (fun hw => l2258 k hw s2234 a8)
    have s1691 : (v k 216 675) ≠ 1 := (fun hw => l1691 k hw s428)
    have s2044 : (v k 432 1348) ≠ 1 := (fun hw => l2044 k hw s428)
    have s2254 : (v k 648 2020) ≠ 2 := (fun hw => l2254 k hw s2234 a8)
    have s2276 : (v k 648 2022) ≠ 1 := (fun hw => l2276 k hw s428)
    have s2266 : (v k 648 2021) ≠ 2 := (fun hw => l2266 k hw s2251)
    have s2269 : (v k 648 2021) ≠ 3 := (fun hw => l2269 k hw s2251)
    have s435 : (v k 216 675) = 2 := Classical.byContradiction (fun hw => l435 k s1703 s1691 hw s1702)
    have s785 : (v k 648 2020) = 0 := Classical.byContradiction (fun hw => l785 k hw s2251 s2254 s2258)
    have s2073 : (v k 432 1350) ≠ 2 := (fun hw => l2073 k hw s435)
    have s2261 : (v k 648 2021) ≠ 0 := (fun hw => l2261 k hw s785)
    have s2281 : (v k 648 2022) ≠ 2 := (fun hw => l2281 k hw s2261 s1878 s1676)
    have s2286 : (v k 648 2022) ≠ 3 := (fun hw => l2286 k hw s2261 s1878 s1676)
    have s792 : (v k 648 2021) = 1 := Classical.byContradiction (fun hw => l792 k s2261 hw s2266 s2269)
    have s799 : (v k 648 2022) = 0 := Classical.byContradiction (fun hw => l799 k hw s2276 s2281 s2286)
    have s2578 : (v k 1296 4042) ≠ 1 := (fun hw => l2578 k hw s792)
    have s2600 : (v k 1296 4044) ≠ 0 := (fun hw => l2600 k hw s799)
    have s2594 : (v k 1296 4043) ≠ 2 := (fun hw => l2594 k hw s2578)
    have s3006 : (v k 432 1349) = 0 := Classical.byContradiction (fun hw => l3006 k hw s2073 s2768 s1540 s2094 s1703 a9)
    have s2055 : (v k 432 1348) ≠ 0 := (fun hw => l2055 k s3006 hw)
    have s2969 : (v k 432 1347) = 0 := Classical.byContradiction (fun hw => l2969 k hw s2044 s1676 s2055)
    have s3005 : (v k 432 1348) = 2 := Classical.byContradiction (fun hw => l3005 k s2055 hw s2044 s1683 s1676)
    have s2562 : (v k 1296 4041) ≠ 0 := (fun hw => l2562 k hw s2969)
    have s2608 : (v k 1296 4044) ≠ 2 := (fun hw => l2608 k hw s3005)
    have s2582 : (v k 1296 4042) ≠ 2 := (fun hw => l2582 k hw s2562 s2261)
    have s2586 : (v k 1296 4042) ≠ 3 := (fun hw => l2586 k hw s2562 s2261)
    have s995 : (v k 1296 4044) = 1 := Classical.byContradiction (fun hw => l995 k s2600 hw s2608 s2945)
    have s981 : (v k 1296 4042) = 0 := Classical.byContradiction (fun hw => l981 k hw s2578 s2582 s2586)
    have s2602 : (v k 1296 4043) ≠ 1 := (fun hw => l2602 k s995 hw)
    have s2589 : (v k 1296 4043) ≠ 0 := (fun hw => l2589 k hw s981)
    exact l988 k s2589 s2602 s2594 s2968

private theorem l3008 (k : Nat) : ((v k 216 675) ≠ 0) → ((v k 216 677) ≠ 1) → ((v k 216 676) ≠ 2) → False := by
    intro a0 a1 a2
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s1726 : (v k 216 677) ≠ 3 := (fun hw => l1726 k hw a2)
    have s1707 : (v k 216 676) ≠ 1 := (fun hw => l1707 k hw a0 s2980)
    have s1714 : (v k 216 676) ≠ 3 := (fun hw => l1714 k hw a0 s2980)
    have s1722 : (v k 216 677) ≠ 2 := (fun hw => l1722 k hw s1707)
    have s442 : (v k 216 676) = 0 := Classical.byContradiction (fun hw => l442 k hw s1707 a2 s1714)
    have s449 : (v k 216 677) = 0 := Classical.byContradiction (fun hw => l449 k hw a1 s1722 s1726)
    exact l1717 k s449 s442

private theorem l3009 (k : Nat) (h : Excluded k) : ((v k 432 1350) ≠ 0) → ((v k 1296 4056) ≠ 0) → ((v k 648 2027) ≠ 0) → ((v k 432 1352) ≠ 1) → ((v k 216 676) ≠ 2) → False := by
    intro a0 a1 a2 a3 a4
    have s2959 : (v k 1296 4055) ≠ 3 := (fun hw => l2959 k hw)
    have s2946 : (v k 1296 4056) ≠ 3 := (fun hw => l2946 k h hw)
    have s2085 : (v k 432 1351) ≠ 1 := (fun hw => l2085 k hw a0)
    have s2087 : (v k 432 1351) ≠ 2 := (fun hw => l2087 k hw a0)
    have s2962 : (v k 432 1351) = 0 := Classical.byContradiction (fun hw => l2962 k s2085 hw)
    have s2106 : (v k 432 1352) ≠ 3 := (fun hw => l2106 k hw s2087 a4)
    have s2093 : (v k 432 1352) ≠ 0 := (fun hw => l2093 k hw s2962)
    have s2722 : (v k 1296 4053) ≠ 0 := (fun hw => l2722 k hw s2962)
    have s680 : (v k 432 1352) = 2 := Classical.byContradiction (fun hw => l680 k s2093 a3 hw s2106)
    have s2768 : (v k 1296 4056) ≠ 2 := (fun hw => l2768 k hw s680)
    have s2742 : (v k 1296 4054) ≠ 2 := (fun hw => l2742 k hw s2722 a2)
    have s2739 : (v k 1296 4054) ≠ 1 := (fun hw => l2739 k hw s2722 a2)
    have s2746 : (v k 1296 4054) ≠ 3 := (fun hw => l2746 k hw s2722 a2)
    have s1065 : (v k 1296 4054) = 0 := Classical.byContradiction (fun hw => l1065 k hw s2739 s2742 s2746)
    have s2754 : (v k 1296 4055) ≠ 2 := (fun hw => l2754 k hw s2739)
    have s2749 : (v k 1296 4055) ≠ 0 := (fun hw => l2749 k hw s1065)
    have s1072 : (v k 1296 4055) = 1 := Classical.byContradiction (fun hw => l1072 k s2749 hw s2754 s2959)
    have s1079 : (v k 1296 4056) = 1 := Classical.byContradiction (fun hw => l1079 k a1 hw s2768 s2946)
    exact l2762 k s1079 s1072

private theorem l3010 (k : Nat) (h : Excluded k) : ((v k 216 675) = 0) → ((v k 648 2028) ≠ 3) → ((v k 648 2026) ≠ 1) → ((v k 324 1013) ≠ 0) → ((v k 324 1014) ≠ 0) → ((v k 216 676) ≠ 2) → ((v k 108 338) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s436 : (v k 216 675) ≠ 1 := (fun hw => l436 k a0 hw)
    have s1703 : (v k 216 676) ≠ 0 := (fun hw => l1703 k hw a0)
    have s2314 : (v k 648 2025) ≠ 0 := (fun hw => l2314 k hw a0)
    have s1715 : (v k 216 676) ≠ 3 := (fun hw => l1715 k hw s436 a6)
    have s442 : (v k 216 676) = 1 := Classical.byContradiction (fun hw => l442 k s1703 hw a5 s1715)
    have s2334 : (v k 648 2026) ≠ 2 := (fun hw => l2334 k hw s2314 a3)
    have s2338 : (v k 648 2026) ≠ 3 := (fun hw => l2338 k hw s2314 a3)
    have s2096 : (v k 432 1352) ≠ 1 := (fun hw => l2096 k hw s442)
    have s2356 : (v k 648 2028) ≠ 1 := (fun hw => l2356 k hw s442)
    have s827 : (v k 648 2026) = 0 := Classical.byContradiction (fun hw => l827 k hw a2 s2334 s2338)
    have s2341 : (v k 648 2027) ≠ 0 := (fun hw => l2341 k hw s827)
    have s2361 : (v k 648 2028) ≠ 2 := (fun hw => l2361 k hw s2341 a4 s1703)
    have s841 : (v k 648 2028) = 0 := Classical.byContradiction (fun hw => l841 k hw s2356 s2361 a1)
    have s2760 : (v k 1296 4056) ≠ 0 := (fun hw => l2760 k hw s841)
    have s3009 : (v k 432 1350) = 0 := Classical.byContradiction (fun hw => l3009 k h hw s2760 s2341 s2096 a5)
    exact l2066 k s3009 a0

private theorem l3011 (k : Nat) : ((v k 432 1350) = 0) → ((v k 432 1352) ≠ 2) → ((v k 216 675) ≠ 0) → ((v k 216 676) ≠ 2) → False := by
    intro a0 a1 a2 a3
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s1714 : (v k 216 676) ≠ 3 := (fun hw => l1714 k hw a2 s2980)
    have s1707 : (v k 216 676) ≠ 1 := (fun hw => l1707 k hw a2 s2980)
    have s442 : (v k 216 676) = 0 := Classical.byContradiction (fun hw => l442 k hw s1707 a3 s1714)
    have s2094 : (v k 432 1352) ≠ 0 := (fun hw => l2094 k hw s442)
    have s668 : (v k 432 1350) ≠ 2 := (fun hw => l668 k a0 hw)
    have s2065 : (v k 432 1349) ≠ 0 := (fun hw => l2065 k a0 hw)
    have s2067 : (v k 144 450) ≠ 0 := (fun hw => l2067 k a0 hw)
    exact l3006 k s2065 s668 a1 s2067 s2094 a2 a3

private theorem l3012 (k : Nat) : ((v k 432 1350) ≠ 2) → ((v k 432 1349) ≠ 0) → ((v k 432 1352) ≠ 2) → ((v k 216 675) ≠ 0) → ((v k 216 676) ≠ 2) → ((v k 216 674) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s2966 : (v k 432 1348) = 0 := Classical.byContradiction (fun hw => l2966 k hw a1)
    have s653 : (v k 432 1348) ≠ 1 := (fun hw => l653 k s2966 hw)
    have s2063 : (v k 432 1349) ≠ 3 := (fun hw => l2063 k hw s653)
    have s2060 : (v k 432 1349) ≠ 2 := (fun hw => l2060 k hw s653)
    have s659 : (v k 432 1349) = 1 := Classical.byContradiction (fun hw => l659 k a1 hw s2060 s2063)
    have s2068 : (v k 432 1350) ≠ 1 := (fun hw => l2068 k hw s659)
    have s3011 : (v k 432 1350) ≠ 0 := (fun hw => l3011 k hw a2 a3 a4)
    have s1714 : (v k 216 676) ≠ 3 := (fun hw => l1714 k hw a3 s2980)
    have s1707 : (v k 216 676) ≠ 1 := (fun hw => l1707 k hw a3 s2980)
    have s442 : (v k 216 676) = 0 := Classical.byContradiction (fun hw => l442 k hw s1707 a4 s1714)
    have s2094 : (v k 432 1352) ≠ 0 := (fun hw => l2094 k hw s442)
    have s3006 : (v k 144 450) = 0 := Classical.byContradiction (fun hw => l3006 k a1 a0 a2 hw s2094 a3 a4)
    have s666 : (v k 432 1350) = 3 := Classical.byContradiction (fun hw => l666 k s3011 s2068 a0 hw)
    have s304 : (v k 144 450) ≠ 2 := (fun hw => l304 k s3006 hw)
    have s1540 : (v k 72 225) ≠ 0 := (fun hw => l1540 k s3006 hw)
    have s2082 : (v k 216 675) = 2 := Classical.byContradiction (fun hw => l2082 k s666 s2060 hw s304)
    exact l1696 k s2082 a5 s1540

private theorem l3013 (k : Nat) : ((v k 432 1349) ≠ 0) → ((v k 432 1352) ≠ 2) → ((v k 216 675) ≠ 0) → ((v k 216 676) ≠ 2) → ((v k 216 674) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s3011 : (v k 432 1350) ≠ 0 := (fun hw => l3011 k hw a1 a2 a3)
    have s2967 : (v k 216 675) ≠ 1 := (fun hw => l2967 k a0 hw s3011)
    have s3012 : (v k 432 1350) = 2 := Classical.byContradiction (fun hw => l3012 k hw a0 a1 a2 a3 a4)
    have s2073 : (v k 216 675) ≠ 2 := (fun hw => l2073 k s3012 hw)
    have s2075 : (v k 144 450) = 0 := Classical.byContradiction (fun hw => l2075 k s3012 a0 a2 hw)
    have s435 : (v k 216 675) = 3 := Classical.byContradiction (fun hw => l435 k a2 s2967 s2073 hw)
    have s1540 : (v k 72 225) ≠ 0 := (fun hw => l1540 k s2075 hw)
    exact l1700 k s435 a4 s1540

private theorem l3015 (k : Nat) : ((v k 72 225) ≠ 0) → ((v k 216 675) ≠ 2) → ((v k 216 675) ≠ 0) → ((v k 216 674) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1693 : (v k 216 675) ≠ 1 := (fun hw => l1693 k hw a3 a0)
    have s1700 : (v k 216 675) ≠ 3 := (fun hw => l1700 k hw a3 a0)
    exact l435 k a2 s1693 a1 s1700

private theorem l3017 (k : Nat) (h : Excluded k) : ((v k 216 678) = 0) → ((v k 216 678) ≠ 1) → False := by
    intro a0 a1
    have s2994 : (v k 432 1357) ≠ 2 := (fun hw => l2994 k hw)
    have s2995 : (v k 432 1357) ≠ 3 := (fun hw => l2995 k hw)
    have s2975 : (v k 648 2035) ≠ 3 := (fun hw => l2975 k hw)
    have s2956 : (v k 1296 4073) ≠ 3 := (fun hw => l2956 k hw)
    have s2947 : (v k 1296 4074) ≠ 3 := (fun hw => l2947 k h hw)
    have s1750 : (v k 216 679) ≠ 2 := (fun hw => l1750 k hw a1)
    have s2148 : (v k 432 1358) ≠ 3 := (fun hw => l2148 k hw s2994 s1750)
    have s1753 : (v k 216 679) ≠ 3 := (fun hw => l1753 k hw a1)
    have s1745 : (v k 216 679) ≠ 0 := (fun hw => l1745 k hw a0)
    have s2108 : (v k 432 1356) ≠ 0 := (fun hw => l2108 k hw a0)
    have s2371 : (v k 648 2034) ≠ 0 := (fun hw => l2371 k hw a0)
    have s463 : (v k 216 679) = 1 := Classical.byContradiction (fun hw => l463 k s1745 hw s1750 s1753)
    have s2127 : (v k 432 1357) ≠ 1 := (fun hw => l2127 k hw s2108)
    have s2389 : (v k 648 2035) ≠ 1 := (fun hw => l2389 k hw s2371)
    have s2391 : (v k 648 2035) ≠ 2 := (fun hw => l2391 k hw s2371)
    have s2138 : (v k 432 1358) ≠ 1 := (fun hw => l2138 k hw s463)
    have s2414 : (v k 648 2037) ≠ 1 := (fun hw => l2414 k hw s463)
    have s701 : (v k 432 1357) = 0 := Classical.byContradiction (fun hw => l701 k hw s2127 s2994 s2995)
    have s862 : (v k 648 2035) = 0 := Classical.byContradiction (fun hw => l862 k hw s2389 s2391 s2975)
    have s2135 : (v k 432 1358) ≠ 0 := (fun hw => l2135 k hw s701)
    have s2778 : (v k 1296 4071) ≠ 0 := (fun hw => l2778 k hw s701)
    have s2397 : (v k 648 2036) ≠ 0 := (fun hw => l2397 k hw s862)
    have s708 : (v k 432 1358) = 2 := Classical.byContradiction (fun hw => l708 k s2135 s2138 hw s2148)
    have s2798 : (v k 1296 4072) ≠ 2 := (fun hw => l2798 k hw s2778 s2397)
    have s2795 : (v k 1296 4072) ≠ 1 := (fun hw => l2795 k hw s2778 s2397)
    have s2802 : (v k 1296 4072) ≠ 3 := (fun hw => l2802 k hw s2778 s2397)
    have s2418 : (v k 648 2037) ≠ 2 := (fun hw => l2418 k hw s2397 s1745)
    have s2422 : (v k 648 2037) ≠ 3 := (fun hw => l2422 k hw s2397 s1745)
    have s2824 : (v k 1296 4074) ≠ 2 := (fun hw => l2824 k hw s708)
    have s1100 : (v k 1296 4072) = 0 := Classical.byContradiction (fun hw => l1100 k hw s2795 s2798 s2802)
    have s2810 : (v k 1296 4073) ≠ 2 := (fun hw => l2810 k hw s2795)
    have s876 : (v k 648 2037) = 0 := Classical.byContradiction (fun hw => l876 k hw s2414 s2418 s2422)
    have s2805 : (v k 1296 4073) ≠ 0 := (fun hw => l2805 k hw s1100)
    have s2816 : (v k 1296 4074) ≠ 0 := (fun hw => l2816 k hw s876)
    have s1107 : (v k 1296 4073) = 1 := Classical.byContradiction (fun hw => l1107 k s2805 hw s2810 s2956)
    have s1114 : (v k 1296 4074) = 1 := Classical.byContradiction (fun hw => l1114 k s2816 hw s2824 s2947)
    exact l2818 k s1114 s1107

private theorem l3018 (k : Nat) : ((v k 36 112) ≠ 0) → ((v k 36 113) ≠ 0) → False := by
    intro a0 a1
    have s1273 : (v k 36 113) ≠ 1 := (fun hw => l1273 k hw a0)
    have s1275 : (v k 36 113) ≠ 2 := (fun hw => l1275 k hw a0)
    have s1278 : (v k 36 113) ≠ 3 := (fun hw => l1278 k hw a0)
    exact l99 k a1 s1273 s1275 s1278

private theorem l3019 (k : Nat) : ((v k 216 678) = 2) → ((v k 72 225) = 0) → False := by
    intro a0 a1
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s1690 : (v k 216 675) ≠ 0 := (fun hw => l1690 k hw a1)
    have s1710 : (v k 216 676) ≠ 2 := (fun hw => l1710 k hw s1690 s2980)
    have s3008 : (v k 216 677) = 1 := Classical.byContradiction (fun hw => l3008 k s1690 hw s1710)
    have s450 : (v k 216 677) ≠ 0 := (fun hw => l450 k hw s3008)
    have s1347 : (v k 72 226) ≠ 0 := (fun hw => l1347 k hw a1)
    have s171 : (v k 72 225) ≠ 2 := (fun hw => l171 k a1 hw)
    have s1736 : (v k 72 226) ≠ 2 := (fun hw => l1736 k a0 hw)
    have s1737 : (v k 108 339) = 0 := Classical.byContradiction (fun hw => l1737 k a0 s450 hw s1347)
    have s1484 : (v k 36 113) ≠ 0 := (fun hw => l1484 k s1737 hw)
    have s3018 : (v k 36 112) = 0 := Classical.byContradiction (fun hw => l3018 k hw s1484)
    have s93 : (v k 36 112) ≠ 1 := (fun hw => l93 k s3018 hw)
    have s1276 : (v k 36 113) ≠ 2 := (fun hw => l1276 k hw s93)
    have s1279 : (v k 36 113) ≠ 3 := (fun hw => l1279 k hw s93)
    have s1360 : (v k 72 226) ≠ 3 := (fun hw => l1360 k hw s171 s1276)
    have s99 : (v k 36 113) = 1 := Classical.byContradiction (fun hw => l99 k s1484 hw s1276 s1279)
    have s176 : (v k 72 226) = 1 := Classical.byContradiction (fun hw => l176 k s1347 hw s1736 s1360)
    exact l1350 k s176 s99

private theorem l3020 (k : Nat) (h : Excluded k) : ((v k 54 169) = 1) → ((v k 324 1013) ≠ 0) → ((v k 648 2026) ≠ 1) → ((v k 648 2028) ≠ 3) → ((v k 108 337) = 0) → ((v k 72 225) = 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s2349 : (v k 648 2027) ≠ 3 := (fun hw => l2349 k hw a2)
    have s2346 : (v k 648 2027) ≠ 2 := (fun hw => l2346 k hw a2)
    have s1878 : (v k 324 1011) ≠ 0 := (fun hw => l1878 k hw a4)
    have s1459 : (v k 108 336) ≠ 0 := (fun hw => l1459 k a4 hw)
    have s1690 : (v k 216 675) ≠ 0 := (fun hw => l1690 k hw a5)
    have s1710 : (v k 216 676) ≠ 2 := (fun hw => l1710 k hw s1690 s2980)
    have s3008 : (v k 216 677) = 1 := Classical.byContradiction (fun hw => l3008 k s1690 hw s1710)
    have s450 : (v k 216 677) ≠ 0 := (fun hw => l450 k hw s3008)
    have s1347 : (v k 72 226) ≠ 0 := (fun hw => l1347 k hw a5)
    have s1730 : (v k 216 678) ≠ 1 := (fun hw => l1730 k hw s3008)
    have s3017 : (v k 216 678) ≠ 0 := (fun hw => l3017 k h hw s1730)
    have s3019 : (v k 216 678) ≠ 2 := (fun hw => l3019 k hw a5)
    have s456 : (v k 216 678) = 3 := Classical.byContradiction (fun hw => l456 k s3017 s1730 s3019 hw)
    have s1742 : (v k 108 339) = 0 := Classical.byContradiction (fun hw => l1742 k s456 s450 hw s1347)
    have s269 : (v k 108 339) ≠ 2 := (fun hw => l269 k s1742 hw)
    have s1310 : (v k 54 168) ≠ 1 := (fun hw => l1310 k a0 hw)
    have s1311 : (v k 54 168) = 0 := Classical.byContradiction (fun hw => l1311 k a0 hw)
    have s136 : (v k 54 168) ≠ 2 := (fun hw => l136 k s1311 hw)
    have s1291 : (v k 54 167) ≠ 0 := (fun hw => l1291 k s1311 hw)
    have s1559 : (v k 162 504) ≠ 0 := (fun hw => l1559 k hw s1311)
    have s3003 : (v k 54 166) = 0 := Classical.byContradiction (fun hw => l3003 k hw s1291)
    have s1577 : (v k 162 505) ≠ 1 := (fun hw => l1577 k hw s1559)
    have s1579 : (v k 162 505) ≠ 2 := (fun hw => l1579 k hw s1559)
    have s1582 : (v k 162 505) ≠ 3 := (fun hw => l1582 k hw s1559)
    have s1390 : (v k 108 332) ≠ 0 := (fun hw => l1390 k hw s3003)
    have s344 : (v k 162 505) = 0 := Classical.byContradiction (fun hw => l344 k hw s1577 s1579 s1582)
    have s1585 : (v k 162 506) ≠ 0 := (fun hw => l1585 k hw s344)
    have s1864 : (v k 324 1010) ≠ 0 := (fun hw => l1864 k hw s344)
    have s1895 : (v k 324 1012) ≠ 1 := (fun hw => l1895 k hw s1878 s1585)
    have s1898 : (v k 324 1012) ≠ 2 := (fun hw => l1898 k hw s1878 s1585)
    have s1902 : (v k 324 1012) ≠ 3 := (fun hw => l1902 k hw s1878 s1585)
    have s1910 : (v k 324 1013) ≠ 2 := (fun hw => l1910 k hw s1895)
    have s1913 : (v k 324 1013) ≠ 3 := (fun hw => l1913 k hw s1895)
    have s547 : (v k 324 1012) = 0 := Classical.byContradiction (fun hw => l547 k hw s1895 s1898 s1902)
    have s554 : (v k 324 1013) = 1 := Classical.byContradiction (fun hw => l554 k a1 hw s1910 s1913)
    have s2300 : (v k 648 2024) ≠ 0 := (fun hw => l2300 k hw s547)
    have s1918 : (v k 324 1014) ≠ 1 := (fun hw => l1918 k hw s554)
    exact l3007 k h s3008 s456 s1390 a3 s2349 s2346 s1918 s2300 s1864 s1710 s269 s136 s1310 s1459

private theorem l3021 (k : Nat) : ((v k 54 169) ≠ 1) → ((v k 108 338) ≠ 1) → ((v k 108 337) ≠ 1) → False := by
    intro a0 a1 a2
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s1477 : (v k 108 338) ≠ 2 := (fun hw => l1477 k hw a2 a0)
    have s1481 : (v k 108 338) ≠ 3 := (fun hw => l1481 k hw a2 a0)
    exact l260 k s2980 a1 s1477 s1481

private theorem l3023 (k : Nat) : ((v k 324 1012) ≠ 0) → ((v k 324 1013) ≠ 1) → ((v k 324 1013) ≠ 0) → False := by
    intro a0 a1 a2
    have s1909 : (v k 324 1013) ≠ 2 := (fun hw => l1909 k hw a0)
    have s1912 : (v k 324 1013) ≠ 3 := (fun hw => l1912 k hw a0)
    exact l554 k a2 a1 s1909 s1912

private theorem l3024 (k : Nat) : ((v k 324 1013) ≠ 1) → ((v k 324 1013) ≠ 0) → False := by
    intro a0 a1
    have s3023 : (v k 324 1012) = 0 := Classical.byContradiction (fun hw => l3023 k hw a0 a1)
    have s548 : (v k 324 1012) ≠ 1 := (fun hw => l548 k s3023 hw)
    have s1910 : (v k 324 1013) ≠ 2 := (fun hw => l1910 k hw s548)
    have s1913 : (v k 324 1013) ≠ 3 := (fun hw => l1913 k hw s548)
    exact l554 k a1 a0 s1910 s1913

private theorem l3025 (k : Nat) : ((v k 216 673) ≠ 1) → ((v k 216 674) ≠ 1) → ((v k 108 336) ≠ 0) → False := by
    intro a0 a1 a2
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw a2)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw a2)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw a2)
    have s253 : (v k 108 337) = 0 := Classical.byContradiction (fun hw => l253 k hw s1461 s1463 s1466)
    have s1676 : (v k 216 674) ≠ 0 := (fun hw => l1676 k hw s253)
    have s1683 : (v k 216 674) ≠ 2 := (fun hw => l1683 k hw a0 s1461)
    have s1687 : (v k 216 674) ≠ 3 := (fun hw => l1687 k hw a0 s1461)
    exact l428 k s1676 a1 s1683 s1687

private theorem l3026 (k : Nat) : ((v k 216 670) ≠ 0) → ((v k 216 671) ≠ 0) → False := by
    intro a0 a1
    have s2998 : (v k 216 671) ≠ 3 := (fun hw => l2998 k hw)
    have s1639 : (v k 216 671) ≠ 1 := (fun hw => l1639 k hw a0)
    have s1641 : (v k 216 671) ≠ 2 := (fun hw => l1641 k hw a0)
    exact l407 k a1 s1639 s1641 s2998

private theorem l3027 (k : Nat) : ((v k 108 334) = 0) → ((v k 36 111) ≠ 0) → False := by
    intro a0 a1
    have s3002 : (v k 108 333) ≠ 3 := (fun hw => l3002 k hw a1)
    have s1417 : (v k 108 333) ≠ 0 := (fun hw => l1417 k a0 hw)
    have s1418 : (v k 54 167) ≠ 0 := (fun hw => l1418 k a0 hw)
    have s3003 : (v k 54 166) = 0 := Classical.byContradiction (fun hw => l3003 k hw s1418)
    have s1390 : (v k 108 332) ≠ 0 := (fun hw => l1390 k hw s3003)
    have s1407 : (v k 108 333) ≠ 1 := (fun hw => l1407 k hw s1390 a1)
    have s1410 : (v k 108 333) ≠ 2 := (fun hw => l1410 k hw s1390 a1)
    exact l225 k s1417 s1407 s1410 s3002

private theorem l3028 (k : Nat) (h : Excluded k) : ((v k 648 2021) ≠ 0) → ((v k 432 1348) ≠ 0) → ((v k 36 112) = 0) → False := by
    intro a0 a1 a2
    have s3001 : (v k 108 335) ≠ 2 := (fun hw => l3001 k hw)
    have s3000 : (v k 108 335) ≠ 3 := (fun hw => l3000 k hw)
    have s2945 : (v k 1296 4044) ≠ 3 := (fun hw => l2945 k h hw)
    have s2968 : (v k 1296 4043) ≠ 3 := (fun hw => l2968 k hw)
    have s1443 : (v k 108 336) ≠ 0 := (fun hw => l1443 k hw a2)
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw s1443)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw s1443)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw s1443)
    have s253 : (v k 108 337) = 0 := Classical.byContradiction (fun hw => l253 k hw s1461 s1463 s1466)
    have s1676 : (v k 216 674) ≠ 0 := (fun hw => l1676 k hw s253)
    have s1257 : (v k 36 111) ≠ 0 := (fun hw => l1257 k a2 hw)
    have s3027 : (v k 108 334) ≠ 0 := (fun hw => l3027 k hw s1257)
    have s1433 : (v k 108 335) ≠ 1 := (fun hw => l1433 k hw s3027)
    have s239 : (v k 108 335) = 0 := Classical.byContradiction (fun hw => l239 k hw s1433 s3001 s3000)
    have s1624 : (v k 216 670) ≠ 0 := (fun hw => l1624 k hw s239)
    have s3026 : (v k 216 671) = 0 := Classical.byContradiction (fun hw => l3026 k s1624 hw)
    have s1647 : (v k 216 672) ≠ 0 := (fun hw => l1647 k hw s3026)
    have s1667 : (v k 216 673) ≠ 1 := (fun hw => l1667 k hw s1647)
    have s1683 : (v k 216 674) ≠ 2 := (fun hw => l1683 k hw s1667 s1461)
    have s3025 : (v k 216 674) = 1 := Classical.byContradiction (fun hw => l3025 k s1667 hw s1443)
    have s2044 : (v k 432 1348) ≠ 1 := (fun hw => l2044 k hw s3025)
    have s3005 : (v k 432 1348) = 2 := Classical.byContradiction (fun hw => l3005 k a1 hw s2044 s1683 s1676)
    have s2608 : (v k 1296 4044) ≠ 2 := (fun hw => l2608 k hw s3005)
    have s2969 : (v k 432 1347) = 0 := Classical.byContradiction (fun hw => l2969 k hw s2044 s1676 a1)
    have s2562 : (v k 1296 4041) ≠ 0 := (fun hw => l2562 k hw s2969)
    have s2276 : (v k 648 2022) ≠ 1 := (fun hw => l2276 k hw s3025)
    have s1878 : (v k 324 1011) ≠ 0 := (fun hw => l1878 k hw s253)
    have s2281 : (v k 648 2022) ≠ 2 := (fun hw => l2281 k hw a0 s1878 s1676)
    have s2286 : (v k 648 2022) ≠ 3 := (fun hw => l2286 k hw a0 s1878 s1676)
    have s2579 : (v k 1296 4042) ≠ 1 := (fun hw => l2579 k hw s2562 a0)
    have s2582 : (v k 1296 4042) ≠ 2 := (fun hw => l2582 k hw s2562 a0)
    have s2586 : (v k 1296 4042) ≠ 3 := (fun hw => l2586 k hw s2562 a0)
    have s799 : (v k 648 2022) = 0 := Classical.byContradiction (fun hw => l799 k hw s2276 s2281 s2286)
    have s2594 : (v k 1296 4043) ≠ 2 := (fun hw => l2594 k hw s2579)
    have s981 : (v k 1296 4042) = 0 := Classical.byContradiction (fun hw => l981 k hw s2579 s2582 s2586)
    have s2600 : (v k 1296 4044) ≠ 0 := (fun hw => l2600 k hw s799)
    have s2589 : (v k 1296 4043) ≠ 0 := (fun hw => l2589 k hw s981)
    have s995 : (v k 1296 4044) = 1 := Classical.byContradiction (fun hw => l995 k s2600 hw s2608 s2945)
    have s988 : (v k 1296 4043) = 1 := Classical.byContradiction (fun hw => l988 k s2589 hw s2594 s2968)
    exact l2602 k s995 s988

private theorem l3029 (k : Nat) : ((v k 324 1010) ≠ 0) → ((v k 648 2020) ≠ 0) → ((v k 648 2019) ≠ 0) → False := by
    intro a0 a1 a2
    have s2251 : (v k 648 2020) ≠ 1 := (fun hw => l2251 k hw a2 a0)
    have s2254 : (v k 648 2020) ≠ 2 := (fun hw => l2254 k hw a2 a0)
    have s2258 : (v k 648 2020) ≠ 3 := (fun hw => l2258 k hw a2 a0)
    exact l785 k a1 s2251 s2254 s2258

private theorem l3030 (k : Nat) : ((v k 162 504) ≠ 0) → ((v k 162 505) ≠ 0) → False := by
    intro a0 a1
    have s1577 : (v k 162 505) ≠ 1 := (fun hw => l1577 k hw a0)
    have s1579 : (v k 162 505) ≠ 2 := (fun hw => l1579 k hw a0)
    have s1582 : (v k 162 505) ≠ 3 := (fun hw => l1582 k hw a0)
    exact l344 k a1 s1577 s1579 s1582

private theorem l3031 (k : Nat) : ((v k 324 1010) = 0) → False := by
    intro a0
    have s1863 : (v k 324 1009) ≠ 0 := (fun hw => l1863 k a0 hw)
    have s1864 : (v k 162 505) ≠ 0 := (fun hw => l1864 k a0 hw)
    have s3030 : (v k 162 504) = 0 := Classical.byContradiction (fun hw => l3030 k hw s1864)
    have s1836 : (v k 324 1008) ≠ 0 := (fun hw => l1836 k hw s3030)
    have s1855 : (v k 324 1009) ≠ 1 := (fun hw => l1855 k hw s1836)
    have s1857 : (v k 324 1009) ≠ 2 := (fun hw => l1857 k hw s1836)
    have s1860 : (v k 324 1009) ≠ 3 := (fun hw => l1860 k hw s1836)
    exact l526 k s1863 s1855 s1857 s1860

private theorem l3036 (k : Nat) : ((v k 324 1022) ≠ 0) → ((v k 648 2044) ≠ 0) → ((v k 648 2043) ≠ 0) → False := by
    intro a0 a1 a2
    have s2443 : (v k 648 2044) ≠ 1 := (fun hw => l2443 k hw a2 a0)
    have s2446 : (v k 648 2044) ≠ 2 := (fun hw => l2446 k hw a2 a0)
    have s2450 : (v k 648 2044) ≠ 3 := (fun hw => l2450 k hw a2 a0)
    exact l897 k a1 s2443 s2446 s2450

private theorem l3037 (k : Nat) : ((v k 162 510) ≠ 0) → ((v k 162 511) ≠ 0) → False := by
    intro a0 a1
    have s2997 : (v k 162 511) ≠ 2 := (fun hw => l2997 k hw)
    have s1615 : (v k 162 511) ≠ 1 := (fun hw => l1615 k hw a0)
    have s1620 : (v k 162 511) ≠ 3 := (fun hw => l1620 k hw a0)
    exact l372 k a1 s1615 s2997 s1620

private theorem l3038 (k : Nat) : ((v k 324 1022) = 0) → False := by
    intro a0
    have s1961 : (v k 324 1021) ≠ 0 := (fun hw => l1961 k a0 hw)
    have s1962 : (v k 162 511) ≠ 0 := (fun hw => l1962 k a0 hw)
    have s3037 : (v k 162 510) = 0 := Classical.byContradiction (fun hw => l3037 k hw s1962)
    have s1934 : (v k 324 1020) ≠ 0 := (fun hw => l1934 k hw s3037)
    have s1953 : (v k 324 1021) ≠ 1 := (fun hw => l1953 k hw s1934)
    have s1955 : (v k 324 1021) ≠ 2 := (fun hw => l1955 k hw s1934)
    have s596 : (v k 324 1021) = 3 := Classical.byContradiction (fun hw => l596 k s1961 s1953 s1955 hw)
    exact l1958 k s596 s1934

private theorem l3039 (k : Nat) (h : Excluded k) : ((v k 72 227) ≠ 0) → ((v k 108 339) = 0) → False := by
    intro a0 a1
    have s3038 : (v k 324 1022) ≠ 0 := (fun hw => l3038 k hw)
    have s2948 : (v k 1296 4092) ≠ 3 := (fun hw => l2948 k h hw)
    have s2953 : (v k 1296 4091) ≠ 3 := (fun hw => l2953 k hw)
    have s1728 : (v k 216 678) ≠ 0 := (fun hw => l1728 k hw a1)
    have s1752 : (v k 216 679) ≠ 3 := (fun hw => l1752 k hw s1728)
    have s1749 : (v k 216 679) ≠ 2 := (fun hw => l1749 k hw s1728)
    have s1747 : (v k 216 679) ≠ 1 := (fun hw => l1747 k hw s1728)
    have s463 : (v k 216 679) = 0 := Classical.byContradiction (fun hw => l463 k hw s1747 s1749 s1752)
    have s1755 : (v k 216 680) ≠ 0 := (fun hw => l1755 k hw s463)
    have s1497 : (v k 108 340) ≠ 0 := (fun hw => l1497 k hw a1)
    have s1515 : (v k 108 341) ≠ 2 := (fun hw => l1515 k hw s1497)
    have s1518 : (v k 108 341) ≠ 3 := (fun hw => l1518 k hw s1497)
    have s1513 : (v k 108 341) ≠ 1 := (fun hw => l1513 k hw s1497)
    have s281 : (v k 108 341) = 0 := Classical.byContradiction (fun hw => l281 k hw s1513 s1515 s1518)
    have s1976 : (v k 324 1023) ≠ 0 := (fun hw => l1976 k hw s281)
    have s1784 : (v k 216 682) ≠ 0 := (fun hw => l1784 k hw s281)
    have s1773 : (v k 216 681) ≠ 1 := (fun hw => l1773 k hw s1755 a0)
    have s1776 : (v k 216 681) ≠ 2 := (fun hw => l1776 k hw s1755 a0)
    have s1780 : (v k 216 681) ≠ 3 := (fun hw => l1780 k hw s1755 a0)
    have s1791 : (v k 216 682) ≠ 2 := (fun hw => l1791 k hw s1773 s1513)
    have s1795 : (v k 216 682) ≠ 3 := (fun hw => l1795 k hw s1773 s1513)
    have s477 : (v k 216 681) = 0 := Classical.byContradiction (fun hw => l477 k hw s1773 s1776 s1780)
    have s484 : (v k 216 682) = 1 := Classical.byContradiction (fun hw => l484 k s1784 hw s1791 s1795)
    have s2150 : (v k 432 1362) ≠ 0 := (fun hw => l2150 k hw s477)
    have s2426 : (v k 648 2043) ≠ 0 := (fun hw => l2426 k hw s477)
    have s2180 : (v k 432 1364) ≠ 1 := (fun hw => l2180 k hw s484)
    have s2468 : (v k 648 2046) ≠ 1 := (fun hw => l2468 k hw s484)
    have s2169 : (v k 432 1363) ≠ 1 := (fun hw => l2169 k hw s2150)
    have s2171 : (v k 432 1363) ≠ 2 := (fun hw => l2171 k hw s2150)
    have s2174 : (v k 432 1363) ≠ 3 := (fun hw => l2174 k hw s2150)
    have s729 : (v k 432 1363) = 0 := Classical.byContradiction (fun hw => l729 k hw s2169 s2171 s2174)
    have s2190 : (v k 432 1364) ≠ 3 := (fun hw => l2190 k hw s2171 s1791)
    have s2177 : (v k 432 1364) ≠ 0 := (fun hw => l2177 k hw s729)
    have s2834 : (v k 1296 4089) ≠ 0 := (fun hw => l2834 k hw s729)
    have s736 : (v k 432 1364) = 2 := Classical.byContradiction (fun hw => l736 k s2177 s2180 hw s2190)
    have s2880 : (v k 1296 4092) ≠ 2 := (fun hw => l2880 k hw s736)
    have s3036 : (v k 648 2044) = 0 := Classical.byContradiction (fun hw => l3036 k s3038 hw s2426)
    have s2453 : (v k 648 2045) ≠ 0 := (fun hw => l2453 k hw s3036)
    have s2854 : (v k 1296 4090) ≠ 2 := (fun hw => l2854 k hw s2834 s2453)
    have s2473 : (v k 648 2046) ≠ 2 := (fun hw => l2473 k hw s2453 s1976 s1784)
    have s2478 : (v k 648 2046) ≠ 3 := (fun hw => l2478 k hw s2453 s1976 s1784)
    have s2851 : (v k 1296 4090) ≠ 1 := (fun hw => l2851 k hw s2834 s2453)
    have s2858 : (v k 1296 4090) ≠ 3 := (fun hw => l2858 k hw s2834 s2453)
    have s911 : (v k 648 2046) = 0 := Classical.byContradiction (fun hw => l911 k hw s2468 s2473 s2478)
    have s1135 : (v k 1296 4090) = 0 := Classical.byContradiction (fun hw => l1135 k hw s2851 s2854 s2858)
    have s2866 : (v k 1296 4091) ≠ 2 := (fun hw => l2866 k hw s2851)
    have s2872 : (v k 1296 4092) ≠ 0 := (fun hw => l2872 k hw s911)
    have s2861 : (v k 1296 4091) ≠ 0 := (fun hw => l2861 k hw s1135)
    have s1149 : (v k 1296 4092) = 1 := Classical.byContradiction (fun hw => l1149 k s2872 hw s2880 s2948)
    have s1142 : (v k 1296 4091) = 1 := Classical.byContradiction (fun hw => l1142 k s2861 hw s2866 s2953)
    exact l2874 k s1149 s1142

private theorem l3041 (k : Nat) (h : Excluded k) : ((v k 72 225) ≠ 0) → ((v k 108 339) = 0) → False := by
    intro a0 a1
    have s1484 : (v k 36 113) ≠ 0 := (fun hw => l1484 k a1 hw)
    have s3018 : (v k 36 112) = 0 := Classical.byContradiction (fun hw => l3018 k hw s1484)
    have s93 : (v k 36 112) ≠ 1 := (fun hw => l93 k s3018 hw)
    have s1276 : (v k 36 113) ≠ 2 := (fun hw => l1276 k hw s93)
    have s1279 : (v k 36 113) ≠ 3 := (fun hw => l1279 k hw s93)
    have s99 : (v k 36 113) = 1 := Classical.byContradiction (fun hw => l99 k s1484 hw s1276 s1279)
    have s1350 : (v k 72 226) ≠ 1 := (fun hw => l1350 k hw s99)
    have s3039 : (v k 72 227) = 0 := Classical.byContradiction (fun hw => l3039 k h hw a1)
    have s1361 : (v k 72 226) ≠ 0 := (fun hw => l1361 k s3039 hw)
    have s1354 : (v k 72 226) ≠ 2 := (fun hw => l1354 k hw a0 s1484)
    have s1358 : (v k 72 226) ≠ 3 := (fun hw => l1358 k hw a0 s1484)
    exact l176 k s1361 s1350 s1354 s1358

private theorem l3042 (k : Nat) (h : Excluded k) : ((v k 324 1013) = 1) → ((v k 108 339) = 0) → False := by
    intro a0 a1
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s3001 : (v k 108 335) ≠ 2 := (fun hw => l3001 k hw)
    have s3000 : (v k 108 335) ≠ 3 := (fun hw => l3000 k hw)
    have s3031 : (v k 324 1010) ≠ 0 := (fun hw => l3031 k hw)
    have s2964 : (v k 1296 4049) ≠ 3 := (fun hw => l2964 k hw)
    have s2959 : (v k 1296 4055) ≠ 3 := (fun hw => l2959 k hw)
    have s2946 : (v k 1296 4056) ≠ 3 := (fun hw => l2946 k h hw)
    have s1484 : (v k 36 113) ≠ 0 := (fun hw => l1484 k a1 hw)
    have s3018 : (v k 36 112) = 0 := Classical.byContradiction (fun hw => l3018 k hw s1484)
    have s1257 : (v k 36 111) ≠ 0 := (fun hw => l1257 k s3018 hw)
    have s3027 : (v k 108 334) ≠ 0 := (fun hw => l3027 k hw s1257)
    have s1433 : (v k 108 335) ≠ 1 := (fun hw => l1433 k hw s3027)
    have s239 : (v k 108 335) = 0 := Classical.byContradiction (fun hw => l239 k hw s1433 s3001 s3000)
    have s1624 : (v k 216 670) ≠ 0 := (fun hw => l1624 k hw s239)
    have s3026 : (v k 216 671) = 0 := Classical.byContradiction (fun hw => l3026 k s1624 hw)
    have s1647 : (v k 216 672) ≠ 0 := (fun hw => l1647 k hw s3026)
    have s1672 : (v k 216 673) ≠ 3 := (fun hw => l1672 k hw s1647)
    have s1669 : (v k 216 673) ≠ 2 := (fun hw => l1669 k hw s1647)
    have s1667 : (v k 216 673) ≠ 1 := (fun hw => l1667 k hw s1647)
    have s421 : (v k 216 673) = 0 := Classical.byContradiction (fun hw => l421 k hw s1667 s1669 s1672)
    have s2234 : (v k 648 2019) ≠ 0 := (fun hw => l2234 k hw s421)
    have s3029 : (v k 648 2020) = 0 := Classical.byContradiction (fun hw => l3029 k s3031 hw s2234)
    have s2261 : (v k 648 2021) ≠ 0 := (fun hw => l2261 k hw s3029)
    have s3028 : (v k 432 1348) = 0 := Classical.byContradiction (fun hw => l3028 k h s2261 hw s3018)
    have s2055 : (v k 432 1349) ≠ 0 := (fun hw => l2055 k hw s3028)
    have s2601 : (v k 1296 4044) ≠ 0 := (fun hw => l2601 k hw s3028)
    have s2624 : (v k 1296 4045) ≠ 3 := (fun hw => l2624 k hw s2601)
    have s2621 : (v k 1296 4045) ≠ 2 := (fun hw => l2621 k hw s2601)
    have s2619 : (v k 1296 4045) ≠ 1 := (fun hw => l2619 k hw s2601)
    have s1002 : (v k 1296 4045) = 0 := Classical.byContradiction (fun hw => l1002 k hw s2619 s2621 s2624)
    have s2627 : (v k 1296 4046) ≠ 0 := (fun hw => l2627 k hw s1002)
    have s2652 : (v k 1296 4047) ≠ 3 := (fun hw => l2652 k hw s2627 s2055)
    have s1443 : (v k 108 336) ≠ 0 := (fun hw => l1443 k hw s3018)
    have s3025 : (v k 216 674) = 1 := Classical.byContradiction (fun hw => l3025 k s1667 hw s1443)
    have s2044 : (v k 432 1348) ≠ 1 := (fun hw => l2044 k hw s3025)
    have s2063 : (v k 432 1349) ≠ 3 := (fun hw => l2063 k hw s2044)
    have s2060 : (v k 432 1349) ≠ 2 := (fun hw => l2060 k hw s2044)
    have s659 : (v k 432 1349) = 1 := Classical.byContradiction (fun hw => l659 k s2055 hw s2060 s2063)
    have s2644 : (v k 1296 4047) ≠ 1 := (fun hw => l2644 k hw s659)
    have s2648 : (v k 1296 4047) ≠ 2 := (fun hw => l2648 k hw s2627 s2055)
    have s1016 : (v k 1296 4047) = 0 := Classical.byContradiction (fun hw => l1016 k hw s2644 s2648 s2652)
    have s2655 : (v k 1296 4048) ≠ 0 := (fun hw => l2655 k hw s1016)
    have s2673 : (v k 1296 4049) ≠ 2 := (fun hw => l2673 k hw s2655)
    have s2671 : (v k 1296 4049) ≠ 1 := (fun hw => l2671 k hw s2655)
    have s1030 : (v k 1296 4049) = 0 := Classical.byContradiction (fun hw => l1030 k hw s2671 s2673 s2964)
    have s2679 : (v k 1296 4050) ≠ 0 := (fun hw => l2679 k hw s1030)
    have s2704 : (v k 1296 4051) ≠ 3 := (fun hw => l2704 k hw s2679)
    have s2701 : (v k 1296 4051) ≠ 2 := (fun hw => l2701 k hw s2679)
    have s2699 : (v k 1296 4051) ≠ 1 := (fun hw => l2699 k hw s2679)
    have s1044 : (v k 1296 4051) = 0 := Classical.byContradiction (fun hw => l1044 k hw s2699 s2701 s2704)
    have s2707 : (v k 1296 4052) ≠ 0 := (fun hw => l2707 k hw s1044)
    have s2068 : (v k 432 1350) ≠ 1 := (fun hw => l2068 k hw s659)
    have s3041 : (v k 72 225) = 0 := Classical.byContradiction (fun hw => l3041 k h hw a1)
    have s1690 : (v k 216 675) ≠ 0 := (fun hw => l1690 k hw s3041)
    have s1540 : (v k 144 450) ≠ 0 := (fun hw => l1540 k hw s3041)
    have s2075 : (v k 432 1350) ≠ 2 := (fun hw => l2075 k hw s2055 s1690 s1540)
    have s2080 : (v k 432 1350) ≠ 3 := (fun hw => l2080 k hw s2055 s1690 s1540)
    have s666 : (v k 432 1350) = 0 := Classical.byContradiction (fun hw => l666 k hw s2068 s2075 s2080)
    have s2083 : (v k 432 1351) ≠ 0 := (fun hw => l2083 k hw s666)
    have s2728 : (v k 1296 4053) ≠ 2 := (fun hw => l2728 k hw s2707 s2083)
    have s1714 : (v k 216 676) ≠ 3 := (fun hw => l1714 k hw s1690 s2980)
    have s1707 : (v k 216 676) ≠ 1 := (fun hw => l1707 k hw s1690 s2980)
    have s1710 : (v k 216 676) ≠ 2 := (fun hw => l1710 k hw s1690 s2980)
    have s442 : (v k 216 676) = 0 := Classical.byContradiction (fun hw => l442 k hw s1707 s1710 s1714)
    have s2353 : (v k 648 2028) ≠ 0 := (fun hw => l2353 k hw s442)
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw s1443)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw s1443)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw s1443)
    have s253 : (v k 108 337) = 0 := Classical.byContradiction (fun hw => l253 k hw s1461 s1463 s1466)
    have s1676 : (v k 216 674) ≠ 0 := (fun hw => l1676 k hw s253)
    have s3013 : (v k 432 1352) = 2 := Classical.byContradiction (fun hw => l3013 k s2055 hw s1690 s1710 s1676)
    have s2768 : (v k 1296 4056) ≠ 2 := (fun hw => l2768 k hw s3013)
    have s1691 : (v k 216 675) ≠ 1 := (fun hw => l1691 k hw s3025)
    have s2276 : (v k 648 2022) ≠ 1 := (fun hw => l2276 k hw s3025)
    have s2297 : (v k 648 2023) ≠ 3 := (fun hw => l2297 k hw s2276)
    have s2294 : (v k 648 2023) ≠ 2 := (fun hw => l2294 k hw s2276)
    have s1878 : (v k 324 1011) ≠ 0 := (fun hw => l1878 k hw s253)
    have s2281 : (v k 648 2022) ≠ 2 := (fun hw => l2281 k hw s2261 s1878 s1676)
    have s2286 : (v k 648 2022) ≠ 3 := (fun hw => l2286 k hw s2261 s1878 s1676)
    have s799 : (v k 648 2022) = 0 := Classical.byContradiction (fun hw => l799 k hw s2276 s2281 s2286)
    have s2289 : (v k 648 2023) ≠ 0 := (fun hw => l2289 k hw s799)
    have s806 : (v k 648 2023) = 1 := Classical.byContradiction (fun hw => l806 k s2289 hw s2294 s2297)
    have s2301 : (v k 648 2024) ≠ 1 := (fun hw => l2301 k hw s806)
    have s2325 : (v k 648 2025) ≠ 3 := (fun hw => l2325 k hw s2301 s1691)
    have s2321 : (v k 648 2025) ≠ 2 := (fun hw => l2321 k hw s2301 s1691)
    have s2088 : (v k 432 1351) ≠ 2 := (fun hw => l2088 k hw s2068)
    have s1907 : (v k 324 1012) = 0 := Classical.byContradiction (fun hw => l1907 k a0 hw)
    have s1918 : (v k 324 1014) ≠ 1 := (fun hw => l1918 k hw a0)
    have s2330 : (v k 648 2026) ≠ 1 := (fun hw => l2330 k hw a0)
    have s2300 : (v k 648 2024) ≠ 0 := (fun hw => l2300 k hw s1907)
    have s2715 : (v k 1296 4052) ≠ 2 := (fun hw => l2715 k hw s2699 s2330)
    have s2719 : (v k 1296 4052) ≠ 3 := (fun hw => l2719 k hw s2699 s2330)
    have s2734 : (v k 1296 4053) ≠ 3 := (fun hw => l2734 k hw s2715 s2088)
    have s1051 : (v k 1296 4052) = 1 := Classical.byContradiction (fun hw => l1051 k s2707 hw s2715 s2719)
    have s2723 : (v k 1296 4053) ≠ 1 := (fun hw => l2723 k hw s1051)
    have s2317 : (v k 648 2025) ≠ 1 := (fun hw => l2317 k hw s2300 s1690)
    have s820 : (v k 648 2025) = 0 := Classical.byContradiction (fun hw => l820 k hw s2317 s2321 s2325)
    have s2327 : (v k 648 2026) ≠ 0 := (fun hw => l2327 k hw s820)
    have s2343 : (v k 648 2027) ≠ 1 := (fun hw => l2343 k hw s2327)
    have s1058 : (v k 1296 4053) = 0 := Classical.byContradiction (fun hw => l1058 k hw s2723 s2728 s2734)
    have s2362 : (v k 648 2028) ≠ 2 := (fun hw => l2362 k hw s2343 s1918 s1707)
    have s2367 : (v k 648 2028) ≠ 3 := (fun hw => l2367 k hw s2343 s1918 s1707)
    have s2735 : (v k 1296 4054) ≠ 0 := (fun hw => l2735 k hw s1058)
    have s841 : (v k 648 2028) = 1 := Classical.byContradiction (fun hw => l841 k s2353 hw s2362 s2367)
    have s2751 : (v k 1296 4055) ≠ 1 := (fun hw => l2751 k hw s2735)
    have s2753 : (v k 1296 4055) ≠ 2 := (fun hw => l2753 k hw s2735)
    have s2763 : (v k 1296 4056) ≠ 1 := (fun hw => l2763 k hw s841)
    have s1072 : (v k 1296 4055) = 0 := Classical.byContradiction (fun hw => l1072 k hw s2751 s2753 s2959)
    have s1079 : (v k 1296 4056) = 0 := Classical.byContradiction (fun hw => l1079 k hw s2763 s2768 s2946)
    exact l2759 k s1079 s1072

private theorem l3043 (k : Nat) (h : Excluded k) : ((v k 162 506) ≠ 0) → ((v k 108 339) = 0) → False := by
    intro a0 a1
    have s3042 : (v k 324 1013) ≠ 1 := (fun hw => l3042 k h hw a1)
    have s3024 : (v k 324 1013) = 0 := Classical.byContradiction (fun hw => l3024 k s3042 hw)
    have s1905 : (v k 324 1012) ≠ 0 := (fun hw => l1905 k s3024 hw)
    have s1484 : (v k 36 113) ≠ 0 := (fun hw => l1484 k a1 hw)
    have s3018 : (v k 36 112) = 0 := Classical.byContradiction (fun hw => l3018 k hw s1484)
    have s1443 : (v k 108 336) ≠ 0 := (fun hw => l1443 k hw s3018)
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw s1443)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw s1443)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw s1443)
    have s253 : (v k 108 337) = 0 := Classical.byContradiction (fun hw => l253 k hw s1461 s1463 s1466)
    have s1878 : (v k 324 1011) ≠ 0 := (fun hw => l1878 k hw s253)
    have s1895 : (v k 324 1012) ≠ 1 := (fun hw => l1895 k hw s1878 a0)
    have s1898 : (v k 324 1012) ≠ 2 := (fun hw => l1898 k hw s1878 a0)
    have s1902 : (v k 324 1012) ≠ 3 := (fun hw => l1902 k hw s1878 a0)
    exact l547 k s1905 s1895 s1898 s1902

private theorem l3044 (k : Nat) (h : Excluded k) : ((v k 108 339) = 0) → False := by
    intro a0
    have s3000 : (v k 108 335) ≠ 3 := (fun hw => l3000 k hw)
    have s3001 : (v k 108 335) ≠ 2 := (fun hw => l3001 k hw)
    have s3031 : (v k 324 1010) ≠ 0 := (fun hw => l3031 k hw)
    have s2964 : (v k 1296 4049) ≠ 3 := (fun hw => l2964 k hw)
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s2959 : (v k 1296 4055) ≠ 3 := (fun hw => l2959 k hw)
    have s2946 : (v k 1296 4056) ≠ 3 := (fun hw => l2946 k h hw)
    have s1484 : (v k 36 113) ≠ 0 := (fun hw => l1484 k a0 hw)
    have s3018 : (v k 36 112) = 0 := Classical.byContradiction (fun hw => l3018 k hw s1484)
    have s1257 : (v k 36 111) ≠ 0 := (fun hw => l1257 k s3018 hw)
    have s1443 : (v k 108 336) ≠ 0 := (fun hw => l1443 k hw s3018)
    have s3027 : (v k 108 334) ≠ 0 := (fun hw => l3027 k hw s1257)
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw s1443)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw s1443)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw s1443)
    have s1433 : (v k 108 335) ≠ 1 := (fun hw => l1433 k hw s3027)
    have s253 : (v k 108 337) = 0 := Classical.byContradiction (fun hw => l253 k hw s1461 s1463 s1466)
    have s239 : (v k 108 335) = 0 := Classical.byContradiction (fun hw => l239 k hw s1433 s3001 s3000)
    have s1676 : (v k 216 674) ≠ 0 := (fun hw => l1676 k hw s253)
    have s1624 : (v k 216 670) ≠ 0 := (fun hw => l1624 k hw s239)
    have s3026 : (v k 216 671) = 0 := Classical.byContradiction (fun hw => l3026 k s1624 hw)
    have s1647 : (v k 216 672) ≠ 0 := (fun hw => l1647 k hw s3026)
    have s1667 : (v k 216 673) ≠ 1 := (fun hw => l1667 k hw s1647)
    have s1669 : (v k 216 673) ≠ 2 := (fun hw => l1669 k hw s1647)
    have s1672 : (v k 216 673) ≠ 3 := (fun hw => l1672 k hw s1647)
    have s421 : (v k 216 673) = 0 := Classical.byContradiction (fun hw => l421 k hw s1667 s1669 s1672)
    have s3025 : (v k 216 674) = 1 := Classical.byContradiction (fun hw => l3025 k s1667 hw s1443)
    have s2234 : (v k 648 2019) ≠ 0 := (fun hw => l2234 k hw s421)
    have s2044 : (v k 432 1348) ≠ 1 := (fun hw => l2044 k hw s3025)
    have s3029 : (v k 648 2020) = 0 := Classical.byContradiction (fun hw => l3029 k s3031 hw s2234)
    have s2060 : (v k 432 1349) ≠ 2 := (fun hw => l2060 k hw s2044)
    have s2063 : (v k 432 1349) ≠ 3 := (fun hw => l2063 k hw s2044)
    have s2261 : (v k 648 2021) ≠ 0 := (fun hw => l2261 k hw s3029)
    have s3028 : (v k 432 1348) = 0 := Classical.byContradiction (fun hw => l3028 k h s2261 hw s3018)
    have s2055 : (v k 432 1349) ≠ 0 := (fun hw => l2055 k hw s3028)
    have s2601 : (v k 1296 4044) ≠ 0 := (fun hw => l2601 k hw s3028)
    have s659 : (v k 432 1349) = 1 := Classical.byContradiction (fun hw => l659 k s2055 hw s2060 s2063)
    have s2619 : (v k 1296 4045) ≠ 1 := (fun hw => l2619 k hw s2601)
    have s2621 : (v k 1296 4045) ≠ 2 := (fun hw => l2621 k hw s2601)
    have s2624 : (v k 1296 4045) ≠ 3 := (fun hw => l2624 k hw s2601)
    have s2068 : (v k 432 1350) ≠ 1 := (fun hw => l2068 k hw s659)
    have s2644 : (v k 1296 4047) ≠ 1 := (fun hw => l2644 k hw s659)
    have s1002 : (v k 1296 4045) = 0 := Classical.byContradiction (fun hw => l1002 k hw s2619 s2621 s2624)
    have s2627 : (v k 1296 4046) ≠ 0 := (fun hw => l2627 k hw s1002)
    have s2652 : (v k 1296 4047) ≠ 3 := (fun hw => l2652 k hw s2627 s2055)
    have s2648 : (v k 1296 4047) ≠ 2 := (fun hw => l2648 k hw s2627 s2055)
    have s1016 : (v k 1296 4047) = 0 := Classical.byContradiction (fun hw => l1016 k hw s2644 s2648 s2652)
    have s2655 : (v k 1296 4048) ≠ 0 := (fun hw => l2655 k hw s1016)
    have s2671 : (v k 1296 4049) ≠ 1 := (fun hw => l2671 k hw s2655)
    have s2673 : (v k 1296 4049) ≠ 2 := (fun hw => l2673 k hw s2655)
    have s1030 : (v k 1296 4049) = 0 := Classical.byContradiction (fun hw => l1030 k hw s2671 s2673 s2964)
    have s2679 : (v k 1296 4050) ≠ 0 := (fun hw => l2679 k hw s1030)
    have s2699 : (v k 1296 4051) ≠ 1 := (fun hw => l2699 k hw s2679)
    have s2701 : (v k 1296 4051) ≠ 2 := (fun hw => l2701 k hw s2679)
    have s2704 : (v k 1296 4051) ≠ 3 := (fun hw => l2704 k hw s2679)
    have s1044 : (v k 1296 4051) = 0 := Classical.byContradiction (fun hw => l1044 k hw s2699 s2701 s2704)
    have s2707 : (v k 1296 4052) ≠ 0 := (fun hw => l2707 k hw s1044)
    have s3041 : (v k 72 225) = 0 := Classical.byContradiction (fun hw => l3041 k h hw a0)
    have s1540 : (v k 144 450) ≠ 0 := (fun hw => l1540 k hw s3041)
    have s1690 : (v k 216 675) ≠ 0 := (fun hw => l1690 k hw s3041)
    have s2075 : (v k 432 1350) ≠ 2 := (fun hw => l2075 k hw s2055 s1690 s1540)
    have s2080 : (v k 432 1350) ≠ 3 := (fun hw => l2080 k hw s2055 s1690 s1540)
    have s1707 : (v k 216 676) ≠ 1 := (fun hw => l1707 k hw s1690 s2980)
    have s1710 : (v k 216 676) ≠ 2 := (fun hw => l1710 k hw s1690 s2980)
    have s1714 : (v k 216 676) ≠ 3 := (fun hw => l1714 k hw s1690 s2980)
    have s3013 : (v k 432 1352) = 2 := Classical.byContradiction (fun hw => l3013 k s2055 hw s1690 s1710 s1676)
    have s666 : (v k 432 1350) = 0 := Classical.byContradiction (fun hw => l666 k hw s2068 s2075 s2080)
    have s442 : (v k 216 676) = 0 := Classical.byContradiction (fun hw => l442 k hw s1707 s1710 s1714)
    have s2101 : (v k 432 1351) = 1 := Classical.byContradiction (fun hw => l2101 k s3013 hw s1707)
    have s2768 : (v k 1296 4056) ≠ 2 := (fun hw => l2768 k hw s3013)
    have s2083 : (v k 432 1351) ≠ 0 := (fun hw => l2083 k hw s666)
    have s2353 : (v k 648 2028) ≠ 0 := (fun hw => l2353 k hw s442)
    have s2728 : (v k 1296 4053) ≠ 2 := (fun hw => l2728 k hw s2707 s2083)
    have s3042 : (v k 324 1013) ≠ 1 := (fun hw => l3042 k h hw a0)
    have s2724 : (v k 1296 4053) ≠ 1 := (fun hw => l2724 k hw s2101)
    have s2732 : (v k 1296 4053) ≠ 3 := (fun hw => l2732 k hw s2707 s2083)
    have s1058 : (v k 1296 4053) = 0 := Classical.byContradiction (fun hw => l1058 k hw s2724 s2728 s2732)
    have s3024 : (v k 324 1013) = 0 := Classical.byContradiction (fun hw => l3024 k s3042 hw)
    have s2735 : (v k 1296 4054) ≠ 0 := (fun hw => l2735 k hw s1058)
    have s2328 : (v k 648 2026) ≠ 0 := (fun hw => l2328 k hw s3024)
    have s2751 : (v k 1296 4055) ≠ 1 := (fun hw => l2751 k hw s2735)
    have s2753 : (v k 1296 4055) ≠ 2 := (fun hw => l2753 k hw s2735)
    have s2343 : (v k 648 2027) ≠ 1 := (fun hw => l2343 k hw s2328)
    have s1072 : (v k 1296 4055) = 0 := Classical.byContradiction (fun hw => l1072 k hw s2751 s2753 s2959)
    have s2759 : (v k 1296 4056) ≠ 0 := (fun hw => l2759 k hw s1072)
    have s1079 : (v k 1296 4056) = 1 := Classical.byContradiction (fun hw => l1079 k s2759 hw s2768 s2946)
    have s2763 : (v k 648 2028) ≠ 1 := (fun hw => l2763 k s1079 hw)
    have s3043 : (v k 162 506) = 0 := Classical.byContradiction (fun hw => l3043 k h hw a0)
    have s1585 : (v k 162 505) ≠ 0 := (fun hw => l1585 k s3043 hw)
    have s3030 : (v k 162 504) = 0 := Classical.byContradiction (fun hw => l3030 k hw s1585)
    have s1559 : (v k 54 168) ≠ 0 := (fun hw => l1559 k s3030 hw)
    have s1311 : (v k 54 169) ≠ 1 := (fun hw => l1311 k hw s1559)
    have s3021 : (v k 108 338) = 1 := Classical.byContradiction (fun hw => l3021 k s1311 hw s1461)
    have s1920 : (v k 324 1014) ≠ 1 := (fun hw => l1920 k hw s3021)
    have s2362 : (v k 648 2028) ≠ 2 := (fun hw => l2362 k hw s2343 s1920 s1707)
    have s2367 : (v k 648 2028) ≠ 3 := (fun hw => l2367 k hw s2343 s1920 s1707)
    exact l841 k s2353 s2763 s2362 s2367

private theorem l3045 (k : Nat) (h : Excluded k) : ((v k 54 170) ≠ 0) → ((v k 108 341) ≠ 1) → False := by
    intro a0 a1
    have s3044 : (v k 108 339) ≠ 0 := (fun hw => l3044 k h hw)
    have s1501 : (v k 108 340) ≠ 1 := (fun hw => l1501 k hw s3044 a0)
    have s1504 : (v k 108 340) ≠ 2 := (fun hw => l1504 k hw s3044 a0)
    have s1508 : (v k 108 340) ≠ 3 := (fun hw => l1508 k hw s3044 a0)
    have s1516 : (v k 108 341) ≠ 2 := (fun hw => l1516 k hw s1501)
    have s1519 : (v k 108 341) ≠ 3 := (fun hw => l1519 k hw s1501)
    have s274 : (v k 108 340) = 0 := Classical.byContradiction (fun hw => l274 k hw s1501 s1504 s1508)
    have s281 : (v k 108 341) = 0 := Classical.byContradiction (fun hw => l281 k hw a1 s1516 s1519)
    exact l1511 k s281 s274

private theorem l3046 (k : Nat) (h : Excluded k) : ((v k 54 169) ≠ 0) → False := by
    intro a0
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s2979 : (v k 54 168) = 0 := Classical.byContradiction (fun hw => l2979 k hw a0)
    have s135 : (v k 54 168) ≠ 1 := (fun hw => l135 k s2979 hw)
    have s1442 : (v k 108 336) ≠ 0 := (fun hw => l1442 k hw s2979)
    have s1559 : (v k 162 504) ≠ 0 := (fun hw => l1559 k hw s2979)
    have s1314 : (v k 54 169) ≠ 2 := (fun hw => l1314 k hw s135)
    have s1317 : (v k 54 169) ≠ 3 := (fun hw => l1317 k hw s135)
    have s1461 : (v k 108 337) ≠ 1 := (fun hw => l1461 k hw s1442)
    have s1463 : (v k 108 337) ≠ 2 := (fun hw => l1463 k hw s1442)
    have s1466 : (v k 108 337) ≠ 3 := (fun hw => l1466 k hw s1442)
    have s3030 : (v k 162 505) = 0 := Classical.byContradiction (fun hw => l3030 k s1559 hw)
    have s141 : (v k 54 169) = 1 := Classical.byContradiction (fun hw => l141 k a0 hw s1314 s1317)
    have s1482 : (v k 108 338) ≠ 3 := (fun hw => l1482 k hw s1463 s1314)
    have s253 : (v k 108 337) = 0 := Classical.byContradiction (fun hw => l253 k hw s1461 s1463 s1466)
    have s1585 : (v k 162 506) ≠ 0 := (fun hw => l1585 k hw s3030)
    have s1472 : (v k 108 338) ≠ 1 := (fun hw => l1472 k hw s141)
    have s1602 : (v k 162 507) ≠ 1 := (fun hw => l1602 k hw s141)
    have s260 : (v k 108 338) = 2 := Classical.byContradiction (fun hw => l260 k s2980 s1472 hw s1482)
    have s1676 : (v k 216 674) ≠ 0 := (fun hw => l1676 k hw s253)
    have s1878 : (v k 324 1011) ≠ 0 := (fun hw => l1878 k hw s253)
    have s1895 : (v k 324 1012) ≠ 1 := (fun hw => l1895 k hw s1878 s1585)
    have s1898 : (v k 324 1012) ≠ 2 := (fun hw => l1898 k hw s1878 s1585)
    have s1902 : (v k 324 1012) ≠ 3 := (fun hw => l1902 k hw s1878 s1585)
    have s1606 : (v k 162 507) ≠ 2 := (fun hw => l1606 k hw s1585 a0)
    have s1610 : (v k 162 507) ≠ 3 := (fun hw => l1610 k hw s1585 a0)
    have s1709 : (v k 216 676) ≠ 2 := (fun hw => l1709 k hw s260)
    have s547 : (v k 324 1012) = 0 := Classical.byContradiction (fun hw => l547 k hw s1895 s1898 s1902)
    have s1924 : (v k 324 1014) ≠ 2 := (fun hw => l1924 k hw s260)
    have s358 : (v k 162 507) = 0 := Classical.byContradiction (fun hw => l358 k hw s1602 s1606 s1610)
    have s1905 : (v k 324 1013) ≠ 0 := (fun hw => l1905 k hw s547)
    have s1916 : (v k 324 1014) ≠ 0 := (fun hw => l1916 k hw s358)
    have s3024 : (v k 324 1013) = 1 := Classical.byContradiction (fun hw => l3024 k hw s1905)
    have s1918 : (v k 324 1014) ≠ 1 := (fun hw => l1918 k hw s3024)
    have s2330 : (v k 648 2026) ≠ 1 := (fun hw => l2330 k hw s3024)
    have s561 : (v k 324 1014) = 3 := Classical.byContradiction (fun hw => l561 k s1916 s1918 s1924 hw)
    have s2364 : (v k 648 2028) ≠ 3 := (fun hw => l2364 k hw s561)
    have s3010 : (v k 216 675) ≠ 0 := (fun hw => l3010 k h hw s2364 s2330 s1905 s1916 s1709 s1472)
    have s3020 : (v k 72 225) ≠ 0 := (fun hw => l3020 k h s141 s1905 s2330 s2364 s253 hw)
    have s1696 : (v k 216 675) ≠ 2 := (fun hw => l1696 k hw s1676 s3020)
    exact l3015 k s3020 s1696 s3010 s1676

private theorem l3051 (k : Nat) (h : Excluded k) : ((v k 54 170) = 0) → False := by
    intro a0
    have s3046 : (v k 54 169) = 0 := Classical.byContradiction (fun hw => l3046 k h hw)
    exact l1319 k a0 s3046

private theorem l3056 (k : Nat) (h : Excluded k) : ((v k 108 341) ≠ 1) → False := by
    intro a0
    have s3051 : (v k 54 170) ≠ 0 := (fun hw => l3051 k h hw)
    exact l3045 k h s3051 a0

private theorem l3060 (k : Nat) (h : Excluded k) : ((v k 108 341) = 0) → False := by
    intro a0
    have s3056 : (v k 108 341) = 1 := Classical.byContradiction (fun hw => l3056 k h hw)
    exact l282 k a0 s3056

private theorem l3062 (k : Nat) (h : Excluded k) : ((v k 216 682) = 1) → False := by
    intro a0
    have s3056 : (v k 108 341) = 1 := Classical.byContradiction (fun hw => l3056 k h hw)
    exact l1786 k a0 s3056

private theorem l3063 (k : Nat) (h : Excluded k) : ((v k 324 1023) = 1) → False := by
    intro a0
    have s3056 : (v k 108 341) = 1 := Classical.byContradiction (fun hw => l3056 k h hw)
    exact l1978 k a0 s3056

private theorem l3066 (k : Nat) (h : Excluded k) : ((v k 324 1023) = 2) → False := by
    intro a0
    have s3060 : (v k 108 341) ≠ 0 := (fun hw => l3060 k h hw)
    have s3038 : (v k 324 1022) ≠ 0 := (fun hw => l3038 k hw)
    exact l1982 k a0 s3038 s3060

private theorem l3067 (k : Nat) (h : Excluded k) : ((v k 324 1023) = 3) → False := by
    intro a0
    have s3060 : (v k 108 341) ≠ 0 := (fun hw => l3060 k h hw)
    have s3038 : (v k 324 1022) ≠ 0 := (fun hw => l3038 k hw)
    exact l1986 k a0 s3038 s3060

private theorem l3068 (k : Nat) (h : Excluded k) : ((v k 216 683) = 2) → False := by
    intro a0
    have s3062 : (v k 216 682) ≠ 1 := (fun hw => l3062 k h hw)
    exact l1802 k a0 s3062

private theorem l3069 (k : Nat) (h : Excluded k) : ((v k 216 683) = 3) → False := by
    intro a0
    have s3062 : (v k 216 682) ≠ 1 := (fun hw => l3062 k h hw)
    exact l1805 k a0 s3062

private theorem l3073 (k : Nat) (h : Excluded k) : ((v k 324 1023) ≠ 0) → False := by
    intro a0
    have s3066 : (v k 324 1023) ≠ 2 := (fun hw => l3066 k h hw)
    have s3063 : (v k 324 1023) ≠ 1 := (fun hw => l3063 k h hw)
    have s3067 : (v k 324 1023) ≠ 3 := (fun hw => l3067 k h hw)
    exact l610 k a0 s3063 s3066 s3067

private theorem l3076 (k : Nat) (h : Excluded k) : ((v k 324 1024) = 0) → False := by
    intro a0
    have s3073 : (v k 324 1023) = 0 := Classical.byContradiction (fun hw => l3073 k h hw)
    exact l1989 k a0 s3073

private theorem l3077 (k : Nat) (h : Excluded k) : ((v k 324 1025) = 1) → False := by
    intro a0
    have s3076 : (v k 324 1024) ≠ 0 := (fun hw => l3076 k h hw)
    exact l2005 k a0 s3076

private theorem l3078 (k : Nat) (h : Excluded k) : ((v k 324 1025) = 2) → False := by
    intro a0
    have s3076 : (v k 324 1024) ≠ 0 := (fun hw => l3076 k h hw)
    exact l2007 k a0 s3076

private theorem l3079 (k : Nat) (h : Excluded k) : ((v k 324 1025) = 3) → False := by
    intro a0
    have s3076 : (v k 324 1024) ≠ 0 := (fun hw => l3076 k h hw)
    exact l2010 k a0 s3076

private theorem l3080 (k : Nat) (h : Excluded k) : ((v k 324 1025) ≠ 0) → False := by
    intro a0
    have s3077 : (v k 324 1025) ≠ 1 := (fun hw => l3077 k h hw)
    have s3079 : (v k 324 1025) ≠ 3 := (fun hw => l3079 k h hw)
    have s3078 : (v k 324 1025) ≠ 2 := (fun hw => l3078 k h hw)
    exact l624 k a0 s3077 s3078 s3079

private theorem l3081 (k : Nat) (h : Excluded k) : ((v k 324 1026) = 0) → False := by
    intro a0
    have s3080 : (v k 324 1025) = 0 := Classical.byContradiction (fun hw => l3080 k h hw)
    exact l2013 k a0 s3080

private theorem l3082 (k : Nat) (h : Excluded k) : ((v k 648 2050) = 0) → False := by
    intro a0
    have s3080 : (v k 324 1025) = 0 := Classical.byContradiction (fun hw => l3080 k h hw)
    exact l2482 k a0 s3080

private theorem l3083 (k : Nat) (h : Excluded k) : ((v k 324 1027) = 1) → False := by
    intro a0
    have s3081 : (v k 324 1026) ≠ 0 := (fun hw => l3081 k h hw)
    exact l2033 k a0 s3081

private theorem l3087 (k : Nat) (h : Excluded k) : ((v k 648 2051) = 1) → False := by
    intro a0
    have s3082 : (v k 648 2050) ≠ 0 := (fun hw => l3082 k h hw)
    exact l2497 k a0 s3082

private theorem l3088 (k : Nat) (h : Excluded k) : ((v k 648 2051) = 2) → False := by
    intro a0
    have s3082 : (v k 648 2050) ≠ 0 := (fun hw => l3082 k h hw)
    exact l2499 k a0 s3082

private theorem l3089 (k : Nat) (h : Excluded k) : ((v k 648 2051) = 3) → False := by
    intro a0
    have s3082 : (v k 648 2050) ≠ 0 := (fun hw => l3082 k h hw)
    exact l2502 k a0 s3082

private theorem l3090 (k : Nat) (h : Excluded k) : ((v k 648 2051) ≠ 0) → False := by
    intro a0
    have s3087 : (v k 648 2051) ≠ 1 := (fun hw => l3087 k h hw)
    have s3088 : (v k 648 2051) ≠ 2 := (fun hw => l3088 k h hw)
    have s3089 : (v k 648 2051) ≠ 3 := (fun hw => l3089 k h hw)
    exact l932 k a0 s3087 s3088 s3089

private theorem l3091 (k : Nat) (h : Excluded k) : ((v k 648 2052) = 0) → False := by
    intro a0
    have s3090 : (v k 648 2051) = 0 := Classical.byContradiction (fun hw => l3090 k h hw)
    exact l2505 k a0 s3090

private theorem l3092 (k : Nat) (h : Excluded k) : ((v k 648 2053) = 1) → False := by
    intro a0
    have s3091 : (v k 648 2052) ≠ 0 := (fun hw => l3091 k h hw)
    exact l2525 k a0 s3091

private theorem l3094 (k : Nat) (h : Excluded k) : ((v k 648 2054) = 2) → False := by
    intro a0
    have s3092 : (v k 648 2053) ≠ 1 := (fun hw => l3092 k h hw)
    have s3083 : (v k 324 1027) ≠ 1 := (fun hw => l3083 k h hw)
    exact l2541 k a0 s3092 s3083

private theorem l3095 (k : Nat) (h : Excluded k) : ((v k 648 2054) = 3) → False := by
    intro a0
    have s3092 : (v k 648 2053) ≠ 1 := (fun hw => l3092 k h hw)
    have s3083 : (v k 324 1027) ≠ 1 := (fun hw => l3083 k h hw)
    exact l2545 k a0 s3092 s3083

private theorem l3097 (k : Nat) (h : Excluded k) : ((v k 648 2054) ≠ 1) → False := by
    intro a0
    have s3094 : (v k 648 2054) ≠ 2 := (fun hw => l3094 k h hw)
    have s2973 : (v k 648 2054) ≠ 0 := (fun hw => l2973 k hw)
    have s3095 : (v k 648 2054) ≠ 3 := (fun hw => l3095 k h hw)
    exact l953 k s2973 a0 s3094 s3095

private theorem l3098 (k : Nat) (h : Excluded k) : ((v k 648 2055) = 3) → False := by
    intro a0
    have s3094 : (v k 648 2054) ≠ 2 := (fun hw => l3094 k h hw)
    have s2986 : (v k 216 685) ≠ 2 := (fun hw => l2986 k hw)
    exact l2560 k a0 s3094 s2986

private theorem l3099 (k : Nat) (h : Excluded k) : ((v k 648 2055) = 1) → False := by
    intro a0
    have s3097 : (v k 648 2054) = 1 := Classical.byContradiction (fun hw => l3097 k h hw)
    exact l2549 k a0 s3097

private theorem l3100 (k : Nat) (h : Excluded k) : ((v k 1296 4108) = 1) → False := by
    intro a0
    have s3097 : (v k 648 2054) = 1 := Classical.byContradiction (fun hw => l3097 k h hw)
    exact l2906 k a0 s3097

private theorem l3101 (k : Nat) (h : Excluded k) : ((v k 1296 4109) = 2) → False := by
    intro a0
    have s3100 : (v k 1296 4108) ≠ 1 := (fun hw => l3100 k h hw)
    exact l2922 k a0 s3100

private theorem l3104 (k : Nat) (h : Excluded k) : ((v k 36 113) ≠ 0) → ((v k 108 339) ≠ 1) → False := by
    intro a0 a1
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s3044 : (v k 108 339) ≠ 0 := (fun hw => l3044 k h hw)
    have s1490 : (v k 108 339) ≠ 2 := (fun hw => l1490 k hw s2980 a0)
    have s1494 : (v k 108 339) ≠ 3 := (fun hw => l1494 k hw s2980 a0)
    exact l267 k s3044 a1 s1490 s1494

private theorem l3110 (k : Nat) : ((v k 36 112) = 3) → ((v k 36 111) ≠ 0) → False := by
    intro a0 a1
    have s1268 : (v k 18 56) = 0 := Classical.byContradiction (fun hw => l1268 k a0 a1 hw)
    have s44 : (v k 18 56) ≠ 1 := (fun hw => l44 k s1268 hw)
    have s45 : (v k 18 56) ≠ 2 := (fun hw => l45 k s1268 hw)
    have s1269 : (v k 36 111) = 1 := Classical.byContradiction (fun hw => l1269 k a0 hw s44)
    have s1270 : (v k 36 111) = 2 := Classical.byContradiction (fun hw => l1270 k a0 hw s45)
    exact l89 k s1269 s1270

private theorem l3111 (k : Nat) (h : Excluded k) : ((v k 216 684) = 0) → False := by
    intro a0
    have s3098 : (v k 648 2055) ≠ 3 := (fun hw => l3098 k h hw)
    have s3099 : (v k 648 2055) ≠ 1 := (fun hw => l3099 k h hw)
    have s2981 : (v k 432 1369) ≠ 2 := (fun hw => l2981 k hw)
    have s2982 : (v k 432 1369) ≠ 3 := (fun hw => l2982 k hw)
    have s2949 : (v k 1296 4110) ≠ 3 := (fun hw => l2949 k h hw)
    have s2991 : (v k 1296 4110) ≠ 2 := (fun hw => l2991 k hw)
    have s2973 : (v k 648 2054) ≠ 0 := (fun hw => l2973 k hw)
    have s3100 : (v k 1296 4108) ≠ 1 := (fun hw => l3100 k h hw)
    have s2950 : (v k 1296 4109) ≠ 3 := (fun hw => l2950 k hw)
    have s3101 : (v k 1296 4109) ≠ 2 := (fun hw => l3101 k h hw)
    have s1825 : (v k 216 685) ≠ 0 := (fun hw => l1825 k hw a0)
    have s2192 : (v k 432 1368) ≠ 0 := (fun hw => l2192 k hw a0)
    have s2554 : (v k 648 2055) ≠ 2 := (fun hw => l2554 k hw s2973 s1825)
    have s2211 : (v k 432 1369) ≠ 1 := (fun hw => l2211 k hw s2192)
    have s960 : (v k 648 2055) = 0 := Classical.byContradiction (fun hw => l960 k hw s3099 s2554 s3098)
    have s757 : (v k 432 1369) = 0 := Classical.byContradiction (fun hw => l757 k hw s2211 s2981 s2982)
    have s2928 : (v k 1296 4110) ≠ 0 := (fun hw => l2928 k hw s960)
    have s2890 : (v k 1296 4107) ≠ 0 := (fun hw => l2890 k hw s757)
    have s1184 : (v k 1296 4110) = 1 := Classical.byContradiction (fun hw => l1184 k s2928 hw s2991 s2949)
    have s2910 : (v k 1296 4108) ≠ 2 := (fun hw => l2910 k hw s2890 s2973)
    have s2914 : (v k 1296 4108) ≠ 3 := (fun hw => l2914 k hw s2890 s2973)
    have s2930 : (v k 1296 4109) ≠ 1 := (fun hw => l2930 k s1184 hw)
    have s1170 : (v k 1296 4108) = 0 := Classical.byContradiction (fun hw => l1170 k hw s3100 s2910 s2914)
    have s1177 : (v k 1296 4109) = 0 := Classical.byContradiction (fun hw => l1177 k hw s2930 s3101 s2950)
    exact l2917 k s1177 s1170

private theorem l3116 (k : Nat) (h : Excluded k) : ((v k 108 342) ≠ 0) → ((v k 72 228) ≠ 0) → ((v k 216 683) ≠ 0) → False := by
    intro a0 a1 a2
    have s3068 : (v k 216 683) ≠ 2 := (fun hw => l3068 k h hw)
    have s3069 : (v k 216 683) ≠ 3 := (fun hw => l3069 k h hw)
    have s3111 : (v k 216 684) ≠ 0 := (fun hw => l3111 k h hw)
    have s491 : (v k 216 683) = 1 := Classical.byContradiction (fun hw => l491 k a2 hw s3068 s3069)
    have s1810 : (v k 216 684) ≠ 1 := (fun hw => l1810 k hw s491)
    have s1817 : (v k 216 684) ≠ 2 := (fun hw => l1817 k hw a2 a0 a1)
    have s1822 : (v k 216 684) ≠ 3 := (fun hw => l1822 k hw a2 a0 a1)
    exact l498 k s3111 s1810 s1817 s1822

private theorem l3117 (k : Nat) (h : Excluded k) : ((v k 18 57) ≠ 0) → ((v k 54 171) ≠ 0) → False := by
    intro a0 a1
    have s3051 : (v k 54 170) ≠ 0 := (fun hw => l3051 k h hw)
    have s1337 : (v k 54 171) ≠ 1 := (fun hw => l1337 k hw s3051 a0)
    have s1340 : (v k 54 171) ≠ 2 := (fun hw => l1340 k hw s3051 a0)
    have s1344 : (v k 54 171) ≠ 3 := (fun hw => l1344 k hw s3051 a0)
    exact l155 k a1 s1337 s1340 s1344

private theorem l3118 (k : Nat) : ((v k 36 111) ≠ 0) → ((v k 18 56) ≠ 0) → ((v k 36 112) ≠ 0) → False := by
    intro a0 a1 a2
    have s3110 : (v k 36 112) ≠ 3 := (fun hw => l3110 k hw a0)
    have s1264 : (v k 36 112) ≠ 2 := (fun hw => l1264 k hw a0 a1)
    have s1261 : (v k 36 112) ≠ 1 := (fun hw => l1261 k hw a0 a1)
    exact l92 k a2 s1261 s1264 s3110

private theorem l3121 (k : Nat) : ((v k 12 37) = 3) → False := by
    intro a0
    have s1226 : (v k 12 36) = 0 := Classical.byContradiction (fun hw => l1226 k a0 hw)
    have s1228 : (v k 12 36) = 2 := Classical.byContradiction (fun hw => l1228 k a0 hw)
    exact l31 k s1226 s1228

private theorem l3122 (k : Nat) : ((v k 6 18) ≠ 0) → ((v k 6 19) ≠ 0) → False := by
    intro a0 a1
    have s1193 : (v k 6 19) ≠ 1 := (fun hw => l1193 k hw a0)
    have s1195 : (v k 6 19) ≠ 2 := (fun hw => l1195 k hw a0)
    have s1198 : (v k 6 19) ≠ 3 := (fun hw => l1198 k hw a0)
    exact l15 k a1 s1193 s1195 s1198

private theorem l3123 (k : Nat) (h : Excluded k) : ((v k 36 113) = 0) → ((v k 216 683) ≠ 0) → False := by
    intro a0 a1
    have s3121 : (v k 12 37) ≠ 3 := (fun hw => l3121 k hw)
    have s1271 : (v k 36 112) ≠ 0 := (fun hw => l1271 k a0 hw)
    have s1348 : (v k 72 226) ≠ 0 := (fun hw => l1348 k hw a0)
    have s1363 : (v k 72 227) ≠ 1 := (fun hw => l1363 k hw s1348)
    have s1365 : (v k 72 227) ≠ 2 := (fun hw => l1365 k hw s1348)
    have s1368 : (v k 72 227) ≠ 3 := (fun hw => l1368 k hw s1348)
    have s183 : (v k 72 227) = 0 := Classical.byContradiction (fun hw => l183 k hw s1363 s1365 s1368)
    have s1371 : (v k 72 228) ≠ 0 := (fun hw => l1371 k hw s183)
    have s3116 : (v k 108 342) = 0 := Classical.byContradiction (fun hw => l3116 k h hw s1371 a1)
    have s1522 : (v k 54 171) ≠ 0 := (fun hw => l1522 k s3116 hw)
    have s3117 : (v k 18 57) = 0 := Classical.byContradiction (fun hw => l3117 k h hw s1522)
    have s1229 : (v k 18 56) ≠ 0 := (fun hw => l1229 k s3117 hw)
    have s1230 : (v k 6 19) ≠ 0 := (fun hw => l1230 k s3117 hw)
    have s3118 : (v k 36 111) = 0 := Classical.byContradiction (fun hw => l3118 k hw s1229 s1271)
    have s1244 : (v k 12 37) ≠ 0 := (fun hw => l1244 k s3118 hw)
    have s3122 : (v k 6 18) = 0 := Classical.byContradiction (fun hw => l3122 k hw s1230)
    have s1202 : (v k 12 36) ≠ 0 := (fun hw => l1202 k hw s3122)
    have s1221 : (v k 12 37) ≠ 1 := (fun hw => l1221 k hw s1202)
    have s1223 : (v k 12 37) ≠ 2 := (fun hw => l1223 k hw s1202)
    exact l36 k s1244 s1221 s1223 s3121

private theorem l3124 (k : Nat) (h : Excluded k) : ((v k 36 113) ≠ 0) → False := by
    intro a0
    have s2980 : (v k 108 338) ≠ 0 := (fun hw => l2980 k hw)
    have s1487 : (v k 108 339) ≠ 1 := (fun hw => l1487 k hw s2980 a0)
    exact l3104 k h a0 s1487

private theorem l3130 (k : Nat) (h : Excluded k) : ((v k 72 226) = 0) → False := by
    intro a0
    have s3124 : (v k 36 113) = 0 := Classical.byContradiction (fun hw => l3124 k h hw)
    exact l1348 k a0 s3124

private theorem l3132 (k : Nat) (h : Excluded k) : ((v k 216 683) ≠ 0) → False := by
    intro a0
    have s3124 : (v k 36 113) = 0 := Classical.byContradiction (fun hw => l3124 k h hw)
    exact l3123 k h s3124 a0

private theorem l3133 (k : Nat) (h : Excluded k) : ((v k 72 227) = 1) → False := by
    intro a0
    have s3130 : (v k 72 226) ≠ 0 := (fun hw => l3130 k h hw)
    exact l1363 k a0 s3130

private theorem l3134 (k : Nat) (h : Excluded k) : ((v k 72 227) = 2) → False := by
    intro a0
    have s3130 : (v k 72 226) ≠ 0 := (fun hw => l3130 k h hw)
    exact l1365 k a0 s3130

private theorem l3135 (k : Nat) (h : Excluded k) : ((v k 72 227) = 3) → False := by
    intro a0
    have s3130 : (v k 72 226) ≠ 0 := (fun hw => l3130 k h hw)
    exact l1368 k a0 s3130

private theorem l3138 (k : Nat) (h : Excluded k) : ((v k 216 682) = 0) → False := by
    intro a0
    have s3132 : (v k 216 683) = 0 := Classical.byContradiction (fun hw => l3132 k h hw)
    exact l1797 k s3132 a0

private theorem l3139 (k : Nat) (h : Excluded k) : ((v k 72 227) ≠ 0) → False := by
    intro a0
    have s3133 : (v k 72 227) ≠ 1 := (fun hw => l3133 k h hw)
    have s3134 : (v k 72 227) ≠ 2 := (fun hw => l3134 k h hw)
    have s3135 : (v k 72 227) ≠ 3 := (fun hw => l3135 k h hw)
    exact l183 k a0 s3133 s3134 s3135

private theorem l3141 (k : Nat) (h : Excluded k) : ((v k 216 681) = 0) → False := by
    intro a0
    have s3139 : (v k 72 227) = 0 := Classical.byContradiction (fun hw => l3139 k h hw)
    exact l1770 k a0 s3139

private theorem l3142 (k : Nat) (h : Excluded k) : ((v k 216 682) = 2) → False := by
    intro a0
    have s3141 : (v k 216 681) ≠ 0 := (fun hw => l3141 k h hw)
    have s3060 : (v k 108 341) ≠ 0 := (fun hw => l3060 k h hw)
    exact l1790 k a0 s3141 s3060

private theorem l3143 (k : Nat) (h : Excluded k) : ((v k 216 682) = 3) → False := by
    intro a0
    have s3141 : (v k 216 681) ≠ 0 := (fun hw => l3141 k h hw)
    have s3060 : (v k 108 341) ≠ 0 := (fun hw => l3060 k h hw)
    exact l1794 k a0 s3141 s3060

private theorem l3144 (k : Nat) (h : Excluded k) : False := by
    have s3142 : (v k 216 682) ≠ 2 := (fun hw => l3142 k h hw)
    have s3143 : (v k 216 682) ≠ 3 := (fun hw => l3143 k h hw)
    have s3062 : (v k 216 682) ≠ 1 := (fun hw => l3062 k h hw)
    have s3138 : (v k 216 682) ≠ 0 := (fun hw => l3138 k h hw)
    exact l484 k s3138 s3062 s3142 s3143

end W00

/-- A certified window for indices in [3888,4044), modulo translation by 1296. -/

theorem window00 (k n : Nat) (lo : 1296*k+3888 ≤ n) (hi : n < 1296*k+4044) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W00.l3144 k
  exact ⟨avoid 4044 (by omega) (by omega),
    avoid 4056 (by omega) (by omega),
    avoid 4074 (by omega) (by omega),
    avoid 4092 (by omega) (by omega),
    avoid 4110 (by omega) (by omega)⟩

end IMark

end NHLocal
