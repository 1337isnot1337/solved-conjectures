import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow04

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow04.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W04

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4506 ≠ 3 ∧ v k 1296 4524 ≠ 3 ∧ v k 1296 4566 ≠ 3 ∧ v k 1296 4578 ≠ 3 ∧ v k 1296 4590 ≠ 3 ∧ v k 1296 4596 ≠ 3

private theorem l29 (k : Nat) : ((v k 24 83) ≠ 0) → ((v k 24 83) ≠ 1) → ((v k 24 83) ≠ 2) → ((v k 24 83) ≠ 3) → False := allVals (v k 24 83)

private theorem l37 (k : Nat) : ((v k 24 84) = 0) → ((v k 24 84) = 1) → False := distinct01 (v k 24 84)

private theorem l43 (k : Nat) : ((v k 24 85) ≠ 0) → ((v k 24 85) ≠ 1) → ((v k 24 85) ≠ 2) → ((v k 24 85) ≠ 3) → False := allVals (v k 24 85)

private theorem l44 (k : Nat) : ((v k 24 85) = 0) → ((v k 24 85) = 1) → False := distinct01 (v k 24 85)

private theorem l45 (k : Nat) : ((v k 24 85) = 0) → ((v k 24 85) = 2) → False := distinct02 (v k 24 85)

private theorem l58 (k : Nat) : ((v k 36 124) = 0) → ((v k 36 124) = 1) → False := distinct01 (v k 36 124)

private theorem l64 (k : Nat) : ((v k 36 125) ≠ 0) → ((v k 36 125) ≠ 1) → ((v k 36 125) ≠ 2) → ((v k 36 125) ≠ 3) → False := allVals (v k 36 125)

private theorem l72 (k : Nat) : ((v k 36 126) = 0) → ((v k 36 126) = 1) → False := distinct01 (v k 36 126)

private theorem l78 (k : Nat) : ((v k 36 127) ≠ 0) → ((v k 36 127) ≠ 1) → ((v k 36 127) ≠ 2) → ((v k 36 127) ≠ 3) → False := allVals (v k 36 127)

private theorem l82 (k : Nat) : ((v k 36 127) = 1) → ((v k 36 127) = 2) → False := distinct12 (v k 36 127)

private theorem l93 (k : Nat) : ((v k 48 168) = 0) → ((v k 48 168) = 1) → False := distinct01 (v k 48 168)

private theorem l99 (k : Nat) : ((v k 48 169) ≠ 0) → ((v k 48 169) ≠ 1) → ((v k 48 169) ≠ 2) → ((v k 48 169) ≠ 3) → False := allVals (v k 48 169)

private theorem l103 (k : Nat) : ((v k 48 169) = 1) → ((v k 48 169) = 2) → False := distinct12 (v k 48 169)

private theorem l106 (k : Nat) : ((v k 48 170) ≠ 0) → ((v k 48 170) ≠ 1) → ((v k 48 170) ≠ 2) → ((v k 48 170) ≠ 3) → False := allVals (v k 48 170)

private theorem l120 (k : Nat) : ((v k 54 187) ≠ 0) → ((v k 54 187) ≠ 1) → ((v k 54 187) ≠ 2) → ((v k 54 187) ≠ 3) → False := allVals (v k 54 187)

private theorem l148 (k : Nat) : ((v k 54 191) ≠ 0) → ((v k 54 191) ≠ 1) → ((v k 54 191) ≠ 2) → ((v k 54 191) ≠ 3) → False := allVals (v k 54 191)

private theorem l169 (k : Nat) : ((v k 72 247) ≠ 0) → ((v k 72 247) ≠ 1) → ((v k 72 247) ≠ 2) → ((v k 72 247) ≠ 3) → False := allVals (v k 72 247)

private theorem l183 (k : Nat) : ((v k 72 249) ≠ 0) → ((v k 72 249) ≠ 1) → ((v k 72 249) ≠ 2) → ((v k 72 249) ≠ 3) → False := allVals (v k 72 249)

private theorem l190 (k : Nat) : ((v k 72 250) ≠ 0) → ((v k 72 250) ≠ 1) → ((v k 72 250) ≠ 2) → ((v k 72 250) ≠ 3) → False := allVals (v k 72 250)

private theorem l191 (k : Nat) : ((v k 72 250) = 0) → ((v k 72 250) = 1) → False := distinct01 (v k 72 250)

private theorem l197 (k : Nat) : ((v k 72 251) ≠ 0) → ((v k 72 251) ≠ 1) → ((v k 72 251) ≠ 2) → ((v k 72 251) ≠ 3) → False := allVals (v k 72 251)

private theorem l211 (k : Nat) : ((v k 72 253) ≠ 0) → ((v k 72 253) ≠ 1) → ((v k 72 253) ≠ 2) → ((v k 72 253) ≠ 3) → False := allVals (v k 72 253)

private theorem l218 (k : Nat) : ((v k 72 254) ≠ 0) → ((v k 72 254) ≠ 1) → ((v k 72 254) ≠ 2) → ((v k 72 254) ≠ 3) → False := allVals (v k 72 254)

private theorem l222 (k : Nat) : ((v k 72 254) = 1) → ((v k 72 254) = 2) → False := distinct12 (v k 72 254)

private theorem l225 (k : Nat) : ((v k 72 255) ≠ 0) → ((v k 72 255) ≠ 1) → ((v k 72 255) ≠ 2) → ((v k 72 255) ≠ 3) → False := allVals (v k 72 255)

private theorem l226 (k : Nat) : ((v k 72 255) = 0) → ((v k 72 255) = 1) → False := distinct01 (v k 72 255)

private theorem l227 (k : Nat) : ((v k 72 255) = 0) → ((v k 72 255) = 2) → False := distinct02 (v k 72 255)

private theorem l246 (k : Nat) : ((v k 108 373) ≠ 0) → ((v k 108 373) ≠ 1) → ((v k 108 373) ≠ 2) → ((v k 108 373) ≠ 3) → False := allVals (v k 108 373)

private theorem l260 (k : Nat) : ((v k 108 375) ≠ 0) → ((v k 108 375) ≠ 1) → ((v k 108 375) ≠ 2) → ((v k 108 375) ≠ 3) → False := allVals (v k 108 375)

private theorem l274 (k : Nat) : ((v k 108 377) ≠ 0) → ((v k 108 377) ≠ 1) → ((v k 108 377) ≠ 2) → ((v k 108 377) ≠ 3) → False := allVals (v k 108 377)

private theorem l288 (k : Nat) : ((v k 108 379) ≠ 0) → ((v k 108 379) ≠ 1) → ((v k 108 379) ≠ 2) → ((v k 108 379) ≠ 3) → False := allVals (v k 108 379)

private theorem l296 (k : Nat) : ((v k 108 380) = 0) → ((v k 108 380) = 1) → False := distinct01 (v k 108 380)

private theorem l302 (k : Nat) : ((v k 108 381) ≠ 0) → ((v k 108 381) ≠ 1) → ((v k 108 381) ≠ 2) → ((v k 108 381) ≠ 3) → False := allVals (v k 108 381)

private theorem l309 (k : Nat) : ((v k 108 382) ≠ 0) → ((v k 108 382) ≠ 1) → ((v k 108 382) ≠ 2) → ((v k 108 382) ≠ 3) → False := allVals (v k 108 382)

private theorem l316 (k : Nat) : ((v k 108 383) ≠ 0) → ((v k 108 383) ≠ 1) → ((v k 108 383) ≠ 2) → ((v k 108 383) ≠ 3) → False := allVals (v k 108 383)

private theorem l317 (k : Nat) : ((v k 108 383) = 0) → ((v k 108 383) = 1) → False := distinct01 (v k 108 383)

private theorem l320 (k : Nat) : ((v k 108 383) = 1) → ((v k 108 383) = 2) → False := distinct12 (v k 108 383)

private theorem l351 (k : Nat) : ((v k 144 508) ≠ 0) → ((v k 144 508) ≠ 1) → ((v k 144 508) ≠ 2) → ((v k 144 508) ≠ 3) → False := allVals (v k 144 508)

private theorem l358 (k : Nat) : ((v k 144 509) ≠ 0) → ((v k 144 509) ≠ 1) → ((v k 144 509) ≠ 2) → ((v k 144 509) ≠ 3) → False := allVals (v k 144 509)

private theorem l365 (k : Nat) : ((v k 144 510) ≠ 0) → ((v k 144 510) ≠ 1) → ((v k 144 510) ≠ 2) → ((v k 144 510) ≠ 3) → False := allVals (v k 144 510)

private theorem l379 (k : Nat) : ((v k 162 565) ≠ 0) → ((v k 162 565) ≠ 1) → ((v k 162 565) ≠ 2) → ((v k 162 565) ≠ 3) → False := allVals (v k 162 565)

private theorem l435 (k : Nat) : ((v k 216 748) ≠ 0) → ((v k 216 748) ≠ 1) → ((v k 216 748) ≠ 2) → ((v k 216 748) ≠ 3) → False := allVals (v k 216 748)

private theorem l449 (k : Nat) : ((v k 216 750) ≠ 0) → ((v k 216 750) ≠ 1) → ((v k 216 750) ≠ 2) → ((v k 216 750) ≠ 3) → False := allVals (v k 216 750)

private theorem l456 (k : Nat) : ((v k 216 751) ≠ 0) → ((v k 216 751) ≠ 1) → ((v k 216 751) ≠ 2) → ((v k 216 751) ≠ 3) → False := allVals (v k 216 751)

private theorem l470 (k : Nat) : ((v k 216 753) ≠ 0) → ((v k 216 753) ≠ 1) → ((v k 216 753) ≠ 2) → ((v k 216 753) ≠ 3) → False := allVals (v k 216 753)

private theorem l477 (k : Nat) : ((v k 216 754) ≠ 0) → ((v k 216 754) ≠ 1) → ((v k 216 754) ≠ 2) → ((v k 216 754) ≠ 3) → False := allVals (v k 216 754)

private theorem l498 (k : Nat) : ((v k 216 760) ≠ 0) → ((v k 216 760) ≠ 1) → ((v k 216 760) ≠ 2) → ((v k 216 760) ≠ 3) → False := allVals (v k 216 760)

private theorem l505 (k : Nat) : ((v k 216 761) ≠ 0) → ((v k 216 761) ≠ 1) → ((v k 216 761) ≠ 2) → ((v k 216 761) ≠ 3) → False := allVals (v k 216 761)

private theorem l512 (k : Nat) : ((v k 216 762) ≠ 0) → ((v k 216 762) ≠ 1) → ((v k 216 762) ≠ 2) → ((v k 216 762) ≠ 3) → False := allVals (v k 216 762)

private theorem l513 (k : Nat) : ((v k 216 762) = 0) → ((v k 216 762) = 1) → False := distinct01 (v k 216 762)

private theorem l514 (k : Nat) : ((v k 216 762) = 0) → ((v k 216 762) = 2) → False := distinct02 (v k 216 762)

private theorem l519 (k : Nat) : ((v k 216 763) ≠ 0) → ((v k 216 763) ≠ 1) → ((v k 216 763) ≠ 2) → ((v k 216 763) ≠ 3) → False := allVals (v k 216 763)

private theorem l530 (k : Nat) : ((v k 216 764) = 1) → ((v k 216 764) = 2) → False := distinct12 (v k 216 764)

private theorem l533 (k : Nat) : ((v k 216 765) ≠ 0) → ((v k 216 765) ≠ 1) → ((v k 216 765) ≠ 2) → ((v k 216 765) ≠ 3) → False := allVals (v k 216 765)

private theorem l534 (k : Nat) : ((v k 216 765) = 0) → ((v k 216 765) = 1) → False := distinct01 (v k 216 765)

private theorem l540 (k : Nat) : ((v k 216 766) ≠ 0) → ((v k 216 766) ≠ 1) → ((v k 216 766) ≠ 2) → ((v k 216 766) ≠ 3) → False := allVals (v k 216 766)

private theorem l542 (k : Nat) : ((v k 216 766) = 0) → ((v k 216 766) = 2) → False := distinct02 (v k 216 766)

private theorem l544 (k : Nat) : ((v k 216 766) = 1) → ((v k 216 766) = 2) → False := distinct12 (v k 216 766)

private theorem l575 (k : Nat) : ((v k 324 1129) ≠ 0) → ((v k 324 1129) ≠ 1) → ((v k 324 1129) ≠ 2) → ((v k 324 1129) ≠ 3) → False := allVals (v k 324 1129)

private theorem l610 (k : Nat) : ((v k 324 1141) ≠ 0) → ((v k 324 1141) ≠ 1) → ((v k 324 1141) ≠ 2) → ((v k 324 1141) ≠ 3) → False := allVals (v k 324 1141)

private theorem l624 (k : Nat) : ((v k 324 1143) ≠ 0) → ((v k 324 1143) ≠ 1) → ((v k 324 1143) ≠ 2) → ((v k 324 1143) ≠ 3) → False := allVals (v k 324 1143)

private theorem l638 (k : Nat) : ((v k 324 1145) ≠ 0) → ((v k 324 1145) ≠ 1) → ((v k 324 1145) ≠ 2) → ((v k 324 1145) ≠ 3) → False := allVals (v k 324 1145)

private theorem l646 (k : Nat) : ((v k 324 1146) = 0) → ((v k 324 1146) = 1) → False := distinct01 (v k 324 1146)

private theorem l652 (k : Nat) : ((v k 324 1147) ≠ 0) → ((v k 324 1147) ≠ 1) → ((v k 324 1147) ≠ 2) → ((v k 324 1147) ≠ 3) → False := allVals (v k 324 1147)

private theorem l666 (k : Nat) : ((v k 324 1149) ≠ 0) → ((v k 324 1149) ≠ 1) → ((v k 324 1149) ≠ 2) → ((v k 324 1149) ≠ 3) → False := allVals (v k 324 1149)

private theorem l670 (k : Nat) : ((v k 324 1149) = 1) → ((v k 324 1149) = 2) → False := distinct12 (v k 324 1149)

private theorem l681 (k : Nat) : ((v k 432 1500) = 0) → ((v k 432 1500) = 1) → False := distinct01 (v k 432 1500)

private theorem l682 (k : Nat) : ((v k 432 1500) = 0) → ((v k 432 1500) = 2) → False := distinct02 (v k 432 1500)

private theorem l687 (k : Nat) : ((v k 432 1501) ≠ 0) → ((v k 432 1501) ≠ 1) → ((v k 432 1501) ≠ 2) → ((v k 432 1501) ≠ 3) → False := allVals (v k 432 1501)

private theorem l694 (k : Nat) : ((v k 432 1502) ≠ 0) → ((v k 432 1502) ≠ 1) → ((v k 432 1502) ≠ 2) → ((v k 432 1502) ≠ 3) → False := allVals (v k 432 1502)

private theorem l715 (k : Nat) : ((v k 432 1507) ≠ 0) → ((v k 432 1507) ≠ 1) → ((v k 432 1507) ≠ 2) → ((v k 432 1507) ≠ 3) → False := allVals (v k 432 1507)

private theorem l722 (k : Nat) : ((v k 432 1508) ≠ 0) → ((v k 432 1508) ≠ 1) → ((v k 432 1508) ≠ 2) → ((v k 432 1508) ≠ 3) → False := allVals (v k 432 1508)

private theorem l743 (k : Nat) : ((v k 432 1521) ≠ 0) → ((v k 432 1521) ≠ 1) → ((v k 432 1521) ≠ 2) → ((v k 432 1521) ≠ 3) → False := allVals (v k 432 1521)

private theorem l750 (k : Nat) : ((v k 432 1522) ≠ 0) → ((v k 432 1522) ≠ 1) → ((v k 432 1522) ≠ 2) → ((v k 432 1522) ≠ 3) → False := allVals (v k 432 1522)

private theorem l771 (k : Nat) : ((v k 432 1525) ≠ 0) → ((v k 432 1525) ≠ 1) → ((v k 432 1525) ≠ 2) → ((v k 432 1525) ≠ 3) → False := allVals (v k 432 1525)

private theorem l778 (k : Nat) : ((v k 432 1526) ≠ 0) → ((v k 432 1526) ≠ 1) → ((v k 432 1526) ≠ 2) → ((v k 432 1526) ≠ 3) → False := allVals (v k 432 1526)

private theorem l785 (k : Nat) : ((v k 432 1527) ≠ 0) → ((v k 432 1527) ≠ 1) → ((v k 432 1527) ≠ 2) → ((v k 432 1527) ≠ 3) → False := allVals (v k 432 1527)

private theorem l792 (k : Nat) : ((v k 432 1528) ≠ 0) → ((v k 432 1528) ≠ 1) → ((v k 432 1528) ≠ 2) → ((v k 432 1528) ≠ 3) → False := allVals (v k 432 1528)

private theorem l793 (k : Nat) : ((v k 432 1528) = 0) → ((v k 432 1528) = 1) → False := distinct01 (v k 432 1528)

private theorem l799 (k : Nat) : ((v k 432 1529) ≠ 0) → ((v k 432 1529) ≠ 1) → ((v k 432 1529) ≠ 2) → ((v k 432 1529) ≠ 3) → False := allVals (v k 432 1529)

private theorem l800 (k : Nat) : ((v k 432 1529) = 0) → ((v k 432 1529) = 1) → False := distinct01 (v k 432 1529)

private theorem l806 (k : Nat) : ((v k 432 1530) ≠ 0) → ((v k 432 1530) ≠ 1) → ((v k 432 1530) ≠ 2) → ((v k 432 1530) ≠ 3) → False := allVals (v k 432 1530)

private theorem l813 (k : Nat) : ((v k 432 1531) ≠ 0) → ((v k 432 1531) ≠ 1) → ((v k 432 1531) ≠ 2) → ((v k 432 1531) ≠ 3) → False := allVals (v k 432 1531)

private theorem l820 (k : Nat) : ((v k 432 1532) ≠ 0) → ((v k 432 1532) ≠ 1) → ((v k 432 1532) ≠ 2) → ((v k 432 1532) ≠ 3) → False := allVals (v k 432 1532)

private theorem l836 (k : Nat) : ((v k 648 2250) = 0) → ((v k 648 2250) = 2) → False := distinct02 (v k 648 2250)

private theorem l841 (k : Nat) : ((v k 648 2251) ≠ 0) → ((v k 648 2251) ≠ 1) → ((v k 648 2251) ≠ 2) → ((v k 648 2251) ≠ 3) → False := allVals (v k 648 2251)

private theorem l855 (k : Nat) : ((v k 648 2253) ≠ 0) → ((v k 648 2253) ≠ 1) → ((v k 648 2253) ≠ 2) → ((v k 648 2253) ≠ 3) → False := allVals (v k 648 2253)

private theorem l876 (k : Nat) : ((v k 648 2260) ≠ 0) → ((v k 648 2260) ≠ 1) → ((v k 648 2260) ≠ 2) → ((v k 648 2260) ≠ 3) → False := allVals (v k 648 2260)

private theorem l890 (k : Nat) : ((v k 648 2262) ≠ 0) → ((v k 648 2262) ≠ 1) → ((v k 648 2262) ≠ 2) → ((v k 648 2262) ≠ 3) → False := allVals (v k 648 2262)

private theorem l911 (k : Nat) : ((v k 648 2281) ≠ 0) → ((v k 648 2281) ≠ 1) → ((v k 648 2281) ≠ 2) → ((v k 648 2281) ≠ 3) → False := allVals (v k 648 2281)

private theorem l925 (k : Nat) : ((v k 648 2283) ≠ 0) → ((v k 648 2283) ≠ 1) → ((v k 648 2283) ≠ 2) → ((v k 648 2283) ≠ 3) → False := allVals (v k 648 2283)

private theorem l946 (k : Nat) : ((v k 648 2287) ≠ 0) → ((v k 648 2287) ≠ 1) → ((v k 648 2287) ≠ 2) → ((v k 648 2287) ≠ 3) → False := allVals (v k 648 2287)

private theorem l960 (k : Nat) : ((v k 648 2289) ≠ 0) → ((v k 648 2289) ≠ 1) → ((v k 648 2289) ≠ 2) → ((v k 648 2289) ≠ 3) → False := allVals (v k 648 2289)

private theorem l988 (k : Nat) : ((v k 648 2295) ≠ 0) → ((v k 648 2295) ≠ 1) → ((v k 648 2295) ≠ 2) → ((v k 648 2295) ≠ 3) → False := allVals (v k 648 2295)

private theorem l995 (k : Nat) : ((v k 648 2296) ≠ 0) → ((v k 648 2296) ≠ 1) → ((v k 648 2296) ≠ 2) → ((v k 648 2296) ≠ 3) → False := allVals (v k 648 2296)

private theorem l1003 (k : Nat) : ((v k 648 2297) = 0) → ((v k 648 2297) = 1) → False := distinct01 (v k 648 2297)

private theorem l1004 (k : Nat) : ((v k 648 2297) = 0) → ((v k 648 2297) = 2) → False := distinct02 (v k 648 2297)

private theorem l1009 (k : Nat) : ((v k 648 2298) ≠ 0) → ((v k 648 2298) ≠ 1) → ((v k 648 2298) ≠ 2) → ((v k 648 2298) ≠ 3) → False := allVals (v k 648 2298)

private theorem l1014 (k : Nat) : ((v k 648 2298) = 1) → ((v k 648 2298) = 3) → False := distinct13 (v k 648 2298)

private theorem l1030 (k : Nat) : ((v k 1296 4504) ≠ 0) → ((v k 1296 4504) ≠ 1) → ((v k 1296 4504) ≠ 2) → ((v k 1296 4504) ≠ 3) → False := allVals (v k 1296 4504)

private theorem l1032 (k : Nat) : ((v k 1296 4504) = 0) → ((v k 1296 4504) = 2) → False := distinct02 (v k 1296 4504)

private theorem l1037 (k : Nat) : ((v k 1296 4505) ≠ 0) → ((v k 1296 4505) ≠ 1) → ((v k 1296 4505) ≠ 2) → ((v k 1296 4505) ≠ 3) → False := allVals (v k 1296 4505)

private theorem l1044 (k : Nat) : ((v k 1296 4506) ≠ 0) → ((v k 1296 4506) ≠ 1) → ((v k 1296 4506) ≠ 2) → ((v k 1296 4506) ≠ 3) → False := allVals (v k 1296 4506)

private theorem l1065 (k : Nat) : ((v k 1296 4522) ≠ 0) → ((v k 1296 4522) ≠ 1) → ((v k 1296 4522) ≠ 2) → ((v k 1296 4522) ≠ 3) → False := allVals (v k 1296 4522)

private theorem l1067 (k : Nat) : ((v k 1296 4522) = 0) → ((v k 1296 4522) = 2) → False := distinct02 (v k 1296 4522)

private theorem l1072 (k : Nat) : ((v k 1296 4523) ≠ 0) → ((v k 1296 4523) ≠ 1) → ((v k 1296 4523) ≠ 2) → ((v k 1296 4523) ≠ 3) → False := allVals (v k 1296 4523)

private theorem l1079 (k : Nat) : ((v k 1296 4524) ≠ 0) → ((v k 1296 4524) ≠ 1) → ((v k 1296 4524) ≠ 2) → ((v k 1296 4524) ≠ 3) → False := allVals (v k 1296 4524)

private theorem l1100 (k : Nat) : ((v k 1296 4564) ≠ 0) → ((v k 1296 4564) ≠ 1) → ((v k 1296 4564) ≠ 2) → ((v k 1296 4564) ≠ 3) → False := allVals (v k 1296 4564)

private theorem l1102 (k : Nat) : ((v k 1296 4564) = 0) → ((v k 1296 4564) = 2) → False := distinct02 (v k 1296 4564)

private theorem l1107 (k : Nat) : ((v k 1296 4565) ≠ 0) → ((v k 1296 4565) ≠ 1) → ((v k 1296 4565) ≠ 2) → ((v k 1296 4565) ≠ 3) → False := allVals (v k 1296 4565)

private theorem l1114 (k : Nat) : ((v k 1296 4566) ≠ 0) → ((v k 1296 4566) ≠ 1) → ((v k 1296 4566) ≠ 2) → ((v k 1296 4566) ≠ 3) → False := allVals (v k 1296 4566)

private theorem l1135 (k : Nat) : ((v k 1296 4576) ≠ 0) → ((v k 1296 4576) ≠ 1) → ((v k 1296 4576) ≠ 2) → ((v k 1296 4576) ≠ 3) → False := allVals (v k 1296 4576)

private theorem l1137 (k : Nat) : ((v k 1296 4576) = 0) → ((v k 1296 4576) = 2) → False := distinct02 (v k 1296 4576)

private theorem l1142 (k : Nat) : ((v k 1296 4577) ≠ 0) → ((v k 1296 4577) ≠ 1) → ((v k 1296 4577) ≠ 2) → ((v k 1296 4577) ≠ 3) → False := allVals (v k 1296 4577)

private theorem l1149 (k : Nat) : ((v k 1296 4578) ≠ 0) → ((v k 1296 4578) ≠ 1) → ((v k 1296 4578) ≠ 2) → ((v k 1296 4578) ≠ 3) → False := allVals (v k 1296 4578)

private theorem l1165 (k : Nat) : ((v k 1296 4584) = 0) → ((v k 1296 4584) = 2) → False := distinct02 (v k 1296 4584)

private theorem l1170 (k : Nat) : ((v k 1296 4585) ≠ 0) → ((v k 1296 4585) ≠ 1) → ((v k 1296 4585) ≠ 2) → ((v k 1296 4585) ≠ 3) → False := allVals (v k 1296 4585)

private theorem l1179 (k : Nat) : ((v k 1296 4586) = 0) → ((v k 1296 4586) = 2) → False := distinct02 (v k 1296 4586)

private theorem l1181 (k : Nat) : ((v k 1296 4586) = 1) → ((v k 1296 4586) = 2) → False := distinct12 (v k 1296 4586)

private theorem l1184 (k : Nat) : ((v k 1296 4587) ≠ 0) → ((v k 1296 4587) ≠ 1) → ((v k 1296 4587) ≠ 2) → ((v k 1296 4587) ≠ 3) → False := allVals (v k 1296 4587)

private theorem l1191 (k : Nat) : ((v k 1296 4588) ≠ 0) → ((v k 1296 4588) ≠ 1) → ((v k 1296 4588) ≠ 2) → ((v k 1296 4588) ≠ 3) → False := allVals (v k 1296 4588)

private theorem l1198 (k : Nat) : ((v k 1296 4589) ≠ 0) → ((v k 1296 4589) ≠ 1) → ((v k 1296 4589) ≠ 2) → ((v k 1296 4589) ≠ 3) → False := allVals (v k 1296 4589)

private theorem l1205 (k : Nat) : ((v k 1296 4590) ≠ 0) → ((v k 1296 4590) ≠ 1) → ((v k 1296 4590) ≠ 2) → ((v k 1296 4590) ≠ 3) → False := allVals (v k 1296 4590)

private theorem l1219 (k : Nat) : ((v k 1296 4593) ≠ 0) → ((v k 1296 4593) ≠ 1) → ((v k 1296 4593) ≠ 2) → ((v k 1296 4593) ≠ 3) → False := allVals (v k 1296 4593)

private theorem l1220 (k : Nat) : ((v k 1296 4593) = 0) → ((v k 1296 4593) = 1) → False := distinct01 (v k 1296 4593)

private theorem l1222 (k : Nat) : ((v k 1296 4593) = 0) → ((v k 1296 4593) = 3) → False := distinct03 (v k 1296 4593)

private theorem l1223 (k : Nat) : ((v k 1296 4593) = 1) → ((v k 1296 4593) = 2) → False := distinct12 (v k 1296 4593)

private theorem l1224 (k : Nat) : ((v k 1296 4593) = 1) → ((v k 1296 4593) = 3) → False := distinct13 (v k 1296 4593)

private theorem l1226 (k : Nat) : ((v k 1296 4594) ≠ 0) → ((v k 1296 4594) ≠ 1) → ((v k 1296 4594) ≠ 2) → ((v k 1296 4594) ≠ 3) → False := allVals (v k 1296 4594)

private theorem l1228 (k : Nat) : ((v k 1296 4594) = 0) → ((v k 1296 4594) = 2) → False := distinct02 (v k 1296 4594)

private theorem l1233 (k : Nat) : ((v k 1296 4595) ≠ 0) → ((v k 1296 4595) ≠ 1) → ((v k 1296 4595) ≠ 2) → ((v k 1296 4595) ≠ 3) → False := allVals (v k 1296 4595)

private theorem l1234 (k : Nat) : ((v k 1296 4595) = 0) → ((v k 1296 4595) = 1) → False := distinct01 (v k 1296 4595)

private theorem l1240 (k : Nat) : ((v k 1296 4596) ≠ 0) → ((v k 1296 4596) ≠ 1) → ((v k 1296 4596) ≠ 2) → ((v k 1296 4596) ≠ 3) → False := allVals (v k 1296 4596)

private theorem l1249 (k : Nat) : ((v k 24 83) = 1) → ((v k 24 82) ≠ 0) → False := money10 (v k 24 82) (eqAt k 4 82)

private theorem l1251 (k : Nat) : ((v k 24 83) = 2) → ((v k 24 82) ≠ 0) → False := money20 (v k 24 82) (eqAt k 4 82)

private theorem l1254 (k : Nat) : ((v k 24 83) = 3) → ((v k 24 82) ≠ 0) → False := money30 (v k 24 82) (eqAt k 4 82)

private theorem l1257 (k : Nat) : ((v k 24 84) = 0) → ((v k 24 83) = 0) → False := m23x00 (v k 24 83) (v k 12 42) (v k 8 28) (eqAt k 4 83)

private theorem l1277 (k : Nat) : ((v k 24 85) = 1) → ((v k 24 84) ≠ 0) → False := money10 (v k 24 84) (eqAt k 4 84)

private theorem l1279 (k : Nat) : ((v k 24 85) = 2) → ((v k 24 84) ≠ 0) → False := money20 (v k 24 84) (eqAt k 4 84)

private theorem l1280 (k : Nat) : ((v k 24 85) = 2) → ((v k 24 84) ≠ 1) → False := money21 (v k 24 84) (eqAt k 4 84)

private theorem l1282 (k : Nat) : ((v k 24 85) = 3) → ((v k 24 84) ≠ 0) → False := money30 (v k 24 84) (eqAt k 4 84)

private theorem l1283 (k : Nat) : ((v k 24 85) = 3) → ((v k 24 84) ≠ 1) → False := money31 (v k 24 84) (eqAt k 4 84)

private theorem l1285 (k : Nat) : ((v k 36 125) = 0) → ((v k 36 124) = 0) → False := monex00 (v k 36 124) (eqAt k 6 124)

private theorem l1287 (k : Nat) : ((v k 36 125) = 1) → ((v k 36 124) ≠ 0) → False := money10 (v k 36 124) (eqAt k 6 124)

private theorem l1289 (k : Nat) : ((v k 36 125) = 2) → ((v k 36 124) ≠ 0) → False := money20 (v k 36 124) (eqAt k 6 124)

private theorem l1290 (k : Nat) : ((v k 36 125) = 2) → ((v k 36 124) ≠ 1) → False := money21 (v k 36 124) (eqAt k 6 124)

private theorem l1292 (k : Nat) : ((v k 36 125) = 3) → ((v k 36 124) ≠ 0) → False := money30 (v k 36 124) (eqAt k 6 124)

private theorem l1293 (k : Nat) : ((v k 36 125) = 3) → ((v k 36 124) ≠ 1) → False := money31 (v k 36 124) (eqAt k 6 124)

private theorem l1297 (k : Nat) : ((v k 36 127) = 1) → ((v k 36 126) ≠ 0) → False := money10 (v k 36 126) (eqAt k 6 126)

private theorem l1299 (k : Nat) : ((v k 36 127) = 2) → ((v k 36 126) ≠ 0) → False := money20 (v k 36 126) (eqAt k 6 126)

private theorem l1300 (k : Nat) : ((v k 36 127) = 2) → ((v k 36 126) ≠ 1) → False := money21 (v k 36 126) (eqAt k 6 126)

private theorem l1302 (k : Nat) : ((v k 36 127) = 3) → ((v k 36 126) ≠ 0) → False := money30 (v k 36 126) (eqAt k 6 126)

private theorem l1303 (k : Nat) : ((v k 36 127) = 3) → ((v k 36 126) ≠ 1) → False := money31 (v k 36 126) (eqAt k 6 126)

private theorem l1306 (k : Nat) : ((v k 48 168) = 0) → ((v k 24 84) = 0) → False := m23x01 (v k 48 167) (v k 24 84) (v k 16 56) (eqAt k 8 167)

private theorem l1325 (k : Nat) : ((v k 48 169) = 1) → ((v k 48 168) ≠ 0) → False := money10 (v k 48 168) (eqAt k 8 168)

private theorem l1327 (k : Nat) : ((v k 48 169) = 2) → ((v k 48 168) ≠ 0) → False := money20 (v k 48 168) (eqAt k 8 168)

private theorem l1328 (k : Nat) : ((v k 48 169) = 2) → ((v k 48 168) ≠ 1) → False := money21 (v k 48 168) (eqAt k 8 168)

private theorem l1330 (k : Nat) : ((v k 48 169) = 3) → ((v k 48 168) ≠ 0) → False := money30 (v k 48 168) (eqAt k 8 168)

private theorem l1331 (k : Nat) : ((v k 48 169) = 3) → ((v k 48 168) ≠ 1) → False := money31 (v k 48 168) (eqAt k 8 168)

private theorem l1333 (k : Nat) : ((v k 48 170) = 0) → ((v k 48 169) = 0) → False := m2x00 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l1334 (k : Nat) : ((v k 48 170) = 0) → ((v k 24 85) = 0) → False := m2x01 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l1335 (k : Nat) : ((v k 48 170) = 1) → ((v k 48 169) = 1) → False := m2x10 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l1336 (k : Nat) : ((v k 48 170) = 1) → ((v k 24 85) = 1) → False := m2x11 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l1340 (k : Nat) : ((v k 48 170) = 2) → ((v k 48 169) ≠ 0) → ((v k 24 85) ≠ 0) → False := m2y20 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l1346 (k : Nat) : ((v k 48 170) = 3) → ((v k 48 169) ≠ 2) → ((v k 24 85) ≠ 2) → False := m2y32 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l1349 (k : Nat) : ((v k 54 187) = 1) → ((v k 54 186) ≠ 0) → False := money10 (v k 54 186) (eqAt k 9 186)

private theorem l1351 (k : Nat) : ((v k 54 187) = 2) → ((v k 54 186) ≠ 0) → False := money20 (v k 54 186) (eqAt k 9 186)

private theorem l1354 (k : Nat) : ((v k 54 187) = 3) → ((v k 54 186) ≠ 0) → False := money30 (v k 54 186) (eqAt k 9 186)

private theorem l1359 (k : Nat) : ((v k 54 191) = 1) → ((v k 54 190) ≠ 0) → False := money10 (v k 54 190) (eqAt k 9 190)

private theorem l1361 (k : Nat) : ((v k 54 191) = 2) → ((v k 54 190) ≠ 0) → False := money20 (v k 54 190) (eqAt k 9 190)

private theorem l1364 (k : Nat) : ((v k 54 191) = 3) → ((v k 54 190) ≠ 0) → False := money30 (v k 54 190) (eqAt k 9 190)

private theorem l1369 (k : Nat) : ((v k 72 246) = 0) → ((v k 24 82) = 0) → False := m23x02 (v k 72 245) (v k 36 123) (v k 24 82) (eqAt k 12 245)

private theorem l1387 (k : Nat) : ((v k 72 247) = 1) → ((v k 72 246) ≠ 0) → False := money10 (v k 72 246) (eqAt k 12 246)

private theorem l1389 (k : Nat) : ((v k 72 247) = 2) → ((v k 72 246) ≠ 0) → False := money20 (v k 72 246) (eqAt k 12 246)

private theorem l1392 (k : Nat) : ((v k 72 247) = 3) → ((v k 72 246) ≠ 0) → False := money30 (v k 72 246) (eqAt k 12 246)

private theorem l1395 (k : Nat) : ((v k 72 248) = 0) → ((v k 72 247) = 0) → False := m2x00 (v k 72 247) (v k 36 124) (eqAt k 12 247)

private theorem l1396 (k : Nat) : ((v k 72 248) = 0) → ((v k 36 124) = 0) → False := m2x01 (v k 72 247) (v k 36 124) (eqAt k 12 247)

private theorem l1413 (k : Nat) : ((v k 72 249) = 1) → ((v k 72 248) ≠ 0) → ((v k 24 83) ≠ 0) → False := m3y10 (v k 72 248) (v k 24 83) (eqAt k 12 248)

private theorem l1416 (k : Nat) : ((v k 72 249) = 2) → ((v k 72 248) ≠ 0) → ((v k 24 83) ≠ 0) → False := m3y20 (v k 72 248) (v k 24 83) (eqAt k 12 248)

private theorem l1420 (k : Nat) : ((v k 72 249) = 3) → ((v k 72 248) ≠ 0) → ((v k 24 83) ≠ 0) → False := m3y30 (v k 72 248) (v k 24 83) (eqAt k 12 248)

private theorem l1423 (k : Nat) : ((v k 72 250) = 0) → ((v k 72 249) = 0) → False := m2x00 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1424 (k : Nat) : ((v k 72 250) = 0) → ((v k 36 125) = 0) → False := m2x01 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1431 (k : Nat) : ((v k 72 250) = 2) → ((v k 72 249) ≠ 1) → ((v k 36 125) ≠ 1) → False := m2y21 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1435 (k : Nat) : ((v k 72 250) = 3) → ((v k 72 249) ≠ 1) → ((v k 36 125) ≠ 1) → False := m2y31 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1439 (k : Nat) : ((v k 72 251) = 1) → ((v k 72 250) ≠ 0) → False := money10 (v k 72 250) (eqAt k 12 250)

private theorem l1441 (k : Nat) : ((v k 72 251) = 2) → ((v k 72 250) ≠ 0) → False := money20 (v k 72 250) (eqAt k 12 250)

private theorem l1442 (k : Nat) : ((v k 72 251) = 2) → ((v k 72 250) ≠ 1) → False := money21 (v k 72 250) (eqAt k 12 250)

private theorem l1444 (k : Nat) : ((v k 72 251) = 3) → ((v k 72 250) ≠ 0) → False := money30 (v k 72 250) (eqAt k 12 250)

private theorem l1445 (k : Nat) : ((v k 72 251) = 3) → ((v k 72 250) ≠ 1) → False := money31 (v k 72 250) (eqAt k 12 250)

private theorem l1447 (k : Nat) : ((v k 72 252) = 0) → ((v k 72 251) = 0) → False := m23x00 (v k 72 251) (v k 36 126) (v k 24 84) (eqAt k 12 251)

private theorem l1449 (k : Nat) : ((v k 72 252) = 0) → ((v k 24 84) = 0) → False := m23x02 (v k 72 251) (v k 36 126) (v k 24 84) (eqAt k 12 251)

private theorem l1467 (k : Nat) : ((v k 72 253) = 1) → ((v k 72 252) ≠ 0) → False := money10 (v k 72 252) (eqAt k 12 252)

private theorem l1469 (k : Nat) : ((v k 72 253) = 2) → ((v k 72 252) ≠ 0) → False := money20 (v k 72 252) (eqAt k 12 252)

private theorem l1472 (k : Nat) : ((v k 72 253) = 3) → ((v k 72 252) ≠ 0) → False := money30 (v k 72 252) (eqAt k 12 252)

private theorem l1475 (k : Nat) : ((v k 72 254) = 0) → ((v k 72 253) = 0) → False := m2x00 (v k 72 253) (v k 36 127) (eqAt k 12 253)

private theorem l1478 (k : Nat) : ((v k 72 254) = 1) → ((v k 36 127) = 1) → False := m2x11 (v k 72 253) (v k 36 127) (eqAt k 12 253)

private theorem l1487 (k : Nat) : ((v k 72 254) = 3) → ((v k 72 253) ≠ 1) → ((v k 36 127) ≠ 1) → False := m2y31 (v k 72 253) (v k 36 127) (eqAt k 12 253)

private theorem l1488 (k : Nat) : ((v k 72 254) = 3) → ((v k 72 253) ≠ 2) → ((v k 36 127) ≠ 2) → False := m2y32 (v k 72 253) (v k 36 127) (eqAt k 12 253)

private theorem l1489 (k : Nat) : ((v k 72 255) = 0) → ((v k 72 254) = 0) → False := m3x00 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l1490 (k : Nat) : ((v k 72 255) = 0) → ((v k 24 85) = 0) → False := m3x01 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l1496 (k : Nat) : ((v k 72 255) = 2) → ((v k 72 254) ≠ 0) → ((v k 24 85) ≠ 0) → False := m3y20 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l1497 (k : Nat) : ((v k 72 255) = 2) → ((v k 72 254) ≠ 1) → ((v k 24 85) ≠ 1) → False := m3y21 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l1500 (k : Nat) : ((v k 72 255) = 3) → ((v k 72 254) ≠ 0) → ((v k 24 85) ≠ 0) → False := m3y30 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l1501 (k : Nat) : ((v k 72 255) = 3) → ((v k 72 254) ≠ 1) → ((v k 24 85) ≠ 1) → False := m3y31 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l1502 (k : Nat) : ((v k 72 255) = 3) → ((v k 72 254) ≠ 2) → ((v k 24 85) ≠ 2) → False := m3y32 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l1504 (k : Nat) : ((v k 108 372) = 0) → ((v k 54 186) = 0) → False := m23x01 (v k 108 371) (v k 54 186) (v k 36 124) (eqAt k 18 371)

private theorem l1505 (k : Nat) : ((v k 108 372) = 0) → ((v k 36 124) = 0) → False := m23x02 (v k 108 371) (v k 54 186) (v k 36 124) (eqAt k 18 371)

private theorem l1523 (k : Nat) : ((v k 108 373) = 1) → ((v k 108 372) ≠ 0) → False := money10 (v k 108 372) (eqAt k 18 372)

private theorem l1525 (k : Nat) : ((v k 108 373) = 2) → ((v k 108 372) ≠ 0) → False := money20 (v k 108 372) (eqAt k 18 372)

private theorem l1528 (k : Nat) : ((v k 108 373) = 3) → ((v k 108 372) ≠ 0) → False := money30 (v k 108 372) (eqAt k 18 372)

private theorem l1531 (k : Nat) : ((v k 108 374) = 0) → ((v k 108 373) = 0) → False := m2x00 (v k 108 373) (v k 54 187) (eqAt k 18 373)

private theorem l1532 (k : Nat) : ((v k 108 374) = 0) → ((v k 54 187) = 0) → False := m2x01 (v k 108 373) (v k 54 187) (eqAt k 18 373)

private theorem l1548 (k : Nat) : ((v k 108 375) = 1) → ((v k 36 125) = 1) → False := m3x11 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1552 (k : Nat) : ((v k 108 375) = 2) → ((v k 108 374) ≠ 0) → ((v k 36 125) ≠ 0) → False := m3y20 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1556 (k : Nat) : ((v k 108 375) = 3) → ((v k 108 374) ≠ 0) → ((v k 36 125) ≠ 0) → False := m3y30 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1559 (k : Nat) : ((v k 108 376) = 0) → ((v k 108 375) = 0) → False := m2x00 (v k 108 375) (v k 54 188) (eqAt k 18 375)

private theorem l1575 (k : Nat) : ((v k 108 377) = 1) → ((v k 108 376) ≠ 0) → False := money10 (v k 108 376) (eqAt k 18 376)

private theorem l1577 (k : Nat) : ((v k 108 377) = 2) → ((v k 108 376) ≠ 0) → False := money20 (v k 108 376) (eqAt k 18 376)

private theorem l1580 (k : Nat) : ((v k 108 377) = 3) → ((v k 108 376) ≠ 0) → False := money30 (v k 108 376) (eqAt k 18 376)

private theorem l1583 (k : Nat) : ((v k 108 378) = 0) → ((v k 108 377) = 0) → False := m23x00 (v k 108 377) (v k 54 189) (v k 36 126) (eqAt k 18 377)

private theorem l1585 (k : Nat) : ((v k 108 378) = 0) → ((v k 36 126) = 0) → False := m23x02 (v k 108 377) (v k 54 189) (v k 36 126) (eqAt k 18 377)

private theorem l1603 (k : Nat) : ((v k 108 379) = 1) → ((v k 108 378) ≠ 0) → False := money10 (v k 108 378) (eqAt k 18 378)

private theorem l1605 (k : Nat) : ((v k 108 379) = 2) → ((v k 108 378) ≠ 0) → False := money20 (v k 108 378) (eqAt k 18 378)

private theorem l1608 (k : Nat) : ((v k 108 379) = 3) → ((v k 108 378) ≠ 0) → False := money30 (v k 108 378) (eqAt k 18 378)

private theorem l1611 (k : Nat) : ((v k 108 380) = 0) → ((v k 108 379) = 0) → False := m2x00 (v k 108 379) (v k 54 190) (eqAt k 18 379)

private theorem l1612 (k : Nat) : ((v k 108 380) = 0) → ((v k 54 190) = 0) → False := m2x01 (v k 108 379) (v k 54 190) (eqAt k 18 379)

private theorem l1625 (k : Nat) : ((v k 108 381) = 0) → ((v k 108 380) = 0) → False := m3x00 (v k 108 380) (v k 36 127) (eqAt k 18 380)

private theorem l1626 (k : Nat) : ((v k 108 381) = 0) → ((v k 36 127) = 0) → False := m3x01 (v k 108 380) (v k 36 127) (eqAt k 18 380)

private theorem l1633 (k : Nat) : ((v k 108 381) = 2) → ((v k 108 380) ≠ 1) → ((v k 36 127) ≠ 1) → False := m3y21 (v k 108 380) (v k 36 127) (eqAt k 18 380)

private theorem l1637 (k : Nat) : ((v k 108 381) = 3) → ((v k 108 380) ≠ 1) → ((v k 36 127) ≠ 1) → False := m3y31 (v k 108 380) (v k 36 127) (eqAt k 18 380)

private theorem l1639 (k : Nat) : ((v k 108 382) = 0) → ((v k 108 381) = 0) → False := m2x00 (v k 108 381) (v k 54 191) (eqAt k 18 381)

private theorem l1640 (k : Nat) : ((v k 108 382) = 0) → ((v k 54 191) = 0) → False := m2x01 (v k 108 381) (v k 54 191) (eqAt k 18 381)

private theorem l1641 (k : Nat) : ((v k 108 382) = 1) → ((v k 108 381) = 1) → False := m2x10 (v k 108 381) (v k 54 191) (eqAt k 18 381)

private theorem l1652 (k : Nat) : ((v k 108 382) = 3) → ((v k 108 381) ≠ 2) → ((v k 54 191) ≠ 2) → False := m2y32 (v k 108 381) (v k 54 191) (eqAt k 18 381)

private theorem l1655 (k : Nat) : ((v k 108 383) = 1) → ((v k 108 382) ≠ 0) → False := money10 (v k 108 382) (eqAt k 18 382)

private theorem l1657 (k : Nat) : ((v k 108 383) = 2) → ((v k 108 382) ≠ 0) → False := money20 (v k 108 382) (eqAt k 18 382)

private theorem l1658 (k : Nat) : ((v k 108 383) = 2) → ((v k 108 382) ≠ 1) → False := money21 (v k 108 382) (eqAt k 18 382)

private theorem l1660 (k : Nat) : ((v k 108 383) = 3) → ((v k 108 382) ≠ 0) → False := money30 (v k 108 382) (eqAt k 18 382)

private theorem l1664 (k : Nat) : ((v k 144 507) = 0) → ((v k 48 169) = 0) → False := m3x01 (v k 144 506) (v k 48 169) (eqAt k 24 506)

private theorem l1677 (k : Nat) : ((v k 144 508) = 0) → ((v k 144 507) = 0) → False := m2x00 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l1681 (k : Nat) : ((v k 144 508) = 1) → ((v k 144 507) ≠ 0) → ((v k 72 254) ≠ 0) → False := m2y10 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l1683 (k : Nat) : ((v k 144 508) = 2) → ((v k 72 254) = 2) → False := m2x21 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l1684 (k : Nat) : ((v k 144 508) = 2) → ((v k 144 507) ≠ 0) → ((v k 72 254) ≠ 0) → False := m2y20 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l1688 (k : Nat) : ((v k 144 508) = 3) → ((v k 144 507) ≠ 0) → ((v k 72 254) ≠ 0) → False := m2y30 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l1691 (k : Nat) : ((v k 144 509) = 0) → ((v k 144 508) = 0) → False := monex00 (v k 144 508) (eqAt k 24 508)

private theorem l1693 (k : Nat) : ((v k 144 509) = 1) → ((v k 144 508) ≠ 0) → False := money10 (v k 144 508) (eqAt k 24 508)

private theorem l1695 (k : Nat) : ((v k 144 509) = 2) → ((v k 144 508) ≠ 0) → False := money20 (v k 144 508) (eqAt k 24 508)

private theorem l1696 (k : Nat) : ((v k 144 509) = 2) → ((v k 144 508) ≠ 1) → False := money21 (v k 144 508) (eqAt k 24 508)

private theorem l1699 (k : Nat) : ((v k 144 509) = 3) → ((v k 144 508) ≠ 1) → False := money31 (v k 144 508) (eqAt k 24 508)

private theorem l1700 (k : Nat) : ((v k 144 509) = 3) → ((v k 144 508) ≠ 2) → False := money32 (v k 144 508) (eqAt k 24 508)

private theorem l1702 (k : Nat) : ((v k 144 510) = 0) → ((v k 72 255) = 0) → False := m23x01 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l1704 (k : Nat) : ((v k 144 510) = 1) → ((v k 144 509) = 1) → False := m23x10 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l1709 (k : Nat) : ((v k 144 510) = 2) → ((v k 72 255) = 2) → False := m23x21 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l1710 (k : Nat) : ((v k 144 510) = 2) → ((v k 48 170) = 2) → False := m23x22 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l1721 (k : Nat) : ((v k 162 565) = 1) → ((v k 162 564) ≠ 0) → False := money10 (v k 162 564) (eqAt k 27 564)

private theorem l1723 (k : Nat) : ((v k 162 565) = 2) → ((v k 162 564) ≠ 0) → False := money20 (v k 162 564) (eqAt k 27 564)

private theorem l1726 (k : Nat) : ((v k 162 565) = 3) → ((v k 162 564) ≠ 0) → False := money30 (v k 162 564) (eqAt k 27 564)

private theorem l1730 (k : Nat) : ((v k 216 747) = 0) → ((v k 72 249) = 0) → False := m3x01 (v k 216 746) (v k 72 249) (eqAt k 36 746)

private theorem l1747 (k : Nat) : ((v k 216 748) = 1) → ((v k 216 747) ≠ 0) → ((v k 108 374) ≠ 0) → False := m2y10 (v k 216 747) (v k 108 374) (eqAt k 36 747)

private theorem l1750 (k : Nat) : ((v k 216 748) = 2) → ((v k 216 747) ≠ 0) → ((v k 108 374) ≠ 0) → False := m2y20 (v k 216 747) (v k 108 374) (eqAt k 36 747)

private theorem l1754 (k : Nat) : ((v k 216 748) = 3) → ((v k 216 747) ≠ 0) → ((v k 108 374) ≠ 0) → False := m2y30 (v k 216 747) (v k 108 374) (eqAt k 36 747)

private theorem l1757 (k : Nat) : ((v k 216 749) = 0) → ((v k 216 748) = 0) → False := monex00 (v k 216 748) (eqAt k 36 748)

private theorem l1769 (k : Nat) : ((v k 216 750) = 0) → ((v k 72 250) = 0) → False := m23x02 (v k 216 749) (v k 108 375) (v k 72 250) (eqAt k 36 749)

private theorem l1772 (k : Nat) : ((v k 216 750) = 1) → ((v k 72 250) = 1) → False := m23x12 (v k 216 749) (v k 108 375) (v k 72 250) (eqAt k 36 749)

private theorem l1777 (k : Nat) : ((v k 216 750) = 2) → ((v k 216 749) ≠ 0) → ((v k 108 375) ≠ 0) → ((v k 72 250) ≠ 0) → False := m23y20 (v k 216 749) (v k 108 375) (v k 72 250) (eqAt k 36 749)

private theorem l1782 (k : Nat) : ((v k 216 750) = 3) → ((v k 216 749) ≠ 0) → ((v k 108 375) ≠ 0) → ((v k 72 250) ≠ 0) → False := m23y30 (v k 216 749) (v k 108 375) (v k 72 250) (eqAt k 36 749)

private theorem l1785 (k : Nat) : ((v k 216 751) = 0) → ((v k 216 750) = 0) → False := monex00 (v k 216 750) (eqAt k 36 750)

private theorem l1787 (k : Nat) : ((v k 216 751) = 1) → ((v k 216 750) ≠ 0) → False := money10 (v k 216 750) (eqAt k 36 750)

private theorem l1789 (k : Nat) : ((v k 216 751) = 2) → ((v k 216 750) ≠ 0) → False := money20 (v k 216 750) (eqAt k 36 750)

private theorem l1790 (k : Nat) : ((v k 216 751) = 2) → ((v k 216 750) ≠ 1) → False := money21 (v k 216 750) (eqAt k 36 750)

private theorem l1792 (k : Nat) : ((v k 216 751) = 3) → ((v k 216 750) ≠ 0) → False := money30 (v k 216 750) (eqAt k 36 750)

private theorem l1793 (k : Nat) : ((v k 216 751) = 3) → ((v k 216 750) ≠ 1) → False := money31 (v k 216 750) (eqAt k 36 750)

private theorem l1795 (k : Nat) : ((v k 216 752) = 0) → ((v k 216 751) = 0) → False := m2x00 (v k 216 751) (v k 108 376) (eqAt k 36 751)

private theorem l1812 (k : Nat) : ((v k 216 753) = 1) → ((v k 72 251) = 1) → False := m3x11 (v k 216 752) (v k 72 251) (eqAt k 36 752)

private theorem l1816 (k : Nat) : ((v k 216 753) = 2) → ((v k 216 752) ≠ 0) → ((v k 72 251) ≠ 0) → False := m3y20 (v k 216 752) (v k 72 251) (eqAt k 36 752)

private theorem l1820 (k : Nat) : ((v k 216 753) = 3) → ((v k 216 752) ≠ 0) → ((v k 72 251) ≠ 0) → False := m3y30 (v k 216 752) (v k 72 251) (eqAt k 36 752)

private theorem l1824 (k : Nat) : ((v k 216 754) = 0) → ((v k 108 377) = 0) → False := m2x01 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1831 (k : Nat) : ((v k 216 754) = 2) → ((v k 216 753) ≠ 1) → ((v k 108 377) ≠ 1) → False := m2y21 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1835 (k : Nat) : ((v k 216 754) = 3) → ((v k 216 753) ≠ 1) → ((v k 108 377) ≠ 1) → False := m2y31 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1838 (k : Nat) : ((v k 216 759) = 0) → ((v k 72 253) = 0) → False := m3x01 (v k 216 758) (v k 72 253) (eqAt k 36 758)

private theorem l1855 (k : Nat) : ((v k 216 760) = 1) → ((v k 216 759) ≠ 0) → ((v k 108 380) ≠ 0) → False := m2y10 (v k 216 759) (v k 108 380) (eqAt k 36 759)

private theorem l1858 (k : Nat) : ((v k 216 760) = 2) → ((v k 216 759) ≠ 0) → ((v k 108 380) ≠ 0) → False := m2y20 (v k 216 759) (v k 108 380) (eqAt k 36 759)

private theorem l1862 (k : Nat) : ((v k 216 760) = 3) → ((v k 216 759) ≠ 0) → ((v k 108 380) ≠ 0) → False := m2y30 (v k 216 759) (v k 108 380) (eqAt k 36 759)

private theorem l1865 (k : Nat) : ((v k 216 761) = 0) → ((v k 216 760) = 0) → False := monex00 (v k 216 760) (eqAt k 36 760)

private theorem l1870 (k : Nat) : ((v k 216 761) = 2) → ((v k 216 760) ≠ 1) → False := money21 (v k 216 760) (eqAt k 36 760)

private theorem l1873 (k : Nat) : ((v k 216 761) = 3) → ((v k 216 760) ≠ 1) → False := money31 (v k 216 760) (eqAt k 36 760)

private theorem l1878 (k : Nat) : ((v k 216 762) = 1) → ((v k 216 761) = 1) → False := m23x10 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l1880 (k : Nat) : ((v k 216 762) = 1) → ((v k 72 254) = 1) → False := m23x12 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l1885 (k : Nat) : ((v k 216 762) = 2) → ((v k 216 761) ≠ 0) → ((v k 108 381) ≠ 0) → ((v k 72 254) ≠ 0) → False := m23y20 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l1890 (k : Nat) : ((v k 216 762) = 3) → ((v k 216 761) ≠ 0) → ((v k 108 381) ≠ 0) → ((v k 72 254) ≠ 0) → False := m23y30 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l1893 (k : Nat) : ((v k 216 763) = 0) → ((v k 216 762) = 0) → False := monex00 (v k 216 762) (eqAt k 36 762)

private theorem l1895 (k : Nat) : ((v k 216 763) = 1) → ((v k 216 762) ≠ 0) → False := money10 (v k 216 762) (eqAt k 36 762)

private theorem l1897 (k : Nat) : ((v k 216 763) = 2) → ((v k 216 762) ≠ 0) → False := money20 (v k 216 762) (eqAt k 36 762)

private theorem l1898 (k : Nat) : ((v k 216 763) = 2) → ((v k 216 762) ≠ 1) → False := money21 (v k 216 762) (eqAt k 36 762)

private theorem l1900 (k : Nat) : ((v k 216 763) = 3) → ((v k 216 762) ≠ 0) → False := money30 (v k 216 762) (eqAt k 36 762)

private theorem l1901 (k : Nat) : ((v k 216 763) = 3) → ((v k 216 762) ≠ 1) → False := money31 (v k 216 762) (eqAt k 36 762)

private theorem l1902 (k : Nat) : ((v k 216 763) = 3) → ((v k 216 762) ≠ 2) → False := money32 (v k 216 762) (eqAt k 36 762)

private theorem l1903 (k : Nat) : ((v k 216 764) = 0) → ((v k 216 763) = 0) → False := m2x00 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l1918 (k : Nat) : ((v k 216 765) = 0) → ((v k 72 255) = 0) → False := m3x01 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1920 (k : Nat) : ((v k 216 765) = 1) → ((v k 72 255) = 1) → False := m3x11 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1921 (k : Nat) : ((v k 216 765) = 1) → ((v k 216 764) ≠ 0) → ((v k 72 255) ≠ 0) → False := m3y10 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1924 (k : Nat) : ((v k 216 765) = 2) → ((v k 216 764) ≠ 0) → ((v k 72 255) ≠ 0) → False := m3y20 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1925 (k : Nat) : ((v k 216 765) = 2) → ((v k 216 764) ≠ 1) → ((v k 72 255) ≠ 1) → False := m3y21 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1928 (k : Nat) : ((v k 216 765) = 3) → ((v k 216 764) ≠ 0) → ((v k 72 255) ≠ 0) → False := m3y30 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1929 (k : Nat) : ((v k 216 765) = 3) → ((v k 216 764) ≠ 1) → ((v k 72 255) ≠ 1) → False := m3y31 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1930 (k : Nat) : ((v k 216 765) = 3) → ((v k 216 764) ≠ 2) → ((v k 72 255) ≠ 2) → False := m3y32 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l1931 (k : Nat) : ((v k 216 766) = 0) → ((v k 216 765) = 0) → False := m2x00 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l1932 (k : Nat) : ((v k 216 766) = 0) → ((v k 108 383) = 0) → False := m2x01 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l1933 (k : Nat) : ((v k 216 766) = 1) → ((v k 216 765) = 1) → False := m2x10 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l1936 (k : Nat) : ((v k 216 766) = 2) → ((v k 216 765) = 2) → False := m2x20 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l1939 (k : Nat) : ((v k 216 766) = 2) → ((v k 216 765) ≠ 1) → ((v k 108 383) ≠ 1) → False := m2y21 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l1943 (k : Nat) : ((v k 216 766) = 3) → ((v k 216 765) ≠ 1) → ((v k 108 383) ≠ 1) → False := m2y31 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l1944 (k : Nat) : ((v k 216 766) = 3) → ((v k 216 765) ≠ 2) → ((v k 108 383) ≠ 2) → False := m2y32 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l1946 (k : Nat) : ((v k 324 1128) = 0) → ((v k 162 564) = 0) → False := m23x01 (v k 324 1127) (v k 162 564) (v k 108 376) (eqAt k 54 1127)

private theorem l1965 (k : Nat) : ((v k 324 1129) = 1) → ((v k 324 1128) ≠ 0) → False := money10 (v k 324 1128) (eqAt k 54 1128)

private theorem l1967 (k : Nat) : ((v k 324 1129) = 2) → ((v k 324 1128) ≠ 0) → False := money20 (v k 324 1128) (eqAt k 54 1128)

private theorem l1970 (k : Nat) : ((v k 324 1129) = 3) → ((v k 324 1128) ≠ 0) → False := money30 (v k 324 1128) (eqAt k 54 1128)

private theorem l1973 (k : Nat) : ((v k 324 1130) = 0) → ((v k 324 1129) = 0) → False := m2x00 (v k 324 1129) (v k 162 565) (eqAt k 54 1129)

private theorem l1974 (k : Nat) : ((v k 324 1130) = 0) → ((v k 162 565) = 0) → False := m2x01 (v k 324 1129) (v k 162 565) (eqAt k 54 1129)

private theorem l1988 (k : Nat) : ((v k 324 1131) = 0) → ((v k 108 377) = 0) → False := m3x01 (v k 324 1130) (v k 108 377) (eqAt k 54 1130)

private theorem l2003 (k : Nat) : ((v k 324 1140) = 0) → ((v k 108 380) = 0) → False := m23x02 (v k 324 1139) (v k 162 570) (v k 108 380) (eqAt k 54 1139)

private theorem l2021 (k : Nat) : ((v k 324 1141) = 1) → ((v k 324 1140) ≠ 0) → False := money10 (v k 324 1140) (eqAt k 54 1140)

private theorem l2023 (k : Nat) : ((v k 324 1141) = 2) → ((v k 324 1140) ≠ 0) → False := money20 (v k 324 1140) (eqAt k 54 1140)

private theorem l2026 (k : Nat) : ((v k 324 1141) = 3) → ((v k 324 1140) ≠ 0) → False := money30 (v k 324 1140) (eqAt k 54 1140)

private theorem l2029 (k : Nat) : ((v k 324 1142) = 0) → ((v k 324 1141) = 0) → False := m2x00 (v k 324 1141) (v k 162 571) (eqAt k 54 1141)

private theorem l2047 (k : Nat) : ((v k 324 1143) = 1) → ((v k 324 1142) ≠ 0) → ((v k 108 381) ≠ 0) → False := m3y10 (v k 324 1142) (v k 108 381) (eqAt k 54 1142)

private theorem l2050 (k : Nat) : ((v k 324 1143) = 2) → ((v k 324 1142) ≠ 0) → ((v k 108 381) ≠ 0) → False := m3y20 (v k 324 1142) (v k 108 381) (eqAt k 54 1142)

private theorem l2054 (k : Nat) : ((v k 324 1143) = 3) → ((v k 324 1142) ≠ 0) → ((v k 108 381) ≠ 0) → False := m3y30 (v k 324 1142) (v k 108 381) (eqAt k 54 1142)

private theorem l2057 (k : Nat) : ((v k 324 1144) = 0) → ((v k 324 1143) = 0) → False := m2x00 (v k 324 1143) (v k 162 572) (eqAt k 54 1143)

private theorem l2073 (k : Nat) : ((v k 324 1145) = 1) → ((v k 324 1144) ≠ 0) → False := money10 (v k 324 1144) (eqAt k 54 1144)

private theorem l2075 (k : Nat) : ((v k 324 1145) = 2) → ((v k 324 1144) ≠ 0) → False := money20 (v k 324 1144) (eqAt k 54 1144)

private theorem l2078 (k : Nat) : ((v k 324 1145) = 3) → ((v k 324 1144) ≠ 0) → False := money30 (v k 324 1144) (eqAt k 54 1144)

private theorem l2081 (k : Nat) : ((v k 324 1146) = 0) → ((v k 324 1145) = 0) → False := m23x00 (v k 324 1145) (v k 162 573) (v k 108 382) (eqAt k 54 1145)

private theorem l2083 (k : Nat) : ((v k 324 1146) = 0) → ((v k 108 382) = 0) → False := m23x02 (v k 324 1145) (v k 162 573) (v k 108 382) (eqAt k 54 1145)

private theorem l2090 (k : Nat) : ((v k 324 1146) = 2) → ((v k 108 382) = 2) → False := m23x22 (v k 324 1145) (v k 162 573) (v k 108 382) (eqAt k 54 1145)

private theorem l2101 (k : Nat) : ((v k 324 1147) = 1) → ((v k 324 1146) ≠ 0) → False := money10 (v k 324 1146) (eqAt k 54 1146)

private theorem l2103 (k : Nat) : ((v k 324 1147) = 2) → ((v k 324 1146) ≠ 0) → False := money20 (v k 324 1146) (eqAt k 54 1146)

private theorem l2104 (k : Nat) : ((v k 324 1147) = 2) → ((v k 324 1146) ≠ 1) → False := money21 (v k 324 1146) (eqAt k 54 1146)

private theorem l2106 (k : Nat) : ((v k 324 1147) = 3) → ((v k 324 1146) ≠ 0) → False := money30 (v k 324 1146) (eqAt k 54 1146)

private theorem l2107 (k : Nat) : ((v k 324 1147) = 3) → ((v k 324 1146) ≠ 1) → False := money31 (v k 324 1146) (eqAt k 54 1146)

private theorem l2108 (k : Nat) : ((v k 324 1147) = 3) → ((v k 324 1146) ≠ 2) → False := money32 (v k 324 1146) (eqAt k 54 1146)

private theorem l2109 (k : Nat) : ((v k 324 1148) = 0) → ((v k 324 1147) = 0) → False := m2x00 (v k 324 1147) (v k 162 574) (eqAt k 54 1147)

private theorem l2124 (k : Nat) : ((v k 324 1149) = 0) → ((v k 108 383) = 0) → False := m3x01 (v k 324 1148) (v k 108 383) (eqAt k 54 1148)

private theorem l2125 (k : Nat) : ((v k 324 1149) = 1) → ((v k 324 1148) = 1) → False := m3x10 (v k 324 1148) (v k 108 383) (eqAt k 54 1148)

private theorem l2126 (k : Nat) : ((v k 324 1149) = 1) → ((v k 108 383) = 1) → False := m3x11 (v k 324 1148) (v k 108 383) (eqAt k 54 1148)

private theorem l2130 (k : Nat) : ((v k 324 1149) = 2) → ((v k 324 1148) ≠ 0) → ((v k 108 383) ≠ 0) → False := m3y20 (v k 324 1148) (v k 108 383) (eqAt k 54 1148)

private theorem l2134 (k : Nat) : ((v k 324 1149) = 3) → ((v k 324 1148) ≠ 0) → ((v k 108 383) ≠ 0) → False := m3y30 (v k 324 1148) (v k 108 383) (eqAt k 54 1148)

private theorem l2138 (k : Nat) : ((v k 432 1500) = 0) → ((v k 216 750) = 0) → False := m23x01 (v k 432 1499) (v k 216 750) (v k 144 500) (eqAt k 72 1499)

private theorem l2157 (k : Nat) : ((v k 432 1501) = 1) → ((v k 432 1500) ≠ 0) → False := money10 (v k 432 1500) (eqAt k 72 1500)

private theorem l2159 (k : Nat) : ((v k 432 1501) = 2) → ((v k 432 1500) ≠ 0) → False := money20 (v k 432 1500) (eqAt k 72 1500)

private theorem l2160 (k : Nat) : ((v k 432 1501) = 2) → ((v k 432 1500) ≠ 1) → False := money21 (v k 432 1500) (eqAt k 72 1500)

private theorem l2162 (k : Nat) : ((v k 432 1501) = 3) → ((v k 432 1500) ≠ 0) → False := money30 (v k 432 1500) (eqAt k 72 1500)

private theorem l2164 (k : Nat) : ((v k 432 1501) = 3) → ((v k 432 1500) ≠ 2) → False := money32 (v k 432 1500) (eqAt k 72 1500)

private theorem l2165 (k : Nat) : ((v k 432 1502) = 0) → ((v k 432 1501) = 0) → False := m2x00 (v k 432 1501) (v k 216 751) (eqAt k 72 1501)

private theorem l2168 (k : Nat) : ((v k 432 1502) = 1) → ((v k 216 751) = 1) → False := m2x11 (v k 432 1501) (v k 216 751) (eqAt k 72 1501)

private theorem l2178 (k : Nat) : ((v k 432 1502) = 3) → ((v k 432 1501) ≠ 2) → ((v k 216 751) ≠ 2) → False := m2y32 (v k 432 1501) (v k 216 751) (eqAt k 72 1501)

private theorem l2180 (k : Nat) : ((v k 432 1506) = 0) → ((v k 216 753) = 0) → False := m23x01 (v k 432 1505) (v k 216 753) (v k 144 502) (eqAt k 72 1505)

private theorem l2199 (k : Nat) : ((v k 432 1507) = 1) → ((v k 432 1506) ≠ 0) → False := money10 (v k 432 1506) (eqAt k 72 1506)

private theorem l2201 (k : Nat) : ((v k 432 1507) = 2) → ((v k 432 1506) ≠ 0) → False := money20 (v k 432 1506) (eqAt k 72 1506)

private theorem l2204 (k : Nat) : ((v k 432 1507) = 3) → ((v k 432 1506) ≠ 0) → False := money30 (v k 432 1506) (eqAt k 72 1506)

private theorem l2207 (k : Nat) : ((v k 432 1508) = 0) → ((v k 432 1507) = 0) → False := m2x00 (v k 432 1507) (v k 216 754) (eqAt k 72 1507)

private theorem l2210 (k : Nat) : ((v k 432 1508) = 1) → ((v k 216 754) = 1) → False := m2x11 (v k 432 1507) (v k 216 754) (eqAt k 72 1507)

private theorem l2220 (k : Nat) : ((v k 432 1508) = 3) → ((v k 432 1507) ≠ 2) → ((v k 216 754) ≠ 2) → False := m2y32 (v k 432 1507) (v k 216 754) (eqAt k 72 1507)

private theorem l2222 (k : Nat) : ((v k 432 1520) = 0) → ((v k 216 760) = 0) → False := m2x01 (v k 432 1519) (v k 216 760) (eqAt k 72 1519)

private theorem l2239 (k : Nat) : ((v k 432 1521) = 1) → ((v k 432 1520) ≠ 0) → ((v k 144 507) ≠ 0) → False := m3y10 (v k 432 1520) (v k 144 507) (eqAt k 72 1520)

private theorem l2242 (k : Nat) : ((v k 432 1521) = 2) → ((v k 432 1520) ≠ 0) → ((v k 144 507) ≠ 0) → False := m3y20 (v k 432 1520) (v k 144 507) (eqAt k 72 1520)

private theorem l2246 (k : Nat) : ((v k 432 1521) = 3) → ((v k 432 1520) ≠ 0) → ((v k 144 507) ≠ 0) → False := m3y30 (v k 432 1520) (v k 144 507) (eqAt k 72 1520)

private theorem l2249 (k : Nat) : ((v k 432 1522) = 0) → ((v k 432 1521) = 0) → False := m2x00 (v k 432 1521) (v k 216 761) (eqAt k 72 1521)

private theorem l2252 (k : Nat) : ((v k 432 1522) = 1) → ((v k 216 761) = 1) → False := m2x11 (v k 432 1521) (v k 216 761) (eqAt k 72 1521)

private theorem l2262 (k : Nat) : ((v k 432 1522) = 3) → ((v k 432 1521) ≠ 2) → ((v k 216 761) ≠ 2) → False := m2y32 (v k 432 1521) (v k 216 761) (eqAt k 72 1521)

private theorem l2264 (k : Nat) : ((v k 432 1524) = 0) → ((v k 216 762) = 0) → False := m23x01 (v k 432 1523) (v k 216 762) (v k 144 508) (eqAt k 72 1523)

private theorem l2283 (k : Nat) : ((v k 432 1525) = 1) → ((v k 432 1524) ≠ 0) → False := money10 (v k 432 1524) (eqAt k 72 1524)

private theorem l2285 (k : Nat) : ((v k 432 1525) = 2) → ((v k 432 1524) ≠ 0) → False := money20 (v k 432 1524) (eqAt k 72 1524)

private theorem l2288 (k : Nat) : ((v k 432 1525) = 3) → ((v k 432 1524) ≠ 0) → False := money30 (v k 432 1524) (eqAt k 72 1524)

private theorem l2291 (k : Nat) : ((v k 432 1526) = 0) → ((v k 432 1525) = 0) → False := m2x00 (v k 432 1525) (v k 216 763) (eqAt k 72 1525)

private theorem l2292 (k : Nat) : ((v k 432 1526) = 0) → ((v k 216 763) = 0) → False := m2x01 (v k 432 1525) (v k 216 763) (eqAt k 72 1525)

private theorem l2294 (k : Nat) : ((v k 432 1526) = 1) → ((v k 216 763) = 1) → False := m2x11 (v k 432 1525) (v k 216 763) (eqAt k 72 1525)

private theorem l2304 (k : Nat) : ((v k 432 1526) = 3) → ((v k 432 1525) ≠ 2) → ((v k 216 763) ≠ 2) → False := m2y32 (v k 432 1525) (v k 216 763) (eqAt k 72 1525)

private theorem l2306 (k : Nat) : ((v k 432 1527) = 0) → ((v k 144 509) = 0) → False := m3x01 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l2309 (k : Nat) : ((v k 432 1527) = 1) → ((v k 432 1526) ≠ 0) → ((v k 144 509) ≠ 0) → False := m3y10 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l2312 (k : Nat) : ((v k 432 1527) = 2) → ((v k 432 1526) ≠ 0) → ((v k 144 509) ≠ 0) → False := m3y20 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l2316 (k : Nat) : ((v k 432 1527) = 3) → ((v k 432 1526) ≠ 0) → ((v k 144 509) ≠ 0) → False := m3y30 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l2319 (k : Nat) : ((v k 432 1528) = 0) → ((v k 432 1527) = 0) → False := m2x00 (v k 432 1527) (v k 216 764) (eqAt k 72 1527)

private theorem l2320 (k : Nat) : ((v k 432 1528) = 0) → ((v k 216 764) = 0) → False := m2x01 (v k 432 1527) (v k 216 764) (eqAt k 72 1527)

private theorem l2322 (k : Nat) : ((v k 432 1528) = 1) → ((v k 216 764) = 1) → False := m2x11 (v k 432 1527) (v k 216 764) (eqAt k 72 1527)

private theorem l2323 (k : Nat) : ((v k 432 1528) = 1) → ((v k 432 1527) ≠ 0) → ((v k 216 764) ≠ 0) → False := m2y10 (v k 432 1527) (v k 216 764) (eqAt k 72 1527)

private theorem l2326 (k : Nat) : ((v k 432 1528) = 2) → ((v k 432 1527) ≠ 0) → ((v k 216 764) ≠ 0) → False := m2y20 (v k 432 1527) (v k 216 764) (eqAt k 72 1527)

private theorem l2330 (k : Nat) : ((v k 432 1528) = 3) → ((v k 432 1527) ≠ 0) → ((v k 216 764) ≠ 0) → False := m2y30 (v k 432 1527) (v k 216 764) (eqAt k 72 1527)

private theorem l2333 (k : Nat) : ((v k 432 1529) = 0) → ((v k 432 1528) = 0) → False := monex00 (v k 432 1528) (eqAt k 72 1528)

private theorem l2335 (k : Nat) : ((v k 432 1529) = 1) → ((v k 432 1528) ≠ 0) → False := money10 (v k 432 1528) (eqAt k 72 1528)

private theorem l2337 (k : Nat) : ((v k 432 1529) = 2) → ((v k 432 1528) ≠ 0) → False := money20 (v k 432 1528) (eqAt k 72 1528)

private theorem l2338 (k : Nat) : ((v k 432 1529) = 2) → ((v k 432 1528) ≠ 1) → False := money21 (v k 432 1528) (eqAt k 72 1528)

private theorem l2340 (k : Nat) : ((v k 432 1529) = 3) → ((v k 432 1528) ≠ 0) → False := money30 (v k 432 1528) (eqAt k 72 1528)

private theorem l2341 (k : Nat) : ((v k 432 1529) = 3) → ((v k 432 1528) ≠ 1) → False := money31 (v k 432 1528) (eqAt k 72 1528)

private theorem l2343 (k : Nat) : ((v k 432 1530) = 0) → ((v k 432 1529) = 0) → False := m23x00 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l2344 (k : Nat) : ((v k 432 1530) = 0) → ((v k 216 765) = 0) → False := m23x01 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l2346 (k : Nat) : ((v k 432 1530) = 1) → ((v k 432 1529) = 1) → False := m23x10 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l2347 (k : Nat) : ((v k 432 1530) = 1) → ((v k 216 765) = 1) → False := m23x11 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l2353 (k : Nat) : ((v k 432 1530) = 2) → ((v k 432 1529) ≠ 0) → ((v k 216 765) ≠ 0) → ((v k 144 510) ≠ 0) → False := m23y20 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l2357 (k : Nat) : ((v k 432 1530) = 3) → ((v k 144 510) = 3) → False := m23x32 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l2360 (k : Nat) : ((v k 432 1530) = 3) → ((v k 432 1529) ≠ 2) → ((v k 216 765) ≠ 2) → ((v k 144 510) ≠ 2) → False := m23y32 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l2361 (k : Nat) : ((v k 432 1531) = 0) → ((v k 432 1530) = 0) → False := monex00 (v k 432 1530) (eqAt k 72 1530)

private theorem l2363 (k : Nat) : ((v k 432 1531) = 1) → ((v k 432 1530) ≠ 0) → False := money10 (v k 432 1530) (eqAt k 72 1530)

private theorem l2365 (k : Nat) : ((v k 432 1531) = 2) → ((v k 432 1530) ≠ 0) → False := money20 (v k 432 1530) (eqAt k 72 1530)

private theorem l2368 (k : Nat) : ((v k 432 1531) = 3) → ((v k 432 1530) ≠ 0) → False := money30 (v k 432 1530) (eqAt k 72 1530)

private theorem l2371 (k : Nat) : ((v k 432 1532) = 0) → ((v k 432 1531) = 0) → False := m2x00 (v k 432 1531) (v k 216 766) (eqAt k 72 1531)

private theorem l2374 (k : Nat) : ((v k 432 1532) = 1) → ((v k 216 766) = 1) → False := m2x11 (v k 432 1531) (v k 216 766) (eqAt k 72 1531)

private theorem l2375 (k : Nat) : ((v k 432 1532) = 1) → ((v k 432 1531) ≠ 0) → ((v k 216 766) ≠ 0) → False := m2y10 (v k 432 1531) (v k 216 766) (eqAt k 72 1531)

private theorem l2384 (k : Nat) : ((v k 432 1532) = 3) → ((v k 432 1531) ≠ 2) → ((v k 216 766) ≠ 2) → False := m2y32 (v k 432 1531) (v k 216 766) (eqAt k 72 1531)

private theorem l2387 (k : Nat) : ((v k 648 2250) = 0) → ((v k 216 750) = 0) → False := m23x02 (v k 648 2249) (v k 324 1125) (v k 216 750) (eqAt k 108 2249)

private theorem l2405 (k : Nat) : ((v k 648 2251) = 1) → ((v k 648 2250) ≠ 0) → False := money10 (v k 648 2250) (eqAt k 108 2250)

private theorem l2407 (k : Nat) : ((v k 648 2251) = 2) → ((v k 648 2250) ≠ 0) → False := money20 (v k 648 2250) (eqAt k 108 2250)

private theorem l2410 (k : Nat) : ((v k 648 2251) = 3) → ((v k 648 2250) ≠ 0) → False := money30 (v k 648 2250) (eqAt k 108 2250)

private theorem l2412 (k : Nat) : ((v k 648 2251) = 3) → ((v k 648 2250) ≠ 2) → False := money32 (v k 648 2250) (eqAt k 108 2250)

private theorem l2413 (k : Nat) : ((v k 648 2252) = 0) → ((v k 648 2251) = 0) → False := m2x00 (v k 648 2251) (v k 324 1126) (eqAt k 108 2251)

private theorem l2430 (k : Nat) : ((v k 648 2253) = 1) → ((v k 216 751) = 1) → False := m3x11 (v k 648 2252) (v k 216 751) (eqAt k 108 2252)

private theorem l2434 (k : Nat) : ((v k 648 2253) = 2) → ((v k 648 2252) ≠ 0) → ((v k 216 751) ≠ 0) → False := m3y20 (v k 648 2252) (v k 216 751) (eqAt k 108 2252)

private theorem l2438 (k : Nat) : ((v k 648 2253) = 3) → ((v k 648 2252) ≠ 0) → ((v k 216 751) ≠ 0) → False := m3y30 (v k 648 2252) (v k 216 751) (eqAt k 108 2252)

private theorem l2442 (k : Nat) : ((v k 648 2259) = 0) → ((v k 216 753) = 0) → False := m3x01 (v k 648 2258) (v k 216 753) (eqAt k 108 2258)

private theorem l2459 (k : Nat) : ((v k 648 2260) = 1) → ((v k 648 2259) ≠ 0) → ((v k 324 1130) ≠ 0) → False := m2y10 (v k 648 2259) (v k 324 1130) (eqAt k 108 2259)

private theorem l2462 (k : Nat) : ((v k 648 2260) = 2) → ((v k 648 2259) ≠ 0) → ((v k 324 1130) ≠ 0) → False := m2y20 (v k 648 2259) (v k 324 1130) (eqAt k 108 2259)

private theorem l2466 (k : Nat) : ((v k 648 2260) = 3) → ((v k 648 2259) ≠ 0) → ((v k 324 1130) ≠ 0) → False := m2y30 (v k 648 2259) (v k 324 1130) (eqAt k 108 2259)

private theorem l2469 (k : Nat) : ((v k 648 2261) = 0) → ((v k 648 2260) = 0) → False := monex00 (v k 648 2260) (eqAt k 108 2260)

private theorem l2484 (k : Nat) : ((v k 648 2262) = 1) → ((v k 216 754) = 1) → False := m23x12 (v k 648 2261) (v k 324 1131) (v k 216 754) (eqAt k 108 2261)

private theorem l2489 (k : Nat) : ((v k 648 2262) = 2) → ((v k 648 2261) ≠ 0) → ((v k 324 1131) ≠ 0) → ((v k 216 754) ≠ 0) → False := m23y20 (v k 648 2261) (v k 324 1131) (v k 216 754) (eqAt k 108 2261)

private theorem l2494 (k : Nat) : ((v k 648 2262) = 3) → ((v k 648 2261) ≠ 0) → ((v k 324 1131) ≠ 0) → ((v k 216 754) ≠ 0) → False := m23y30 (v k 648 2261) (v k 324 1131) (v k 216 754) (eqAt k 108 2261)

private theorem l2498 (k : Nat) : ((v k 648 2280) = 0) → ((v k 324 1140) = 0) → False := m23x01 (v k 648 2279) (v k 324 1140) (v k 216 760) (eqAt k 108 2279)

private theorem l2517 (k : Nat) : ((v k 648 2281) = 1) → ((v k 648 2280) ≠ 0) → False := money10 (v k 648 2280) (eqAt k 108 2280)

private theorem l2519 (k : Nat) : ((v k 648 2281) = 2) → ((v k 648 2280) ≠ 0) → False := money20 (v k 648 2280) (eqAt k 108 2280)

private theorem l2522 (k : Nat) : ((v k 648 2281) = 3) → ((v k 648 2280) ≠ 0) → False := money30 (v k 648 2280) (eqAt k 108 2280)

private theorem l2525 (k : Nat) : ((v k 648 2282) = 0) → ((v k 648 2281) = 0) → False := m2x00 (v k 648 2281) (v k 324 1141) (eqAt k 108 2281)

private theorem l2526 (k : Nat) : ((v k 648 2282) = 0) → ((v k 324 1141) = 0) → False := m2x01 (v k 648 2281) (v k 324 1141) (eqAt k 108 2281)

private theorem l2543 (k : Nat) : ((v k 648 2283) = 1) → ((v k 648 2282) ≠ 0) → ((v k 216 761) ≠ 0) → False := m3y10 (v k 648 2282) (v k 216 761) (eqAt k 108 2282)

private theorem l2546 (k : Nat) : ((v k 648 2283) = 2) → ((v k 648 2282) ≠ 0) → ((v k 216 761) ≠ 0) → False := m3y20 (v k 648 2282) (v k 216 761) (eqAt k 108 2282)

private theorem l2550 (k : Nat) : ((v k 648 2283) = 3) → ((v k 648 2282) ≠ 0) → ((v k 216 761) ≠ 0) → False := m3y30 (v k 648 2282) (v k 216 761) (eqAt k 108 2282)

private theorem l2555 (k : Nat) : ((v k 648 2286) = 0) → ((v k 216 762) = 0) → False := m23x02 (v k 648 2285) (v k 324 1143) (v k 216 762) (eqAt k 108 2285)

private theorem l2573 (k : Nat) : ((v k 648 2287) = 1) → ((v k 648 2286) ≠ 0) → False := money10 (v k 648 2286) (eqAt k 108 2286)

private theorem l2575 (k : Nat) : ((v k 648 2287) = 2) → ((v k 648 2286) ≠ 0) → False := money20 (v k 648 2286) (eqAt k 108 2286)

private theorem l2578 (k : Nat) : ((v k 648 2287) = 3) → ((v k 648 2286) ≠ 0) → False := money30 (v k 648 2286) (eqAt k 108 2286)

private theorem l2581 (k : Nat) : ((v k 648 2288) = 0) → ((v k 648 2287) = 0) → False := m2x00 (v k 648 2287) (v k 324 1144) (eqAt k 108 2287)

private theorem l2598 (k : Nat) : ((v k 648 2289) = 1) → ((v k 216 763) = 1) → False := m3x11 (v k 648 2288) (v k 216 763) (eqAt k 108 2288)

private theorem l2602 (k : Nat) : ((v k 648 2289) = 2) → ((v k 648 2288) ≠ 0) → ((v k 216 763) ≠ 0) → False := m3y20 (v k 648 2288) (v k 216 763) (eqAt k 108 2288)

private theorem l2606 (k : Nat) : ((v k 648 2289) = 3) → ((v k 648 2288) ≠ 0) → ((v k 216 763) ≠ 0) → False := m3y30 (v k 648 2288) (v k 216 763) (eqAt k 108 2288)

private theorem l2610 (k : Nat) : ((v k 648 2294) = 0) → ((v k 324 1147) = 0) → False := m2x01 (v k 648 2293) (v k 324 1147) (eqAt k 108 2293)

private theorem l2612 (k : Nat) : ((v k 648 2294) = 1) → ((v k 324 1147) = 1) → False := m2x11 (v k 648 2293) (v k 324 1147) (eqAt k 108 2293)

private theorem l2624 (k : Nat) : ((v k 648 2295) = 0) → ((v k 216 765) = 0) → False := m3x01 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l2626 (k : Nat) : ((v k 648 2295) = 1) → ((v k 216 765) = 1) → False := m3x11 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l2627 (k : Nat) : ((v k 648 2295) = 1) → ((v k 648 2294) ≠ 0) → ((v k 216 765) ≠ 0) → False := m3y10 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l2630 (k : Nat) : ((v k 648 2295) = 2) → ((v k 648 2294) ≠ 0) → ((v k 216 765) ≠ 0) → False := m3y20 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l2631 (k : Nat) : ((v k 648 2295) = 2) → ((v k 648 2294) ≠ 1) → ((v k 216 765) ≠ 1) → False := m3y21 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l2634 (k : Nat) : ((v k 648 2295) = 3) → ((v k 648 2294) ≠ 0) → ((v k 216 765) ≠ 0) → False := m3y30 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l2635 (k : Nat) : ((v k 648 2295) = 3) → ((v k 648 2294) ≠ 1) → ((v k 216 765) ≠ 1) → False := m3y31 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l2638 (k : Nat) : ((v k 648 2296) = 0) → ((v k 324 1148) = 0) → False := m2x01 (v k 648 2295) (v k 324 1148) (eqAt k 108 2295)

private theorem l2641 (k : Nat) : ((v k 648 2296) = 1) → ((v k 648 2295) ≠ 0) → ((v k 324 1148) ≠ 0) → False := m2y10 (v k 648 2295) (v k 324 1148) (eqAt k 108 2295)

private theorem l2644 (k : Nat) : ((v k 648 2296) = 2) → ((v k 648 2295) ≠ 0) → ((v k 324 1148) ≠ 0) → False := m2y20 (v k 648 2295) (v k 324 1148) (eqAt k 108 2295)

private theorem l2645 (k : Nat) : ((v k 648 2296) = 2) → ((v k 648 2295) ≠ 1) → ((v k 324 1148) ≠ 1) → False := m2y21 (v k 648 2295) (v k 324 1148) (eqAt k 108 2295)

private theorem l2648 (k : Nat) : ((v k 648 2296) = 3) → ((v k 648 2295) ≠ 0) → ((v k 324 1148) ≠ 0) → False := m2y30 (v k 648 2295) (v k 324 1148) (eqAt k 108 2295)

private theorem l2649 (k : Nat) : ((v k 648 2296) = 3) → ((v k 648 2295) ≠ 1) → ((v k 324 1148) ≠ 1) → False := m2y31 (v k 648 2295) (v k 324 1148) (eqAt k 108 2295)

private theorem l2651 (k : Nat) : ((v k 648 2297) = 0) → ((v k 648 2296) = 0) → False := monex00 (v k 648 2296) (eqAt k 108 2296)

private theorem l2653 (k : Nat) : ((v k 648 2297) = 1) → ((v k 648 2296) ≠ 0) → False := money10 (v k 648 2296) (eqAt k 108 2296)

private theorem l2661 (k : Nat) : ((v k 648 2298) = 0) → ((v k 648 2297) = 0) → False := m23x00 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2662 (k : Nat) : ((v k 648 2298) = 0) → ((v k 324 1149) = 0) → False := m23x01 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2663 (k : Nat) : ((v k 648 2298) = 0) → ((v k 216 766) = 0) → False := m23x02 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2664 (k : Nat) : ((v k 648 2298) = 1) → ((v k 648 2297) = 1) → False := m23x10 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2666 (k : Nat) : ((v k 648 2298) = 1) → ((v k 216 766) = 1) → False := m23x12 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2671 (k : Nat) : ((v k 648 2298) = 2) → ((v k 648 2297) ≠ 0) → ((v k 324 1149) ≠ 0) → ((v k 216 766) ≠ 0) → False := m23y20 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2676 (k : Nat) : ((v k 648 2298) = 3) → ((v k 648 2297) ≠ 0) → ((v k 324 1149) ≠ 0) → ((v k 216 766) ≠ 0) → False := m23y30 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2677 (k : Nat) : ((v k 648 2298) = 3) → ((v k 648 2297) ≠ 1) → ((v k 324 1149) ≠ 1) → ((v k 216 766) ≠ 1) → False := m23y31 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2678 (k : Nat) : ((v k 648 2298) = 3) → ((v k 648 2297) ≠ 2) → ((v k 324 1149) ≠ 2) → ((v k 216 766) ≠ 2) → False := m23y32 (v k 648 2297) (v k 324 1149) (v k 216 766) (eqAt k 108 2297)

private theorem l2680 (k : Nat) : ((v k 1296 4503) = 0) → ((v k 432 1501) = 0) → False := m3x01 (v k 1296 4502) (v k 432 1501) (eqAt k 216 4502)

private theorem l2697 (k : Nat) : ((v k 1296 4504) = 1) → ((v k 1296 4503) ≠ 0) → ((v k 648 2252) ≠ 0) → False := m2y10 (v k 1296 4503) (v k 648 2252) (eqAt k 216 4503)

private theorem l2700 (k : Nat) : ((v k 1296 4504) = 2) → ((v k 1296 4503) ≠ 0) → ((v k 648 2252) ≠ 0) → False := m2y20 (v k 1296 4503) (v k 648 2252) (eqAt k 216 4503)

private theorem l2704 (k : Nat) : ((v k 1296 4504) = 3) → ((v k 1296 4503) ≠ 0) → ((v k 648 2252) ≠ 0) → False := m2y30 (v k 1296 4503) (v k 648 2252) (eqAt k 216 4503)

private theorem l2707 (k : Nat) : ((v k 1296 4505) = 0) → ((v k 1296 4504) = 0) → False := monex00 (v k 1296 4504) (eqAt k 216 4504)

private theorem l2712 (k : Nat) : ((v k 1296 4505) = 2) → ((v k 1296 4504) ≠ 1) → False := money21 (v k 1296 4504) (eqAt k 216 4504)

private theorem l2714 (k : Nat) : ((v k 1296 4505) = 3) → ((v k 1296 4504) ≠ 0) → False := money30 (v k 1296 4504) (eqAt k 216 4504)

private theorem l2716 (k : Nat) : ((v k 1296 4505) = 3) → ((v k 1296 4504) ≠ 2) → False := money32 (v k 1296 4504) (eqAt k 216 4504)

private theorem l2718 (k : Nat) : ((v k 1296 4506) = 0) → ((v k 648 2253) = 0) → False := m23x01 (v k 1296 4505) (v k 648 2253) (v k 432 1502) (eqAt k 216 4505)

private theorem l2720 (k : Nat) : ((v k 1296 4506) = 1) → ((v k 1296 4505) = 1) → False := m23x10 (v k 1296 4505) (v k 648 2253) (v k 432 1502) (eqAt k 216 4505)

private theorem l2726 (k : Nat) : ((v k 1296 4506) = 2) → ((v k 432 1502) = 2) → False := m23x22 (v k 1296 4505) (v k 648 2253) (v k 432 1502) (eqAt k 216 4505)

private theorem l2736 (k : Nat) : ((v k 1296 4521) = 0) → ((v k 432 1507) = 0) → False := m3x01 (v k 1296 4520) (v k 432 1507) (eqAt k 216 4520)

private theorem l2753 (k : Nat) : ((v k 1296 4522) = 1) → ((v k 1296 4521) ≠ 0) → ((v k 648 2261) ≠ 0) → False := m2y10 (v k 1296 4521) (v k 648 2261) (eqAt k 216 4521)

private theorem l2756 (k : Nat) : ((v k 1296 4522) = 2) → ((v k 1296 4521) ≠ 0) → ((v k 648 2261) ≠ 0) → False := m2y20 (v k 1296 4521) (v k 648 2261) (eqAt k 216 4521)

private theorem l2760 (k : Nat) : ((v k 1296 4522) = 3) → ((v k 1296 4521) ≠ 0) → ((v k 648 2261) ≠ 0) → False := m2y30 (v k 1296 4521) (v k 648 2261) (eqAt k 216 4521)

private theorem l2763 (k : Nat) : ((v k 1296 4523) = 0) → ((v k 1296 4522) = 0) → False := monex00 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2768 (k : Nat) : ((v k 1296 4523) = 2) → ((v k 1296 4522) ≠ 1) → False := money21 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2770 (k : Nat) : ((v k 1296 4523) = 3) → ((v k 1296 4522) ≠ 0) → False := money30 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2772 (k : Nat) : ((v k 1296 4523) = 3) → ((v k 1296 4522) ≠ 2) → False := money32 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2774 (k : Nat) : ((v k 1296 4524) = 0) → ((v k 648 2262) = 0) → False := m23x01 (v k 1296 4523) (v k 648 2262) (v k 432 1508) (eqAt k 216 4523)

private theorem l2776 (k : Nat) : ((v k 1296 4524) = 1) → ((v k 1296 4523) = 1) → False := m23x10 (v k 1296 4523) (v k 648 2262) (v k 432 1508) (eqAt k 216 4523)

private theorem l2782 (k : Nat) : ((v k 1296 4524) = 2) → ((v k 432 1508) = 2) → False := m23x22 (v k 1296 4523) (v k 648 2262) (v k 432 1508) (eqAt k 216 4523)

private theorem l2792 (k : Nat) : ((v k 1296 4563) = 0) → ((v k 432 1521) = 0) → False := m3x01 (v k 1296 4562) (v k 432 1521) (eqAt k 216 4562)

private theorem l2809 (k : Nat) : ((v k 1296 4564) = 1) → ((v k 1296 4563) ≠ 0) → ((v k 648 2282) ≠ 0) → False := m2y10 (v k 1296 4563) (v k 648 2282) (eqAt k 216 4563)

private theorem l2812 (k : Nat) : ((v k 1296 4564) = 2) → ((v k 1296 4563) ≠ 0) → ((v k 648 2282) ≠ 0) → False := m2y20 (v k 1296 4563) (v k 648 2282) (eqAt k 216 4563)

private theorem l2816 (k : Nat) : ((v k 1296 4564) = 3) → ((v k 1296 4563) ≠ 0) → ((v k 648 2282) ≠ 0) → False := m2y30 (v k 1296 4563) (v k 648 2282) (eqAt k 216 4563)

private theorem l2819 (k : Nat) : ((v k 1296 4565) = 0) → ((v k 1296 4564) = 0) → False := monex00 (v k 1296 4564) (eqAt k 216 4564)

private theorem l2824 (k : Nat) : ((v k 1296 4565) = 2) → ((v k 1296 4564) ≠ 1) → False := money21 (v k 1296 4564) (eqAt k 216 4564)

private theorem l2826 (k : Nat) : ((v k 1296 4565) = 3) → ((v k 1296 4564) ≠ 0) → False := money30 (v k 1296 4564) (eqAt k 216 4564)

private theorem l2828 (k : Nat) : ((v k 1296 4565) = 3) → ((v k 1296 4564) ≠ 2) → False := money32 (v k 1296 4564) (eqAt k 216 4564)

private theorem l2830 (k : Nat) : ((v k 1296 4566) = 0) → ((v k 648 2283) = 0) → False := m23x01 (v k 1296 4565) (v k 648 2283) (v k 432 1522) (eqAt k 216 4565)

private theorem l2832 (k : Nat) : ((v k 1296 4566) = 1) → ((v k 1296 4565) = 1) → False := m23x10 (v k 1296 4565) (v k 648 2283) (v k 432 1522) (eqAt k 216 4565)

private theorem l2838 (k : Nat) : ((v k 1296 4566) = 2) → ((v k 432 1522) = 2) → False := m23x22 (v k 1296 4565) (v k 648 2283) (v k 432 1522) (eqAt k 216 4565)

private theorem l2848 (k : Nat) : ((v k 1296 4575) = 0) → ((v k 432 1525) = 0) → False := m3x01 (v k 1296 4574) (v k 432 1525) (eqAt k 216 4574)

private theorem l2865 (k : Nat) : ((v k 1296 4576) = 1) → ((v k 1296 4575) ≠ 0) → ((v k 648 2288) ≠ 0) → False := m2y10 (v k 1296 4575) (v k 648 2288) (eqAt k 216 4575)

private theorem l2868 (k : Nat) : ((v k 1296 4576) = 2) → ((v k 1296 4575) ≠ 0) → ((v k 648 2288) ≠ 0) → False := m2y20 (v k 1296 4575) (v k 648 2288) (eqAt k 216 4575)

private theorem l2872 (k : Nat) : ((v k 1296 4576) = 3) → ((v k 1296 4575) ≠ 0) → ((v k 648 2288) ≠ 0) → False := m2y30 (v k 1296 4575) (v k 648 2288) (eqAt k 216 4575)

private theorem l2875 (k : Nat) : ((v k 1296 4577) = 0) → ((v k 1296 4576) = 0) → False := monex00 (v k 1296 4576) (eqAt k 216 4576)

private theorem l2880 (k : Nat) : ((v k 1296 4577) = 2) → ((v k 1296 4576) ≠ 1) → False := money21 (v k 1296 4576) (eqAt k 216 4576)

private theorem l2882 (k : Nat) : ((v k 1296 4577) = 3) → ((v k 1296 4576) ≠ 0) → False := money30 (v k 1296 4576) (eqAt k 216 4576)

private theorem l2884 (k : Nat) : ((v k 1296 4577) = 3) → ((v k 1296 4576) ≠ 2) → False := money32 (v k 1296 4576) (eqAt k 216 4576)

private theorem l2886 (k : Nat) : ((v k 1296 4578) = 0) → ((v k 648 2289) = 0) → False := m23x01 (v k 1296 4577) (v k 648 2289) (v k 432 1526) (eqAt k 216 4577)

private theorem l2888 (k : Nat) : ((v k 1296 4578) = 1) → ((v k 1296 4577) = 1) → False := m23x10 (v k 1296 4577) (v k 648 2289) (v k 432 1526) (eqAt k 216 4577)

private theorem l2894 (k : Nat) : ((v k 1296 4578) = 2) → ((v k 432 1526) = 2) → False := m23x22 (v k 1296 4577) (v k 648 2289) (v k 432 1526) (eqAt k 216 4577)

private theorem l2905 (k : Nat) : ((v k 1296 4584) = 0) → ((v k 432 1528) = 0) → False := m23x02 (v k 1296 4583) (v k 648 2292) (v k 432 1528) (eqAt k 216 4583)

private theorem l2923 (k : Nat) : ((v k 1296 4585) = 1) → ((v k 1296 4584) ≠ 0) → False := money10 (v k 1296 4584) (eqAt k 216 4584)

private theorem l2925 (k : Nat) : ((v k 1296 4585) = 2) → ((v k 1296 4584) ≠ 0) → False := money20 (v k 1296 4584) (eqAt k 216 4584)

private theorem l2928 (k : Nat) : ((v k 1296 4585) = 3) → ((v k 1296 4584) ≠ 0) → False := money30 (v k 1296 4584) (eqAt k 216 4584)

private theorem l2930 (k : Nat) : ((v k 1296 4585) = 3) → ((v k 1296 4584) ≠ 2) → False := money32 (v k 1296 4584) (eqAt k 216 4584)

private theorem l2931 (k : Nat) : ((v k 1296 4586) = 0) → ((v k 1296 4585) = 0) → False := m2x00 (v k 1296 4585) (v k 648 2293) (eqAt k 216 4585)

private theorem l2946 (k : Nat) : ((v k 1296 4587) = 0) → ((v k 432 1529) = 0) → False := m3x01 (v k 1296 4586) (v k 432 1529) (eqAt k 216 4586)

private theorem l2948 (k : Nat) : ((v k 1296 4587) = 1) → ((v k 432 1529) = 1) → False := m3x11 (v k 1296 4586) (v k 432 1529) (eqAt k 216 4586)

private theorem l2952 (k : Nat) : ((v k 1296 4587) = 2) → ((v k 1296 4586) ≠ 0) → ((v k 432 1529) ≠ 0) → False := m3y20 (v k 1296 4586) (v k 432 1529) (eqAt k 216 4586)

private theorem l2956 (k : Nat) : ((v k 1296 4587) = 3) → ((v k 1296 4586) ≠ 0) → ((v k 432 1529) ≠ 0) → False := m3y30 (v k 1296 4586) (v k 432 1529) (eqAt k 216 4586)

private theorem l2957 (k : Nat) : ((v k 1296 4587) = 3) → ((v k 1296 4586) ≠ 1) → ((v k 432 1529) ≠ 1) → False := m3y31 (v k 1296 4586) (v k 432 1529) (eqAt k 216 4586)

private theorem l2958 (k : Nat) : ((v k 1296 4587) = 3) → ((v k 1296 4586) ≠ 2) → ((v k 432 1529) ≠ 2) → False := m3y32 (v k 1296 4586) (v k 432 1529) (eqAt k 216 4586)

private theorem l2959 (k : Nat) : ((v k 1296 4588) = 0) → ((v k 1296 4587) = 0) → False := m2x00 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l2963 (k : Nat) : ((v k 1296 4588) = 1) → ((v k 1296 4587) ≠ 0) → ((v k 648 2294) ≠ 0) → False := m2y10 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l2966 (k : Nat) : ((v k 1296 4588) = 2) → ((v k 1296 4587) ≠ 0) → ((v k 648 2294) ≠ 0) → False := m2y20 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l2967 (k : Nat) : ((v k 1296 4588) = 2) → ((v k 1296 4587) ≠ 1) → ((v k 648 2294) ≠ 1) → False := m2y21 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l2970 (k : Nat) : ((v k 1296 4588) = 3) → ((v k 1296 4587) ≠ 0) → ((v k 648 2294) ≠ 0) → False := m2y30 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l2973 (k : Nat) : ((v k 1296 4589) = 0) → ((v k 1296 4588) = 0) → False := monex00 (v k 1296 4588) (eqAt k 216 4588)

private theorem l2975 (k : Nat) : ((v k 1296 4589) = 1) → ((v k 1296 4588) ≠ 0) → False := money10 (v k 1296 4588) (eqAt k 216 4588)

private theorem l2977 (k : Nat) : ((v k 1296 4589) = 2) → ((v k 1296 4588) ≠ 0) → False := money20 (v k 1296 4588) (eqAt k 216 4588)

private theorem l2978 (k : Nat) : ((v k 1296 4589) = 2) → ((v k 1296 4588) ≠ 1) → False := money21 (v k 1296 4588) (eqAt k 216 4588)

private theorem l2981 (k : Nat) : ((v k 1296 4589) = 3) → ((v k 1296 4588) ≠ 1) → False := money31 (v k 1296 4588) (eqAt k 216 4588)

private theorem l2982 (k : Nat) : ((v k 1296 4589) = 3) → ((v k 1296 4588) ≠ 2) → False := money32 (v k 1296 4588) (eqAt k 216 4588)

private theorem l2983 (k : Nat) : ((v k 1296 4590) = 0) → ((v k 1296 4589) = 0) → False := m23x00 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l2984 (k : Nat) : ((v k 1296 4590) = 0) → ((v k 648 2295) = 0) → False := m23x01 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l2986 (k : Nat) : ((v k 1296 4590) = 1) → ((v k 1296 4589) = 1) → False := m23x10 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l2987 (k : Nat) : ((v k 1296 4590) = 1) → ((v k 648 2295) = 1) → False := m23x11 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l2992 (k : Nat) : ((v k 1296 4590) = 2) → ((v k 432 1530) = 2) → False := m23x22 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l3002 (k : Nat) : ((v k 1296 4593) = 0) → ((v k 432 1531) = 0) → False := m3x01 (v k 1296 4592) (v k 432 1531) (eqAt k 216 4592)

private theorem l3019 (k : Nat) : ((v k 1296 4594) = 1) → ((v k 1296 4593) ≠ 0) → ((v k 648 2297) ≠ 0) → False := m2y10 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3020 (k : Nat) : ((v k 1296 4594) = 2) → ((v k 1296 4593) = 2) → False := m2x20 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3021 (k : Nat) : ((v k 1296 4594) = 2) → ((v k 648 2297) = 2) → False := m2x21 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3022 (k : Nat) : ((v k 1296 4594) = 2) → ((v k 1296 4593) ≠ 0) → ((v k 648 2297) ≠ 0) → False := m2y20 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3023 (k : Nat) : ((v k 1296 4594) = 2) → ((v k 1296 4593) ≠ 1) → ((v k 648 2297) ≠ 1) → False := m2y21 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3026 (k : Nat) : ((v k 1296 4594) = 3) → ((v k 1296 4593) ≠ 0) → ((v k 648 2297) ≠ 0) → False := m2y30 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3027 (k : Nat) : ((v k 1296 4594) = 3) → ((v k 1296 4593) ≠ 1) → ((v k 648 2297) ≠ 1) → False := m2y31 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3028 (k : Nat) : ((v k 1296 4594) = 3) → ((v k 1296 4593) ≠ 2) → ((v k 648 2297) ≠ 2) → False := m2y32 (v k 1296 4593) (v k 648 2297) (eqAt k 216 4593)

private theorem l3029 (k : Nat) : ((v k 1296 4595) = 0) → ((v k 1296 4594) = 0) → False := monex00 (v k 1296 4594) (eqAt k 216 4594)

private theorem l3034 (k : Nat) : ((v k 1296 4595) = 2) → ((v k 1296 4594) ≠ 1) → False := money21 (v k 1296 4594) (eqAt k 216 4594)

private theorem l3036 (k : Nat) : ((v k 1296 4595) = 3) → ((v k 1296 4594) ≠ 0) → False := money30 (v k 1296 4594) (eqAt k 216 4594)

private theorem l3038 (k : Nat) : ((v k 1296 4595) = 3) → ((v k 1296 4594) ≠ 2) → False := money32 (v k 1296 4594) (eqAt k 216 4594)

private theorem l3040 (k : Nat) : ((v k 1296 4596) = 0) → ((v k 648 2298) = 0) → False := m23x01 (v k 1296 4595) (v k 648 2298) (v k 432 1532) (eqAt k 216 4595)

private theorem l3042 (k : Nat) : ((v k 1296 4596) = 1) → ((v k 1296 4595) = 1) → False := m23x10 (v k 1296 4595) (v k 648 2298) (v k 432 1532) (eqAt k 216 4595)

private theorem l3046 (k : Nat) : ((v k 1296 4596) = 2) → ((v k 1296 4595) = 2) → False := m23x20 (v k 1296 4595) (v k 648 2298) (v k 432 1532) (eqAt k 216 4595)

private theorem l3047 (k : Nat) : ((v k 1296 4596) = 2) → ((v k 648 2298) = 2) → False := m23x21 (v k 1296 4595) (v k 648 2298) (v k 432 1532) (eqAt k 216 4595)

private theorem l3048 (k : Nat) : ((v k 1296 4596) = 2) → ((v k 432 1532) = 2) → False := m23x22 (v k 1296 4595) (v k 648 2298) (v k 432 1532) (eqAt k 216 4595)

private theorem l3049 (k : Nat) : ((v k 1296 4596) = 2) → ((v k 1296 4595) ≠ 0) → ((v k 648 2298) ≠ 0) → ((v k 432 1532) ≠ 0) → False := m23y20 (v k 1296 4595) (v k 648 2298) (v k 432 1532) (eqAt k 216 4595)

private theorem l3050 (k : Nat) : ((v k 1296 4596) = 2) → ((v k 1296 4595) ≠ 1) → ((v k 648 2298) ≠ 1) → ((v k 432 1532) ≠ 1) → False := m23y21 (v k 1296 4595) (v k 648 2298) (v k 432 1532) (eqAt k 216 4595)

private theorem l3057 (k : Nat) (h : Excluded k) : ((v k 1296 4506) = 3) → False := h.1

private theorem l3058 (k : Nat) (h : Excluded k) : ((v k 1296 4524) = 3) → False := h.2.1

private theorem l3059 (k : Nat) (h : Excluded k) : ((v k 1296 4566) = 3) → False := h.2.2.1

private theorem l3060 (k : Nat) (h : Excluded k) : ((v k 1296 4578) = 3) → False := h.2.2.2.1

private theorem l3061 (k : Nat) (h : Excluded k) : ((v k 1296 4590) = 3) → False := h.2.2.2.2.1

private theorem l3062 (k : Nat) (h : Excluded k) : ((v k 1296 4596) = 3) → False := h.2.2.2.2.2

private theorem l3063 (k : Nat) : ((v k 1296 4595) = 3) → False := by
    intro a0
    have s3036 : (v k 1296 4594) = 0 := Classical.byContradiction (fun hw => l3036 k a0 hw)
    have s3038 : (v k 1296 4594) = 2 := Classical.byContradiction (fun hw => l3038 k a0 hw)
    exact l1228 k s3036 s3038

private theorem l3064 (k : Nat) : ((v k 1296 4593) = 3) → ((v k 1296 4594) = 2) → False := by
    intro a0 a1
    have s1222 : (v k 1296 4593) ≠ 0 := (fun hw => l1222 k hw a0)
    have s1224 : (v k 1296 4593) ≠ 1 := (fun hw => l1224 k hw a0)
    have s3022 : (v k 648 2297) = 0 := Classical.byContradiction (fun hw => l3022 k a1 s1222 hw)
    have s3023 : (v k 648 2297) = 1 := Classical.byContradiction (fun hw => l3023 k a1 s1224 hw)
    exact l1003 k s3022 s3023

private theorem l3065 (k : Nat) : ((v k 1296 4593) ≠ 1) → ((v k 1296 4594) = 2) → ((v k 1296 4595) ≠ 1) → ((v k 1296 4596) = 2) → False := by
    intro a0 a1 a2 a3
    have s3064 : (v k 1296 4593) ≠ 3 := (fun hw => l3064 k hw a1)
    have s3021 : (v k 648 2297) ≠ 2 := (fun hw => l3021 k a1 hw)
    have s3020 : (v k 1296 4593) ≠ 2 := (fun hw => l3020 k a1 hw)
    have s3047 : (v k 648 2298) ≠ 2 := (fun hw => l3047 k a3 hw)
    have s1219 : (v k 1296 4593) = 0 := Classical.byContradiction (fun hw => l1219 k hw a0 s3020 s3064)
    have s3023 : (v k 648 2297) = 1 := Classical.byContradiction (fun hw => l3023 k a1 a0 hw)
    have s3002 : (v k 432 1531) ≠ 0 := (fun hw => l3002 k s1219 hw)
    have s2653 : (v k 648 2296) = 0 := Classical.byContradiction (fun hw => l2653 k s3023 hw)
    have s2664 : (v k 648 2298) ≠ 1 := (fun hw => l2664 k hw s3023)
    have s2638 : (v k 324 1148) ≠ 0 := (fun hw => l2638 k s2653 hw)
    have s3050 : (v k 432 1532) = 1 := Classical.byContradiction (fun hw => l3050 k a3 a2 s2664 hw)
    have s2375 : (v k 216 766) = 0 := Classical.byContradiction (fun hw => l2375 k s3050 s3002 hw)
    have s542 : (v k 216 766) ≠ 2 := (fun hw => l542 k s2375 hw)
    have s1932 : (v k 108 383) ≠ 0 := (fun hw => l1932 k s2375 hw)
    have s2663 : (v k 648 2298) ≠ 0 := (fun hw => l2663 k hw s2375)
    have s2130 : (v k 324 1149) ≠ 2 := (fun hw => l2130 k hw s2638 s1932)
    have s1009 : (v k 648 2298) = 3 := Classical.byContradiction (fun hw => l1009 k s2663 s2664 s3047 hw)
    exact l2678 k s1009 s3021 s2130 s542

private theorem l3066 (k : Nat) : ((v k 1296 4586) = 2) → ((v k 1296 4587) = 3) → False := by
    intro a0 a1
    have s1179 : (v k 1296 4586) ≠ 0 := (fun hw => l1179 k hw a0)
    have s1181 : (v k 1296 4586) ≠ 1 := (fun hw => l1181 k hw a0)
    have s2956 : (v k 432 1529) = 0 := Classical.byContradiction (fun hw => l2956 k a1 s1179 hw)
    have s2957 : (v k 432 1529) = 1 := Classical.byContradiction (fun hw => l2957 k a1 s1181 hw)
    exact l800 k s2956 s2957

private theorem l3067 (k : Nat) : ((v k 432 1529) = 2) → False := by
    intro a0
    have s2337 : (v k 432 1528) = 0 := Classical.byContradiction (fun hw => l2337 k a0 hw)
    have s2338 : (v k 432 1528) = 1 := Classical.byContradiction (fun hw => l2338 k a0 hw)
    exact l793 k s2337 s2338

private theorem l3068 (k : Nat) : ((v k 1296 4587) = 3) → False := by
    intro a0
    have s3067 : (v k 432 1529) ≠ 2 := (fun hw => l3067 k hw)
    have s3066 : (v k 1296 4586) ≠ 2 := (fun hw => l3066 k hw a0)
    exact l2958 k a0 s3066 s3067

private theorem l3069 (k : Nat) : ((v k 1296 4585) = 3) → False := by
    intro a0
    have s2928 : (v k 1296 4584) = 0 := Classical.byContradiction (fun hw => l2928 k a0 hw)
    have s2930 : (v k 1296 4584) = 2 := Classical.byContradiction (fun hw => l2930 k a0 hw)
    exact l1165 k s2928 s2930

private theorem l3070 (k : Nat) : ((v k 1296 4577) = 3) → False := by
    intro a0
    have s2882 : (v k 1296 4576) = 0 := Classical.byContradiction (fun hw => l2882 k a0 hw)
    have s2884 : (v k 1296 4576) = 2 := Classical.byContradiction (fun hw => l2884 k a0 hw)
    exact l1137 k s2882 s2884

private theorem l3073 (k : Nat) : ((v k 1296 4565) = 3) → False := by
    intro a0
    have s2826 : (v k 1296 4564) = 0 := Classical.byContradiction (fun hw => l2826 k a0 hw)
    have s2828 : (v k 1296 4564) = 2 := Classical.byContradiction (fun hw => l2828 k a0 hw)
    exact l1102 k s2826 s2828

private theorem l3076 (k : Nat) : ((v k 1296 4523) = 3) → False := by
    intro a0
    have s2770 : (v k 1296 4522) = 0 := Classical.byContradiction (fun hw => l2770 k a0 hw)
    have s2772 : (v k 1296 4522) = 2 := Classical.byContradiction (fun hw => l2772 k a0 hw)
    exact l1067 k s2770 s2772

private theorem l3079 (k : Nat) : ((v k 1296 4505) = 3) → False := by
    intro a0
    have s2714 : (v k 1296 4504) = 0 := Classical.byContradiction (fun hw => l2714 k a0 hw)
    have s2716 : (v k 1296 4504) = 2 := Classical.byContradiction (fun hw => l2716 k a0 hw)
    exact l1032 k s2714 s2716

private theorem l3082 (k : Nat) : ((v k 216 759) ≠ 0) → ((v k 108 380) ≠ 0) → ((v k 216 760) ≠ 0) → False := by
    intro a0 a1 a2
    have s1855 : (v k 216 760) ≠ 1 := (fun hw => l1855 k hw a0 a1)
    have s1858 : (v k 216 760) ≠ 2 := (fun hw => l1858 k hw a0 a1)
    have s1862 : (v k 216 760) ≠ 3 := (fun hw => l1862 k hw a0 a1)
    exact l498 k a2 s1855 s1858 s1862

private theorem l3083 (k : Nat) : ((v k 324 1140) ≠ 0) → ((v k 324 1141) ≠ 0) → False := by
    intro a0 a1
    have s2021 : (v k 324 1141) ≠ 1 := (fun hw => l2021 k hw a0)
    have s2023 : (v k 324 1141) ≠ 2 := (fun hw => l2023 k hw a0)
    have s2026 : (v k 324 1141) ≠ 3 := (fun hw => l2026 k hw a0)
    exact l610 k a1 s2021 s2023 s2026

private theorem l3084 (k : Nat) : ((v k 648 2282) = 0) → False := by
    intro a0
    have s2525 : (v k 648 2281) ≠ 0 := (fun hw => l2525 k a0 hw)
    have s2526 : (v k 324 1141) ≠ 0 := (fun hw => l2526 k a0 hw)
    have s3083 : (v k 324 1140) = 0 := Classical.byContradiction (fun hw => l3083 k hw s2526)
    have s2498 : (v k 648 2280) ≠ 0 := (fun hw => l2498 k hw s3083)
    have s2517 : (v k 648 2281) ≠ 1 := (fun hw => l2517 k hw s2498)
    have s2519 : (v k 648 2281) ≠ 2 := (fun hw => l2519 k hw s2498)
    have s2522 : (v k 648 2281) ≠ 3 := (fun hw => l2522 k hw s2498)
    exact l911 k s2525 s2517 s2519 s2522

private theorem l3085 (k : Nat) : ((v k 72 252) ≠ 0) → ((v k 72 253) ≠ 0) → False := by
    intro a0 a1
    have s1467 : (v k 72 253) ≠ 1 := (fun hw => l1467 k hw a0)
    have s1469 : (v k 72 253) ≠ 2 := (fun hw => l1469 k hw a0)
    have s1472 : (v k 72 253) ≠ 3 := (fun hw => l1472 k hw a0)
    exact l211 k a1 s1467 s1469 s1472

private theorem l3086 (k : Nat) : ((v k 24 84) ≠ 0) → ((v k 24 85) ≠ 0) → False := by
    intro a0 a1
    have s1277 : (v k 24 85) ≠ 1 := (fun hw => l1277 k hw a0)
    have s1279 : (v k 24 85) ≠ 2 := (fun hw => l1279 k hw a0)
    have s1282 : (v k 24 85) ≠ 3 := (fun hw => l1282 k hw a0)
    exact l43 k a1 s1277 s1279 s1282

private theorem l3087 (k : Nat) : ((v k 24 85) ≠ 0) → ((v k 48 170) ≠ 2) → False := by
    intro a0 a1
    have s3086 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l3086 k hw a0)
    have s37 : (v k 24 84) ≠ 1 := (fun hw => l37 k s3086 hw)
    have s1306 : (v k 48 168) ≠ 0 := (fun hw => l1306 k hw s3086)
    have s1280 : (v k 24 85) ≠ 2 := (fun hw => l1280 k hw s37)
    have s1283 : (v k 24 85) ≠ 3 := (fun hw => l1283 k hw s37)
    have s1325 : (v k 48 169) ≠ 1 := (fun hw => l1325 k hw s1306)
    have s1327 : (v k 48 169) ≠ 2 := (fun hw => l1327 k hw s1306)
    have s1330 : (v k 48 169) ≠ 3 := (fun hw => l1330 k hw s1306)
    have s43 : (v k 24 85) = 1 := Classical.byContradiction (fun hw => l43 k a0 hw s1280 s1283)
    have s99 : (v k 48 169) = 0 := Classical.byContradiction (fun hw => l99 k hw s1325 s1327 s1330)
    have s1346 : (v k 48 170) ≠ 3 := (fun hw => l1346 k hw s1327 s1280)
    have s1336 : (v k 48 170) ≠ 1 := (fun hw => l1336 k hw s43)
    have s1333 : (v k 48 170) ≠ 0 := (fun hw => l1333 k hw s99)
    exact l106 k s1333 s1336 a1 s1346

private theorem l3088 (k : Nat) : ((v k 144 510) = 2) → ((v k 72 255) ≠ 1) → False := by
    intro a0 a1
    have s1709 : (v k 72 255) ≠ 2 := (fun hw => l1709 k a0 hw)
    have s1710 : (v k 48 170) ≠ 2 := (fun hw => l1710 k a0 hw)
    have s3087 : (v k 24 85) = 0 := Classical.byContradiction (fun hw => l3087 k hw s1710)
    have s44 : (v k 24 85) ≠ 1 := (fun hw => l44 k s3087 hw)
    have s45 : (v k 24 85) ≠ 2 := (fun hw => l45 k s3087 hw)
    have s1490 : (v k 72 255) ≠ 0 := (fun hw => l1490 k hw s3087)
    have s225 : (v k 72 255) = 3 := Classical.byContradiction (fun hw => l225 k s1490 a1 s1709 hw)
    have s1501 : (v k 72 254) = 1 := Classical.byContradiction (fun hw => l1501 k s225 hw s44)
    have s1502 : (v k 72 254) = 2 := Classical.byContradiction (fun hw => l1502 k s225 hw s45)
    exact l222 k s1501 s1502

private theorem l3089 (k : Nat) : ((v k 1296 4587) ≠ 0) → ((v k 1296 4589) ≠ 1) → ((v k 648 2294) ≠ 0) → False := by
    intro a0 a1 a2
    have s2963 : (v k 1296 4588) ≠ 1 := (fun hw => l2963 k hw a0 a2)
    have s2966 : (v k 1296 4588) ≠ 2 := (fun hw => l2966 k hw a0 a2)
    have s2970 : (v k 1296 4588) ≠ 3 := (fun hw => l2970 k hw a0 a2)
    have s1191 : (v k 1296 4588) = 0 := Classical.byContradiction (fun hw => l1191 k hw s2963 s2966 s2970)
    have s2978 : (v k 1296 4589) ≠ 2 := (fun hw => l2978 k hw s2963)
    have s2981 : (v k 1296 4589) ≠ 3 := (fun hw => l2981 k hw s2963)
    have s2973 : (v k 1296 4589) ≠ 0 := (fun hw => l2973 k hw s1191)
    exact l1198 k s2973 a1 s2978 s2981

private theorem l3090 (k : Nat) : ((v k 432 1529) ≠ 0) → ((v k 432 1530) = 2) → ((v k 216 765) = 1) → False := by
    intro a0 a1 a2
    have s3067 : (v k 432 1529) ≠ 2 := (fun hw => l3067 k hw)
    have s534 : (v k 216 765) ≠ 0 := (fun hw => l534 k hw a2)
    have s2353 : (v k 144 510) = 0 := Classical.byContradiction (fun hw => l2353 k a1 a0 s534 hw)
    have s1702 : (v k 72 255) ≠ 0 := (fun hw => l1702 k s2353 hw)
    have s1921 : (v k 216 764) = 0 := Classical.byContradiction (fun hw => l1921 k a2 hw s1702)
    have s2320 : (v k 432 1528) ≠ 0 := (fun hw => l2320 k hw s1921)
    have s2335 : (v k 432 1529) ≠ 1 := (fun hw => l2335 k hw s2320)
    have s2340 : (v k 432 1529) ≠ 3 := (fun hw => l2340 k hw s2320)
    exact l799 k a0 s2335 s3067 s2340

private theorem l3094 (k : Nat) : ((v k 24 85) = 1) → ((v k 72 255) ≠ 0) → ((v k 72 255) ≠ 1) → False := by
    intro a0 a1 a2
    have s44 : (v k 24 85) ≠ 0 := (fun hw => l44 k hw a0)
    have s1277 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l1277 k a0 hw)
    have s1449 : (v k 72 252) ≠ 0 := (fun hw => l1449 k hw s1277)
    have s3085 : (v k 72 253) = 0 := Classical.byContradiction (fun hw => l3085 k s1449 hw)
    have s1475 : (v k 72 254) ≠ 0 := (fun hw => l1475 k hw s3085)
    have s1496 : (v k 72 255) ≠ 2 := (fun hw => l1496 k hw s1475 s44)
    have s1500 : (v k 72 255) ≠ 3 := (fun hw => l1500 k hw s1475 s44)
    exact l225 k a1 a2 s1496 s1500

private theorem l3095 (k : Nat) : ((v k 72 254) ≠ 1) → ((v k 72 255) ≠ 0) → ((v k 72 255) ≠ 1) → False := by
    intro a0 a1 a2
    have s3094 : (v k 24 85) ≠ 1 := (fun hw => l3094 k hw a1 a2)
    have s1497 : (v k 72 255) ≠ 2 := (fun hw => l1497 k hw a0 s3094)
    have s1501 : (v k 72 255) ≠ 3 := (fun hw => l1501 k hw a0 s3094)
    exact l225 k a1 a2 s1497 s1501

private theorem l3096 (k : Nat) (h : Excluded k) : ((v k 216 763) ≠ 3) → ((v k 216 763) ≠ 0) → ((v k 216 763) ≠ 2) → False := by
    intro a0 a1 a2
    have s3060 : (v k 1296 4578) ≠ 3 := (fun hw => l3060 k h hw)
    have s3070 : (v k 1296 4577) ≠ 3 := (fun hw => l3070 k hw)
    have s519 : (v k 216 763) = 1 := Classical.byContradiction (fun hw => l519 k a1 hw a2 a0)
    have s1895 : (v k 216 762) = 0 := Classical.byContradiction (fun hw => l1895 k s519 hw)
    have s2294 : (v k 432 1526) ≠ 1 := (fun hw => l2294 k hw s519)
    have s2598 : (v k 648 2289) ≠ 1 := (fun hw => l2598 k hw s519)
    have s2264 : (v k 432 1524) ≠ 0 := (fun hw => l2264 k hw s1895)
    have s2555 : (v k 648 2286) ≠ 0 := (fun hw => l2555 k hw s1895)
    have s2283 : (v k 432 1525) ≠ 1 := (fun hw => l2283 k hw s2264)
    have s2285 : (v k 432 1525) ≠ 2 := (fun hw => l2285 k hw s2264)
    have s2288 : (v k 432 1525) ≠ 3 := (fun hw => l2288 k hw s2264)
    have s2573 : (v k 648 2287) ≠ 1 := (fun hw => l2573 k hw s2555)
    have s2575 : (v k 648 2287) ≠ 2 := (fun hw => l2575 k hw s2555)
    have s2578 : (v k 648 2287) ≠ 3 := (fun hw => l2578 k hw s2555)
    have s2304 : (v k 432 1526) ≠ 3 := (fun hw => l2304 k hw s2285 a2)
    have s771 : (v k 432 1525) = 0 := Classical.byContradiction (fun hw => l771 k hw s2283 s2285 s2288)
    have s946 : (v k 648 2287) = 0 := Classical.byContradiction (fun hw => l946 k hw s2573 s2575 s2578)
    have s2291 : (v k 432 1526) ≠ 0 := (fun hw => l2291 k hw s771)
    have s2848 : (v k 1296 4575) ≠ 0 := (fun hw => l2848 k hw s771)
    have s2581 : (v k 648 2288) ≠ 0 := (fun hw => l2581 k hw s946)
    have s778 : (v k 432 1526) = 2 := Classical.byContradiction (fun hw => l778 k s2291 s2294 hw s2304)
    have s2865 : (v k 1296 4576) ≠ 1 := (fun hw => l2865 k hw s2848 s2581)
    have s2872 : (v k 1296 4576) ≠ 3 := (fun hw => l2872 k hw s2848 s2581)
    have s2868 : (v k 1296 4576) ≠ 2 := (fun hw => l2868 k hw s2848 s2581)
    have s2602 : (v k 648 2289) ≠ 2 := (fun hw => l2602 k hw s2581 a1)
    have s2606 : (v k 648 2289) ≠ 3 := (fun hw => l2606 k hw s2581 a1)
    have s2894 : (v k 1296 4578) ≠ 2 := (fun hw => l2894 k hw s778)
    have s2880 : (v k 1296 4577) ≠ 2 := (fun hw => l2880 k hw s2865)
    have s1135 : (v k 1296 4576) = 0 := Classical.byContradiction (fun hw => l1135 k hw s2865 s2868 s2872)
    have s960 : (v k 648 2289) = 0 := Classical.byContradiction (fun hw => l960 k hw s2598 s2602 s2606)
    have s2875 : (v k 1296 4577) ≠ 0 := (fun hw => l2875 k hw s1135)
    have s2886 : (v k 1296 4578) ≠ 0 := (fun hw => l2886 k hw s960)
    have s1142 : (v k 1296 4577) = 1 := Classical.byContradiction (fun hw => l1142 k s2875 hw s2880 s3070)
    have s1149 : (v k 1296 4578) = 1 := Classical.byContradiction (fun hw => l1149 k s2886 hw s2894 s3060)
    exact l2888 k s1149 s1142

private theorem l3097 (k : Nat) (h : Excluded k) : ((v k 72 255) ≠ 0) → ((v k 216 765) = 1) → False := by
    intro a0 a1
    have s1920 : (v k 72 255) ≠ 1 := (fun hw => l1920 k a1 hw)
    have s1921 : (v k 216 764) = 0 := Classical.byContradiction (fun hw => l1921 k a1 hw a0)
    have s1903 : (v k 216 763) ≠ 0 := (fun hw => l1903 k s1921 hw)
    have s3095 : (v k 72 254) = 1 := Classical.byContradiction (fun hw => l3095 k hw a0 s1920)
    have s1880 : (v k 216 762) ≠ 1 := (fun hw => l1880 k hw s3095)
    have s1898 : (v k 216 763) ≠ 2 := (fun hw => l1898 k hw s1880)
    have s1901 : (v k 216 763) ≠ 3 := (fun hw => l1901 k hw s1880)
    exact l3096 k h s1901 s1903 s1898

private theorem l3098 (k : Nat) : ((v k 216 763) = 3) → False := by
    intro a0
    have s1900 : (v k 216 762) = 0 := Classical.byContradiction (fun hw => l1900 k a0 hw)
    have s1902 : (v k 216 762) = 2 := Classical.byContradiction (fun hw => l1902 k a0 hw)
    exact l514 k s1900 s1902

private theorem l3099 (k : Nat) : ((v k 216 763) = 2) → False := by
    intro a0
    have s1897 : (v k 216 762) = 0 := Classical.byContradiction (fun hw => l1897 k a0 hw)
    have s1898 : (v k 216 762) = 1 := Classical.byContradiction (fun hw => l1898 k a0 hw)
    exact l513 k s1897 s1898

private theorem l3100 (k : Nat) (h : Excluded k) : ((v k 216 763) ≠ 0) → False := by
    intro a0
    have s3099 : (v k 216 763) ≠ 2 := (fun hw => l3099 k hw)
    have s3098 : (v k 216 763) ≠ 3 := (fun hw => l3098 k hw)
    exact l3096 k h s3098 a0 s3099

private theorem l3102 (k : Nat) (h : Excluded k) : ((v k 216 762) = 0) → False := by
    intro a0
    have s3100 : (v k 216 763) = 0 := Classical.byContradiction (fun hw => l3100 k h hw)
    exact l1893 k s3100 a0

private theorem l3103 (k : Nat) (h : Excluded k) : ((v k 216 764) = 0) → False := by
    intro a0
    have s3100 : (v k 216 763) = 0 := Classical.byContradiction (fun hw => l3100 k h hw)
    exact l1903 k a0 s3100

private theorem l3105 (k : Nat) : ((v k 72 254) = 3) → ((v k 72 252) ≠ 0) → False := by
    intro a0 a1
    have s1469 : (v k 72 253) ≠ 2 := (fun hw => l1469 k hw a1)
    have s1467 : (v k 72 253) ≠ 1 := (fun hw => l1467 k hw a1)
    have s1487 : (v k 36 127) = 1 := Classical.byContradiction (fun hw => l1487 k a0 s1467 hw)
    have s1488 : (v k 36 127) = 2 := Classical.byContradiction (fun hw => l1488 k a0 s1469 hw)
    exact l82 k s1487 s1488

private theorem l3106 (k : Nat) (h : Excluded k) : ((v k 108 380) ≠ 0) → ((v k 24 85) ≠ 0) → False := by
    intro a0 a1
    have s3084 : (v k 648 2282) ≠ 0 := (fun hw => l3084 k hw)
    have s3059 : (v k 1296 4566) ≠ 3 := (fun hw => l3059 k h hw)
    have s3073 : (v k 1296 4565) ≠ 3 := (fun hw => l3073 k hw)
    have s3086 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l3086 k hw a1)
    have s1449 : (v k 72 252) ≠ 0 := (fun hw => l1449 k hw s3086)
    have s3085 : (v k 72 253) = 0 := Classical.byContradiction (fun hw => l3085 k s1449 hw)
    have s1838 : (v k 216 759) ≠ 0 := (fun hw => l1838 k hw s3085)
    have s3087 : (v k 48 170) = 2 := Classical.byContradiction (fun hw => l3087 k a1 hw)
    have s1340 : (v k 48 169) = 0 := Classical.byContradiction (fun hw => l1340 k s3087 hw a1)
    have s1664 : (v k 144 507) ≠ 0 := (fun hw => l1664 k hw s1340)
    have s1855 : (v k 216 760) ≠ 1 := (fun hw => l1855 k hw s1838 a0)
    have s3082 : (v k 216 760) = 0 := Classical.byContradiction (fun hw => l3082 k s1838 a0 hw)
    have s1870 : (v k 216 761) ≠ 2 := (fun hw => l1870 k hw s1855)
    have s1873 : (v k 216 761) ≠ 3 := (fun hw => l1873 k hw s1855)
    have s1865 : (v k 216 761) ≠ 0 := (fun hw => l1865 k hw s3082)
    have s2222 : (v k 432 1520) ≠ 0 := (fun hw => l2222 k hw s3082)
    have s2543 : (v k 648 2283) ≠ 1 := (fun hw => l2543 k hw s3084 s1865)
    have s2546 : (v k 648 2283) ≠ 2 := (fun hw => l2546 k hw s3084 s1865)
    have s2550 : (v k 648 2283) ≠ 3 := (fun hw => l2550 k hw s3084 s1865)
    have s505 : (v k 216 761) = 1 := Classical.byContradiction (fun hw => l505 k s1865 hw s1870 s1873)
    have s2239 : (v k 432 1521) ≠ 1 := (fun hw => l2239 k hw s2222 s1664)
    have s2242 : (v k 432 1521) ≠ 2 := (fun hw => l2242 k hw s2222 s1664)
    have s2246 : (v k 432 1521) ≠ 3 := (fun hw => l2246 k hw s2222 s1664)
    have s925 : (v k 648 2283) = 0 := Classical.byContradiction (fun hw => l925 k hw s2543 s2546 s2550)
    have s2252 : (v k 432 1522) ≠ 1 := (fun hw => l2252 k hw s505)
    have s2262 : (v k 432 1522) ≠ 3 := (fun hw => l2262 k hw s2242 s1870)
    have s743 : (v k 432 1521) = 0 := Classical.byContradiction (fun hw => l743 k hw s2239 s2242 s2246)
    have s2830 : (v k 1296 4566) ≠ 0 := (fun hw => l2830 k hw s925)
    have s2249 : (v k 432 1522) ≠ 0 := (fun hw => l2249 k hw s743)
    have s2792 : (v k 1296 4563) ≠ 0 := (fun hw => l2792 k hw s743)
    have s750 : (v k 432 1522) = 2 := Classical.byContradiction (fun hw => l750 k s2249 s2252 hw s2262)
    have s2809 : (v k 1296 4564) ≠ 1 := (fun hw => l2809 k hw s2792 s3084)
    have s2812 : (v k 1296 4564) ≠ 2 := (fun hw => l2812 k hw s2792 s3084)
    have s2816 : (v k 1296 4564) ≠ 3 := (fun hw => l2816 k hw s2792 s3084)
    have s2838 : (v k 1296 4566) ≠ 2 := (fun hw => l2838 k hw s750)
    have s2824 : (v k 1296 4565) ≠ 2 := (fun hw => l2824 k hw s2809)
    have s1100 : (v k 1296 4564) = 0 := Classical.byContradiction (fun hw => l1100 k hw s2809 s2812 s2816)
    have s1114 : (v k 1296 4566) = 1 := Classical.byContradiction (fun hw => l1114 k s2830 hw s2838 s3059)
    have s2819 : (v k 1296 4565) ≠ 0 := (fun hw => l2819 k hw s1100)
    have s2832 : (v k 1296 4565) ≠ 1 := (fun hw => l2832 k s1114 hw)
    exact l1107 k s2819 s2832 s2824 s3073

private theorem l3107 (k : Nat) (h : Excluded k) : ((v k 648 2298) = 3) → ((v k 1296 4594) = 2) → ((v k 1296 4595) ≠ 1) → ((v k 1296 4596) = 2) → False := by
    intro a0 a1 a2 a3
    have s3067 : (v k 432 1529) ≠ 2 := (fun hw => l3067 k hw)
    have s3061 : (v k 1296 4590) ≠ 3 := (fun hw => l3061 k h hw)
    have s3065 : (v k 1296 4593) = 1 := Classical.byContradiction (fun hw => l3065 k hw a1 a2 a3)
    have s1220 : (v k 1296 4593) ≠ 0 := (fun hw => l1220 k hw s3065)
    have s3022 : (v k 648 2297) = 0 := Classical.byContradiction (fun hw => l3022 k a1 s1220 hw)
    have s2651 : (v k 648 2296) ≠ 0 := (fun hw => l2651 k s3022 hw)
    have s1003 : (v k 648 2297) ≠ 1 := (fun hw => l1003 k s3022 hw)
    have s3021 : (v k 648 2297) ≠ 2 := (fun hw => l3021 k a1 hw)
    have s1014 : (v k 648 2298) ≠ 1 := (fun hw => l1014 k hw a0)
    have s3050 : (v k 432 1532) = 1 := Classical.byContradiction (fun hw => l3050 k a3 a2 s1014 hw)
    have s2374 : (v k 216 766) ≠ 1 := (fun hw => l2374 k s3050 hw)
    have s2677 : (v k 324 1149) = 1 := Classical.byContradiction (fun hw => l2677 k a0 s1003 hw s2374)
    have s670 : (v k 324 1149) ≠ 2 := (fun hw => l670 k s2677 hw)
    have s2125 : (v k 324 1148) ≠ 1 := (fun hw => l2125 k s2677 hw)
    have s2126 : (v k 108 383) ≠ 1 := (fun hw => l2126 k s2677 hw)
    have s2678 : (v k 216 766) = 2 := Classical.byContradiction (fun hw => l2678 k a0 s3021 s670 hw)
    have s542 : (v k 216 766) ≠ 0 := (fun hw => l542 k hw s2678)
    have s1936 : (v k 216 765) ≠ 2 := (fun hw => l1936 k s2678 hw)
    have s1939 : (v k 216 765) = 1 := Classical.byContradiction (fun hw => l1939 k s2678 hw s2126)
    have s2375 : (v k 432 1531) = 0 := Classical.byContradiction (fun hw => l2375 k s3050 hw s542)
    have s1920 : (v k 72 255) ≠ 1 := (fun hw => l1920 k s1939 hw)
    have s2347 : (v k 432 1530) ≠ 1 := (fun hw => l2347 k hw s1939)
    have s2626 : (v k 648 2295) ≠ 1 := (fun hw => l2626 k hw s1939)
    have s2361 : (v k 432 1530) ≠ 0 := (fun hw => l2361 k s2375 hw)
    have s2645 : (v k 648 2296) ≠ 2 := (fun hw => l2645 k hw s2626 s2125)
    have s2649 : (v k 648 2296) ≠ 3 := (fun hw => l2649 k hw s2626 s2125)
    have s995 : (v k 648 2296) = 1 := Classical.byContradiction (fun hw => l995 k s2651 hw s2645 s2649)
    have s3088 : (v k 144 510) ≠ 2 := (fun hw => l3088 k hw s1920)
    have s2360 : (v k 432 1530) ≠ 3 := (fun hw => l2360 k hw s3067 s1936 s3088)
    have s806 : (v k 432 1530) = 2 := Classical.byContradiction (fun hw => l806 k s2361 s2347 hw s2360)
    have s2992 : (v k 1296 4590) ≠ 2 := (fun hw => l2992 k hw s806)
    have s3090 : (v k 432 1529) = 0 := Classical.byContradiction (fun hw => l3090 k hw s806 s1939)
    have s2946 : (v k 1296 4587) ≠ 0 := (fun hw => l2946 k hw s3090)
    have s3097 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l3097 k h hw s1939)
    have s1490 : (v k 24 85) ≠ 0 := (fun hw => l1490 k s3097 hw)
    have s3106 : (v k 108 380) = 0 := Classical.byContradiction (fun hw => l3106 k h hw s1490)
    have s1625 : (v k 108 381) ≠ 0 := (fun hw => l1625 k hw s3106)
    have s2003 : (v k 324 1140) ≠ 0 := (fun hw => l2003 k hw s3106)
    have s3083 : (v k 324 1141) = 0 := Classical.byContradiction (fun hw => l3083 k s2003 hw)
    have s2029 : (v k 324 1142) ≠ 0 := (fun hw => l2029 k hw s3083)
    have s2047 : (v k 324 1143) ≠ 1 := (fun hw => l2047 k hw s2029 s1625)
    have s2050 : (v k 324 1143) ≠ 2 := (fun hw => l2050 k hw s2029 s1625)
    have s2054 : (v k 324 1143) ≠ 3 := (fun hw => l2054 k hw s2029 s1625)
    have s624 : (v k 324 1143) = 0 := Classical.byContradiction (fun hw => l624 k hw s2047 s2050 s2054)
    have s2057 : (v k 324 1144) ≠ 0 := (fun hw => l2057 k hw s624)
    have s2073 : (v k 324 1145) ≠ 1 := (fun hw => l2073 k hw s2057)
    have s2075 : (v k 324 1145) ≠ 2 := (fun hw => l2075 k hw s2057)
    have s2078 : (v k 324 1145) ≠ 3 := (fun hw => l2078 k hw s2057)
    have s638 : (v k 324 1145) = 0 := Classical.byContradiction (fun hw => l638 k hw s2073 s2075 s2078)
    have s2081 : (v k 324 1146) ≠ 0 := (fun hw => l2081 k hw s638)
    have s2101 : (v k 324 1147) ≠ 1 := (fun hw => l2101 k hw s2081)
    have s2103 : (v k 324 1147) ≠ 2 := (fun hw => l2103 k hw s2081)
    have s2106 : (v k 324 1147) ≠ 3 := (fun hw => l2106 k hw s2081)
    have s652 : (v k 324 1147) = 0 := Classical.byContradiction (fun hw => l652 k hw s2101 s2103 s2106)
    have s2109 : (v k 324 1148) ≠ 0 := (fun hw => l2109 k hw s652)
    have s2610 : (v k 648 2294) ≠ 0 := (fun hw => l2610 k hw s652)
    have s2641 : (v k 648 2295) = 0 := Classical.byContradiction (fun hw => l2641 k s995 hw s2109)
    have s3089 : (v k 1296 4589) = 1 := Classical.byContradiction (fun hw => l3089 k s2946 hw s2610)
    have s2984 : (v k 1296 4590) ≠ 0 := (fun hw => l2984 k hw s2641)
    have s2986 : (v k 1296 4590) ≠ 1 := (fun hw => l2986 k hw s3089)
    exact l1205 k s2984 s2986 s2992 s3061

private theorem l3108 (k : Nat) (h : Excluded k) : ((v k 432 1526) = 0) → False := by
    intro a0
    have s3100 : (v k 216 763) = 0 := Classical.byContradiction (fun hw => l3100 k h hw)
    exact l2292 k a0 s3100

private theorem l3109 (k : Nat) (h : Excluded k) : ((v k 72 255) = 0) → ((v k 216 766) ≠ 1) → False := by
    intro a0 a1
    have s3108 : (v k 432 1526) ≠ 0 := (fun hw => l3108 k h hw)
    have s3067 : (v k 432 1529) ≠ 2 := (fun hw => l3067 k hw)
    have s3061 : (v k 1296 4590) ≠ 3 := (fun hw => l3061 k h hw)
    have s226 : (v k 72 255) ≠ 1 := (fun hw => l226 k a0 hw)
    have s1489 : (v k 72 254) ≠ 0 := (fun hw => l1489 k a0 hw)
    have s1490 : (v k 24 85) ≠ 0 := (fun hw => l1490 k a0 hw)
    have s1702 : (v k 144 510) ≠ 0 := (fun hw => l1702 k hw a0)
    have s1918 : (v k 216 765) ≠ 0 := (fun hw => l1918 k hw a0)
    have s3088 : (v k 144 510) ≠ 2 := (fun hw => l3088 k hw s226)
    have s3087 : (v k 48 170) = 2 := Classical.byContradiction (fun hw => l3087 k s1490 hw)
    have s3106 : (v k 108 380) = 0 := Classical.byContradiction (fun hw => l3106 k h hw s1490)
    have s1340 : (v k 48 169) = 0 := Classical.byContradiction (fun hw => l1340 k s3087 hw s1490)
    have s1612 : (v k 54 190) ≠ 0 := (fun hw => l1612 k s3106 hw)
    have s1625 : (v k 108 381) ≠ 0 := (fun hw => l1625 k hw s3106)
    have s2003 : (v k 324 1140) ≠ 0 := (fun hw => l2003 k hw s3106)
    have s1664 : (v k 144 507) ≠ 0 := (fun hw => l1664 k hw s1340)
    have s1359 : (v k 54 191) ≠ 1 := (fun hw => l1359 k hw s1612)
    have s1361 : (v k 54 191) ≠ 2 := (fun hw => l1361 k hw s1612)
    have s1364 : (v k 54 191) ≠ 3 := (fun hw => l1364 k hw s1612)
    have s3083 : (v k 324 1141) = 0 := Classical.byContradiction (fun hw => l3083 k s2003 hw)
    have s1681 : (v k 144 508) ≠ 1 := (fun hw => l1681 k hw s1664 s1489)
    have s1684 : (v k 144 508) ≠ 2 := (fun hw => l1684 k hw s1664 s1489)
    have s1688 : (v k 144 508) ≠ 3 := (fun hw => l1688 k hw s1664 s1489)
    have s148 : (v k 54 191) = 0 := Classical.byContradiction (fun hw => l148 k hw s1359 s1361 s1364)
    have s2029 : (v k 324 1142) ≠ 0 := (fun hw => l2029 k hw s3083)
    have s1696 : (v k 144 509) ≠ 2 := (fun hw => l1696 k hw s1681)
    have s1699 : (v k 144 509) ≠ 3 := (fun hw => l1699 k hw s1681)
    have s351 : (v k 144 508) = 0 := Classical.byContradiction (fun hw => l351 k hw s1681 s1684 s1688)
    have s1640 : (v k 108 382) ≠ 0 := (fun hw => l1640 k hw s148)
    have s2047 : (v k 324 1143) ≠ 1 := (fun hw => l2047 k hw s2029 s1625)
    have s2050 : (v k 324 1143) ≠ 2 := (fun hw => l2050 k hw s2029 s1625)
    have s2054 : (v k 324 1143) ≠ 3 := (fun hw => l2054 k hw s2029 s1625)
    have s1691 : (v k 144 509) ≠ 0 := (fun hw => l1691 k hw s351)
    have s1655 : (v k 108 383) ≠ 1 := (fun hw => l1655 k hw s1640)
    have s1657 : (v k 108 383) ≠ 2 := (fun hw => l1657 k hw s1640)
    have s1660 : (v k 108 383) ≠ 3 := (fun hw => l1660 k hw s1640)
    have s624 : (v k 324 1143) = 0 := Classical.byContradiction (fun hw => l624 k hw s2047 s2050 s2054)
    have s358 : (v k 144 509) = 1 := Classical.byContradiction (fun hw => l358 k s1691 hw s1696 s1699)
    have s2309 : (v k 432 1527) ≠ 1 := (fun hw => l2309 k hw s3108 s1691)
    have s2312 : (v k 432 1527) ≠ 2 := (fun hw => l2312 k hw s3108 s1691)
    have s2316 : (v k 432 1527) ≠ 3 := (fun hw => l2316 k hw s3108 s1691)
    have s316 : (v k 108 383) = 0 := Classical.byContradiction (fun hw => l316 k hw s1655 s1657 s1660)
    have s2057 : (v k 324 1144) ≠ 0 := (fun hw => l2057 k hw s624)
    have s1704 : (v k 144 510) ≠ 1 := (fun hw => l1704 k hw s358)
    have s785 : (v k 432 1527) = 0 := Classical.byContradiction (fun hw => l785 k hw s2309 s2312 s2316)
    have s1932 : (v k 216 766) ≠ 0 := (fun hw => l1932 k hw s316)
    have s2073 : (v k 324 1145) ≠ 1 := (fun hw => l2073 k hw s2057)
    have s2075 : (v k 324 1145) ≠ 2 := (fun hw => l2075 k hw s2057)
    have s2078 : (v k 324 1145) ≠ 3 := (fun hw => l2078 k hw s2057)
    have s365 : (v k 144 510) = 3 := Classical.byContradiction (fun hw => l365 k s1702 s1704 s3088 hw)
    have s2319 : (v k 432 1528) ≠ 0 := (fun hw => l2319 k hw s785)
    have s638 : (v k 324 1145) = 0 := Classical.byContradiction (fun hw => l638 k hw s2073 s2075 s2078)
    have s2357 : (v k 432 1530) ≠ 3 := (fun hw => l2357 k hw s365)
    have s2335 : (v k 432 1529) ≠ 1 := (fun hw => l2335 k hw s2319)
    have s2340 : (v k 432 1529) ≠ 3 := (fun hw => l2340 k hw s2319)
    have s2081 : (v k 324 1146) ≠ 0 := (fun hw => l2081 k hw s638)
    have s799 : (v k 432 1529) = 0 := Classical.byContradiction (fun hw => l799 k hw s2335 s3067 s2340)
    have s2101 : (v k 324 1147) ≠ 1 := (fun hw => l2101 k hw s2081)
    have s2103 : (v k 324 1147) ≠ 2 := (fun hw => l2103 k hw s2081)
    have s2106 : (v k 324 1147) ≠ 3 := (fun hw => l2106 k hw s2081)
    have s2343 : (v k 432 1530) ≠ 0 := (fun hw => l2343 k hw s799)
    have s2946 : (v k 1296 4587) ≠ 0 := (fun hw => l2946 k hw s799)
    have s652 : (v k 324 1147) = 0 := Classical.byContradiction (fun hw => l652 k hw s2101 s2103 s2106)
    have s2610 : (v k 648 2294) ≠ 0 := (fun hw => l2610 k hw s652)
    have s2627 : (v k 648 2295) ≠ 1 := (fun hw => l2627 k hw s2610 s1918)
    have s2630 : (v k 648 2295) ≠ 2 := (fun hw => l2630 k hw s2610 s1918)
    have s2634 : (v k 648 2295) ≠ 3 := (fun hw => l2634 k hw s2610 s1918)
    have s3089 : (v k 1296 4589) = 1 := Classical.byContradiction (fun hw => l3089 k s2946 hw s2610)
    have s988 : (v k 648 2295) = 0 := Classical.byContradiction (fun hw => l988 k hw s2627 s2630 s2634)
    have s2986 : (v k 1296 4590) ≠ 1 := (fun hw => l2986 k hw s3089)
    have s2984 : (v k 1296 4590) ≠ 0 := (fun hw => l2984 k hw s988)
    have s1205 : (v k 1296 4590) = 2 := Classical.byContradiction (fun hw => l1205 k s2984 s2986 hw s3061)
    have s2992 : (v k 432 1530) ≠ 2 := (fun hw => l2992 k s1205 hw)
    have s806 : (v k 432 1530) = 1 := Classical.byContradiction (fun hw => l806 k s2343 hw s2992 s2357)
    have s2347 : (v k 216 765) ≠ 1 := (fun hw => l2347 k s806 hw)
    have s1939 : (v k 216 766) ≠ 2 := (fun hw => l1939 k hw s2347 s1655)
    have s1943 : (v k 216 766) ≠ 3 := (fun hw => l1943 k hw s2347 s1655)
    exact l540 k s1932 a1 s1939 s1943

private theorem l3112 (k : Nat) (h : Excluded k) : ((v k 108 380) = 0) → ((v k 36 127) ≠ 1) → ((v k 216 766) ≠ 1) → False := by
    intro a0 a1 a2
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s3109 : (v k 72 255) ≠ 0 := (fun hw => l3109 k h hw a2)
    have s1921 : (v k 216 765) ≠ 1 := (fun hw => l1921 k hw s3103 s3109)
    have s1924 : (v k 216 765) ≠ 2 := (fun hw => l1924 k hw s3103 s3109)
    have s1928 : (v k 216 765) ≠ 3 := (fun hw => l1928 k hw s3103 s3109)
    have s533 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l533 k hw s1921 s1924 s1928)
    have s1931 : (v k 216 766) ≠ 0 := (fun hw => l1931 k hw s533)
    have s296 : (v k 108 380) ≠ 1 := (fun hw => l296 k a0 hw)
    have s1612 : (v k 54 190) ≠ 0 := (fun hw => l1612 k a0 hw)
    have s1625 : (v k 108 381) ≠ 0 := (fun hw => l1625 k hw a0)
    have s1633 : (v k 108 381) ≠ 2 := (fun hw => l1633 k hw s296 a1)
    have s1637 : (v k 108 381) ≠ 3 := (fun hw => l1637 k hw s296 a1)
    have s1359 : (v k 54 191) ≠ 1 := (fun hw => l1359 k hw s1612)
    have s1361 : (v k 54 191) ≠ 2 := (fun hw => l1361 k hw s1612)
    have s1364 : (v k 54 191) ≠ 3 := (fun hw => l1364 k hw s1612)
    have s302 : (v k 108 381) = 1 := Classical.byContradiction (fun hw => l302 k s1625 hw s1633 s1637)
    have s148 : (v k 54 191) = 0 := Classical.byContradiction (fun hw => l148 k hw s1359 s1361 s1364)
    have s1641 : (v k 108 382) ≠ 1 := (fun hw => l1641 k hw s302)
    have s1640 : (v k 108 382) ≠ 0 := (fun hw => l1640 k hw s148)
    have s1658 : (v k 108 383) ≠ 2 := (fun hw => l1658 k hw s1641)
    have s1655 : (v k 108 383) ≠ 1 := (fun hw => l1655 k hw s1640)
    have s1944 : (v k 216 766) ≠ 3 := (fun hw => l1944 k hw s1924 s1658)
    have s1939 : (v k 216 766) ≠ 2 := (fun hw => l1939 k hw s1921 s1655)
    exact l540 k s1931 a2 s1939 s1944

private theorem l3113 (k : Nat) (h : Excluded k) : ((v k 216 766) = 3) → ((v k 72 255) ≠ 0) → False := by
    intro a0 a1
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s1924 : (v k 216 765) ≠ 2 := (fun hw => l1924 k hw s3103 a1)
    have s1921 : (v k 216 765) ≠ 1 := (fun hw => l1921 k hw s3103 a1)
    have s1943 : (v k 108 383) = 1 := Classical.byContradiction (fun hw => l1943 k a0 s1921 hw)
    have s1944 : (v k 108 383) = 2 := Classical.byContradiction (fun hw => l1944 k a0 s1924 hw)
    exact l320 k s1943 s1944

private theorem l3114 (k : Nat) (h : Excluded k) : ((v k 1296 4594) = 2) → ((v k 1296 4595) ≠ 1) → ((v k 1296 4596) = 2) → False := by
    intro a0 a1 a2
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s3047 : (v k 648 2298) ≠ 2 := (fun hw => l3047 k a2 hw)
    have s3065 : (v k 1296 4593) = 1 := Classical.byContradiction (fun hw => l3065 k hw a0 a1 a2)
    have s1220 : (v k 1296 4593) ≠ 0 := (fun hw => l1220 k hw s3065)
    have s3022 : (v k 648 2297) = 0 := Classical.byContradiction (fun hw => l3022 k a0 s1220 hw)
    have s2651 : (v k 648 2296) ≠ 0 := (fun hw => l2651 k s3022 hw)
    have s2661 : (v k 648 2298) ≠ 0 := (fun hw => l2661 k hw s3022)
    have s3107 : (v k 648 2298) ≠ 3 := (fun hw => l3107 k h hw a0 a1 a2)
    have s1009 : (v k 648 2298) = 1 := Classical.byContradiction (fun hw => l1009 k s2661 hw s3047 s3107)
    have s2666 : (v k 216 766) ≠ 1 := (fun hw => l2666 k s1009 hw)
    have s3109 : (v k 72 255) ≠ 0 := (fun hw => l3109 k h hw s2666)
    have s1921 : (v k 216 765) ≠ 1 := (fun hw => l1921 k hw s3103 s3109)
    have s1924 : (v k 216 765) ≠ 2 := (fun hw => l1924 k hw s3103 s3109)
    have s1928 : (v k 216 765) ≠ 3 := (fun hw => l1928 k hw s3103 s3109)
    have s533 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l533 k hw s1921 s1924 s1928)
    have s1931 : (v k 216 766) ≠ 0 := (fun hw => l1931 k hw s533)
    have s2624 : (v k 648 2295) ≠ 0 := (fun hw => l2624 k hw s533)
    have s3113 : (v k 216 766) ≠ 3 := (fun hw => l3113 k h hw s3109)
    have s540 : (v k 216 766) = 2 := Classical.byContradiction (fun hw => l540 k s1931 s2666 hw s3113)
    have s1939 : (v k 108 383) = 1 := Classical.byContradiction (fun hw => l1939 k s540 s1921 hw)
    have s1655 : (v k 108 382) = 0 := Classical.byContradiction (fun hw => l1655 k s1939 hw)
    have s2083 : (v k 324 1146) ≠ 0 := (fun hw => l2083 k hw s1655)
    have s2101 : (v k 324 1147) ≠ 1 := (fun hw => l2101 k hw s2083)
    have s2103 : (v k 324 1147) ≠ 2 := (fun hw => l2103 k hw s2083)
    have s2106 : (v k 324 1147) ≠ 3 := (fun hw => l2106 k hw s2083)
    have s652 : (v k 324 1147) = 0 := Classical.byContradiction (fun hw => l652 k hw s2101 s2103 s2106)
    have s2109 : (v k 324 1148) ≠ 0 := (fun hw => l2109 k hw s652)
    have s2641 : (v k 648 2296) ≠ 1 := (fun hw => l2641 k hw s2624 s2109)
    have s2644 : (v k 648 2296) ≠ 2 := (fun hw => l2644 k hw s2624 s2109)
    have s2648 : (v k 648 2296) ≠ 3 := (fun hw => l2648 k hw s2624 s2109)
    exact l995 k s2651 s2641 s2644 s2648

private theorem l3115 (k : Nat) (h : Excluded k) : ((v k 216 766) ≠ 1) → ((v k 1296 4594) = 1) → False := by
    intro a0 a1
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s3109 : (v k 72 255) ≠ 0 := (fun hw => l3109 k h hw a0)
    have s1921 : (v k 216 765) ≠ 1 := (fun hw => l1921 k hw s3103 s3109)
    have s1924 : (v k 216 765) ≠ 2 := (fun hw => l1924 k hw s3103 s3109)
    have s1928 : (v k 216 765) ≠ 3 := (fun hw => l1928 k hw s3103 s3109)
    have s3113 : (v k 216 766) ≠ 3 := (fun hw => l3113 k h hw s3109)
    have s533 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l533 k hw s1921 s1924 s1928)
    have s1931 : (v k 216 766) ≠ 0 := (fun hw => l1931 k hw s533)
    have s2344 : (v k 432 1530) ≠ 0 := (fun hw => l2344 k hw s533)
    have s2624 : (v k 648 2295) ≠ 0 := (fun hw => l2624 k hw s533)
    have s540 : (v k 216 766) = 2 := Classical.byContradiction (fun hw => l540 k s1931 a0 hw s3113)
    have s2363 : (v k 432 1531) ≠ 1 := (fun hw => l2363 k hw s2344)
    have s2365 : (v k 432 1531) ≠ 2 := (fun hw => l2365 k hw s2344)
    have s2368 : (v k 432 1531) ≠ 3 := (fun hw => l2368 k hw s2344)
    have s1939 : (v k 108 383) = 1 := Classical.byContradiction (fun hw => l1939 k s540 s1921 hw)
    have s813 : (v k 432 1531) = 0 := Classical.byContradiction (fun hw => l813 k hw s2363 s2365 s2368)
    have s1655 : (v k 108 382) = 0 := Classical.byContradiction (fun hw => l1655 k s1939 hw)
    have s3002 : (v k 1296 4593) ≠ 0 := (fun hw => l3002 k hw s813)
    have s2083 : (v k 324 1146) ≠ 0 := (fun hw => l2083 k hw s1655)
    have s3019 : (v k 648 2297) = 0 := Classical.byContradiction (fun hw => l3019 k a1 s3002 hw)
    have s2101 : (v k 324 1147) ≠ 1 := (fun hw => l2101 k hw s2083)
    have s2103 : (v k 324 1147) ≠ 2 := (fun hw => l2103 k hw s2083)
    have s2106 : (v k 324 1147) ≠ 3 := (fun hw => l2106 k hw s2083)
    have s2651 : (v k 648 2296) ≠ 0 := (fun hw => l2651 k s3019 hw)
    have s652 : (v k 324 1147) = 0 := Classical.byContradiction (fun hw => l652 k hw s2101 s2103 s2106)
    have s2109 : (v k 324 1148) ≠ 0 := (fun hw => l2109 k hw s652)
    have s2641 : (v k 648 2296) ≠ 1 := (fun hw => l2641 k hw s2624 s2109)
    have s2644 : (v k 648 2296) ≠ 2 := (fun hw => l2644 k hw s2624 s2109)
    have s2648 : (v k 648 2296) ≠ 3 := (fun hw => l2648 k hw s2624 s2109)
    exact l995 k s2651 s2641 s2644 s2648

private theorem l3116 (k : Nat) : ((v k 216 766) = 1) → ((v k 1296 4595) ≠ 1) → ((v k 1296 4596) = 2) → False := by
    intro a0 a1 a2
    have s2374 : (v k 432 1532) ≠ 1 := (fun hw => l2374 k hw a0)
    have s2666 : (v k 648 2298) ≠ 1 := (fun hw => l2666 k hw a0)
    exact l3050 k a2 a1 s2666 s2374

private theorem l3117 (k : Nat) : ((v k 1296 4593) ≠ 0) → ((v k 1296 4594) = 3) → False := by
    intro a0 a1
    have s3026 : (v k 648 2297) = 0 := Classical.byContradiction (fun hw => l3026 k a1 a0 hw)
    have s1003 : (v k 648 2297) ≠ 1 := (fun hw => l1003 k s3026 hw)
    have s1004 : (v k 648 2297) ≠ 2 := (fun hw => l1004 k s3026 hw)
    have s3027 : (v k 1296 4593) = 1 := Classical.byContradiction (fun hw => l3027 k a1 hw s1003)
    have s3028 : (v k 1296 4593) = 2 := Classical.byContradiction (fun hw => l3028 k a1 hw s1004)
    exact l1223 k s3027 s3028

private theorem l3118 (k : Nat) (h : Excluded k) : ((v k 1296 4595) ≠ 1) → ((v k 1296 4596) = 2) → False := by
    intro a0 a1
    have s3063 : (v k 1296 4595) ≠ 3 := (fun hw => l3063 k hw)
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s3046 : (v k 1296 4595) ≠ 2 := (fun hw => l3046 k a1 hw)
    have s1233 : (v k 1296 4595) = 0 := Classical.byContradiction (fun hw => l1233 k hw a0 s3046 s3063)
    have s3029 : (v k 1296 4594) ≠ 0 := (fun hw => l3029 k s1233 hw)
    have s3114 : (v k 1296 4594) ≠ 2 := (fun hw => l3114 k h hw a0 a1)
    have s3116 : (v k 216 766) ≠ 1 := (fun hw => l3116 k hw a0 a1)
    have s3109 : (v k 72 255) ≠ 0 := (fun hw => l3109 k h hw s3116)
    have s3115 : (v k 1296 4594) ≠ 1 := (fun hw => l3115 k h s3116 hw)
    have s1921 : (v k 216 765) ≠ 1 := (fun hw => l1921 k hw s3103 s3109)
    have s1924 : (v k 216 765) ≠ 2 := (fun hw => l1924 k hw s3103 s3109)
    have s1928 : (v k 216 765) ≠ 3 := (fun hw => l1928 k hw s3103 s3109)
    have s1226 : (v k 1296 4594) = 3 := Classical.byContradiction (fun hw => l1226 k s3029 s3115 s3114 hw)
    have s533 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l533 k hw s1921 s1924 s1928)
    have s2344 : (v k 432 1530) ≠ 0 := (fun hw => l2344 k hw s533)
    have s2363 : (v k 432 1531) ≠ 1 := (fun hw => l2363 k hw s2344)
    have s2365 : (v k 432 1531) ≠ 2 := (fun hw => l2365 k hw s2344)
    have s2368 : (v k 432 1531) ≠ 3 := (fun hw => l2368 k hw s2344)
    have s813 : (v k 432 1531) = 0 := Classical.byContradiction (fun hw => l813 k hw s2363 s2365 s2368)
    have s3002 : (v k 1296 4593) ≠ 0 := (fun hw => l3002 k hw s813)
    exact l3117 k s3002 s1226

private theorem l3119 (k : Nat) (h : Excluded k) : ((v k 216 766) ≠ 1) → ((v k 1296 4596) = 2) → False := by
    intro a0 a1
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s3118 : (v k 1296 4595) = 1 := Classical.byContradiction (fun hw => l3118 k h hw a1)
    have s1234 : (v k 1296 4595) ≠ 0 := (fun hw => l1234 k hw s3118)
    have s3109 : (v k 72 255) ≠ 0 := (fun hw => l3109 k h hw a0)
    have s1921 : (v k 216 765) ≠ 1 := (fun hw => l1921 k hw s3103 s3109)
    have s1924 : (v k 216 765) ≠ 2 := (fun hw => l1924 k hw s3103 s3109)
    have s1928 : (v k 216 765) ≠ 3 := (fun hw => l1928 k hw s3103 s3109)
    have s3113 : (v k 216 766) ≠ 3 := (fun hw => l3113 k h hw s3109)
    have s533 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l533 k hw s1921 s1924 s1928)
    have s1931 : (v k 216 766) ≠ 0 := (fun hw => l1931 k hw s533)
    have s2344 : (v k 432 1530) ≠ 0 := (fun hw => l2344 k hw s533)
    have s540 : (v k 216 766) = 2 := Classical.byContradiction (fun hw => l540 k s1931 a0 hw s3113)
    have s2363 : (v k 432 1531) ≠ 1 := (fun hw => l2363 k hw s2344)
    have s2365 : (v k 432 1531) ≠ 2 := (fun hw => l2365 k hw s2344)
    have s2368 : (v k 432 1531) ≠ 3 := (fun hw => l2368 k hw s2344)
    have s1939 : (v k 108 383) = 1 := Classical.byContradiction (fun hw => l1939 k s540 s1921 hw)
    have s813 : (v k 432 1531) = 0 := Classical.byContradiction (fun hw => l813 k hw s2363 s2365 s2368)
    have s317 : (v k 108 383) ≠ 0 := (fun hw => l317 k hw s1939)
    have s1655 : (v k 108 382) = 0 := Classical.byContradiction (fun hw => l1655 k s1939 hw)
    have s2126 : (v k 324 1149) ≠ 1 := (fun hw => l2126 k hw s1939)
    have s2371 : (v k 432 1532) ≠ 0 := (fun hw => l2371 k hw s813)
    have s2083 : (v k 324 1146) ≠ 0 := (fun hw => l2083 k hw s1655)
    have s3049 : (v k 648 2298) = 0 := Classical.byContradiction (fun hw => l3049 k a1 s1234 hw s2371)
    have s2101 : (v k 324 1147) ≠ 1 := (fun hw => l2101 k hw s2083)
    have s2103 : (v k 324 1147) ≠ 2 := (fun hw => l2103 k hw s2083)
    have s2106 : (v k 324 1147) ≠ 3 := (fun hw => l2106 k hw s2083)
    have s2662 : (v k 324 1149) ≠ 0 := (fun hw => l2662 k s3049 hw)
    have s652 : (v k 324 1147) = 0 := Classical.byContradiction (fun hw => l652 k hw s2101 s2103 s2106)
    have s2109 : (v k 324 1148) ≠ 0 := (fun hw => l2109 k hw s652)
    have s2130 : (v k 324 1149) ≠ 2 := (fun hw => l2130 k hw s2109 s317)
    have s2134 : (v k 324 1149) ≠ 3 := (fun hw => l2134 k hw s2109 s317)
    exact l666 k s2662 s2126 s2130 s2134

private theorem l3120 (k : Nat) (h : Excluded k) : ((v k 432 1530) ≠ 0) → ((v k 1296 4596) = 2) → False := by
    intro a0 a1
    have s3119 : (v k 216 766) = 1 := Classical.byContradiction (fun hw => l3119 k h hw a1)
    have s2374 : (v k 432 1532) ≠ 1 := (fun hw => l2374 k hw s3119)
    have s544 : (v k 216 766) ≠ 2 := (fun hw => l544 k s3119 hw)
    have s3048 : (v k 432 1532) ≠ 2 := (fun hw => l3048 k a1 hw)
    have s2363 : (v k 432 1531) ≠ 1 := (fun hw => l2363 k hw a0)
    have s2365 : (v k 432 1531) ≠ 2 := (fun hw => l2365 k hw a0)
    have s2368 : (v k 432 1531) ≠ 3 := (fun hw => l2368 k hw a0)
    have s2384 : (v k 432 1532) ≠ 3 := (fun hw => l2384 k hw s2365 s544)
    have s813 : (v k 432 1531) = 0 := Classical.byContradiction (fun hw => l813 k hw s2363 s2365 s2368)
    have s820 : (v k 432 1532) = 0 := Classical.byContradiction (fun hw => l820 k hw s2374 s3048 s2384)
    exact l2371 k s820 s813

private theorem l3121 (k : Nat) (h : Excluded k) : ((v k 216 765) = 3) → False := by
    intro a0
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s1928 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l1928 k a0 s3103 hw)
    have s226 : (v k 72 255) ≠ 1 := (fun hw => l226 k s1928 hw)
    have s227 : (v k 72 255) ≠ 2 := (fun hw => l227 k s1928 hw)
    have s1929 : (v k 216 764) = 1 := Classical.byContradiction (fun hw => l1929 k a0 hw s226)
    have s1930 : (v k 216 764) = 2 := Classical.byContradiction (fun hw => l1930 k a0 hw s227)
    exact l530 k s1929 s1930

private theorem l3122 (k : Nat) (h : Excluded k) : ((v k 1296 4596) = 2) → False := by
    intro a0
    have s3121 : (v k 216 765) ≠ 3 := (fun hw => l3121 k h hw)
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s3067 : (v k 432 1529) ≠ 2 := (fun hw => l3067 k hw)
    have s3108 : (v k 432 1526) ≠ 0 := (fun hw => l3108 k h hw)
    have s3119 : (v k 216 766) = 1 := Classical.byContradiction (fun hw => l3119 k h hw a0)
    have s1933 : (v k 216 765) ≠ 1 := (fun hw => l1933 k s3119 hw)
    have s3120 : (v k 432 1530) = 0 := Classical.byContradiction (fun hw => l3120 k h hw a0)
    have s2343 : (v k 432 1529) ≠ 0 := (fun hw => l2343 k s3120 hw)
    have s2344 : (v k 216 765) ≠ 0 := (fun hw => l2344 k s3120 hw)
    have s533 : (v k 216 765) = 2 := Classical.byContradiction (fun hw => l533 k s2344 s1933 hw s3121)
    have s1924 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l1924 k s533 s3103 hw)
    have s226 : (v k 72 255) ≠ 1 := (fun hw => l226 k s1924 hw)
    have s1489 : (v k 72 254) ≠ 0 := (fun hw => l1489 k s1924 hw)
    have s1490 : (v k 24 85) ≠ 0 := (fun hw => l1490 k s1924 hw)
    have s1925 : (v k 216 764) = 1 := Classical.byContradiction (fun hw => l1925 k s533 hw s226)
    have s3087 : (v k 48 170) = 2 := Classical.byContradiction (fun hw => l3087 k s1490 hw)
    have s2322 : (v k 432 1528) ≠ 1 := (fun hw => l2322 k hw s1925)
    have s1340 : (v k 48 169) = 0 := Classical.byContradiction (fun hw => l1340 k s3087 hw s1490)
    have s2341 : (v k 432 1529) ≠ 3 := (fun hw => l2341 k hw s2322)
    have s1664 : (v k 144 507) ≠ 0 := (fun hw => l1664 k hw s1340)
    have s799 : (v k 432 1529) = 1 := Classical.byContradiction (fun hw => l799 k s2343 hw s3067 s2341)
    have s1681 : (v k 144 508) ≠ 1 := (fun hw => l1681 k hw s1664 s1489)
    have s1684 : (v k 144 508) ≠ 2 := (fun hw => l1684 k hw s1664 s1489)
    have s1688 : (v k 144 508) ≠ 3 := (fun hw => l1688 k hw s1664 s1489)
    have s2335 : (v k 432 1528) = 0 := Classical.byContradiction (fun hw => l2335 k s799 hw)
    have s351 : (v k 144 508) = 0 := Classical.byContradiction (fun hw => l351 k hw s1681 s1684 s1688)
    have s2319 : (v k 432 1527) ≠ 0 := (fun hw => l2319 k s2335 hw)
    have s1691 : (v k 144 509) ≠ 0 := (fun hw => l1691 k hw s351)
    have s2309 : (v k 432 1527) ≠ 1 := (fun hw => l2309 k hw s3108 s1691)
    have s2312 : (v k 432 1527) ≠ 2 := (fun hw => l2312 k hw s3108 s1691)
    have s2316 : (v k 432 1527) ≠ 3 := (fun hw => l2316 k hw s3108 s1691)
    exact l785 k s2319 s2309 s2312 s2316

private theorem l3124 (k : Nat) (h : Excluded k) : ((v k 216 765) = 1) → False := by
    intro a0
    have s1933 : (v k 216 766) ≠ 1 := (fun hw => l1933 k hw a0)
    have s3097 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l3097 k h hw a0)
    exact l3109 k h s3097 s1933

private theorem l3129 (k : Nat) : ((v k 324 1130) ≠ 0) → ((v k 648 2260) ≠ 0) → ((v k 648 2259) ≠ 0) → False := by
    intro a0 a1 a2
    have s2459 : (v k 648 2260) ≠ 1 := (fun hw => l2459 k hw a2 a0)
    have s2462 : (v k 648 2260) ≠ 2 := (fun hw => l2462 k hw a2 a0)
    have s2466 : (v k 648 2260) ≠ 3 := (fun hw => l2466 k hw a2 a0)
    exact l876 k a1 s2459 s2462 s2466

private theorem l3130 (k : Nat) : ((v k 324 1128) ≠ 0) → ((v k 324 1129) ≠ 0) → False := by
    intro a0 a1
    have s1965 : (v k 324 1129) ≠ 1 := (fun hw => l1965 k hw a0)
    have s1967 : (v k 324 1129) ≠ 2 := (fun hw => l1967 k hw a0)
    have s1970 : (v k 324 1129) ≠ 3 := (fun hw => l1970 k hw a0)
    exact l575 k a1 s1965 s1967 s1970

private theorem l3131 (k : Nat) : ((v k 324 1130) = 0) → False := by
    intro a0
    have s1973 : (v k 324 1129) ≠ 0 := (fun hw => l1973 k a0 hw)
    have s1974 : (v k 162 565) ≠ 0 := (fun hw => l1974 k a0 hw)
    have s3130 : (v k 324 1128) = 0 := Classical.byContradiction (fun hw => l3130 k hw s1973)
    have s1946 : (v k 162 564) ≠ 0 := (fun hw => l1946 k s3130 hw)
    have s1721 : (v k 162 565) ≠ 1 := (fun hw => l1721 k hw s1946)
    have s1723 : (v k 162 565) ≠ 2 := (fun hw => l1723 k hw s1946)
    have s1726 : (v k 162 565) ≠ 3 := (fun hw => l1726 k hw s1946)
    exact l379 k s1974 s1721 s1723 s1726

private theorem l3132 (k : Nat) : ((v k 108 378) ≠ 0) → ((v k 108 379) ≠ 0) → False := by
    intro a0 a1
    have s1603 : (v k 108 379) ≠ 1 := (fun hw => l1603 k hw a0)
    have s1605 : (v k 108 379) ≠ 2 := (fun hw => l1605 k hw a0)
    have s1608 : (v k 108 379) ≠ 3 := (fun hw => l1608 k hw a0)
    exact l288 k a1 s1603 s1605 s1608

private theorem l3133 (k : Nat) : ((v k 108 376) ≠ 0) → ((v k 108 377) ≠ 0) → False := by
    intro a0 a1
    have s1575 : (v k 108 377) ≠ 1 := (fun hw => l1575 k hw a0)
    have s1577 : (v k 108 377) ≠ 2 := (fun hw => l1577 k hw a0)
    have s1580 : (v k 108 377) ≠ 3 := (fun hw => l1580 k hw a0)
    exact l274 k a1 s1575 s1577 s1580

private theorem l3135 (k : Nat) : ((v k 648 2251) = 3) → False := by
    intro a0
    have s2410 : (v k 648 2250) = 0 := Classical.byContradiction (fun hw => l2410 k a0 hw)
    have s2412 : (v k 648 2250) = 2 := Classical.byContradiction (fun hw => l2412 k a0 hw)
    exact l836 k s2410 s2412

private theorem l3136 (k : Nat) : ((v k 432 1501) = 2) → False := by
    intro a0
    have s2159 : (v k 432 1500) = 0 := Classical.byContradiction (fun hw => l2159 k a0 hw)
    have s2160 : (v k 432 1500) = 1 := Classical.byContradiction (fun hw => l2160 k a0 hw)
    exact l681 k s2159 s2160

private theorem l3137 (k : Nat) : ((v k 432 1501) = 3) → False := by
    intro a0
    have s2162 : (v k 432 1500) = 0 := Classical.byContradiction (fun hw => l2162 k a0 hw)
    have s2164 : (v k 432 1500) = 2 := Classical.byContradiction (fun hw => l2164 k a0 hw)
    exact l682 k s2162 s2164

private theorem l3141 (k : Nat) : ((v k 108 374) ≠ 0) → ((v k 36 125) ≠ 0) → ((v k 108 375) ≠ 1) → ((v k 108 375) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1552 : (v k 108 375) ≠ 2 := (fun hw => l1552 k hw a0 a1)
    have s1556 : (v k 108 375) ≠ 3 := (fun hw => l1556 k hw a0 a1)
    exact l260 k a3 a2 s1552 s1556

private theorem l3142 (k : Nat) : ((v k 72 248) ≠ 0) → ((v k 72 249) ≠ 1) → ((v k 72 249) ≠ 0) → ((v k 24 83) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1416 : (v k 72 249) ≠ 2 := (fun hw => l1416 k hw a0 a3)
    have s1420 : (v k 72 249) ≠ 3 := (fun hw => l1420 k hw a0 a3)
    exact l183 k a2 a1 s1416 s1420

private theorem l3143 (k : Nat) : ((v k 36 124) ≠ 0) → ((v k 36 125) ≠ 0) → False := by
    intro a0 a1
    have s1287 : (v k 36 125) ≠ 1 := (fun hw => l1287 k hw a0)
    have s1289 : (v k 36 125) ≠ 2 := (fun hw => l1289 k hw a0)
    have s1292 : (v k 36 125) ≠ 3 := (fun hw => l1292 k hw a0)
    exact l64 k a1 s1287 s1289 s1292

private theorem l3144 (k : Nat) : ((v k 72 250) = 0) → ((v k 24 83) ≠ 0) → False := by
    intro a0 a1
    have s1423 : (v k 72 249) ≠ 0 := (fun hw => l1423 k a0 hw)
    have s1424 : (v k 36 125) ≠ 0 := (fun hw => l1424 k a0 hw)
    have s3143 : (v k 36 124) = 0 := Classical.byContradiction (fun hw => l3143 k hw s1424)
    have s1396 : (v k 72 248) ≠ 0 := (fun hw => l1396 k hw s3143)
    have s1413 : (v k 72 249) ≠ 1 := (fun hw => l1413 k hw s1396 a1)
    exact l3142 k s1396 s1413 s1423 a1

private theorem l3145 (k : Nat) : ((v k 36 124) = 0) → ((v k 108 375) ≠ 0) → False := by
    intro a0 a1
    have s58 : (v k 36 124) ≠ 1 := (fun hw => l58 k a0 hw)
    have s1285 : (v k 36 125) ≠ 0 := (fun hw => l1285 k hw a0)
    have s1505 : (v k 108 372) ≠ 0 := (fun hw => l1505 k hw a0)
    have s1290 : (v k 36 125) ≠ 2 := (fun hw => l1290 k hw s58)
    have s1293 : (v k 36 125) ≠ 3 := (fun hw => l1293 k hw s58)
    have s1523 : (v k 108 373) ≠ 1 := (fun hw => l1523 k hw s1505)
    have s1525 : (v k 108 373) ≠ 2 := (fun hw => l1525 k hw s1505)
    have s1528 : (v k 108 373) ≠ 3 := (fun hw => l1528 k hw s1505)
    have s64 : (v k 36 125) = 1 := Classical.byContradiction (fun hw => l64 k s1285 hw s1290 s1293)
    have s246 : (v k 108 373) = 0 := Classical.byContradiction (fun hw => l246 k hw s1523 s1525 s1528)
    have s1548 : (v k 108 375) ≠ 1 := (fun hw => l1548 k hw s64)
    have s1531 : (v k 108 374) ≠ 0 := (fun hw => l1531 k hw s246)
    exact l3141 k s1531 s1285 s1548 a1

private theorem l3146 (k : Nat) (h : Excluded k) : ((v k 216 750) = 0) → ((v k 216 750) ≠ 1) → False := by
    intro a0 a1
    have s3136 : (v k 432 1501) ≠ 2 := (fun hw => l3136 k hw)
    have s3137 : (v k 432 1501) ≠ 3 := (fun hw => l3137 k hw)
    have s3135 : (v k 648 2251) ≠ 3 := (fun hw => l3135 k hw)
    have s3079 : (v k 1296 4505) ≠ 3 := (fun hw => l3079 k hw)
    have s3057 : (v k 1296 4506) ≠ 3 := (fun hw => l3057 k h hw)
    have s1790 : (v k 216 751) ≠ 2 := (fun hw => l1790 k hw a1)
    have s2178 : (v k 432 1502) ≠ 3 := (fun hw => l2178 k hw s3136 s1790)
    have s1793 : (v k 216 751) ≠ 3 := (fun hw => l1793 k hw a1)
    have s1785 : (v k 216 751) ≠ 0 := (fun hw => l1785 k hw a0)
    have s2138 : (v k 432 1500) ≠ 0 := (fun hw => l2138 k hw a0)
    have s2387 : (v k 648 2250) ≠ 0 := (fun hw => l2387 k hw a0)
    have s456 : (v k 216 751) = 1 := Classical.byContradiction (fun hw => l456 k s1785 hw s1790 s1793)
    have s2157 : (v k 432 1501) ≠ 1 := (fun hw => l2157 k hw s2138)
    have s2405 : (v k 648 2251) ≠ 1 := (fun hw => l2405 k hw s2387)
    have s2407 : (v k 648 2251) ≠ 2 := (fun hw => l2407 k hw s2387)
    have s2168 : (v k 432 1502) ≠ 1 := (fun hw => l2168 k hw s456)
    have s2430 : (v k 648 2253) ≠ 1 := (fun hw => l2430 k hw s456)
    have s687 : (v k 432 1501) = 0 := Classical.byContradiction (fun hw => l687 k hw s2157 s3136 s3137)
    have s841 : (v k 648 2251) = 0 := Classical.byContradiction (fun hw => l841 k hw s2405 s2407 s3135)
    have s2165 : (v k 432 1502) ≠ 0 := (fun hw => l2165 k hw s687)
    have s2680 : (v k 1296 4503) ≠ 0 := (fun hw => l2680 k hw s687)
    have s2413 : (v k 648 2252) ≠ 0 := (fun hw => l2413 k hw s841)
    have s694 : (v k 432 1502) = 2 := Classical.byContradiction (fun hw => l694 k s2165 s2168 hw s2178)
    have s2697 : (v k 1296 4504) ≠ 1 := (fun hw => l2697 k hw s2680 s2413)
    have s2704 : (v k 1296 4504) ≠ 3 := (fun hw => l2704 k hw s2680 s2413)
    have s2700 : (v k 1296 4504) ≠ 2 := (fun hw => l2700 k hw s2680 s2413)
    have s2434 : (v k 648 2253) ≠ 2 := (fun hw => l2434 k hw s2413 s1785)
    have s2438 : (v k 648 2253) ≠ 3 := (fun hw => l2438 k hw s2413 s1785)
    have s2726 : (v k 1296 4506) ≠ 2 := (fun hw => l2726 k hw s694)
    have s2712 : (v k 1296 4505) ≠ 2 := (fun hw => l2712 k hw s2697)
    have s1030 : (v k 1296 4504) = 0 := Classical.byContradiction (fun hw => l1030 k hw s2697 s2700 s2704)
    have s855 : (v k 648 2253) = 0 := Classical.byContradiction (fun hw => l855 k hw s2430 s2434 s2438)
    have s2707 : (v k 1296 4505) ≠ 0 := (fun hw => l2707 k hw s1030)
    have s2718 : (v k 1296 4506) ≠ 0 := (fun hw => l2718 k hw s855)
    have s1037 : (v k 1296 4505) = 1 := Classical.byContradiction (fun hw => l1037 k s2707 hw s2712 s3079)
    have s1044 : (v k 1296 4506) = 1 := Classical.byContradiction (fun hw => l1044 k s2718 hw s2726 s3057)
    exact l2720 k s1044 s1037

private theorem l3147 (k : Nat) : ((v k 108 374) ≠ 0) → ((v k 216 748) ≠ 0) → ((v k 216 747) ≠ 0) → False := by
    intro a0 a1 a2
    have s1750 : (v k 216 748) ≠ 2 := (fun hw => l1750 k hw a2 a0)
    have s1747 : (v k 216 748) ≠ 1 := (fun hw => l1747 k hw a2 a0)
    have s1754 : (v k 216 748) ≠ 3 := (fun hw => l1754 k hw a2 a0)
    exact l435 k a1 s1747 s1750 s1754

private theorem l3148 (k : Nat) : ((v k 54 186) ≠ 0) → ((v k 54 187) ≠ 0) → False := by
    intro a0 a1
    have s1349 : (v k 54 187) ≠ 1 := (fun hw => l1349 k hw a0)
    have s1351 : (v k 54 187) ≠ 2 := (fun hw => l1351 k hw a0)
    have s1354 : (v k 54 187) ≠ 3 := (fun hw => l1354 k hw a0)
    exact l120 k a1 s1349 s1351 s1354

private theorem l3149 (k : Nat) : ((v k 108 374) = 0) → False := by
    intro a0
    have s1531 : (v k 108 373) ≠ 0 := (fun hw => l1531 k a0 hw)
    have s1532 : (v k 54 187) ≠ 0 := (fun hw => l1532 k a0 hw)
    have s3148 : (v k 54 186) = 0 := Classical.byContradiction (fun hw => l3148 k hw s1532)
    have s1504 : (v k 108 372) ≠ 0 := (fun hw => l1504 k hw s3148)
    have s1523 : (v k 108 373) ≠ 1 := (fun hw => l1523 k hw s1504)
    have s1525 : (v k 108 373) ≠ 2 := (fun hw => l1525 k hw s1504)
    have s246 : (v k 108 373) = 3 := Classical.byContradiction (fun hw => l246 k s1531 s1523 s1525 hw)
    exact l1528 k s246 s1504

private theorem l3150 (k : Nat) (h : Excluded k) : ((v k 72 248) ≠ 0) → ((v k 24 85) ≠ 0) → False := by
    intro a0 a1
    have s3149 : (v k 108 374) ≠ 0 := (fun hw => l3149 k hw)
    have s3106 : (v k 108 380) = 0 := Classical.byContradiction (fun hw => l3106 k h hw a1)
    have s1611 : (v k 108 379) ≠ 0 := (fun hw => l1611 k s3106 hw)
    have s3132 : (v k 108 378) = 0 := Classical.byContradiction (fun hw => l3132 k hw s1611)
    have s1583 : (v k 108 377) ≠ 0 := (fun hw => l1583 k s3132 hw)
    have s3133 : (v k 108 376) = 0 := Classical.byContradiction (fun hw => l3133 k hw s1583)
    have s1559 : (v k 108 375) ≠ 0 := (fun hw => l1559 k s3133 hw)
    have s3145 : (v k 36 124) ≠ 0 := (fun hw => l3145 k hw s1559)
    have s1287 : (v k 36 125) ≠ 1 := (fun hw => l1287 k hw s3145)
    have s3086 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l3086 k hw a1)
    have s1257 : (v k 24 83) ≠ 0 := (fun hw => l1257 k s3086 hw)
    have s3144 : (v k 72 250) ≠ 0 := (fun hw => l3144 k hw s1257)
    have s1413 : (v k 72 249) ≠ 1 := (fun hw => l1413 k hw a0 s1257)
    have s3142 : (v k 72 249) = 0 := Classical.byContradiction (fun hw => l3142 k a0 s1413 hw s1257)
    have s1730 : (v k 216 747) ≠ 0 := (fun hw => l1730 k hw s3142)
    have s1431 : (v k 72 250) ≠ 2 := (fun hw => l1431 k hw s1413 s1287)
    have s1435 : (v k 72 250) ≠ 3 := (fun hw => l1435 k hw s1413 s1287)
    have s190 : (v k 72 250) = 1 := Classical.byContradiction (fun hw => l190 k s3144 hw s1431 s1435)
    have s1772 : (v k 216 750) ≠ 1 := (fun hw => l1772 k hw s190)
    have s3146 : (v k 216 750) ≠ 0 := (fun hw => l3146 k h hw s1772)
    have s3147 : (v k 216 748) = 0 := Classical.byContradiction (fun hw => l3147 k s3149 hw s1730)
    have s1757 : (v k 216 749) ≠ 0 := (fun hw => l1757 k hw s3147)
    have s1777 : (v k 216 750) ≠ 2 := (fun hw => l1777 k hw s1757 s1559 s3144)
    have s1782 : (v k 216 750) ≠ 3 := (fun hw => l1782 k hw s1757 s1559 s3144)
    exact l449 k s3146 s1772 s1777 s1782

private theorem l3152 (k : Nat) : ((v k 72 246) ≠ 0) → ((v k 72 247) ≠ 0) → False := by
    intro a0 a1
    have s1387 : (v k 72 247) ≠ 1 := (fun hw => l1387 k hw a0)
    have s1389 : (v k 72 247) ≠ 2 := (fun hw => l1389 k hw a0)
    have s1392 : (v k 72 247) ≠ 3 := (fun hw => l1392 k hw a0)
    exact l169 k a1 s1387 s1389 s1392

private theorem l3153 (k : Nat) (h : Excluded k) : ((v k 24 85) ≠ 0) → False := by
    intro a0
    have s3086 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l3086 k hw a0)
    have s1257 : (v k 24 83) ≠ 0 := (fun hw => l1257 k s3086 hw)
    have s3150 : (v k 72 248) = 0 := Classical.byContradiction (fun hw => l3150 k h hw a0)
    have s1395 : (v k 72 247) ≠ 0 := (fun hw => l1395 k s3150 hw)
    have s3152 : (v k 72 246) = 0 := Classical.byContradiction (fun hw => l3152 k hw s1395)
    have s1369 : (v k 24 82) ≠ 0 := (fun hw => l1369 k s3152 hw)
    have s1249 : (v k 24 83) ≠ 1 := (fun hw => l1249 k hw s1369)
    have s1251 : (v k 24 83) ≠ 2 := (fun hw => l1251 k hw s1369)
    have s1254 : (v k 24 83) ≠ 3 := (fun hw => l1254 k hw s1369)
    exact l29 k s1257 s1249 s1251 s1254

private theorem l3155 (k : Nat) (h : Excluded k) : ((v k 24 85) = 2) → False := by
    intro a0
    have s3153 : (v k 24 85) = 0 := Classical.byContradiction (fun hw => l3153 k h hw)
    exact l45 k s3153 a0

private theorem l3158 (k : Nat) (h : Excluded k) : ((v k 48 170) = 0) → False := by
    intro a0
    have s3153 : (v k 24 85) = 0 := Classical.byContradiction (fun hw => l3153 k h hw)
    exact l1334 k a0 s3153

private theorem l3159 (k : Nat) (h : Excluded k) : ((v k 72 255) = 0) → False := by
    intro a0
    have s3153 : (v k 24 85) = 0 := Classical.byContradiction (fun hw => l3153 k h hw)
    exact l1490 k a0 s3153

private theorem l3161 (k : Nat) (h : Excluded k) : ((v k 216 765) = 2) → False := by
    intro a0
    have s3159 : (v k 72 255) ≠ 0 := (fun hw => l3159 k h hw)
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    exact l1924 k a0 s3103 s3159

private theorem l3162 (k : Nat) (h : Excluded k) : ((v k 216 766) = 3) → False := by
    intro a0
    have s3159 : (v k 72 255) ≠ 0 := (fun hw => l3159 k h hw)
    exact l3113 k h a0 s3159

private theorem l3163 (k : Nat) (h : Excluded k) : ((v k 216 765) ≠ 0) → False := by
    intro a0
    have s3161 : (v k 216 765) ≠ 2 := (fun hw => l3161 k h hw)
    have s3121 : (v k 216 765) ≠ 3 := (fun hw => l3121 k h hw)
    have s3124 : (v k 216 765) ≠ 1 := (fun hw => l3124 k h hw)
    exact l533 k a0 s3124 s3161 s3121

private theorem l3164 (k : Nat) (h : Excluded k) : ((v k 216 766) = 0) → False := by
    intro a0
    have s3163 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l3163 k h hw)
    exact l1931 k a0 s3163

private theorem l3165 (k : Nat) (h : Excluded k) : ((v k 432 1530) = 0) → False := by
    intro a0
    have s3163 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l3163 k h hw)
    exact l2344 k a0 s3163

private theorem l3166 (k : Nat) (h : Excluded k) : ((v k 648 2295) = 0) → False := by
    intro a0
    have s3163 : (v k 216 765) = 0 := Classical.byContradiction (fun hw => l3163 k h hw)
    exact l2624 k a0 s3163

private theorem l3167 (k : Nat) (h : Excluded k) : ((v k 432 1531) = 1) → False := by
    intro a0
    have s3165 : (v k 432 1530) ≠ 0 := (fun hw => l3165 k h hw)
    exact l2363 k a0 s3165

private theorem l3168 (k : Nat) (h : Excluded k) : ((v k 432 1531) = 2) → False := by
    intro a0
    have s3165 : (v k 432 1530) ≠ 0 := (fun hw => l3165 k h hw)
    exact l2365 k a0 s3165

private theorem l3169 (k : Nat) (h : Excluded k) : ((v k 432 1531) = 3) → False := by
    intro a0
    have s3165 : (v k 432 1530) ≠ 0 := (fun hw => l3165 k h hw)
    exact l2368 k a0 s3165

private theorem l3170 (k : Nat) (h : Excluded k) : ((v k 432 1531) ≠ 0) → False := by
    intro a0
    have s3167 : (v k 432 1531) ≠ 1 := (fun hw => l3167 k h hw)
    have s3168 : (v k 432 1531) ≠ 2 := (fun hw => l3168 k h hw)
    have s3169 : (v k 432 1531) ≠ 3 := (fun hw => l3169 k h hw)
    exact l813 k a0 s3167 s3168 s3169

private theorem l3172 (k : Nat) (h : Excluded k) : ((v k 1296 4593) = 0) → False := by
    intro a0
    have s3170 : (v k 432 1531) = 0 := Classical.byContradiction (fun hw => l3170 k h hw)
    exact l3002 k a0 s3170

private theorem l3173 (k : Nat) (h : Excluded k) : ((v k 1296 4594) = 3) → False := by
    intro a0
    have s3172 : (v k 1296 4593) ≠ 0 := (fun hw => l3172 k h hw)
    exact l3117 k s3172 a0

private theorem l3174 (k : Nat) (h : Excluded k) : ((v k 108 380) = 0) → False := by
    intro a0
    have s3166 : (v k 648 2295) ≠ 0 := (fun hw => l3166 k h hw)
    have s3172 : (v k 1296 4593) ≠ 0 := (fun hw => l3172 k h hw)
    have s3164 : (v k 216 766) ≠ 0 := (fun hw => l3164 k h hw)
    have s3173 : (v k 1296 4594) ≠ 3 := (fun hw => l3173 k h hw)
    have s3063 : (v k 1296 4595) ≠ 3 := (fun hw => l3063 k hw)
    have s3062 : (v k 1296 4596) ≠ 3 := (fun hw => l3062 k h hw)
    have s3122 : (v k 1296 4596) ≠ 2 := (fun hw => l3122 k h hw)
    have s296 : (v k 108 380) ≠ 1 := (fun hw => l296 k a0 hw)
    have s1611 : (v k 108 379) ≠ 0 := (fun hw => l1611 k a0 hw)
    have s1612 : (v k 54 190) ≠ 0 := (fun hw => l1612 k a0 hw)
    have s1625 : (v k 108 381) ≠ 0 := (fun hw => l1625 k hw a0)
    have s2003 : (v k 324 1140) ≠ 0 := (fun hw => l2003 k hw a0)
    have s3132 : (v k 108 378) = 0 := Classical.byContradiction (fun hw => l3132 k hw s1611)
    have s1359 : (v k 54 191) ≠ 1 := (fun hw => l1359 k hw s1612)
    have s1361 : (v k 54 191) ≠ 2 := (fun hw => l1361 k hw s1612)
    have s1364 : (v k 54 191) ≠ 3 := (fun hw => l1364 k hw s1612)
    have s3083 : (v k 324 1141) = 0 := Classical.byContradiction (fun hw => l3083 k s2003 hw)
    have s1585 : (v k 36 126) ≠ 0 := (fun hw => l1585 k s3132 hw)
    have s148 : (v k 54 191) = 0 := Classical.byContradiction (fun hw => l148 k hw s1359 s1361 s1364)
    have s2029 : (v k 324 1142) ≠ 0 := (fun hw => l2029 k hw s3083)
    have s1297 : (v k 36 127) ≠ 1 := (fun hw => l1297 k hw s1585)
    have s1640 : (v k 108 382) ≠ 0 := (fun hw => l1640 k hw s148)
    have s2047 : (v k 324 1143) ≠ 1 := (fun hw => l2047 k hw s2029 s1625)
    have s2050 : (v k 324 1143) ≠ 2 := (fun hw => l2050 k hw s2029 s1625)
    have s2054 : (v k 324 1143) ≠ 3 := (fun hw => l2054 k hw s2029 s1625)
    have s3112 : (v k 216 766) = 1 := Classical.byContradiction (fun hw => l3112 k h a0 s1297 hw)
    have s1633 : (v k 108 381) ≠ 2 := (fun hw => l1633 k hw s296 s1297)
    have s1637 : (v k 108 381) ≠ 3 := (fun hw => l1637 k hw s296 s1297)
    have s1655 : (v k 108 383) ≠ 1 := (fun hw => l1655 k hw s1640)
    have s1657 : (v k 108 383) ≠ 2 := (fun hw => l1657 k hw s1640)
    have s1660 : (v k 108 383) ≠ 3 := (fun hw => l1660 k hw s1640)
    have s624 : (v k 324 1143) = 0 := Classical.byContradiction (fun hw => l624 k hw s2047 s2050 s2054)
    have s2666 : (v k 648 2298) ≠ 1 := (fun hw => l2666 k hw s3112)
    have s302 : (v k 108 381) = 1 := Classical.byContradiction (fun hw => l302 k s1625 hw s1633 s1637)
    have s1652 : (v k 108 382) ≠ 3 := (fun hw => l1652 k hw s1633 s1361)
    have s316 : (v k 108 383) = 0 := Classical.byContradiction (fun hw => l316 k hw s1655 s1657 s1660)
    have s2057 : (v k 324 1144) ≠ 0 := (fun hw => l2057 k hw s624)
    have s1641 : (v k 108 382) ≠ 1 := (fun hw => l1641 k hw s302)
    have s309 : (v k 108 382) = 2 := Classical.byContradiction (fun hw => l309 k s1640 s1641 hw s1652)
    have s2124 : (v k 324 1149) ≠ 0 := (fun hw => l2124 k hw s316)
    have s2073 : (v k 324 1145) ≠ 1 := (fun hw => l2073 k hw s2057)
    have s2075 : (v k 324 1145) ≠ 2 := (fun hw => l2075 k hw s2057)
    have s2078 : (v k 324 1145) ≠ 3 := (fun hw => l2078 k hw s2057)
    have s2090 : (v k 324 1146) ≠ 2 := (fun hw => l2090 k hw s309)
    have s638 : (v k 324 1145) = 0 := Classical.byContradiction (fun hw => l638 k hw s2073 s2075 s2078)
    have s2108 : (v k 324 1147) ≠ 3 := (fun hw => l2108 k hw s2090)
    have s2081 : (v k 324 1146) ≠ 0 := (fun hw => l2081 k hw s638)
    have s2101 : (v k 324 1147) ≠ 1 := (fun hw => l2101 k hw s2081)
    have s2103 : (v k 324 1147) ≠ 2 := (fun hw => l2103 k hw s2081)
    have s652 : (v k 324 1147) = 0 := Classical.byContradiction (fun hw => l652 k hw s2101 s2103 s2108)
    have s2109 : (v k 324 1148) ≠ 0 := (fun hw => l2109 k hw s652)
    have s2641 : (v k 648 2296) ≠ 1 := (fun hw => l2641 k hw s3166 s2109)
    have s2644 : (v k 648 2296) ≠ 2 := (fun hw => l2644 k hw s3166 s2109)
    have s2648 : (v k 648 2296) ≠ 3 := (fun hw => l2648 k hw s3166 s2109)
    have s995 : (v k 648 2296) = 0 := Classical.byContradiction (fun hw => l995 k hw s2641 s2644 s2648)
    have s2651 : (v k 648 2297) ≠ 0 := (fun hw => l2651 k hw s995)
    have s3019 : (v k 1296 4594) ≠ 1 := (fun hw => l3019 k hw s3172 s2651)
    have s3022 : (v k 1296 4594) ≠ 2 := (fun hw => l3022 k hw s3172 s2651)
    have s2671 : (v k 648 2298) ≠ 2 := (fun hw => l2671 k hw s2651 s2124 s3164)
    have s2676 : (v k 648 2298) ≠ 3 := (fun hw => l2676 k hw s2651 s2124 s3164)
    have s3034 : (v k 1296 4595) ≠ 2 := (fun hw => l3034 k hw s3019)
    have s1226 : (v k 1296 4594) = 0 := Classical.byContradiction (fun hw => l1226 k hw s3019 s3022 s3173)
    have s1009 : (v k 648 2298) = 0 := Classical.byContradiction (fun hw => l1009 k hw s2666 s2671 s2676)
    have s3029 : (v k 1296 4595) ≠ 0 := (fun hw => l3029 k hw s1226)
    have s3040 : (v k 1296 4596) ≠ 0 := (fun hw => l3040 k hw s1009)
    have s1233 : (v k 1296 4595) = 1 := Classical.byContradiction (fun hw => l1233 k s3029 hw s3034 s3063)
    have s1240 : (v k 1296 4596) = 1 := Classical.byContradiction (fun hw => l1240 k s3040 hw s3122 s3062)
    exact l3042 k s1240 s1233

private theorem l3175 (k : Nat) (h : Excluded k) : ((v k 108 381) ≠ 0) → ((v k 72 253) = 0) → False := by
    intro a0 a1
    have s3174 : (v k 108 380) ≠ 0 := (fun hw => l3174 k h hw)
    have s3102 : (v k 216 762) ≠ 0 := (fun hw => l3102 k h hw)
    have s1838 : (v k 216 759) ≠ 0 := (fun hw => l1838 k hw a1)
    have s1855 : (v k 216 760) ≠ 1 := (fun hw => l1855 k hw s1838 s3174)
    have s1873 : (v k 216 761) ≠ 3 := (fun hw => l1873 k hw s1855)
    have s1870 : (v k 216 761) ≠ 2 := (fun hw => l1870 k hw s1855)
    have s3082 : (v k 216 760) = 0 := Classical.byContradiction (fun hw => l3082 k s1838 s3174 hw)
    have s1865 : (v k 216 761) ≠ 0 := (fun hw => l1865 k hw s3082)
    have s505 : (v k 216 761) = 1 := Classical.byContradiction (fun hw => l505 k s1865 hw s1870 s1873)
    have s1878 : (v k 216 762) ≠ 1 := (fun hw => l1878 k hw s505)
    have s1475 : (v k 72 254) ≠ 0 := (fun hw => l1475 k hw a1)
    have s1885 : (v k 216 762) ≠ 2 := (fun hw => l1885 k hw s1865 a0 s1475)
    have s1890 : (v k 216 762) ≠ 3 := (fun hw => l1890 k hw s1865 a0 s1475)
    exact l512 k s3102 s1878 s1885 s1890

private theorem l3176 (k : Nat) (h : Excluded k) : ((v k 648 2297) ≠ 0) → ((v k 108 382) ≠ 0) → False := by
    intro a0 a1
    have s3124 : (v k 216 765) ≠ 1 := (fun hw => l3124 k h hw)
    have s3162 : (v k 216 766) ≠ 3 := (fun hw => l3162 k h hw)
    have s3172 : (v k 1296 4593) ≠ 0 := (fun hw => l3172 k h hw)
    have s3164 : (v k 216 766) ≠ 0 := (fun hw => l3164 k h hw)
    have s3173 : (v k 1296 4594) ≠ 3 := (fun hw => l3173 k h hw)
    have s3063 : (v k 1296 4595) ≠ 3 := (fun hw => l3063 k hw)
    have s3062 : (v k 1296 4596) ≠ 3 := (fun hw => l3062 k h hw)
    have s3122 : (v k 1296 4596) ≠ 2 := (fun hw => l3122 k h hw)
    have s1655 : (v k 108 383) ≠ 1 := (fun hw => l1655 k hw a1)
    have s1939 : (v k 216 766) ≠ 2 := (fun hw => l1939 k hw s3124 s1655)
    have s540 : (v k 216 766) = 1 := Classical.byContradiction (fun hw => l540 k s3164 hw s1939 s3162)
    have s2666 : (v k 648 2298) ≠ 1 := (fun hw => l2666 k hw s540)
    have s1657 : (v k 108 383) ≠ 2 := (fun hw => l1657 k hw a1)
    have s1660 : (v k 108 383) ≠ 3 := (fun hw => l1660 k hw a1)
    have s316 : (v k 108 383) = 0 := Classical.byContradiction (fun hw => l316 k hw s1655 s1657 s1660)
    have s2124 : (v k 324 1149) ≠ 0 := (fun hw => l2124 k hw s316)
    have s3019 : (v k 1296 4594) ≠ 1 := (fun hw => l3019 k hw s3172 a0)
    have s3022 : (v k 1296 4594) ≠ 2 := (fun hw => l3022 k hw s3172 a0)
    have s2671 : (v k 648 2298) ≠ 2 := (fun hw => l2671 k hw a0 s2124 s3164)
    have s2676 : (v k 648 2298) ≠ 3 := (fun hw => l2676 k hw a0 s2124 s3164)
    have s3034 : (v k 1296 4595) ≠ 2 := (fun hw => l3034 k hw s3019)
    have s1226 : (v k 1296 4594) = 0 := Classical.byContradiction (fun hw => l1226 k hw s3019 s3022 s3173)
    have s1009 : (v k 648 2298) = 0 := Classical.byContradiction (fun hw => l1009 k hw s2666 s2671 s2676)
    have s3029 : (v k 1296 4595) ≠ 0 := (fun hw => l3029 k hw s1226)
    have s3040 : (v k 1296 4596) ≠ 0 := (fun hw => l3040 k hw s1009)
    have s1233 : (v k 1296 4595) = 1 := Classical.byContradiction (fun hw => l1233 k s3029 hw s3034 s3063)
    have s1240 : (v k 1296 4596) = 1 := Classical.byContradiction (fun hw => l1240 k s3040 hw s3122 s3062)
    exact l3042 k s1240 s1233

private theorem l3177 (k : Nat) (h : Excluded k) : ((v k 324 1148) ≠ 0) → ((v k 648 2296) ≠ 0) → False := by
    intro a0 a1
    have s3166 : (v k 648 2295) ≠ 0 := (fun hw => l3166 k h hw)
    have s2641 : (v k 648 2296) ≠ 1 := (fun hw => l2641 k hw s3166 a0)
    have s2644 : (v k 648 2296) ≠ 2 := (fun hw => l2644 k hw s3166 a0)
    have s2648 : (v k 648 2296) ≠ 3 := (fun hw => l2648 k hw s3166 a0)
    exact l995 k a1 s2641 s2644 s2648

private theorem l3178 (k : Nat) : ((v k 324 1146) ≠ 0) → ((v k 324 1147) ≠ 0) → False := by
    intro a0 a1
    have s2101 : (v k 324 1147) ≠ 1 := (fun hw => l2101 k hw a0)
    have s2103 : (v k 324 1147) ≠ 2 := (fun hw => l2103 k hw a0)
    have s2106 : (v k 324 1147) ≠ 3 := (fun hw => l2106 k hw a0)
    exact l652 k a1 s2101 s2103 s2106

private theorem l3180 (k : Nat) : ((v k 36 126) ≠ 0) → ((v k 36 127) ≠ 1) → ((v k 36 127) ≠ 0) → False := by
    intro a0 a1 a2
    have s1299 : (v k 36 127) ≠ 2 := (fun hw => l1299 k hw a0)
    have s1302 : (v k 36 127) ≠ 3 := (fun hw => l1302 k hw a0)
    exact l78 k a2 a1 s1299 s1302

private theorem l3181 (k : Nat) : ((v k 36 127) ≠ 1) → ((v k 36 127) ≠ 0) → False := by
    intro a0 a1
    have s3180 : (v k 36 126) = 0 := Classical.byContradiction (fun hw => l3180 k hw a0 a1)
    have s72 : (v k 36 126) ≠ 1 := (fun hw => l72 k s3180 hw)
    have s1300 : (v k 36 127) ≠ 2 := (fun hw => l1300 k hw s72)
    have s1303 : (v k 36 127) ≠ 3 := (fun hw => l1303 k hw s72)
    exact l78 k a1 a0 s1300 s1303

private theorem l3182 (k : Nat) : ((v k 48 168) ≠ 0) → ((v k 48 169) ≠ 1) → ((v k 48 169) ≠ 0) → False := by
    intro a0 a1 a2
    have s1327 : (v k 48 169) ≠ 2 := (fun hw => l1327 k hw a0)
    have s1330 : (v k 48 169) ≠ 3 := (fun hw => l1330 k hw a0)
    exact l99 k a2 a1 s1327 s1330

private theorem l3183 (k : Nat) : ((v k 48 169) ≠ 1) → ((v k 48 169) ≠ 0) → False := by
    intro a0 a1
    have s3182 : (v k 48 168) = 0 := Classical.byContradiction (fun hw => l3182 k hw a0 a1)
    have s93 : (v k 48 168) ≠ 1 := (fun hw => l93 k s3182 hw)
    have s1328 : (v k 48 169) ≠ 2 := (fun hw => l1328 k hw s93)
    have s1331 : (v k 48 169) ≠ 3 := (fun hw => l1331 k hw s93)
    exact l99 k a1 a0 s1328 s1331

private theorem l3184 (k : Nat) (h : Excluded k) : ((v k 144 507) = 0) → ((v k 72 252) ≠ 0) → False := by
    intro a0 a1
    have s3166 : (v k 648 2295) ≠ 0 := (fun hw => l3166 k h hw)
    have s3124 : (v k 216 765) ≠ 1 := (fun hw => l3124 k h hw)
    have s3103 : (v k 216 764) ≠ 0 := (fun hw => l3103 k h hw)
    have s3069 : (v k 1296 4585) ≠ 3 := (fun hw => l3069 k hw)
    have s3068 : (v k 1296 4587) ≠ 3 := (fun hw => l3068 k hw)
    have s3061 : (v k 1296 4590) ≠ 3 := (fun hw => l3061 k h hw)
    have s3165 : (v k 432 1530) ≠ 0 := (fun hw => l3165 k h hw)
    have s3067 : (v k 432 1529) ≠ 2 := (fun hw => l3067 k hw)
    have s3161 : (v k 216 765) ≠ 2 := (fun hw => l3161 k h hw)
    have s3155 : (v k 24 85) ≠ 2 := (fun hw => l3155 k h hw)
    have s3158 : (v k 48 170) ≠ 0 := (fun hw => l3158 k h hw)
    have s3085 : (v k 72 253) = 0 := Classical.byContradiction (fun hw => l3085 k a1 hw)
    have s1475 : (v k 72 254) ≠ 0 := (fun hw => l1475 k hw s3085)
    have s3105 : (v k 72 254) ≠ 3 := (fun hw => l3105 k hw a1)
    have s3175 : (v k 108 381) = 0 := Classical.byContradiction (fun hw => l3175 k h hw s3085)
    have s1626 : (v k 36 127) ≠ 0 := (fun hw => l1626 k s3175 hw)
    have s3181 : (v k 36 127) = 1 := Classical.byContradiction (fun hw => l3181 k hw s1626)
    have s1478 : (v k 72 254) ≠ 1 := (fun hw => l1478 k hw s3181)
    have s218 : (v k 72 254) = 2 := Classical.byContradiction (fun hw => l218 k s1475 s1478 hw s3105)
    have s1683 : (v k 144 508) ≠ 2 := (fun hw => l1683 k hw s218)
    have s1700 : (v k 144 509) ≠ 3 := (fun hw => l1700 k hw s1683)
    have s1639 : (v k 108 382) ≠ 0 := (fun hw => l1639 k hw s3175)
    have s3176 : (v k 648 2297) = 0 := Classical.byContradiction (fun hw => l3176 k h hw s1639)
    have s2651 : (v k 648 2296) ≠ 0 := (fun hw => l2651 k s3176 hw)
    have s3177 : (v k 324 1148) = 0 := Classical.byContradiction (fun hw => l3177 k h hw s2651)
    have s2109 : (v k 324 1147) ≠ 0 := (fun hw => l2109 k s3177 hw)
    have s3178 : (v k 324 1146) = 0 := Classical.byContradiction (fun hw => l3178 k hw s2109)
    have s646 : (v k 324 1146) ≠ 1 := (fun hw => l646 k s3178 hw)
    have s2107 : (v k 324 1147) ≠ 3 := (fun hw => l2107 k hw s646)
    have s2104 : (v k 324 1147) ≠ 2 := (fun hw => l2104 k hw s646)
    have s652 : (v k 324 1147) = 1 := Classical.byContradiction (fun hw => l652 k s2109 hw s2104 s2107)
    have s2612 : (v k 648 2294) ≠ 1 := (fun hw => l2612 k hw s652)
    have s2631 : (v k 648 2295) ≠ 2 := (fun hw => l2631 k hw s2612 s3124)
    have s2635 : (v k 648 2295) ≠ 3 := (fun hw => l2635 k hw s2612 s3124)
    have s988 : (v k 648 2295) = 1 := Classical.byContradiction (fun hw => l988 k s3166 hw s2631 s2635)
    have s2987 : (v k 1296 4590) ≠ 1 := (fun hw => l2987 k hw s988)
    have s1664 : (v k 48 169) ≠ 0 := (fun hw => l1664 k a0 hw)
    have s1677 : (v k 144 508) ≠ 0 := (fun hw => l1677 k hw a0)
    have s1693 : (v k 144 509) ≠ 1 := (fun hw => l1693 k hw s1677)
    have s1695 : (v k 144 509) ≠ 2 := (fun hw => l1695 k hw s1677)
    have s358 : (v k 144 509) = 0 := Classical.byContradiction (fun hw => l358 k hw s1693 s1695 s1700)
    have s2306 : (v k 432 1527) ≠ 0 := (fun hw => l2306 k hw s358)
    have s2323 : (v k 432 1528) ≠ 1 := (fun hw => l2323 k hw s2306 s3103)
    have s2326 : (v k 432 1528) ≠ 2 := (fun hw => l2326 k hw s2306 s3103)
    have s2330 : (v k 432 1528) ≠ 3 := (fun hw => l2330 k hw s2306 s3103)
    have s2341 : (v k 432 1529) ≠ 3 := (fun hw => l2341 k hw s2323)
    have s792 : (v k 432 1528) = 0 := Classical.byContradiction (fun hw => l792 k hw s2323 s2326 s2330)
    have s2333 : (v k 432 1529) ≠ 0 := (fun hw => l2333 k hw s792)
    have s2905 : (v k 1296 4584) ≠ 0 := (fun hw => l2905 k hw s792)
    have s799 : (v k 432 1529) = 1 := Classical.byContradiction (fun hw => l799 k s2333 hw s3067 s2341)
    have s2923 : (v k 1296 4585) ≠ 1 := (fun hw => l2923 k hw s2905)
    have s2925 : (v k 1296 4585) ≠ 2 := (fun hw => l2925 k hw s2905)
    have s2346 : (v k 432 1530) ≠ 1 := (fun hw => l2346 k hw s799)
    have s2948 : (v k 1296 4587) ≠ 1 := (fun hw => l2948 k hw s799)
    have s1170 : (v k 1296 4585) = 0 := Classical.byContradiction (fun hw => l1170 k hw s2923 s2925 s3069)
    have s2967 : (v k 1296 4588) ≠ 2 := (fun hw => l2967 k hw s2948 s2612)
    have s2931 : (v k 1296 4586) ≠ 0 := (fun hw => l2931 k hw s1170)
    have s2982 : (v k 1296 4589) ≠ 3 := (fun hw => l2982 k hw s2967)
    have s2952 : (v k 1296 4587) ≠ 2 := (fun hw => l2952 k hw s2931 s2333)
    have s1184 : (v k 1296 4587) = 0 := Classical.byContradiction (fun hw => l1184 k hw s2948 s2952 s3068)
    have s2959 : (v k 1296 4588) ≠ 0 := (fun hw => l2959 k hw s1184)
    have s2975 : (v k 1296 4589) ≠ 1 := (fun hw => l2975 k hw s2959)
    have s2977 : (v k 1296 4589) ≠ 2 := (fun hw => l2977 k hw s2959)
    have s1198 : (v k 1296 4589) = 0 := Classical.byContradiction (fun hw => l1198 k hw s2975 s2977 s2982)
    have s2983 : (v k 1296 4590) ≠ 0 := (fun hw => l2983 k hw s1198)
    have s1205 : (v k 1296 4590) = 2 := Classical.byContradiction (fun hw => l1205 k s2983 s2987 hw s3061)
    have s2992 : (v k 432 1530) ≠ 2 := (fun hw => l2992 k s1205 hw)
    have s806 : (v k 432 1530) = 3 := Classical.byContradiction (fun hw => l806 k s3165 s2346 s2992 hw)
    have s2360 : (v k 144 510) = 2 := Classical.byContradiction (fun hw => l2360 k s806 s3067 s3161 hw)
    have s1710 : (v k 48 170) ≠ 2 := (fun hw => l1710 k s2360 hw)
    have s3183 : (v k 48 169) = 1 := Classical.byContradiction (fun hw => l3183 k hw s1664)
    have s103 : (v k 48 169) ≠ 2 := (fun hw => l103 k s3183 hw)
    have s1335 : (v k 48 170) ≠ 1 := (fun hw => l1335 k hw s3183)
    have s1346 : (v k 48 170) ≠ 3 := (fun hw => l1346 k hw s103 s3155)
    exact l106 k s3158 s1335 s1710 s1346

private theorem l3185 (k : Nat) (h : Excluded k) : ((v k 1296 4564) ≠ 1) → ((v k 72 252) ≠ 0) → False := by
    intro a0 a1
    have s3174 : (v k 108 380) ≠ 0 := (fun hw => l3174 k h hw)
    have s3084 : (v k 648 2282) ≠ 0 := (fun hw => l3084 k hw)
    have s3059 : (v k 1296 4566) ≠ 3 := (fun hw => l3059 k h hw)
    have s3073 : (v k 1296 4565) ≠ 3 := (fun hw => l3073 k hw)
    have s3085 : (v k 72 253) = 0 := Classical.byContradiction (fun hw => l3085 k a1 hw)
    have s1838 : (v k 216 759) ≠ 0 := (fun hw => l1838 k hw s3085)
    have s3082 : (v k 216 760) = 0 := Classical.byContradiction (fun hw => l3082 k s1838 s3174 hw)
    have s1865 : (v k 216 761) ≠ 0 := (fun hw => l1865 k hw s3082)
    have s2543 : (v k 648 2283) ≠ 1 := (fun hw => l2543 k hw s3084 s1865)
    have s2550 : (v k 648 2283) ≠ 3 := (fun hw => l2550 k hw s3084 s1865)
    have s2546 : (v k 648 2283) ≠ 2 := (fun hw => l2546 k hw s3084 s1865)
    have s925 : (v k 648 2283) = 0 := Classical.byContradiction (fun hw => l925 k hw s2543 s2546 s2550)
    have s2830 : (v k 1296 4566) ≠ 0 := (fun hw => l2830 k hw s925)
    have s1855 : (v k 216 760) ≠ 1 := (fun hw => l1855 k hw s1838 s3174)
    have s1873 : (v k 216 761) ≠ 3 := (fun hw => l1873 k hw s1855)
    have s1870 : (v k 216 761) ≠ 2 := (fun hw => l1870 k hw s1855)
    have s505 : (v k 216 761) = 1 := Classical.byContradiction (fun hw => l505 k s1865 hw s1870 s1873)
    have s2252 : (v k 432 1522) ≠ 1 := (fun hw => l2252 k hw s505)
    have s2222 : (v k 432 1520) ≠ 0 := (fun hw => l2222 k hw s3082)
    have s3184 : (v k 144 507) ≠ 0 := (fun hw => l3184 k h hw a1)
    have s2242 : (v k 432 1521) ≠ 2 := (fun hw => l2242 k hw s2222 s3184)
    have s2262 : (v k 432 1522) ≠ 3 := (fun hw => l2262 k hw s2242 s1870)
    have s2246 : (v k 432 1521) ≠ 3 := (fun hw => l2246 k hw s2222 s3184)
    have s2239 : (v k 432 1521) ≠ 1 := (fun hw => l2239 k hw s2222 s3184)
    have s743 : (v k 432 1521) = 0 := Classical.byContradiction (fun hw => l743 k hw s2239 s2242 s2246)
    have s2249 : (v k 432 1522) ≠ 0 := (fun hw => l2249 k hw s743)
    have s750 : (v k 432 1522) = 2 := Classical.byContradiction (fun hw => l750 k s2249 s2252 hw s2262)
    have s2838 : (v k 1296 4566) ≠ 2 := (fun hw => l2838 k hw s750)
    have s1114 : (v k 1296 4566) = 1 := Classical.byContradiction (fun hw => l1114 k s2830 hw s2838 s3059)
    have s2832 : (v k 1296 4565) ≠ 1 := (fun hw => l2832 k s1114 hw)
    have s2792 : (v k 1296 4563) ≠ 0 := (fun hw => l2792 k hw s743)
    have s2816 : (v k 1296 4564) ≠ 3 := (fun hw => l2816 k hw s2792 s3084)
    have s2812 : (v k 1296 4564) ≠ 2 := (fun hw => l2812 k hw s2792 s3084)
    have s2824 : (v k 1296 4565) ≠ 2 := (fun hw => l2824 k hw a0)
    have s1100 : (v k 1296 4564) = 0 := Classical.byContradiction (fun hw => l1100 k hw a0 s2812 s2816)
    have s2819 : (v k 1296 4565) ≠ 0 := (fun hw => l2819 k hw s1100)
    exact l1107 k s2819 s2832 s2824 s3073

private theorem l3186 (k : Nat) (h : Excluded k) : ((v k 72 252) ≠ 0) → False := by
    intro a0
    have s3174 : (v k 108 380) ≠ 0 := (fun hw => l3174 k h hw)
    have s3084 : (v k 648 2282) ≠ 0 := (fun hw => l3084 k hw)
    have s3085 : (v k 72 253) = 0 := Classical.byContradiction (fun hw => l3085 k a0 hw)
    have s1838 : (v k 216 759) ≠ 0 := (fun hw => l1838 k hw s3085)
    have s3082 : (v k 216 760) = 0 := Classical.byContradiction (fun hw => l3082 k s1838 s3174 hw)
    have s2222 : (v k 432 1520) ≠ 0 := (fun hw => l2222 k hw s3082)
    have s3184 : (v k 144 507) ≠ 0 := (fun hw => l3184 k h hw a0)
    have s2239 : (v k 432 1521) ≠ 1 := (fun hw => l2239 k hw s2222 s3184)
    have s2242 : (v k 432 1521) ≠ 2 := (fun hw => l2242 k hw s2222 s3184)
    have s2246 : (v k 432 1521) ≠ 3 := (fun hw => l2246 k hw s2222 s3184)
    have s743 : (v k 432 1521) = 0 := Classical.byContradiction (fun hw => l743 k hw s2239 s2242 s2246)
    have s2792 : (v k 1296 4563) ≠ 0 := (fun hw => l2792 k hw s743)
    have s3185 : (v k 1296 4564) = 1 := Classical.byContradiction (fun hw => l3185 k h hw a0)
    exact l2809 k s3185 s2792 s3084

private theorem l3190 (k : Nat) (h : Excluded k) : ((v k 72 251) = 0) → False := by
    intro a0
    have s3186 : (v k 72 252) = 0 := Classical.byContradiction (fun hw => l3186 k h hw)
    exact l1447 k s3186 a0

private theorem l3225 (k : Nat) (h : Excluded k) : ((v k 72 250) ≠ 0) → False := by
    intro a0
    have s3190 : (v k 72 251) ≠ 0 := (fun hw => l3190 k h hw)
    have s1439 : (v k 72 251) ≠ 1 := (fun hw => l1439 k hw a0)
    have s1441 : (v k 72 251) ≠ 2 := (fun hw => l1441 k hw a0)
    have s1444 : (v k 72 251) ≠ 3 := (fun hw => l1444 k hw a0)
    exact l197 k s3190 s1439 s1441 s1444

private theorem l3226 (k : Nat) (h : Excluded k) : ((v k 72 250) = 1) → False := by
    intro a0
    have s3225 : (v k 72 250) = 0 := Classical.byContradiction (fun hw => l3225 k h hw)
    exact l191 k s3225 a0

private theorem l3230 (k : Nat) (h : Excluded k) : ((v k 36 125) = 0) → False := by
    intro a0
    have s3225 : (v k 72 250) = 0 := Classical.byContradiction (fun hw => l3225 k h hw)
    exact l1424 k s3225 a0

private theorem l3231 (k : Nat) (h : Excluded k) : ((v k 216 750) = 0) → False := by
    intro a0
    have s3225 : (v k 72 250) = 0 := Classical.byContradiction (fun hw => l3225 k h hw)
    exact l1769 k a0 s3225

private theorem l3233 (k : Nat) (h : Excluded k) : ((v k 72 251) = 2) → False := by
    intro a0
    have s3226 : (v k 72 250) ≠ 1 := (fun hw => l3226 k h hw)
    exact l1442 k a0 s3226

private theorem l3234 (k : Nat) (h : Excluded k) : ((v k 72 251) = 3) → False := by
    intro a0
    have s3226 : (v k 72 250) ≠ 1 := (fun hw => l3226 k h hw)
    exact l1445 k a0 s3226

private theorem l3235 (k : Nat) (h : Excluded k) : ((v k 36 124) ≠ 0) → False := by
    intro a0
    have s3230 : (v k 36 125) ≠ 0 := (fun hw => l3230 k h hw)
    exact l3143 k a0 s3230

private theorem l3239 (k : Nat) (h : Excluded k) : ((v k 216 751) = 1) → False := by
    intro a0
    have s3231 : (v k 216 750) ≠ 0 := (fun hw => l3231 k h hw)
    exact l1787 k a0 s3231

private theorem l3240 (k : Nat) (h : Excluded k) : ((v k 216 751) = 2) → False := by
    intro a0
    have s3231 : (v k 216 750) ≠ 0 := (fun hw => l3231 k h hw)
    exact l1789 k a0 s3231

private theorem l3241 (k : Nat) (h : Excluded k) : ((v k 216 751) = 3) → False := by
    intro a0
    have s3231 : (v k 216 750) ≠ 0 := (fun hw => l3231 k h hw)
    exact l1792 k a0 s3231

private theorem l3246 (k : Nat) (h : Excluded k) : ((v k 72 251) ≠ 1) → False := by
    intro a0
    have s3233 : (v k 72 251) ≠ 2 := (fun hw => l3233 k h hw)
    have s3190 : (v k 72 251) ≠ 0 := (fun hw => l3190 k h hw)
    have s3234 : (v k 72 251) ≠ 3 := (fun hw => l3234 k h hw)
    exact l197 k s3190 a0 s3233 s3234

private theorem l3252 (k : Nat) (h : Excluded k) : ((v k 108 375) ≠ 0) → False := by
    intro a0
    have s3235 : (v k 36 124) = 0 := Classical.byContradiction (fun hw => l3235 k h hw)
    exact l3145 k s3235 a0

private theorem l3253 (k : Nat) (h : Excluded k) : ((v k 216 751) ≠ 0) → False := by
    intro a0
    have s3239 : (v k 216 751) ≠ 1 := (fun hw => l3239 k h hw)
    have s3241 : (v k 216 751) ≠ 3 := (fun hw => l3241 k h hw)
    have s3240 : (v k 216 751) ≠ 2 := (fun hw => l3240 k h hw)
    exact l456 k a0 s3239 s3240 s3241

private theorem l3255 (k : Nat) (h : Excluded k) : ((v k 216 753) = 1) → False := by
    intro a0
    have s3246 : (v k 72 251) = 1 := Classical.byContradiction (fun hw => l3246 k h hw)
    exact l1812 k a0 s3246

private theorem l3261 (k : Nat) (h : Excluded k) : ((v k 108 376) = 0) → False := by
    intro a0
    have s3252 : (v k 108 375) = 0 := Classical.byContradiction (fun hw => l3252 k h hw)
    exact l1559 k a0 s3252

private theorem l3262 (k : Nat) (h : Excluded k) : ((v k 216 752) = 0) → False := by
    intro a0
    have s3253 : (v k 216 751) = 0 := Classical.byContradiction (fun hw => l3253 k h hw)
    exact l1795 k a0 s3253

private theorem l3267 (k : Nat) (h : Excluded k) : ((v k 108 377) = 1) → False := by
    intro a0
    have s3261 : (v k 108 376) ≠ 0 := (fun hw => l3261 k h hw)
    exact l1575 k a0 s3261

private theorem l3270 (k : Nat) (h : Excluded k) : ((v k 108 377) ≠ 0) → False := by
    intro a0
    have s3261 : (v k 108 376) ≠ 0 := (fun hw => l3261 k h hw)
    exact l3133 k s3261 a0

private theorem l3271 (k : Nat) (h : Excluded k) : ((v k 216 753) = 2) → False := by
    intro a0
    have s3262 : (v k 216 752) ≠ 0 := (fun hw => l3262 k h hw)
    have s3190 : (v k 72 251) ≠ 0 := (fun hw => l3190 k h hw)
    exact l1816 k a0 s3262 s3190

private theorem l3272 (k : Nat) (h : Excluded k) : ((v k 216 753) = 3) → False := by
    intro a0
    have s3262 : (v k 216 752) ≠ 0 := (fun hw => l3262 k h hw)
    have s3190 : (v k 72 251) ≠ 0 := (fun hw => l3190 k h hw)
    exact l1820 k a0 s3262 s3190

private theorem l3273 (k : Nat) (h : Excluded k) : ((v k 216 754) = 2) → False := by
    intro a0
    have s3267 : (v k 108 377) ≠ 1 := (fun hw => l3267 k h hw)
    have s3255 : (v k 216 753) ≠ 1 := (fun hw => l3255 k h hw)
    exact l1831 k a0 s3255 s3267

private theorem l3274 (k : Nat) (h : Excluded k) : ((v k 216 754) = 3) → False := by
    intro a0
    have s3267 : (v k 108 377) ≠ 1 := (fun hw => l3267 k h hw)
    have s3255 : (v k 216 753) ≠ 1 := (fun hw => l3255 k h hw)
    exact l1835 k a0 s3255 s3267

private theorem l3276 (k : Nat) (h : Excluded k) : ((v k 216 754) = 0) → False := by
    intro a0
    have s3270 : (v k 108 377) = 0 := Classical.byContradiction (fun hw => l3270 k h hw)
    exact l1824 k a0 s3270

private theorem l3277 (k : Nat) (h : Excluded k) : ((v k 324 1131) = 0) → False := by
    intro a0
    have s3270 : (v k 108 377) = 0 := Classical.byContradiction (fun hw => l3270 k h hw)
    exact l1988 k a0 s3270

private theorem l3278 (k : Nat) (h : Excluded k) : ((v k 216 753) ≠ 0) → False := by
    intro a0
    have s3271 : (v k 216 753) ≠ 2 := (fun hw => l3271 k h hw)
    have s3255 : (v k 216 753) ≠ 1 := (fun hw => l3255 k h hw)
    have s3272 : (v k 216 753) ≠ 3 := (fun hw => l3272 k h hw)
    exact l470 k a0 s3255 s3271 s3272

private theorem l3283 (k : Nat) (h : Excluded k) : ((v k 216 754) ≠ 1) → False := by
    intro a0
    have s3276 : (v k 216 754) ≠ 0 := (fun hw => l3276 k h hw)
    have s3273 : (v k 216 754) ≠ 2 := (fun hw => l3273 k h hw)
    have s3274 : (v k 216 754) ≠ 3 := (fun hw => l3274 k h hw)
    exact l477 k s3276 a0 s3273 s3274

private theorem l3284 (k : Nat) (h : Excluded k) : ((v k 432 1506) = 0) → False := by
    intro a0
    have s3278 : (v k 216 753) = 0 := Classical.byContradiction (fun hw => l3278 k h hw)
    exact l2180 k a0 s3278

private theorem l3285 (k : Nat) (h : Excluded k) : ((v k 648 2259) = 0) → False := by
    intro a0
    have s3278 : (v k 216 753) = 0 := Classical.byContradiction (fun hw => l3278 k h hw)
    exact l2442 k a0 s3278

private theorem l3286 (k : Nat) (h : Excluded k) : ((v k 432 1508) = 1) → False := by
    intro a0
    have s3283 : (v k 216 754) = 1 := Classical.byContradiction (fun hw => l3283 k h hw)
    exact l2210 k a0 s3283

private theorem l3287 (k : Nat) (h : Excluded k) : ((v k 648 2262) = 1) → False := by
    intro a0
    have s3283 : (v k 216 754) = 1 := Classical.byContradiction (fun hw => l3283 k h hw)
    exact l2484 k a0 s3283

private theorem l3288 (k : Nat) (h : Excluded k) : ((v k 432 1507) = 1) → False := by
    intro a0
    have s3284 : (v k 432 1506) ≠ 0 := (fun hw => l3284 k h hw)
    exact l2199 k a0 s3284

private theorem l3289 (k : Nat) (h : Excluded k) : ((v k 432 1507) = 2) → False := by
    intro a0
    have s3284 : (v k 432 1506) ≠ 0 := (fun hw => l3284 k h hw)
    exact l2201 k a0 s3284

private theorem l3290 (k : Nat) (h : Excluded k) : ((v k 432 1507) = 3) → False := by
    intro a0
    have s3284 : (v k 432 1506) ≠ 0 := (fun hw => l3284 k h hw)
    exact l2204 k a0 s3284

private theorem l3294 (k : Nat) (h : Excluded k) : ((v k 648 2260) ≠ 0) → False := by
    intro a0
    have s3285 : (v k 648 2259) ≠ 0 := (fun hw => l3285 k h hw)
    have s3131 : (v k 324 1130) ≠ 0 := (fun hw => l3131 k hw)
    exact l3129 k s3131 a0 s3285

private theorem l3295 (k : Nat) (h : Excluded k) : ((v k 432 1508) = 3) → False := by
    intro a0
    have s3289 : (v k 432 1507) ≠ 2 := (fun hw => l3289 k h hw)
    have s3273 : (v k 216 754) ≠ 2 := (fun hw => l3273 k h hw)
    exact l2220 k a0 s3289 s3273

private theorem l3296 (k : Nat) (h : Excluded k) : ((v k 432 1507) ≠ 0) → False := by
    intro a0
    have s3289 : (v k 432 1507) ≠ 2 := (fun hw => l3289 k h hw)
    have s3288 : (v k 432 1507) ≠ 1 := (fun hw => l3288 k h hw)
    have s3290 : (v k 432 1507) ≠ 3 := (fun hw => l3290 k h hw)
    exact l715 k a0 s3288 s3289 s3290

private theorem l3299 (k : Nat) (h : Excluded k) : ((v k 648 2261) = 0) → False := by
    intro a0
    have s3294 : (v k 648 2260) = 0 := Classical.byContradiction (fun hw => l3294 k h hw)
    exact l2469 k a0 s3294

private theorem l3300 (k : Nat) (h : Excluded k) : ((v k 432 1508) = 0) → False := by
    intro a0
    have s3296 : (v k 432 1507) = 0 := Classical.byContradiction (fun hw => l3296 k h hw)
    exact l2207 k a0 s3296

private theorem l3301 (k : Nat) (h : Excluded k) : ((v k 1296 4521) = 0) → False := by
    intro a0
    have s3296 : (v k 432 1507) = 0 := Classical.byContradiction (fun hw => l3296 k h hw)
    exact l2736 k a0 s3296

private theorem l3303 (k : Nat) (h : Excluded k) : ((v k 648 2262) = 2) → False := by
    intro a0
    have s3299 : (v k 648 2261) ≠ 0 := (fun hw => l3299 k h hw)
    have s3277 : (v k 324 1131) ≠ 0 := (fun hw => l3277 k h hw)
    have s3276 : (v k 216 754) ≠ 0 := (fun hw => l3276 k h hw)
    exact l2489 k a0 s3299 s3277 s3276

private theorem l3304 (k : Nat) (h : Excluded k) : ((v k 648 2262) = 3) → False := by
    intro a0
    have s3299 : (v k 648 2261) ≠ 0 := (fun hw => l3299 k h hw)
    have s3277 : (v k 324 1131) ≠ 0 := (fun hw => l3277 k h hw)
    have s3276 : (v k 216 754) ≠ 0 := (fun hw => l3276 k h hw)
    exact l2494 k a0 s3299 s3277 s3276

private theorem l3305 (k : Nat) (h : Excluded k) : ((v k 432 1508) ≠ 2) → False := by
    intro a0
    have s3300 : (v k 432 1508) ≠ 0 := (fun hw => l3300 k h hw)
    have s3286 : (v k 432 1508) ≠ 1 := (fun hw => l3286 k h hw)
    have s3295 : (v k 432 1508) ≠ 3 := (fun hw => l3295 k h hw)
    exact l722 k s3300 s3286 a0 s3295

private theorem l3306 (k : Nat) (h : Excluded k) : ((v k 1296 4522) = 2) → False := by
    intro a0
    have s3301 : (v k 1296 4521) ≠ 0 := (fun hw => l3301 k h hw)
    have s3299 : (v k 648 2261) ≠ 0 := (fun hw => l3299 k h hw)
    exact l2756 k a0 s3301 s3299

private theorem l3307 (k : Nat) (h : Excluded k) : ((v k 1296 4522) = 1) → False := by
    intro a0
    have s3301 : (v k 1296 4521) ≠ 0 := (fun hw => l3301 k h hw)
    have s3299 : (v k 648 2261) ≠ 0 := (fun hw => l3299 k h hw)
    exact l2753 k a0 s3301 s3299

private theorem l3308 (k : Nat) (h : Excluded k) : ((v k 1296 4522) = 3) → False := by
    intro a0
    have s3301 : (v k 1296 4521) ≠ 0 := (fun hw => l3301 k h hw)
    have s3299 : (v k 648 2261) ≠ 0 := (fun hw => l3299 k h hw)
    exact l2760 k a0 s3301 s3299

private theorem l3309 (k : Nat) (h : Excluded k) : ((v k 648 2262) ≠ 0) → False := by
    intro a0
    have s3304 : (v k 648 2262) ≠ 3 := (fun hw => l3304 k h hw)
    have s3303 : (v k 648 2262) ≠ 2 := (fun hw => l3303 k h hw)
    have s3287 : (v k 648 2262) ≠ 1 := (fun hw => l3287 k h hw)
    exact l890 k a0 s3287 s3303 s3304

private theorem l3310 (k : Nat) (h : Excluded k) : ((v k 1296 4524) = 2) → False := by
    intro a0
    have s3305 : (v k 432 1508) = 2 := Classical.byContradiction (fun hw => l3305 k h hw)
    exact l2782 k a0 s3305

private theorem l3311 (k : Nat) (h : Excluded k) : ((v k 1296 4522) ≠ 0) → False := by
    intro a0
    have s3306 : (v k 1296 4522) ≠ 2 := (fun hw => l3306 k h hw)
    have s3307 : (v k 1296 4522) ≠ 1 := (fun hw => l3307 k h hw)
    have s3308 : (v k 1296 4522) ≠ 3 := (fun hw => l3308 k h hw)
    exact l1065 k a0 s3307 s3306 s3308

private theorem l3312 (k : Nat) (h : Excluded k) : ((v k 1296 4523) = 2) → False := by
    intro a0
    have s3307 : (v k 1296 4522) ≠ 1 := (fun hw => l3307 k h hw)
    exact l2768 k a0 s3307

private theorem l3313 (k : Nat) (h : Excluded k) : ((v k 1296 4524) = 0) → False := by
    intro a0
    have s3309 : (v k 648 2262) = 0 := Classical.byContradiction (fun hw => l3309 k h hw)
    exact l2774 k a0 s3309

private theorem l3314 (k : Nat) (h : Excluded k) : ((v k 1296 4523) = 0) → False := by
    intro a0
    have s3311 : (v k 1296 4522) = 0 := Classical.byContradiction (fun hw => l3311 k h hw)
    exact l2763 k a0 s3311

private theorem l3315 (k : Nat) (h : Excluded k) : ((v k 1296 4524) ≠ 1) → False := by
    intro a0
    have s3313 : (v k 1296 4524) ≠ 0 := (fun hw => l3313 k h hw)
    have s3310 : (v k 1296 4524) ≠ 2 := (fun hw => l3310 k h hw)
    have s3058 : (v k 1296 4524) ≠ 3 := (fun hw => l3058 k h hw)
    exact l1079 k s3313 a0 s3310 s3058

private theorem l3316 (k : Nat) (h : Excluded k) : ((v k 1296 4523) ≠ 1) → False := by
    intro a0
    have s3314 : (v k 1296 4523) ≠ 0 := (fun hw => l3314 k h hw)
    have s3312 : (v k 1296 4523) ≠ 2 := (fun hw => l3312 k h hw)
    have s3076 : (v k 1296 4523) ≠ 3 := (fun hw => l3076 k hw)
    exact l1072 k s3314 a0 s3312 s3076

private theorem l3317 (k : Nat) (h : Excluded k) : False := by
    have s3315 : (v k 1296 4524) = 1 := Classical.byContradiction (fun hw => l3315 k h hw)
    have s3316 : (v k 1296 4523) = 1 := Classical.byContradiction (fun hw => l3316 k h hw)
    exact l2776 k s3315 s3316

end W04

/-- A certified window for indices in [4362,4506), modulo translation by 1296. -/

theorem window04 (k n : Nat) (lo : 1296*k+4362 ≤ n) (hi : n < 1296*k+4506) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W04.l3317 k
  exact ⟨avoid 4506 (by omega) (by omega),
    avoid 4524 (by omega) (by omega),
    avoid 4566 (by omega) (by omega),
    avoid 4578 (by omega) (by omega),
    avoid 4590 (by omega) (by omega),
    avoid 4596 (by omega) (by omega)⟩

end IMark

end NHLocal
