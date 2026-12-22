import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow02

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow02.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W02

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4344 ≠ 3 ∧ v k 1296 4362 ≠ 3 ∧ v k 1296 4398 ≠ 3 ∧ v k 1296 4404 ≠ 3

private theorem l30 (k : Nat) : ((v k 18 58) = 0) → ((v k 18 58) = 1) → False := distinct01 (v k 18 58)

private theorem l31 (k : Nat) : ((v k 18 58) = 0) → ((v k 18 58) = 2) → False := distinct02 (v k 18 58)

private theorem l36 (k : Nat) : ((v k 18 59) ≠ 0) → ((v k 18 59) ≠ 1) → ((v k 18 59) ≠ 2) → ((v k 18 59) ≠ 3) → False := allVals (v k 18 59)

private theorem l37 (k : Nat) : ((v k 18 59) = 0) → ((v k 18 59) = 1) → False := distinct01 (v k 18 59)

private theorem l44 (k : Nat) : ((v k 18 60) = 0) → ((v k 18 60) = 1) → False := distinct01 (v k 18 60)

private theorem l50 (k : Nat) : ((v k 18 61) ≠ 0) → ((v k 18 61) ≠ 1) → ((v k 18 61) ≠ 2) → ((v k 18 61) ≠ 3) → False := allVals (v k 18 61)

private theorem l51 (k : Nat) : ((v k 18 61) = 0) → ((v k 18 61) = 1) → False := distinct01 (v k 18 61)

private theorem l120 (k : Nat) : ((v k 36 117) ≠ 0) → ((v k 36 117) ≠ 1) → ((v k 36 117) ≠ 2) → ((v k 36 117) ≠ 3) → False := allVals (v k 36 117)

private theorem l134 (k : Nat) : ((v k 36 119) ≠ 0) → ((v k 36 119) ≠ 1) → ((v k 36 119) ≠ 2) → ((v k 36 119) ≠ 3) → False := allVals (v k 36 119)

private theorem l141 (k : Nat) : ((v k 36 120) ≠ 0) → ((v k 36 120) ≠ 1) → ((v k 36 120) ≠ 2) → ((v k 36 120) ≠ 3) → False := allVals (v k 36 120)

private theorem l142 (k : Nat) : ((v k 36 120) = 0) → ((v k 36 120) = 1) → False := distinct01 (v k 36 120)

private theorem l148 (k : Nat) : ((v k 36 121) ≠ 0) → ((v k 36 121) ≠ 1) → ((v k 36 121) ≠ 2) → ((v k 36 121) ≠ 3) → False := allVals (v k 36 121)

private theorem l169 (k : Nat) : ((v k 48 161) ≠ 0) → ((v k 48 161) ≠ 1) → ((v k 48 161) ≠ 2) → ((v k 48 161) ≠ 3) → False := allVals (v k 48 161)

private theorem l183 (k : Nat) : ((v k 48 163) ≠ 0) → ((v k 48 163) ≠ 1) → ((v k 48 163) ≠ 2) → ((v k 48 163) ≠ 3) → False := allVals (v k 48 163)

private theorem l204 (k : Nat) : ((v k 54 175) ≠ 0) → ((v k 54 175) ≠ 1) → ((v k 54 175) ≠ 2) → ((v k 54 175) ≠ 3) → False := allVals (v k 54 175)

private theorem l213 (k : Nat) : ((v k 54 176) = 0) → ((v k 54 176) = 2) → False := distinct02 (v k 54 176)

private theorem l215 (k : Nat) : ((v k 54 176) = 1) → ((v k 54 176) = 2) → False := distinct12 (v k 54 176)

private theorem l218 (k : Nat) : ((v k 54 177) ≠ 0) → ((v k 54 177) ≠ 1) → ((v k 54 177) ≠ 2) → ((v k 54 177) ≠ 3) → False := allVals (v k 54 177)

private theorem l226 (k : Nat) : ((v k 54 178) = 0) → ((v k 54 178) = 1) → False := distinct01 (v k 54 178)

private theorem l232 (k : Nat) : ((v k 54 179) ≠ 0) → ((v k 54 179) ≠ 1) → ((v k 54 179) ≠ 2) → ((v k 54 179) ≠ 3) → False := allVals (v k 54 179)

private theorem l246 (k : Nat) : ((v k 54 181) ≠ 0) → ((v k 54 181) ≠ 1) → ((v k 54 181) ≠ 2) → ((v k 54 181) ≠ 3) → False := allVals (v k 54 181)

private theorem l260 (k : Nat) : ((v k 54 183) ≠ 0) → ((v k 54 183) ≠ 1) → ((v k 54 183) ≠ 2) → ((v k 54 183) ≠ 3) → False := allVals (v k 54 183)

private theorem l276 (k : Nat) : ((v k 72 238) = 0) → ((v k 72 238) = 2) → False := distinct02 (v k 72 238)

private theorem l281 (k : Nat) : ((v k 72 239) ≠ 0) → ((v k 72 239) ≠ 1) → ((v k 72 239) ≠ 2) → ((v k 72 239) ≠ 3) → False := allVals (v k 72 239)

private theorem l295 (k : Nat) : ((v k 72 241) ≠ 0) → ((v k 72 241) ≠ 1) → ((v k 72 241) ≠ 2) → ((v k 72 241) ≠ 3) → False := allVals (v k 72 241)

private theorem l309 (k : Nat) : ((v k 72 243) ≠ 0) → ((v k 72 243) ≠ 1) → ((v k 72 243) ≠ 2) → ((v k 72 243) ≠ 3) → False := allVals (v k 72 243)

private theorem l331 (k : Nat) : ((v k 108 360) = 0) → ((v k 108 360) = 1) → False := distinct01 (v k 108 360)

private theorem l337 (k : Nat) : ((v k 108 361) ≠ 0) → ((v k 108 361) ≠ 1) → ((v k 108 361) ≠ 2) → ((v k 108 361) ≠ 3) → False := allVals (v k 108 361)

private theorem l344 (k : Nat) : ((v k 108 362) ≠ 0) → ((v k 108 362) ≠ 1) → ((v k 108 362) ≠ 2) → ((v k 108 362) ≠ 3) → False := allVals (v k 108 362)

private theorem l351 (k : Nat) : ((v k 108 363) ≠ 0) → ((v k 108 363) ≠ 1) → ((v k 108 363) ≠ 2) → ((v k 108 363) ≠ 3) → False := allVals (v k 108 363)

private theorem l358 (k : Nat) : ((v k 108 364) ≠ 0) → ((v k 108 364) ≠ 1) → ((v k 108 364) ≠ 2) → ((v k 108 364) ≠ 3) → False := allVals (v k 108 364)

private theorem l359 (k : Nat) : ((v k 108 364) = 0) → ((v k 108 364) = 1) → False := distinct01 (v k 108 364)

private theorem l365 (k : Nat) : ((v k 108 365) ≠ 0) → ((v k 108 365) ≠ 1) → ((v k 108 365) ≠ 2) → ((v k 108 365) ≠ 3) → False := allVals (v k 108 365)

private theorem l373 (k : Nat) : ((v k 108 366) = 0) → ((v k 108 366) = 1) → False := distinct01 (v k 108 366)

private theorem l374 (k : Nat) : ((v k 108 366) = 0) → ((v k 108 366) = 2) → False := distinct02 (v k 108 366)

private theorem l379 (k : Nat) : ((v k 108 367) ≠ 0) → ((v k 108 367) ≠ 1) → ((v k 108 367) ≠ 2) → ((v k 108 367) ≠ 3) → False := allVals (v k 108 367)

private theorem l380 (k : Nat) : ((v k 108 367) = 0) → ((v k 108 367) = 1) → False := distinct01 (v k 108 367)

private theorem l381 (k : Nat) : ((v k 108 367) = 0) → ((v k 108 367) = 2) → False := distinct02 (v k 108 367)

private theorem l395 (k : Nat) : ((v k 144 480) = 0) → ((v k 144 480) = 2) → False := distinct02 (v k 144 480)

private theorem l400 (k : Nat) : ((v k 144 481) ≠ 0) → ((v k 144 481) ≠ 1) → ((v k 144 481) ≠ 2) → ((v k 144 481) ≠ 3) → False := allVals (v k 144 481)

private theorem l407 (k : Nat) : ((v k 144 482) ≠ 0) → ((v k 144 482) ≠ 1) → ((v k 144 482) ≠ 2) → ((v k 144 482) ≠ 3) → False := allVals (v k 144 482)

private theorem l430 (k : Nat) : ((v k 144 489) = 0) → ((v k 144 489) = 2) → False := distinct02 (v k 144 489)

private theorem l463 (k : Nat) : ((v k 162 549) ≠ 0) → ((v k 162 549) ≠ 1) → ((v k 162 549) ≠ 2) → ((v k 162 549) ≠ 3) → False := allVals (v k 162 549)

private theorem l481 (k : Nat) : ((v k 216 721) = 1) → ((v k 216 721) = 2) → False := distinct12 (v k 216 721)

private theorem l484 (k : Nat) : ((v k 216 722) ≠ 0) → ((v k 216 722) ≠ 1) → ((v k 216 722) ≠ 2) → ((v k 216 722) ≠ 3) → False := allVals (v k 216 722)

private theorem l491 (k : Nat) : ((v k 216 723) ≠ 0) → ((v k 216 723) ≠ 1) → ((v k 216 723) ≠ 2) → ((v k 216 723) ≠ 3) → False := allVals (v k 216 723)

private theorem l492 (k : Nat) : ((v k 216 723) = 0) → ((v k 216 723) = 1) → False := distinct01 (v k 216 723)

private theorem l493 (k : Nat) : ((v k 216 723) = 0) → ((v k 216 723) = 2) → False := distinct02 (v k 216 723)

private theorem l495 (k : Nat) : ((v k 216 723) = 1) → ((v k 216 723) = 2) → False := distinct12 (v k 216 723)

private theorem l498 (k : Nat) : ((v k 216 724) ≠ 0) → ((v k 216 724) ≠ 1) → ((v k 216 724) ≠ 2) → ((v k 216 724) ≠ 3) → False := allVals (v k 216 724)

private theorem l499 (k : Nat) : ((v k 216 724) = 0) → ((v k 216 724) = 1) → False := distinct01 (v k 216 724)

private theorem l512 (k : Nat) : ((v k 216 726) ≠ 0) → ((v k 216 726) ≠ 1) → ((v k 216 726) ≠ 2) → ((v k 216 726) ≠ 3) → False := allVals (v k 216 726)

private theorem l519 (k : Nat) : ((v k 216 727) ≠ 0) → ((v k 216 727) ≠ 1) → ((v k 216 727) ≠ 2) → ((v k 216 727) ≠ 3) → False := allVals (v k 216 727)

private theorem l526 (k : Nat) : ((v k 216 728) ≠ 0) → ((v k 216 728) ≠ 1) → ((v k 216 728) ≠ 2) → ((v k 216 728) ≠ 3) → False := allVals (v k 216 728)

private theorem l533 (k : Nat) : ((v k 216 729) ≠ 0) → ((v k 216 729) ≠ 1) → ((v k 216 729) ≠ 2) → ((v k 216 729) ≠ 3) → False := allVals (v k 216 729)

private theorem l535 (k : Nat) : ((v k 216 729) = 0) → ((v k 216 729) = 2) → False := distinct02 (v k 216 729)

private theorem l540 (k : Nat) : ((v k 216 730) ≠ 0) → ((v k 216 730) ≠ 1) → ((v k 216 730) ≠ 2) → ((v k 216 730) ≠ 3) → False := allVals (v k 216 730)

private theorem l541 (k : Nat) : ((v k 216 730) = 0) → ((v k 216 730) = 1) → False := distinct01 (v k 216 730)

private theorem l542 (k : Nat) : ((v k 216 730) = 0) → ((v k 216 730) = 2) → False := distinct02 (v k 216 730)

private theorem l547 (k : Nat) : ((v k 216 731) ≠ 0) → ((v k 216 731) ≠ 1) → ((v k 216 731) ≠ 2) → ((v k 216 731) ≠ 3) → False := allVals (v k 216 731)

private theorem l554 (k : Nat) : ((v k 216 732) ≠ 0) → ((v k 216 732) ≠ 1) → ((v k 216 732) ≠ 2) → ((v k 216 732) ≠ 3) → False := allVals (v k 216 732)

private theorem l555 (k : Nat) : ((v k 216 732) = 0) → ((v k 216 732) = 1) → False := distinct01 (v k 216 732)

private theorem l556 (k : Nat) : ((v k 216 732) = 0) → ((v k 216 732) = 2) → False := distinct02 (v k 216 732)

private theorem l561 (k : Nat) : ((v k 216 733) ≠ 0) → ((v k 216 733) ≠ 1) → ((v k 216 733) ≠ 2) → ((v k 216 733) ≠ 3) → False := allVals (v k 216 733)

private theorem l562 (k : Nat) : ((v k 216 733) = 0) → ((v k 216 733) = 1) → False := distinct01 (v k 216 733)

private theorem l565 (k : Nat) : ((v k 216 733) = 1) → ((v k 216 733) = 2) → False := distinct12 (v k 216 733)

private theorem l568 (k : Nat) : ((v k 216 734) ≠ 0) → ((v k 216 734) ≠ 1) → ((v k 216 734) ≠ 2) → ((v k 216 734) ≠ 3) → False := allVals (v k 216 734)

private theorem l570 (k : Nat) : ((v k 216 734) = 0) → ((v k 216 734) = 2) → False := distinct02 (v k 216 734)

private theorem l582 (k : Nat) : ((v k 324 1085) ≠ 0) → ((v k 324 1085) ≠ 1) → ((v k 324 1085) ≠ 2) → ((v k 324 1085) ≠ 3) → False := allVals (v k 324 1085)

private theorem l624 (k : Nat) : ((v k 324 1093) ≠ 0) → ((v k 324 1093) ≠ 1) → ((v k 324 1093) ≠ 2) → ((v k 324 1093) ≠ 3) → False := allVals (v k 324 1093)

private theorem l638 (k : Nat) : ((v k 324 1095) ≠ 0) → ((v k 324 1095) ≠ 1) → ((v k 324 1095) ≠ 2) → ((v k 324 1095) ≠ 3) → False := allVals (v k 324 1095)

private theorem l652 (k : Nat) : ((v k 324 1097) ≠ 0) → ((v k 324 1097) ≠ 1) → ((v k 324 1097) ≠ 2) → ((v k 324 1097) ≠ 3) → False := allVals (v k 324 1097)

private theorem l666 (k : Nat) : ((v k 324 1099) ≠ 0) → ((v k 324 1099) ≠ 1) → ((v k 324 1099) ≠ 2) → ((v k 324 1099) ≠ 3) → False := allVals (v k 324 1099)

private theorem l677 (k : Nat) : ((v k 324 1100) = 1) → ((v k 324 1100) = 2) → False := distinct12 (v k 324 1100)

private theorem l680 (k : Nat) : ((v k 324 1101) ≠ 0) → ((v k 324 1101) ≠ 1) → ((v k 324 1101) ≠ 2) → ((v k 324 1101) ≠ 3) → False := allVals (v k 324 1101)

private theorem l684 (k : Nat) : ((v k 324 1101) = 1) → ((v k 324 1101) = 2) → False := distinct12 (v k 324 1101)

private theorem l701 (k : Nat) : ((v k 432 1444) ≠ 0) → ((v k 432 1444) ≠ 1) → ((v k 432 1444) ≠ 2) → ((v k 432 1444) ≠ 3) → False := allVals (v k 432 1444)

private theorem l702 (k : Nat) : ((v k 432 1444) = 0) → ((v k 432 1444) = 1) → False := distinct01 (v k 432 1444)

private theorem l715 (k : Nat) : ((v k 432 1446) ≠ 0) → ((v k 432 1446) ≠ 1) → ((v k 432 1446) ≠ 2) → ((v k 432 1446) ≠ 3) → False := allVals (v k 432 1446)

private theorem l722 (k : Nat) : ((v k 432 1447) ≠ 0) → ((v k 432 1447) ≠ 1) → ((v k 432 1447) ≠ 2) → ((v k 432 1447) ≠ 3) → False := allVals (v k 432 1447)

private theorem l729 (k : Nat) : ((v k 432 1448) ≠ 0) → ((v k 432 1448) ≠ 1) → ((v k 432 1448) ≠ 2) → ((v k 432 1448) ≠ 3) → False := allVals (v k 432 1448)

private theorem l750 (k : Nat) : ((v k 432 1453) ≠ 0) → ((v k 432 1453) ≠ 1) → ((v k 432 1453) ≠ 2) → ((v k 432 1453) ≠ 3) → False := allVals (v k 432 1453)

private theorem l757 (k : Nat) : ((v k 432 1454) ≠ 0) → ((v k 432 1454) ≠ 1) → ((v k 432 1454) ≠ 2) → ((v k 432 1454) ≠ 3) → False := allVals (v k 432 1454)

private theorem l773 (k : Nat) : ((v k 432 1462) = 0) → ((v k 432 1462) = 2) → False := distinct02 (v k 432 1462)

private theorem l778 (k : Nat) : ((v k 432 1463) ≠ 0) → ((v k 432 1463) ≠ 1) → ((v k 432 1463) ≠ 2) → ((v k 432 1463) ≠ 3) → False := allVals (v k 432 1463)

private theorem l792 (k : Nat) : ((v k 432 1465) ≠ 0) → ((v k 432 1465) ≠ 1) → ((v k 432 1465) ≠ 2) → ((v k 432 1465) ≠ 3) → False := allVals (v k 432 1465)

private theorem l799 (k : Nat) : ((v k 432 1466) ≠ 0) → ((v k 432 1466) ≠ 1) → ((v k 432 1466) ≠ 2) → ((v k 432 1466) ≠ 3) → False := allVals (v k 432 1466)

private theorem l806 (k : Nat) : ((v k 432 1467) ≠ 0) → ((v k 432 1467) ≠ 1) → ((v k 432 1467) ≠ 2) → ((v k 432 1467) ≠ 3) → False := allVals (v k 432 1467)

private theorem l808 (k : Nat) : ((v k 432 1467) = 0) → ((v k 432 1467) = 2) → False := distinct02 (v k 432 1467)

private theorem l813 (k : Nat) : ((v k 432 1468) ≠ 0) → ((v k 432 1468) ≠ 1) → ((v k 432 1468) ≠ 2) → ((v k 432 1468) ≠ 3) → False := allVals (v k 432 1468)

private theorem l828 (k : Nat) : ((v k 648 2168) = 0) → ((v k 648 2168) = 1) → False := distinct01 (v k 648 2168)

private theorem l829 (k : Nat) : ((v k 648 2168) = 0) → ((v k 648 2168) = 2) → False := distinct02 (v k 648 2168)

private theorem l831 (k : Nat) : ((v k 648 2168) = 1) → ((v k 648 2168) = 2) → False := distinct12 (v k 648 2168)

private theorem l834 (k : Nat) : ((v k 648 2169) ≠ 0) → ((v k 648 2169) ≠ 1) → ((v k 648 2169) ≠ 2) → ((v k 648 2169) ≠ 3) → False := allVals (v k 648 2169)

private theorem l848 (k : Nat) : ((v k 648 2171) ≠ 0) → ((v k 648 2171) ≠ 1) → ((v k 648 2171) ≠ 2) → ((v k 648 2171) ≠ 3) → False := allVals (v k 648 2171)

private theorem l855 (k : Nat) : ((v k 648 2172) ≠ 0) → ((v k 648 2172) ≠ 1) → ((v k 648 2172) ≠ 2) → ((v k 648 2172) ≠ 3) → False := allVals (v k 648 2172)

private theorem l871 (k : Nat) : ((v k 648 2178) = 0) → ((v k 648 2178) = 2) → False := distinct02 (v k 648 2178)

private theorem l876 (k : Nat) : ((v k 648 2179) ≠ 0) → ((v k 648 2179) ≠ 1) → ((v k 648 2179) ≠ 2) → ((v k 648 2179) ≠ 3) → False := allVals (v k 648 2179)

private theorem l890 (k : Nat) : ((v k 648 2181) ≠ 0) → ((v k 648 2181) ≠ 1) → ((v k 648 2181) ≠ 2) → ((v k 648 2181) ≠ 3) → False := allVals (v k 648 2181)

private theorem l911 (k : Nat) : ((v k 648 2197) ≠ 0) → ((v k 648 2197) ≠ 1) → ((v k 648 2197) ≠ 2) → ((v k 648 2197) ≠ 3) → False := allVals (v k 648 2197)

private theorem l919 (k : Nat) : ((v k 648 2198) = 0) → ((v k 648 2198) = 1) → False := distinct01 (v k 648 2198)

private theorem l920 (k : Nat) : ((v k 648 2198) = 0) → ((v k 648 2198) = 2) → False := distinct02 (v k 648 2198)

private theorem l922 (k : Nat) : ((v k 648 2198) = 1) → ((v k 648 2198) = 2) → False := distinct12 (v k 648 2198)

private theorem l925 (k : Nat) : ((v k 648 2199) ≠ 0) → ((v k 648 2199) ≠ 1) → ((v k 648 2199) ≠ 2) → ((v k 648 2199) ≠ 3) → False := allVals (v k 648 2199)

private theorem l932 (k : Nat) : ((v k 648 2200) ≠ 0) → ((v k 648 2200) ≠ 1) → ((v k 648 2200) ≠ 2) → ((v k 648 2200) ≠ 3) → False := allVals (v k 648 2200)

private theorem l933 (k : Nat) : ((v k 648 2200) = 0) → ((v k 648 2200) = 1) → False := distinct01 (v k 648 2200)

private theorem l939 (k : Nat) : ((v k 648 2201) ≠ 0) → ((v k 648 2201) ≠ 1) → ((v k 648 2201) ≠ 2) → ((v k 648 2201) ≠ 3) → False := allVals (v k 648 2201)

private theorem l940 (k : Nat) : ((v k 648 2201) = 0) → ((v k 648 2201) = 1) → False := distinct01 (v k 648 2201)

private theorem l946 (k : Nat) : ((v k 648 2202) ≠ 0) → ((v k 648 2202) ≠ 1) → ((v k 648 2202) ≠ 2) → ((v k 648 2202) ≠ 3) → False := allVals (v k 648 2202)

private theorem l951 (k : Nat) : ((v k 648 2202) = 1) → ((v k 648 2202) = 3) → False := distinct13 (v k 648 2202)

private theorem l962 (k : Nat) : ((v k 1296 4342) = 0) → ((v k 1296 4342) = 2) → False := distinct02 (v k 1296 4342)

private theorem l967 (k : Nat) : ((v k 1296 4343) ≠ 0) → ((v k 1296 4343) ≠ 1) → ((v k 1296 4343) ≠ 2) → ((v k 1296 4343) ≠ 3) → False := allVals (v k 1296 4343)

private theorem l974 (k : Nat) : ((v k 1296 4344) ≠ 0) → ((v k 1296 4344) ≠ 1) → ((v k 1296 4344) ≠ 2) → ((v k 1296 4344) ≠ 3) → False := allVals (v k 1296 4344)

private theorem l995 (k : Nat) : ((v k 1296 4360) ≠ 0) → ((v k 1296 4360) ≠ 1) → ((v k 1296 4360) ≠ 2) → ((v k 1296 4360) ≠ 3) → False := allVals (v k 1296 4360)

private theorem l997 (k : Nat) : ((v k 1296 4360) = 0) → ((v k 1296 4360) = 2) → False := distinct02 (v k 1296 4360)

private theorem l1002 (k : Nat) : ((v k 1296 4361) ≠ 0) → ((v k 1296 4361) ≠ 1) → ((v k 1296 4361) ≠ 2) → ((v k 1296 4361) ≠ 3) → False := allVals (v k 1296 4361)

private theorem l1009 (k : Nat) : ((v k 1296 4362) ≠ 0) → ((v k 1296 4362) ≠ 1) → ((v k 1296 4362) ≠ 2) → ((v k 1296 4362) ≠ 3) → False := allVals (v k 1296 4362)

private theorem l1030 (k : Nat) : ((v k 1296 4396) ≠ 0) → ((v k 1296 4396) ≠ 1) → ((v k 1296 4396) ≠ 2) → ((v k 1296 4396) ≠ 3) → False := allVals (v k 1296 4396)

private theorem l1037 (k : Nat) : ((v k 1296 4397) ≠ 0) → ((v k 1296 4397) ≠ 1) → ((v k 1296 4397) ≠ 2) → ((v k 1296 4397) ≠ 3) → False := allVals (v k 1296 4397)

private theorem l1044 (k : Nat) : ((v k 1296 4398) ≠ 0) → ((v k 1296 4398) ≠ 1) → ((v k 1296 4398) ≠ 2) → ((v k 1296 4398) ≠ 3) → False := allVals (v k 1296 4398)

private theorem l1051 (k : Nat) : ((v k 1296 4399) ≠ 0) → ((v k 1296 4399) ≠ 1) → ((v k 1296 4399) ≠ 2) → ((v k 1296 4399) ≠ 3) → False := allVals (v k 1296 4399)

private theorem l1058 (k : Nat) : ((v k 1296 4400) ≠ 0) → ((v k 1296 4400) ≠ 1) → ((v k 1296 4400) ≠ 2) → ((v k 1296 4400) ≠ 3) → False := allVals (v k 1296 4400)

private theorem l1065 (k : Nat) : ((v k 1296 4401) ≠ 0) → ((v k 1296 4401) ≠ 1) → ((v k 1296 4401) ≠ 2) → ((v k 1296 4401) ≠ 3) → False := allVals (v k 1296 4401)

private theorem l1066 (k : Nat) : ((v k 1296 4401) = 0) → ((v k 1296 4401) = 1) → False := distinct01 (v k 1296 4401)

private theorem l1068 (k : Nat) : ((v k 1296 4401) = 0) → ((v k 1296 4401) = 3) → False := distinct03 (v k 1296 4401)

private theorem l1070 (k : Nat) : ((v k 1296 4401) = 1) → ((v k 1296 4401) = 3) → False := distinct13 (v k 1296 4401)

private theorem l1072 (k : Nat) : ((v k 1296 4402) ≠ 0) → ((v k 1296 4402) ≠ 1) → ((v k 1296 4402) ≠ 2) → ((v k 1296 4402) ≠ 3) → False := allVals (v k 1296 4402)

private theorem l1074 (k : Nat) : ((v k 1296 4402) = 0) → ((v k 1296 4402) = 2) → False := distinct02 (v k 1296 4402)

private theorem l1079 (k : Nat) : ((v k 1296 4403) ≠ 0) → ((v k 1296 4403) ≠ 1) → ((v k 1296 4403) ≠ 2) → ((v k 1296 4403) ≠ 3) → False := allVals (v k 1296 4403)

private theorem l1080 (k : Nat) : ((v k 1296 4403) = 0) → ((v k 1296 4403) = 1) → False := distinct01 (v k 1296 4403)

private theorem l1086 (k : Nat) : ((v k 1296 4404) ≠ 0) → ((v k 1296 4404) ≠ 1) → ((v k 1296 4404) ≠ 2) → ((v k 1296 4404) ≠ 3) → False := allVals (v k 1296 4404)

private theorem l1093 (k : Nat) : ((v k 12 40) = 0) → ((v k 12 39) = 0) → False := m2x00 (v k 12 39) (v k 6 20) (eqAt k 2 39)

private theorem l1109 (k : Nat) : ((v k 18 59) = 1) → ((v k 18 58) ≠ 0) → False := money10 (v k 18 58) (eqAt k 3 58)

private theorem l1111 (k : Nat) : ((v k 18 59) = 2) → ((v k 18 58) ≠ 0) → False := money20 (v k 18 58) (eqAt k 3 58)

private theorem l1112 (k : Nat) : ((v k 18 59) = 2) → ((v k 18 58) ≠ 1) → False := money21 (v k 18 58) (eqAt k 3 58)

private theorem l1114 (k : Nat) : ((v k 18 59) = 3) → ((v k 18 58) ≠ 0) → False := money30 (v k 18 58) (eqAt k 3 58)

private theorem l1116 (k : Nat) : ((v k 18 59) = 3) → ((v k 18 58) ≠ 2) → False := money32 (v k 18 58) (eqAt k 3 58)

private theorem l1117 (k : Nat) : ((v k 18 61) = 0) → ((v k 18 60) = 0) → False := monex00 (v k 18 60) (eqAt k 3 60)

private theorem l1119 (k : Nat) : ((v k 18 61) = 1) → ((v k 18 60) ≠ 0) → False := money10 (v k 18 60) (eqAt k 3 60)

private theorem l1121 (k : Nat) : ((v k 18 61) = 2) → ((v k 18 60) ≠ 0) → False := money20 (v k 18 60) (eqAt k 3 60)

private theorem l1122 (k : Nat) : ((v k 18 61) = 2) → ((v k 18 60) ≠ 1) → False := money21 (v k 18 60) (eqAt k 3 60)

private theorem l1124 (k : Nat) : ((v k 18 61) = 3) → ((v k 18 60) ≠ 0) → False := money30 (v k 18 60) (eqAt k 3 60)

private theorem l1125 (k : Nat) : ((v k 18 61) = 3) → ((v k 18 60) ≠ 1) → False := money31 (v k 18 60) (eqAt k 3 60)

private theorem l1128 (k : Nat) : ((v k 36 116) = 0) → ((v k 18 58) = 0) → False := m2x01 (v k 36 115) (v k 18 58) (eqAt k 6 115)

private theorem l1145 (k : Nat) : ((v k 36 117) = 1) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y10 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1148 (k : Nat) : ((v k 36 117) = 2) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y20 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1152 (k : Nat) : ((v k 36 117) = 3) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y30 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1155 (k : Nat) : ((v k 36 118) = 0) → ((v k 36 117) = 0) → False := m2x00 (v k 36 117) (v k 18 59) (eqAt k 6 117)

private theorem l1156 (k : Nat) : ((v k 36 118) = 0) → ((v k 18 59) = 0) → False := m2x01 (v k 36 117) (v k 18 59) (eqAt k 6 117)

private theorem l1171 (k : Nat) : ((v k 36 119) = 1) → ((v k 36 118) ≠ 0) → False := money10 (v k 36 118) (eqAt k 6 118)

private theorem l1173 (k : Nat) : ((v k 36 119) = 2) → ((v k 36 118) ≠ 0) → False := money20 (v k 36 118) (eqAt k 6 118)

private theorem l1176 (k : Nat) : ((v k 36 119) = 3) → ((v k 36 118) ≠ 0) → False := money30 (v k 36 118) (eqAt k 6 118)

private theorem l1179 (k : Nat) : ((v k 36 120) = 0) → ((v k 36 119) = 0) → False := m23x00 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1180 (k : Nat) : ((v k 36 120) = 0) → ((v k 18 60) = 0) → False := m23x01 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1185 (k : Nat) : ((v k 36 120) = 1) → ((v k 36 119) ≠ 0) → ((v k 18 60) ≠ 0) → ((v k 12 40) ≠ 0) → False := m23y10 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1189 (k : Nat) : ((v k 36 120) = 2) → ((v k 36 119) ≠ 0) → ((v k 18 60) ≠ 0) → ((v k 12 40) ≠ 0) → False := m23y20 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1194 (k : Nat) : ((v k 36 120) = 3) → ((v k 36 119) ≠ 0) → ((v k 18 60) ≠ 0) → ((v k 12 40) ≠ 0) → False := m23y30 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1199 (k : Nat) : ((v k 36 121) = 1) → ((v k 36 120) ≠ 0) → False := money10 (v k 36 120) (eqAt k 6 120)

private theorem l1201 (k : Nat) : ((v k 36 121) = 2) → ((v k 36 120) ≠ 0) → False := money20 (v k 36 120) (eqAt k 6 120)

private theorem l1202 (k : Nat) : ((v k 36 121) = 2) → ((v k 36 120) ≠ 1) → False := money21 (v k 36 120) (eqAt k 6 120)

private theorem l1204 (k : Nat) : ((v k 36 121) = 3) → ((v k 36 120) ≠ 0) → False := money30 (v k 36 120) (eqAt k 6 120)

private theorem l1205 (k : Nat) : ((v k 36 121) = 3) → ((v k 36 120) ≠ 1) → False := money31 (v k 36 120) (eqAt k 6 120)

private theorem l1209 (k : Nat) : ((v k 48 161) = 1) → ((v k 48 160) ≠ 0) → False := money10 (v k 48 160) (eqAt k 8 160)

private theorem l1211 (k : Nat) : ((v k 48 161) = 2) → ((v k 48 160) ≠ 0) → False := money20 (v k 48 160) (eqAt k 8 160)

private theorem l1214 (k : Nat) : ((v k 48 161) = 3) → ((v k 48 160) ≠ 0) → False := money30 (v k 48 160) (eqAt k 8 160)

private theorem l1217 (k : Nat) : ((v k 48 162) = 0) → ((v k 48 161) = 0) → False := m23x00 (v k 48 161) (v k 24 81) (v k 16 54) (eqAt k 8 161)

private theorem l1218 (k : Nat) : ((v k 48 162) = 0) → ((v k 24 81) = 0) → False := m23x01 (v k 48 161) (v k 24 81) (v k 16 54) (eqAt k 8 161)

private theorem l1237 (k : Nat) : ((v k 48 163) = 1) → ((v k 48 162) ≠ 0) → False := money10 (v k 48 162) (eqAt k 8 162)

private theorem l1239 (k : Nat) : ((v k 48 163) = 2) → ((v k 48 162) ≠ 0) → False := money20 (v k 48 162) (eqAt k 8 162)

private theorem l1242 (k : Nat) : ((v k 48 163) = 3) → ((v k 48 162) ≠ 0) → False := money30 (v k 48 162) (eqAt k 8 162)

private theorem l1247 (k : Nat) : ((v k 54 174) = 0) → ((v k 18 58) = 0) → False := m23x02 (v k 54 173) (v k 27 87) (v k 18 58) (eqAt k 9 173)

private theorem l1265 (k : Nat) : ((v k 54 175) = 1) → ((v k 54 174) ≠ 0) → False := money10 (v k 54 174) (eqAt k 9 174)

private theorem l1267 (k : Nat) : ((v k 54 175) = 2) → ((v k 54 174) ≠ 0) → False := money20 (v k 54 174) (eqAt k 9 174)

private theorem l1270 (k : Nat) : ((v k 54 175) = 3) → ((v k 54 174) ≠ 0) → False := money30 (v k 54 174) (eqAt k 9 174)

private theorem l1273 (k : Nat) : ((v k 54 176) = 0) → ((v k 54 175) = 0) → False := m2x00 (v k 54 175) (v k 27 88) (eqAt k 9 175)

private theorem l1290 (k : Nat) : ((v k 54 177) = 1) → ((v k 18 59) = 1) → False := m3x11 (v k 54 176) (v k 18 59) (eqAt k 9 176)

private theorem l1294 (k : Nat) : ((v k 54 177) = 2) → ((v k 54 176) ≠ 0) → ((v k 18 59) ≠ 0) → False := m3y20 (v k 54 176) (v k 18 59) (eqAt k 9 176)

private theorem l1298 (k : Nat) : ((v k 54 177) = 3) → ((v k 54 176) ≠ 0) → ((v k 18 59) ≠ 0) → False := m3y30 (v k 54 176) (v k 18 59) (eqAt k 9 176)

private theorem l1299 (k : Nat) : ((v k 54 177) = 3) → ((v k 54 176) ≠ 1) → ((v k 18 59) ≠ 1) → False := m3y31 (v k 54 176) (v k 18 59) (eqAt k 9 176)

private theorem l1300 (k : Nat) : ((v k 54 177) = 3) → ((v k 54 176) ≠ 2) → ((v k 18 59) ≠ 2) → False := m3y32 (v k 54 176) (v k 18 59) (eqAt k 9 176)

private theorem l1301 (k : Nat) : ((v k 54 178) = 0) → ((v k 54 177) = 0) → False := m2x00 (v k 54 177) (v k 27 89) (eqAt k 9 177)

private theorem l1317 (k : Nat) : ((v k 54 179) = 1) → ((v k 54 178) ≠ 0) → False := money10 (v k 54 178) (eqAt k 9 178)

private theorem l1319 (k : Nat) : ((v k 54 179) = 2) → ((v k 54 178) ≠ 0) → False := money20 (v k 54 178) (eqAt k 9 178)

private theorem l1320 (k : Nat) : ((v k 54 179) = 2) → ((v k 54 178) ≠ 1) → False := money21 (v k 54 178) (eqAt k 9 178)

private theorem l1322 (k : Nat) : ((v k 54 179) = 3) → ((v k 54 178) ≠ 0) → False := money30 (v k 54 178) (eqAt k 9 178)

private theorem l1325 (k : Nat) : ((v k 54 180) = 0) → ((v k 54 179) = 0) → False := m23x00 (v k 54 179) (v k 27 90) (v k 18 60) (eqAt k 9 179)

private theorem l1327 (k : Nat) : ((v k 54 180) = 0) → ((v k 18 60) = 0) → False := m23x02 (v k 54 179) (v k 27 90) (v k 18 60) (eqAt k 9 179)

private theorem l1345 (k : Nat) : ((v k 54 181) = 1) → ((v k 54 180) ≠ 0) → False := money10 (v k 54 180) (eqAt k 9 180)

private theorem l1347 (k : Nat) : ((v k 54 181) = 2) → ((v k 54 180) ≠ 0) → False := money20 (v k 54 180) (eqAt k 9 180)

private theorem l1350 (k : Nat) : ((v k 54 181) = 3) → ((v k 54 180) ≠ 0) → False := money30 (v k 54 180) (eqAt k 9 180)

private theorem l1353 (k : Nat) : ((v k 54 182) = 0) → ((v k 54 181) = 0) → False := m2x00 (v k 54 181) (v k 27 91) (eqAt k 9 181)

private theorem l1367 (k : Nat) : ((v k 54 183) = 0) → ((v k 54 182) = 0) → False := m3x00 (v k 54 182) (v k 18 61) (eqAt k 9 182)

private theorem l1368 (k : Nat) : ((v k 54 183) = 0) → ((v k 18 61) = 0) → False := m3x01 (v k 54 182) (v k 18 61) (eqAt k 9 182)

private theorem l1370 (k : Nat) : ((v k 54 183) = 1) → ((v k 18 61) = 1) → False := m3x11 (v k 54 182) (v k 18 61) (eqAt k 9 182)

private theorem l1374 (k : Nat) : ((v k 54 183) = 2) → ((v k 54 182) ≠ 0) → ((v k 18 61) ≠ 0) → False := m3y20 (v k 54 182) (v k 18 61) (eqAt k 9 182)

private theorem l1378 (k : Nat) : ((v k 54 183) = 3) → ((v k 54 182) ≠ 0) → ((v k 18 61) ≠ 0) → False := m3y30 (v k 54 182) (v k 18 61) (eqAt k 9 182)

private theorem l1382 (k : Nat) : ((v k 72 238) = 0) → ((v k 36 119) = 0) → False := m2x01 (v k 72 237) (v k 36 119) (eqAt k 12 237)

private theorem l1397 (k : Nat) : ((v k 72 239) = 1) → ((v k 72 238) ≠ 0) → False := money10 (v k 72 238) (eqAt k 12 238)

private theorem l1399 (k : Nat) : ((v k 72 239) = 2) → ((v k 72 238) ≠ 0) → False := money20 (v k 72 238) (eqAt k 12 238)

private theorem l1402 (k : Nat) : ((v k 72 239) = 3) → ((v k 72 238) ≠ 0) → False := money30 (v k 72 238) (eqAt k 12 238)

private theorem l1404 (k : Nat) : ((v k 72 239) = 3) → ((v k 72 238) ≠ 2) → False := money32 (v k 72 238) (eqAt k 12 238)

private theorem l1405 (k : Nat) : ((v k 72 240) = 0) → ((v k 72 239) = 0) → False := m23x00 (v k 72 239) (v k 36 120) (v k 24 80) (eqAt k 12 239)

private theorem l1406 (k : Nat) : ((v k 72 240) = 0) → ((v k 36 120) = 0) → False := m23x01 (v k 72 239) (v k 36 120) (v k 24 80) (eqAt k 12 239)

private theorem l1425 (k : Nat) : ((v k 72 241) = 1) → ((v k 72 240) ≠ 0) → False := money10 (v k 72 240) (eqAt k 12 240)

private theorem l1427 (k : Nat) : ((v k 72 241) = 2) → ((v k 72 240) ≠ 0) → False := money20 (v k 72 240) (eqAt k 12 240)

private theorem l1430 (k : Nat) : ((v k 72 241) = 3) → ((v k 72 240) ≠ 0) → False := money30 (v k 72 240) (eqAt k 12 240)

private theorem l1433 (k : Nat) : ((v k 72 242) = 0) → ((v k 72 241) = 0) → False := m2x00 (v k 72 241) (v k 36 121) (eqAt k 12 241)

private theorem l1434 (k : Nat) : ((v k 72 242) = 0) → ((v k 36 121) = 0) → False := m2x01 (v k 72 241) (v k 36 121) (eqAt k 12 241)

private theorem l1451 (k : Nat) : ((v k 72 243) = 1) → ((v k 72 242) ≠ 0) → ((v k 24 81) ≠ 0) → False := m3y10 (v k 72 242) (v k 24 81) (eqAt k 12 242)

private theorem l1454 (k : Nat) : ((v k 72 243) = 2) → ((v k 72 242) ≠ 0) → ((v k 24 81) ≠ 0) → False := m3y20 (v k 72 242) (v k 24 81) (eqAt k 12 242)

private theorem l1458 (k : Nat) : ((v k 72 243) = 3) → ((v k 72 242) ≠ 0) → ((v k 24 81) ≠ 0) → False := m3y30 (v k 72 242) (v k 24 81) (eqAt k 12 242)

private theorem l1461 (k : Nat) : ((v k 72 244) = 0) → ((v k 72 243) = 0) → False := m2x00 (v k 72 243) (v k 36 122) (eqAt k 12 243)

private theorem l1476 (k : Nat) : ((v k 108 360) = 0) → ((v k 54 180) = 0) → False := m23x01 (v k 108 359) (v k 54 180) (v k 36 120) (eqAt k 18 359)

private theorem l1477 (k : Nat) : ((v k 108 360) = 0) → ((v k 36 120) = 0) → False := m23x02 (v k 108 359) (v k 54 180) (v k 36 120) (eqAt k 18 359)

private theorem l1495 (k : Nat) : ((v k 108 361) = 1) → ((v k 108 360) ≠ 0) → False := money10 (v k 108 360) (eqAt k 18 360)

private theorem l1497 (k : Nat) : ((v k 108 361) = 2) → ((v k 108 360) ≠ 0) → False := money20 (v k 108 360) (eqAt k 18 360)

private theorem l1498 (k : Nat) : ((v k 108 361) = 2) → ((v k 108 360) ≠ 1) → False := money21 (v k 108 360) (eqAt k 18 360)

private theorem l1500 (k : Nat) : ((v k 108 361) = 3) → ((v k 108 360) ≠ 0) → False := money30 (v k 108 360) (eqAt k 18 360)

private theorem l1503 (k : Nat) : ((v k 108 362) = 0) → ((v k 108 361) = 0) → False := m2x00 (v k 108 361) (v k 54 181) (eqAt k 18 361)

private theorem l1504 (k : Nat) : ((v k 108 362) = 0) → ((v k 54 181) = 0) → False := m2x01 (v k 108 361) (v k 54 181) (eqAt k 18 361)

private theorem l1511 (k : Nat) : ((v k 108 362) = 2) → ((v k 108 361) ≠ 1) → ((v k 54 181) ≠ 1) → False := m2y21 (v k 108 361) (v k 54 181) (eqAt k 18 361)

private theorem l1515 (k : Nat) : ((v k 108 362) = 3) → ((v k 108 361) ≠ 1) → ((v k 54 181) ≠ 1) → False := m2y31 (v k 108 361) (v k 54 181) (eqAt k 18 361)

private theorem l1518 (k : Nat) : ((v k 108 363) = 0) → ((v k 36 121) = 0) → False := m3x01 (v k 108 362) (v k 36 121) (eqAt k 18 362)

private theorem l1521 (k : Nat) : ((v k 108 363) = 1) → ((v k 108 362) ≠ 0) → ((v k 36 121) ≠ 0) → False := m3y10 (v k 108 362) (v k 36 121) (eqAt k 18 362)

private theorem l1524 (k : Nat) : ((v k 108 363) = 2) → ((v k 108 362) ≠ 0) → ((v k 36 121) ≠ 0) → False := m3y20 (v k 108 362) (v k 36 121) (eqAt k 18 362)

private theorem l1528 (k : Nat) : ((v k 108 363) = 3) → ((v k 108 362) ≠ 0) → ((v k 36 121) ≠ 0) → False := m3y30 (v k 108 362) (v k 36 121) (eqAt k 18 362)

private theorem l1531 (k : Nat) : ((v k 108 364) = 0) → ((v k 108 363) = 0) → False := m2x00 (v k 108 363) (v k 54 182) (eqAt k 18 363)

private theorem l1532 (k : Nat) : ((v k 108 364) = 0) → ((v k 54 182) = 0) → False := m2x01 (v k 108 363) (v k 54 182) (eqAt k 18 363)

private theorem l1535 (k : Nat) : ((v k 108 364) = 1) → ((v k 108 363) ≠ 0) → ((v k 54 182) ≠ 0) → False := m2y10 (v k 108 363) (v k 54 182) (eqAt k 18 363)

private theorem l1538 (k : Nat) : ((v k 108 364) = 2) → ((v k 108 363) ≠ 0) → ((v k 54 182) ≠ 0) → False := m2y20 (v k 108 363) (v k 54 182) (eqAt k 18 363)

private theorem l1542 (k : Nat) : ((v k 108 364) = 3) → ((v k 108 363) ≠ 0) → ((v k 54 182) ≠ 0) → False := m2y30 (v k 108 363) (v k 54 182) (eqAt k 18 363)

private theorem l1545 (k : Nat) : ((v k 108 365) = 0) → ((v k 108 364) = 0) → False := monex00 (v k 108 364) (eqAt k 18 364)

private theorem l1547 (k : Nat) : ((v k 108 365) = 1) → ((v k 108 364) ≠ 0) → False := money10 (v k 108 364) (eqAt k 18 364)

private theorem l1549 (k : Nat) : ((v k 108 365) = 2) → ((v k 108 364) ≠ 0) → False := money20 (v k 108 364) (eqAt k 18 364)

private theorem l1550 (k : Nat) : ((v k 108 365) = 2) → ((v k 108 364) ≠ 1) → False := money21 (v k 108 364) (eqAt k 18 364)

private theorem l1552 (k : Nat) : ((v k 108 365) = 3) → ((v k 108 364) ≠ 0) → False := money30 (v k 108 364) (eqAt k 18 364)

private theorem l1553 (k : Nat) : ((v k 108 365) = 3) → ((v k 108 364) ≠ 1) → False := money31 (v k 108 364) (eqAt k 18 364)

private theorem l1555 (k : Nat) : ((v k 108 366) = 0) → ((v k 108 365) = 0) → False := m23x00 (v k 108 365) (v k 54 183) (v k 36 122) (eqAt k 18 365)

private theorem l1556 (k : Nat) : ((v k 108 366) = 0) → ((v k 54 183) = 0) → False := m23x01 (v k 108 365) (v k 54 183) (v k 36 122) (eqAt k 18 365)

private theorem l1573 (k : Nat) : ((v k 108 367) = 0) → ((v k 108 366) = 0) → False := monex00 (v k 108 366) (eqAt k 18 366)

private theorem l1575 (k : Nat) : ((v k 108 367) = 1) → ((v k 108 366) ≠ 0) → False := money10 (v k 108 366) (eqAt k 18 366)

private theorem l1577 (k : Nat) : ((v k 108 367) = 2) → ((v k 108 366) ≠ 0) → False := money20 (v k 108 366) (eqAt k 18 366)

private theorem l1578 (k : Nat) : ((v k 108 367) = 2) → ((v k 108 366) ≠ 1) → False := money21 (v k 108 366) (eqAt k 18 366)

private theorem l1580 (k : Nat) : ((v k 108 367) = 3) → ((v k 108 366) ≠ 0) → False := money30 (v k 108 366) (eqAt k 18 366)

private theorem l1582 (k : Nat) : ((v k 108 367) = 3) → ((v k 108 366) ≠ 2) → False := money32 (v k 108 366) (eqAt k 18 366)

private theorem l1585 (k : Nat) : ((v k 144 480) = 0) → ((v k 48 160) = 0) → False := m23x02 (v k 144 479) (v k 72 240) (v k 48 160) (eqAt k 24 479)

private theorem l1603 (k : Nat) : ((v k 144 481) = 1) → ((v k 144 480) ≠ 0) → False := money10 (v k 144 480) (eqAt k 24 480)

private theorem l1605 (k : Nat) : ((v k 144 481) = 2) → ((v k 144 480) ≠ 0) → False := money20 (v k 144 480) (eqAt k 24 480)

private theorem l1608 (k : Nat) : ((v k 144 481) = 3) → ((v k 144 480) ≠ 0) → False := money30 (v k 144 480) (eqAt k 24 480)

private theorem l1610 (k : Nat) : ((v k 144 481) = 3) → ((v k 144 480) ≠ 2) → False := money32 (v k 144 480) (eqAt k 24 480)

private theorem l1612 (k : Nat) : ((v k 144 482) = 0) → ((v k 72 241) = 0) → False := m2x01 (v k 144 481) (v k 72 241) (eqAt k 24 481)

private theorem l1619 (k : Nat) : ((v k 144 482) = 2) → ((v k 144 481) ≠ 1) → ((v k 72 241) ≠ 1) → False := m2y21 (v k 144 481) (v k 72 241) (eqAt k 24 481)

private theorem l1623 (k : Nat) : ((v k 144 482) = 3) → ((v k 144 481) ≠ 1) → ((v k 72 241) ≠ 1) → False := m2y31 (v k 144 481) (v k 72 241) (eqAt k 24 481)

private theorem l1624 (k : Nat) : ((v k 144 482) = 3) → ((v k 144 481) ≠ 2) → ((v k 72 241) ≠ 2) → False := m2y32 (v k 144 481) (v k 72 241) (eqAt k 24 481)

private theorem l1626 (k : Nat) : ((v k 144 489) = 0) → ((v k 48 163) = 0) → False := m3x01 (v k 144 488) (v k 48 163) (eqAt k 24 488)

private theorem l1643 (k : Nat) : ((v k 162 549) = 1) → ((v k 162 548) ≠ 0) → ((v k 54 183) ≠ 0) → False := m3y10 (v k 162 548) (v k 54 183) (eqAt k 27 548)

private theorem l1646 (k : Nat) : ((v k 162 549) = 2) → ((v k 162 548) ≠ 0) → ((v k 54 183) ≠ 0) → False := m3y20 (v k 162 548) (v k 54 183) (eqAt k 27 548)

private theorem l1650 (k : Nat) : ((v k 162 549) = 3) → ((v k 162 548) ≠ 0) → ((v k 54 183) ≠ 0) → False := m3y30 (v k 162 548) (v k 54 183) (eqAt k 27 548)

private theorem l1654 (k : Nat) : ((v k 216 722) = 0) → ((v k 108 361) = 0) → False := m2x01 (v k 216 721) (v k 108 361) (eqAt k 36 721)

private theorem l1665 (k : Nat) : ((v k 216 722) = 3) → ((v k 216 721) ≠ 1) → ((v k 108 361) ≠ 1) → False := m2y31 (v k 216 721) (v k 108 361) (eqAt k 36 721)

private theorem l1666 (k : Nat) : ((v k 216 722) = 3) → ((v k 216 721) ≠ 2) → ((v k 108 361) ≠ 2) → False := m2y32 (v k 216 721) (v k 108 361) (eqAt k 36 721)

private theorem l1668 (k : Nat) : ((v k 216 723) = 0) → ((v k 72 241) = 0) → False := m3x01 (v k 216 722) (v k 72 241) (eqAt k 36 722)

private theorem l1669 (k : Nat) : ((v k 216 723) = 1) → ((v k 216 722) = 1) → False := m3x10 (v k 216 722) (v k 72 241) (eqAt k 36 722)

private theorem l1672 (k : Nat) : ((v k 216 723) = 2) → ((v k 216 722) = 2) → False := m3x20 (v k 216 722) (v k 72 241) (eqAt k 36 722)

private theorem l1680 (k : Nat) : ((v k 216 723) = 3) → ((v k 216 722) ≠ 2) → ((v k 72 241) ≠ 2) → False := m3y32 (v k 216 722) (v k 72 241) (eqAt k 36 722)

private theorem l1681 (k : Nat) : ((v k 216 724) = 0) → ((v k 216 723) = 0) → False := m2x00 (v k 216 723) (v k 108 362) (eqAt k 36 723)

private theorem l1685 (k : Nat) : ((v k 216 724) = 1) → ((v k 216 723) ≠ 0) → ((v k 108 362) ≠ 0) → False := m2y10 (v k 216 723) (v k 108 362) (eqAt k 36 723)

private theorem l1688 (k : Nat) : ((v k 216 724) = 2) → ((v k 216 723) ≠ 0) → ((v k 108 362) ≠ 0) → False := m2y20 (v k 216 723) (v k 108 362) (eqAt k 36 723)

private theorem l1692 (k : Nat) : ((v k 216 724) = 3) → ((v k 216 723) ≠ 0) → ((v k 108 362) ≠ 0) → False := m2y30 (v k 216 723) (v k 108 362) (eqAt k 36 723)

private theorem l1695 (k : Nat) : ((v k 216 725) = 0) → ((v k 216 724) = 0) → False := monex00 (v k 216 724) (eqAt k 36 724)

private theorem l1705 (k : Nat) : ((v k 216 726) = 0) → ((v k 216 725) = 0) → False := m23x00 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1711 (k : Nat) : ((v k 216 726) = 1) → ((v k 216 725) ≠ 0) → ((v k 108 363) ≠ 0) → ((v k 72 242) ≠ 0) → False := m23y10 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1715 (k : Nat) : ((v k 216 726) = 2) → ((v k 216 725) ≠ 0) → ((v k 108 363) ≠ 0) → ((v k 72 242) ≠ 0) → False := m23y20 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1720 (k : Nat) : ((v k 216 726) = 3) → ((v k 216 725) ≠ 0) → ((v k 108 363) ≠ 0) → ((v k 72 242) ≠ 0) → False := m23y30 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1723 (k : Nat) : ((v k 216 727) = 0) → ((v k 216 726) = 0) → False := monex00 (v k 216 726) (eqAt k 36 726)

private theorem l1725 (k : Nat) : ((v k 216 727) = 1) → ((v k 216 726) ≠ 0) → False := money10 (v k 216 726) (eqAt k 36 726)

private theorem l1727 (k : Nat) : ((v k 216 727) = 2) → ((v k 216 726) ≠ 0) → False := money20 (v k 216 726) (eqAt k 36 726)

private theorem l1728 (k : Nat) : ((v k 216 727) = 2) → ((v k 216 726) ≠ 1) → False := money21 (v k 216 726) (eqAt k 36 726)

private theorem l1730 (k : Nat) : ((v k 216 727) = 3) → ((v k 216 726) ≠ 0) → False := money30 (v k 216 726) (eqAt k 36 726)

private theorem l1732 (k : Nat) : ((v k 216 727) = 3) → ((v k 216 726) ≠ 2) → False := money32 (v k 216 726) (eqAt k 36 726)

private theorem l1733 (k : Nat) : ((v k 216 728) = 0) → ((v k 216 727) = 0) → False := m2x00 (v k 216 727) (v k 108 364) (eqAt k 36 727)

private theorem l1734 (k : Nat) : ((v k 216 728) = 0) → ((v k 108 364) = 0) → False := m2x01 (v k 216 727) (v k 108 364) (eqAt k 36 727)

private theorem l1741 (k : Nat) : ((v k 216 728) = 2) → ((v k 216 727) ≠ 1) → ((v k 108 364) ≠ 1) → False := m2y21 (v k 216 727) (v k 108 364) (eqAt k 36 727)

private theorem l1745 (k : Nat) : ((v k 216 728) = 3) → ((v k 216 727) ≠ 1) → ((v k 108 364) ≠ 1) → False := m2y31 (v k 216 727) (v k 108 364) (eqAt k 36 727)

private theorem l1748 (k : Nat) : ((v k 216 729) = 0) → ((v k 72 243) = 0) → False := m3x01 (v k 216 728) (v k 72 243) (eqAt k 36 728)

private theorem l1749 (k : Nat) : ((v k 216 729) = 1) → ((v k 216 728) = 1) → False := m3x10 (v k 216 728) (v k 72 243) (eqAt k 36 728)

private theorem l1751 (k : Nat) : ((v k 216 729) = 1) → ((v k 216 728) ≠ 0) → ((v k 72 243) ≠ 0) → False := m3y10 (v k 216 728) (v k 72 243) (eqAt k 36 728)

private theorem l1754 (k : Nat) : ((v k 216 729) = 2) → ((v k 216 728) ≠ 0) → ((v k 72 243) ≠ 0) → False := m3y20 (v k 216 728) (v k 72 243) (eqAt k 36 728)

private theorem l1758 (k : Nat) : ((v k 216 729) = 3) → ((v k 216 728) ≠ 0) → ((v k 72 243) ≠ 0) → False := m3y30 (v k 216 728) (v k 72 243) (eqAt k 36 728)

private theorem l1760 (k : Nat) : ((v k 216 729) = 3) → ((v k 216 728) ≠ 2) → ((v k 72 243) ≠ 2) → False := m3y32 (v k 216 728) (v k 72 243) (eqAt k 36 728)

private theorem l1761 (k : Nat) : ((v k 216 730) = 0) → ((v k 216 729) = 0) → False := m2x00 (v k 216 729) (v k 108 365) (eqAt k 36 729)

private theorem l1762 (k : Nat) : ((v k 216 730) = 0) → ((v k 108 365) = 0) → False := m2x01 (v k 216 729) (v k 108 365) (eqAt k 36 729)

private theorem l1765 (k : Nat) : ((v k 216 730) = 1) → ((v k 216 729) ≠ 0) → ((v k 108 365) ≠ 0) → False := m2y10 (v k 216 729) (v k 108 365) (eqAt k 36 729)

private theorem l1766 (k : Nat) : ((v k 216 730) = 2) → ((v k 216 729) = 2) → False := m2x20 (v k 216 729) (v k 108 365) (eqAt k 36 729)

private theorem l1772 (k : Nat) : ((v k 216 730) = 3) → ((v k 216 729) ≠ 0) → ((v k 108 365) ≠ 0) → False := m2y30 (v k 216 729) (v k 108 365) (eqAt k 36 729)

private theorem l1775 (k : Nat) : ((v k 216 731) = 0) → ((v k 216 730) = 0) → False := monex00 (v k 216 730) (eqAt k 36 730)

private theorem l1777 (k : Nat) : ((v k 216 731) = 1) → ((v k 216 730) ≠ 0) → False := money10 (v k 216 730) (eqAt k 36 730)

private theorem l1779 (k : Nat) : ((v k 216 731) = 2) → ((v k 216 730) ≠ 0) → False := money20 (v k 216 730) (eqAt k 36 730)

private theorem l1780 (k : Nat) : ((v k 216 731) = 2) → ((v k 216 730) ≠ 1) → False := money21 (v k 216 730) (eqAt k 36 730)

private theorem l1782 (k : Nat) : ((v k 216 731) = 3) → ((v k 216 730) ≠ 0) → False := money30 (v k 216 730) (eqAt k 36 730)

private theorem l1784 (k : Nat) : ((v k 216 731) = 3) → ((v k 216 730) ≠ 2) → False := money32 (v k 216 730) (eqAt k 36 730)

private theorem l1786 (k : Nat) : ((v k 216 732) = 0) → ((v k 108 366) = 0) → False := m23x01 (v k 216 731) (v k 108 366) (v k 72 244) (eqAt k 36 731)

private theorem l1788 (k : Nat) : ((v k 216 732) = 1) → ((v k 216 731) = 1) → False := m23x10 (v k 216 731) (v k 108 366) (v k 72 244) (eqAt k 36 731)

private theorem l1791 (k : Nat) : ((v k 216 732) = 1) → ((v k 216 731) ≠ 0) → ((v k 108 366) ≠ 0) → ((v k 72 244) ≠ 0) → False := m23y10 (v k 216 731) (v k 108 366) (v k 72 244) (eqAt k 36 731)

private theorem l1792 (k : Nat) : ((v k 216 732) = 2) → ((v k 216 731) = 2) → False := m23x20 (v k 216 731) (v k 108 366) (v k 72 244) (eqAt k 36 731)

private theorem l1795 (k : Nat) : ((v k 216 732) = 2) → ((v k 216 731) ≠ 0) → ((v k 108 366) ≠ 0) → ((v k 72 244) ≠ 0) → False := m23y20 (v k 216 731) (v k 108 366) (v k 72 244) (eqAt k 36 731)

private theorem l1797 (k : Nat) : ((v k 216 732) = 3) → ((v k 216 731) = 3) → False := m23x30 (v k 216 731) (v k 108 366) (v k 72 244) (eqAt k 36 731)

private theorem l1800 (k : Nat) : ((v k 216 732) = 3) → ((v k 216 731) ≠ 0) → ((v k 108 366) ≠ 0) → ((v k 72 244) ≠ 0) → False := m23y30 (v k 216 731) (v k 108 366) (v k 72 244) (eqAt k 36 731)

private theorem l1803 (k : Nat) : ((v k 216 733) = 0) → ((v k 216 732) = 0) → False := monex00 (v k 216 732) (eqAt k 36 732)

private theorem l1805 (k : Nat) : ((v k 216 733) = 1) → ((v k 216 732) ≠ 0) → False := money10 (v k 216 732) (eqAt k 36 732)

private theorem l1807 (k : Nat) : ((v k 216 733) = 2) → ((v k 216 732) ≠ 0) → False := money20 (v k 216 732) (eqAt k 36 732)

private theorem l1808 (k : Nat) : ((v k 216 733) = 2) → ((v k 216 732) ≠ 1) → False := money21 (v k 216 732) (eqAt k 36 732)

private theorem l1810 (k : Nat) : ((v k 216 733) = 3) → ((v k 216 732) ≠ 0) → False := money30 (v k 216 732) (eqAt k 36 732)

private theorem l1812 (k : Nat) : ((v k 216 733) = 3) → ((v k 216 732) ≠ 2) → False := money32 (v k 216 732) (eqAt k 36 732)

private theorem l1813 (k : Nat) : ((v k 216 734) = 0) → ((v k 216 733) = 0) → False := m2x00 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1814 (k : Nat) : ((v k 216 734) = 0) → ((v k 108 367) = 0) → False := m2x01 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1815 (k : Nat) : ((v k 216 734) = 1) → ((v k 216 733) = 1) → False := m2x10 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1816 (k : Nat) : ((v k 216 734) = 1) → ((v k 108 367) = 1) → False := m2x11 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1818 (k : Nat) : ((v k 216 734) = 2) → ((v k 216 733) = 2) → False := m2x20 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1819 (k : Nat) : ((v k 216 734) = 2) → ((v k 108 367) = 2) → False := m2x21 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1820 (k : Nat) : ((v k 216 734) = 2) → ((v k 216 733) ≠ 0) → ((v k 108 367) ≠ 0) → False := m2y20 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1821 (k : Nat) : ((v k 216 734) = 2) → ((v k 216 733) ≠ 1) → ((v k 108 367) ≠ 1) → False := m2y21 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1825 (k : Nat) : ((v k 216 734) = 3) → ((v k 216 733) ≠ 1) → ((v k 108 367) ≠ 1) → False := m2y31 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1826 (k : Nat) : ((v k 216 734) = 3) → ((v k 216 733) ≠ 2) → ((v k 108 367) ≠ 2) → False := m2y32 (v k 216 733) (v k 108 367) (eqAt k 36 733)

private theorem l1829 (k : Nat) : ((v k 324 1085) = 1) → ((v k 324 1084) ≠ 0) → False := money10 (v k 324 1084) (eqAt k 54 1084)

private theorem l1831 (k : Nat) : ((v k 324 1085) = 2) → ((v k 324 1084) ≠ 0) → False := money20 (v k 324 1084) (eqAt k 54 1084)

private theorem l1834 (k : Nat) : ((v k 324 1085) = 3) → ((v k 324 1084) ≠ 0) → False := money30 (v k 324 1084) (eqAt k 54 1084)

private theorem l1842 (k : Nat) : ((v k 324 1086) = 1) → ((v k 108 362) = 1) → False := m23x12 (v k 324 1085) (v k 162 543) (v k 108 362) (eqAt k 54 1085)

private theorem l1857 (k : Nat) : ((v k 324 1092) = 0) → ((v k 108 364) = 0) → False := m23x02 (v k 324 1091) (v k 162 546) (v k 108 364) (eqAt k 54 1091)

private theorem l1875 (k : Nat) : ((v k 324 1093) = 1) → ((v k 324 1092) ≠ 0) → False := money10 (v k 324 1092) (eqAt k 54 1092)

private theorem l1877 (k : Nat) : ((v k 324 1093) = 2) → ((v k 324 1092) ≠ 0) → False := money20 (v k 324 1092) (eqAt k 54 1092)

private theorem l1880 (k : Nat) : ((v k 324 1093) = 3) → ((v k 324 1092) ≠ 0) → False := money30 (v k 324 1092) (eqAt k 54 1092)

private theorem l1883 (k : Nat) : ((v k 324 1094) = 0) → ((v k 324 1093) = 0) → False := m2x00 (v k 324 1093) (v k 162 547) (eqAt k 54 1093)

private theorem l1900 (k : Nat) : ((v k 324 1095) = 1) → ((v k 108 365) = 1) → False := m3x11 (v k 324 1094) (v k 108 365) (eqAt k 54 1094)

private theorem l1904 (k : Nat) : ((v k 324 1095) = 2) → ((v k 324 1094) ≠ 0) → ((v k 108 365) ≠ 0) → False := m3y20 (v k 324 1094) (v k 108 365) (eqAt k 54 1094)

private theorem l1908 (k : Nat) : ((v k 324 1095) = 3) → ((v k 324 1094) ≠ 0) → ((v k 108 365) ≠ 0) → False := m3y30 (v k 324 1094) (v k 108 365) (eqAt k 54 1094)

private theorem l1911 (k : Nat) : ((v k 324 1096) = 0) → ((v k 324 1095) = 0) → False := m2x00 (v k 324 1095) (v k 162 548) (eqAt k 54 1095)

private theorem l1912 (k : Nat) : ((v k 324 1096) = 0) → ((v k 162 548) = 0) → False := m2x01 (v k 324 1095) (v k 162 548) (eqAt k 54 1095)

private theorem l1927 (k : Nat) : ((v k 324 1097) = 1) → ((v k 324 1096) ≠ 0) → False := money10 (v k 324 1096) (eqAt k 54 1096)

private theorem l1929 (k : Nat) : ((v k 324 1097) = 2) → ((v k 324 1096) ≠ 0) → False := money20 (v k 324 1096) (eqAt k 54 1096)

private theorem l1932 (k : Nat) : ((v k 324 1097) = 3) → ((v k 324 1096) ≠ 0) → False := money30 (v k 324 1096) (eqAt k 54 1096)

private theorem l1935 (k : Nat) : ((v k 324 1098) = 0) → ((v k 324 1097) = 0) → False := m23x00 (v k 324 1097) (v k 162 549) (v k 108 366) (eqAt k 54 1097)

private theorem l1936 (k : Nat) : ((v k 324 1098) = 0) → ((v k 162 549) = 0) → False := m23x01 (v k 324 1097) (v k 162 549) (v k 108 366) (eqAt k 54 1097)

private theorem l1937 (k : Nat) : ((v k 324 1098) = 0) → ((v k 108 366) = 0) → False := m23x02 (v k 324 1097) (v k 162 549) (v k 108 366) (eqAt k 54 1097)

private theorem l1955 (k : Nat) : ((v k 324 1099) = 1) → ((v k 324 1098) ≠ 0) → False := money10 (v k 324 1098) (eqAt k 54 1098)

private theorem l1957 (k : Nat) : ((v k 324 1099) = 2) → ((v k 324 1098) ≠ 0) → False := money20 (v k 324 1098) (eqAt k 54 1098)

private theorem l1960 (k : Nat) : ((v k 324 1099) = 3) → ((v k 324 1098) ≠ 0) → False := money30 (v k 324 1098) (eqAt k 54 1098)

private theorem l1963 (k : Nat) : ((v k 324 1100) = 0) → ((v k 324 1099) = 0) → False := m2x00 (v k 324 1099) (v k 162 550) (eqAt k 54 1099)

private theorem l1978 (k : Nat) : ((v k 324 1101) = 0) → ((v k 108 367) = 0) → False := m3x01 (v k 324 1100) (v k 108 367) (eqAt k 54 1100)

private theorem l1980 (k : Nat) : ((v k 324 1101) = 1) → ((v k 108 367) = 1) → False := m3x11 (v k 324 1100) (v k 108 367) (eqAt k 54 1100)

private theorem l1984 (k : Nat) : ((v k 324 1101) = 2) → ((v k 324 1100) ≠ 0) → ((v k 108 367) ≠ 0) → False := m3y20 (v k 324 1100) (v k 108 367) (eqAt k 54 1100)

private theorem l1985 (k : Nat) : ((v k 324 1101) = 2) → ((v k 324 1100) ≠ 1) → ((v k 108 367) ≠ 1) → False := m3y21 (v k 324 1100) (v k 108 367) (eqAt k 54 1100)

private theorem l1988 (k : Nat) : ((v k 324 1101) = 3) → ((v k 324 1100) ≠ 0) → ((v k 108 367) ≠ 0) → False := m3y30 (v k 324 1100) (v k 108 367) (eqAt k 54 1100)

private theorem l1989 (k : Nat) : ((v k 324 1101) = 3) → ((v k 324 1100) ≠ 1) → ((v k 108 367) ≠ 1) → False := m3y31 (v k 324 1100) (v k 108 367) (eqAt k 54 1100)

private theorem l1990 (k : Nat) : ((v k 324 1101) = 3) → ((v k 324 1100) ≠ 2) → ((v k 108 367) ≠ 2) → False := m3y32 (v k 324 1100) (v k 108 367) (eqAt k 54 1100)

private theorem l1992 (k : Nat) : ((v k 432 1443) = 0) → ((v k 144 481) = 0) → False := m3x01 (v k 432 1442) (v k 144 481) (eqAt k 72 1442)

private theorem l2008 (k : Nat) : ((v k 432 1444) = 1) → ((v k 216 722) = 1) → False := m2x11 (v k 432 1443) (v k 216 722) (eqAt k 72 1443)

private theorem l2009 (k : Nat) : ((v k 432 1444) = 1) → ((v k 432 1443) ≠ 0) → ((v k 216 722) ≠ 0) → False := m2y10 (v k 432 1443) (v k 216 722) (eqAt k 72 1443)

private theorem l2012 (k : Nat) : ((v k 432 1444) = 2) → ((v k 432 1443) ≠ 0) → ((v k 216 722) ≠ 0) → False := m2y20 (v k 432 1443) (v k 216 722) (eqAt k 72 1443)

private theorem l2016 (k : Nat) : ((v k 432 1444) = 3) → ((v k 432 1443) ≠ 0) → ((v k 216 722) ≠ 0) → False := m2y30 (v k 432 1443) (v k 216 722) (eqAt k 72 1443)

private theorem l2019 (k : Nat) : ((v k 432 1445) = 0) → ((v k 432 1444) = 0) → False := monex00 (v k 432 1444) (eqAt k 72 1444)

private theorem l2023 (k : Nat) : ((v k 432 1445) = 2) → ((v k 432 1444) ≠ 0) → False := money20 (v k 432 1444) (eqAt k 72 1444)

private theorem l2024 (k : Nat) : ((v k 432 1445) = 2) → ((v k 432 1444) ≠ 1) → False := money21 (v k 432 1444) (eqAt k 72 1444)

private theorem l2034 (k : Nat) : ((v k 432 1446) = 1) → ((v k 144 482) = 1) → False := m23x12 (v k 432 1445) (v k 216 723) (v k 144 482) (eqAt k 72 1445)

private theorem l2037 (k : Nat) : ((v k 432 1446) = 2) → ((v k 216 723) = 2) → False := m23x21 (v k 432 1445) (v k 216 723) (v k 144 482) (eqAt k 72 1445)

private theorem l2039 (k : Nat) : ((v k 432 1446) = 2) → ((v k 432 1445) ≠ 0) → ((v k 216 723) ≠ 0) → ((v k 144 482) ≠ 0) → False := m23y20 (v k 432 1445) (v k 216 723) (v k 144 482) (eqAt k 72 1445)

private theorem l2044 (k : Nat) : ((v k 432 1446) = 3) → ((v k 432 1445) ≠ 0) → ((v k 216 723) ≠ 0) → ((v k 144 482) ≠ 0) → False := m23y30 (v k 432 1445) (v k 216 723) (v k 144 482) (eqAt k 72 1445)

private theorem l2046 (k : Nat) : ((v k 432 1446) = 3) → ((v k 432 1445) ≠ 2) → ((v k 216 723) ≠ 2) → ((v k 144 482) ≠ 2) → False := m23y32 (v k 432 1445) (v k 216 723) (v k 144 482) (eqAt k 72 1445)

private theorem l2047 (k : Nat) : ((v k 432 1447) = 0) → ((v k 432 1446) = 0) → False := monex00 (v k 432 1446) (eqAt k 72 1446)

private theorem l2052 (k : Nat) : ((v k 432 1447) = 2) → ((v k 432 1446) ≠ 1) → False := money21 (v k 432 1446) (eqAt k 72 1446)

private theorem l2055 (k : Nat) : ((v k 432 1447) = 3) → ((v k 432 1446) ≠ 1) → False := money31 (v k 432 1446) (eqAt k 72 1446)

private theorem l2056 (k : Nat) : ((v k 432 1447) = 3) → ((v k 432 1446) ≠ 2) → False := money32 (v k 432 1446) (eqAt k 72 1446)

private theorem l2058 (k : Nat) : ((v k 432 1448) = 0) → ((v k 216 724) = 0) → False := m2x01 (v k 432 1447) (v k 216 724) (eqAt k 72 1447)

private theorem l2059 (k : Nat) : ((v k 432 1448) = 1) → ((v k 432 1447) = 1) → False := m2x10 (v k 432 1447) (v k 216 724) (eqAt k 72 1447)

private theorem l2070 (k : Nat) : ((v k 432 1448) = 3) → ((v k 432 1447) ≠ 2) → ((v k 216 724) ≠ 2) → False := m2y32 (v k 432 1447) (v k 216 724) (eqAt k 72 1447)

private theorem l2072 (k : Nat) : ((v k 432 1452) = 0) → ((v k 216 726) = 0) → False := m23x01 (v k 432 1451) (v k 216 726) (v k 144 484) (eqAt k 72 1451)

private theorem l2091 (k : Nat) : ((v k 432 1453) = 1) → ((v k 432 1452) ≠ 0) → False := money10 (v k 432 1452) (eqAt k 72 1452)

private theorem l2093 (k : Nat) : ((v k 432 1453) = 2) → ((v k 432 1452) ≠ 0) → False := money20 (v k 432 1452) (eqAt k 72 1452)

private theorem l2096 (k : Nat) : ((v k 432 1453) = 3) → ((v k 432 1452) ≠ 0) → False := money30 (v k 432 1452) (eqAt k 72 1452)

private theorem l2099 (k : Nat) : ((v k 432 1454) = 0) → ((v k 432 1453) = 0) → False := m2x00 (v k 432 1453) (v k 216 727) (eqAt k 72 1453)

private theorem l2102 (k : Nat) : ((v k 432 1454) = 1) → ((v k 216 727) = 1) → False := m2x11 (v k 432 1453) (v k 216 727) (eqAt k 72 1453)

private theorem l2112 (k : Nat) : ((v k 432 1454) = 3) → ((v k 432 1453) ≠ 2) → ((v k 216 727) ≠ 2) → False := m2y32 (v k 432 1453) (v k 216 727) (eqAt k 72 1453)

private theorem l2114 (k : Nat) : ((v k 432 1462) = 0) → ((v k 216 731) = 0) → False := m2x01 (v k 432 1461) (v k 216 731) (eqAt k 72 1461)

private theorem l2129 (k : Nat) : ((v k 432 1463) = 1) → ((v k 432 1462) ≠ 0) → False := money10 (v k 432 1462) (eqAt k 72 1462)

private theorem l2131 (k : Nat) : ((v k 432 1463) = 2) → ((v k 432 1462) ≠ 0) → False := money20 (v k 432 1462) (eqAt k 72 1462)

private theorem l2134 (k : Nat) : ((v k 432 1463) = 3) → ((v k 432 1462) ≠ 0) → False := money30 (v k 432 1462) (eqAt k 72 1462)

private theorem l2136 (k : Nat) : ((v k 432 1463) = 3) → ((v k 432 1462) ≠ 2) → False := money32 (v k 432 1462) (eqAt k 72 1462)

private theorem l2137 (k : Nat) : ((v k 432 1464) = 0) → ((v k 432 1463) = 0) → False := m23x00 (v k 432 1463) (v k 216 732) (v k 144 488) (eqAt k 72 1463)

private theorem l2138 (k : Nat) : ((v k 432 1464) = 0) → ((v k 216 732) = 0) → False := m23x01 (v k 432 1463) (v k 216 732) (v k 144 488) (eqAt k 72 1463)

private theorem l2157 (k : Nat) : ((v k 432 1465) = 1) → ((v k 432 1464) ≠ 0) → False := money10 (v k 432 1464) (eqAt k 72 1464)

private theorem l2159 (k : Nat) : ((v k 432 1465) = 2) → ((v k 432 1464) ≠ 0) → False := money20 (v k 432 1464) (eqAt k 72 1464)

private theorem l2162 (k : Nat) : ((v k 432 1465) = 3) → ((v k 432 1464) ≠ 0) → False := money30 (v k 432 1464) (eqAt k 72 1464)

private theorem l2165 (k : Nat) : ((v k 432 1466) = 0) → ((v k 432 1465) = 0) → False := m2x00 (v k 432 1465) (v k 216 733) (eqAt k 72 1465)

private theorem l2166 (k : Nat) : ((v k 432 1466) = 0) → ((v k 216 733) = 0) → False := m2x01 (v k 432 1465) (v k 216 733) (eqAt k 72 1465)

private theorem l2168 (k : Nat) : ((v k 432 1466) = 1) → ((v k 216 733) = 1) → False := m2x11 (v k 432 1465) (v k 216 733) (eqAt k 72 1465)

private theorem l2173 (k : Nat) : ((v k 432 1466) = 2) → ((v k 432 1465) ≠ 1) → ((v k 216 733) ≠ 1) → False := m2y21 (v k 432 1465) (v k 216 733) (eqAt k 72 1465)

private theorem l2177 (k : Nat) : ((v k 432 1466) = 3) → ((v k 432 1465) ≠ 1) → ((v k 216 733) ≠ 1) → False := m2y31 (v k 432 1465) (v k 216 733) (eqAt k 72 1465)

private theorem l2178 (k : Nat) : ((v k 432 1466) = 3) → ((v k 432 1465) ≠ 2) → ((v k 216 733) ≠ 2) → False := m2y32 (v k 432 1465) (v k 216 733) (eqAt k 72 1465)

private theorem l2179 (k : Nat) : ((v k 432 1467) = 0) → ((v k 432 1466) = 0) → False := m3x00 (v k 432 1466) (v k 144 489) (eqAt k 72 1466)

private theorem l2181 (k : Nat) : ((v k 432 1467) = 1) → ((v k 432 1466) = 1) → False := m3x10 (v k 432 1466) (v k 144 489) (eqAt k 72 1466)

private theorem l2186 (k : Nat) : ((v k 432 1467) = 2) → ((v k 432 1466) ≠ 0) → ((v k 144 489) ≠ 0) → False := m3y20 (v k 432 1466) (v k 144 489) (eqAt k 72 1466)

private theorem l2190 (k : Nat) : ((v k 432 1467) = 3) → ((v k 432 1466) ≠ 0) → ((v k 144 489) ≠ 0) → False := m3y30 (v k 432 1466) (v k 144 489) (eqAt k 72 1466)

private theorem l2192 (k : Nat) : ((v k 432 1467) = 3) → ((v k 432 1466) ≠ 2) → ((v k 144 489) ≠ 2) → False := m3y32 (v k 432 1466) (v k 144 489) (eqAt k 72 1466)

private theorem l2193 (k : Nat) : ((v k 432 1468) = 0) → ((v k 432 1467) = 0) → False := m2x00 (v k 432 1467) (v k 216 734) (eqAt k 72 1467)

private theorem l2196 (k : Nat) : ((v k 432 1468) = 1) → ((v k 216 734) = 1) → False := m2x11 (v k 432 1467) (v k 216 734) (eqAt k 72 1467)

private theorem l2197 (k : Nat) : ((v k 432 1468) = 1) → ((v k 432 1467) ≠ 0) → ((v k 216 734) ≠ 0) → False := m2y10 (v k 432 1467) (v k 216 734) (eqAt k 72 1467)

private theorem l2206 (k : Nat) : ((v k 432 1468) = 3) → ((v k 432 1467) ≠ 2) → ((v k 216 734) ≠ 2) → False := m2y32 (v k 432 1467) (v k 216 734) (eqAt k 72 1467)

private theorem l2208 (k : Nat) : ((v k 648 2168) = 0) → ((v k 324 1084) = 0) → False := m2x01 (v k 648 2167) (v k 324 1084) (eqAt k 108 2167)

private theorem l2225 (k : Nat) : ((v k 648 2169) = 1) → ((v k 648 2168) ≠ 0) → ((v k 216 723) ≠ 0) → False := m3y10 (v k 648 2168) (v k 216 723) (eqAt k 108 2168)

private theorem l2227 (k : Nat) : ((v k 648 2169) = 2) → ((v k 216 723) = 2) → False := m3x21 (v k 648 2168) (v k 216 723) (eqAt k 108 2168)

private theorem l2228 (k : Nat) : ((v k 648 2169) = 2) → ((v k 648 2168) ≠ 0) → ((v k 216 723) ≠ 0) → False := m3y20 (v k 648 2168) (v k 216 723) (eqAt k 108 2168)

private theorem l2232 (k : Nat) : ((v k 648 2169) = 3) → ((v k 648 2168) ≠ 0) → ((v k 216 723) ≠ 0) → False := m3y30 (v k 648 2168) (v k 216 723) (eqAt k 108 2168)

private theorem l2233 (k : Nat) : ((v k 648 2169) = 3) → ((v k 648 2168) ≠ 1) → ((v k 216 723) ≠ 1) → False := m3y31 (v k 648 2168) (v k 216 723) (eqAt k 108 2168)

private theorem l2234 (k : Nat) : ((v k 648 2169) = 3) → ((v k 648 2168) ≠ 2) → ((v k 216 723) ≠ 2) → False := m3y32 (v k 648 2168) (v k 216 723) (eqAt k 108 2168)

private theorem l2235 (k : Nat) : ((v k 648 2170) = 0) → ((v k 648 2169) = 0) → False := m2x00 (v k 648 2169) (v k 324 1085) (eqAt k 108 2169)

private theorem l2236 (k : Nat) : ((v k 648 2170) = 0) → ((v k 324 1085) = 0) → False := m2x01 (v k 648 2169) (v k 324 1085) (eqAt k 108 2169)

private theorem l2251 (k : Nat) : ((v k 648 2171) = 1) → ((v k 648 2170) ≠ 0) → False := money10 (v k 648 2170) (eqAt k 108 2170)

private theorem l2253 (k : Nat) : ((v k 648 2171) = 2) → ((v k 648 2170) ≠ 0) → False := money20 (v k 648 2170) (eqAt k 108 2170)

private theorem l2256 (k : Nat) : ((v k 648 2171) = 3) → ((v k 648 2170) ≠ 0) → False := money30 (v k 648 2170) (eqAt k 108 2170)

private theorem l2261 (k : Nat) : ((v k 648 2172) = 0) → ((v k 216 724) = 0) → False := m23x02 (v k 648 2171) (v k 324 1086) (v k 216 724) (eqAt k 108 2171)

private theorem l2270 (k : Nat) : ((v k 648 2172) = 2) → ((v k 648 2171) ≠ 1) → ((v k 324 1086) ≠ 1) → ((v k 216 724) ≠ 1) → False := m23y21 (v k 648 2171) (v k 324 1086) (v k 216 724) (eqAt k 108 2171)

private theorem l2275 (k : Nat) : ((v k 648 2172) = 3) → ((v k 648 2171) ≠ 1) → ((v k 324 1086) ≠ 1) → ((v k 216 724) ≠ 1) → False := m23y31 (v k 648 2171) (v k 324 1086) (v k 216 724) (eqAt k 108 2171)

private theorem l2279 (k : Nat) : ((v k 648 2178) = 0) → ((v k 216 726) = 0) → False := m23x02 (v k 648 2177) (v k 324 1089) (v k 216 726) (eqAt k 108 2177)

private theorem l2297 (k : Nat) : ((v k 648 2179) = 1) → ((v k 648 2178) ≠ 0) → False := money10 (v k 648 2178) (eqAt k 108 2178)

private theorem l2299 (k : Nat) : ((v k 648 2179) = 2) → ((v k 648 2178) ≠ 0) → False := money20 (v k 648 2178) (eqAt k 108 2178)

private theorem l2302 (k : Nat) : ((v k 648 2179) = 3) → ((v k 648 2178) ≠ 0) → False := money30 (v k 648 2178) (eqAt k 108 2178)

private theorem l2304 (k : Nat) : ((v k 648 2179) = 3) → ((v k 648 2178) ≠ 2) → False := money32 (v k 648 2178) (eqAt k 108 2178)

private theorem l2305 (k : Nat) : ((v k 648 2180) = 0) → ((v k 648 2179) = 0) → False := m2x00 (v k 648 2179) (v k 324 1090) (eqAt k 108 2179)

private theorem l2322 (k : Nat) : ((v k 648 2181) = 1) → ((v k 216 727) = 1) → False := m3x11 (v k 648 2180) (v k 216 727) (eqAt k 108 2180)

private theorem l2326 (k : Nat) : ((v k 648 2181) = 2) → ((v k 648 2180) ≠ 0) → ((v k 216 727) ≠ 0) → False := m3y20 (v k 648 2180) (v k 216 727) (eqAt k 108 2180)

private theorem l2330 (k : Nat) : ((v k 648 2181) = 3) → ((v k 648 2180) ≠ 0) → ((v k 216 727) ≠ 0) → False := m3y30 (v k 648 2180) (v k 216 727) (eqAt k 108 2180)

private theorem l2335 (k : Nat) : ((v k 648 2196) = 0) → ((v k 216 732) = 0) → False := m23x02 (v k 648 2195) (v k 324 1098) (v k 216 732) (eqAt k 108 2195)

private theorem l2353 (k : Nat) : ((v k 648 2197) = 1) → ((v k 648 2196) ≠ 0) → False := money10 (v k 648 2196) (eqAt k 108 2196)

private theorem l2355 (k : Nat) : ((v k 648 2197) = 2) → ((v k 648 2196) ≠ 0) → False := money20 (v k 648 2196) (eqAt k 108 2196)

private theorem l2358 (k : Nat) : ((v k 648 2197) = 3) → ((v k 648 2196) ≠ 0) → False := money30 (v k 648 2196) (eqAt k 108 2196)

private theorem l2361 (k : Nat) : ((v k 648 2198) = 0) → ((v k 648 2197) = 0) → False := m2x00 (v k 648 2197) (v k 324 1099) (eqAt k 108 2197)

private theorem l2364 (k : Nat) : ((v k 648 2198) = 1) → ((v k 324 1099) = 1) → False := m2x11 (v k 648 2197) (v k 324 1099) (eqAt k 108 2197)

private theorem l2375 (k : Nat) : ((v k 648 2199) = 0) → ((v k 648 2198) = 0) → False := m3x00 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2376 (k : Nat) : ((v k 648 2199) = 0) → ((v k 216 733) = 0) → False := m3x01 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2378 (k : Nat) : ((v k 648 2199) = 1) → ((v k 216 733) = 1) → False := m3x11 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2382 (k : Nat) : ((v k 648 2199) = 2) → ((v k 648 2198) ≠ 0) → ((v k 216 733) ≠ 0) → False := m3y20 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2383 (k : Nat) : ((v k 648 2199) = 2) → ((v k 648 2198) ≠ 1) → ((v k 216 733) ≠ 1) → False := m3y21 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2386 (k : Nat) : ((v k 648 2199) = 3) → ((v k 648 2198) ≠ 0) → ((v k 216 733) ≠ 0) → False := m3y30 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2387 (k : Nat) : ((v k 648 2199) = 3) → ((v k 648 2198) ≠ 1) → ((v k 216 733) ≠ 1) → False := m3y31 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2388 (k : Nat) : ((v k 648 2199) = 3) → ((v k 648 2198) ≠ 2) → ((v k 216 733) ≠ 2) → False := m3y32 (v k 648 2198) (v k 216 733) (eqAt k 108 2198)

private theorem l2390 (k : Nat) : ((v k 648 2200) = 0) → ((v k 324 1100) = 0) → False := m2x01 (v k 648 2199) (v k 324 1100) (eqAt k 108 2199)

private theorem l2391 (k : Nat) : ((v k 648 2200) = 1) → ((v k 648 2199) = 1) → False := m2x10 (v k 648 2199) (v k 324 1100) (eqAt k 108 2199)

private theorem l2392 (k : Nat) : ((v k 648 2200) = 1) → ((v k 324 1100) = 1) → False := m2x11 (v k 648 2199) (v k 324 1100) (eqAt k 108 2199)

private theorem l2393 (k : Nat) : ((v k 648 2200) = 1) → ((v k 648 2199) ≠ 0) → ((v k 324 1100) ≠ 0) → False := m2y10 (v k 648 2199) (v k 324 1100) (eqAt k 108 2199)

private theorem l2394 (k : Nat) : ((v k 648 2200) = 2) → ((v k 648 2199) = 2) → False := m2x20 (v k 648 2199) (v k 324 1100) (eqAt k 108 2199)

private theorem l2396 (k : Nat) : ((v k 648 2200) = 2) → ((v k 648 2199) ≠ 0) → ((v k 324 1100) ≠ 0) → False := m2y20 (v k 648 2199) (v k 324 1100) (eqAt k 108 2199)

private theorem l2400 (k : Nat) : ((v k 648 2200) = 3) → ((v k 648 2199) ≠ 0) → ((v k 324 1100) ≠ 0) → False := m2y30 (v k 648 2199) (v k 324 1100) (eqAt k 108 2199)

private theorem l2403 (k : Nat) : ((v k 648 2201) = 0) → ((v k 648 2200) = 0) → False := monex00 (v k 648 2200) (eqAt k 108 2200)

private theorem l2405 (k : Nat) : ((v k 648 2201) = 1) → ((v k 648 2200) ≠ 0) → False := money10 (v k 648 2200) (eqAt k 108 2200)

private theorem l2407 (k : Nat) : ((v k 648 2201) = 2) → ((v k 648 2200) ≠ 0) → False := money20 (v k 648 2200) (eqAt k 108 2200)

private theorem l2408 (k : Nat) : ((v k 648 2201) = 2) → ((v k 648 2200) ≠ 1) → False := money21 (v k 648 2200) (eqAt k 108 2200)

private theorem l2410 (k : Nat) : ((v k 648 2201) = 3) → ((v k 648 2200) ≠ 0) → False := money30 (v k 648 2200) (eqAt k 108 2200)

private theorem l2411 (k : Nat) : ((v k 648 2201) = 3) → ((v k 648 2200) ≠ 1) → False := money31 (v k 648 2200) (eqAt k 108 2200)

private theorem l2413 (k : Nat) : ((v k 648 2202) = 0) → ((v k 648 2201) = 0) → False := m23x00 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2414 (k : Nat) : ((v k 648 2202) = 0) → ((v k 324 1101) = 0) → False := m23x01 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2415 (k : Nat) : ((v k 648 2202) = 0) → ((v k 216 734) = 0) → False := m23x02 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2416 (k : Nat) : ((v k 648 2202) = 1) → ((v k 648 2201) = 1) → False := m23x10 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2417 (k : Nat) : ((v k 648 2202) = 1) → ((v k 324 1101) = 1) → False := m23x11 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2418 (k : Nat) : ((v k 648 2202) = 1) → ((v k 216 734) = 1) → False := m23x12 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2423 (k : Nat) : ((v k 648 2202) = 2) → ((v k 648 2201) ≠ 0) → ((v k 324 1101) ≠ 0) → ((v k 216 734) ≠ 0) → False := m23y20 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2428 (k : Nat) : ((v k 648 2202) = 3) → ((v k 648 2201) ≠ 0) → ((v k 324 1101) ≠ 0) → ((v k 216 734) ≠ 0) → False := m23y30 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2429 (k : Nat) : ((v k 648 2202) = 3) → ((v k 648 2201) ≠ 1) → ((v k 324 1101) ≠ 1) → ((v k 216 734) ≠ 1) → False := m23y31 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2430 (k : Nat) : ((v k 648 2202) = 3) → ((v k 648 2201) ≠ 2) → ((v k 324 1101) ≠ 2) → ((v k 216 734) ≠ 2) → False := m23y32 (v k 648 2201) (v k 324 1101) (v k 216 734) (eqAt k 108 2201)

private theorem l2432 (k : Nat) : ((v k 1296 4342) = 0) → ((v k 648 2171) = 0) → False := m2x01 (v k 1296 4341) (v k 648 2171) (eqAt k 216 4341)

private theorem l2447 (k : Nat) : ((v k 1296 4343) = 1) → ((v k 1296 4342) ≠ 0) → False := money10 (v k 1296 4342) (eqAt k 216 4342)

private theorem l2449 (k : Nat) : ((v k 1296 4343) = 2) → ((v k 1296 4342) ≠ 0) → False := money20 (v k 1296 4342) (eqAt k 216 4342)

private theorem l2452 (k : Nat) : ((v k 1296 4343) = 3) → ((v k 1296 4342) ≠ 0) → False := money30 (v k 1296 4342) (eqAt k 216 4342)

private theorem l2454 (k : Nat) : ((v k 1296 4343) = 3) → ((v k 1296 4342) ≠ 2) → False := money32 (v k 1296 4342) (eqAt k 216 4342)

private theorem l2455 (k : Nat) : ((v k 1296 4344) = 0) → ((v k 1296 4343) = 0) → False := m23x00 (v k 1296 4343) (v k 648 2172) (v k 432 1448) (eqAt k 216 4343)

private theorem l2459 (k : Nat) : ((v k 1296 4344) = 1) → ((v k 648 2172) = 1) → False := m23x11 (v k 1296 4343) (v k 648 2172) (v k 432 1448) (eqAt k 216 4343)

private theorem l2464 (k : Nat) : ((v k 1296 4344) = 2) → ((v k 432 1448) = 2) → False := m23x22 (v k 1296 4343) (v k 648 2172) (v k 432 1448) (eqAt k 216 4343)

private theorem l2474 (k : Nat) : ((v k 1296 4359) = 0) → ((v k 432 1453) = 0) → False := m3x01 (v k 1296 4358) (v k 432 1453) (eqAt k 216 4358)

private theorem l2491 (k : Nat) : ((v k 1296 4360) = 1) → ((v k 1296 4359) ≠ 0) → ((v k 648 2180) ≠ 0) → False := m2y10 (v k 1296 4359) (v k 648 2180) (eqAt k 216 4359)

private theorem l2494 (k : Nat) : ((v k 1296 4360) = 2) → ((v k 1296 4359) ≠ 0) → ((v k 648 2180) ≠ 0) → False := m2y20 (v k 1296 4359) (v k 648 2180) (eqAt k 216 4359)

private theorem l2498 (k : Nat) : ((v k 1296 4360) = 3) → ((v k 1296 4359) ≠ 0) → ((v k 648 2180) ≠ 0) → False := m2y30 (v k 1296 4359) (v k 648 2180) (eqAt k 216 4359)

private theorem l2501 (k : Nat) : ((v k 1296 4361) = 0) → ((v k 1296 4360) = 0) → False := monex00 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2506 (k : Nat) : ((v k 1296 4361) = 2) → ((v k 1296 4360) ≠ 1) → False := money21 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2508 (k : Nat) : ((v k 1296 4361) = 3) → ((v k 1296 4360) ≠ 0) → False := money30 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2510 (k : Nat) : ((v k 1296 4361) = 3) → ((v k 1296 4360) ≠ 2) → False := money32 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2512 (k : Nat) : ((v k 1296 4362) = 0) → ((v k 648 2181) = 0) → False := m23x01 (v k 1296 4361) (v k 648 2181) (v k 432 1454) (eqAt k 216 4361)

private theorem l2514 (k : Nat) : ((v k 1296 4362) = 1) → ((v k 1296 4361) = 1) → False := m23x10 (v k 1296 4361) (v k 648 2181) (v k 432 1454) (eqAt k 216 4361)

private theorem l2520 (k : Nat) : ((v k 1296 4362) = 2) → ((v k 432 1454) = 2) → False := m23x22 (v k 1296 4361) (v k 648 2181) (v k 432 1454) (eqAt k 216 4361)

private theorem l2530 (k : Nat) : ((v k 1296 4395) = 0) → ((v k 432 1465) = 0) → False := m3x01 (v k 1296 4394) (v k 432 1465) (eqAt k 216 4394)

private theorem l2547 (k : Nat) : ((v k 1296 4396) = 1) → ((v k 1296 4395) ≠ 0) → ((v k 648 2198) ≠ 0) → False := m2y10 (v k 1296 4395) (v k 648 2198) (eqAt k 216 4395)

private theorem l2550 (k : Nat) : ((v k 1296 4396) = 2) → ((v k 1296 4395) ≠ 0) → ((v k 648 2198) ≠ 0) → False := m2y20 (v k 1296 4395) (v k 648 2198) (eqAt k 216 4395)

private theorem l2554 (k : Nat) : ((v k 1296 4396) = 3) → ((v k 1296 4395) ≠ 0) → ((v k 648 2198) ≠ 0) → False := m2y30 (v k 1296 4395) (v k 648 2198) (eqAt k 216 4395)

private theorem l2557 (k : Nat) : ((v k 1296 4397) = 0) → ((v k 1296 4396) = 0) → False := monex00 (v k 1296 4396) (eqAt k 216 4396)

private theorem l2562 (k : Nat) : ((v k 1296 4397) = 2) → ((v k 1296 4396) ≠ 1) → False := money21 (v k 1296 4396) (eqAt k 216 4396)

private theorem l2565 (k : Nat) : ((v k 1296 4397) = 3) → ((v k 1296 4396) ≠ 1) → False := money31 (v k 1296 4396) (eqAt k 216 4396)

private theorem l2568 (k : Nat) : ((v k 1296 4398) = 0) → ((v k 648 2199) = 0) → False := m23x01 (v k 1296 4397) (v k 648 2199) (v k 432 1466) (eqAt k 216 4397)

private theorem l2570 (k : Nat) : ((v k 1296 4398) = 1) → ((v k 1296 4397) = 1) → False := m23x10 (v k 1296 4397) (v k 648 2199) (v k 432 1466) (eqAt k 216 4397)

private theorem l2576 (k : Nat) : ((v k 1296 4398) = 2) → ((v k 432 1466) = 2) → False := m23x22 (v k 1296 4397) (v k 648 2199) (v k 432 1466) (eqAt k 216 4397)

private theorem l2587 (k : Nat) : ((v k 1296 4399) = 1) → ((v k 1296 4398) ≠ 0) → False := money10 (v k 1296 4398) (eqAt k 216 4398)

private theorem l2589 (k : Nat) : ((v k 1296 4399) = 2) → ((v k 1296 4398) ≠ 0) → False := money20 (v k 1296 4398) (eqAt k 216 4398)

private theorem l2592 (k : Nat) : ((v k 1296 4399) = 3) → ((v k 1296 4398) ≠ 0) → False := money30 (v k 1296 4398) (eqAt k 216 4398)

private theorem l2595 (k : Nat) : ((v k 1296 4400) = 0) → ((v k 1296 4399) = 0) → False := m2x00 (v k 1296 4399) (v k 648 2200) (eqAt k 216 4399)

private theorem l2596 (k : Nat) : ((v k 1296 4400) = 0) → ((v k 648 2200) = 0) → False := m2x01 (v k 1296 4399) (v k 648 2200) (eqAt k 216 4399)

private theorem l2603 (k : Nat) : ((v k 1296 4400) = 2) → ((v k 1296 4399) ≠ 1) → ((v k 648 2200) ≠ 1) → False := m2y21 (v k 1296 4399) (v k 648 2200) (eqAt k 216 4399)

private theorem l2607 (k : Nat) : ((v k 1296 4400) = 3) → ((v k 1296 4399) ≠ 1) → ((v k 648 2200) ≠ 1) → False := m2y31 (v k 1296 4399) (v k 648 2200) (eqAt k 216 4399)

private theorem l2610 (k : Nat) : ((v k 1296 4401) = 0) → ((v k 432 1467) = 0) → False := m3x01 (v k 1296 4400) (v k 432 1467) (eqAt k 216 4400)

private theorem l2611 (k : Nat) : ((v k 1296 4401) = 1) → ((v k 1296 4400) = 1) → False := m3x10 (v k 1296 4400) (v k 432 1467) (eqAt k 216 4400)

private theorem l2613 (k : Nat) : ((v k 1296 4401) = 1) → ((v k 1296 4400) ≠ 0) → ((v k 432 1467) ≠ 0) → False := m3y10 (v k 1296 4400) (v k 432 1467) (eqAt k 216 4400)

private theorem l2616 (k : Nat) : ((v k 1296 4401) = 2) → ((v k 1296 4400) ≠ 0) → ((v k 432 1467) ≠ 0) → False := m3y20 (v k 1296 4400) (v k 432 1467) (eqAt k 216 4400)

private theorem l2620 (k : Nat) : ((v k 1296 4401) = 3) → ((v k 1296 4400) ≠ 0) → ((v k 432 1467) ≠ 0) → False := m3y30 (v k 1296 4400) (v k 432 1467) (eqAt k 216 4400)

private theorem l2623 (k : Nat) : ((v k 1296 4402) = 0) → ((v k 1296 4401) = 0) → False := m2x00 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2624 (k : Nat) : ((v k 1296 4402) = 0) → ((v k 648 2201) = 0) → False := m2x01 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2626 (k : Nat) : ((v k 1296 4402) = 1) → ((v k 648 2201) = 1) → False := m2x11 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2627 (k : Nat) : ((v k 1296 4402) = 1) → ((v k 1296 4401) ≠ 0) → ((v k 648 2201) ≠ 0) → False := m2y10 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2628 (k : Nat) : ((v k 1296 4402) = 2) → ((v k 1296 4401) = 2) → False := m2x20 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2629 (k : Nat) : ((v k 1296 4402) = 2) → ((v k 648 2201) = 2) → False := m2x21 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2630 (k : Nat) : ((v k 1296 4402) = 2) → ((v k 1296 4401) ≠ 0) → ((v k 648 2201) ≠ 0) → False := m2y20 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2631 (k : Nat) : ((v k 1296 4402) = 2) → ((v k 1296 4401) ≠ 1) → ((v k 648 2201) ≠ 1) → False := m2y21 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2634 (k : Nat) : ((v k 1296 4402) = 3) → ((v k 1296 4401) ≠ 0) → ((v k 648 2201) ≠ 0) → False := m2y30 (v k 1296 4401) (v k 648 2201) (eqAt k 216 4401)

private theorem l2637 (k : Nat) : ((v k 1296 4403) = 0) → ((v k 1296 4402) = 0) → False := monex00 (v k 1296 4402) (eqAt k 216 4402)

private theorem l2639 (k : Nat) : ((v k 1296 4403) = 1) → ((v k 1296 4402) ≠ 0) → False := money10 (v k 1296 4402) (eqAt k 216 4402)

private theorem l2642 (k : Nat) : ((v k 1296 4403) = 2) → ((v k 1296 4402) ≠ 1) → False := money21 (v k 1296 4402) (eqAt k 216 4402)

private theorem l2644 (k : Nat) : ((v k 1296 4403) = 3) → ((v k 1296 4402) ≠ 0) → False := money30 (v k 1296 4402) (eqAt k 216 4402)

private theorem l2646 (k : Nat) : ((v k 1296 4403) = 3) → ((v k 1296 4402) ≠ 2) → False := money32 (v k 1296 4402) (eqAt k 216 4402)

private theorem l2648 (k : Nat) : ((v k 1296 4404) = 0) → ((v k 648 2202) = 0) → False := m23x01 (v k 1296 4403) (v k 648 2202) (v k 432 1468) (eqAt k 216 4403)

private theorem l2650 (k : Nat) : ((v k 1296 4404) = 1) → ((v k 1296 4403) = 1) → False := m23x10 (v k 1296 4403) (v k 648 2202) (v k 432 1468) (eqAt k 216 4403)

private theorem l2654 (k : Nat) : ((v k 1296 4404) = 2) → ((v k 1296 4403) = 2) → False := m23x20 (v k 1296 4403) (v k 648 2202) (v k 432 1468) (eqAt k 216 4403)

private theorem l2655 (k : Nat) : ((v k 1296 4404) = 2) → ((v k 648 2202) = 2) → False := m23x21 (v k 1296 4403) (v k 648 2202) (v k 432 1468) (eqAt k 216 4403)

private theorem l2656 (k : Nat) : ((v k 1296 4404) = 2) → ((v k 432 1468) = 2) → False := m23x22 (v k 1296 4403) (v k 648 2202) (v k 432 1468) (eqAt k 216 4403)

private theorem l2657 (k : Nat) : ((v k 1296 4404) = 2) → ((v k 1296 4403) ≠ 0) → ((v k 648 2202) ≠ 0) → ((v k 432 1468) ≠ 0) → False := m23y20 (v k 1296 4403) (v k 648 2202) (v k 432 1468) (eqAt k 216 4403)

private theorem l2658 (k : Nat) : ((v k 1296 4404) = 2) → ((v k 1296 4403) ≠ 1) → ((v k 648 2202) ≠ 1) → ((v k 432 1468) ≠ 1) → False := m23y21 (v k 1296 4403) (v k 648 2202) (v k 432 1468) (eqAt k 216 4403)

private theorem l2665 (k : Nat) (h : Excluded k) : ((v k 1296 4344) = 3) → False := h.1

private theorem l2666 (k : Nat) (h : Excluded k) : ((v k 1296 4362) = 3) → False := h.2.1

private theorem l2667 (k : Nat) (h : Excluded k) : ((v k 1296 4398) = 3) → False := h.2.2.1

private theorem l2668 (k : Nat) (h : Excluded k) : ((v k 1296 4404) = 3) → False := h.2.2.2

private theorem l2669 (k : Nat) : ((v k 1296 4403) = 3) → False := by
    intro a0
    have s2644 : (v k 1296 4402) = 0 := Classical.byContradiction (fun hw => l2644 k a0 hw)
    have s2646 : (v k 1296 4402) = 2 := Classical.byContradiction (fun hw => l2646 k a0 hw)
    exact l1074 k s2644 s2646

private theorem l2670 (k : Nat) : ((v k 1296 4401) = 3) → ((v k 1296 4402) = 2) → False := by
    intro a0 a1
    have s1068 : (v k 1296 4401) ≠ 0 := (fun hw => l1068 k hw a0)
    have s1070 : (v k 1296 4401) ≠ 1 := (fun hw => l1070 k hw a0)
    have s2630 : (v k 648 2201) = 0 := Classical.byContradiction (fun hw => l2630 k a1 s1068 hw)
    have s2631 : (v k 648 2201) = 1 := Classical.byContradiction (fun hw => l2631 k a1 s1070 hw)
    exact l940 k s2630 s2631

private theorem l2671 (k : Nat) : ((v k 1296 4401) ≠ 1) → ((v k 1296 4402) = 2) → ((v k 1296 4403) ≠ 1) → ((v k 1296 4404) = 2) → False := by
    intro a0 a1 a2 a3
    have s2670 : (v k 1296 4401) ≠ 3 := (fun hw => l2670 k hw a1)
    have s2629 : (v k 648 2201) ≠ 2 := (fun hw => l2629 k a1 hw)
    have s2628 : (v k 1296 4401) ≠ 2 := (fun hw => l2628 k a1 hw)
    have s2655 : (v k 648 2202) ≠ 2 := (fun hw => l2655 k a3 hw)
    have s1065 : (v k 1296 4401) = 0 := Classical.byContradiction (fun hw => l1065 k hw a0 s2628 s2670)
    have s2631 : (v k 648 2201) = 1 := Classical.byContradiction (fun hw => l2631 k a1 a0 hw)
    have s2610 : (v k 432 1467) ≠ 0 := (fun hw => l2610 k s1065 hw)
    have s2405 : (v k 648 2200) = 0 := Classical.byContradiction (fun hw => l2405 k s2631 hw)
    have s2416 : (v k 648 2202) ≠ 1 := (fun hw => l2416 k hw s2631)
    have s2390 : (v k 324 1100) ≠ 0 := (fun hw => l2390 k s2405 hw)
    have s2658 : (v k 432 1468) = 1 := Classical.byContradiction (fun hw => l2658 k a3 a2 s2416 hw)
    have s2197 : (v k 216 734) = 0 := Classical.byContradiction (fun hw => l2197 k s2658 s2610 hw)
    have s570 : (v k 216 734) ≠ 2 := (fun hw => l570 k s2197 hw)
    have s1814 : (v k 108 367) ≠ 0 := (fun hw => l1814 k s2197 hw)
    have s2415 : (v k 648 2202) ≠ 0 := (fun hw => l2415 k hw s2197)
    have s1984 : (v k 324 1101) ≠ 2 := (fun hw => l1984 k hw s2390 s1814)
    have s946 : (v k 648 2202) = 3 := Classical.byContradiction (fun hw => l946 k s2415 s2416 s2655 hw)
    exact l2430 k s946 s2629 s1984 s570

private theorem l2672 (k : Nat) (h : Excluded k) : ((v k 648 2202) = 3) → ((v k 1296 4402) = 2) → ((v k 1296 4403) ≠ 1) → ((v k 1296 4404) = 2) → False := by
    intro a0 a1 a2 a3
    have s2667 : (v k 1296 4398) ≠ 3 := (fun hw => l2667 k h hw)
    have s2671 : (v k 1296 4401) = 1 := Classical.byContradiction (fun hw => l2671 k hw a1 a2 a3)
    have s1066 : (v k 1296 4401) ≠ 0 := (fun hw => l1066 k hw s2671)
    have s2630 : (v k 648 2201) = 0 := Classical.byContradiction (fun hw => l2630 k a1 s1066 hw)
    have s940 : (v k 648 2201) ≠ 1 := (fun hw => l940 k s2630 hw)
    have s2629 : (v k 648 2201) ≠ 2 := (fun hw => l2629 k a1 hw)
    have s951 : (v k 648 2202) ≠ 1 := (fun hw => l951 k hw a0)
    have s2658 : (v k 432 1468) = 1 := Classical.byContradiction (fun hw => l2658 k a3 a2 s951 hw)
    have s2196 : (v k 216 734) ≠ 1 := (fun hw => l2196 k s2658 hw)
    have s2429 : (v k 324 1101) = 1 := Classical.byContradiction (fun hw => l2429 k a0 s940 hw s2196)
    have s684 : (v k 324 1101) ≠ 2 := (fun hw => l684 k s2429 hw)
    have s1980 : (v k 108 367) ≠ 1 := (fun hw => l1980 k s2429 hw)
    have s2430 : (v k 216 734) = 2 := Classical.byContradiction (fun hw => l2430 k a0 s2629 s684 hw)
    have s570 : (v k 216 734) ≠ 0 := (fun hw => l570 k hw s2430)
    have s1818 : (v k 216 733) ≠ 2 := (fun hw => l1818 k s2430 hw)
    have s1821 : (v k 216 733) = 1 := Classical.byContradiction (fun hw => l1821 k s2430 hw s1980)
    have s2197 : (v k 432 1467) = 0 := Classical.byContradiction (fun hw => l2197 k s2658 hw s570)
    have s562 : (v k 216 733) ≠ 0 := (fun hw => l562 k hw s1821)
    have s1805 : (v k 216 732) = 0 := Classical.byContradiction (fun hw => l1805 k s1821 hw)
    have s2168 : (v k 432 1466) ≠ 1 := (fun hw => l2168 k hw s1821)
    have s2378 : (v k 648 2199) ≠ 1 := (fun hw => l2378 k hw s1821)
    have s2179 : (v k 432 1466) ≠ 0 := (fun hw => l2179 k s2197 hw)
    have s2138 : (v k 432 1464) ≠ 0 := (fun hw => l2138 k hw s1805)
    have s2335 : (v k 648 2196) ≠ 0 := (fun hw => l2335 k hw s1805)
    have s2157 : (v k 432 1465) ≠ 1 := (fun hw => l2157 k hw s2138)
    have s2159 : (v k 432 1465) ≠ 2 := (fun hw => l2159 k hw s2138)
    have s2162 : (v k 432 1465) ≠ 3 := (fun hw => l2162 k hw s2138)
    have s2353 : (v k 648 2197) ≠ 1 := (fun hw => l2353 k hw s2335)
    have s2355 : (v k 648 2197) ≠ 2 := (fun hw => l2355 k hw s2335)
    have s2358 : (v k 648 2197) ≠ 3 := (fun hw => l2358 k hw s2335)
    have s792 : (v k 432 1465) = 0 := Classical.byContradiction (fun hw => l792 k hw s2157 s2159 s2162)
    have s2178 : (v k 432 1466) ≠ 3 := (fun hw => l2178 k hw s2159 s1818)
    have s911 : (v k 648 2197) = 0 := Classical.byContradiction (fun hw => l911 k hw s2353 s2355 s2358)
    have s2530 : (v k 1296 4395) ≠ 0 := (fun hw => l2530 k hw s792)
    have s799 : (v k 432 1466) = 2 := Classical.byContradiction (fun hw => l799 k s2179 s2168 hw s2178)
    have s2361 : (v k 648 2198) ≠ 0 := (fun hw => l2361 k hw s911)
    have s2547 : (v k 1296 4396) ≠ 1 := (fun hw => l2547 k hw s2530 s2361)
    have s2550 : (v k 1296 4396) ≠ 2 := (fun hw => l2550 k hw s2530 s2361)
    have s2554 : (v k 1296 4396) ≠ 3 := (fun hw => l2554 k hw s2530 s2361)
    have s2576 : (v k 1296 4398) ≠ 2 := (fun hw => l2576 k hw s799)
    have s2382 : (v k 648 2199) ≠ 2 := (fun hw => l2382 k hw s2361 s562)
    have s2386 : (v k 648 2199) ≠ 3 := (fun hw => l2386 k hw s2361 s562)
    have s1030 : (v k 1296 4396) = 0 := Classical.byContradiction (fun hw => l1030 k hw s2547 s2550 s2554)
    have s2562 : (v k 1296 4397) ≠ 2 := (fun hw => l2562 k hw s2547)
    have s2565 : (v k 1296 4397) ≠ 3 := (fun hw => l2565 k hw s2547)
    have s925 : (v k 648 2199) = 0 := Classical.byContradiction (fun hw => l925 k hw s2378 s2382 s2386)
    have s2557 : (v k 1296 4397) ≠ 0 := (fun hw => l2557 k hw s1030)
    have s2568 : (v k 1296 4398) ≠ 0 := (fun hw => l2568 k hw s925)
    have s1037 : (v k 1296 4397) = 1 := Classical.byContradiction (fun hw => l1037 k s2557 hw s2562 s2565)
    have s1044 : (v k 1296 4398) = 1 := Classical.byContradiction (fun hw => l1044 k s2568 hw s2576 s2667)
    exact l2570 k s1044 s1037

private theorem l2673 (k : Nat) : ((v k 648 2198) = 0) → ((v k 648 2198) ≠ 1) → ((v k 648 2199) ≠ 1) → ((v k 216 733) ≠ 2) → False := by
    intro a0 a1 a2 a3
    have s920 : (v k 648 2198) ≠ 2 := (fun hw => l920 k a0 hw)
    have s2361 : (v k 648 2197) ≠ 0 := (fun hw => l2361 k a0 hw)
    have s2375 : (v k 648 2199) ≠ 0 := (fun hw => l2375 k hw a0)
    have s2388 : (v k 648 2199) ≠ 3 := (fun hw => l2388 k hw s920 a3)
    have s925 : (v k 648 2199) = 2 := Classical.byContradiction (fun hw => l925 k s2375 a2 hw s2388)
    have s2383 : (v k 216 733) = 1 := Classical.byContradiction (fun hw => l2383 k s925 a1 hw)
    have s1805 : (v k 216 732) = 0 := Classical.byContradiction (fun hw => l1805 k s2383 hw)
    have s2335 : (v k 648 2196) ≠ 0 := (fun hw => l2335 k hw s1805)
    have s2353 : (v k 648 2197) ≠ 1 := (fun hw => l2353 k hw s2335)
    have s2355 : (v k 648 2197) ≠ 2 := (fun hw => l2355 k hw s2335)
    have s2358 : (v k 648 2197) ≠ 3 := (fun hw => l2358 k hw s2335)
    exact l911 k s2361 s2353 s2355 s2358

private theorem l2674 (k : Nat) : ((v k 648 2199) = 2) → ((v k 648 2198) ≠ 0) → ((v k 648 2198) ≠ 1) → False := by
    intro a0 a1 a2
    have s2382 : (v k 216 733) = 0 := Classical.byContradiction (fun hw => l2382 k a0 a1 hw)
    have s2383 : (v k 216 733) = 1 := Classical.byContradiction (fun hw => l2383 k a0 a2 hw)
    exact l562 k s2382 s2383

private theorem l2678 (k : Nat) : ((v k 648 2198) = 0) → ((v k 648 2199) ≠ 1) → ((v k 216 733) ≠ 2) → False := by
    intro a0 a1 a2
    have s919 : (v k 648 2198) ≠ 1 := (fun hw => l919 k a0 hw)
    exact l2673 k a0 s919 a1 a2

private theorem l2679 (k : Nat) : ((v k 1296 4395) ≠ 0) → ((v k 1296 4396) ≠ 0) → ((v k 648 2198) ≠ 0) → ((v k 1296 4396) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s2550 : (v k 1296 4396) ≠ 2 := (fun hw => l2550 k hw a0 a2)
    have s2554 : (v k 1296 4396) ≠ 3 := (fun hw => l2554 k hw a0 a2)
    exact l1030 k a1 a3 s2550 s2554

private theorem l2683 (k : Nat) : ((v k 648 2198) = 1) → ((v k 648 2199) ≠ 1) → ((v k 648 2198) ≠ 0) → ((v k 648 2199) ≠ 0) → ((v k 216 734) = 2) → ((v k 648 2200) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s1818 : (v k 216 733) ≠ 2 := (fun hw => l1818 k a4 hw)
    have s922 : (v k 648 2198) ≠ 2 := (fun hw => l922 k a0 hw)
    have s2364 : (v k 324 1099) ≠ 1 := (fun hw => l2364 k a0 hw)
    have s2388 : (v k 648 2199) ≠ 3 := (fun hw => l2388 k hw s922 s1818)
    have s925 : (v k 648 2199) = 2 := Classical.byContradiction (fun hw => l925 k a3 a1 hw s2388)
    have s2382 : (v k 216 733) = 0 := Classical.byContradiction (fun hw => l2382 k s925 a2 hw)
    have s2394 : (v k 648 2200) ≠ 2 := (fun hw => l2394 k hw s925)
    have s562 : (v k 216 733) ≠ 1 := (fun hw => l562 k s2382 hw)
    have s1821 : (v k 108 367) = 1 := Classical.byContradiction (fun hw => l1821 k a4 s562 hw)
    have s1575 : (v k 108 366) = 0 := Classical.byContradiction (fun hw => l1575 k s1821 hw)
    have s1937 : (v k 324 1098) ≠ 0 := (fun hw => l1937 k hw s1575)
    have s1957 : (v k 324 1099) ≠ 2 := (fun hw => l1957 k hw s1937)
    have s1960 : (v k 324 1099) ≠ 3 := (fun hw => l1960 k hw s1937)
    have s666 : (v k 324 1099) = 0 := Classical.byContradiction (fun hw => l666 k hw s2364 s1957 s1960)
    have s1963 : (v k 324 1100) ≠ 0 := (fun hw => l1963 k hw s666)
    have s2393 : (v k 648 2200) ≠ 1 := (fun hw => l2393 k hw a3 s1963)
    have s2400 : (v k 648 2200) ≠ 3 := (fun hw => l2400 k hw a3 s1963)
    exact l932 k a5 s2393 s2394 s2400

private theorem l2684 (k : Nat) : ((v k 648 2199) ≠ 1) → ((v k 648 2198) ≠ 0) → ((v k 648 2200) ≠ 0) → ((v k 648 2199) ≠ 0) → ((v k 216 734) = 2) → False := by
    intro a0 a1 a2 a3 a4
    have s2683 : (v k 648 2198) ≠ 1 := (fun hw => l2683 k hw a0 a1 a3 a4 a2)
    have s2674 : (v k 648 2199) ≠ 2 := (fun hw => l2674 k hw a1 s2683)
    have s925 : (v k 648 2199) = 3 := Classical.byContradiction (fun hw => l925 k a3 a0 s2674 hw)
    have s2386 : (v k 216 733) = 0 := Classical.byContradiction (fun hw => l2386 k s925 a1 hw)
    have s2387 : (v k 216 733) = 1 := Classical.byContradiction (fun hw => l2387 k s925 s2683 hw)
    exact l562 k s2386 s2387

private theorem l2685 (k : Nat) : ((v k 648 2199) = 1) → ((v k 648 2199) ≠ 0) → ((v k 216 734) = 2) → ((v k 648 2200) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2378 : (v k 216 733) ≠ 1 := (fun hw => l2378 k a0 hw)
    have s2391 : (v k 648 2200) ≠ 1 := (fun hw => l2391 k hw a0)
    have s1821 : (v k 108 367) = 1 := Classical.byContradiction (fun hw => l1821 k a2 s2378 hw)
    have s1575 : (v k 108 366) = 0 := Classical.byContradiction (fun hw => l1575 k s1821 hw)
    have s1937 : (v k 324 1098) ≠ 0 := (fun hw => l1937 k hw s1575)
    have s1955 : (v k 324 1099) ≠ 1 := (fun hw => l1955 k hw s1937)
    have s1957 : (v k 324 1099) ≠ 2 := (fun hw => l1957 k hw s1937)
    have s1960 : (v k 324 1099) ≠ 3 := (fun hw => l1960 k hw s1937)
    have s666 : (v k 324 1099) = 0 := Classical.byContradiction (fun hw => l666 k hw s1955 s1957 s1960)
    have s1963 : (v k 324 1100) ≠ 0 := (fun hw => l1963 k hw s666)
    have s2396 : (v k 648 2200) ≠ 2 := (fun hw => l2396 k hw a1 s1963)
    have s2400 : (v k 648 2200) ≠ 3 := (fun hw => l2400 k hw a1 s1963)
    exact l932 k a3 s2391 s2396 s2400

private theorem l2686 (k : Nat) : ((v k 648 2199) ≠ 0) → ((v k 216 734) = 2) → ((v k 648 2200) ≠ 0) → False := by
    intro a0 a1 a2
    have s1818 : (v k 216 733) ≠ 2 := (fun hw => l1818 k a1 hw)
    have s2685 : (v k 648 2199) ≠ 1 := (fun hw => l2685 k hw a0 a1 a2)
    have s2678 : (v k 648 2198) ≠ 0 := (fun hw => l2678 k hw s2685 s1818)
    exact l2684 k s2685 s2678 a2 a0 a1

private theorem l2687 (k : Nat) : ((v k 216 734) = 2) → ((v k 324 1101) ≠ 2) → ((v k 324 1101) ≠ 1) → ((v k 648 2200) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1819 : (v k 108 367) ≠ 2 := (fun hw => l1819 k a0 hw)
    have s2686 : (v k 648 2199) = 0 := Classical.byContradiction (fun hw => l2686 k hw a0 a3)
    have s2376 : (v k 216 733) ≠ 0 := (fun hw => l2376 k s2686 hw)
    have s1820 : (v k 108 367) = 0 := Classical.byContradiction (fun hw => l1820 k a0 s2376 hw)
    have s380 : (v k 108 367) ≠ 1 := (fun hw => l380 k s1820 hw)
    have s1978 : (v k 324 1101) ≠ 0 := (fun hw => l1978 k hw s1820)
    have s680 : (v k 324 1101) = 3 := Classical.byContradiction (fun hw => l680 k s1978 a2 a1 hw)
    have s1989 : (v k 324 1100) = 1 := Classical.byContradiction (fun hw => l1989 k s680 hw s380)
    have s1990 : (v k 324 1100) = 2 := Classical.byContradiction (fun hw => l1990 k s680 hw s1819)
    exact l677 k s1989 s1990

private theorem l2688 (k : Nat) : ((v k 108 367) = 0) → ((v k 108 367) ≠ 1) → ((v k 216 734) ≠ 2) → ((v k 216 734) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s381 : (v k 108 367) ≠ 2 := (fun hw => l381 k a0 hw)
    have s1814 : (v k 216 734) ≠ 0 := (fun hw => l1814 k hw a0)
    have s568 : (v k 216 734) = 3 := Classical.byContradiction (fun hw => l568 k s1814 a3 a2 hw)
    have s1825 : (v k 216 733) = 1 := Classical.byContradiction (fun hw => l1825 k s568 hw a1)
    have s1826 : (v k 216 733) = 2 := Classical.byContradiction (fun hw => l1826 k s568 hw s381)
    exact l565 k s1825 s1826

private theorem l2689 (k : Nat) : ((v k 108 367) = 3) → False := by
    intro a0
    have s1580 : (v k 108 366) = 0 := Classical.byContradiction (fun hw => l1580 k a0 hw)
    have s1582 : (v k 108 366) = 2 := Classical.byContradiction (fun hw => l1582 k a0 hw)
    exact l374 k s1580 s1582

private theorem l2690 (k : Nat) : ((v k 108 367) = 2) → False := by
    intro a0
    have s1577 : (v k 108 366) = 0 := Classical.byContradiction (fun hw => l1577 k a0 hw)
    have s1578 : (v k 108 366) = 1 := Classical.byContradiction (fun hw => l1578 k a0 hw)
    exact l373 k s1577 s1578

private theorem l2691 (k : Nat) : ((v k 108 367) ≠ 1) → ((v k 216 734) ≠ 2) → ((v k 216 734) ≠ 1) → False := by
    intro a0 a1 a2
    have s2690 : (v k 108 367) ≠ 2 := (fun hw => l2690 k hw)
    have s2689 : (v k 108 367) ≠ 3 := (fun hw => l2689 k hw)
    have s2688 : (v k 108 367) ≠ 0 := (fun hw => l2688 k hw a0 a1 a2)
    exact l379 k s2688 a0 s2690 s2689

private theorem l2692 (k : Nat) : ((v k 216 734) ≠ 2) → ((v k 216 734) ≠ 1) → False := by
    intro a0 a1
    have s2690 : (v k 108 367) ≠ 2 := (fun hw => l2690 k hw)
    have s2691 : (v k 108 367) = 1 := Classical.byContradiction (fun hw => l2691 k hw a0 a1)
    have s1575 : (v k 108 366) = 0 := Classical.byContradiction (fun hw => l1575 k s2691 hw)
    have s1786 : (v k 216 732) ≠ 0 := (fun hw => l1786 k hw s1575)
    have s1805 : (v k 216 733) ≠ 1 := (fun hw => l1805 k hw s1786)
    have s1807 : (v k 216 733) ≠ 2 := (fun hw => l1807 k hw s1786)
    have s1810 : (v k 216 733) ≠ 3 := (fun hw => l1810 k hw s1786)
    have s1826 : (v k 216 734) ≠ 3 := (fun hw => l1826 k hw s1807 s2690)
    have s561 : (v k 216 733) = 0 := Classical.byContradiction (fun hw => l561 k hw s1805 s1807 s1810)
    have s568 : (v k 216 734) = 0 := Classical.byContradiction (fun hw => l568 k hw a1 a0 s1826)
    exact l1813 k s568 s561

private theorem l2693 (k : Nat) (h : Excluded k) : ((v k 1296 4402) = 2) → ((v k 1296 4403) ≠ 1) → ((v k 1296 4404) = 2) → False := by
    intro a0 a1 a2
    have s2655 : (v k 648 2202) ≠ 2 := (fun hw => l2655 k a2 hw)
    have s2671 : (v k 1296 4401) = 1 := Classical.byContradiction (fun hw => l2671 k hw a0 a1 a2)
    have s1066 : (v k 1296 4401) ≠ 0 := (fun hw => l1066 k hw s2671)
    have s2611 : (v k 1296 4400) ≠ 1 := (fun hw => l2611 k s2671 hw)
    have s2630 : (v k 648 2201) = 0 := Classical.byContradiction (fun hw => l2630 k a0 s1066 hw)
    have s2403 : (v k 648 2200) ≠ 0 := (fun hw => l2403 k s2630 hw)
    have s2413 : (v k 648 2202) ≠ 0 := (fun hw => l2413 k hw s2630)
    have s2672 : (v k 648 2202) ≠ 3 := (fun hw => l2672 k h hw a0 a1 a2)
    have s946 : (v k 648 2202) = 1 := Classical.byContradiction (fun hw => l946 k s2413 hw s2655 s2672)
    have s2417 : (v k 324 1101) ≠ 1 := (fun hw => l2417 k s946 hw)
    have s2418 : (v k 216 734) ≠ 1 := (fun hw => l2418 k s946 hw)
    have s2692 : (v k 216 734) = 2 := Classical.byContradiction (fun hw => l2692 k hw s2418)
    have s2686 : (v k 648 2199) = 0 := Classical.byContradiction (fun hw => l2686 k hw s2692 s2403)
    have s2687 : (v k 324 1101) = 2 := Classical.byContradiction (fun hw => l2687 k s2692 hw s2417 s2403)
    have s2376 : (v k 216 733) ≠ 0 := (fun hw => l2376 k s2686 hw)
    have s2568 : (v k 1296 4398) ≠ 0 := (fun hw => l2568 k hw s2686)
    have s1820 : (v k 108 367) = 0 := Classical.byContradiction (fun hw => l1820 k s2692 s2376 hw)
    have s2587 : (v k 1296 4399) ≠ 1 := (fun hw => l2587 k hw s2568)
    have s2589 : (v k 1296 4399) ≠ 2 := (fun hw => l2589 k hw s2568)
    have s2592 : (v k 1296 4399) ≠ 3 := (fun hw => l2592 k hw s2568)
    have s380 : (v k 108 367) ≠ 1 := (fun hw => l380 k s1820 hw)
    have s1051 : (v k 1296 4399) = 0 := Classical.byContradiction (fun hw => l1051 k hw s2587 s2589 s2592)
    have s1985 : (v k 324 1100) = 1 := Classical.byContradiction (fun hw => l1985 k s2687 hw s380)
    have s2595 : (v k 1296 4400) ≠ 0 := (fun hw => l2595 k hw s1051)
    have s2392 : (v k 648 2200) ≠ 1 := (fun hw => l2392 k hw s1985)
    have s2603 : (v k 1296 4400) ≠ 2 := (fun hw => l2603 k hw s2587 s2392)
    have s2607 : (v k 1296 4400) ≠ 3 := (fun hw => l2607 k hw s2587 s2392)
    exact l1058 k s2595 s2611 s2603 s2607

private theorem l2694 (k : Nat) (h : Excluded k) : ((v k 216 733) = 1) → ((v k 216 733) ≠ 2) → False := by
    intro a0 a1
    have s2667 : (v k 1296 4398) ≠ 3 := (fun hw => l2667 k h hw)
    have s562 : (v k 216 733) ≠ 0 := (fun hw => l562 k hw a0)
    have s1805 : (v k 216 732) = 0 := Classical.byContradiction (fun hw => l1805 k a0 hw)
    have s2168 : (v k 432 1466) ≠ 1 := (fun hw => l2168 k hw a0)
    have s2378 : (v k 648 2199) ≠ 1 := (fun hw => l2378 k hw a0)
    have s2138 : (v k 432 1464) ≠ 0 := (fun hw => l2138 k hw s1805)
    have s2678 : (v k 648 2198) ≠ 0 := (fun hw => l2678 k hw s2378 a1)
    have s2157 : (v k 432 1465) ≠ 1 := (fun hw => l2157 k hw s2138)
    have s2159 : (v k 432 1465) ≠ 2 := (fun hw => l2159 k hw s2138)
    have s2162 : (v k 432 1465) ≠ 3 := (fun hw => l2162 k hw s2138)
    have s2386 : (v k 648 2199) ≠ 3 := (fun hw => l2386 k hw s2678 s562)
    have s2382 : (v k 648 2199) ≠ 2 := (fun hw => l2382 k hw s2678 s562)
    have s2178 : (v k 432 1466) ≠ 3 := (fun hw => l2178 k hw s2159 a1)
    have s792 : (v k 432 1465) = 0 := Classical.byContradiction (fun hw => l792 k hw s2157 s2159 s2162)
    have s925 : (v k 648 2199) = 0 := Classical.byContradiction (fun hw => l925 k hw s2378 s2382 s2386)
    have s2165 : (v k 432 1466) ≠ 0 := (fun hw => l2165 k hw s792)
    have s2530 : (v k 1296 4395) ≠ 0 := (fun hw => l2530 k hw s792)
    have s2568 : (v k 1296 4398) ≠ 0 := (fun hw => l2568 k hw s925)
    have s799 : (v k 432 1466) = 2 := Classical.byContradiction (fun hw => l799 k s2165 s2168 hw s2178)
    have s2547 : (v k 1296 4396) ≠ 1 := (fun hw => l2547 k hw s2530 s2678)
    have s2679 : (v k 1296 4396) = 0 := Classical.byContradiction (fun hw => l2679 k s2530 hw s2678 s2547)
    have s2576 : (v k 1296 4398) ≠ 2 := (fun hw => l2576 k hw s799)
    have s2562 : (v k 1296 4397) ≠ 2 := (fun hw => l2562 k hw s2547)
    have s2565 : (v k 1296 4397) ≠ 3 := (fun hw => l2565 k hw s2547)
    have s2557 : (v k 1296 4397) ≠ 0 := (fun hw => l2557 k hw s2679)
    have s1044 : (v k 1296 4398) = 1 := Classical.byContradiction (fun hw => l1044 k s2568 hw s2576 s2667)
    have s1037 : (v k 1296 4397) = 1 := Classical.byContradiction (fun hw => l1037 k s2557 hw s2562 s2565)
    exact l2570 k s1044 s1037

private theorem l2695 (k : Nat) : ((v k 648 2200) = 0) → ((v k 648 2201) ≠ 1) → False := by
    intro a0 a1
    have s933 : (v k 648 2200) ≠ 1 := (fun hw => l933 k a0 hw)
    have s2403 : (v k 648 2201) ≠ 0 := (fun hw => l2403 k hw a0)
    have s2408 : (v k 648 2201) ≠ 2 := (fun hw => l2408 k hw s933)
    have s2411 : (v k 648 2201) ≠ 3 := (fun hw => l2411 k hw s933)
    exact l939 k s2403 a1 s2408 s2411

private theorem l2696 (k : Nat) (h : Excluded k) : ((v k 216 734) = 2) → ((v k 648 2200) ≠ 0) → False := by
    intro a0 a1
    have s1818 : (v k 216 733) ≠ 2 := (fun hw => l1818 k a0 hw)
    have s2686 : (v k 648 2199) = 0 := Classical.byContradiction (fun hw => l2686 k hw a0 a1)
    have s2694 : (v k 216 733) ≠ 1 := (fun hw => l2694 k h hw s1818)
    have s2376 : (v k 216 733) ≠ 0 := (fun hw => l2376 k s2686 hw)
    have s1821 : (v k 108 367) = 1 := Classical.byContradiction (fun hw => l1821 k a0 s2694 hw)
    have s1820 : (v k 108 367) = 0 := Classical.byContradiction (fun hw => l1820 k a0 s2376 hw)
    exact l380 k s1820 s1821

private theorem l2697 (k : Nat) : ((v k 216 734) = 1) → ((v k 1296 4403) ≠ 1) → ((v k 1296 4404) = 2) → False := by
    intro a0 a1 a2
    have s2196 : (v k 432 1468) ≠ 1 := (fun hw => l2196 k hw a0)
    have s2418 : (v k 648 2202) ≠ 1 := (fun hw => l2418 k hw a0)
    exact l2658 k a2 a1 s2418 s2196

private theorem l2698 (k : Nat) (h : Excluded k) : ((v k 1296 4403) ≠ 1) → ((v k 1296 4404) = 2) → False := by
    intro a0 a1
    have s2669 : (v k 1296 4403) ≠ 3 := (fun hw => l2669 k hw)
    have s2654 : (v k 1296 4403) ≠ 2 := (fun hw => l2654 k a1 hw)
    have s1079 : (v k 1296 4403) = 0 := Classical.byContradiction (fun hw => l1079 k hw a0 s2654 s2669)
    have s2637 : (v k 1296 4402) ≠ 0 := (fun hw => l2637 k s1079 hw)
    have s2693 : (v k 1296 4402) ≠ 2 := (fun hw => l2693 k h hw a0 a1)
    have s2697 : (v k 216 734) ≠ 1 := (fun hw => l2697 k hw a0 a1)
    have s2692 : (v k 216 734) = 2 := Classical.byContradiction (fun hw => l2692 k hw s2697)
    have s570 : (v k 216 734) ≠ 0 := (fun hw => l570 k hw s2692)
    have s2696 : (v k 648 2200) = 0 := Classical.byContradiction (fun hw => l2696 k h s2692 hw)
    have s2403 : (v k 648 2201) ≠ 0 := (fun hw => l2403 k hw s2696)
    have s2695 : (v k 648 2201) = 1 := Classical.byContradiction (fun hw => l2695 k s2696 hw)
    have s2416 : (v k 648 2202) ≠ 1 := (fun hw => l2416 k hw s2695)
    have s2626 : (v k 1296 4402) ≠ 1 := (fun hw => l2626 k hw s2695)
    have s2658 : (v k 432 1468) = 1 := Classical.byContradiction (fun hw => l2658 k a1 a0 s2416 hw)
    have s1072 : (v k 1296 4402) = 3 := Classical.byContradiction (fun hw => l1072 k s2637 s2626 s2693 hw)
    have s2197 : (v k 432 1467) = 0 := Classical.byContradiction (fun hw => l2197 k s2658 hw s570)
    have s2634 : (v k 1296 4401) = 0 := Classical.byContradiction (fun hw => l2634 k s1072 hw s2403)
    exact l2610 k s2634 s2197

private theorem l2699 (k : Nat) (h : Excluded k) : ((v k 216 734) = 2) → ((v k 1296 4404) = 2) → False := by
    intro a0 a1
    have s2698 : (v k 1296 4403) = 1 := Classical.byContradiction (fun hw => l2698 k h hw a1)
    have s2639 : (v k 1296 4402) = 0 := Classical.byContradiction (fun hw => l2639 k s2698 hw)
    have s2623 : (v k 1296 4401) ≠ 0 := (fun hw => l2623 k s2639 hw)
    have s1080 : (v k 1296 4403) ≠ 0 := (fun hw => l1080 k hw s2698)
    have s1818 : (v k 216 733) ≠ 2 := (fun hw => l1818 k a0 hw)
    have s2696 : (v k 648 2200) = 0 := Classical.byContradiction (fun hw => l2696 k h a0 hw)
    have s2694 : (v k 216 733) ≠ 1 := (fun hw => l2694 k h hw s1818)
    have s2390 : (v k 324 1100) ≠ 0 := (fun hw => l2390 k s2696 hw)
    have s2596 : (v k 1296 4400) ≠ 0 := (fun hw => l2596 k hw s2696)
    have s1821 : (v k 108 367) = 1 := Classical.byContradiction (fun hw => l1821 k a0 s2694 hw)
    have s380 : (v k 108 367) ≠ 0 := (fun hw => l380 k hw s1821)
    have s1980 : (v k 324 1101) ≠ 1 := (fun hw => l1980 k hw s1821)
    have s1988 : (v k 324 1101) ≠ 3 := (fun hw => l1988 k hw s2390 s380)
    have s1984 : (v k 324 1101) ≠ 2 := (fun hw => l1984 k hw s2390 s380)
    have s680 : (v k 324 1101) = 0 := Classical.byContradiction (fun hw => l680 k hw s1980 s1984 s1988)
    have s2414 : (v k 648 2202) ≠ 0 := (fun hw => l2414 k hw s680)
    have s2657 : (v k 432 1468) = 0 := Classical.byContradiction (fun hw => l2657 k a1 s1080 s2414 hw)
    have s2193 : (v k 432 1467) ≠ 0 := (fun hw => l2193 k s2657 hw)
    have s2613 : (v k 1296 4401) ≠ 1 := (fun hw => l2613 k hw s2596 s2193)
    have s2620 : (v k 1296 4401) ≠ 3 := (fun hw => l2620 k hw s2596 s2193)
    have s2616 : (v k 1296 4401) ≠ 2 := (fun hw => l2616 k hw s2596 s2193)
    exact l1065 k s2623 s2613 s2616 s2620

private theorem l2700 (k : Nat) : ((v k 432 1467) ≠ 0) → ((v k 1296 4400) ≠ 0) → ((v k 1296 4401) ≠ 0) → False := by
    intro a0 a1 a2
    have s2613 : (v k 1296 4401) ≠ 1 := (fun hw => l2613 k hw a1 a0)
    have s2620 : (v k 1296 4401) ≠ 3 := (fun hw => l2620 k hw a1 a0)
    have s2616 : (v k 1296 4401) ≠ 2 := (fun hw => l2616 k hw a1 a0)
    exact l1065 k a2 s2613 s2616 s2620

private theorem l2701 (k : Nat) (h : Excluded k) : ((v k 432 1467) = 0) → ((v k 1296 4404) = 2) → False := by
    intro a0 a1
    have s2699 : (v k 216 734) ≠ 2 := (fun hw => l2699 k h hw a1)
    have s2692 : (v k 216 734) = 1 := Classical.byContradiction (fun hw => l2692 k s2699 hw)
    have s2196 : (v k 432 1468) ≠ 1 := (fun hw => l2196 k hw s2692)
    have s2656 : (v k 432 1468) ≠ 2 := (fun hw => l2656 k a1 hw)
    have s808 : (v k 432 1467) ≠ 2 := (fun hw => l808 k a0 hw)
    have s2193 : (v k 432 1468) ≠ 0 := (fun hw => l2193 k hw a0)
    have s2206 : (v k 432 1468) ≠ 3 := (fun hw => l2206 k hw s808 s2699)
    exact l813 k s2193 s2196 s2656 s2206

private theorem l2702 (k : Nat) (h : Excluded k) : ((v k 1296 4404) = 2) → False := by
    intro a0
    have s2698 : (v k 1296 4403) = 1 := Classical.byContradiction (fun hw => l2698 k h hw a0)
    have s2639 : (v k 1296 4402) = 0 := Classical.byContradiction (fun hw => l2639 k s2698 hw)
    have s2623 : (v k 1296 4401) ≠ 0 := (fun hw => l2623 k s2639 hw)
    have s2624 : (v k 648 2201) ≠ 0 := (fun hw => l2624 k s2639 hw)
    have s2701 : (v k 432 1467) ≠ 0 := (fun hw => l2701 k h hw a0)
    have s2700 : (v k 1296 4400) = 0 := Classical.byContradiction (fun hw => l2700 k s2701 hw s2623)
    have s2596 : (v k 648 2200) ≠ 0 := (fun hw => l2596 k s2700 hw)
    have s2405 : (v k 648 2201) ≠ 1 := (fun hw => l2405 k hw s2596)
    have s2407 : (v k 648 2201) ≠ 2 := (fun hw => l2407 k hw s2596)
    have s2410 : (v k 648 2201) ≠ 3 := (fun hw => l2410 k hw s2596)
    exact l939 k s2624 s2405 s2407 s2410

private theorem l2708 (k : Nat) : ((v k 216 733) = 3) → False := by
    intro a0
    have s1810 : (v k 216 732) = 0 := Classical.byContradiction (fun hw => l1810 k a0 hw)
    have s1812 : (v k 216 732) = 2 := Classical.byContradiction (fun hw => l1812 k a0 hw)
    exact l556 k s1810 s1812

private theorem l2711 (k : Nat) : ((v k 1296 4361) = 3) → False := by
    intro a0
    have s2508 : (v k 1296 4360) = 0 := Classical.byContradiction (fun hw => l2508 k a0 hw)
    have s2510 : (v k 1296 4360) = 2 := Classical.byContradiction (fun hw => l2510 k a0 hw)
    exact l997 k s2508 s2510

private theorem l2714 (k : Nat) : ((v k 1296 4343) = 3) → False := by
    intro a0
    have s2452 : (v k 1296 4342) = 0 := Classical.byContradiction (fun hw => l2452 k a0 hw)
    have s2454 : (v k 1296 4342) = 2 := Classical.byContradiction (fun hw => l2454 k a0 hw)
    exact l962 k s2452 s2454

private theorem l2716 (k : Nat) : ((v k 648 2179) = 3) → False := by
    intro a0
    have s2302 : (v k 648 2178) = 0 := Classical.byContradiction (fun hw => l2302 k a0 hw)
    have s2304 : (v k 648 2178) = 2 := Classical.byContradiction (fun hw => l2304 k a0 hw)
    exact l871 k s2302 s2304

private theorem l2717 (k : Nat) : ((v k 648 2168) = 2) → ((v k 648 2169) = 3) → False := by
    intro a0 a1
    have s829 : (v k 648 2168) ≠ 0 := (fun hw => l829 k hw a0)
    have s831 : (v k 648 2168) ≠ 1 := (fun hw => l831 k hw a0)
    have s2232 : (v k 216 723) = 0 := Classical.byContradiction (fun hw => l2232 k a1 s829 hw)
    have s2233 : (v k 216 723) = 1 := Classical.byContradiction (fun hw => l2233 k a1 s831 hw)
    exact l492 k s2232 s2233

private theorem l2718 (k : Nat) : ((v k 648 2168) ≠ 2) → ((v k 648 2169) = 3) → False := by
    intro a0 a1
    have s2234 : (v k 216 723) = 2 := Classical.byContradiction (fun hw => l2234 k a1 a0 hw)
    have s493 : (v k 216 723) ≠ 0 := (fun hw => l493 k hw s2234)
    have s495 : (v k 216 723) ≠ 1 := (fun hw => l495 k hw s2234)
    have s2232 : (v k 648 2168) = 0 := Classical.byContradiction (fun hw => l2232 k a1 hw s493)
    have s2233 : (v k 648 2168) = 1 := Classical.byContradiction (fun hw => l2233 k a1 hw s495)
    exact l828 k s2232 s2233

private theorem l2719 (k : Nat) : ((v k 648 2169) = 3) → False := by
    intro a0
    have s2717 : (v k 648 2168) ≠ 2 := (fun hw => l2717 k hw a0)
    exact l2718 k s2717 a0

private theorem l2720 (k : Nat) : ((v k 432 1463) = 3) → False := by
    intro a0
    have s2134 : (v k 432 1462) = 0 := Classical.byContradiction (fun hw => l2134 k a0 hw)
    have s2136 : (v k 432 1462) = 2 := Classical.byContradiction (fun hw => l2136 k a0 hw)
    exact l773 k s2134 s2136

private theorem l2721 (k : Nat) : ((v k 216 731) ≠ 0) → ((v k 216 732) = 1) → ((v k 216 728) ≠ 0) → ((v k 108 366) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1788 : (v k 216 731) ≠ 1 := (fun hw => l1788 k a1 hw)
    have s1791 : (v k 72 244) = 0 := Classical.byContradiction (fun hw => l1791 k a1 a0 a3 hw)
    have s1461 : (v k 72 243) ≠ 0 := (fun hw => l1461 k s1791 hw)
    have s1751 : (v k 216 729) ≠ 1 := (fun hw => l1751 k hw a2 s1461)
    have s1754 : (v k 216 729) ≠ 2 := (fun hw => l1754 k hw a2 s1461)
    have s1758 : (v k 216 729) ≠ 3 := (fun hw => l1758 k hw a2 s1461)
    have s533 : (v k 216 729) = 0 := Classical.byContradiction (fun hw => l533 k hw s1751 s1754 s1758)
    have s1761 : (v k 216 730) ≠ 0 := (fun hw => l1761 k hw s533)
    have s1779 : (v k 216 731) ≠ 2 := (fun hw => l1779 k hw s1761)
    have s1782 : (v k 216 731) ≠ 3 := (fun hw => l1782 k hw s1761)
    exact l547 k a0 s1788 s1779 s1782

private theorem l2722 (k : Nat) : ((v k 432 1462) ≠ 0) → ((v k 432 1463) ≠ 0) → False := by
    intro a0 a1
    have s2720 : (v k 432 1463) ≠ 3 := (fun hw => l2720 k hw)
    have s2129 : (v k 432 1463) ≠ 1 := (fun hw => l2129 k hw a0)
    have s2131 : (v k 432 1463) ≠ 2 := (fun hw => l2131 k hw a0)
    exact l778 k a1 s2129 s2131 s2720

private theorem l2723 (k : Nat) : ((v k 216 732) = 2) → ((v k 216 728) ≠ 0) → ((v k 216 731) ≠ 0) → ((v k 108 366) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1792 : (v k 216 731) ≠ 2 := (fun hw => l1792 k a0 hw)
    have s1795 : (v k 72 244) = 0 := Classical.byContradiction (fun hw => l1795 k a0 a2 a3 hw)
    have s1461 : (v k 72 243) ≠ 0 := (fun hw => l1461 k s1795 hw)
    have s1751 : (v k 216 729) ≠ 1 := (fun hw => l1751 k hw a1 s1461)
    have s1754 : (v k 216 729) ≠ 2 := (fun hw => l1754 k hw a1 s1461)
    have s1758 : (v k 216 729) ≠ 3 := (fun hw => l1758 k hw a1 s1461)
    have s533 : (v k 216 729) = 0 := Classical.byContradiction (fun hw => l533 k hw s1751 s1754 s1758)
    have s1761 : (v k 216 730) ≠ 0 := (fun hw => l1761 k hw s533)
    have s1777 : (v k 216 731) ≠ 1 := (fun hw => l1777 k hw s1761)
    have s1782 : (v k 216 731) ≠ 3 := (fun hw => l1782 k hw s1761)
    exact l547 k a2 s1777 s1792 s1782

private theorem l2724 (k : Nat) : ((v k 216 728) ≠ 0) → ((v k 432 1464) = 0) → ((v k 108 366) ≠ 0) → False := by
    intro a0 a1 a2
    have s2137 : (v k 432 1463) ≠ 0 := (fun hw => l2137 k a1 hw)
    have s2722 : (v k 432 1462) = 0 := Classical.byContradiction (fun hw => l2722 k hw s2137)
    have s2114 : (v k 216 731) ≠ 0 := (fun hw => l2114 k s2722 hw)
    have s2138 : (v k 216 732) ≠ 0 := (fun hw => l2138 k a1 hw)
    have s2721 : (v k 216 732) ≠ 1 := (fun hw => l2721 k s2114 hw a0 a2)
    have s2723 : (v k 216 732) ≠ 2 := (fun hw => l2723 k hw a0 s2114 a2)
    have s554 : (v k 216 732) = 3 := Classical.byContradiction (fun hw => l554 k s2138 s2721 s2723 hw)
    have s1797 : (v k 216 731) ≠ 3 := (fun hw => l1797 k s554 hw)
    have s1800 : (v k 72 244) = 0 := Classical.byContradiction (fun hw => l1800 k s554 s2114 a2 hw)
    have s1461 : (v k 72 243) ≠ 0 := (fun hw => l1461 k s1800 hw)
    have s1751 : (v k 216 729) ≠ 1 := (fun hw => l1751 k hw a0 s1461)
    have s1754 : (v k 216 729) ≠ 2 := (fun hw => l1754 k hw a0 s1461)
    have s1758 : (v k 216 729) ≠ 3 := (fun hw => l1758 k hw a0 s1461)
    have s533 : (v k 216 729) = 0 := Classical.byContradiction (fun hw => l533 k hw s1751 s1754 s1758)
    have s1761 : (v k 216 730) ≠ 0 := (fun hw => l1761 k hw s533)
    have s1777 : (v k 216 731) ≠ 1 := (fun hw => l1777 k hw s1761)
    have s1779 : (v k 216 731) ≠ 2 := (fun hw => l1779 k hw s1761)
    exact l547 k s2114 s1777 s1779 s1797

private theorem l2725 (k : Nat) : ((v k 432 1464) = 0) → ((v k 108 366) ≠ 0) → False := by
    intro a0 a1
    have s2137 : (v k 432 1463) ≠ 0 := (fun hw => l2137 k a0 hw)
    have s2722 : (v k 432 1462) = 0 := Classical.byContradiction (fun hw => l2722 k hw s2137)
    have s2114 : (v k 216 731) ≠ 0 := (fun hw => l2114 k s2722 hw)
    have s2724 : (v k 216 728) = 0 := Classical.byContradiction (fun hw => l2724 k hw a0 a1)
    have s1734 : (v k 108 364) ≠ 0 := (fun hw => l1734 k s2724 hw)
    have s1547 : (v k 108 365) ≠ 1 := (fun hw => l1547 k hw s1734)
    have s1549 : (v k 108 365) ≠ 2 := (fun hw => l1549 k hw s1734)
    have s1552 : (v k 108 365) ≠ 3 := (fun hw => l1552 k hw s1734)
    have s365 : (v k 108 365) = 0 := Classical.byContradiction (fun hw => l365 k hw s1547 s1549 s1552)
    have s1762 : (v k 216 730) ≠ 0 := (fun hw => l1762 k hw s365)
    have s1777 : (v k 216 731) ≠ 1 := (fun hw => l1777 k hw s1762)
    have s1779 : (v k 216 731) ≠ 2 := (fun hw => l1779 k hw s1762)
    have s1782 : (v k 216 731) ≠ 3 := (fun hw => l1782 k hw s1762)
    exact l547 k s2114 s1777 s1779 s1782

private theorem l2726 (k : Nat) : ((v k 108 364) ≠ 0) → ((v k 108 365) ≠ 0) → False := by
    intro a0 a1
    have s1547 : (v k 108 365) ≠ 1 := (fun hw => l1547 k hw a0)
    have s1549 : (v k 108 365) ≠ 2 := (fun hw => l1549 k hw a0)
    have s1552 : (v k 108 365) ≠ 3 := (fun hw => l1552 k hw a0)
    exact l365 k a1 s1547 s1549 s1552

private theorem l2727 (k : Nat) : ((v k 216 731) = 1) → ((v k 216 731) ≠ 0) → ((v k 216 734) = 1) → False := by
    intro a0 a1 a2
    have s2690 : (v k 108 367) ≠ 2 := (fun hw => l2690 k hw)
    have s2689 : (v k 108 367) ≠ 3 := (fun hw => l2689 k hw)
    have s2708 : (v k 216 733) ≠ 3 := (fun hw => l2708 k hw)
    have s1816 : (v k 108 367) ≠ 1 := (fun hw => l1816 k a2 hw)
    have s379 : (v k 108 367) = 0 := Classical.byContradiction (fun hw => l379 k hw s1816 s2690 s2689)
    have s1573 : (v k 108 366) ≠ 0 := (fun hw => l1573 k s379 hw)
    have s1815 : (v k 216 733) ≠ 1 := (fun hw => l1815 k a2 hw)
    have s1777 : (v k 216 730) = 0 := Classical.byContradiction (fun hw => l1777 k a0 hw)
    have s1788 : (v k 216 732) ≠ 1 := (fun hw => l1788 k hw a0)
    have s1761 : (v k 216 729) ≠ 0 := (fun hw => l1761 k s1777 hw)
    have s1762 : (v k 108 365) ≠ 0 := (fun hw => l1762 k s1777 hw)
    have s1808 : (v k 216 733) ≠ 2 := (fun hw => l1808 k hw s1788)
    have s561 : (v k 216 733) = 0 := Classical.byContradiction (fun hw => l561 k hw s1815 s1808 s2708)
    have s1803 : (v k 216 732) ≠ 0 := (fun hw => l1803 k s561 hw)
    have s2726 : (v k 108 364) = 0 := Classical.byContradiction (fun hw => l2726 k hw s1762)
    have s1734 : (v k 216 728) ≠ 0 := (fun hw => l1734 k hw s2726)
    have s2723 : (v k 216 732) ≠ 2 := (fun hw => l2723 k hw s1734 a1 s1573)
    have s554 : (v k 216 732) = 3 := Classical.byContradiction (fun hw => l554 k s1803 s1788 s2723 hw)
    have s1800 : (v k 72 244) = 0 := Classical.byContradiction (fun hw => l1800 k s554 a1 s1573 hw)
    have s1461 : (v k 72 243) ≠ 0 := (fun hw => l1461 k s1800 hw)
    have s1751 : (v k 216 729) ≠ 1 := (fun hw => l1751 k hw s1734 s1461)
    have s1754 : (v k 216 729) ≠ 2 := (fun hw => l1754 k hw s1734 s1461)
    have s1758 : (v k 216 729) ≠ 3 := (fun hw => l1758 k hw s1734 s1461)
    exact l533 k s1761 s1751 s1754 s1758

private theorem l2728 (k : Nat) : ((v k 216 731) = 2) → False := by
    intro a0
    have s1779 : (v k 216 730) = 0 := Classical.byContradiction (fun hw => l1779 k a0 hw)
    have s1780 : (v k 216 730) = 1 := Classical.byContradiction (fun hw => l1780 k a0 hw)
    exact l541 k s1779 s1780

private theorem l2729 (k : Nat) : ((v k 216 731) = 3) → False := by
    intro a0
    have s1782 : (v k 216 730) = 0 := Classical.byContradiction (fun hw => l1782 k a0 hw)
    have s1784 : (v k 216 730) = 2 := Classical.byContradiction (fun hw => l1784 k a0 hw)
    exact l542 k s1782 s1784

private theorem l2730 (k : Nat) : ((v k 216 731) ≠ 0) → ((v k 216 734) = 1) → False := by
    intro a0 a1
    have s2728 : (v k 216 731) ≠ 2 := (fun hw => l2728 k hw)
    have s2729 : (v k 216 731) ≠ 3 := (fun hw => l2729 k hw)
    have s2727 : (v k 216 731) ≠ 1 := (fun hw => l2727 k hw a0 a1)
    exact l547 k a0 s2727 s2728 s2729

private theorem l2731 (k : Nat) : ((v k 324 1098) ≠ 0) → ((v k 324 1099) ≠ 0) → False := by
    intro a0 a1
    have s1955 : (v k 324 1099) ≠ 1 := (fun hw => l1955 k hw a0)
    have s1957 : (v k 324 1099) ≠ 2 := (fun hw => l1957 k hw a0)
    have s1960 : (v k 324 1099) ≠ 3 := (fun hw => l1960 k hw a0)
    exact l666 k a1 s1955 s1957 s1960

private theorem l2732 (k : Nat) : ((v k 324 1096) ≠ 0) → ((v k 324 1097) ≠ 0) → False := by
    intro a0 a1
    have s1927 : (v k 324 1097) ≠ 1 := (fun hw => l1927 k hw a0)
    have s1929 : (v k 324 1097) ≠ 2 := (fun hw => l1929 k hw a0)
    have s1932 : (v k 324 1097) ≠ 3 := (fun hw => l1932 k hw a0)
    exact l652 k a1 s1927 s1929 s1932

private theorem l2733 (k : Nat) : ((v k 108 365) ≠ 0) → ((v k 324 1095) ≠ 0) → False := by
    intro a0 a1
    have s2726 : (v k 108 364) = 0 := Classical.byContradiction (fun hw => l2726 k hw a0)
    have s359 : (v k 108 364) ≠ 1 := (fun hw => l359 k s2726 hw)
    have s1857 : (v k 324 1092) ≠ 0 := (fun hw => l1857 k hw s2726)
    have s1550 : (v k 108 365) ≠ 2 := (fun hw => l1550 k hw s359)
    have s1553 : (v k 108 365) ≠ 3 := (fun hw => l1553 k hw s359)
    have s1875 : (v k 324 1093) ≠ 1 := (fun hw => l1875 k hw s1857)
    have s1877 : (v k 324 1093) ≠ 2 := (fun hw => l1877 k hw s1857)
    have s1880 : (v k 324 1093) ≠ 3 := (fun hw => l1880 k hw s1857)
    have s365 : (v k 108 365) = 1 := Classical.byContradiction (fun hw => l365 k a0 hw s1550 s1553)
    have s624 : (v k 324 1093) = 0 := Classical.byContradiction (fun hw => l624 k hw s1875 s1877 s1880)
    have s1900 : (v k 324 1095) ≠ 1 := (fun hw => l1900 k hw s365)
    have s1883 : (v k 324 1094) ≠ 0 := (fun hw => l1883 k hw s624)
    have s1904 : (v k 324 1095) ≠ 2 := (fun hw => l1904 k hw s1883 a0)
    have s1908 : (v k 324 1095) ≠ 3 := (fun hw => l1908 k hw s1883 a0)
    exact l638 k a1 s1900 s1904 s1908

private theorem l2736 (k : Nat) : ((v k 432 1445) = 2) → False := by
    intro a0
    have s2023 : (v k 432 1444) = 0 := Classical.byContradiction (fun hw => l2023 k a0 hw)
    have s2024 : (v k 432 1444) = 1 := Classical.byContradiction (fun hw => l2024 k a0 hw)
    exact l702 k s2023 s2024

private theorem l2738 (k : Nat) : ((v k 72 240) ≠ 0) → ((v k 72 241) ≠ 0) → False := by
    intro a0 a1
    have s1425 : (v k 72 241) ≠ 1 := (fun hw => l1425 k hw a0)
    have s1427 : (v k 72 241) ≠ 2 := (fun hw => l1427 k hw a0)
    have s1430 : (v k 72 241) ≠ 3 := (fun hw => l1430 k hw a0)
    exact l295 k a1 s1425 s1427 s1430

private theorem l2742 (k : Nat) : ((v k 54 183) ≠ 0) → ((v k 324 1098) = 0) → False := by
    intro a0 a1
    have s1935 : (v k 324 1097) ≠ 0 := (fun hw => l1935 k a1 hw)
    have s2732 : (v k 324 1096) = 0 := Classical.byContradiction (fun hw => l2732 k hw s1935)
    have s1912 : (v k 162 548) ≠ 0 := (fun hw => l1912 k s2732 hw)
    have s1936 : (v k 162 549) ≠ 0 := (fun hw => l1936 k a1 hw)
    have s1643 : (v k 162 549) ≠ 1 := (fun hw => l1643 k hw s1912 a0)
    have s1646 : (v k 162 549) ≠ 2 := (fun hw => l1646 k hw s1912 a0)
    have s1650 : (v k 162 549) ≠ 3 := (fun hw => l1650 k hw s1912 a0)
    exact l463 k s1936 s1643 s1646 s1650

private theorem l2743 (k : Nat) : ((v k 36 120) ≠ 0) → ((v k 36 121) ≠ 1) → ((v k 36 121) ≠ 0) → False := by
    intro a0 a1 a2
    have s1201 : (v k 36 121) ≠ 2 := (fun hw => l1201 k hw a0)
    have s1204 : (v k 36 121) ≠ 3 := (fun hw => l1204 k hw a0)
    exact l148 k a2 a1 s1201 s1204

private theorem l2744 (k : Nat) : ((v k 36 121) ≠ 1) → ((v k 36 121) ≠ 0) → False := by
    intro a0 a1
    have s2743 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l2743 k hw a0 a1)
    have s142 : (v k 36 120) ≠ 1 := (fun hw => l142 k s2743 hw)
    have s1202 : (v k 36 121) ≠ 2 := (fun hw => l1202 k hw s142)
    have s1205 : (v k 36 121) ≠ 3 := (fun hw => l1205 k hw s142)
    exact l148 k a1 a0 s1202 s1205

private theorem l2745 (k : Nat) : ((v k 18 60) ≠ 0) → ((v k 18 61) ≠ 0) → False := by
    intro a0 a1
    have s1119 : (v k 18 61) ≠ 1 := (fun hw => l1119 k hw a0)
    have s1121 : (v k 18 61) ≠ 2 := (fun hw => l1121 k hw a0)
    have s1124 : (v k 18 61) ≠ 3 := (fun hw => l1124 k hw a0)
    exact l50 k a1 s1119 s1121 s1124

private theorem l2746 (k : Nat) : ((v k 324 1098) = 0) → False := by
    intro a0
    have s1935 : (v k 324 1097) ≠ 0 := (fun hw => l1935 k a0 hw)
    have s2732 : (v k 324 1096) = 0 := Classical.byContradiction (fun hw => l2732 k hw s1935)
    have s1911 : (v k 324 1095) ≠ 0 := (fun hw => l1911 k s2732 hw)
    have s2733 : (v k 108 365) = 0 := Classical.byContradiction (fun hw => l2733 k hw s1911)
    have s1545 : (v k 108 364) ≠ 0 := (fun hw => l1545 k s2733 hw)
    have s2742 : (v k 54 183) = 0 := Classical.byContradiction (fun hw => l2742 k hw a0)
    have s1367 : (v k 54 182) ≠ 0 := (fun hw => l1367 k s2742 hw)
    have s1368 : (v k 18 61) ≠ 0 := (fun hw => l1368 k s2742 hw)
    have s2745 : (v k 18 60) = 0 := Classical.byContradiction (fun hw => l2745 k hw s1368)
    have s1180 : (v k 36 120) ≠ 0 := (fun hw => l1180 k hw s2745)
    have s1199 : (v k 36 121) ≠ 1 := (fun hw => l1199 k hw s1180)
    have s2744 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l2744 k s1199 hw)
    have s1518 : (v k 108 363) ≠ 0 := (fun hw => l1518 k hw s2744)
    have s1538 : (v k 108 364) ≠ 2 := (fun hw => l1538 k hw s1518 s1367)
    have s1542 : (v k 108 364) ≠ 3 := (fun hw => l1542 k hw s1518 s1367)
    have s358 : (v k 108 364) = 1 := Classical.byContradiction (fun hw => l358 k s1545 hw s1538 s1542)
    exact l1535 k s358 s1518 s1367

private theorem l2750 (k : Nat) : ((v k 324 1099) ≠ 0) → False := by
    intro a0
    have s2746 : (v k 324 1098) ≠ 0 := (fun hw => l2746 k hw)
    exact l2731 k s2746 a0

private theorem l2751 (k : Nat) : ((v k 324 1100) = 0) → False := by
    intro a0
    have s2750 : (v k 324 1099) = 0 := Classical.byContradiction (fun hw => l2750 k hw)
    exact l1963 k a0 s2750

private theorem l2755 (k : Nat) (h : Excluded k) : ((v k 216 725) ≠ 0) → ((v k 216 726) ≠ 2) → ((v k 36 121) = 0) → False := by
    intro a0 a1 a2
    have s2716 : (v k 648 2179) ≠ 3 := (fun hw => l2716 k hw)
    have s2711 : (v k 1296 4361) ≠ 3 := (fun hw => l2711 k hw)
    have s2666 : (v k 1296 4362) ≠ 3 := (fun hw => l2666 k h hw)
    have s1732 : (v k 216 727) ≠ 3 := (fun hw => l1732 k hw a1)
    have s1518 : (v k 108 363) ≠ 0 := (fun hw => l1518 k hw a2)
    have s1434 : (v k 72 242) ≠ 0 := (fun hw => l1434 k hw a2)
    have s1711 : (v k 216 726) ≠ 1 := (fun hw => l1711 k hw a0 s1518 s1434)
    have s1720 : (v k 216 726) ≠ 3 := (fun hw => l1720 k hw a0 s1518 s1434)
    have s1728 : (v k 216 727) ≠ 2 := (fun hw => l1728 k hw s1711)
    have s512 : (v k 216 726) = 0 := Classical.byContradiction (fun hw => l512 k hw s1711 a1 s1720)
    have s1723 : (v k 216 727) ≠ 0 := (fun hw => l1723 k hw s512)
    have s2072 : (v k 432 1452) ≠ 0 := (fun hw => l2072 k hw s512)
    have s2279 : (v k 648 2178) ≠ 0 := (fun hw => l2279 k hw s512)
    have s519 : (v k 216 727) = 1 := Classical.byContradiction (fun hw => l519 k s1723 hw s1728 s1732)
    have s2091 : (v k 432 1453) ≠ 1 := (fun hw => l2091 k hw s2072)
    have s2093 : (v k 432 1453) ≠ 2 := (fun hw => l2093 k hw s2072)
    have s2096 : (v k 432 1453) ≠ 3 := (fun hw => l2096 k hw s2072)
    have s2297 : (v k 648 2179) ≠ 1 := (fun hw => l2297 k hw s2279)
    have s2299 : (v k 648 2179) ≠ 2 := (fun hw => l2299 k hw s2279)
    have s2102 : (v k 432 1454) ≠ 1 := (fun hw => l2102 k hw s519)
    have s2322 : (v k 648 2181) ≠ 1 := (fun hw => l2322 k hw s519)
    have s2112 : (v k 432 1454) ≠ 3 := (fun hw => l2112 k hw s2093 s1728)
    have s750 : (v k 432 1453) = 0 := Classical.byContradiction (fun hw => l750 k hw s2091 s2093 s2096)
    have s876 : (v k 648 2179) = 0 := Classical.byContradiction (fun hw => l876 k hw s2297 s2299 s2716)
    have s2099 : (v k 432 1454) ≠ 0 := (fun hw => l2099 k hw s750)
    have s2474 : (v k 1296 4359) ≠ 0 := (fun hw => l2474 k hw s750)
    have s2305 : (v k 648 2180) ≠ 0 := (fun hw => l2305 k hw s876)
    have s757 : (v k 432 1454) = 2 := Classical.byContradiction (fun hw => l757 k s2099 s2102 hw s2112)
    have s2491 : (v k 1296 4360) ≠ 1 := (fun hw => l2491 k hw s2474 s2305)
    have s2498 : (v k 1296 4360) ≠ 3 := (fun hw => l2498 k hw s2474 s2305)
    have s2326 : (v k 648 2181) ≠ 2 := (fun hw => l2326 k hw s2305 s1723)
    have s2494 : (v k 1296 4360) ≠ 2 := (fun hw => l2494 k hw s2474 s2305)
    have s2330 : (v k 648 2181) ≠ 3 := (fun hw => l2330 k hw s2305 s1723)
    have s2520 : (v k 1296 4362) ≠ 2 := (fun hw => l2520 k hw s757)
    have s2506 : (v k 1296 4361) ≠ 2 := (fun hw => l2506 k hw s2491)
    have s995 : (v k 1296 4360) = 0 := Classical.byContradiction (fun hw => l995 k hw s2491 s2494 s2498)
    have s890 : (v k 648 2181) = 0 := Classical.byContradiction (fun hw => l890 k hw s2322 s2326 s2330)
    have s2501 : (v k 1296 4361) ≠ 0 := (fun hw => l2501 k hw s995)
    have s2512 : (v k 1296 4362) ≠ 0 := (fun hw => l2512 k hw s890)
    have s1002 : (v k 1296 4361) = 1 := Classical.byContradiction (fun hw => l1002 k s2501 hw s2506 s2711)
    have s1009 : (v k 1296 4362) = 1 := Classical.byContradiction (fun hw => l1009 k s2512 hw s2520 s2666)
    exact l2514 k s1009 s1002

private theorem l2757 (k : Nat) (h : Excluded k) : ((v k 216 732) ≠ 0) → ((v k 108 367) ≠ 1) → ((v k 1296 4401) ≠ 0) → False := by
    intro a0 a1 a2
    have s2690 : (v k 108 367) ≠ 2 := (fun hw => l2690 k hw)
    have s2689 : (v k 108 367) ≠ 3 := (fun hw => l2689 k hw)
    have s2708 : (v k 216 733) ≠ 3 := (fun hw => l2708 k hw)
    have s2751 : (v k 324 1100) ≠ 0 := (fun hw => l2751 k hw)
    have s2669 : (v k 1296 4403) ≠ 3 := (fun hw => l2669 k hw)
    have s2668 : (v k 1296 4404) ≠ 3 := (fun hw => l2668 k h hw)
    have s2702 : (v k 1296 4404) ≠ 2 := (fun hw => l2702 k h hw)
    have s379 : (v k 108 367) = 0 := Classical.byContradiction (fun hw => l379 k hw a1 s2690 s2689)
    have s1978 : (v k 324 1101) ≠ 0 := (fun hw => l1978 k hw s379)
    have s1814 : (v k 216 734) ≠ 0 := (fun hw => l1814 k hw s379)
    have s1805 : (v k 216 733) ≠ 1 := (fun hw => l1805 k hw a0)
    have s1807 : (v k 216 733) ≠ 2 := (fun hw => l1807 k hw a0)
    have s1821 : (v k 216 734) ≠ 2 := (fun hw => l1821 k hw s1805 a1)
    have s561 : (v k 216 733) = 0 := Classical.byContradiction (fun hw => l561 k hw s1805 s1807 s2708)
    have s2692 : (v k 216 734) = 1 := Classical.byContradiction (fun hw => l2692 k s1821 hw)
    have s2376 : (v k 648 2199) ≠ 0 := (fun hw => l2376 k hw s561)
    have s2418 : (v k 648 2202) ≠ 1 := (fun hw => l2418 k hw s2692)
    have s2396 : (v k 648 2200) ≠ 2 := (fun hw => l2396 k hw s2376 s2751)
    have s2393 : (v k 648 2200) ≠ 1 := (fun hw => l2393 k hw s2376 s2751)
    have s2400 : (v k 648 2200) ≠ 3 := (fun hw => l2400 k hw s2376 s2751)
    have s932 : (v k 648 2200) = 0 := Classical.byContradiction (fun hw => l932 k hw s2393 s2396 s2400)
    have s2403 : (v k 648 2201) ≠ 0 := (fun hw => l2403 k hw s932)
    have s2630 : (v k 1296 4402) ≠ 2 := (fun hw => l2630 k hw a2 s2403)
    have s2627 : (v k 1296 4402) ≠ 1 := (fun hw => l2627 k hw a2 s2403)
    have s2634 : (v k 1296 4402) ≠ 3 := (fun hw => l2634 k hw a2 s2403)
    have s2423 : (v k 648 2202) ≠ 2 := (fun hw => l2423 k hw s2403 s1978 s1814)
    have s2428 : (v k 648 2202) ≠ 3 := (fun hw => l2428 k hw s2403 s1978 s1814)
    have s2642 : (v k 1296 4403) ≠ 2 := (fun hw => l2642 k hw s2627)
    have s1072 : (v k 1296 4402) = 0 := Classical.byContradiction (fun hw => l1072 k hw s2627 s2630 s2634)
    have s946 : (v k 648 2202) = 0 := Classical.byContradiction (fun hw => l946 k hw s2418 s2423 s2428)
    have s2637 : (v k 1296 4403) ≠ 0 := (fun hw => l2637 k hw s1072)
    have s2648 : (v k 1296 4404) ≠ 0 := (fun hw => l2648 k hw s946)
    have s1079 : (v k 1296 4403) = 1 := Classical.byContradiction (fun hw => l1079 k s2637 hw s2642 s2669)
    have s1086 : (v k 1296 4404) = 1 := Classical.byContradiction (fun hw => l1086 k s2648 hw s2702 s2668)
    exact l2650 k s1086 s1079

private theorem l2758 (k : Nat) (h : Excluded k) : ((v k 216 732) = 0) → False := by
    intro a0
    have s2708 : (v k 216 733) ≠ 3 := (fun hw => l2708 k hw)
    have s555 : (v k 216 732) ≠ 1 := (fun hw => l555 k a0 hw)
    have s1803 : (v k 216 733) ≠ 0 := (fun hw => l1803 k hw a0)
    have s1808 : (v k 216 733) ≠ 2 := (fun hw => l1808 k hw s555)
    have s2694 : (v k 216 733) ≠ 1 := (fun hw => l2694 k h hw s1808)
    exact l561 k s1803 s2694 s1808 s2708

private theorem l2759 (k : Nat) (h : Excluded k) : ((v k 216 733) = 1) → False := by
    intro a0
    have s2758 : (v k 216 732) ≠ 0 := (fun hw => l2758 k h hw)
    exact l1805 k a0 s2758

private theorem l2760 (k : Nat) (h : Excluded k) : ((v k 216 733) = 2) → False := by
    intro a0
    have s2758 : (v k 216 732) ≠ 0 := (fun hw => l2758 k h hw)
    exact l1807 k a0 s2758

private theorem l2762 (k : Nat) (h : Excluded k) : ((v k 216 733) ≠ 0) → False := by
    intro a0
    have s2760 : (v k 216 733) ≠ 2 := (fun hw => l2760 k h hw)
    have s2708 : (v k 216 733) ≠ 3 := (fun hw => l2708 k hw)
    have s2759 : (v k 216 733) ≠ 1 := (fun hw => l2759 k h hw)
    exact l561 k a0 s2759 s2760 s2708

private theorem l2770 (k : Nat) : ((v k 18 61) = 1) → ((v k 108 366) = 0) → False := by
    intro a0 a1
    have s1555 : (v k 108 365) ≠ 0 := (fun hw => l1555 k a1 hw)
    have s2726 : (v k 108 364) = 0 := Classical.byContradiction (fun hw => l2726 k hw s1555)
    have s1532 : (v k 54 182) ≠ 0 := (fun hw => l1532 k s2726 hw)
    have s1556 : (v k 54 183) ≠ 0 := (fun hw => l1556 k a1 hw)
    have s51 : (v k 18 61) ≠ 0 := (fun hw => l51 k hw a0)
    have s1370 : (v k 54 183) ≠ 1 := (fun hw => l1370 k hw a0)
    have s1374 : (v k 54 183) ≠ 2 := (fun hw => l1374 k hw s1532 s51)
    have s1378 : (v k 54 183) ≠ 3 := (fun hw => l1378 k hw s1532 s51)
    exact l260 k s1556 s1370 s1374 s1378

private theorem l2776 (k : Nat) : ((v k 216 722) = 3) → ((v k 108 361) ≠ 2) → ((v k 108 361) ≠ 1) → False := by
    intro a0 a1 a2
    have s1665 : (v k 216 721) = 1 := Classical.byContradiction (fun hw => l1665 k a0 hw a2)
    have s1666 : (v k 216 721) = 2 := Classical.byContradiction (fun hw => l1666 k a0 hw a1)
    exact l481 k s1665 s1666

private theorem l2777 (k : Nat) : ((v k 72 239) = 3) → False := by
    intro a0
    have s1402 : (v k 72 238) = 0 := Classical.byContradiction (fun hw => l1402 k a0 hw)
    have s1404 : (v k 72 238) = 2 := Classical.byContradiction (fun hw => l1404 k a0 hw)
    exact l276 k s1402 s1404

private theorem l2778 (k : Nat) : ((v k 54 179) = 2) → False := by
    intro a0
    have s1319 : (v k 54 178) = 0 := Classical.byContradiction (fun hw => l1319 k a0 hw)
    have s1320 : (v k 54 178) = 1 := Classical.byContradiction (fun hw => l1320 k a0 hw)
    exact l226 k s1319 s1320

private theorem l2779 (k : Nat) : ((v k 54 176) = 2) → ((v k 54 177) = 3) → False := by
    intro a0 a1
    have s213 : (v k 54 176) ≠ 0 := (fun hw => l213 k hw a0)
    have s215 : (v k 54 176) ≠ 1 := (fun hw => l215 k hw a0)
    have s1298 : (v k 18 59) = 0 := Classical.byContradiction (fun hw => l1298 k a1 s213 hw)
    have s1299 : (v k 18 59) = 1 := Classical.byContradiction (fun hw => l1299 k a1 s215 hw)
    exact l37 k s1298 s1299

private theorem l2780 (k : Nat) : ((v k 18 59) = 2) → False := by
    intro a0
    have s1111 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l1111 k a0 hw)
    have s1112 : (v k 18 58) = 1 := Classical.byContradiction (fun hw => l1112 k a0 hw)
    exact l30 k s1111 s1112

private theorem l2781 (k : Nat) : ((v k 54 177) = 3) → False := by
    intro a0
    have s2780 : (v k 18 59) ≠ 2 := (fun hw => l2780 k hw)
    have s2779 : (v k 54 176) ≠ 2 := (fun hw => l2779 k hw a0)
    exact l1300 k a0 s2779 s2780

private theorem l2782 (k : Nat) : ((v k 18 59) = 3) → False := by
    intro a0
    have s1114 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l1114 k a0 hw)
    have s1116 : (v k 18 58) = 2 := Classical.byContradiction (fun hw => l1116 k a0 hw)
    exact l31 k s1114 s1116

private theorem l2783 (k : Nat) : ((v k 36 118) ≠ 0) → ((v k 36 119) ≠ 0) → False := by
    intro a0 a1
    have s1171 : (v k 36 119) ≠ 1 := (fun hw => l1171 k hw a0)
    have s1173 : (v k 36 119) ≠ 2 := (fun hw => l1173 k hw a0)
    have s1176 : (v k 36 119) ≠ 3 := (fun hw => l1176 k hw a0)
    exact l134 k a1 s1171 s1173 s1176

private theorem l2784 (k : Nat) : ((v k 12 39) ≠ 0) → ((v k 36 118) = 0) → False := by
    intro a0 a1
    have s2780 : (v k 18 59) ≠ 2 := (fun hw => l2780 k hw)
    have s2782 : (v k 18 59) ≠ 3 := (fun hw => l2782 k hw)
    have s1156 : (v k 18 59) ≠ 0 := (fun hw => l1156 k a1 hw)
    have s36 : (v k 18 59) = 1 := Classical.byContradiction (fun hw => l36 k s1156 hw s2780 s2782)
    have s1109 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l1109 k s36 hw)
    have s1128 : (v k 36 116) ≠ 0 := (fun hw => l1128 k hw s1109)
    have s1155 : (v k 36 117) ≠ 0 := (fun hw => l1155 k a1 hw)
    have s1145 : (v k 36 117) ≠ 1 := (fun hw => l1145 k hw s1128 a0)
    have s1148 : (v k 36 117) ≠ 2 := (fun hw => l1148 k hw s1128 a0)
    have s1152 : (v k 36 117) ≠ 3 := (fun hw => l1152 k hw s1128 a0)
    exact l120 k s1155 s1145 s1148 s1152

private theorem l2785 (k : Nat) : ((v k 36 119) ≠ 0) → ((v k 36 120) ≠ 1) → ((v k 18 60) ≠ 0) → ((v k 36 120) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2783 : (v k 36 118) = 0 := Classical.byContradiction (fun hw => l2783 k hw a0)
    have s2784 : (v k 12 39) = 0 := Classical.byContradiction (fun hw => l2784 k hw s2783)
    have s1093 : (v k 12 40) ≠ 0 := (fun hw => l1093 k hw s2784)
    have s1189 : (v k 36 120) ≠ 2 := (fun hw => l1189 k hw a0 a2 s1093)
    have s1194 : (v k 36 120) ≠ 3 := (fun hw => l1194 k hw a0 a2 s1093)
    exact l141 k a3 a1 s1189 s1194

private theorem l2786 (k : Nat) : ((v k 72 238) ≠ 0) → ((v k 72 239) ≠ 0) → False := by
    intro a0 a1
    have s2777 : (v k 72 239) ≠ 3 := (fun hw => l2777 k hw)
    have s1397 : (v k 72 239) ≠ 1 := (fun hw => l1397 k hw a0)
    have s1399 : (v k 72 239) ≠ 2 := (fun hw => l1399 k hw a0)
    exact l281 k a1 s1397 s1399 s2777

private theorem l2787 (k : Nat) : ((v k 18 60) = 0) → ((v k 18 61) ≠ 1) → False := by
    intro a0 a1
    have s44 : (v k 18 60) ≠ 1 := (fun hw => l44 k a0 hw)
    have s1117 : (v k 18 61) ≠ 0 := (fun hw => l1117 k hw a0)
    have s1122 : (v k 18 61) ≠ 2 := (fun hw => l1122 k hw s44)
    have s1125 : (v k 18 61) ≠ 3 := (fun hw => l1125 k hw s44)
    exact l50 k s1117 a1 s1122 s1125

private theorem l2788 (k : Nat) : ((v k 36 120) = 0) → ((v k 216 724) = 2) → False := by
    intro a0 a1
    have s1406 : (v k 72 240) ≠ 0 := (fun hw => l1406 k hw a0)
    have s1477 : (v k 108 360) ≠ 0 := (fun hw => l1477 k hw a0)
    have s2738 : (v k 72 241) = 0 := Classical.byContradiction (fun hw => l2738 k s1406 hw)
    have s1495 : (v k 108 361) ≠ 1 := (fun hw => l1495 k hw s1477)
    have s1497 : (v k 108 361) ≠ 2 := (fun hw => l1497 k hw s1477)
    have s1500 : (v k 108 361) ≠ 3 := (fun hw => l1500 k hw s1477)
    have s1668 : (v k 216 723) ≠ 0 := (fun hw => l1668 k hw s2738)
    have s337 : (v k 108 361) = 0 := Classical.byContradiction (fun hw => l337 k hw s1495 s1497 s1500)
    have s1688 : (v k 108 362) = 0 := Classical.byContradiction (fun hw => l1688 k a1 s1668 hw)
    exact l1503 k s1688 s337

private theorem l2789 (k : Nat) : ((v k 108 361) = 2) → False := by
    intro a0
    have s1497 : (v k 108 360) = 0 := Classical.byContradiction (fun hw => l1497 k a0 hw)
    have s1498 : (v k 108 360) = 1 := Classical.byContradiction (fun hw => l1498 k a0 hw)
    exact l331 k s1497 s1498

private theorem l2790 (k : Nat) : ((v k 54 180) ≠ 0) → ((v k 54 181) ≠ 0) → False := by
    intro a0 a1
    have s1345 : (v k 54 181) ≠ 1 := (fun hw => l1345 k hw a0)
    have s1347 : (v k 54 181) ≠ 2 := (fun hw => l1347 k hw a0)
    have s1350 : (v k 54 181) ≠ 3 := (fun hw => l1350 k hw a0)
    exact l246 k a1 s1345 s1347 s1350

private theorem l2791 (k : Nat) : ((v k 108 362) = 0) → False := by
    intro a0
    have s2789 : (v k 108 361) ≠ 2 := (fun hw => l2789 k hw)
    have s1503 : (v k 108 361) ≠ 0 := (fun hw => l1503 k a0 hw)
    have s1504 : (v k 54 181) ≠ 0 := (fun hw => l1504 k a0 hw)
    have s2790 : (v k 54 180) = 0 := Classical.byContradiction (fun hw => l2790 k hw s1504)
    have s1476 : (v k 108 360) ≠ 0 := (fun hw => l1476 k hw s2790)
    have s1495 : (v k 108 361) ≠ 1 := (fun hw => l1495 k hw s1476)
    have s1500 : (v k 108 361) ≠ 3 := (fun hw => l1500 k hw s1476)
    exact l337 k s1503 s1495 s2789 s1500

private theorem l2792 (k : Nat) : ((v k 216 724) = 2) → ((v k 18 60) ≠ 0) → False := by
    intro a0 a1
    have s2791 : (v k 108 362) ≠ 0 := (fun hw => l2791 k hw)
    have s2788 : (v k 36 120) ≠ 0 := (fun hw => l2788 k hw a0)
    have s1688 : (v k 216 723) = 0 := Classical.byContradiction (fun hw => l1688 k a0 hw s2791)
    have s1668 : (v k 72 241) ≠ 0 := (fun hw => l1668 k s1688 hw)
    have s2738 : (v k 72 240) = 0 := Classical.byContradiction (fun hw => l2738 k hw s1668)
    have s1405 : (v k 72 239) ≠ 0 := (fun hw => l1405 k s2738 hw)
    have s2786 : (v k 72 238) = 0 := Classical.byContradiction (fun hw => l2786 k hw s1405)
    have s1382 : (v k 36 119) ≠ 0 := (fun hw => l1382 k s2786 hw)
    have s2783 : (v k 36 118) = 0 := Classical.byContradiction (fun hw => l2783 k hw s1382)
    have s2785 : (v k 36 120) = 1 := Classical.byContradiction (fun hw => l2785 k s1382 hw a1 s2788)
    have s2784 : (v k 12 39) = 0 := Classical.byContradiction (fun hw => l2784 k hw s2783)
    have s1185 : (v k 12 40) = 0 := Classical.byContradiction (fun hw => l1185 k s2785 s1382 a1 hw)
    exact l1093 k s1185 s2784

private theorem l2793 (k : Nat) : ((v k 36 119) ≠ 0) → ((v k 36 120) = 1) → ((v k 18 60) ≠ 0) → False := by
    intro a0 a1 a2
    have s2783 : (v k 36 118) = 0 := Classical.byContradiction (fun hw => l2783 k hw a0)
    have s1185 : (v k 12 40) = 0 := Classical.byContradiction (fun hw => l1185 k a1 a0 a2 hw)
    have s2784 : (v k 12 39) = 0 := Classical.byContradiction (fun hw => l2784 k hw s2783)
    exact l1093 k s1185 s2784

private theorem l2794 (k : Nat) : ((v k 216 723) ≠ 0) → ((v k 216 724) ≠ 0) → ((v k 216 724) ≠ 2) → False := by
    intro a0 a1 a2
    have s2791 : (v k 108 362) ≠ 0 := (fun hw => l2791 k hw)
    have s1685 : (v k 216 724) ≠ 1 := (fun hw => l1685 k hw a0 s2791)
    have s1692 : (v k 216 724) ≠ 3 := (fun hw => l1692 k hw a0 s2791)
    exact l498 k a1 s1685 a2 s1692

private theorem l2795 (k : Nat) : ((v k 72 240) = 0) → ((v k 18 60) ≠ 0) → False := by
    intro a0 a1
    have s1405 : (v k 72 239) ≠ 0 := (fun hw => l1405 k a0 hw)
    have s2786 : (v k 72 238) = 0 := Classical.byContradiction (fun hw => l2786 k hw s1405)
    have s1382 : (v k 36 119) ≠ 0 := (fun hw => l1382 k s2786 hw)
    have s2793 : (v k 36 120) ≠ 1 := (fun hw => l2793 k s1382 hw a1)
    have s1406 : (v k 36 120) ≠ 0 := (fun hw => l1406 k a0 hw)
    exact l2785 k s1382 s2793 a1 s1406

private theorem l2796 (k : Nat) (h : Excluded k) : ((v k 216 725) ≠ 0) → ((v k 72 242) ≠ 0) → ((v k 108 363) ≠ 0) → False := by
    intro a0 a1 a2
    have s2791 : (v k 108 362) ≠ 0 := (fun hw => l2791 k hw)
    have s1715 : (v k 216 726) ≠ 2 := (fun hw => l1715 k hw a0 a2 a1)
    have s2755 : (v k 36 121) ≠ 0 := (fun hw => l2755 k h a0 s1715 hw)
    have s1528 : (v k 108 363) ≠ 3 := (fun hw => l1528 k hw s2791 s2755)
    have s1521 : (v k 108 363) ≠ 1 := (fun hw => l1521 k hw s2791 s2755)
    have s1524 : (v k 108 363) ≠ 2 := (fun hw => l1524 k hw s2791 s2755)
    exact l351 k a2 s1521 s1524 s1528

private theorem l2797 (k : Nat) (h : Excluded k) : ((v k 108 366) = 0) → False := by
    intro a0
    have s1555 : (v k 108 365) ≠ 0 := (fun hw => l1555 k a0 hw)
    have s2726 : (v k 108 364) = 0 := Classical.byContradiction (fun hw => l2726 k hw s1555)
    have s1531 : (v k 108 363) ≠ 0 := (fun hw => l1531 k s2726 hw)
    have s2770 : (v k 18 61) ≠ 1 := (fun hw => l2770 k hw a0)
    have s2787 : (v k 18 60) ≠ 0 := (fun hw => l2787 k hw s2770)
    have s2792 : (v k 216 724) ≠ 2 := (fun hw => l2792 k hw s2787)
    have s2795 : (v k 72 240) ≠ 0 := (fun hw => l2795 k hw s2787)
    have s2738 : (v k 72 241) = 0 := Classical.byContradiction (fun hw => l2738 k s2795 hw)
    have s1433 : (v k 72 242) ≠ 0 := (fun hw => l1433 k hw s2738)
    have s1668 : (v k 216 723) ≠ 0 := (fun hw => l1668 k hw s2738)
    have s2794 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l2794 k s1668 hw s2792)
    have s1695 : (v k 216 725) ≠ 0 := (fun hw => l1695 k hw s2794)
    exact l2796 k h s1695 s1433 s1531

private theorem l2798 (k : Nat) (h : Excluded k) : ((v k 432 1466) = 0) → False := by
    intro a0
    have s2762 : (v k 216 733) = 0 := Classical.byContradiction (fun hw => l2762 k h hw)
    exact l2166 k a0 s2762

private theorem l2800 (k : Nat) (h : Excluded k) : ((v k 108 367) = 1) → False := by
    intro a0
    have s2797 : (v k 108 366) ≠ 0 := (fun hw => l2797 k h hw)
    exact l1575 k a0 s2797

private theorem l2801 (k : Nat) (h : Excluded k) : ((v k 432 1464) = 0) → False := by
    intro a0
    have s2797 : (v k 108 366) ≠ 0 := (fun hw => l2797 k h hw)
    exact l2725 k a0 s2797

private theorem l2806 (k : Nat) (h : Excluded k) : ((v k 1296 4401) ≠ 0) → False := by
    intro a0
    have s2800 : (v k 108 367) ≠ 1 := (fun hw => l2800 k h hw)
    have s2758 : (v k 216 732) ≠ 0 := (fun hw => l2758 k h hw)
    exact l2757 k h s2758 s2800 a0

private theorem l2807 (k : Nat) (h : Excluded k) : ((v k 216 734) = 2) → False := by
    intro a0
    have s2800 : (v k 108 367) ≠ 1 := (fun hw => l2800 k h hw)
    have s2759 : (v k 216 733) ≠ 1 := (fun hw => l2759 k h hw)
    exact l1821 k a0 s2759 s2800

private theorem l2808 (k : Nat) (h : Excluded k) : ((v k 432 1465) = 1) → False := by
    intro a0
    have s2801 : (v k 432 1464) ≠ 0 := (fun hw => l2801 k h hw)
    exact l2157 k a0 s2801

private theorem l2817 (k : Nat) (h : Excluded k) : ((v k 432 1467) = 0) → False := by
    intro a0
    have s2806 : (v k 1296 4401) = 0 := Classical.byContradiction (fun hw => l2806 k h hw)
    exact l2610 k s2806 a0

private theorem l2819 (k : Nat) (h : Excluded k) : ((v k 216 734) ≠ 1) → False := by
    intro a0
    have s2807 : (v k 216 734) ≠ 2 := (fun hw => l2807 k h hw)
    exact l2692 k s2807 a0

private theorem l2820 (k : Nat) (h : Excluded k) : ((v k 432 1466) = 2) → False := by
    intro a0
    have s2808 : (v k 432 1465) ≠ 1 := (fun hw => l2808 k h hw)
    have s2759 : (v k 216 733) ≠ 1 := (fun hw => l2759 k h hw)
    exact l2173 k a0 s2808 s2759

private theorem l2821 (k : Nat) (h : Excluded k) : ((v k 432 1466) = 3) → False := by
    intro a0
    have s2808 : (v k 432 1465) ≠ 1 := (fun hw => l2808 k h hw)
    have s2759 : (v k 216 733) ≠ 1 := (fun hw => l2759 k h hw)
    exact l2177 k a0 s2808 s2759

private theorem l2832 (k : Nat) (h : Excluded k) : ((v k 216 731) ≠ 0) → False := by
    intro a0
    have s2819 : (v k 216 734) = 1 := Classical.byContradiction (fun hw => l2819 k h hw)
    exact l2730 k a0 s2819

private theorem l2833 (k : Nat) (h : Excluded k) : ((v k 432 1466) ≠ 1) → False := by
    intro a0
    have s2821 : (v k 432 1466) ≠ 3 := (fun hw => l2821 k h hw)
    have s2820 : (v k 432 1466) ≠ 2 := (fun hw => l2820 k h hw)
    have s2798 : (v k 432 1466) ≠ 0 := (fun hw => l2798 k h hw)
    exact l799 k s2798 a0 s2820 s2821

private theorem l2839 (k : Nat) (h : Excluded k) : ((v k 216 730) = 0) → False := by
    intro a0
    have s2832 : (v k 216 731) = 0 := Classical.byContradiction (fun hw => l2832 k h hw)
    exact l1775 k s2832 a0

private theorem l2841 (k : Nat) (h : Excluded k) : ((v k 432 1467) = 1) → False := by
    intro a0
    have s2833 : (v k 432 1466) = 1 := Classical.byContradiction (fun hw => l2833 k h hw)
    exact l2181 k a0 s2833

private theorem l2865 (k : Nat) : ((v k 36 121) ≠ 0) → ((v k 108 363) ≠ 0) → False := by
    intro a0 a1
    have s2791 : (v k 108 362) ≠ 0 := (fun hw => l2791 k hw)
    have s1528 : (v k 108 363) ≠ 3 := (fun hw => l1528 k hw s2791 a0)
    have s1521 : (v k 108 363) ≠ 1 := (fun hw => l1521 k hw s2791 a0)
    have s1524 : (v k 108 363) ≠ 2 := (fun hw => l1524 k hw s2791 a0)
    exact l351 k a1 s1521 s1524 s1528

private theorem l2867 (k : Nat) (h : Excluded k) : ((v k 432 1467) = 3) → False := by
    intro a0
    have s2798 : (v k 432 1466) ≠ 0 := (fun hw => l2798 k h hw)
    have s2820 : (v k 432 1466) ≠ 2 := (fun hw => l2820 k h hw)
    have s2190 : (v k 144 489) = 0 := Classical.byContradiction (fun hw => l2190 k a0 s2798 hw)
    have s2192 : (v k 144 489) = 2 := Classical.byContradiction (fun hw => l2192 k a0 s2820 hw)
    exact l430 k s2190 s2192

private theorem l2868 (k : Nat) (h : Excluded k) : ((v k 432 1467) ≠ 2) → False := by
    intro a0
    have s2867 : (v k 432 1467) ≠ 3 := (fun hw => l2867 k h hw)
    have s2817 : (v k 432 1467) ≠ 0 := (fun hw => l2817 k h hw)
    have s2841 : (v k 432 1467) ≠ 1 := (fun hw => l2841 k h hw)
    exact l806 k s2817 s2841 a0 s2867

private theorem l2870 (k : Nat) (h : Excluded k) : ((v k 144 489) ≠ 0) → False := by
    intro a0
    have s2868 : (v k 432 1467) = 2 := Classical.byContradiction (fun hw => l2868 k h hw)
    have s2798 : (v k 432 1466) ≠ 0 := (fun hw => l2798 k h hw)
    exact l2186 k s2868 s2798 a0

private theorem l2874 (k : Nat) (h : Excluded k) : ((v k 48 163) = 0) → False := by
    intro a0
    have s2870 : (v k 144 489) = 0 := Classical.byContradiction (fun hw => l2870 k h hw)
    exact l1626 k s2870 a0

private theorem l2875 (k : Nat) (h : Excluded k) : ((v k 216 729) = 2) → ((v k 216 730) ≠ 1) → ((v k 108 365) ≠ 0) → False := by
    intro a0 a1 a2
    have s2839 : (v k 216 730) ≠ 0 := (fun hw => l2839 k h hw)
    have s535 : (v k 216 729) ≠ 0 := (fun hw => l535 k hw a0)
    have s1766 : (v k 216 730) ≠ 2 := (fun hw => l1766 k hw a0)
    have s1772 : (v k 216 730) ≠ 3 := (fun hw => l1772 k hw s535 a2)
    exact l540 k s2839 a1 s1766 s1772

private theorem l2878 (k : Nat) (h : Excluded k) : ((v k 48 162) ≠ 0) → False := by
    intro a0
    have s2874 : (v k 48 163) ≠ 0 := (fun hw => l2874 k h hw)
    have s1237 : (v k 48 163) ≠ 1 := (fun hw => l1237 k hw a0)
    have s1239 : (v k 48 163) ≠ 2 := (fun hw => l1239 k hw a0)
    have s1242 : (v k 48 163) ≠ 3 := (fun hw => l1242 k hw a0)
    exact l183 k s2874 s1237 s1239 s1242

private theorem l2882 (k : Nat) (h : Excluded k) : ((v k 48 161) = 0) → False := by
    intro a0
    have s2878 : (v k 48 162) = 0 := Classical.byContradiction (fun hw => l2878 k h hw)
    exact l1217 k s2878 a0

private theorem l2883 (k : Nat) (h : Excluded k) : ((v k 24 81) = 0) → False := by
    intro a0
    have s2878 : (v k 48 162) = 0 := Classical.byContradiction (fun hw => l2878 k h hw)
    exact l1218 k s2878 a0

private theorem l2889 (k : Nat) : ((v k 18 60) ≠ 0) → ((v k 216 724) ≠ 0) → False := by
    intro a0 a1
    have s2792 : (v k 216 724) ≠ 2 := (fun hw => l2792 k hw a0)
    have s2795 : (v k 72 240) ≠ 0 := (fun hw => l2795 k hw a0)
    have s2794 : (v k 216 723) = 0 := Classical.byContradiction (fun hw => l2794 k hw a1 s2792)
    have s2738 : (v k 72 241) = 0 := Classical.byContradiction (fun hw => l2738 k s2795 hw)
    exact l1668 k s2794 s2738

private theorem l2890 (k : Nat) (h : Excluded k) : ((v k 72 242) ≠ 0) → ((v k 108 363) ≠ 0) → False := by
    intro a0 a1
    have s2883 : (v k 24 81) ≠ 0 := (fun hw => l2883 k h hw)
    have s2796 : (v k 216 725) = 0 := Classical.byContradiction (fun hw => l2796 k h hw a0 a1)
    have s1695 : (v k 216 724) ≠ 0 := (fun hw => l1695 k s2796 hw)
    have s1705 : (v k 216 726) ≠ 0 := (fun hw => l1705 k hw s2796)
    have s1725 : (v k 216 727) ≠ 1 := (fun hw => l1725 k hw s1705)
    have s1727 : (v k 216 727) ≠ 2 := (fun hw => l1727 k hw s1705)
    have s1730 : (v k 216 727) ≠ 3 := (fun hw => l1730 k hw s1705)
    have s519 : (v k 216 727) = 0 := Classical.byContradiction (fun hw => l519 k hw s1725 s1727 s1730)
    have s1733 : (v k 216 728) ≠ 0 := (fun hw => l1733 k hw s519)
    have s1451 : (v k 72 243) ≠ 1 := (fun hw => l1451 k hw a0 s2883)
    have s1454 : (v k 72 243) ≠ 2 := (fun hw => l1454 k hw a0 s2883)
    have s1458 : (v k 72 243) ≠ 3 := (fun hw => l1458 k hw a0 s2883)
    have s309 : (v k 72 243) = 0 := Classical.byContradiction (fun hw => l309 k hw s1451 s1454 s1458)
    have s1748 : (v k 216 729) ≠ 0 := (fun hw => l1748 k hw s309)
    have s2889 : (v k 18 60) = 0 := Classical.byContradiction (fun hw => l2889 k hw s1695)
    have s1327 : (v k 54 180) ≠ 0 := (fun hw => l1327 k hw s2889)
    have s2790 : (v k 54 181) = 0 := Classical.byContradiction (fun hw => l2790 k s1327 hw)
    have s1353 : (v k 54 182) ≠ 0 := (fun hw => l1353 k hw s2790)
    have s1535 : (v k 108 364) ≠ 1 := (fun hw => l1535 k hw a1 s1353)
    have s1538 : (v k 108 364) ≠ 2 := (fun hw => l1538 k hw a1 s1353)
    have s1542 : (v k 108 364) ≠ 3 := (fun hw => l1542 k hw a1 s1353)
    have s1741 : (v k 216 728) ≠ 2 := (fun hw => l1741 k hw s1725 s1535)
    have s1745 : (v k 216 728) ≠ 3 := (fun hw => l1745 k hw s1725 s1535)
    have s358 : (v k 108 364) = 0 := Classical.byContradiction (fun hw => l358 k hw s1535 s1538 s1542)
    have s526 : (v k 216 728) = 1 := Classical.byContradiction (fun hw => l526 k s1733 hw s1741 s1745)
    have s1760 : (v k 216 729) ≠ 3 := (fun hw => l1760 k hw s1741 s1454)
    have s1545 : (v k 108 365) ≠ 0 := (fun hw => l1545 k hw s358)
    have s1749 : (v k 216 729) ≠ 1 := (fun hw => l1749 k hw s526)
    have s533 : (v k 216 729) = 2 := Classical.byContradiction (fun hw => l533 k s1748 s1749 hw s1760)
    have s1765 : (v k 216 730) ≠ 1 := (fun hw => l1765 k hw s1748 s1545)
    exact l2875 k h s533 s1765 s1545

private theorem l2891 (k : Nat) (h : Excluded k) : ((v k 108 363) ≠ 0) → False := by
    intro a0
    have s2865 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l2865 k hw a0)
    have s1434 : (v k 72 242) ≠ 0 := (fun hw => l1434 k hw s2865)
    exact l2890 k h s1434 a0

private theorem l2895 (k : Nat) (h : Excluded k) : ((v k 36 121) = 0) → False := by
    intro a0
    have s2891 : (v k 108 363) = 0 := Classical.byContradiction (fun hw => l2891 k h hw)
    exact l1518 k s2891 a0

private theorem l2898 (k : Nat) (h : Excluded k) : ((v k 36 121) ≠ 1) → False := by
    intro a0
    have s2895 : (v k 36 121) ≠ 0 := (fun hw => l2895 k h hw)
    exact l2744 k a0 s2895

private theorem l2909 (k : Nat) (h : Excluded k) : ((v k 36 120) ≠ 0) → False := by
    intro a0
    have s2898 : (v k 36 121) = 1 := Classical.byContradiction (fun hw => l2898 k h hw)
    exact l1199 k s2898 a0

private theorem l2915 (k : Nat) (h : Excluded k) : ((v k 36 119) = 0) → False := by
    intro a0
    have s2909 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l2909 k h hw)
    exact l1179 k s2909 a0

private theorem l2916 (k : Nat) (h : Excluded k) : ((v k 18 60) = 0) → False := by
    intro a0
    have s2909 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l2909 k h hw)
    exact l1180 k s2909 a0

private theorem l2918 (k : Nat) (h : Excluded k) : ((v k 72 240) = 0) → False := by
    intro a0
    have s2909 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l2909 k h hw)
    exact l1406 k a0 s2909

private theorem l2919 (k : Nat) (h : Excluded k) : ((v k 108 360) = 0) → False := by
    intro a0
    have s2909 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l2909 k h hw)
    exact l1477 k a0 s2909

private theorem l2920 (k : Nat) (h : Excluded k) : ((v k 216 724) = 2) → False := by
    intro a0
    have s2909 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l2909 k h hw)
    exact l2788 k s2909 a0

private theorem l2924 (k : Nat) (h : Excluded k) : ((v k 36 118) ≠ 0) → False := by
    intro a0
    have s2915 : (v k 36 119) ≠ 0 := (fun hw => l2915 k h hw)
    exact l2783 k a0 s2915

private theorem l2929 (k : Nat) (h : Excluded k) : ((v k 216 724) ≠ 0) → False := by
    intro a0
    have s2916 : (v k 18 60) ≠ 0 := (fun hw => l2916 k h hw)
    exact l2889 k s2916 a0

private theorem l2930 (k : Nat) (h : Excluded k) : ((v k 72 241) = 1) → False := by
    intro a0
    have s2918 : (v k 72 240) ≠ 0 := (fun hw => l2918 k h hw)
    exact l1425 k a0 s2918

private theorem l2931 (k : Nat) (h : Excluded k) : ((v k 72 241) = 2) → False := by
    intro a0
    have s2918 : (v k 72 240) ≠ 0 := (fun hw => l2918 k h hw)
    exact l1427 k a0 s2918

private theorem l2933 (k : Nat) (h : Excluded k) : ((v k 72 241) ≠ 0) → False := by
    intro a0
    have s2918 : (v k 72 240) ≠ 0 := (fun hw => l2918 k h hw)
    exact l2738 k s2918 a0

private theorem l2934 (k : Nat) (h : Excluded k) : ((v k 108 361) = 1) → False := by
    intro a0
    have s2919 : (v k 108 360) ≠ 0 := (fun hw => l2919 k h hw)
    exact l1495 k a0 s2919

private theorem l2935 (k : Nat) (h : Excluded k) : ((v k 108 361) = 3) → False := by
    intro a0
    have s2919 : (v k 108 360) ≠ 0 := (fun hw => l2919 k h hw)
    exact l1500 k a0 s2919

private theorem l2941 (k : Nat) (h : Excluded k) : ((v k 18 59) = 0) → False := by
    intro a0
    have s2924 : (v k 36 118) = 0 := Classical.byContradiction (fun hw => l2924 k h hw)
    exact l1156 k s2924 a0

private theorem l2944 (k : Nat) (h : Excluded k) : ((v k 216 724) = 1) → False := by
    intro a0
    have s2929 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l2929 k h hw)
    exact l499 k s2929 a0

private theorem l2946 (k : Nat) (h : Excluded k) : ((v k 216 723) = 0) → False := by
    intro a0
    have s2929 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l2929 k h hw)
    exact l1681 k s2929 a0

private theorem l2948 (k : Nat) (h : Excluded k) : ((v k 432 1448) = 0) → False := by
    intro a0
    have s2929 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l2929 k h hw)
    exact l2058 k a0 s2929

private theorem l2949 (k : Nat) (h : Excluded k) : ((v k 648 2172) = 0) → False := by
    intro a0
    have s2929 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l2929 k h hw)
    exact l2261 k a0 s2929

private theorem l2952 (k : Nat) (h : Excluded k) : ((v k 144 482) = 0) → False := by
    intro a0
    have s2933 : (v k 72 241) = 0 := Classical.byContradiction (fun hw => l2933 k h hw)
    exact l1612 k a0 s2933

private theorem l2953 (k : Nat) (h : Excluded k) : ((v k 216 722) = 3) → False := by
    intro a0
    have s2934 : (v k 108 361) ≠ 1 := (fun hw => l2934 k h hw)
    have s2789 : (v k 108 361) ≠ 2 := (fun hw => l2789 k hw)
    exact l2776 k a0 s2789 s2934

private theorem l2954 (k : Nat) (h : Excluded k) : ((v k 108 361) ≠ 0) → False := by
    intro a0
    have s2934 : (v k 108 361) ≠ 1 := (fun hw => l2934 k h hw)
    have s2789 : (v k 108 361) ≠ 2 := (fun hw => l2789 k hw)
    have s2935 : (v k 108 361) ≠ 3 := (fun hw => l2935 k h hw)
    exact l337 k a0 s2934 s2789 s2935

private theorem l2957 (k : Nat) (h : Excluded k) : ((v k 18 59) ≠ 1) → False := by
    intro a0
    have s2941 : (v k 18 59) ≠ 0 := (fun hw => l2941 k h hw)
    have s2780 : (v k 18 59) ≠ 2 := (fun hw => l2780 k hw)
    have s2782 : (v k 18 59) ≠ 3 := (fun hw => l2782 k hw)
    exact l36 k s2941 a0 s2780 s2782

private theorem l2967 (k : Nat) (h : Excluded k) : ((v k 216 722) = 0) → False := by
    intro a0
    have s2954 : (v k 108 361) = 0 := Classical.byContradiction (fun hw => l2954 k h hw)
    exact l1654 k a0 s2954

private theorem l2970 (k : Nat) (h : Excluded k) : ((v k 18 58) ≠ 0) → False := by
    intro a0
    have s2957 : (v k 18 59) = 1 := Classical.byContradiction (fun hw => l2957 k h hw)
    exact l1109 k s2957 a0

private theorem l2971 (k : Nat) (h : Excluded k) : ((v k 54 177) = 1) → False := by
    intro a0
    have s2957 : (v k 18 59) = 1 := Classical.byContradiction (fun hw => l2957 k h hw)
    exact l1290 k a0 s2957

private theorem l2979 (k : Nat) (h : Excluded k) : ((v k 54 174) = 0) → False := by
    intro a0
    have s2970 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l2970 k h hw)
    exact l1247 k a0 s2970

private theorem l2984 (k : Nat) (h : Excluded k) : ((v k 54 175) = 1) → False := by
    intro a0
    have s2979 : (v k 54 174) ≠ 0 := (fun hw => l2979 k h hw)
    exact l1265 k a0 s2979

private theorem l2985 (k : Nat) (h : Excluded k) : ((v k 54 175) = 2) → False := by
    intro a0
    have s2979 : (v k 54 174) ≠ 0 := (fun hw => l2979 k h hw)
    exact l1267 k a0 s2979

private theorem l2986 (k : Nat) (h : Excluded k) : ((v k 54 175) = 3) → False := by
    intro a0
    have s2979 : (v k 54 174) ≠ 0 := (fun hw => l2979 k h hw)
    exact l1270 k a0 s2979

private theorem l2989 (k : Nat) (h : Excluded k) : ((v k 54 175) ≠ 0) → False := by
    intro a0
    have s2985 : (v k 54 175) ≠ 2 := (fun hw => l2985 k h hw)
    have s2984 : (v k 54 175) ≠ 1 := (fun hw => l2984 k h hw)
    have s2986 : (v k 54 175) ≠ 3 := (fun hw => l2986 k h hw)
    exact l204 k a0 s2984 s2985 s2986

private theorem l2990 (k : Nat) (h : Excluded k) : ((v k 54 176) = 0) → False := by
    intro a0
    have s2989 : (v k 54 175) = 0 := Classical.byContradiction (fun hw => l2989 k h hw)
    exact l1273 k a0 s2989

private theorem l2991 (k : Nat) (h : Excluded k) : ((v k 54 177) = 2) → False := by
    intro a0
    have s2990 : (v k 54 176) ≠ 0 := (fun hw => l2990 k h hw)
    have s2941 : (v k 18 59) ≠ 0 := (fun hw => l2941 k h hw)
    exact l1294 k a0 s2990 s2941

private theorem l2992 (k : Nat) (h : Excluded k) : ((v k 54 177) ≠ 0) → False := by
    intro a0
    have s2991 : (v k 54 177) ≠ 2 := (fun hw => l2991 k h hw)
    have s2971 : (v k 54 177) ≠ 1 := (fun hw => l2971 k h hw)
    have s2781 : (v k 54 177) ≠ 3 := (fun hw => l2781 k hw)
    exact l218 k a0 s2971 s2991 s2781

private theorem l2993 (k : Nat) (h : Excluded k) : ((v k 54 178) = 0) → False := by
    intro a0
    have s2992 : (v k 54 177) = 0 := Classical.byContradiction (fun hw => l2992 k h hw)
    exact l1301 k a0 s2992

private theorem l2994 (k : Nat) (h : Excluded k) : ((v k 54 179) = 1) → False := by
    intro a0
    have s2993 : (v k 54 178) ≠ 0 := (fun hw => l2993 k h hw)
    exact l1317 k a0 s2993

private theorem l2995 (k : Nat) (h : Excluded k) : ((v k 54 179) = 3) → False := by
    intro a0
    have s2993 : (v k 54 178) ≠ 0 := (fun hw => l2993 k h hw)
    exact l1322 k a0 s2993

private theorem l2996 (k : Nat) (h : Excluded k) : ((v k 54 179) ≠ 0) → False := by
    intro a0
    have s2995 : (v k 54 179) ≠ 3 := (fun hw => l2995 k h hw)
    have s2778 : (v k 54 179) ≠ 2 := (fun hw => l2778 k hw)
    have s2994 : (v k 54 179) ≠ 1 := (fun hw => l2994 k h hw)
    exact l232 k a0 s2994 s2778 s2995

private theorem l2997 (k : Nat) (h : Excluded k) : ((v k 54 180) = 0) → False := by
    intro a0
    have s2996 : (v k 54 179) = 0 := Classical.byContradiction (fun hw => l2996 k h hw)
    exact l1325 k a0 s2996

private theorem l2998 (k : Nat) (h : Excluded k) : ((v k 54 181) = 1) → False := by
    intro a0
    have s2997 : (v k 54 180) ≠ 0 := (fun hw => l2997 k h hw)
    exact l1345 k a0 s2997

private theorem l3003 (k : Nat) (h : Excluded k) : ((v k 108 362) = 2) → False := by
    intro a0
    have s2998 : (v k 54 181) ≠ 1 := (fun hw => l2998 k h hw)
    have s2934 : (v k 108 361) ≠ 1 := (fun hw => l2934 k h hw)
    exact l1511 k a0 s2934 s2998

private theorem l3004 (k : Nat) (h : Excluded k) : ((v k 108 362) = 3) → False := by
    intro a0
    have s2998 : (v k 54 181) ≠ 1 := (fun hw => l2998 k h hw)
    have s2934 : (v k 108 361) ≠ 1 := (fun hw => l2934 k h hw)
    exact l1515 k a0 s2934 s2998

private theorem l3006 (k : Nat) (h : Excluded k) : ((v k 108 362) ≠ 1) → False := by
    intro a0
    have s3003 : (v k 108 362) ≠ 2 := (fun hw => l3003 k h hw)
    have s3004 : (v k 108 362) ≠ 3 := (fun hw => l3004 k h hw)
    have s2791 : (v k 108 362) ≠ 0 := (fun hw => l2791 k hw)
    exact l344 k s2791 a0 s3003 s3004

private theorem l3007 (k : Nat) (h : Excluded k) : ((v k 324 1086) = 1) → False := by
    intro a0
    have s3006 : (v k 108 362) = 1 := Classical.byContradiction (fun hw => l3006 k h hw)
    exact l1842 k a0 s3006

private theorem l3008 (k : Nat) (h : Excluded k) : ((v k 648 2170) ≠ 0) → ((v k 1296 4344) ≠ 2) → False := by
    intro a0 a1
    have s2944 : (v k 216 724) ≠ 1 := (fun hw => l2944 k h hw)
    have s3007 : (v k 324 1086) ≠ 1 := (fun hw => l3007 k h hw)
    have s2949 : (v k 648 2172) ≠ 0 := (fun hw => l2949 k h hw)
    have s2714 : (v k 1296 4343) ≠ 3 := (fun hw => l2714 k hw)
    have s2665 : (v k 1296 4344) ≠ 3 := (fun hw => l2665 k h hw)
    have s2251 : (v k 648 2171) ≠ 1 := (fun hw => l2251 k hw a0)
    have s2253 : (v k 648 2171) ≠ 2 := (fun hw => l2253 k hw a0)
    have s2256 : (v k 648 2171) ≠ 3 := (fun hw => l2256 k hw a0)
    have s848 : (v k 648 2171) = 0 := Classical.byContradiction (fun hw => l848 k hw s2251 s2253 s2256)
    have s2270 : (v k 648 2172) ≠ 2 := (fun hw => l2270 k hw s2251 s3007 s2944)
    have s2275 : (v k 648 2172) ≠ 3 := (fun hw => l2275 k hw s2251 s3007 s2944)
    have s2432 : (v k 1296 4342) ≠ 0 := (fun hw => l2432 k hw s848)
    have s855 : (v k 648 2172) = 1 := Classical.byContradiction (fun hw => l855 k s2949 hw s2270 s2275)
    have s2447 : (v k 1296 4343) ≠ 1 := (fun hw => l2447 k hw s2432)
    have s2449 : (v k 1296 4343) ≠ 2 := (fun hw => l2449 k hw s2432)
    have s2459 : (v k 1296 4344) ≠ 1 := (fun hw => l2459 k hw s855)
    have s967 : (v k 1296 4343) = 0 := Classical.byContradiction (fun hw => l967 k hw s2447 s2449 s2714)
    have s974 : (v k 1296 4344) = 0 := Classical.byContradiction (fun hw => l974 k hw s2459 a1 s2665)
    exact l2455 k s974 s967

private theorem l3009 (k : Nat) (h : Excluded k) : ((v k 648 2170) = 0) → ((v k 648 2169) ≠ 2) → False := by
    intro a0 a1
    have s2719 : (v k 648 2169) ≠ 3 := (fun hw => l2719 k hw)
    have s2946 : (v k 216 723) ≠ 0 := (fun hw => l2946 k h hw)
    have s2235 : (v k 648 2169) ≠ 0 := (fun hw => l2235 k a0 hw)
    have s2236 : (v k 324 1085) ≠ 0 := (fun hw => l2236 k a0 hw)
    have s834 : (v k 648 2169) = 1 := Classical.byContradiction (fun hw => l834 k s2235 hw a1 s2719)
    have s2225 : (v k 648 2168) = 0 := Classical.byContradiction (fun hw => l2225 k s834 hw s2946)
    have s2208 : (v k 324 1084) ≠ 0 := (fun hw => l2208 k s2225 hw)
    have s1829 : (v k 324 1085) ≠ 1 := (fun hw => l1829 k hw s2208)
    have s1831 : (v k 324 1085) ≠ 2 := (fun hw => l1831 k hw s2208)
    have s1834 : (v k 324 1085) ≠ 3 := (fun hw => l1834 k hw s2208)
    exact l582 k s2236 s1829 s1831 s1834

private theorem l3010 (k : Nat) : ((v k 144 481) = 3) → False := by
    intro a0
    have s1608 : (v k 144 480) = 0 := Classical.byContradiction (fun hw => l1608 k a0 hw)
    have s1610 : (v k 144 480) = 2 := Classical.byContradiction (fun hw => l1610 k a0 hw)
    exact l395 k s1608 s1610

private theorem l3011 (k : Nat) (h : Excluded k) : ((v k 144 481) ≠ 1) → ((v k 144 481) ≠ 2) → ((v k 432 1444) ≠ 3) → ((v k 216 722) ≠ 2) → False := by
    intro a0 a1 a2 a3
    have s2953 : (v k 216 722) ≠ 3 := (fun hw => l2953 k h hw)
    have s2931 : (v k 72 241) ≠ 2 := (fun hw => l2931 k h hw)
    have s2930 : (v k 72 241) ≠ 1 := (fun hw => l2930 k h hw)
    have s3010 : (v k 144 481) ≠ 3 := (fun hw => l3010 k hw)
    have s2967 : (v k 216 722) ≠ 0 := (fun hw => l2967 k h hw)
    have s2920 : (v k 216 724) ≠ 2 := (fun hw => l2920 k h hw)
    have s2948 : (v k 432 1448) ≠ 0 := (fun hw => l2948 k h hw)
    have s2952 : (v k 144 482) ≠ 0 := (fun hw => l2952 k h hw)
    have s2946 : (v k 216 723) ≠ 0 := (fun hw => l2946 k h hw)
    have s1624 : (v k 144 482) ≠ 3 := (fun hw => l1624 k hw a1 s2931)
    have s1680 : (v k 216 723) ≠ 3 := (fun hw => l1680 k hw a3 s2931)
    have s484 : (v k 216 722) = 1 := Classical.byContradiction (fun hw => l484 k s2967 hw a3 s2953)
    have s1669 : (v k 216 723) ≠ 1 := (fun hw => l1669 k hw s484)
    have s491 : (v k 216 723) = 2 := Classical.byContradiction (fun hw => l491 k s2946 s1669 hw s1680)
    have s2227 : (v k 648 2169) ≠ 2 := (fun hw => l2227 k hw s491)
    have s3009 : (v k 648 2170) ≠ 0 := (fun hw => l3009 k h hw s2227)
    have s3008 : (v k 1296 4344) = 2 := Classical.byContradiction (fun hw => l3008 k h s3009 hw)
    have s2464 : (v k 432 1448) ≠ 2 := (fun hw => l2464 k s3008 hw)
    have s2037 : (v k 432 1446) ≠ 2 := (fun hw => l2037 k hw s491)
    have s2056 : (v k 432 1447) ≠ 3 := (fun hw => l2056 k hw s2037)
    have s2008 : (v k 432 1444) ≠ 1 := (fun hw => l2008 k hw s484)
    have s1619 : (v k 144 482) ≠ 2 := (fun hw => l1619 k hw a0 s2930)
    have s400 : (v k 144 481) = 0 := Classical.byContradiction (fun hw => l400 k hw a0 a1 s3010)
    have s407 : (v k 144 482) = 1 := Classical.byContradiction (fun hw => l407 k s2952 hw s1619 s1624)
    have s1992 : (v k 432 1443) ≠ 0 := (fun hw => l1992 k hw s400)
    have s2034 : (v k 432 1446) ≠ 1 := (fun hw => l2034 k hw s407)
    have s2012 : (v k 432 1444) ≠ 2 := (fun hw => l2012 k hw s1992 s2967)
    have s2052 : (v k 432 1447) ≠ 2 := (fun hw => l2052 k hw s2034)
    have s701 : (v k 432 1444) = 0 := Classical.byContradiction (fun hw => l701 k hw s2008 s2012 a2)
    have s2070 : (v k 432 1448) ≠ 3 := (fun hw => l2070 k hw s2052 s2920)
    have s2019 : (v k 432 1445) ≠ 0 := (fun hw => l2019 k hw s701)
    have s729 : (v k 432 1448) = 1 := Classical.byContradiction (fun hw => l729 k s2948 hw s2464 s2070)
    have s2044 : (v k 432 1446) ≠ 3 := (fun hw => l2044 k hw s2019 s2946 s2952)
    have s2059 : (v k 432 1447) ≠ 1 := (fun hw => l2059 k s729 hw)
    have s715 : (v k 432 1446) = 0 := Classical.byContradiction (fun hw => l715 k hw s2034 s2037 s2044)
    have s722 : (v k 432 1447) = 0 := Classical.byContradiction (fun hw => l722 k hw s2059 s2052 s2056)
    exact l2047 k s722 s715

private theorem l3012 (k : Nat) (h : Excluded k) : ((v k 48 160) ≠ 0) → False := by
    intro a0
    have s2882 : (v k 48 161) ≠ 0 := (fun hw => l2882 k h hw)
    have s1209 : (v k 48 161) ≠ 1 := (fun hw => l1209 k hw a0)
    have s1211 : (v k 48 161) ≠ 2 := (fun hw => l1211 k hw a0)
    have s1214 : (v k 48 161) ≠ 3 := (fun hw => l1214 k hw a0)
    exact l169 k s2882 s1209 s1211 s1214

private theorem l3016 (k : Nat) (h : Excluded k) : ((v k 144 480) = 0) → False := by
    intro a0
    have s3012 : (v k 48 160) = 0 := Classical.byContradiction (fun hw => l3012 k h hw)
    exact l1585 k a0 s3012

private theorem l3019 (k : Nat) (h : Excluded k) : ((v k 144 481) = 1) → False := by
    intro a0
    have s3016 : (v k 144 480) ≠ 0 := (fun hw => l3016 k h hw)
    exact l1603 k a0 s3016

private theorem l3020 (k : Nat) (h : Excluded k) : ((v k 144 481) = 2) → False := by
    intro a0
    have s3016 : (v k 144 480) ≠ 0 := (fun hw => l3016 k h hw)
    exact l1605 k a0 s3016

private theorem l3022 (k : Nat) (h : Excluded k) : ((v k 144 482) = 2) → False := by
    intro a0
    have s3019 : (v k 144 481) ≠ 1 := (fun hw => l3019 k h hw)
    have s2930 : (v k 72 241) ≠ 1 := (fun hw => l2930 k h hw)
    exact l1619 k a0 s3019 s2930

private theorem l3023 (k : Nat) (h : Excluded k) : ((v k 144 482) = 3) → False := by
    intro a0
    have s3019 : (v k 144 481) ≠ 1 := (fun hw => l3019 k h hw)
    have s2930 : (v k 72 241) ≠ 1 := (fun hw => l2930 k h hw)
    exact l1623 k a0 s3019 s2930

private theorem l3024 (k : Nat) (h : Excluded k) : ((v k 144 481) ≠ 0) → False := by
    intro a0
    have s3019 : (v k 144 481) ≠ 1 := (fun hw => l3019 k h hw)
    have s3020 : (v k 144 481) ≠ 2 := (fun hw => l3020 k h hw)
    have s3010 : (v k 144 481) ≠ 3 := (fun hw => l3010 k hw)
    exact l400 k a0 s3019 s3020 s3010

private theorem l3025 (k : Nat) (h : Excluded k) : ((v k 144 482) ≠ 1) → False := by
    intro a0
    have s3022 : (v k 144 482) ≠ 2 := (fun hw => l3022 k h hw)
    have s2952 : (v k 144 482) ≠ 0 := (fun hw => l2952 k h hw)
    have s3023 : (v k 144 482) ≠ 3 := (fun hw => l3023 k h hw)
    exact l407 k s2952 a0 s3022 s3023

private theorem l3026 (k : Nat) (h : Excluded k) : ((v k 432 1443) = 0) → False := by
    intro a0
    have s3024 : (v k 144 481) = 0 := Classical.byContradiction (fun hw => l3024 k h hw)
    exact l1992 k a0 s3024

private theorem l3027 (k : Nat) (h : Excluded k) : ((v k 432 1444) = 3) → False := by
    intro a0
    have s3026 : (v k 432 1443) ≠ 0 := (fun hw => l3026 k h hw)
    have s2967 : (v k 216 722) ≠ 0 := (fun hw => l2967 k h hw)
    exact l2016 k a0 s3026 s2967

private theorem l3029 (k : Nat) (h : Excluded k) : ((v k 432 1446) = 1) → False := by
    intro a0
    have s3025 : (v k 144 482) = 1 := Classical.byContradiction (fun hw => l3025 k h hw)
    exact l2034 k a0 s3025

private theorem l3030 (k : Nat) (h : Excluded k) : ((v k 432 1444) = 1) → False := by
    intro a0
    have s3026 : (v k 432 1443) ≠ 0 := (fun hw => l3026 k h hw)
    have s2967 : (v k 216 722) ≠ 0 := (fun hw => l2967 k h hw)
    exact l2009 k a0 s3026 s2967

private theorem l3031 (k : Nat) (h : Excluded k) : ((v k 432 1444) = 2) → False := by
    intro a0
    have s3026 : (v k 432 1443) ≠ 0 := (fun hw => l3026 k h hw)
    have s2967 : (v k 216 722) ≠ 0 := (fun hw => l2967 k h hw)
    exact l2012 k a0 s3026 s2967

private theorem l3032 (k : Nat) (h : Excluded k) : ((v k 216 722) ≠ 2) → False := by
    intro a0
    have s3027 : (v k 432 1444) ≠ 3 := (fun hw => l3027 k h hw)
    have s3019 : (v k 144 481) ≠ 1 := (fun hw => l3019 k h hw)
    have s3020 : (v k 144 481) ≠ 2 := (fun hw => l3020 k h hw)
    exact l3011 k h s3019 s3020 s3027 a0

private theorem l3033 (k : Nat) (h : Excluded k) : ((v k 432 1447) = 2) → False := by
    intro a0
    have s3029 : (v k 432 1446) ≠ 1 := (fun hw => l3029 k h hw)
    exact l2052 k a0 s3029

private theorem l3034 (k : Nat) (h : Excluded k) : ((v k 432 1447) = 3) → False := by
    intro a0
    have s3029 : (v k 432 1446) ≠ 1 := (fun hw => l3029 k h hw)
    exact l2055 k a0 s3029

private theorem l3036 (k : Nat) (h : Excluded k) : ((v k 432 1444) ≠ 0) → False := by
    intro a0
    have s3031 : (v k 432 1444) ≠ 2 := (fun hw => l3031 k h hw)
    have s3030 : (v k 432 1444) ≠ 1 := (fun hw => l3030 k h hw)
    have s3027 : (v k 432 1444) ≠ 3 := (fun hw => l3027 k h hw)
    exact l701 k a0 s3030 s3031 s3027

private theorem l3039 (k : Nat) (h : Excluded k) : ((v k 216 723) = 2) → False := by
    intro a0
    have s3032 : (v k 216 722) = 2 := Classical.byContradiction (fun hw => l3032 k h hw)
    exact l1672 k a0 s3032

private theorem l3040 (k : Nat) (h : Excluded k) : ((v k 432 1448) = 3) → False := by
    intro a0
    have s3033 : (v k 432 1447) ≠ 2 := (fun hw => l3033 k h hw)
    have s2920 : (v k 216 724) ≠ 2 := (fun hw => l2920 k h hw)
    exact l2070 k a0 s3033 s2920

private theorem l3041 (k : Nat) (h : Excluded k) : ((v k 432 1445) = 0) → False := by
    intro a0
    have s3036 : (v k 432 1444) = 0 := Classical.byContradiction (fun hw => l3036 k h hw)
    exact l2019 k a0 s3036

private theorem l3046 (k : Nat) (h : Excluded k) : ((v k 432 1446) = 3) → False := by
    intro a0
    have s3039 : (v k 216 723) ≠ 2 := (fun hw => l3039 k h hw)
    have s3022 : (v k 144 482) ≠ 2 := (fun hw => l3022 k h hw)
    have s2736 : (v k 432 1445) ≠ 2 := (fun hw => l2736 k hw)
    exact l2046 k a0 s2736 s3039 s3022

private theorem l3048 (k : Nat) (h : Excluded k) : ((v k 432 1446) = 2) → False := by
    intro a0
    have s3041 : (v k 432 1445) ≠ 0 := (fun hw => l3041 k h hw)
    have s2946 : (v k 216 723) ≠ 0 := (fun hw => l2946 k h hw)
    have s2952 : (v k 144 482) ≠ 0 := (fun hw => l2952 k h hw)
    exact l2039 k a0 s3041 s2946 s2952

private theorem l3050 (k : Nat) (h : Excluded k) : ((v k 432 1446) ≠ 0) → False := by
    intro a0
    have s3046 : (v k 432 1446) ≠ 3 := (fun hw => l3046 k h hw)
    have s3029 : (v k 432 1446) ≠ 1 := (fun hw => l3029 k h hw)
    have s3048 : (v k 432 1446) ≠ 2 := (fun hw => l3048 k h hw)
    exact l715 k a0 s3029 s3048 s3046

private theorem l3051 (k : Nat) (h : Excluded k) : ((v k 432 1447) = 0) → False := by
    intro a0
    have s3050 : (v k 432 1446) = 0 := Classical.byContradiction (fun hw => l3050 k h hw)
    exact l2047 k a0 s3050

private theorem l3052 (k : Nat) (h : Excluded k) : ((v k 432 1447) ≠ 1) → False := by
    intro a0
    have s3051 : (v k 432 1447) ≠ 0 := (fun hw => l3051 k h hw)
    have s3033 : (v k 432 1447) ≠ 2 := (fun hw => l3033 k h hw)
    have s3034 : (v k 432 1447) ≠ 3 := (fun hw => l3034 k h hw)
    exact l722 k s3051 a0 s3033 s3034

private theorem l3053 (k : Nat) (h : Excluded k) : ((v k 432 1448) = 1) → False := by
    intro a0
    have s3052 : (v k 432 1447) = 1 := Classical.byContradiction (fun hw => l3052 k h hw)
    exact l2059 k a0 s3052

private theorem l3054 (k : Nat) (h : Excluded k) : ((v k 432 1448) ≠ 2) → False := by
    intro a0
    have s3053 : (v k 432 1448) ≠ 1 := (fun hw => l3053 k h hw)
    have s2948 : (v k 432 1448) ≠ 0 := (fun hw => l2948 k h hw)
    have s3040 : (v k 432 1448) ≠ 3 := (fun hw => l3040 k h hw)
    exact l729 k s2948 s3053 a0 s3040

private theorem l3055 (k : Nat) (h : Excluded k) : ((v k 1296 4344) = 2) → False := by
    intro a0
    have s3054 : (v k 432 1448) = 2 := Classical.byContradiction (fun hw => l3054 k h hw)
    exact l2464 k a0 s3054

private theorem l3056 (k : Nat) (h : Excluded k) : ((v k 648 2170) ≠ 0) → False := by
    intro a0
    have s3055 : (v k 1296 4344) ≠ 2 := (fun hw => l3055 k h hw)
    exact l3008 k h a0 s3055

private theorem l3061 (k : Nat) (h : Excluded k) : ((v k 324 1085) = 0) → False := by
    intro a0
    have s3056 : (v k 648 2170) = 0 := Classical.byContradiction (fun hw => l3056 k h hw)
    exact l2236 k s3056 a0

private theorem l3063 (k : Nat) (h : Excluded k) : ((v k 648 2169) ≠ 2) → False := by
    intro a0
    have s3056 : (v k 648 2170) = 0 := Classical.byContradiction (fun hw => l3056 k h hw)
    exact l3009 k h s3056 a0

private theorem l3068 (k : Nat) (h : Excluded k) : ((v k 648 2168) ≠ 0) → False := by
    intro a0
    have s3063 : (v k 648 2169) = 2 := Classical.byContradiction (fun hw => l3063 k h hw)
    have s2946 : (v k 216 723) ≠ 0 := (fun hw => l2946 k h hw)
    exact l2228 k s3063 a0 s2946

private theorem l3074 (k : Nat) (h : Excluded k) : ((v k 324 1084) = 0) → False := by
    intro a0
    have s3068 : (v k 648 2168) = 0 := Classical.byContradiction (fun hw => l3068 k h hw)
    exact l2208 k s3068 a0

private theorem l3076 (k : Nat) (h : Excluded k) : ((v k 324 1085) = 1) → False := by
    intro a0
    have s3074 : (v k 324 1084) ≠ 0 := (fun hw => l3074 k h hw)
    exact l1829 k a0 s3074

private theorem l3077 (k : Nat) (h : Excluded k) : ((v k 324 1085) = 2) → False := by
    intro a0
    have s3074 : (v k 324 1084) ≠ 0 := (fun hw => l3074 k h hw)
    exact l1831 k a0 s3074

private theorem l3078 (k : Nat) (h : Excluded k) : ((v k 324 1085) = 3) → False := by
    intro a0
    have s3074 : (v k 324 1084) ≠ 0 := (fun hw => l3074 k h hw)
    exact l1834 k a0 s3074

private theorem l3079 (k : Nat) (h : Excluded k) : False := by
    have s3077 : (v k 324 1085) ≠ 2 := (fun hw => l3077 k h hw)
    have s3076 : (v k 324 1085) ≠ 1 := (fun hw => l3076 k h hw)
    have s3061 : (v k 324 1085) ≠ 0 := (fun hw => l3061 k h hw)
    have s3078 : (v k 324 1085) ≠ 3 := (fun hw => l3078 k h hw)
    exact l582 k s3061 s3076 s3077 s3078

end W02

/-- A certified window for indices in [4164,4344), modulo translation by 1296. -/

theorem window02 (k n : Nat) (lo : 1296*k+4164 ≤ n) (hi : n < 1296*k+4344) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W02.l3079 k
  exact ⟨avoid 4344 (by omega) (by omega),
    avoid 4362 (by omega) (by omega),
    avoid 4398 (by omega) (by omega),
    avoid 4404 (by omega) (by omega)⟩

end IMark

end NHLocal
