import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow11

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow11.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W11

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 5052 ≠ 3 ∧ v k 1296 5058 ≠ 3 ∧ v k 1296 5100 ≠ 3 ∧ v k 1296 5118 ≠ 3 ∧ v k 1296 5124 ≠ 3 ∧ v k 1296 5148 ≠ 3 ∧ v k 1296 5208 ≠ 3 ∧ v k 1296 5226 ≠ 3

private theorem l16 (k : Nat) : ((v k 18 70) = 0) → ((v k 18 70) = 1) → False := distinct01 (v k 18 70)

private theorem l17 (k : Nat) : ((v k 18 70) = 0) → ((v k 18 70) = 2) → False := distinct02 (v k 18 70)

private theorem l22 (k : Nat) : ((v k 18 71) ≠ 0) → ((v k 18 71) ≠ 1) → ((v k 18 71) ≠ 2) → ((v k 18 71) ≠ 3) → False := allVals (v k 18 71)

private theorem l65 (k : Nat) : ((v k 36 139) = 0) → ((v k 36 139) = 1) → False := distinct01 (v k 36 139)

private theorem l68 (k : Nat) : ((v k 36 139) = 1) → ((v k 36 139) = 2) → False := distinct12 (v k 36 139)

private theorem l71 (k : Nat) : ((v k 36 140) ≠ 0) → ((v k 36 140) ≠ 1) → ((v k 36 140) ≠ 2) → ((v k 36 140) ≠ 3) → False := allVals (v k 36 140)

private theorem l73 (k : Nat) : ((v k 36 140) = 0) → ((v k 36 140) = 2) → False := distinct02 (v k 36 140)

private theorem l75 (k : Nat) : ((v k 36 140) = 1) → ((v k 36 140) = 2) → False := distinct12 (v k 36 140)

private theorem l78 (k : Nat) : ((v k 36 141) ≠ 0) → ((v k 36 141) ≠ 1) → ((v k 36 141) ≠ 2) → ((v k 36 141) ≠ 3) → False := allVals (v k 36 141)

private theorem l86 (k : Nat) : ((v k 36 142) = 0) → ((v k 36 142) = 1) → False := distinct01 (v k 36 142)

private theorem l92 (k : Nat) : ((v k 36 143) ≠ 0) → ((v k 36 143) ≠ 1) → ((v k 36 143) ≠ 2) → ((v k 36 143) ≠ 3) → False := allVals (v k 36 143)

private theorem l106 (k : Nat) : ((v k 36 145) ≠ 0) → ((v k 36 145) ≠ 1) → ((v k 36 145) ≠ 2) → ((v k 36 145) ≠ 3) → False := allVals (v k 36 145)

private theorem l121 (k : Nat) : ((v k 48 187) = 0) → ((v k 48 187) = 1) → False := distinct01 (v k 48 187)

private theorem l122 (k : Nat) : ((v k 48 187) = 0) → ((v k 48 187) = 2) → False := distinct02 (v k 48 187)

private theorem l127 (k : Nat) : ((v k 48 188) ≠ 0) → ((v k 48 188) ≠ 1) → ((v k 48 188) ≠ 2) → ((v k 48 188) ≠ 3) → False := allVals (v k 48 188)

private theorem l183 (k : Nat) : ((v k 54 211) ≠ 0) → ((v k 54 211) ≠ 1) → ((v k 54 211) ≠ 2) → ((v k 54 211) ≠ 3) → False := allVals (v k 54 211)

private theorem l211 (k : Nat) : ((v k 54 217) ≠ 0) → ((v k 54 217) ≠ 1) → ((v k 54 217) ≠ 2) → ((v k 54 217) ≠ 3) → False := allVals (v k 54 217)

private theorem l215 (k : Nat) : ((v k 54 217) = 1) → ((v k 54 217) = 2) → False := distinct12 (v k 54 217)

private theorem l219 (k : Nat) : ((v k 72 279) = 0) → ((v k 72 279) = 1) → False := distinct01 (v k 72 279)

private theorem l220 (k : Nat) : ((v k 72 279) = 0) → ((v k 72 279) = 2) → False := distinct02 (v k 72 279)

private theorem l222 (k : Nat) : ((v k 72 279) = 1) → ((v k 72 279) = 2) → False := distinct12 (v k 72 279)

private theorem l225 (k : Nat) : ((v k 72 280) ≠ 0) → ((v k 72 280) ≠ 1) → ((v k 72 280) ≠ 2) → ((v k 72 280) ≠ 3) → False := allVals (v k 72 280)

private theorem l233 (k : Nat) : ((v k 72 281) = 0) → ((v k 72 281) = 1) → False := distinct01 (v k 72 281)

private theorem l239 (k : Nat) : ((v k 72 282) ≠ 0) → ((v k 72 282) ≠ 1) → ((v k 72 282) ≠ 2) → ((v k 72 282) ≠ 3) → False := allVals (v k 72 282)

private theorem l268 (k : Nat) : ((v k 72 286) = 0) → ((v k 72 286) = 1) → False := distinct01 (v k 72 286)

private theorem l274 (k : Nat) : ((v k 72 287) ≠ 0) → ((v k 72 287) ≠ 1) → ((v k 72 287) ≠ 2) → ((v k 72 287) ≠ 3) → False := allVals (v k 72 287)

private theorem l288 (k : Nat) : ((v k 72 289) ≠ 0) → ((v k 72 289) ≠ 1) → ((v k 72 289) ≠ 2) → ((v k 72 289) ≠ 3) → False := allVals (v k 72 289)

private theorem l295 (k : Nat) : ((v k 72 290) ≠ 0) → ((v k 72 290) ≠ 1) → ((v k 72 290) ≠ 2) → ((v k 72 290) ≠ 3) → False := allVals (v k 72 290)

private theorem l330 (k : Nat) : ((v k 108 415) ≠ 0) → ((v k 108 415) ≠ 1) → ((v k 108 415) ≠ 2) → ((v k 108 415) ≠ 3) → False := allVals (v k 108 415)

private theorem l344 (k : Nat) : ((v k 108 417) ≠ 0) → ((v k 108 417) ≠ 1) → ((v k 108 417) ≠ 2) → ((v k 108 417) ≠ 3) → False := allVals (v k 108 417)

private theorem l358 (k : Nat) : ((v k 108 419) ≠ 0) → ((v k 108 419) ≠ 1) → ((v k 108 419) ≠ 2) → ((v k 108 419) ≠ 3) → False := allVals (v k 108 419)

private theorem l365 (k : Nat) : ((v k 108 420) ≠ 0) → ((v k 108 420) ≠ 1) → ((v k 108 420) ≠ 2) → ((v k 108 420) ≠ 3) → False := allVals (v k 108 420)

private theorem l366 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 420) = 1) → False := distinct01 (v k 108 420)

private theorem l367 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 420) = 2) → False := distinct02 (v k 108 420)

private theorem l372 (k : Nat) : ((v k 108 421) ≠ 0) → ((v k 108 421) ≠ 1) → ((v k 108 421) ≠ 2) → ((v k 108 421) ≠ 3) → False := allVals (v k 108 421)

private theorem l373 (k : Nat) : ((v k 108 421) = 0) → ((v k 108 421) = 1) → False := distinct01 (v k 108 421)

private theorem l386 (k : Nat) : ((v k 108 423) ≠ 0) → ((v k 108 423) ≠ 1) → ((v k 108 423) ≠ 2) → ((v k 108 423) ≠ 3) → False := allVals (v k 108 423)

private theorem l400 (k : Nat) : ((v k 108 425) ≠ 0) → ((v k 108 425) ≠ 1) → ((v k 108 425) ≠ 2) → ((v k 108 425) ≠ 3) → False := allVals (v k 108 425)

private theorem l408 (k : Nat) : ((v k 108 426) = 0) → ((v k 108 426) = 1) → False := distinct01 (v k 108 426)

private theorem l409 (k : Nat) : ((v k 108 426) = 0) → ((v k 108 426) = 2) → False := distinct02 (v k 108 426)

private theorem l414 (k : Nat) : ((v k 108 427) ≠ 0) → ((v k 108 427) ≠ 1) → ((v k 108 427) ≠ 2) → ((v k 108 427) ≠ 3) → False := allVals (v k 108 427)

private theorem l415 (k : Nat) : ((v k 108 427) = 0) → ((v k 108 427) = 1) → False := distinct01 (v k 108 427)

private theorem l416 (k : Nat) : ((v k 108 427) = 0) → ((v k 108 427) = 2) → False := distinct02 (v k 108 427)

private theorem l428 (k : Nat) : ((v k 108 429) ≠ 0) → ((v k 108 429) ≠ 1) → ((v k 108 429) ≠ 2) → ((v k 108 429) ≠ 3) → False := allVals (v k 108 429)

private theorem l443 (k : Nat) : ((v k 108 432) = 0) → ((v k 108 432) = 1) → False := distinct01 (v k 108 432)

private theorem l444 (k : Nat) : ((v k 108 432) = 0) → ((v k 108 432) = 2) → False := distinct02 (v k 108 432)

private theorem l449 (k : Nat) : ((v k 108 433) ≠ 0) → ((v k 108 433) ≠ 1) → ((v k 108 433) ≠ 2) → ((v k 108 433) ≠ 3) → False := allVals (v k 108 433)

private theorem l450 (k : Nat) : ((v k 108 433) = 0) → ((v k 108 433) = 1) → False := distinct01 (v k 108 433)

private theorem l456 (k : Nat) : ((v k 108 434) ≠ 0) → ((v k 108 434) ≠ 1) → ((v k 108 434) ≠ 2) → ((v k 108 434) ≠ 3) → False := allVals (v k 108 434)

private theorem l458 (k : Nat) : ((v k 108 434) = 0) → ((v k 108 434) = 2) → False := distinct02 (v k 108 434)

private theorem l478 (k : Nat) : ((v k 144 558) = 0) → ((v k 144 558) = 1) → False := distinct01 (v k 144 558)

private theorem l484 (k : Nat) : ((v k 144 559) ≠ 0) → ((v k 144 559) ≠ 1) → ((v k 144 559) ≠ 2) → ((v k 144 559) ≠ 3) → False := allVals (v k 144 559)

private theorem l491 (k : Nat) : ((v k 144 560) ≠ 0) → ((v k 144 560) ≠ 1) → ((v k 144 560) ≠ 2) → ((v k 144 560) ≠ 3) → False := allVals (v k 144 560)

private theorem l498 (k : Nat) : ((v k 144 561) ≠ 0) → ((v k 144 561) ≠ 1) → ((v k 144 561) ≠ 2) → ((v k 144 561) ≠ 3) → False := allVals (v k 144 561)

private theorem l526 (k : Nat) : ((v k 144 567) ≠ 0) → ((v k 144 567) ≠ 1) → ((v k 144 567) ≠ 2) → ((v k 144 567) ≠ 3) → False := allVals (v k 144 567)

private theorem l540 (k : Nat) : ((v k 144 569) ≠ 0) → ((v k 144 569) ≠ 1) → ((v k 144 569) ≠ 2) → ((v k 144 569) ≠ 3) → False := allVals (v k 144 569)

private theorem l582 (k : Nat) : ((v k 144 575) ≠ 0) → ((v k 144 575) ≠ 1) → ((v k 144 575) ≠ 2) → ((v k 144 575) ≠ 3) → False := allVals (v k 144 575)

private theorem l596 (k : Nat) : ((v k 144 577) ≠ 0) → ((v k 144 577) ≠ 1) → ((v k 144 577) ≠ 2) → ((v k 144 577) ≠ 3) → False := allVals (v k 144 577)

private theorem l603 (k : Nat) : ((v k 144 578) ≠ 0) → ((v k 144 578) ≠ 1) → ((v k 144 578) ≠ 2) → ((v k 144 578) ≠ 3) → False := allVals (v k 144 578)

private theorem l624 (k : Nat) : ((v k 162 631) ≠ 0) → ((v k 162 631) ≠ 1) → ((v k 162 631) ≠ 2) → ((v k 162 631) ≠ 3) → False := allVals (v k 162 631)

private theorem l632 (k : Nat) : ((v k 162 636) = 0) → ((v k 162 636) = 1) → False := distinct01 (v k 162 636)

private theorem l638 (k : Nat) : ((v k 162 637) ≠ 0) → ((v k 162 637) ≠ 1) → ((v k 162 637) ≠ 2) → ((v k 162 637) ≠ 3) → False := allVals (v k 162 637)

private theorem l673 (k : Nat) : ((v k 162 643) ≠ 0) → ((v k 162 643) ≠ 1) → ((v k 162 643) ≠ 2) → ((v k 162 643) ≠ 3) → False := allVals (v k 162 643)

private theorem l688 (k : Nat) : ((v k 162 648) = 0) → ((v k 162 648) = 1) → False := distinct01 (v k 162 648)

private theorem l694 (k : Nat) : ((v k 162 649) ≠ 0) → ((v k 162 649) ≠ 1) → ((v k 162 649) ≠ 2) → ((v k 162 649) ≠ 3) → False := allVals (v k 162 649)

private theorem l729 (k : Nat) : ((v k 216 839) ≠ 0) → ((v k 216 839) ≠ 1) → ((v k 216 839) ≠ 2) → ((v k 216 839) ≠ 3) → False := allVals (v k 216 839)

private theorem l737 (k : Nat) : ((v k 216 840) = 0) → ((v k 216 840) = 1) → False := distinct01 (v k 216 840)

private theorem l743 (k : Nat) : ((v k 216 841) ≠ 0) → ((v k 216 841) ≠ 1) → ((v k 216 841) ≠ 2) → ((v k 216 841) ≠ 3) → False := allVals (v k 216 841)

private theorem l750 (k : Nat) : ((v k 216 842) ≠ 0) → ((v k 216 842) ≠ 1) → ((v k 216 842) ≠ 2) → ((v k 216 842) ≠ 3) → False := allVals (v k 216 842)

private theorem l757 (k : Nat) : ((v k 216 843) ≠ 0) → ((v k 216 843) ≠ 1) → ((v k 216 843) ≠ 2) → ((v k 216 843) ≠ 3) → False := allVals (v k 216 843)

private theorem l778 (k : Nat) : ((v k 216 847) ≠ 0) → ((v k 216 847) ≠ 1) → ((v k 216 847) ≠ 2) → ((v k 216 847) ≠ 3) → False := allVals (v k 216 847)

private theorem l792 (k : Nat) : ((v k 216 849) ≠ 0) → ((v k 216 849) ≠ 1) → ((v k 216 849) ≠ 2) → ((v k 216 849) ≠ 3) → False := allVals (v k 216 849)

private theorem l793 (k : Nat) : ((v k 216 849) = 0) → ((v k 216 849) = 1) → False := distinct01 (v k 216 849)

private theorem l799 (k : Nat) : ((v k 216 850) ≠ 0) → ((v k 216 850) ≠ 1) → ((v k 216 850) ≠ 2) → ((v k 216 850) ≠ 3) → False := allVals (v k 216 850)

private theorem l806 (k : Nat) : ((v k 216 851) ≠ 0) → ((v k 216 851) ≠ 1) → ((v k 216 851) ≠ 2) → ((v k 216 851) ≠ 3) → False := allVals (v k 216 851)

private theorem l814 (k : Nat) : ((v k 216 852) = 0) → ((v k 216 852) = 1) → False := distinct01 (v k 216 852)

private theorem l815 (k : Nat) : ((v k 216 852) = 0) → ((v k 216 852) = 2) → False := distinct02 (v k 216 852)

private theorem l820 (k : Nat) : ((v k 216 853) ≠ 0) → ((v k 216 853) ≠ 1) → ((v k 216 853) ≠ 2) → ((v k 216 853) ≠ 3) → False := allVals (v k 216 853)

private theorem l821 (k : Nat) : ((v k 216 853) = 0) → ((v k 216 853) = 1) → False := distinct01 (v k 216 853)

private theorem l824 (k : Nat) : ((v k 216 853) = 1) → ((v k 216 853) = 2) → False := distinct12 (v k 216 853)

private theorem l827 (k : Nat) : ((v k 216 854) ≠ 0) → ((v k 216 854) ≠ 1) → ((v k 216 854) ≠ 2) → ((v k 216 854) ≠ 3) → False := allVals (v k 216 854)

private theorem l828 (k : Nat) : ((v k 216 854) = 0) → ((v k 216 854) = 1) → False := distinct01 (v k 216 854)

private theorem l829 (k : Nat) : ((v k 216 854) = 0) → ((v k 216 854) = 2) → False := distinct02 (v k 216 854)

private theorem l834 (k : Nat) : ((v k 216 855) ≠ 0) → ((v k 216 855) ≠ 1) → ((v k 216 855) ≠ 2) → ((v k 216 855) ≠ 3) → False := allVals (v k 216 855)

private theorem l848 (k : Nat) : ((v k 216 857) ≠ 0) → ((v k 216 857) ≠ 1) → ((v k 216 857) ≠ 2) → ((v k 216 857) ≠ 3) → False := allVals (v k 216 857)

private theorem l855 (k : Nat) : ((v k 216 858) ≠ 0) → ((v k 216 858) ≠ 1) → ((v k 216 858) ≠ 2) → ((v k 216 858) ≠ 3) → False := allVals (v k 216 858)

private theorem l880 (k : Nat) : ((v k 216 867) = 1) → ((v k 216 867) = 2) → False := distinct12 (v k 216 867)

private theorem l883 (k : Nat) : ((v k 216 868) ≠ 0) → ((v k 216 868) ≠ 1) → ((v k 216 868) ≠ 2) → ((v k 216 868) ≠ 3) → False := allVals (v k 216 868)

private theorem l897 (k : Nat) : ((v k 216 870) ≠ 0) → ((v k 216 870) ≠ 1) → ((v k 216 870) ≠ 2) → ((v k 216 870) ≠ 3) → False := allVals (v k 216 870)

private theorem l904 (k : Nat) : ((v k 216 871) ≠ 0) → ((v k 216 871) ≠ 1) → ((v k 216 871) ≠ 2) → ((v k 216 871) ≠ 3) → False := allVals (v k 216 871)

private theorem l920 (k : Nat) : ((v k 324 1260) = 0) → ((v k 324 1260) = 2) → False := distinct02 (v k 324 1260)

private theorem l925 (k : Nat) : ((v k 324 1261) ≠ 0) → ((v k 324 1261) ≠ 1) → ((v k 324 1261) ≠ 2) → ((v k 324 1261) ≠ 3) → False := allVals (v k 324 1261)

private theorem l939 (k : Nat) : ((v k 324 1263) ≠ 0) → ((v k 324 1263) ≠ 1) → ((v k 324 1263) ≠ 2) → ((v k 324 1263) ≠ 3) → False := allVals (v k 324 1263)

private theorem l961 (k : Nat) : ((v k 324 1272) = 0) → ((v k 324 1272) = 1) → False := distinct01 (v k 324 1272)

private theorem l967 (k : Nat) : ((v k 324 1273) ≠ 0) → ((v k 324 1273) ≠ 1) → ((v k 324 1273) ≠ 2) → ((v k 324 1273) ≠ 3) → False := allVals (v k 324 1273)

private theorem l981 (k : Nat) : ((v k 324 1275) ≠ 0) → ((v k 324 1275) ≠ 1) → ((v k 324 1275) ≠ 2) → ((v k 324 1275) ≠ 3) → False := allVals (v k 324 1275)

private theorem l995 (k : Nat) : ((v k 324 1277) ≠ 0) → ((v k 324 1277) ≠ 1) → ((v k 324 1277) ≠ 2) → ((v k 324 1277) ≠ 3) → False := allVals (v k 324 1277)

private theorem l1009 (k : Nat) : ((v k 324 1279) ≠ 0) → ((v k 324 1279) ≠ 1) → ((v k 324 1279) ≠ 2) → ((v k 324 1279) ≠ 3) → False := allVals (v k 324 1279)

private theorem l1017 (k : Nat) : ((v k 324 1280) = 0) → ((v k 324 1280) = 1) → False := distinct01 (v k 324 1280)

private theorem l1018 (k : Nat) : ((v k 324 1280) = 0) → ((v k 324 1280) = 2) → False := distinct02 (v k 324 1280)

private theorem l1020 (k : Nat) : ((v k 324 1280) = 1) → ((v k 324 1280) = 2) → False := distinct12 (v k 324 1280)

private theorem l1023 (k : Nat) : ((v k 324 1281) ≠ 0) → ((v k 324 1281) ≠ 1) → ((v k 324 1281) ≠ 2) → ((v k 324 1281) ≠ 3) → False := allVals (v k 324 1281)

private theorem l1027 (k : Nat) : ((v k 324 1281) = 1) → ((v k 324 1281) = 2) → False := distinct12 (v k 324 1281)

private theorem l1038 (k : Nat) : ((v k 324 1284) = 0) → ((v k 324 1284) = 1) → False := distinct01 (v k 324 1284)

private theorem l1044 (k : Nat) : ((v k 324 1285) ≠ 0) → ((v k 324 1285) ≠ 1) → ((v k 324 1285) ≠ 2) → ((v k 324 1285) ≠ 3) → False := allVals (v k 324 1285)

private theorem l1052 (k : Nat) : ((v k 324 1286) = 0) → ((v k 324 1286) = 1) → False := distinct01 (v k 324 1286)

private theorem l1079 (k : Nat) : ((v k 324 1300) ≠ 0) → ((v k 324 1300) ≠ 1) → ((v k 324 1300) ≠ 2) → ((v k 324 1300) ≠ 3) → False := allVals (v k 324 1300)

private theorem l1086 (k : Nat) : ((v k 324 1301) ≠ 0) → ((v k 324 1301) ≠ 1) → ((v k 324 1301) ≠ 2) → ((v k 324 1301) ≠ 3) → False := allVals (v k 324 1301)

private theorem l1128 (k : Nat) : ((v k 432 1683) ≠ 0) → ((v k 432 1683) ≠ 1) → ((v k 432 1683) ≠ 2) → ((v k 432 1683) ≠ 3) → False := allVals (v k 432 1683)

private theorem l1135 (k : Nat) : ((v k 432 1684) ≠ 0) → ((v k 432 1684) ≠ 1) → ((v k 432 1684) ≠ 2) → ((v k 432 1684) ≠ 3) → False := allVals (v k 432 1684)

private theorem l1136 (k : Nat) : ((v k 432 1684) = 0) → ((v k 432 1684) = 1) → False := distinct01 (v k 432 1684)

private theorem l1137 (k : Nat) : ((v k 432 1684) = 0) → ((v k 432 1684) = 2) → False := distinct02 (v k 432 1684)

private theorem l1142 (k : Nat) : ((v k 432 1685) ≠ 0) → ((v k 432 1685) ≠ 1) → ((v k 432 1685) ≠ 2) → ((v k 432 1685) ≠ 3) → False := allVals (v k 432 1685)

private theorem l1149 (k : Nat) : ((v k 432 1686) ≠ 0) → ((v k 432 1686) ≠ 1) → ((v k 432 1686) ≠ 2) → ((v k 432 1686) ≠ 3) → False := allVals (v k 432 1686)

private theorem l1170 (k : Nat) : ((v k 432 1699) ≠ 0) → ((v k 432 1699) ≠ 1) → ((v k 432 1699) ≠ 2) → ((v k 432 1699) ≠ 3) → False := allVals (v k 432 1699)

private theorem l1177 (k : Nat) : ((v k 432 1700) ≠ 0) → ((v k 432 1700) ≠ 1) → ((v k 432 1700) ≠ 2) → ((v k 432 1700) ≠ 3) → False := allVals (v k 432 1700)

private theorem l1198 (k : Nat) : ((v k 432 1705) ≠ 0) → ((v k 432 1705) ≠ 1) → ((v k 432 1705) ≠ 2) → ((v k 432 1705) ≠ 3) → False := allVals (v k 432 1705)

private theorem l1205 (k : Nat) : ((v k 432 1706) ≠ 0) → ((v k 432 1706) ≠ 1) → ((v k 432 1706) ≠ 2) → ((v k 432 1706) ≠ 3) → False := allVals (v k 432 1706)

private theorem l1212 (k : Nat) : ((v k 432 1707) ≠ 0) → ((v k 432 1707) ≠ 1) → ((v k 432 1707) ≠ 2) → ((v k 432 1707) ≠ 3) → False := allVals (v k 432 1707)

private theorem l1214 (k : Nat) : ((v k 432 1707) = 0) → ((v k 432 1707) = 2) → False := distinct02 (v k 432 1707)

private theorem l1219 (k : Nat) : ((v k 432 1708) ≠ 0) → ((v k 432 1708) ≠ 1) → ((v k 432 1708) ≠ 2) → ((v k 432 1708) ≠ 3) → False := allVals (v k 432 1708)

private theorem l1234 (k : Nat) : ((v k 432 1714) = 0) → ((v k 432 1714) = 1) → False := distinct01 (v k 432 1714)

private theorem l1240 (k : Nat) : ((v k 432 1715) ≠ 0) → ((v k 432 1715) ≠ 1) → ((v k 432 1715) ≠ 2) → ((v k 432 1715) ≠ 3) → False := allVals (v k 432 1715)

private theorem l1247 (k : Nat) : ((v k 432 1716) ≠ 0) → ((v k 432 1716) ≠ 1) → ((v k 432 1716) ≠ 2) → ((v k 432 1716) ≠ 3) → False := allVals (v k 432 1716)

private theorem l1268 (k : Nat) : ((v k 432 1732) ≠ 0) → ((v k 432 1732) ≠ 1) → ((v k 432 1732) ≠ 2) → ((v k 432 1732) ≠ 3) → False := allVals (v k 432 1732)

private theorem l1282 (k : Nat) : ((v k 432 1734) ≠ 0) → ((v k 432 1734) ≠ 1) → ((v k 432 1734) ≠ 2) → ((v k 432 1734) ≠ 3) → False := allVals (v k 432 1734)

private theorem l1289 (k : Nat) : ((v k 432 1735) ≠ 0) → ((v k 432 1735) ≠ 1) → ((v k 432 1735) ≠ 2) → ((v k 432 1735) ≠ 3) → False := allVals (v k 432 1735)

private theorem l1296 (k : Nat) : ((v k 432 1736) ≠ 0) → ((v k 432 1736) ≠ 1) → ((v k 432 1736) ≠ 2) → ((v k 432 1736) ≠ 3) → False := allVals (v k 432 1736)

private theorem l1311 (k : Nat) : ((v k 432 1740) = 0) → ((v k 432 1740) = 1) → False := distinct01 (v k 432 1740)

private theorem l1317 (k : Nat) : ((v k 432 1741) ≠ 0) → ((v k 432 1741) ≠ 1) → ((v k 432 1741) ≠ 2) → ((v k 432 1741) ≠ 3) → False := allVals (v k 432 1741)

private theorem l1324 (k : Nat) : ((v k 432 1742) ≠ 0) → ((v k 432 1742) ≠ 1) → ((v k 432 1742) ≠ 2) → ((v k 432 1742) ≠ 3) → False := allVals (v k 432 1742)

private theorem l1345 (k : Nat) : ((v k 648 2524) ≠ 0) → ((v k 648 2524) ≠ 1) → ((v k 648 2524) ≠ 2) → ((v k 648 2524) ≠ 3) → False := allVals (v k 648 2524)

private theorem l1346 (k : Nat) : ((v k 648 2524) = 0) → ((v k 648 2524) = 1) → False := distinct01 (v k 648 2524)

private theorem l1347 (k : Nat) : ((v k 648 2524) = 0) → ((v k 648 2524) = 2) → False := distinct02 (v k 648 2524)

private theorem l1352 (k : Nat) : ((v k 648 2525) ≠ 0) → ((v k 648 2525) ≠ 1) → ((v k 648 2525) ≠ 2) → ((v k 648 2525) ≠ 3) → False := allVals (v k 648 2525)

private theorem l1359 (k : Nat) : ((v k 648 2526) ≠ 0) → ((v k 648 2526) ≠ 1) → ((v k 648 2526) ≠ 2) → ((v k 648 2526) ≠ 3) → False := allVals (v k 648 2526)

private theorem l1366 (k : Nat) : ((v k 648 2527) ≠ 0) → ((v k 648 2527) ≠ 1) → ((v k 648 2527) ≠ 2) → ((v k 648 2527) ≠ 3) → False := allVals (v k 648 2527)

private theorem l1380 (k : Nat) : ((v k 648 2529) ≠ 0) → ((v k 648 2529) ≠ 1) → ((v k 648 2529) ≠ 2) → ((v k 648 2529) ≠ 3) → False := allVals (v k 648 2529)

private theorem l1401 (k : Nat) : ((v k 648 2548) ≠ 0) → ((v k 648 2548) ≠ 1) → ((v k 648 2548) ≠ 2) → ((v k 648 2548) ≠ 3) → False := allVals (v k 648 2548)

private theorem l1408 (k : Nat) : ((v k 648 2549) ≠ 0) → ((v k 648 2549) ≠ 1) → ((v k 648 2549) ≠ 2) → ((v k 648 2549) ≠ 3) → False := allVals (v k 648 2549)

private theorem l1415 (k : Nat) : ((v k 648 2550) ≠ 0) → ((v k 648 2550) ≠ 1) → ((v k 648 2550) ≠ 2) → ((v k 648 2550) ≠ 3) → False := allVals (v k 648 2550)

private theorem l1436 (k : Nat) : ((v k 648 2557) ≠ 0) → ((v k 648 2557) ≠ 1) → ((v k 648 2557) ≠ 2) → ((v k 648 2557) ≠ 3) → False := allVals (v k 648 2557)

private theorem l1444 (k : Nat) : ((v k 648 2558) = 0) → ((v k 648 2558) = 1) → False := distinct01 (v k 648 2558)

private theorem l1445 (k : Nat) : ((v k 648 2558) = 0) → ((v k 648 2558) = 2) → False := distinct02 (v k 648 2558)

private theorem l1447 (k : Nat) : ((v k 648 2558) = 1) → ((v k 648 2558) = 2) → False := distinct12 (v k 648 2558)

private theorem l1450 (k : Nat) : ((v k 648 2559) ≠ 0) → ((v k 648 2559) ≠ 1) → ((v k 648 2559) ≠ 2) → ((v k 648 2559) ≠ 3) → False := allVals (v k 648 2559)

private theorem l1454 (k : Nat) : ((v k 648 2559) = 1) → ((v k 648 2559) = 2) → False := distinct12 (v k 648 2559)

private theorem l1457 (k : Nat) : ((v k 648 2560) ≠ 0) → ((v k 648 2560) ≠ 1) → ((v k 648 2560) ≠ 2) → ((v k 648 2560) ≠ 3) → False := allVals (v k 648 2560)

private theorem l1458 (k : Nat) : ((v k 648 2560) = 0) → ((v k 648 2560) = 1) → False := distinct01 (v k 648 2560)

private theorem l1464 (k : Nat) : ((v k 648 2561) ≠ 0) → ((v k 648 2561) ≠ 1) → ((v k 648 2561) ≠ 2) → ((v k 648 2561) ≠ 3) → False := allVals (v k 648 2561)

private theorem l1465 (k : Nat) : ((v k 648 2561) = 0) → ((v k 648 2561) = 1) → False := distinct01 (v k 648 2561)

private theorem l1471 (k : Nat) : ((v k 648 2562) ≠ 0) → ((v k 648 2562) ≠ 1) → ((v k 648 2562) ≠ 2) → ((v k 648 2562) ≠ 3) → False := allVals (v k 648 2562)

private theorem l1476 (k : Nat) : ((v k 648 2562) = 1) → ((v k 648 2562) = 3) → False := distinct13 (v k 648 2562)

private theorem l1492 (k : Nat) : ((v k 648 2572) ≠ 0) → ((v k 648 2572) ≠ 1) → ((v k 648 2572) ≠ 2) → ((v k 648 2572) ≠ 3) → False := allVals (v k 648 2572)

private theorem l1506 (k : Nat) : ((v k 648 2574) ≠ 0) → ((v k 648 2574) ≠ 1) → ((v k 648 2574) ≠ 2) → ((v k 648 2574) ≠ 3) → False := allVals (v k 648 2574)

private theorem l1521 (k : Nat) : ((v k 648 2600) = 0) → ((v k 648 2600) = 1) → False := distinct01 (v k 648 2600)

private theorem l1522 (k : Nat) : ((v k 648 2600) = 0) → ((v k 648 2600) = 2) → False := distinct02 (v k 648 2600)

private theorem l1527 (k : Nat) : ((v k 648 2601) ≠ 0) → ((v k 648 2601) ≠ 1) → ((v k 648 2601) ≠ 2) → ((v k 648 2601) ≠ 3) → False := allVals (v k 648 2601)

private theorem l1541 (k : Nat) : ((v k 648 2603) ≠ 0) → ((v k 648 2603) ≠ 1) → ((v k 648 2603) ≠ 2) → ((v k 648 2603) ≠ 3) → False := allVals (v k 648 2603)

private theorem l1548 (k : Nat) : ((v k 648 2604) ≠ 0) → ((v k 648 2604) ≠ 1) → ((v k 648 2604) ≠ 2) → ((v k 648 2604) ≠ 3) → False := allVals (v k 648 2604)

private theorem l1564 (k : Nat) : ((v k 648 2610) = 0) → ((v k 648 2610) = 2) → False := distinct02 (v k 648 2610)

private theorem l1569 (k : Nat) : ((v k 648 2611) ≠ 0) → ((v k 648 2611) ≠ 1) → ((v k 648 2611) ≠ 2) → ((v k 648 2611) ≠ 3) → False := allVals (v k 648 2611)

private theorem l1583 (k : Nat) : ((v k 648 2613) ≠ 0) → ((v k 648 2613) ≠ 1) → ((v k 648 2613) ≠ 2) → ((v k 648 2613) ≠ 3) → False := allVals (v k 648 2613)

private theorem l1604 (k : Nat) : ((v k 1296 5050) ≠ 0) → ((v k 1296 5050) ≠ 1) → ((v k 1296 5050) ≠ 2) → ((v k 1296 5050) ≠ 3) → False := allVals (v k 1296 5050)

private theorem l1606 (k : Nat) : ((v k 1296 5050) = 0) → ((v k 1296 5050) = 2) → False := distinct02 (v k 1296 5050)

private theorem l1611 (k : Nat) : ((v k 1296 5051) ≠ 0) → ((v k 1296 5051) ≠ 1) → ((v k 1296 5051) ≠ 2) → ((v k 1296 5051) ≠ 3) → False := allVals (v k 1296 5051)

private theorem l1618 (k : Nat) : ((v k 1296 5052) ≠ 0) → ((v k 1296 5052) ≠ 1) → ((v k 1296 5052) ≠ 2) → ((v k 1296 5052) ≠ 3) → False := allVals (v k 1296 5052)

private theorem l1639 (k : Nat) : ((v k 1296 5056) ≠ 0) → ((v k 1296 5056) ≠ 1) → ((v k 1296 5056) ≠ 2) → ((v k 1296 5056) ≠ 3) → False := allVals (v k 1296 5056)

private theorem l1641 (k : Nat) : ((v k 1296 5056) = 0) → ((v k 1296 5056) = 2) → False := distinct02 (v k 1296 5056)

private theorem l1646 (k : Nat) : ((v k 1296 5057) ≠ 0) → ((v k 1296 5057) ≠ 1) → ((v k 1296 5057) ≠ 2) → ((v k 1296 5057) ≠ 3) → False := allVals (v k 1296 5057)

private theorem l1653 (k : Nat) : ((v k 1296 5058) ≠ 0) → ((v k 1296 5058) ≠ 1) → ((v k 1296 5058) ≠ 2) → ((v k 1296 5058) ≠ 3) → False := allVals (v k 1296 5058)

private theorem l1674 (k : Nat) : ((v k 1296 5098) ≠ 0) → ((v k 1296 5098) ≠ 1) → ((v k 1296 5098) ≠ 2) → ((v k 1296 5098) ≠ 3) → False := allVals (v k 1296 5098)

private theorem l1676 (k : Nat) : ((v k 1296 5098) = 0) → ((v k 1296 5098) = 2) → False := distinct02 (v k 1296 5098)

private theorem l1681 (k : Nat) : ((v k 1296 5099) ≠ 0) → ((v k 1296 5099) ≠ 1) → ((v k 1296 5099) ≠ 2) → ((v k 1296 5099) ≠ 3) → False := allVals (v k 1296 5099)

private theorem l1688 (k : Nat) : ((v k 1296 5100) ≠ 0) → ((v k 1296 5100) ≠ 1) → ((v k 1296 5100) ≠ 2) → ((v k 1296 5100) ≠ 3) → False := allVals (v k 1296 5100)

private theorem l1709 (k : Nat) : ((v k 1296 5116) ≠ 0) → ((v k 1296 5116) ≠ 1) → ((v k 1296 5116) ≠ 2) → ((v k 1296 5116) ≠ 3) → False := allVals (v k 1296 5116)

private theorem l1716 (k : Nat) : ((v k 1296 5117) ≠ 0) → ((v k 1296 5117) ≠ 1) → ((v k 1296 5117) ≠ 2) → ((v k 1296 5117) ≠ 3) → False := allVals (v k 1296 5117)

private theorem l1723 (k : Nat) : ((v k 1296 5118) ≠ 0) → ((v k 1296 5118) ≠ 1) → ((v k 1296 5118) ≠ 2) → ((v k 1296 5118) ≠ 3) → False := allVals (v k 1296 5118)

private theorem l1730 (k : Nat) : ((v k 1296 5119) ≠ 0) → ((v k 1296 5119) ≠ 1) → ((v k 1296 5119) ≠ 2) → ((v k 1296 5119) ≠ 3) → False := allVals (v k 1296 5119)

private theorem l1731 (k : Nat) : ((v k 1296 5119) = 0) → ((v k 1296 5119) = 1) → False := distinct01 (v k 1296 5119)

private theorem l1737 (k : Nat) : ((v k 1296 5120) ≠ 0) → ((v k 1296 5120) ≠ 1) → ((v k 1296 5120) ≠ 2) → ((v k 1296 5120) ≠ 3) → False := allVals (v k 1296 5120)

private theorem l1744 (k : Nat) : ((v k 1296 5121) ≠ 0) → ((v k 1296 5121) ≠ 1) → ((v k 1296 5121) ≠ 2) → ((v k 1296 5121) ≠ 3) → False := allVals (v k 1296 5121)

private theorem l1745 (k : Nat) : ((v k 1296 5121) = 0) → ((v k 1296 5121) = 1) → False := distinct01 (v k 1296 5121)

private theorem l1747 (k : Nat) : ((v k 1296 5121) = 0) → ((v k 1296 5121) = 3) → False := distinct03 (v k 1296 5121)

private theorem l1749 (k : Nat) : ((v k 1296 5121) = 1) → ((v k 1296 5121) = 3) → False := distinct13 (v k 1296 5121)

private theorem l1751 (k : Nat) : ((v k 1296 5122) ≠ 0) → ((v k 1296 5122) ≠ 1) → ((v k 1296 5122) ≠ 2) → ((v k 1296 5122) ≠ 3) → False := allVals (v k 1296 5122)

private theorem l1753 (k : Nat) : ((v k 1296 5122) = 0) → ((v k 1296 5122) = 2) → False := distinct02 (v k 1296 5122)

private theorem l1758 (k : Nat) : ((v k 1296 5123) ≠ 0) → ((v k 1296 5123) ≠ 1) → ((v k 1296 5123) ≠ 2) → ((v k 1296 5123) ≠ 3) → False := allVals (v k 1296 5123)

private theorem l1759 (k : Nat) : ((v k 1296 5123) = 0) → ((v k 1296 5123) = 1) → False := distinct01 (v k 1296 5123)

private theorem l1765 (k : Nat) : ((v k 1296 5124) ≠ 0) → ((v k 1296 5124) ≠ 1) → ((v k 1296 5124) ≠ 2) → ((v k 1296 5124) ≠ 3) → False := allVals (v k 1296 5124)

private theorem l1786 (k : Nat) : ((v k 1296 5146) ≠ 0) → ((v k 1296 5146) ≠ 1) → ((v k 1296 5146) ≠ 2) → ((v k 1296 5146) ≠ 3) → False := allVals (v k 1296 5146)

private theorem l1788 (k : Nat) : ((v k 1296 5146) = 0) → ((v k 1296 5146) = 2) → False := distinct02 (v k 1296 5146)

private theorem l1793 (k : Nat) : ((v k 1296 5147) ≠ 0) → ((v k 1296 5147) ≠ 1) → ((v k 1296 5147) ≠ 2) → ((v k 1296 5147) ≠ 3) → False := allVals (v k 1296 5147)

private theorem l1800 (k : Nat) : ((v k 1296 5148) ≠ 0) → ((v k 1296 5148) ≠ 1) → ((v k 1296 5148) ≠ 2) → ((v k 1296 5148) ≠ 3) → False := allVals (v k 1296 5148)

private theorem l1816 (k : Nat) : ((v k 1296 5206) = 0) → ((v k 1296 5206) = 2) → False := distinct02 (v k 1296 5206)

private theorem l1821 (k : Nat) : ((v k 1296 5207) ≠ 0) → ((v k 1296 5207) ≠ 1) → ((v k 1296 5207) ≠ 2) → ((v k 1296 5207) ≠ 3) → False := allVals (v k 1296 5207)

private theorem l1828 (k : Nat) : ((v k 1296 5208) ≠ 0) → ((v k 1296 5208) ≠ 1) → ((v k 1296 5208) ≠ 2) → ((v k 1296 5208) ≠ 3) → False := allVals (v k 1296 5208)

private theorem l1849 (k : Nat) : ((v k 1296 5224) ≠ 0) → ((v k 1296 5224) ≠ 1) → ((v k 1296 5224) ≠ 2) → ((v k 1296 5224) ≠ 3) → False := allVals (v k 1296 5224)

private theorem l1851 (k : Nat) : ((v k 1296 5224) = 0) → ((v k 1296 5224) = 2) → False := distinct02 (v k 1296 5224)

private theorem l1856 (k : Nat) : ((v k 1296 5225) ≠ 0) → ((v k 1296 5225) ≠ 1) → ((v k 1296 5225) ≠ 2) → ((v k 1296 5225) ≠ 3) → False := allVals (v k 1296 5225)

private theorem l1863 (k : Nat) : ((v k 1296 5226) ≠ 0) → ((v k 1296 5226) ≠ 1) → ((v k 1296 5226) ≠ 2) → ((v k 1296 5226) ≠ 3) → False := allVals (v k 1296 5226)

private theorem l1872 (k : Nat) : ((v k 18 71) = 1) → ((v k 18 70) ≠ 0) → False := money10 (v k 18 70) (eqAt k 3 70)

private theorem l1874 (k : Nat) : ((v k 18 71) = 2) → ((v k 18 70) ≠ 0) → False := money20 (v k 18 70) (eqAt k 3 70)

private theorem l1877 (k : Nat) : ((v k 18 71) = 3) → ((v k 18 70) ≠ 0) → False := money30 (v k 18 70) (eqAt k 3 70)

private theorem l1881 (k : Nat) : ((v k 24 94) = 0) → ((v k 12 47) = 0) → False := m2x01 (v k 24 93) (v k 12 47) (eqAt k 4 93)

private theorem l1896 (k : Nat) : ((v k 36 139) = 1) → ((v k 36 138) ≠ 0) → False := money10 (v k 36 138) (eqAt k 6 138)

private theorem l1905 (k : Nat) : ((v k 36 140) = 0) → ((v k 18 70) = 0) → False := m2x01 (v k 36 139) (v k 18 70) (eqAt k 6 139)

private theorem l1912 (k : Nat) : ((v k 36 140) = 2) → ((v k 36 139) ≠ 1) → ((v k 18 70) ≠ 1) → False := m2y21 (v k 36 139) (v k 18 70) (eqAt k 6 139)

private theorem l1916 (k : Nat) : ((v k 36 140) = 3) → ((v k 36 139) ≠ 1) → ((v k 18 70) ≠ 1) → False := m2y31 (v k 36 139) (v k 18 70) (eqAt k 6 139)

private theorem l1917 (k : Nat) : ((v k 36 140) = 3) → ((v k 36 139) ≠ 2) → ((v k 18 70) ≠ 2) → False := m2y32 (v k 36 139) (v k 18 70) (eqAt k 6 139)

private theorem l1922 (k : Nat) : ((v k 36 141) = 1) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y10 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l1925 (k : Nat) : ((v k 36 141) = 2) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y20 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l1929 (k : Nat) : ((v k 36 141) = 3) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y30 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l1932 (k : Nat) : ((v k 36 142) = 0) → ((v k 36 141) = 0) → False := m2x00 (v k 36 141) (v k 18 71) (eqAt k 6 141)

private theorem l1933 (k : Nat) : ((v k 36 142) = 0) → ((v k 18 71) = 0) → False := m2x01 (v k 36 141) (v k 18 71) (eqAt k 6 141)

private theorem l1948 (k : Nat) : ((v k 36 143) = 1) → ((v k 36 142) ≠ 0) → False := money10 (v k 36 142) (eqAt k 6 142)

private theorem l1950 (k : Nat) : ((v k 36 143) = 2) → ((v k 36 142) ≠ 0) → False := money20 (v k 36 142) (eqAt k 6 142)

private theorem l1951 (k : Nat) : ((v k 36 143) = 2) → ((v k 36 142) ≠ 1) → False := money21 (v k 36 142) (eqAt k 6 142)

private theorem l1953 (k : Nat) : ((v k 36 143) = 3) → ((v k 36 142) ≠ 0) → False := money30 (v k 36 142) (eqAt k 6 142)

private theorem l1954 (k : Nat) : ((v k 36 143) = 3) → ((v k 36 142) ≠ 1) → False := money31 (v k 36 142) (eqAt k 6 142)

private theorem l1958 (k : Nat) : ((v k 36 145) = 1) → ((v k 36 144) ≠ 0) → False := money10 (v k 36 144) (eqAt k 6 144)

private theorem l1960 (k : Nat) : ((v k 36 145) = 2) → ((v k 36 144) ≠ 0) → False := money20 (v k 36 144) (eqAt k 6 144)

private theorem l1963 (k : Nat) : ((v k 36 145) = 3) → ((v k 36 144) ≠ 0) → False := money30 (v k 36 144) (eqAt k 6 144)

private theorem l1970 (k : Nat) : ((v k 48 188) = 1) → ((v k 48 187) ≠ 0) → ((v k 24 94) ≠ 0) → False := m2y10 (v k 48 187) (v k 24 94) (eqAt k 8 187)

private theorem l1973 (k : Nat) : ((v k 48 188) = 2) → ((v k 48 187) ≠ 0) → ((v k 24 94) ≠ 0) → False := m2y20 (v k 48 187) (v k 24 94) (eqAt k 8 187)

private theorem l1977 (k : Nat) : ((v k 48 188) = 3) → ((v k 48 187) ≠ 0) → ((v k 24 94) ≠ 0) → False := m2y30 (v k 48 187) (v k 24 94) (eqAt k 8 187)

private theorem l1980 (k : Nat) : ((v k 48 189) = 0) → ((v k 48 188) = 0) → False := m3x00 (v k 48 188) (v k 16 63) (eqAt k 8 188)

private theorem l1996 (k : Nat) : ((v k 54 210) = 0) → ((v k 18 70) = 0) → False := m23x02 (v k 54 209) (v k 27 105) (v k 18 70) (eqAt k 9 209)

private theorem l2014 (k : Nat) : ((v k 54 211) = 1) → ((v k 54 210) ≠ 0) → False := money10 (v k 54 210) (eqAt k 9 210)

private theorem l2016 (k : Nat) : ((v k 54 211) = 2) → ((v k 54 210) ≠ 0) → False := money20 (v k 54 210) (eqAt k 9 210)

private theorem l2019 (k : Nat) : ((v k 54 211) = 3) → ((v k 54 210) ≠ 0) → False := money30 (v k 54 210) (eqAt k 9 210)

private theorem l2024 (k : Nat) : ((v k 54 217) = 1) → ((v k 54 216) ≠ 0) → False := money10 (v k 54 216) (eqAt k 9 216)

private theorem l2026 (k : Nat) : ((v k 54 217) = 2) → ((v k 54 216) ≠ 0) → False := money20 (v k 54 216) (eqAt k 9 216)

private theorem l2029 (k : Nat) : ((v k 54 217) = 3) → ((v k 54 216) ≠ 0) → False := money30 (v k 54 216) (eqAt k 9 216)

private theorem l2035 (k : Nat) : ((v k 72 280) = 1) → ((v k 36 140) = 1) → False := m2x11 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2038 (k : Nat) : ((v k 72 280) = 2) → ((v k 36 140) = 2) → False := m2x21 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2039 (k : Nat) : ((v k 72 280) = 2) → ((v k 72 279) ≠ 0) → ((v k 36 140) ≠ 0) → False := m2y20 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2043 (k : Nat) : ((v k 72 280) = 3) → ((v k 72 279) ≠ 0) → ((v k 36 140) ≠ 0) → False := m2y30 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2044 (k : Nat) : ((v k 72 280) = 3) → ((v k 72 279) ≠ 1) → ((v k 36 140) ≠ 1) → False := m2y31 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2045 (k : Nat) : ((v k 72 280) = 3) → ((v k 72 279) ≠ 2) → ((v k 36 140) ≠ 2) → False := m2y32 (v k 72 279) (v k 36 140) (eqAt k 12 279)

private theorem l2046 (k : Nat) : ((v k 72 281) = 0) → ((v k 72 280) = 0) → False := monex00 (v k 72 280) (eqAt k 12 280)

private theorem l2062 (k : Nat) : ((v k 72 282) = 1) → ((v k 72 281) ≠ 0) → ((v k 36 141) ≠ 0) → ((v k 24 94) ≠ 0) → False := m23y10 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2066 (k : Nat) : ((v k 72 282) = 2) → ((v k 72 281) ≠ 0) → ((v k 36 141) ≠ 0) → ((v k 24 94) ≠ 0) → False := m23y20 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2071 (k : Nat) : ((v k 72 282) = 3) → ((v k 72 281) ≠ 0) → ((v k 36 141) ≠ 0) → ((v k 24 94) ≠ 0) → False := m23y30 (v k 72 281) (v k 36 141) (v k 24 94) (eqAt k 12 281)

private theorem l2074 (k : Nat) : ((v k 72 283) = 0) → ((v k 72 282) = 0) → False := monex00 (v k 72 282) (eqAt k 12 282)

private theorem l2084 (k : Nat) : ((v k 72 286) = 0) → ((v k 72 285) = 0) → False := m2x00 (v k 72 285) (v k 36 143) (eqAt k 12 285)

private theorem l2085 (k : Nat) : ((v k 72 286) = 0) → ((v k 36 143) = 0) → False := m2x01 (v k 72 285) (v k 36 143) (eqAt k 12 285)

private theorem l2088 (k : Nat) : ((v k 72 286) = 1) → ((v k 72 285) ≠ 0) → ((v k 36 143) ≠ 0) → False := m2y10 (v k 72 285) (v k 36 143) (eqAt k 12 285)

private theorem l2100 (k : Nat) : ((v k 72 287) = 1) → ((v k 72 286) ≠ 0) → False := money10 (v k 72 286) (eqAt k 12 286)

private theorem l2102 (k : Nat) : ((v k 72 287) = 2) → ((v k 72 286) ≠ 0) → False := money20 (v k 72 286) (eqAt k 12 286)

private theorem l2105 (k : Nat) : ((v k 72 287) = 3) → ((v k 72 286) ≠ 0) → False := money30 (v k 72 286) (eqAt k 12 286)

private theorem l2108 (k : Nat) : ((v k 72 288) = 0) → ((v k 72 287) = 0) → False := m23x00 (v k 72 287) (v k 36 144) (v k 24 96) (eqAt k 12 287)

private theorem l2128 (k : Nat) : ((v k 72 289) = 1) → ((v k 72 288) ≠ 0) → False := money10 (v k 72 288) (eqAt k 12 288)

private theorem l2130 (k : Nat) : ((v k 72 289) = 2) → ((v k 72 288) ≠ 0) → False := money20 (v k 72 288) (eqAt k 12 288)

private theorem l2133 (k : Nat) : ((v k 72 289) = 3) → ((v k 72 288) ≠ 0) → False := money30 (v k 72 288) (eqAt k 12 288)

private theorem l2136 (k : Nat) : ((v k 72 290) = 0) → ((v k 72 289) = 0) → False := m2x00 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l2144 (k : Nat) : ((v k 72 290) = 2) → ((v k 72 289) ≠ 1) → ((v k 36 145) ≠ 1) → False := m2y21 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l2148 (k : Nat) : ((v k 72 290) = 3) → ((v k 72 289) ≠ 1) → ((v k 36 145) ≠ 1) → False := m2y31 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l2152 (k : Nat) : ((v k 108 414) = 0) → ((v k 36 138) = 0) → False := m23x02 (v k 108 413) (v k 54 207) (v k 36 138) (eqAt k 18 413)

private theorem l2170 (k : Nat) : ((v k 108 415) = 1) → ((v k 108 414) ≠ 0) → False := money10 (v k 108 414) (eqAt k 18 414)

private theorem l2172 (k : Nat) : ((v k 108 415) = 2) → ((v k 108 414) ≠ 0) → False := money20 (v k 108 414) (eqAt k 18 414)

private theorem l2175 (k : Nat) : ((v k 108 415) = 3) → ((v k 108 414) ≠ 0) → False := money30 (v k 108 414) (eqAt k 18 414)

private theorem l2178 (k : Nat) : ((v k 108 416) = 0) → ((v k 108 415) = 0) → False := m2x00 (v k 108 415) (v k 54 208) (eqAt k 18 415)

private theorem l2195 (k : Nat) : ((v k 108 417) = 1) → ((v k 36 139) = 1) → False := m3x11 (v k 108 416) (v k 36 139) (eqAt k 18 416)

private theorem l2199 (k : Nat) : ((v k 108 417) = 2) → ((v k 108 416) ≠ 0) → ((v k 36 139) ≠ 0) → False := m3y20 (v k 108 416) (v k 36 139) (eqAt k 18 416)

private theorem l2203 (k : Nat) : ((v k 108 417) = 3) → ((v k 108 416) ≠ 0) → ((v k 36 139) ≠ 0) → False := m3y30 (v k 108 416) (v k 36 139) (eqAt k 18 416)

private theorem l2206 (k : Nat) : ((v k 108 418) = 0) → ((v k 108 417) = 0) → False := m2x00 (v k 108 417) (v k 54 209) (eqAt k 18 417)

private theorem l2222 (k : Nat) : ((v k 108 419) = 1) → ((v k 108 418) ≠ 0) → False := money10 (v k 108 418) (eqAt k 18 418)

private theorem l2224 (k : Nat) : ((v k 108 419) = 2) → ((v k 108 418) ≠ 0) → False := money20 (v k 108 418) (eqAt k 18 418)

private theorem l2227 (k : Nat) : ((v k 108 419) = 3) → ((v k 108 418) ≠ 0) → False := money30 (v k 108 418) (eqAt k 18 418)

private theorem l2230 (k : Nat) : ((v k 108 420) = 0) → ((v k 108 419) = 0) → False := m23x00 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l2235 (k : Nat) : ((v k 108 420) = 1) → ((v k 36 140) = 1) → False := m23x12 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l2240 (k : Nat) : ((v k 108 420) = 2) → ((v k 108 419) ≠ 0) → ((v k 54 210) ≠ 0) → ((v k 36 140) ≠ 0) → False := m23y20 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l2245 (k : Nat) : ((v k 108 420) = 3) → ((v k 108 419) ≠ 0) → ((v k 54 210) ≠ 0) → ((v k 36 140) ≠ 0) → False := m23y30 (v k 108 419) (v k 54 210) (v k 36 140) (eqAt k 18 419)

private theorem l2248 (k : Nat) : ((v k 108 421) = 0) → ((v k 108 420) = 0) → False := monex00 (v k 108 420) (eqAt k 18 420)

private theorem l2250 (k : Nat) : ((v k 108 421) = 1) → ((v k 108 420) ≠ 0) → False := money10 (v k 108 420) (eqAt k 18 420)

private theorem l2252 (k : Nat) : ((v k 108 421) = 2) → ((v k 108 420) ≠ 0) → False := money20 (v k 108 420) (eqAt k 18 420)

private theorem l2253 (k : Nat) : ((v k 108 421) = 2) → ((v k 108 420) ≠ 1) → False := money21 (v k 108 420) (eqAt k 18 420)

private theorem l2255 (k : Nat) : ((v k 108 421) = 3) → ((v k 108 420) ≠ 0) → False := money30 (v k 108 420) (eqAt k 18 420)

private theorem l2257 (k : Nat) : ((v k 108 421) = 3) → ((v k 108 420) ≠ 2) → False := money32 (v k 108 420) (eqAt k 18 420)

private theorem l2259 (k : Nat) : ((v k 108 422) = 0) → ((v k 54 211) = 0) → False := m2x01 (v k 108 421) (v k 54 211) (eqAt k 18 421)

private theorem l2276 (k : Nat) : ((v k 108 423) = 1) → ((v k 108 422) ≠ 0) → ((v k 36 141) ≠ 0) → False := m3y10 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2279 (k : Nat) : ((v k 108 423) = 2) → ((v k 108 422) ≠ 0) → ((v k 36 141) ≠ 0) → False := m3y20 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2283 (k : Nat) : ((v k 108 423) = 3) → ((v k 108 422) ≠ 0) → ((v k 36 141) ≠ 0) → False := m3y30 (v k 108 422) (v k 36 141) (eqAt k 18 422)

private theorem l2286 (k : Nat) : ((v k 108 425) = 0) → ((v k 108 424) = 0) → False := monex00 (v k 108 424) (eqAt k 18 424)

private theorem l2288 (k : Nat) : ((v k 108 425) = 1) → ((v k 108 424) ≠ 0) → False := money10 (v k 108 424) (eqAt k 18 424)

private theorem l2290 (k : Nat) : ((v k 108 425) = 2) → ((v k 108 424) ≠ 0) → False := money20 (v k 108 424) (eqAt k 18 424)

private theorem l2293 (k : Nat) : ((v k 108 425) = 3) → ((v k 108 424) ≠ 0) → False := money30 (v k 108 424) (eqAt k 18 424)

private theorem l2298 (k : Nat) : ((v k 108 426) = 0) → ((v k 36 142) = 0) → False := m23x02 (v k 108 425) (v k 54 213) (v k 36 142) (eqAt k 18 425)

private theorem l2316 (k : Nat) : ((v k 108 427) = 1) → ((v k 108 426) ≠ 0) → False := money10 (v k 108 426) (eqAt k 18 426)

private theorem l2318 (k : Nat) : ((v k 108 427) = 2) → ((v k 108 426) ≠ 0) → False := money20 (v k 108 426) (eqAt k 18 426)

private theorem l2319 (k : Nat) : ((v k 108 427) = 2) → ((v k 108 426) ≠ 1) → False := money21 (v k 108 426) (eqAt k 18 426)

private theorem l2321 (k : Nat) : ((v k 108 427) = 3) → ((v k 108 426) ≠ 0) → False := money30 (v k 108 426) (eqAt k 18 426)

private theorem l2323 (k : Nat) : ((v k 108 427) = 3) → ((v k 108 426) ≠ 2) → False := money32 (v k 108 426) (eqAt k 18 426)

private theorem l2324 (k : Nat) : ((v k 108 428) = 0) → ((v k 108 427) = 0) → False := m2x00 (v k 108 427) (v k 54 214) (eqAt k 18 427)

private theorem l2341 (k : Nat) : ((v k 108 429) = 1) → ((v k 36 143) = 1) → False := m3x11 (v k 108 428) (v k 36 143) (eqAt k 18 428)

private theorem l2345 (k : Nat) : ((v k 108 429) = 2) → ((v k 108 428) ≠ 0) → ((v k 36 143) ≠ 0) → False := m3y20 (v k 108 428) (v k 36 143) (eqAt k 18 428)

private theorem l2349 (k : Nat) : ((v k 108 429) = 3) → ((v k 108 428) ≠ 0) → ((v k 36 143) ≠ 0) → False := m3y30 (v k 108 428) (v k 36 143) (eqAt k 18 428)

private theorem l2353 (k : Nat) : ((v k 108 432) = 0) → ((v k 54 216) = 0) → False := m23x01 (v k 108 431) (v k 54 216) (v k 36 144) (eqAt k 18 431)

private theorem l2354 (k : Nat) : ((v k 108 432) = 0) → ((v k 36 144) = 0) → False := m23x02 (v k 108 431) (v k 54 216) (v k 36 144) (eqAt k 18 431)

private theorem l2372 (k : Nat) : ((v k 108 433) = 1) → ((v k 108 432) ≠ 0) → False := money10 (v k 108 432) (eqAt k 18 432)

private theorem l2374 (k : Nat) : ((v k 108 433) = 2) → ((v k 108 432) ≠ 0) → False := money20 (v k 108 432) (eqAt k 18 432)

private theorem l2375 (k : Nat) : ((v k 108 433) = 2) → ((v k 108 432) ≠ 1) → False := money21 (v k 108 432) (eqAt k 18 432)

private theorem l2377 (k : Nat) : ((v k 108 433) = 3) → ((v k 108 432) ≠ 0) → False := money30 (v k 108 432) (eqAt k 18 432)

private theorem l2379 (k : Nat) : ((v k 108 433) = 3) → ((v k 108 432) ≠ 2) → False := money32 (v k 108 432) (eqAt k 18 432)

private theorem l2380 (k : Nat) : ((v k 108 434) = 0) → ((v k 108 433) = 0) → False := m2x00 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l2381 (k : Nat) : ((v k 108 434) = 0) → ((v k 54 217) = 0) → False := m2x01 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l2382 (k : Nat) : ((v k 108 434) = 1) → ((v k 108 433) = 1) → False := m2x10 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l2388 (k : Nat) : ((v k 108 434) = 2) → ((v k 108 433) ≠ 1) → ((v k 54 217) ≠ 1) → False := m2y21 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l2392 (k : Nat) : ((v k 108 434) = 3) → ((v k 108 433) ≠ 1) → ((v k 54 217) ≠ 1) → False := m2y31 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l2393 (k : Nat) : ((v k 108 434) = 3) → ((v k 108 433) ≠ 2) → ((v k 54 217) ≠ 2) → False := m2y32 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l2395 (k : Nat) : ((v k 108 435) = 0) → ((v k 36 145) = 0) → False := m3x01 (v k 108 434) (v k 36 145) (eqAt k 18 434)

private theorem l2399 (k : Nat) : ((v k 108 435) = 2) → ((v k 108 434) = 2) → False := m3x20 (v k 108 434) (v k 36 145) (eqAt k 18 434)

private theorem l2409 (k : Nat) : ((v k 144 558) = 0) → ((v k 72 279) = 0) → False := m23x01 (v k 144 557) (v k 72 279) (v k 48 186) (eqAt k 24 557)

private theorem l2428 (k : Nat) : ((v k 144 559) = 1) → ((v k 144 558) ≠ 0) → False := money10 (v k 144 558) (eqAt k 24 558)

private theorem l2430 (k : Nat) : ((v k 144 559) = 2) → ((v k 144 558) ≠ 0) → False := money20 (v k 144 558) (eqAt k 24 558)

private theorem l2431 (k : Nat) : ((v k 144 559) = 2) → ((v k 144 558) ≠ 1) → False := money21 (v k 144 558) (eqAt k 24 558)

private theorem l2433 (k : Nat) : ((v k 144 559) = 3) → ((v k 144 558) ≠ 0) → False := money30 (v k 144 558) (eqAt k 24 558)

private theorem l2436 (k : Nat) : ((v k 144 560) = 0) → ((v k 144 559) = 0) → False := m2x00 (v k 144 559) (v k 72 280) (eqAt k 24 559)

private theorem l2439 (k : Nat) : ((v k 144 560) = 1) → ((v k 72 280) = 1) → False := m2x11 (v k 144 559) (v k 72 280) (eqAt k 24 559)

private theorem l2442 (k : Nat) : ((v k 144 560) = 2) → ((v k 72 280) = 2) → False := m2x21 (v k 144 559) (v k 72 280) (eqAt k 24 559)

private theorem l2448 (k : Nat) : ((v k 144 560) = 3) → ((v k 144 559) ≠ 1) → ((v k 72 280) ≠ 1) → False := m2y31 (v k 144 559) (v k 72 280) (eqAt k 24 559)

private theorem l2451 (k : Nat) : ((v k 144 561) = 0) → ((v k 48 187) = 0) → False := m3x01 (v k 144 560) (v k 48 187) (eqAt k 24 560)

private theorem l2452 (k : Nat) : ((v k 144 561) = 1) → ((v k 144 560) = 1) → False := m3x10 (v k 144 560) (v k 48 187) (eqAt k 24 560)

private theorem l2458 (k : Nat) : ((v k 144 561) = 2) → ((v k 144 560) ≠ 1) → ((v k 48 187) ≠ 1) → False := m3y21 (v k 144 560) (v k 48 187) (eqAt k 24 560)

private theorem l2462 (k : Nat) : ((v k 144 561) = 3) → ((v k 144 560) ≠ 1) → ((v k 48 187) ≠ 1) → False := m3y31 (v k 144 560) (v k 48 187) (eqAt k 24 560)

private theorem l2463 (k : Nat) : ((v k 144 561) = 3) → ((v k 144 560) ≠ 2) → ((v k 48 187) ≠ 2) → False := m3y32 (v k 144 560) (v k 48 187) (eqAt k 24 560)

private theorem l2472 (k : Nat) : ((v k 144 562) = 2) → ((v k 144 561) ≠ 1) → ((v k 72 281) ≠ 1) → False := m2y21 (v k 144 561) (v k 72 281) (eqAt k 24 561)

private theorem l2479 (k : Nat) : ((v k 144 566) = 0) → ((v k 72 283) = 0) → False := m2x01 (v k 144 565) (v k 72 283) (eqAt k 24 565)

private theorem l2496 (k : Nat) : ((v k 144 567) = 1) → ((v k 144 566) ≠ 0) → ((v k 48 189) ≠ 0) → False := m3y10 (v k 144 566) (v k 48 189) (eqAt k 24 566)

private theorem l2499 (k : Nat) : ((v k 144 567) = 2) → ((v k 144 566) ≠ 0) → ((v k 48 189) ≠ 0) → False := m3y20 (v k 144 566) (v k 48 189) (eqAt k 24 566)

private theorem l2503 (k : Nat) : ((v k 144 567) = 3) → ((v k 144 566) ≠ 0) → ((v k 48 189) ≠ 0) → False := m3y30 (v k 144 566) (v k 48 189) (eqAt k 24 566)

private theorem l2506 (k : Nat) : ((v k 144 568) = 0) → ((v k 144 567) = 0) → False := m2x00 (v k 144 567) (v k 72 284) (eqAt k 24 567)

private theorem l2522 (k : Nat) : ((v k 144 569) = 1) → ((v k 144 568) ≠ 0) → False := money10 (v k 144 568) (eqAt k 24 568)

private theorem l2524 (k : Nat) : ((v k 144 569) = 2) → ((v k 144 568) ≠ 0) → False := money20 (v k 144 568) (eqAt k 24 568)

private theorem l2527 (k : Nat) : ((v k 144 569) = 3) → ((v k 144 568) ≠ 0) → False := money30 (v k 144 568) (eqAt k 24 568)

private theorem l2530 (k : Nat) : ((v k 144 570) = 0) → ((v k 144 569) = 0) → False := m23x00 (v k 144 569) (v k 72 285) (v k 48 190) (eqAt k 24 569)

private theorem l2550 (k : Nat) : ((v k 144 571) = 1) → ((v k 144 570) ≠ 0) → False := money10 (v k 144 570) (eqAt k 24 570)

private theorem l2566 (k : Nat) : ((v k 144 572) = 2) → ((v k 144 571) ≠ 1) → ((v k 72 286) ≠ 1) → False := m2y21 (v k 144 571) (v k 72 286) (eqAt k 24 571)

private theorem l2573 (k : Nat) : ((v k 144 574) = 0) → ((v k 72 287) = 0) → False := m2x01 (v k 144 573) (v k 72 287) (eqAt k 24 573)

private theorem l2588 (k : Nat) : ((v k 144 575) = 1) → ((v k 144 574) ≠ 0) → False := money10 (v k 144 574) (eqAt k 24 574)

private theorem l2590 (k : Nat) : ((v k 144 575) = 2) → ((v k 144 574) ≠ 0) → False := money20 (v k 144 574) (eqAt k 24 574)

private theorem l2593 (k : Nat) : ((v k 144 575) = 3) → ((v k 144 574) ≠ 0) → False := money30 (v k 144 574) (eqAt k 24 574)

private theorem l2596 (k : Nat) : ((v k 144 576) = 0) → ((v k 144 575) = 0) → False := m23x00 (v k 144 575) (v k 72 288) (v k 48 192) (eqAt k 24 575)

private theorem l2616 (k : Nat) : ((v k 144 577) = 1) → ((v k 144 576) ≠ 0) → False := money10 (v k 144 576) (eqAt k 24 576)

private theorem l2618 (k : Nat) : ((v k 144 577) = 2) → ((v k 144 576) ≠ 0) → False := money20 (v k 144 576) (eqAt k 24 576)

private theorem l2621 (k : Nat) : ((v k 144 577) = 3) → ((v k 144 576) ≠ 0) → False := money30 (v k 144 576) (eqAt k 24 576)

private theorem l2625 (k : Nat) : ((v k 144 578) = 0) → ((v k 72 289) = 0) → False := m2x01 (v k 144 577) (v k 72 289) (eqAt k 24 577)

private theorem l2632 (k : Nat) : ((v k 144 578) = 2) → ((v k 144 577) ≠ 1) → ((v k 72 289) ≠ 1) → False := m2y21 (v k 144 577) (v k 72 289) (eqAt k 24 577)

private theorem l2636 (k : Nat) : ((v k 144 578) = 3) → ((v k 144 577) ≠ 1) → ((v k 72 289) ≠ 1) → False := m2y31 (v k 144 577) (v k 72 289) (eqAt k 24 577)

private theorem l2640 (k : Nat) : ((v k 162 631) = 1) → ((v k 162 630) ≠ 0) → False := money10 (v k 162 630) (eqAt k 27 630)

private theorem l2642 (k : Nat) : ((v k 162 631) = 2) → ((v k 162 630) ≠ 0) → False := money20 (v k 162 630) (eqAt k 27 630)

private theorem l2645 (k : Nat) : ((v k 162 631) = 3) → ((v k 162 630) ≠ 0) → False := money30 (v k 162 630) (eqAt k 27 630)

private theorem l2650 (k : Nat) : ((v k 162 637) = 1) → ((v k 162 636) ≠ 0) → False := money10 (v k 162 636) (eqAt k 27 636)

private theorem l2652 (k : Nat) : ((v k 162 637) = 2) → ((v k 162 636) ≠ 0) → False := money20 (v k 162 636) (eqAt k 27 636)

private theorem l2653 (k : Nat) : ((v k 162 637) = 2) → ((v k 162 636) ≠ 1) → False := money21 (v k 162 636) (eqAt k 27 636)

private theorem l2655 (k : Nat) : ((v k 162 637) = 3) → ((v k 162 636) ≠ 0) → False := money30 (v k 162 636) (eqAt k 27 636)

private theorem l2660 (k : Nat) : ((v k 162 643) = 1) → ((v k 162 642) ≠ 0) → False := money10 (v k 162 642) (eqAt k 27 642)

private theorem l2662 (k : Nat) : ((v k 162 643) = 2) → ((v k 162 642) ≠ 0) → False := money20 (v k 162 642) (eqAt k 27 642)

private theorem l2665 (k : Nat) : ((v k 162 643) = 3) → ((v k 162 642) ≠ 0) → False := money30 (v k 162 642) (eqAt k 27 642)

private theorem l2670 (k : Nat) : ((v k 162 648) = 0) → ((v k 54 216) = 0) → False := m23x02 (v k 162 647) (v k 81 324) (v k 54 216) (eqAt k 27 647)

private theorem l2688 (k : Nat) : ((v k 162 649) = 1) → ((v k 162 648) ≠ 0) → False := money10 (v k 162 648) (eqAt k 27 648)

private theorem l2690 (k : Nat) : ((v k 162 649) = 2) → ((v k 162 648) ≠ 0) → False := money20 (v k 162 648) (eqAt k 27 648)

private theorem l2691 (k : Nat) : ((v k 162 649) = 2) → ((v k 162 648) ≠ 1) → False := money21 (v k 162 648) (eqAt k 27 648)

private theorem l2693 (k : Nat) : ((v k 162 649) = 3) → ((v k 162 648) ≠ 0) → False := money30 (v k 162 648) (eqAt k 27 648)

private theorem l2696 (k : Nat) : ((v k 162 650) = 0) → ((v k 162 649) = 0) → False := m2x00 (v k 162 649) (v k 81 325) (eqAt k 27 649)

private theorem l2711 (k : Nat) : ((v k 216 838) = 0) → ((v k 108 419) = 0) → False := m2x01 (v k 216 837) (v k 108 419) (eqAt k 36 837)

private theorem l2726 (k : Nat) : ((v k 216 839) = 1) → ((v k 216 838) ≠ 0) → False := money10 (v k 216 838) (eqAt k 36 838)

private theorem l2728 (k : Nat) : ((v k 216 839) = 2) → ((v k 216 838) ≠ 0) → False := money20 (v k 216 838) (eqAt k 36 838)

private theorem l2731 (k : Nat) : ((v k 216 839) = 3) → ((v k 216 838) ≠ 0) → False := money30 (v k 216 838) (eqAt k 36 838)

private theorem l2734 (k : Nat) : ((v k 216 840) = 0) → ((v k 216 839) = 0) → False := m23x00 (v k 216 839) (v k 108 420) (v k 72 280) (eqAt k 36 839)

private theorem l2735 (k : Nat) : ((v k 216 840) = 0) → ((v k 108 420) = 0) → False := m23x01 (v k 216 839) (v k 108 420) (v k 72 280) (eqAt k 36 839)

private theorem l2739 (k : Nat) : ((v k 216 840) = 1) → ((v k 72 280) = 1) → False := m23x12 (v k 216 839) (v k 108 420) (v k 72 280) (eqAt k 36 839)

private theorem l2743 (k : Nat) : ((v k 216 840) = 2) → ((v k 72 280) = 2) → False := m23x22 (v k 216 839) (v k 108 420) (v k 72 280) (eqAt k 36 839)

private theorem l2754 (k : Nat) : ((v k 216 841) = 1) → ((v k 216 840) ≠ 0) → False := money10 (v k 216 840) (eqAt k 36 840)

private theorem l2756 (k : Nat) : ((v k 216 841) = 2) → ((v k 216 840) ≠ 0) → False := money20 (v k 216 840) (eqAt k 36 840)

private theorem l2757 (k : Nat) : ((v k 216 841) = 2) → ((v k 216 840) ≠ 1) → False := money21 (v k 216 840) (eqAt k 36 840)

private theorem l2760 (k : Nat) : ((v k 216 841) = 3) → ((v k 216 840) ≠ 1) → False := money31 (v k 216 840) (eqAt k 36 840)

private theorem l2761 (k : Nat) : ((v k 216 841) = 3) → ((v k 216 840) ≠ 2) → False := money32 (v k 216 840) (eqAt k 36 840)

private theorem l2763 (k : Nat) : ((v k 216 842) = 0) → ((v k 108 421) = 0) → False := m2x01 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l2765 (k : Nat) : ((v k 216 842) = 1) → ((v k 108 421) = 1) → False := m2x11 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l2770 (k : Nat) : ((v k 216 842) = 2) → ((v k 216 841) ≠ 1) → ((v k 108 421) ≠ 1) → False := m2y21 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l2774 (k : Nat) : ((v k 216 842) = 3) → ((v k 216 841) ≠ 1) → ((v k 108 421) ≠ 1) → False := m2y31 (v k 216 841) (v k 108 421) (eqAt k 36 841)

private theorem l2777 (k : Nat) : ((v k 216 843) = 0) → ((v k 72 281) = 0) → False := m3x01 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l2784 (k : Nat) : ((v k 216 843) = 2) → ((v k 216 842) ≠ 1) → ((v k 72 281) ≠ 1) → False := m3y21 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l2788 (k : Nat) : ((v k 216 843) = 3) → ((v k 216 842) ≠ 1) → ((v k 72 281) ≠ 1) → False := m3y31 (v k 216 842) (v k 72 281) (eqAt k 36 842)

private theorem l2791 (k : Nat) : ((v k 216 846) = 0) → ((v k 108 423) = 0) → False := m23x01 (v k 216 845) (v k 108 423) (v k 72 282) (eqAt k 36 845)

private theorem l2810 (k : Nat) : ((v k 216 847) = 1) → ((v k 216 846) ≠ 0) → False := money10 (v k 216 846) (eqAt k 36 846)

private theorem l2812 (k : Nat) : ((v k 216 847) = 2) → ((v k 216 846) ≠ 0) → False := money20 (v k 216 846) (eqAt k 36 846)

private theorem l2815 (k : Nat) : ((v k 216 847) = 3) → ((v k 216 846) ≠ 0) → False := money30 (v k 216 846) (eqAt k 36 846)

private theorem l2818 (k : Nat) : ((v k 216 848) = 0) → ((v k 216 847) = 0) → False := m2x00 (v k 216 847) (v k 108 424) (eqAt k 36 847)

private theorem l2836 (k : Nat) : ((v k 216 849) = 1) → ((v k 216 848) ≠ 0) → ((v k 72 283) ≠ 0) → False := m3y10 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l2839 (k : Nat) : ((v k 216 849) = 2) → ((v k 216 848) ≠ 0) → ((v k 72 283) ≠ 0) → False := m3y20 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l2843 (k : Nat) : ((v k 216 849) = 3) → ((v k 216 848) ≠ 0) → ((v k 72 283) ≠ 0) → False := m3y30 (v k 216 848) (v k 72 283) (eqAt k 36 848)

private theorem l2846 (k : Nat) : ((v k 216 850) = 0) → ((v k 216 849) = 0) → False := m2x00 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l2847 (k : Nat) : ((v k 216 850) = 0) → ((v k 108 425) = 0) → False := m2x01 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l2854 (k : Nat) : ((v k 216 850) = 2) → ((v k 216 849) ≠ 1) → ((v k 108 425) ≠ 1) → False := m2y21 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l2858 (k : Nat) : ((v k 216 850) = 3) → ((v k 216 849) ≠ 1) → ((v k 108 425) ≠ 1) → False := m2y31 (v k 216 849) (v k 108 425) (eqAt k 36 849)

private theorem l2862 (k : Nat) : ((v k 216 851) = 1) → ((v k 216 850) ≠ 0) → False := money10 (v k 216 850) (eqAt k 36 850)

private theorem l2864 (k : Nat) : ((v k 216 851) = 2) → ((v k 216 850) ≠ 0) → False := money20 (v k 216 850) (eqAt k 36 850)

private theorem l2867 (k : Nat) : ((v k 216 851) = 3) → ((v k 216 850) ≠ 0) → False := money30 (v k 216 850) (eqAt k 36 850)

private theorem l2870 (k : Nat) : ((v k 216 852) = 0) → ((v k 216 851) = 0) → False := m23x00 (v k 216 851) (v k 108 426) (v k 72 284) (eqAt k 36 851)

private theorem l2871 (k : Nat) : ((v k 216 852) = 0) → ((v k 108 426) = 0) → False := m23x01 (v k 216 851) (v k 108 426) (v k 72 284) (eqAt k 36 851)

private theorem l2890 (k : Nat) : ((v k 216 853) = 1) → ((v k 216 852) ≠ 0) → False := money10 (v k 216 852) (eqAt k 36 852)

private theorem l2892 (k : Nat) : ((v k 216 853) = 2) → ((v k 216 852) ≠ 0) → False := money20 (v k 216 852) (eqAt k 36 852)

private theorem l2893 (k : Nat) : ((v k 216 853) = 2) → ((v k 216 852) ≠ 1) → False := money21 (v k 216 852) (eqAt k 36 852)

private theorem l2895 (k : Nat) : ((v k 216 853) = 3) → ((v k 216 852) ≠ 0) → False := money30 (v k 216 852) (eqAt k 36 852)

private theorem l2897 (k : Nat) : ((v k 216 853) = 3) → ((v k 216 852) ≠ 2) → False := money32 (v k 216 852) (eqAt k 36 852)

private theorem l2898 (k : Nat) : ((v k 216 854) = 0) → ((v k 216 853) = 0) → False := m2x00 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2899 (k : Nat) : ((v k 216 854) = 0) → ((v k 108 427) = 0) → False := m2x01 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2900 (k : Nat) : ((v k 216 854) = 1) → ((v k 216 853) = 1) → False := m2x10 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2903 (k : Nat) : ((v k 216 854) = 2) → ((v k 216 853) = 2) → False := m2x20 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2904 (k : Nat) : ((v k 216 854) = 2) → ((v k 108 427) = 2) → False := m2x21 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2905 (k : Nat) : ((v k 216 854) = 2) → ((v k 216 853) ≠ 0) → ((v k 108 427) ≠ 0) → False := m2y20 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2906 (k : Nat) : ((v k 216 854) = 2) → ((v k 216 853) ≠ 1) → ((v k 108 427) ≠ 1) → False := m2y21 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2910 (k : Nat) : ((v k 216 854) = 3) → ((v k 216 853) ≠ 1) → ((v k 108 427) ≠ 1) → False := m2y31 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2911 (k : Nat) : ((v k 216 854) = 3) → ((v k 216 853) ≠ 2) → ((v k 108 427) ≠ 2) → False := m2y32 (v k 216 853) (v k 108 427) (eqAt k 36 853)

private theorem l2914 (k : Nat) : ((v k 216 855) = 1) → ((v k 216 854) = 1) → False := m3x10 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l2916 (k : Nat) : ((v k 216 855) = 1) → ((v k 216 854) ≠ 0) → ((v k 72 285) ≠ 0) → False := m3y10 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l2917 (k : Nat) : ((v k 216 855) = 2) → ((v k 216 854) = 2) → False := m3x20 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l2919 (k : Nat) : ((v k 216 855) = 2) → ((v k 216 854) ≠ 0) → ((v k 72 285) ≠ 0) → False := m3y20 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l2923 (k : Nat) : ((v k 216 855) = 3) → ((v k 216 854) ≠ 0) → ((v k 72 285) ≠ 0) → False := m3y30 (v k 216 854) (v k 72 285) (eqAt k 36 854)

private theorem l2926 (k : Nat) : ((v k 216 856) = 0) → ((v k 216 855) = 0) → False := m2x00 (v k 216 855) (v k 108 428) (eqAt k 36 855)

private theorem l2942 (k : Nat) : ((v k 216 857) = 1) → ((v k 216 856) ≠ 0) → False := money10 (v k 216 856) (eqAt k 36 856)

private theorem l2944 (k : Nat) : ((v k 216 857) = 2) → ((v k 216 856) ≠ 0) → False := money20 (v k 216 856) (eqAt k 36 856)

private theorem l2947 (k : Nat) : ((v k 216 857) = 3) → ((v k 216 856) ≠ 0) → False := money30 (v k 216 856) (eqAt k 36 856)

private theorem l2952 (k : Nat) : ((v k 216 858) = 0) → ((v k 72 286) = 0) → False := m23x02 (v k 216 857) (v k 108 429) (v k 72 286) (eqAt k 36 857)

private theorem l2961 (k : Nat) : ((v k 216 858) = 2) → ((v k 216 857) ≠ 1) → ((v k 108 429) ≠ 1) → ((v k 72 286) ≠ 1) → False := m23y21 (v k 216 857) (v k 108 429) (v k 72 286) (eqAt k 36 857)

private theorem l2966 (k : Nat) : ((v k 216 858) = 3) → ((v k 216 857) ≠ 1) → ((v k 108 429) ≠ 1) → ((v k 72 286) ≠ 1) → False := m23y31 (v k 216 857) (v k 108 429) (v k 72 286) (eqAt k 36 857)

private theorem l2969 (k : Nat) : ((v k 216 866) = 0) → ((v k 108 433) = 0) → False := m2x01 (v k 216 865) (v k 108 433) (eqAt k 36 865)

private theorem l2983 (k : Nat) : ((v k 216 867) = 0) → ((v k 72 289) = 0) → False := m3x01 (v k 216 866) (v k 72 289) (eqAt k 36 866)

private theorem l3000 (k : Nat) : ((v k 216 868) = 1) → ((v k 216 867) ≠ 0) → ((v k 108 434) ≠ 0) → False := m2y10 (v k 216 867) (v k 108 434) (eqAt k 36 867)

private theorem l3002 (k : Nat) : ((v k 216 868) = 2) → ((v k 108 434) = 2) → False := m2x21 (v k 216 867) (v k 108 434) (eqAt k 36 867)

private theorem l3003 (k : Nat) : ((v k 216 868) = 2) → ((v k 216 867) ≠ 0) → ((v k 108 434) ≠ 0) → False := m2y20 (v k 216 867) (v k 108 434) (eqAt k 36 867)

private theorem l3007 (k : Nat) : ((v k 216 868) = 3) → ((v k 216 867) ≠ 0) → ((v k 108 434) ≠ 0) → False := m2y30 (v k 216 867) (v k 108 434) (eqAt k 36 867)

private theorem l3010 (k : Nat) : ((v k 216 869) = 0) → ((v k 216 868) = 0) → False := monex00 (v k 216 868) (eqAt k 36 868)

private theorem l3015 (k : Nat) : ((v k 216 869) = 2) → ((v k 216 868) ≠ 1) → False := money21 (v k 216 868) (eqAt k 36 868)

private theorem l3025 (k : Nat) : ((v k 216 870) = 1) → ((v k 72 290) = 1) → False := m23x12 (v k 216 869) (v k 108 435) (v k 72 290) (eqAt k 36 869)

private theorem l3030 (k : Nat) : ((v k 216 870) = 2) → ((v k 216 869) ≠ 0) → ((v k 108 435) ≠ 0) → ((v k 72 290) ≠ 0) → False := m23y20 (v k 216 869) (v k 108 435) (v k 72 290) (eqAt k 36 869)

private theorem l3037 (k : Nat) : ((v k 216 870) = 3) → ((v k 216 869) ≠ 2) → ((v k 108 435) ≠ 2) → ((v k 72 290) ≠ 2) → False := m23y32 (v k 216 869) (v k 108 435) (v k 72 290) (eqAt k 36 869)

private theorem l3038 (k : Nat) : ((v k 216 871) = 0) → ((v k 216 870) = 0) → False := monex00 (v k 216 870) (eqAt k 36 870)

private theorem l3043 (k : Nat) : ((v k 216 871) = 2) → ((v k 216 870) ≠ 1) → False := money21 (v k 216 870) (eqAt k 36 870)

private theorem l3046 (k : Nat) : ((v k 216 871) = 3) → ((v k 216 870) ≠ 1) → False := money31 (v k 216 870) (eqAt k 36 870)

private theorem l3049 (k : Nat) : ((v k 324 1260) = 0) → ((v k 162 630) = 0) → False := m23x01 (v k 324 1259) (v k 162 630) (v k 108 420) (eqAt k 54 1259)

private theorem l3068 (k : Nat) : ((v k 324 1261) = 1) → ((v k 324 1260) ≠ 0) → False := money10 (v k 324 1260) (eqAt k 54 1260)

private theorem l3070 (k : Nat) : ((v k 324 1261) = 2) → ((v k 324 1260) ≠ 0) → False := money20 (v k 324 1260) (eqAt k 54 1260)

private theorem l3073 (k : Nat) : ((v k 324 1261) = 3) → ((v k 324 1260) ≠ 0) → False := money30 (v k 324 1260) (eqAt k 54 1260)

private theorem l3075 (k : Nat) : ((v k 324 1261) = 3) → ((v k 324 1260) ≠ 2) → False := money32 (v k 324 1260) (eqAt k 54 1260)

private theorem l3076 (k : Nat) : ((v k 324 1262) = 0) → ((v k 324 1261) = 0) → False := m2x00 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l3077 (k : Nat) : ((v k 324 1262) = 0) → ((v k 162 631) = 0) → False := m2x01 (v k 324 1261) (v k 162 631) (eqAt k 54 1261)

private theorem l3091 (k : Nat) : ((v k 324 1263) = 0) → ((v k 108 421) = 0) → False := m3x01 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l3093 (k : Nat) : ((v k 324 1263) = 1) → ((v k 108 421) = 1) → False := m3x11 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l3097 (k : Nat) : ((v k 324 1263) = 2) → ((v k 324 1262) ≠ 0) → ((v k 108 421) ≠ 0) → False := m3y20 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l3101 (k : Nat) : ((v k 324 1263) = 3) → ((v k 324 1262) ≠ 0) → ((v k 108 421) ≠ 0) → False := m3y30 (v k 324 1262) (v k 108 421) (eqAt k 54 1262)

private theorem l3105 (k : Nat) : ((v k 324 1272) = 0) → ((v k 162 636) = 0) → False := m23x01 (v k 324 1271) (v k 162 636) (v k 108 424) (eqAt k 54 1271)

private theorem l3124 (k : Nat) : ((v k 324 1273) = 1) → ((v k 324 1272) ≠ 0) → False := money10 (v k 324 1272) (eqAt k 54 1272)

private theorem l3126 (k : Nat) : ((v k 324 1273) = 2) → ((v k 324 1272) ≠ 0) → False := money20 (v k 324 1272) (eqAt k 54 1272)

private theorem l3127 (k : Nat) : ((v k 324 1273) = 2) → ((v k 324 1272) ≠ 1) → False := money21 (v k 324 1272) (eqAt k 54 1272)

private theorem l3129 (k : Nat) : ((v k 324 1273) = 3) → ((v k 324 1272) ≠ 0) → False := money30 (v k 324 1272) (eqAt k 54 1272)

private theorem l3132 (k : Nat) : ((v k 324 1274) = 0) → ((v k 324 1273) = 0) → False := m2x00 (v k 324 1273) (v k 162 637) (eqAt k 54 1273)

private theorem l3133 (k : Nat) : ((v k 324 1274) = 0) → ((v k 162 637) = 0) → False := m2x01 (v k 324 1273) (v k 162 637) (eqAt k 54 1273)

private theorem l3147 (k : Nat) : ((v k 324 1275) = 0) → ((v k 108 425) = 0) → False := m3x01 (v k 324 1274) (v k 108 425) (eqAt k 54 1274)

private theorem l3150 (k : Nat) : ((v k 324 1275) = 1) → ((v k 324 1274) ≠ 0) → ((v k 108 425) ≠ 0) → False := m3y10 (v k 324 1274) (v k 108 425) (eqAt k 54 1274)

private theorem l3153 (k : Nat) : ((v k 324 1275) = 2) → ((v k 324 1274) ≠ 0) → ((v k 108 425) ≠ 0) → False := m3y20 (v k 324 1274) (v k 108 425) (eqAt k 54 1274)

private theorem l3157 (k : Nat) : ((v k 324 1275) = 3) → ((v k 324 1274) ≠ 0) → ((v k 108 425) ≠ 0) → False := m3y30 (v k 324 1274) (v k 108 425) (eqAt k 54 1274)

private theorem l3160 (k : Nat) : ((v k 324 1276) = 0) → ((v k 324 1275) = 0) → False := m2x00 (v k 324 1275) (v k 162 638) (eqAt k 54 1275)

private theorem l3176 (k : Nat) : ((v k 324 1277) = 1) → ((v k 324 1276) ≠ 0) → False := money10 (v k 324 1276) (eqAt k 54 1276)

private theorem l3178 (k : Nat) : ((v k 324 1277) = 2) → ((v k 324 1276) ≠ 0) → False := money20 (v k 324 1276) (eqAt k 54 1276)

private theorem l3181 (k : Nat) : ((v k 324 1277) = 3) → ((v k 324 1276) ≠ 0) → False := money30 (v k 324 1276) (eqAt k 54 1276)

private theorem l3184 (k : Nat) : ((v k 324 1278) = 0) → ((v k 324 1277) = 0) → False := m23x00 (v k 324 1277) (v k 162 639) (v k 108 426) (eqAt k 54 1277)

private theorem l3186 (k : Nat) : ((v k 324 1278) = 0) → ((v k 108 426) = 0) → False := m23x02 (v k 324 1277) (v k 162 639) (v k 108 426) (eqAt k 54 1277)

private theorem l3204 (k : Nat) : ((v k 324 1279) = 1) → ((v k 324 1278) ≠ 0) → False := money10 (v k 324 1278) (eqAt k 54 1278)

private theorem l3206 (k : Nat) : ((v k 324 1279) = 2) → ((v k 324 1278) ≠ 0) → False := money20 (v k 324 1278) (eqAt k 54 1278)

private theorem l3209 (k : Nat) : ((v k 324 1279) = 3) → ((v k 324 1278) ≠ 0) → False := money30 (v k 324 1278) (eqAt k 54 1278)

private theorem l3212 (k : Nat) : ((v k 324 1280) = 0) → ((v k 324 1279) = 0) → False := m2x00 (v k 324 1279) (v k 162 640) (eqAt k 54 1279)

private theorem l3227 (k : Nat) : ((v k 324 1281) = 0) → ((v k 108 427) = 0) → False := m3x01 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3229 (k : Nat) : ((v k 324 1281) = 1) → ((v k 108 427) = 1) → False := m3x11 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3233 (k : Nat) : ((v k 324 1281) = 2) → ((v k 324 1280) ≠ 0) → ((v k 108 427) ≠ 0) → False := m3y20 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3234 (k : Nat) : ((v k 324 1281) = 2) → ((v k 324 1280) ≠ 1) → ((v k 108 427) ≠ 1) → False := m3y21 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3237 (k : Nat) : ((v k 324 1281) = 3) → ((v k 324 1280) ≠ 0) → ((v k 108 427) ≠ 0) → False := m3y30 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3238 (k : Nat) : ((v k 324 1281) = 3) → ((v k 324 1280) ≠ 1) → ((v k 108 427) ≠ 1) → False := m3y31 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3239 (k : Nat) : ((v k 324 1281) = 3) → ((v k 324 1280) ≠ 2) → ((v k 108 427) ≠ 2) → False := m3y32 (v k 324 1280) (v k 108 427) (eqAt k 54 1280)

private theorem l3241 (k : Nat) : ((v k 324 1284) = 0) → ((v k 162 642) = 0) → False := m23x01 (v k 324 1283) (v k 162 642) (v k 108 428) (eqAt k 54 1283)

private theorem l3260 (k : Nat) : ((v k 324 1285) = 1) → ((v k 324 1284) ≠ 0) → False := money10 (v k 324 1284) (eqAt k 54 1284)

private theorem l3262 (k : Nat) : ((v k 324 1285) = 2) → ((v k 324 1284) ≠ 0) → False := money20 (v k 324 1284) (eqAt k 54 1284)

private theorem l3263 (k : Nat) : ((v k 324 1285) = 2) → ((v k 324 1284) ≠ 1) → False := money21 (v k 324 1284) (eqAt k 54 1284)

private theorem l3265 (k : Nat) : ((v k 324 1285) = 3) → ((v k 324 1284) ≠ 0) → False := money30 (v k 324 1284) (eqAt k 54 1284)

private theorem l3268 (k : Nat) : ((v k 324 1286) = 0) → ((v k 324 1285) = 0) → False := m2x00 (v k 324 1285) (v k 162 643) (eqAt k 54 1285)

private theorem l3269 (k : Nat) : ((v k 324 1286) = 0) → ((v k 162 643) = 0) → False := m2x01 (v k 324 1285) (v k 162 643) (eqAt k 54 1285)

private theorem l3283 (k : Nat) : ((v k 324 1287) = 0) → ((v k 108 429) = 0) → False := m3x01 (v k 324 1286) (v k 108 429) (eqAt k 54 1286)

private theorem l3290 (k : Nat) : ((v k 324 1287) = 2) → ((v k 324 1286) ≠ 1) → ((v k 108 429) ≠ 1) → False := m3y21 (v k 324 1286) (v k 108 429) (eqAt k 54 1286)

private theorem l3297 (k : Nat) : ((v k 324 1299) = 0) → ((v k 108 433) = 0) → False := m3x01 (v k 324 1298) (v k 108 433) (eqAt k 54 1298)

private theorem l3314 (k : Nat) : ((v k 324 1300) = 1) → ((v k 324 1299) ≠ 0) → ((v k 162 650) ≠ 0) → False := m2y10 (v k 324 1299) (v k 162 650) (eqAt k 54 1299)

private theorem l3317 (k : Nat) : ((v k 324 1300) = 2) → ((v k 324 1299) ≠ 0) → ((v k 162 650) ≠ 0) → False := m2y20 (v k 324 1299) (v k 162 650) (eqAt k 54 1299)

private theorem l3321 (k : Nat) : ((v k 324 1300) = 3) → ((v k 324 1299) ≠ 0) → ((v k 162 650) ≠ 0) → False := m2y30 (v k 324 1299) (v k 162 650) (eqAt k 54 1299)

private theorem l3324 (k : Nat) : ((v k 324 1301) = 0) → ((v k 324 1300) = 0) → False := monex00 (v k 324 1300) (eqAt k 54 1300)

private theorem l3326 (k : Nat) : ((v k 324 1301) = 1) → ((v k 324 1300) ≠ 0) → False := money10 (v k 324 1300) (eqAt k 54 1300)

private theorem l3328 (k : Nat) : ((v k 324 1301) = 2) → ((v k 324 1300) ≠ 0) → False := money20 (v k 324 1300) (eqAt k 54 1300)

private theorem l3329 (k : Nat) : ((v k 324 1301) = 2) → ((v k 324 1300) ≠ 1) → False := money21 (v k 324 1300) (eqAt k 54 1300)

private theorem l3331 (k : Nat) : ((v k 324 1301) = 3) → ((v k 324 1300) ≠ 0) → False := money30 (v k 324 1300) (eqAt k 54 1300)

private theorem l3332 (k : Nat) : ((v k 324 1301) = 3) → ((v k 324 1300) ≠ 1) → False := money31 (v k 324 1300) (eqAt k 54 1300)

private theorem l3337 (k : Nat) : ((v k 324 1302) = 1) → ((v k 324 1301) = 1) → False := m23x10 (v k 324 1301) (v k 162 651) (v k 108 434) (eqAt k 54 1301)

private theorem l3339 (k : Nat) : ((v k 324 1302) = 1) → ((v k 108 434) = 1) → False := m23x12 (v k 324 1301) (v k 162 651) (v k 108 434) (eqAt k 54 1301)

private theorem l3343 (k : Nat) : ((v k 324 1302) = 2) → ((v k 108 434) = 2) → False := m23x22 (v k 324 1301) (v k 162 651) (v k 108 434) (eqAt k 54 1301)

private theorem l3353 (k : Nat) : ((v k 432 1682) = 0) → ((v k 216 841) = 0) → False := m2x01 (v k 432 1681) (v k 216 841) (eqAt k 72 1681)

private theorem l3369 (k : Nat) : ((v k 432 1683) = 1) → ((v k 144 561) = 1) → False := m3x11 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3370 (k : Nat) : ((v k 432 1683) = 1) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y10 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3372 (k : Nat) : ((v k 432 1683) = 2) → ((v k 144 561) = 2) → False := m3x21 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3373 (k : Nat) : ((v k 432 1683) = 2) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y20 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3377 (k : Nat) : ((v k 432 1683) = 3) → ((v k 432 1682) ≠ 0) → ((v k 144 561) ≠ 0) → False := m3y30 (v k 432 1682) (v k 144 561) (eqAt k 72 1682)

private theorem l3380 (k : Nat) : ((v k 432 1684) = 0) → ((v k 432 1683) = 0) → False := m2x00 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3383 (k : Nat) : ((v k 432 1684) = 1) → ((v k 216 842) = 1) → False := m2x11 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3393 (k : Nat) : ((v k 432 1684) = 3) → ((v k 432 1683) ≠ 2) → ((v k 216 842) ≠ 2) → False := m2y32 (v k 432 1683) (v k 216 842) (eqAt k 72 1683)

private theorem l3396 (k : Nat) : ((v k 432 1685) = 1) → ((v k 432 1684) ≠ 0) → False := money10 (v k 432 1684) (eqAt k 72 1684)

private theorem l3398 (k : Nat) : ((v k 432 1685) = 2) → ((v k 432 1684) ≠ 0) → False := money20 (v k 432 1684) (eqAt k 72 1684)

private theorem l3399 (k : Nat) : ((v k 432 1685) = 2) → ((v k 432 1684) ≠ 1) → False := money21 (v k 432 1684) (eqAt k 72 1684)

private theorem l3401 (k : Nat) : ((v k 432 1685) = 3) → ((v k 432 1684) ≠ 0) → False := money30 (v k 432 1684) (eqAt k 72 1684)

private theorem l3403 (k : Nat) : ((v k 432 1685) = 3) → ((v k 432 1684) ≠ 2) → False := money32 (v k 432 1684) (eqAt k 72 1684)

private theorem l3404 (k : Nat) : ((v k 432 1686) = 0) → ((v k 432 1685) = 0) → False := m23x00 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l3408 (k : Nat) : ((v k 432 1686) = 1) → ((v k 216 843) = 1) → False := m23x11 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l3421 (k : Nat) : ((v k 432 1686) = 3) → ((v k 432 1685) ≠ 2) → ((v k 216 843) ≠ 2) → ((v k 144 562) ≠ 2) → False := m23y32 (v k 432 1685) (v k 216 843) (v k 144 562) (eqAt k 72 1685)

private theorem l3423 (k : Nat) : ((v k 432 1698) = 0) → ((v k 216 849) = 0) → False := m23x01 (v k 432 1697) (v k 216 849) (v k 144 566) (eqAt k 72 1697)

private theorem l3424 (k : Nat) : ((v k 432 1698) = 0) → ((v k 144 566) = 0) → False := m23x02 (v k 432 1697) (v k 216 849) (v k 144 566) (eqAt k 72 1697)

private theorem l3442 (k : Nat) : ((v k 432 1699) = 1) → ((v k 432 1698) ≠ 0) → False := money10 (v k 432 1698) (eqAt k 72 1698)

private theorem l3444 (k : Nat) : ((v k 432 1699) = 2) → ((v k 432 1698) ≠ 0) → False := money20 (v k 432 1698) (eqAt k 72 1698)

private theorem l3447 (k : Nat) : ((v k 432 1699) = 3) → ((v k 432 1698) ≠ 0) → False := money30 (v k 432 1698) (eqAt k 72 1698)

private theorem l3450 (k : Nat) : ((v k 432 1700) = 0) → ((v k 432 1699) = 0) → False := m2x00 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3453 (k : Nat) : ((v k 432 1700) = 1) → ((v k 216 850) = 1) → False := m2x11 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3463 (k : Nat) : ((v k 432 1700) = 3) → ((v k 432 1699) ≠ 2) → ((v k 216 850) ≠ 2) → False := m2y32 (v k 432 1699) (v k 216 850) (eqAt k 72 1699)

private theorem l3465 (k : Nat) : ((v k 432 1704) = 0) → ((v k 216 852) = 0) → False := m23x01 (v k 432 1703) (v k 216 852) (v k 144 568) (eqAt k 72 1703)

private theorem l3466 (k : Nat) : ((v k 432 1704) = 0) → ((v k 144 568) = 0) → False := m23x02 (v k 432 1703) (v k 216 852) (v k 144 568) (eqAt k 72 1703)

private theorem l3484 (k : Nat) : ((v k 432 1705) = 1) → ((v k 432 1704) ≠ 0) → False := money10 (v k 432 1704) (eqAt k 72 1704)

private theorem l3486 (k : Nat) : ((v k 432 1705) = 2) → ((v k 432 1704) ≠ 0) → False := money20 (v k 432 1704) (eqAt k 72 1704)

private theorem l3489 (k : Nat) : ((v k 432 1705) = 3) → ((v k 432 1704) ≠ 0) → False := money30 (v k 432 1704) (eqAt k 72 1704)

private theorem l3492 (k : Nat) : ((v k 432 1706) = 0) → ((v k 432 1705) = 0) → False := m2x00 (v k 432 1705) (v k 216 853) (eqAt k 72 1705)

private theorem l3493 (k : Nat) : ((v k 432 1706) = 0) → ((v k 216 853) = 0) → False := m2x01 (v k 432 1705) (v k 216 853) (eqAt k 72 1705)

private theorem l3495 (k : Nat) : ((v k 432 1706) = 1) → ((v k 216 853) = 1) → False := m2x11 (v k 432 1705) (v k 216 853) (eqAt k 72 1705)

private theorem l3500 (k : Nat) : ((v k 432 1706) = 2) → ((v k 432 1705) ≠ 1) → ((v k 216 853) ≠ 1) → False := m2y21 (v k 432 1705) (v k 216 853) (eqAt k 72 1705)

private theorem l3504 (k : Nat) : ((v k 432 1706) = 3) → ((v k 432 1705) ≠ 1) → ((v k 216 853) ≠ 1) → False := m2y31 (v k 432 1705) (v k 216 853) (eqAt k 72 1705)

private theorem l3505 (k : Nat) : ((v k 432 1706) = 3) → ((v k 432 1705) ≠ 2) → ((v k 216 853) ≠ 2) → False := m2y32 (v k 432 1705) (v k 216 853) (eqAt k 72 1705)

private theorem l3506 (k : Nat) : ((v k 432 1707) = 0) → ((v k 432 1706) = 0) → False := m3x00 (v k 432 1706) (v k 144 569) (eqAt k 72 1706)

private theorem l3510 (k : Nat) : ((v k 432 1707) = 1) → ((v k 432 1706) ≠ 0) → ((v k 144 569) ≠ 0) → False := m3y10 (v k 432 1706) (v k 144 569) (eqAt k 72 1706)

private theorem l3513 (k : Nat) : ((v k 432 1707) = 2) → ((v k 432 1706) ≠ 0) → ((v k 144 569) ≠ 0) → False := m3y20 (v k 432 1706) (v k 144 569) (eqAt k 72 1706)

private theorem l3517 (k : Nat) : ((v k 432 1707) = 3) → ((v k 432 1706) ≠ 0) → ((v k 144 569) ≠ 0) → False := m3y30 (v k 432 1706) (v k 144 569) (eqAt k 72 1706)

private theorem l3520 (k : Nat) : ((v k 432 1708) = 0) → ((v k 432 1707) = 0) → False := m2x00 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3523 (k : Nat) : ((v k 432 1708) = 1) → ((v k 216 854) = 1) → False := m2x11 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3524 (k : Nat) : ((v k 432 1708) = 1) → ((v k 432 1707) ≠ 0) → ((v k 216 854) ≠ 0) → False := m2y10 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3533 (k : Nat) : ((v k 432 1708) = 3) → ((v k 432 1707) ≠ 2) → ((v k 216 854) ≠ 2) → False := m2y32 (v k 432 1707) (v k 216 854) (eqAt k 72 1707)

private theorem l3535 (k : Nat) : ((v k 432 1714) = 0) → ((v k 216 857) = 0) → False := m2x01 (v k 432 1713) (v k 216 857) (eqAt k 72 1713)

private theorem l3550 (k : Nat) : ((v k 432 1715) = 1) → ((v k 432 1714) ≠ 0) → False := money10 (v k 432 1714) (eqAt k 72 1714)

private theorem l3552 (k : Nat) : ((v k 432 1715) = 2) → ((v k 432 1714) ≠ 0) → False := money20 (v k 432 1714) (eqAt k 72 1714)

private theorem l3553 (k : Nat) : ((v k 432 1715) = 2) → ((v k 432 1714) ≠ 1) → False := money21 (v k 432 1714) (eqAt k 72 1714)

private theorem l3555 (k : Nat) : ((v k 432 1715) = 3) → ((v k 432 1714) ≠ 0) → False := money30 (v k 432 1714) (eqAt k 72 1714)

private theorem l3556 (k : Nat) : ((v k 432 1715) = 3) → ((v k 432 1714) ≠ 1) → False := money31 (v k 432 1714) (eqAt k 72 1714)

private theorem l3558 (k : Nat) : ((v k 432 1716) = 0) → ((v k 432 1715) = 0) → False := m23x00 (v k 432 1715) (v k 216 858) (v k 144 572) (eqAt k 72 1715)

private theorem l3562 (k : Nat) : ((v k 432 1716) = 1) → ((v k 216 858) = 1) → False := m23x11 (v k 432 1715) (v k 216 858) (v k 144 572) (eqAt k 72 1715)

private theorem l3575 (k : Nat) : ((v k 432 1716) = 3) → ((v k 432 1715) ≠ 2) → ((v k 216 858) ≠ 2) → ((v k 144 572) ≠ 2) → False := m23y32 (v k 432 1715) (v k 216 858) (v k 144 572) (eqAt k 72 1715)

private theorem l3577 (k : Nat) : ((v k 432 1731) = 0) → ((v k 144 577) = 0) → False := m3x01 (v k 432 1730) (v k 144 577) (eqAt k 72 1730)

private theorem l3594 (k : Nat) : ((v k 432 1732) = 1) → ((v k 432 1731) ≠ 0) → ((v k 216 866) ≠ 0) → False := m2y10 (v k 432 1731) (v k 216 866) (eqAt k 72 1731)

private theorem l3597 (k : Nat) : ((v k 432 1732) = 2) → ((v k 432 1731) ≠ 0) → ((v k 216 866) ≠ 0) → False := m2y20 (v k 432 1731) (v k 216 866) (eqAt k 72 1731)

private theorem l3601 (k : Nat) : ((v k 432 1732) = 3) → ((v k 432 1731) ≠ 0) → ((v k 216 866) ≠ 0) → False := m2y30 (v k 432 1731) (v k 216 866) (eqAt k 72 1731)

private theorem l3604 (k : Nat) : ((v k 432 1733) = 0) → ((v k 432 1732) = 0) → False := monex00 (v k 432 1732) (eqAt k 72 1732)

private theorem l3619 (k : Nat) : ((v k 432 1734) = 1) → ((v k 144 578) = 1) → False := m23x12 (v k 432 1733) (v k 216 867) (v k 144 578) (eqAt k 72 1733)

private theorem l3624 (k : Nat) : ((v k 432 1734) = 2) → ((v k 432 1733) ≠ 0) → ((v k 216 867) ≠ 0) → ((v k 144 578) ≠ 0) → False := m23y20 (v k 432 1733) (v k 216 867) (v k 144 578) (eqAt k 72 1733)

private theorem l3629 (k : Nat) : ((v k 432 1734) = 3) → ((v k 432 1733) ≠ 0) → ((v k 216 867) ≠ 0) → ((v k 144 578) ≠ 0) → False := m23y30 (v k 432 1733) (v k 216 867) (v k 144 578) (eqAt k 72 1733)

private theorem l3632 (k : Nat) : ((v k 432 1735) = 0) → ((v k 432 1734) = 0) → False := monex00 (v k 432 1734) (eqAt k 72 1734)

private theorem l3637 (k : Nat) : ((v k 432 1735) = 2) → ((v k 432 1734) ≠ 1) → False := money21 (v k 432 1734) (eqAt k 72 1734)

private theorem l3640 (k : Nat) : ((v k 432 1735) = 3) → ((v k 432 1734) ≠ 1) → False := money31 (v k 432 1734) (eqAt k 72 1734)

private theorem l3643 (k : Nat) : ((v k 432 1736) = 0) → ((v k 216 868) = 0) → False := m2x01 (v k 432 1735) (v k 216 868) (eqAt k 72 1735)

private theorem l3644 (k : Nat) : ((v k 432 1736) = 1) → ((v k 432 1735) = 1) → False := m2x10 (v k 432 1735) (v k 216 868) (eqAt k 72 1735)

private theorem l3655 (k : Nat) : ((v k 432 1736) = 3) → ((v k 432 1735) ≠ 2) → ((v k 216 868) ≠ 2) → False := m2y32 (v k 432 1735) (v k 216 868) (eqAt k 72 1735)

private theorem l3657 (k : Nat) : ((v k 432 1740) = 0) → ((v k 216 870) = 0) → False := m23x01 (v k 432 1739) (v k 216 870) (v k 144 580) (eqAt k 72 1739)

private theorem l3676 (k : Nat) : ((v k 432 1741) = 1) → ((v k 432 1740) ≠ 0) → False := money10 (v k 432 1740) (eqAt k 72 1740)

private theorem l3678 (k : Nat) : ((v k 432 1741) = 2) → ((v k 432 1740) ≠ 0) → False := money20 (v k 432 1740) (eqAt k 72 1740)

private theorem l3679 (k : Nat) : ((v k 432 1741) = 2) → ((v k 432 1740) ≠ 1) → False := money21 (v k 432 1740) (eqAt k 72 1740)

private theorem l3681 (k : Nat) : ((v k 432 1741) = 3) → ((v k 432 1740) ≠ 0) → False := money30 (v k 432 1740) (eqAt k 72 1740)

private theorem l3682 (k : Nat) : ((v k 432 1741) = 3) → ((v k 432 1740) ≠ 1) → False := money31 (v k 432 1740) (eqAt k 72 1740)

private theorem l3684 (k : Nat) : ((v k 432 1742) = 0) → ((v k 432 1741) = 0) → False := m2x00 (v k 432 1741) (v k 216 871) (eqAt k 72 1741)

private theorem l3687 (k : Nat) : ((v k 432 1742) = 1) → ((v k 216 871) = 1) → False := m2x11 (v k 432 1741) (v k 216 871) (eqAt k 72 1741)

private theorem l3697 (k : Nat) : ((v k 432 1742) = 3) → ((v k 432 1741) ≠ 2) → ((v k 216 871) ≠ 2) → False := m2y32 (v k 432 1741) (v k 216 871) (eqAt k 72 1741)

private theorem l3699 (k : Nat) : ((v k 648 2523) = 0) → ((v k 216 841) = 0) → False := m3x01 (v k 648 2522) (v k 216 841) (eqAt k 108 2522)

private theorem l3713 (k : Nat) : ((v k 648 2524) = 0) → ((v k 324 1262) = 0) → False := m2x01 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l3716 (k : Nat) : ((v k 648 2524) = 1) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y10 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l3719 (k : Nat) : ((v k 648 2524) = 2) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y20 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l3723 (k : Nat) : ((v k 648 2524) = 3) → ((v k 648 2523) ≠ 0) → ((v k 324 1262) ≠ 0) → False := m2y30 (v k 648 2523) (v k 324 1262) (eqAt k 108 2523)

private theorem l3726 (k : Nat) : ((v k 648 2525) = 0) → ((v k 648 2524) = 0) → False := monex00 (v k 648 2524) (eqAt k 108 2524)

private theorem l3728 (k : Nat) : ((v k 648 2525) = 1) → ((v k 648 2524) ≠ 0) → False := money10 (v k 648 2524) (eqAt k 108 2524)

private theorem l3730 (k : Nat) : ((v k 648 2525) = 2) → ((v k 648 2524) ≠ 0) → False := money20 (v k 648 2524) (eqAt k 108 2524)

private theorem l3731 (k : Nat) : ((v k 648 2525) = 2) → ((v k 648 2524) ≠ 1) → False := money21 (v k 648 2524) (eqAt k 108 2524)

private theorem l3733 (k : Nat) : ((v k 648 2525) = 3) → ((v k 648 2524) ≠ 0) → False := money30 (v k 648 2524) (eqAt k 108 2524)

private theorem l3735 (k : Nat) : ((v k 648 2525) = 3) → ((v k 648 2524) ≠ 2) → False := money32 (v k 648 2524) (eqAt k 108 2524)

private theorem l3736 (k : Nat) : ((v k 648 2526) = 0) → ((v k 648 2525) = 0) → False := m23x00 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l3737 (k : Nat) : ((v k 648 2526) = 0) → ((v k 324 1263) = 0) → False := m23x01 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l3739 (k : Nat) : ((v k 648 2526) = 1) → ((v k 648 2525) = 1) → False := m23x10 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l3746 (k : Nat) : ((v k 648 2526) = 2) → ((v k 648 2525) ≠ 0) → ((v k 324 1263) ≠ 0) → ((v k 216 842) ≠ 0) → False := m23y20 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l3751 (k : Nat) : ((v k 648 2526) = 3) → ((v k 648 2525) ≠ 0) → ((v k 324 1263) ≠ 0) → ((v k 216 842) ≠ 0) → False := m23y30 (v k 648 2525) (v k 324 1263) (v k 216 842) (eqAt k 108 2525)

private theorem l3756 (k : Nat) : ((v k 648 2527) = 1) → ((v k 648 2526) ≠ 0) → False := money10 (v k 648 2526) (eqAt k 108 2526)

private theorem l3758 (k : Nat) : ((v k 648 2527) = 2) → ((v k 648 2526) ≠ 0) → False := money20 (v k 648 2526) (eqAt k 108 2526)

private theorem l3761 (k : Nat) : ((v k 648 2527) = 3) → ((v k 648 2526) ≠ 0) → False := money30 (v k 648 2526) (eqAt k 108 2526)

private theorem l3764 (k : Nat) : ((v k 648 2528) = 0) → ((v k 648 2527) = 0) → False := m2x00 (v k 648 2527) (v k 324 1264) (eqAt k 108 2527)

private theorem l3782 (k : Nat) : ((v k 648 2529) = 1) → ((v k 648 2528) ≠ 0) → ((v k 216 843) ≠ 0) → False := m3y10 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l3785 (k : Nat) : ((v k 648 2529) = 2) → ((v k 648 2528) ≠ 0) → ((v k 216 843) ≠ 0) → False := m3y20 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l3789 (k : Nat) : ((v k 648 2529) = 3) → ((v k 648 2528) ≠ 0) → ((v k 216 843) ≠ 0) → False := m3y30 (v k 648 2528) (v k 216 843) (eqAt k 108 2528)

private theorem l3793 (k : Nat) : ((v k 648 2547) = 0) → ((v k 216 849) = 0) → False := m3x01 (v k 648 2546) (v k 216 849) (eqAt k 108 2546)

private theorem l3810 (k : Nat) : ((v k 648 2548) = 1) → ((v k 648 2547) ≠ 0) → ((v k 324 1274) ≠ 0) → False := m2y10 (v k 648 2547) (v k 324 1274) (eqAt k 108 2547)

private theorem l3813 (k : Nat) : ((v k 648 2548) = 2) → ((v k 648 2547) ≠ 0) → ((v k 324 1274) ≠ 0) → False := m2y20 (v k 648 2547) (v k 324 1274) (eqAt k 108 2547)

private theorem l3817 (k : Nat) : ((v k 648 2548) = 3) → ((v k 648 2547) ≠ 0) → ((v k 324 1274) ≠ 0) → False := m2y30 (v k 648 2547) (v k 324 1274) (eqAt k 108 2547)

private theorem l3820 (k : Nat) : ((v k 648 2549) = 0) → ((v k 648 2548) = 0) → False := monex00 (v k 648 2548) (eqAt k 108 2548)

private theorem l3825 (k : Nat) : ((v k 648 2549) = 2) → ((v k 648 2548) ≠ 1) → False := money21 (v k 648 2548) (eqAt k 108 2548)

private theorem l3828 (k : Nat) : ((v k 648 2549) = 3) → ((v k 648 2548) ≠ 1) → False := money31 (v k 648 2548) (eqAt k 108 2548)

private theorem l3833 (k : Nat) : ((v k 648 2550) = 1) → ((v k 648 2549) = 1) → False := m23x10 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l3836 (k : Nat) : ((v k 648 2550) = 1) → ((v k 648 2549) ≠ 0) → ((v k 324 1275) ≠ 0) → ((v k 216 850) ≠ 0) → False := m23y10 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l3840 (k : Nat) : ((v k 648 2550) = 2) → ((v k 648 2549) ≠ 0) → ((v k 324 1275) ≠ 0) → ((v k 216 850) ≠ 0) → False := m23y20 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l3845 (k : Nat) : ((v k 648 2550) = 3) → ((v k 648 2549) ≠ 0) → ((v k 324 1275) ≠ 0) → ((v k 216 850) ≠ 0) → False := m23y30 (v k 648 2549) (v k 324 1275) (v k 216 850) (eqAt k 108 2549)

private theorem l3849 (k : Nat) : ((v k 648 2556) = 0) → ((v k 324 1278) = 0) → False := m23x01 (v k 648 2555) (v k 324 1278) (v k 216 852) (eqAt k 108 2555)

private theorem l3850 (k : Nat) : ((v k 648 2556) = 0) → ((v k 216 852) = 0) → False := m23x02 (v k 648 2555) (v k 324 1278) (v k 216 852) (eqAt k 108 2555)

private theorem l3868 (k : Nat) : ((v k 648 2557) = 1) → ((v k 648 2556) ≠ 0) → False := money10 (v k 648 2556) (eqAt k 108 2556)

private theorem l3870 (k : Nat) : ((v k 648 2557) = 2) → ((v k 648 2556) ≠ 0) → False := money20 (v k 648 2556) (eqAt k 108 2556)

private theorem l3873 (k : Nat) : ((v k 648 2557) = 3) → ((v k 648 2556) ≠ 0) → False := money30 (v k 648 2556) (eqAt k 108 2556)

private theorem l3876 (k : Nat) : ((v k 648 2558) = 0) → ((v k 648 2557) = 0) → False := m2x00 (v k 648 2557) (v k 324 1279) (eqAt k 108 2557)

private theorem l3879 (k : Nat) : ((v k 648 2558) = 1) → ((v k 324 1279) = 1) → False := m2x11 (v k 648 2557) (v k 324 1279) (eqAt k 108 2557)

private theorem l3890 (k : Nat) : ((v k 648 2559) = 0) → ((v k 648 2558) = 0) → False := m3x00 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3891 (k : Nat) : ((v k 648 2559) = 0) → ((v k 216 853) = 0) → False := m3x01 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3893 (k : Nat) : ((v k 648 2559) = 1) → ((v k 216 853) = 1) → False := m3x11 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3897 (k : Nat) : ((v k 648 2559) = 2) → ((v k 648 2558) ≠ 0) → ((v k 216 853) ≠ 0) → False := m3y20 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3898 (k : Nat) : ((v k 648 2559) = 2) → ((v k 648 2558) ≠ 1) → ((v k 216 853) ≠ 1) → False := m3y21 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3901 (k : Nat) : ((v k 648 2559) = 3) → ((v k 648 2558) ≠ 0) → ((v k 216 853) ≠ 0) → False := m3y30 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3902 (k : Nat) : ((v k 648 2559) = 3) → ((v k 648 2558) ≠ 1) → ((v k 216 853) ≠ 1) → False := m3y31 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3903 (k : Nat) : ((v k 648 2559) = 3) → ((v k 648 2558) ≠ 2) → ((v k 216 853) ≠ 2) → False := m3y32 (v k 648 2558) (v k 216 853) (eqAt k 108 2558)

private theorem l3905 (k : Nat) : ((v k 648 2560) = 0) → ((v k 324 1280) = 0) → False := m2x01 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3906 (k : Nat) : ((v k 648 2560) = 1) → ((v k 648 2559) = 1) → False := m2x10 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3907 (k : Nat) : ((v k 648 2560) = 1) → ((v k 324 1280) = 1) → False := m2x11 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3908 (k : Nat) : ((v k 648 2560) = 1) → ((v k 648 2559) ≠ 0) → ((v k 324 1280) ≠ 0) → False := m2y10 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3909 (k : Nat) : ((v k 648 2560) = 2) → ((v k 648 2559) = 2) → False := m2x20 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3910 (k : Nat) : ((v k 648 2560) = 2) → ((v k 324 1280) = 2) → False := m2x21 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3911 (k : Nat) : ((v k 648 2560) = 2) → ((v k 648 2559) ≠ 0) → ((v k 324 1280) ≠ 0) → False := m2y20 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3912 (k : Nat) : ((v k 648 2560) = 2) → ((v k 648 2559) ≠ 1) → ((v k 324 1280) ≠ 1) → False := m2y21 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3915 (k : Nat) : ((v k 648 2560) = 3) → ((v k 648 2559) ≠ 0) → ((v k 324 1280) ≠ 0) → False := m2y30 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3917 (k : Nat) : ((v k 648 2560) = 3) → ((v k 648 2559) ≠ 2) → ((v k 324 1280) ≠ 2) → False := m2y32 (v k 648 2559) (v k 324 1280) (eqAt k 108 2559)

private theorem l3918 (k : Nat) : ((v k 648 2561) = 0) → ((v k 648 2560) = 0) → False := monex00 (v k 648 2560) (eqAt k 108 2560)

private theorem l3920 (k : Nat) : ((v k 648 2561) = 1) → ((v k 648 2560) ≠ 0) → False := money10 (v k 648 2560) (eqAt k 108 2560)

private theorem l3922 (k : Nat) : ((v k 648 2561) = 2) → ((v k 648 2560) ≠ 0) → False := money20 (v k 648 2560) (eqAt k 108 2560)

private theorem l3923 (k : Nat) : ((v k 648 2561) = 2) → ((v k 648 2560) ≠ 1) → False := money21 (v k 648 2560) (eqAt k 108 2560)

private theorem l3925 (k : Nat) : ((v k 648 2561) = 3) → ((v k 648 2560) ≠ 0) → False := money30 (v k 648 2560) (eqAt k 108 2560)

private theorem l3926 (k : Nat) : ((v k 648 2561) = 3) → ((v k 648 2560) ≠ 1) → False := money31 (v k 648 2560) (eqAt k 108 2560)

private theorem l3928 (k : Nat) : ((v k 648 2562) = 0) → ((v k 648 2561) = 0) → False := m23x00 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3929 (k : Nat) : ((v k 648 2562) = 0) → ((v k 324 1281) = 0) → False := m23x01 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3930 (k : Nat) : ((v k 648 2562) = 0) → ((v k 216 854) = 0) → False := m23x02 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3931 (k : Nat) : ((v k 648 2562) = 1) → ((v k 648 2561) = 1) → False := m23x10 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3932 (k : Nat) : ((v k 648 2562) = 1) → ((v k 324 1281) = 1) → False := m23x11 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3933 (k : Nat) : ((v k 648 2562) = 1) → ((v k 216 854) = 1) → False := m23x12 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3938 (k : Nat) : ((v k 648 2562) = 2) → ((v k 648 2561) ≠ 0) → ((v k 324 1281) ≠ 0) → ((v k 216 854) ≠ 0) → False := m23y20 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3943 (k : Nat) : ((v k 648 2562) = 3) → ((v k 648 2561) ≠ 0) → ((v k 324 1281) ≠ 0) → ((v k 216 854) ≠ 0) → False := m23y30 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3944 (k : Nat) : ((v k 648 2562) = 3) → ((v k 648 2561) ≠ 1) → ((v k 324 1281) ≠ 1) → ((v k 216 854) ≠ 1) → False := m23y31 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3945 (k : Nat) : ((v k 648 2562) = 3) → ((v k 648 2561) ≠ 2) → ((v k 324 1281) ≠ 2) → ((v k 216 854) ≠ 2) → False := m23y32 (v k 648 2561) (v k 324 1281) (v k 216 854) (eqAt k 108 2561)

private theorem l3947 (k : Nat) : ((v k 648 2571) = 0) → ((v k 216 857) = 0) → False := m3x01 (v k 648 2570) (v k 216 857) (eqAt k 108 2570)

private theorem l3964 (k : Nat) : ((v k 648 2572) = 1) → ((v k 648 2571) ≠ 0) → ((v k 324 1286) ≠ 0) → False := m2y10 (v k 648 2571) (v k 324 1286) (eqAt k 108 2571)

private theorem l3967 (k : Nat) : ((v k 648 2572) = 2) → ((v k 648 2571) ≠ 0) → ((v k 324 1286) ≠ 0) → False := m2y20 (v k 648 2571) (v k 324 1286) (eqAt k 108 2571)

private theorem l3971 (k : Nat) : ((v k 648 2572) = 3) → ((v k 648 2571) ≠ 0) → ((v k 324 1286) ≠ 0) → False := m2y30 (v k 648 2571) (v k 324 1286) (eqAt k 108 2571)

private theorem l3974 (k : Nat) : ((v k 648 2573) = 0) → ((v k 648 2572) = 0) → False := monex00 (v k 648 2572) (eqAt k 108 2572)

private theorem l3979 (k : Nat) : ((v k 648 2573) = 2) → ((v k 648 2572) ≠ 1) → False := money21 (v k 648 2572) (eqAt k 108 2572)

private theorem l3989 (k : Nat) : ((v k 648 2574) = 1) → ((v k 216 858) = 1) → False := m23x12 (v k 648 2573) (v k 324 1287) (v k 216 858) (eqAt k 108 2573)

private theorem l3992 (k : Nat) : ((v k 648 2574) = 2) → ((v k 324 1287) = 2) → False := m23x21 (v k 648 2573) (v k 324 1287) (v k 216 858) (eqAt k 108 2573)

private theorem l3994 (k : Nat) : ((v k 648 2574) = 2) → ((v k 648 2573) ≠ 0) → ((v k 324 1287) ≠ 0) → ((v k 216 858) ≠ 0) → False := m23y20 (v k 648 2573) (v k 324 1287) (v k 216 858) (eqAt k 108 2573)

private theorem l3999 (k : Nat) : ((v k 648 2574) = 3) → ((v k 648 2573) ≠ 0) → ((v k 324 1287) ≠ 0) → ((v k 216 858) ≠ 0) → False := m23y30 (v k 648 2573) (v k 324 1287) (v k 216 858) (eqAt k 108 2573)

private theorem l4001 (k : Nat) : ((v k 648 2574) = 3) → ((v k 648 2573) ≠ 2) → ((v k 324 1287) ≠ 2) → ((v k 216 858) ≠ 2) → False := m23y32 (v k 648 2573) (v k 324 1287) (v k 216 858) (eqAt k 108 2573)

private theorem l4003 (k : Nat) : ((v k 648 2600) = 0) → ((v k 324 1300) = 0) → False := m2x01 (v k 648 2599) (v k 324 1300) (eqAt k 108 2599)

private theorem l4020 (k : Nat) : ((v k 648 2601) = 1) → ((v k 648 2600) ≠ 0) → ((v k 216 867) ≠ 0) → False := m3y10 (v k 648 2600) (v k 216 867) (eqAt k 108 2600)

private theorem l4023 (k : Nat) : ((v k 648 2601) = 2) → ((v k 648 2600) ≠ 0) → ((v k 216 867) ≠ 0) → False := m3y20 (v k 648 2600) (v k 216 867) (eqAt k 108 2600)

private theorem l4027 (k : Nat) : ((v k 648 2601) = 3) → ((v k 648 2600) ≠ 0) → ((v k 216 867) ≠ 0) → False := m3y30 (v k 648 2600) (v k 216 867) (eqAt k 108 2600)

private theorem l4028 (k : Nat) : ((v k 648 2601) = 3) → ((v k 648 2600) ≠ 1) → ((v k 216 867) ≠ 1) → False := m3y31 (v k 648 2600) (v k 216 867) (eqAt k 108 2600)

private theorem l4029 (k : Nat) : ((v k 648 2601) = 3) → ((v k 648 2600) ≠ 2) → ((v k 216 867) ≠ 2) → False := m3y32 (v k 648 2600) (v k 216 867) (eqAt k 108 2600)

private theorem l4030 (k : Nat) : ((v k 648 2602) = 0) → ((v k 648 2601) = 0) → False := m2x00 (v k 648 2601) (v k 324 1301) (eqAt k 108 2601)

private theorem l4031 (k : Nat) : ((v k 648 2602) = 0) → ((v k 324 1301) = 0) → False := m2x01 (v k 648 2601) (v k 324 1301) (eqAt k 108 2601)

private theorem l4046 (k : Nat) : ((v k 648 2603) = 1) → ((v k 648 2602) ≠ 0) → False := money10 (v k 648 2602) (eqAt k 108 2602)

private theorem l4048 (k : Nat) : ((v k 648 2603) = 2) → ((v k 648 2602) ≠ 0) → False := money20 (v k 648 2602) (eqAt k 108 2602)

private theorem l4051 (k : Nat) : ((v k 648 2603) = 3) → ((v k 648 2602) ≠ 0) → False := money30 (v k 648 2602) (eqAt k 108 2602)

private theorem l4054 (k : Nat) : ((v k 648 2604) = 0) → ((v k 648 2603) = 0) → False := m23x00 (v k 648 2603) (v k 324 1302) (v k 216 868) (eqAt k 108 2603)

private theorem l4065 (k : Nat) : ((v k 648 2604) = 2) → ((v k 648 2603) ≠ 1) → ((v k 324 1302) ≠ 1) → ((v k 216 868) ≠ 1) → False := m23y21 (v k 648 2603) (v k 324 1302) (v k 216 868) (eqAt k 108 2603)

private theorem l4070 (k : Nat) : ((v k 648 2604) = 3) → ((v k 648 2603) ≠ 1) → ((v k 324 1302) ≠ 1) → ((v k 216 868) ≠ 1) → False := m23y31 (v k 648 2603) (v k 324 1302) (v k 216 868) (eqAt k 108 2603)

private theorem l4071 (k : Nat) : ((v k 648 2604) = 3) → ((v k 648 2603) ≠ 2) → ((v k 324 1302) ≠ 2) → ((v k 216 868) ≠ 2) → False := m23y32 (v k 648 2603) (v k 324 1302) (v k 216 868) (eqAt k 108 2603)

private theorem l4074 (k : Nat) : ((v k 648 2610) = 0) → ((v k 216 870) = 0) → False := m23x02 (v k 648 2609) (v k 324 1305) (v k 216 870) (eqAt k 108 2609)

private theorem l4092 (k : Nat) : ((v k 648 2611) = 1) → ((v k 648 2610) ≠ 0) → False := money10 (v k 648 2610) (eqAt k 108 2610)

private theorem l4094 (k : Nat) : ((v k 648 2611) = 2) → ((v k 648 2610) ≠ 0) → False := money20 (v k 648 2610) (eqAt k 108 2610)

private theorem l4097 (k : Nat) : ((v k 648 2611) = 3) → ((v k 648 2610) ≠ 0) → False := money30 (v k 648 2610) (eqAt k 108 2610)

private theorem l4099 (k : Nat) : ((v k 648 2611) = 3) → ((v k 648 2610) ≠ 2) → False := money32 (v k 648 2610) (eqAt k 108 2610)

private theorem l4100 (k : Nat) : ((v k 648 2612) = 0) → ((v k 648 2611) = 0) → False := m2x00 (v k 648 2611) (v k 324 1306) (eqAt k 108 2611)

private theorem l4117 (k : Nat) : ((v k 648 2613) = 1) → ((v k 216 871) = 1) → False := m3x11 (v k 648 2612) (v k 216 871) (eqAt k 108 2612)

private theorem l4121 (k : Nat) : ((v k 648 2613) = 2) → ((v k 648 2612) ≠ 0) → ((v k 216 871) ≠ 0) → False := m3y20 (v k 648 2612) (v k 216 871) (eqAt k 108 2612)

private theorem l4125 (k : Nat) : ((v k 648 2613) = 3) → ((v k 648 2612) ≠ 0) → ((v k 216 871) ≠ 0) → False := m3y30 (v k 648 2612) (v k 216 871) (eqAt k 108 2612)

private theorem l4129 (k : Nat) : ((v k 1296 5049) = 0) → ((v k 432 1683) = 0) → False := m3x01 (v k 1296 5048) (v k 432 1683) (eqAt k 216 5048)

private theorem l4146 (k : Nat) : ((v k 1296 5050) = 1) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y10 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l4149 (k : Nat) : ((v k 1296 5050) = 2) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y20 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l4153 (k : Nat) : ((v k 1296 5050) = 3) → ((v k 1296 5049) ≠ 0) → ((v k 648 2525) ≠ 0) → False := m2y30 (v k 1296 5049) (v k 648 2525) (eqAt k 216 5049)

private theorem l4156 (k : Nat) : ((v k 1296 5051) = 0) → ((v k 1296 5050) = 0) → False := monex00 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4161 (k : Nat) : ((v k 1296 5051) = 2) → ((v k 1296 5050) ≠ 1) → False := money21 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4163 (k : Nat) : ((v k 1296 5051) = 3) → ((v k 1296 5050) ≠ 0) → False := money30 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4165 (k : Nat) : ((v k 1296 5051) = 3) → ((v k 1296 5050) ≠ 2) → False := money32 (v k 1296 5050) (eqAt k 216 5050)

private theorem l4167 (k : Nat) : ((v k 1296 5052) = 0) → ((v k 648 2526) = 0) → False := m23x01 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l4169 (k : Nat) : ((v k 1296 5052) = 1) → ((v k 1296 5051) = 1) → False := m23x10 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l4175 (k : Nat) : ((v k 1296 5052) = 2) → ((v k 432 1684) = 2) → False := m23x22 (v k 1296 5051) (v k 648 2526) (v k 432 1684) (eqAt k 216 5051)

private theorem l4185 (k : Nat) : ((v k 1296 5055) = 0) → ((v k 432 1685) = 0) → False := m3x01 (v k 1296 5054) (v k 432 1685) (eqAt k 216 5054)

private theorem l4202 (k : Nat) : ((v k 1296 5056) = 1) → ((v k 1296 5055) ≠ 0) → ((v k 648 2528) ≠ 0) → False := m2y10 (v k 1296 5055) (v k 648 2528) (eqAt k 216 5055)

private theorem l4205 (k : Nat) : ((v k 1296 5056) = 2) → ((v k 1296 5055) ≠ 0) → ((v k 648 2528) ≠ 0) → False := m2y20 (v k 1296 5055) (v k 648 2528) (eqAt k 216 5055)

private theorem l4209 (k : Nat) : ((v k 1296 5056) = 3) → ((v k 1296 5055) ≠ 0) → ((v k 648 2528) ≠ 0) → False := m2y30 (v k 1296 5055) (v k 648 2528) (eqAt k 216 5055)

private theorem l4212 (k : Nat) : ((v k 1296 5057) = 0) → ((v k 1296 5056) = 0) → False := monex00 (v k 1296 5056) (eqAt k 216 5056)

private theorem l4217 (k : Nat) : ((v k 1296 5057) = 2) → ((v k 1296 5056) ≠ 1) → False := money21 (v k 1296 5056) (eqAt k 216 5056)

private theorem l4219 (k : Nat) : ((v k 1296 5057) = 3) → ((v k 1296 5056) ≠ 0) → False := money30 (v k 1296 5056) (eqAt k 216 5056)

private theorem l4221 (k : Nat) : ((v k 1296 5057) = 3) → ((v k 1296 5056) ≠ 2) → False := money32 (v k 1296 5056) (eqAt k 216 5056)

private theorem l4223 (k : Nat) : ((v k 1296 5058) = 0) → ((v k 648 2529) = 0) → False := m23x01 (v k 1296 5057) (v k 648 2529) (v k 432 1686) (eqAt k 216 5057)

private theorem l4225 (k : Nat) : ((v k 1296 5058) = 1) → ((v k 1296 5057) = 1) → False := m23x10 (v k 1296 5057) (v k 648 2529) (v k 432 1686) (eqAt k 216 5057)

private theorem l4231 (k : Nat) : ((v k 1296 5058) = 2) → ((v k 432 1686) = 2) → False := m23x22 (v k 1296 5057) (v k 648 2529) (v k 432 1686) (eqAt k 216 5057)

private theorem l4241 (k : Nat) : ((v k 1296 5097) = 0) → ((v k 432 1699) = 0) → False := m3x01 (v k 1296 5096) (v k 432 1699) (eqAt k 216 5096)

private theorem l4257 (k : Nat) : ((v k 1296 5098) = 1) → ((v k 648 2549) = 1) → False := m2x11 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4258 (k : Nat) : ((v k 1296 5098) = 1) → ((v k 1296 5097) ≠ 0) → ((v k 648 2549) ≠ 0) → False := m2y10 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4261 (k : Nat) : ((v k 1296 5098) = 2) → ((v k 1296 5097) ≠ 0) → ((v k 648 2549) ≠ 0) → False := m2y20 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4265 (k : Nat) : ((v k 1296 5098) = 3) → ((v k 1296 5097) ≠ 0) → ((v k 648 2549) ≠ 0) → False := m2y30 (v k 1296 5097) (v k 648 2549) (eqAt k 216 5097)

private theorem l4268 (k : Nat) : ((v k 1296 5099) = 0) → ((v k 1296 5098) = 0) → False := monex00 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4273 (k : Nat) : ((v k 1296 5099) = 2) → ((v k 1296 5098) ≠ 1) → False := money21 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4275 (k : Nat) : ((v k 1296 5099) = 3) → ((v k 1296 5098) ≠ 0) → False := money30 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4277 (k : Nat) : ((v k 1296 5099) = 3) → ((v k 1296 5098) ≠ 2) → False := money32 (v k 1296 5098) (eqAt k 216 5098)

private theorem l4279 (k : Nat) : ((v k 1296 5100) = 0) → ((v k 648 2550) = 0) → False := m23x01 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4281 (k : Nat) : ((v k 1296 5100) = 1) → ((v k 1296 5099) = 1) → False := m23x10 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4287 (k : Nat) : ((v k 1296 5100) = 2) → ((v k 432 1700) = 2) → False := m23x22 (v k 1296 5099) (v k 648 2550) (v k 432 1700) (eqAt k 216 5099)

private theorem l4297 (k : Nat) : ((v k 1296 5115) = 0) → ((v k 432 1705) = 0) → False := m3x01 (v k 1296 5114) (v k 432 1705) (eqAt k 216 5114)

private theorem l4314 (k : Nat) : ((v k 1296 5116) = 1) → ((v k 1296 5115) ≠ 0) → ((v k 648 2558) ≠ 0) → False := m2y10 (v k 1296 5115) (v k 648 2558) (eqAt k 216 5115)

private theorem l4317 (k : Nat) : ((v k 1296 5116) = 2) → ((v k 1296 5115) ≠ 0) → ((v k 648 2558) ≠ 0) → False := m2y20 (v k 1296 5115) (v k 648 2558) (eqAt k 216 5115)

private theorem l4321 (k : Nat) : ((v k 1296 5116) = 3) → ((v k 1296 5115) ≠ 0) → ((v k 648 2558) ≠ 0) → False := m2y30 (v k 1296 5115) (v k 648 2558) (eqAt k 216 5115)

private theorem l4324 (k : Nat) : ((v k 1296 5117) = 0) → ((v k 1296 5116) = 0) → False := monex00 (v k 1296 5116) (eqAt k 216 5116)

private theorem l4329 (k : Nat) : ((v k 1296 5117) = 2) → ((v k 1296 5116) ≠ 1) → False := money21 (v k 1296 5116) (eqAt k 216 5116)

private theorem l4332 (k : Nat) : ((v k 1296 5117) = 3) → ((v k 1296 5116) ≠ 1) → False := money31 (v k 1296 5116) (eqAt k 216 5116)

private theorem l4335 (k : Nat) : ((v k 1296 5118) = 0) → ((v k 648 2559) = 0) → False := m23x01 (v k 1296 5117) (v k 648 2559) (v k 432 1706) (eqAt k 216 5117)

private theorem l4337 (k : Nat) : ((v k 1296 5118) = 1) → ((v k 1296 5117) = 1) → False := m23x10 (v k 1296 5117) (v k 648 2559) (v k 432 1706) (eqAt k 216 5117)

private theorem l4339 (k : Nat) : ((v k 1296 5118) = 1) → ((v k 432 1706) = 1) → False := m23x12 (v k 1296 5117) (v k 648 2559) (v k 432 1706) (eqAt k 216 5117)

private theorem l4342 (k : Nat) : ((v k 1296 5118) = 2) → ((v k 648 2559) = 2) → False := m23x21 (v k 1296 5117) (v k 648 2559) (v k 432 1706) (eqAt k 216 5117)

private theorem l4343 (k : Nat) : ((v k 1296 5118) = 2) → ((v k 432 1706) = 2) → False := m23x22 (v k 1296 5117) (v k 648 2559) (v k 432 1706) (eqAt k 216 5117)

private theorem l4344 (k : Nat) : ((v k 1296 5118) = 2) → ((v k 1296 5117) ≠ 0) → ((v k 648 2559) ≠ 0) → ((v k 432 1706) ≠ 0) → False := m23y20 (v k 1296 5117) (v k 648 2559) (v k 432 1706) (eqAt k 216 5117)

private theorem l4352 (k : Nat) : ((v k 1296 5119) = 0) → ((v k 1296 5118) = 0) → False := monex00 (v k 1296 5118) (eqAt k 216 5118)

private theorem l4354 (k : Nat) : ((v k 1296 5119) = 1) → ((v k 1296 5118) ≠ 0) → False := money10 (v k 1296 5118) (eqAt k 216 5118)

private theorem l4356 (k : Nat) : ((v k 1296 5119) = 2) → ((v k 1296 5118) ≠ 0) → False := money20 (v k 1296 5118) (eqAt k 216 5118)

private theorem l4357 (k : Nat) : ((v k 1296 5119) = 2) → ((v k 1296 5118) ≠ 1) → False := money21 (v k 1296 5118) (eqAt k 216 5118)

private theorem l4359 (k : Nat) : ((v k 1296 5119) = 3) → ((v k 1296 5118) ≠ 0) → False := money30 (v k 1296 5118) (eqAt k 216 5118)

private theorem l4362 (k : Nat) : ((v k 1296 5120) = 0) → ((v k 1296 5119) = 0) → False := m2x00 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4363 (k : Nat) : ((v k 1296 5120) = 0) → ((v k 648 2560) = 0) → False := m2x01 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4365 (k : Nat) : ((v k 1296 5120) = 1) → ((v k 648 2560) = 1) → False := m2x11 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4366 (k : Nat) : ((v k 1296 5120) = 1) → ((v k 1296 5119) ≠ 0) → ((v k 648 2560) ≠ 0) → False := m2y10 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4368 (k : Nat) : ((v k 1296 5120) = 2) → ((v k 648 2560) = 2) → False := m2x21 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4369 (k : Nat) : ((v k 1296 5120) = 2) → ((v k 1296 5119) ≠ 0) → ((v k 648 2560) ≠ 0) → False := m2y20 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4370 (k : Nat) : ((v k 1296 5120) = 2) → ((v k 1296 5119) ≠ 1) → ((v k 648 2560) ≠ 1) → False := m2y21 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4373 (k : Nat) : ((v k 1296 5120) = 3) → ((v k 1296 5119) ≠ 0) → ((v k 648 2560) ≠ 0) → False := m2y30 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4374 (k : Nat) : ((v k 1296 5120) = 3) → ((v k 1296 5119) ≠ 1) → ((v k 648 2560) ≠ 1) → False := m2y31 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4375 (k : Nat) : ((v k 1296 5120) = 3) → ((v k 1296 5119) ≠ 2) → ((v k 648 2560) ≠ 2) → False := m2y32 (v k 1296 5119) (v k 648 2560) (eqAt k 216 5119)

private theorem l4377 (k : Nat) : ((v k 1296 5121) = 0) → ((v k 432 1707) = 0) → False := m3x01 (v k 1296 5120) (v k 432 1707) (eqAt k 216 5120)

private theorem l4378 (k : Nat) : ((v k 1296 5121) = 1) → ((v k 1296 5120) = 1) → False := m3x10 (v k 1296 5120) (v k 432 1707) (eqAt k 216 5120)

private theorem l4380 (k : Nat) : ((v k 1296 5121) = 1) → ((v k 1296 5120) ≠ 0) → ((v k 432 1707) ≠ 0) → False := m3y10 (v k 1296 5120) (v k 432 1707) (eqAt k 216 5120)

private theorem l4383 (k : Nat) : ((v k 1296 5121) = 2) → ((v k 1296 5120) ≠ 0) → ((v k 432 1707) ≠ 0) → False := m3y20 (v k 1296 5120) (v k 432 1707) (eqAt k 216 5120)

private theorem l4387 (k : Nat) : ((v k 1296 5121) = 3) → ((v k 1296 5120) ≠ 0) → ((v k 432 1707) ≠ 0) → False := m3y30 (v k 1296 5120) (v k 432 1707) (eqAt k 216 5120)

private theorem l4390 (k : Nat) : ((v k 1296 5122) = 0) → ((v k 1296 5121) = 0) → False := m2x00 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4391 (k : Nat) : ((v k 1296 5122) = 0) → ((v k 648 2561) = 0) → False := m2x01 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4393 (k : Nat) : ((v k 1296 5122) = 1) → ((v k 648 2561) = 1) → False := m2x11 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4394 (k : Nat) : ((v k 1296 5122) = 1) → ((v k 1296 5121) ≠ 0) → ((v k 648 2561) ≠ 0) → False := m2y10 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4395 (k : Nat) : ((v k 1296 5122) = 2) → ((v k 1296 5121) = 2) → False := m2x20 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4396 (k : Nat) : ((v k 1296 5122) = 2) → ((v k 648 2561) = 2) → False := m2x21 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4397 (k : Nat) : ((v k 1296 5122) = 2) → ((v k 1296 5121) ≠ 0) → ((v k 648 2561) ≠ 0) → False := m2y20 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4398 (k : Nat) : ((v k 1296 5122) = 2) → ((v k 1296 5121) ≠ 1) → ((v k 648 2561) ≠ 1) → False := m2y21 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4401 (k : Nat) : ((v k 1296 5122) = 3) → ((v k 1296 5121) ≠ 0) → ((v k 648 2561) ≠ 0) → False := m2y30 (v k 1296 5121) (v k 648 2561) (eqAt k 216 5121)

private theorem l4404 (k : Nat) : ((v k 1296 5123) = 0) → ((v k 1296 5122) = 0) → False := monex00 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4406 (k : Nat) : ((v k 1296 5123) = 1) → ((v k 1296 5122) ≠ 0) → False := money10 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4409 (k : Nat) : ((v k 1296 5123) = 2) → ((v k 1296 5122) ≠ 1) → False := money21 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4411 (k : Nat) : ((v k 1296 5123) = 3) → ((v k 1296 5122) ≠ 0) → False := money30 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4413 (k : Nat) : ((v k 1296 5123) = 3) → ((v k 1296 5122) ≠ 2) → False := money32 (v k 1296 5122) (eqAt k 216 5122)

private theorem l4415 (k : Nat) : ((v k 1296 5124) = 0) → ((v k 648 2562) = 0) → False := m23x01 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4417 (k : Nat) : ((v k 1296 5124) = 1) → ((v k 1296 5123) = 1) → False := m23x10 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4421 (k : Nat) : ((v k 1296 5124) = 2) → ((v k 1296 5123) = 2) → False := m23x20 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4422 (k : Nat) : ((v k 1296 5124) = 2) → ((v k 648 2562) = 2) → False := m23x21 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4423 (k : Nat) : ((v k 1296 5124) = 2) → ((v k 432 1708) = 2) → False := m23x22 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4424 (k : Nat) : ((v k 1296 5124) = 2) → ((v k 1296 5123) ≠ 0) → ((v k 648 2562) ≠ 0) → ((v k 432 1708) ≠ 0) → False := m23y20 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4425 (k : Nat) : ((v k 1296 5124) = 2) → ((v k 1296 5123) ≠ 1) → ((v k 648 2562) ≠ 1) → ((v k 432 1708) ≠ 1) → False := m23y21 (v k 1296 5123) (v k 648 2562) (v k 432 1708) (eqAt k 216 5123)

private theorem l4433 (k : Nat) : ((v k 1296 5145) = 0) → ((v k 432 1715) = 0) → False := m3x01 (v k 1296 5144) (v k 432 1715) (eqAt k 216 5144)

private theorem l4450 (k : Nat) : ((v k 1296 5146) = 1) → ((v k 1296 5145) ≠ 0) → ((v k 648 2573) ≠ 0) → False := m2y10 (v k 1296 5145) (v k 648 2573) (eqAt k 216 5145)

private theorem l4453 (k : Nat) : ((v k 1296 5146) = 2) → ((v k 1296 5145) ≠ 0) → ((v k 648 2573) ≠ 0) → False := m2y20 (v k 1296 5145) (v k 648 2573) (eqAt k 216 5145)

private theorem l4457 (k : Nat) : ((v k 1296 5146) = 3) → ((v k 1296 5145) ≠ 0) → ((v k 648 2573) ≠ 0) → False := m2y30 (v k 1296 5145) (v k 648 2573) (eqAt k 216 5145)

private theorem l4460 (k : Nat) : ((v k 1296 5147) = 0) → ((v k 1296 5146) = 0) → False := monex00 (v k 1296 5146) (eqAt k 216 5146)

private theorem l4465 (k : Nat) : ((v k 1296 5147) = 2) → ((v k 1296 5146) ≠ 1) → False := money21 (v k 1296 5146) (eqAt k 216 5146)

private theorem l4467 (k : Nat) : ((v k 1296 5147) = 3) → ((v k 1296 5146) ≠ 0) → False := money30 (v k 1296 5146) (eqAt k 216 5146)

private theorem l4469 (k : Nat) : ((v k 1296 5147) = 3) → ((v k 1296 5146) ≠ 2) → False := money32 (v k 1296 5146) (eqAt k 216 5146)

private theorem l4471 (k : Nat) : ((v k 1296 5148) = 0) → ((v k 648 2574) = 0) → False := m23x01 (v k 1296 5147) (v k 648 2574) (v k 432 1716) (eqAt k 216 5147)

private theorem l4473 (k : Nat) : ((v k 1296 5148) = 1) → ((v k 1296 5147) = 1) → False := m23x10 (v k 1296 5147) (v k 648 2574) (v k 432 1716) (eqAt k 216 5147)

private theorem l4479 (k : Nat) : ((v k 1296 5148) = 2) → ((v k 432 1716) = 2) → False := m23x22 (v k 1296 5147) (v k 648 2574) (v k 432 1716) (eqAt k 216 5147)

private theorem l4489 (k : Nat) : ((v k 1296 5206) = 0) → ((v k 648 2603) = 0) → False := m2x01 (v k 1296 5205) (v k 648 2603) (eqAt k 216 5205)

private theorem l4504 (k : Nat) : ((v k 1296 5207) = 1) → ((v k 1296 5206) ≠ 0) → False := money10 (v k 1296 5206) (eqAt k 216 5206)

private theorem l4506 (k : Nat) : ((v k 1296 5207) = 2) → ((v k 1296 5206) ≠ 0) → False := money20 (v k 1296 5206) (eqAt k 216 5206)

private theorem l4509 (k : Nat) : ((v k 1296 5207) = 3) → ((v k 1296 5206) ≠ 0) → False := money30 (v k 1296 5206) (eqAt k 216 5206)

private theorem l4511 (k : Nat) : ((v k 1296 5207) = 3) → ((v k 1296 5206) ≠ 2) → False := money32 (v k 1296 5206) (eqAt k 216 5206)

private theorem l4512 (k : Nat) : ((v k 1296 5208) = 0) → ((v k 1296 5207) = 0) → False := m23x00 (v k 1296 5207) (v k 648 2604) (v k 432 1736) (eqAt k 216 5207)

private theorem l4516 (k : Nat) : ((v k 1296 5208) = 1) → ((v k 648 2604) = 1) → False := m23x11 (v k 1296 5207) (v k 648 2604) (v k 432 1736) (eqAt k 216 5207)

private theorem l4521 (k : Nat) : ((v k 1296 5208) = 2) → ((v k 432 1736) = 2) → False := m23x22 (v k 1296 5207) (v k 648 2604) (v k 432 1736) (eqAt k 216 5207)

private theorem l4531 (k : Nat) : ((v k 1296 5223) = 0) → ((v k 432 1741) = 0) → False := m3x01 (v k 1296 5222) (v k 432 1741) (eqAt k 216 5222)

private theorem l4548 (k : Nat) : ((v k 1296 5224) = 1) → ((v k 1296 5223) ≠ 0) → ((v k 648 2612) ≠ 0) → False := m2y10 (v k 1296 5223) (v k 648 2612) (eqAt k 216 5223)

private theorem l4551 (k : Nat) : ((v k 1296 5224) = 2) → ((v k 1296 5223) ≠ 0) → ((v k 648 2612) ≠ 0) → False := m2y20 (v k 1296 5223) (v k 648 2612) (eqAt k 216 5223)

private theorem l4555 (k : Nat) : ((v k 1296 5224) = 3) → ((v k 1296 5223) ≠ 0) → ((v k 648 2612) ≠ 0) → False := m2y30 (v k 1296 5223) (v k 648 2612) (eqAt k 216 5223)

private theorem l4558 (k : Nat) : ((v k 1296 5225) = 0) → ((v k 1296 5224) = 0) → False := monex00 (v k 1296 5224) (eqAt k 216 5224)

private theorem l4563 (k : Nat) : ((v k 1296 5225) = 2) → ((v k 1296 5224) ≠ 1) → False := money21 (v k 1296 5224) (eqAt k 216 5224)

private theorem l4565 (k : Nat) : ((v k 1296 5225) = 3) → ((v k 1296 5224) ≠ 0) → False := money30 (v k 1296 5224) (eqAt k 216 5224)

private theorem l4567 (k : Nat) : ((v k 1296 5225) = 3) → ((v k 1296 5224) ≠ 2) → False := money32 (v k 1296 5224) (eqAt k 216 5224)

private theorem l4569 (k : Nat) : ((v k 1296 5226) = 0) → ((v k 648 2613) = 0) → False := m23x01 (v k 1296 5225) (v k 648 2613) (v k 432 1742) (eqAt k 216 5225)

private theorem l4571 (k : Nat) : ((v k 1296 5226) = 1) → ((v k 1296 5225) = 1) → False := m23x10 (v k 1296 5225) (v k 648 2613) (v k 432 1742) (eqAt k 216 5225)

private theorem l4577 (k : Nat) : ((v k 1296 5226) = 2) → ((v k 432 1742) = 2) → False := m23x22 (v k 1296 5225) (v k 648 2613) (v k 432 1742) (eqAt k 216 5225)

private theorem l4586 (k : Nat) (h : Excluded k) : ((v k 1296 5052) = 3) → False := h.1

private theorem l4587 (k : Nat) (h : Excluded k) : ((v k 1296 5058) = 3) → False := h.2.1

private theorem l4588 (k : Nat) (h : Excluded k) : ((v k 1296 5100) = 3) → False := h.2.2.1

private theorem l4589 (k : Nat) (h : Excluded k) : ((v k 1296 5118) = 3) → False := h.2.2.2.1

private theorem l4590 (k : Nat) (h : Excluded k) : ((v k 1296 5124) = 3) → False := h.2.2.2.2.1

private theorem l4591 (k : Nat) (h : Excluded k) : ((v k 1296 5148) = 3) → False := h.2.2.2.2.2.1

private theorem l4592 (k : Nat) (h : Excluded k) : ((v k 1296 5208) = 3) → False := h.2.2.2.2.2.2.1

private theorem l4593 (k : Nat) (h : Excluded k) : ((v k 1296 5226) = 3) → False := h.2.2.2.2.2.2.2

private theorem l4594 (k : Nat) : ((v k 1296 5225) = 3) → False := by
    intro a0
    have s4565 : (v k 1296 5224) = 0 := Classical.byContradiction (fun hw => l4565 k a0 hw)
    have s4567 : (v k 1296 5224) = 2 := Classical.byContradiction (fun hw => l4567 k a0 hw)
    exact l1851 k s4565 s4567

private theorem l4597 (k : Nat) : ((v k 1296 5207) = 3) → False := by
    intro a0
    have s4509 : (v k 1296 5206) = 0 := Classical.byContradiction (fun hw => l4509 k a0 hw)
    have s4511 : (v k 1296 5206) = 2 := Classical.byContradiction (fun hw => l4511 k a0 hw)
    exact l1816 k s4509 s4511

private theorem l4599 (k : Nat) : ((v k 1296 5147) = 3) → False := by
    intro a0
    have s4467 : (v k 1296 5146) = 0 := Classical.byContradiction (fun hw => l4467 k a0 hw)
    have s4469 : (v k 1296 5146) = 2 := Classical.byContradiction (fun hw => l4469 k a0 hw)
    exact l1788 k s4467 s4469

private theorem l4601 (k : Nat) : ((v k 1296 5123) = 3) → False := by
    intro a0
    have s4411 : (v k 1296 5122) = 0 := Classical.byContradiction (fun hw => l4411 k a0 hw)
    have s4413 : (v k 1296 5122) = 2 := Classical.byContradiction (fun hw => l4413 k a0 hw)
    exact l1753 k s4411 s4413

private theorem l4602 (k : Nat) : ((v k 1296 5121) = 3) → ((v k 1296 5122) = 2) → False := by
    intro a0 a1
    have s1747 : (v k 1296 5121) ≠ 0 := (fun hw => l1747 k hw a0)
    have s1749 : (v k 1296 5121) ≠ 1 := (fun hw => l1749 k hw a0)
    have s4397 : (v k 648 2561) = 0 := Classical.byContradiction (fun hw => l4397 k a1 s1747 hw)
    have s4398 : (v k 648 2561) = 1 := Classical.byContradiction (fun hw => l4398 k a1 s1749 hw)
    exact l1465 k s4397 s4398

private theorem l4603 (k : Nat) : ((v k 1296 5121) ≠ 1) → ((v k 1296 5122) = 2) → ((v k 1296 5123) ≠ 1) → ((v k 1296 5124) = 2) → False := by
    intro a0 a1 a2 a3
    have s4602 : (v k 1296 5121) ≠ 3 := (fun hw => l4602 k hw a1)
    have s4396 : (v k 648 2561) ≠ 2 := (fun hw => l4396 k a1 hw)
    have s4395 : (v k 1296 5121) ≠ 2 := (fun hw => l4395 k a1 hw)
    have s4422 : (v k 648 2562) ≠ 2 := (fun hw => l4422 k a3 hw)
    have s1744 : (v k 1296 5121) = 0 := Classical.byContradiction (fun hw => l1744 k hw a0 s4395 s4602)
    have s4398 : (v k 648 2561) = 1 := Classical.byContradiction (fun hw => l4398 k a1 a0 hw)
    have s4377 : (v k 432 1707) ≠ 0 := (fun hw => l4377 k s1744 hw)
    have s3920 : (v k 648 2560) = 0 := Classical.byContradiction (fun hw => l3920 k s4398 hw)
    have s3931 : (v k 648 2562) ≠ 1 := (fun hw => l3931 k hw s4398)
    have s3905 : (v k 324 1280) ≠ 0 := (fun hw => l3905 k s3920 hw)
    have s4425 : (v k 432 1708) = 1 := Classical.byContradiction (fun hw => l4425 k a3 a2 s3931 hw)
    have s3524 : (v k 216 854) = 0 := Classical.byContradiction (fun hw => l3524 k s4425 s4377 hw)
    have s829 : (v k 216 854) ≠ 2 := (fun hw => l829 k s3524 hw)
    have s2899 : (v k 108 427) ≠ 0 := (fun hw => l2899 k s3524 hw)
    have s3930 : (v k 648 2562) ≠ 0 := (fun hw => l3930 k hw s3524)
    have s3233 : (v k 324 1281) ≠ 2 := (fun hw => l3233 k hw s3905 s2899)
    have s1471 : (v k 648 2562) = 3 := Classical.byContradiction (fun hw => l1471 k s3930 s3931 s4422 hw)
    exact l3945 k s1471 s4396 s3233 s829

private theorem l4604 (k : Nat) (h : Excluded k) : ((v k 648 2562) = 3) → ((v k 1296 5122) = 2) → ((v k 1296 5123) ≠ 1) → ((v k 1296 5124) = 2) → False := by
    intro a0 a1 a2 a3
    have s4589 : (v k 1296 5118) ≠ 3 := (fun hw => l4589 k h hw)
    have s4603 : (v k 1296 5121) = 1 := Classical.byContradiction (fun hw => l4603 k hw a1 a2 a3)
    have s1745 : (v k 1296 5121) ≠ 0 := (fun hw => l1745 k hw s4603)
    have s4397 : (v k 648 2561) = 0 := Classical.byContradiction (fun hw => l4397 k a1 s1745 hw)
    have s1465 : (v k 648 2561) ≠ 1 := (fun hw => l1465 k s4397 hw)
    have s4396 : (v k 648 2561) ≠ 2 := (fun hw => l4396 k a1 hw)
    have s1476 : (v k 648 2562) ≠ 1 := (fun hw => l1476 k hw a0)
    have s4425 : (v k 432 1708) = 1 := Classical.byContradiction (fun hw => l4425 k a3 a2 s1476 hw)
    have s3523 : (v k 216 854) ≠ 1 := (fun hw => l3523 k s4425 hw)
    have s3944 : (v k 324 1281) = 1 := Classical.byContradiction (fun hw => l3944 k a0 s1465 hw s3523)
    have s1027 : (v k 324 1281) ≠ 2 := (fun hw => l1027 k s3944 hw)
    have s3229 : (v k 108 427) ≠ 1 := (fun hw => l3229 k s3944 hw)
    have s3945 : (v k 216 854) = 2 := Classical.byContradiction (fun hw => l3945 k a0 s4396 s1027 hw)
    have s829 : (v k 216 854) ≠ 0 := (fun hw => l829 k hw s3945)
    have s2903 : (v k 216 853) ≠ 2 := (fun hw => l2903 k s3945 hw)
    have s2906 : (v k 216 853) = 1 := Classical.byContradiction (fun hw => l2906 k s3945 hw s3229)
    have s3524 : (v k 432 1707) = 0 := Classical.byContradiction (fun hw => l3524 k s4425 hw s829)
    have s821 : (v k 216 853) ≠ 0 := (fun hw => l821 k hw s2906)
    have s2890 : (v k 216 852) = 0 := Classical.byContradiction (fun hw => l2890 k s2906 hw)
    have s3495 : (v k 432 1706) ≠ 1 := (fun hw => l3495 k hw s2906)
    have s3893 : (v k 648 2559) ≠ 1 := (fun hw => l3893 k hw s2906)
    have s3506 : (v k 432 1706) ≠ 0 := (fun hw => l3506 k s3524 hw)
    have s3465 : (v k 432 1704) ≠ 0 := (fun hw => l3465 k hw s2890)
    have s3850 : (v k 648 2556) ≠ 0 := (fun hw => l3850 k hw s2890)
    have s3484 : (v k 432 1705) ≠ 1 := (fun hw => l3484 k hw s3465)
    have s3486 : (v k 432 1705) ≠ 2 := (fun hw => l3486 k hw s3465)
    have s3489 : (v k 432 1705) ≠ 3 := (fun hw => l3489 k hw s3465)
    have s3868 : (v k 648 2557) ≠ 1 := (fun hw => l3868 k hw s3850)
    have s3870 : (v k 648 2557) ≠ 2 := (fun hw => l3870 k hw s3850)
    have s3873 : (v k 648 2557) ≠ 3 := (fun hw => l3873 k hw s3850)
    have s1198 : (v k 432 1705) = 0 := Classical.byContradiction (fun hw => l1198 k hw s3484 s3486 s3489)
    have s3505 : (v k 432 1706) ≠ 3 := (fun hw => l3505 k hw s3486 s2903)
    have s1436 : (v k 648 2557) = 0 := Classical.byContradiction (fun hw => l1436 k hw s3868 s3870 s3873)
    have s4297 : (v k 1296 5115) ≠ 0 := (fun hw => l4297 k hw s1198)
    have s1205 : (v k 432 1706) = 2 := Classical.byContradiction (fun hw => l1205 k s3506 s3495 hw s3505)
    have s3876 : (v k 648 2558) ≠ 0 := (fun hw => l3876 k hw s1436)
    have s4314 : (v k 1296 5116) ≠ 1 := (fun hw => l4314 k hw s4297 s3876)
    have s4317 : (v k 1296 5116) ≠ 2 := (fun hw => l4317 k hw s4297 s3876)
    have s4321 : (v k 1296 5116) ≠ 3 := (fun hw => l4321 k hw s4297 s3876)
    have s4343 : (v k 1296 5118) ≠ 2 := (fun hw => l4343 k hw s1205)
    have s3897 : (v k 648 2559) ≠ 2 := (fun hw => l3897 k hw s3876 s821)
    have s3901 : (v k 648 2559) ≠ 3 := (fun hw => l3901 k hw s3876 s821)
    have s1709 : (v k 1296 5116) = 0 := Classical.byContradiction (fun hw => l1709 k hw s4314 s4317 s4321)
    have s4329 : (v k 1296 5117) ≠ 2 := (fun hw => l4329 k hw s4314)
    have s4332 : (v k 1296 5117) ≠ 3 := (fun hw => l4332 k hw s4314)
    have s1450 : (v k 648 2559) = 0 := Classical.byContradiction (fun hw => l1450 k hw s3893 s3897 s3901)
    have s4324 : (v k 1296 5117) ≠ 0 := (fun hw => l4324 k hw s1709)
    have s4335 : (v k 1296 5118) ≠ 0 := (fun hw => l4335 k hw s1450)
    have s1716 : (v k 1296 5117) = 1 := Classical.byContradiction (fun hw => l1716 k s4324 hw s4329 s4332)
    have s1723 : (v k 1296 5118) = 1 := Classical.byContradiction (fun hw => l1723 k s4335 hw s4343 s4589)
    exact l4337 k s1723 s1716

private theorem l4605 (k : Nat) : ((v k 648 2558) = 0) → ((v k 648 2558) ≠ 1) → ((v k 648 2559) ≠ 1) → ((v k 216 853) ≠ 2) → False := by
    intro a0 a1 a2 a3
    have s1445 : (v k 648 2558) ≠ 2 := (fun hw => l1445 k a0 hw)
    have s3876 : (v k 648 2557) ≠ 0 := (fun hw => l3876 k a0 hw)
    have s3890 : (v k 648 2559) ≠ 0 := (fun hw => l3890 k hw a0)
    have s3903 : (v k 648 2559) ≠ 3 := (fun hw => l3903 k hw s1445 a3)
    have s1450 : (v k 648 2559) = 2 := Classical.byContradiction (fun hw => l1450 k s3890 a2 hw s3903)
    have s3898 : (v k 216 853) = 1 := Classical.byContradiction (fun hw => l3898 k s1450 a1 hw)
    have s2890 : (v k 216 852) = 0 := Classical.byContradiction (fun hw => l2890 k s3898 hw)
    have s3850 : (v k 648 2556) ≠ 0 := (fun hw => l3850 k hw s2890)
    have s3868 : (v k 648 2557) ≠ 1 := (fun hw => l3868 k hw s3850)
    have s3870 : (v k 648 2557) ≠ 2 := (fun hw => l3870 k hw s3850)
    have s3873 : (v k 648 2557) ≠ 3 := (fun hw => l3873 k hw s3850)
    exact l1436 k s3876 s3868 s3870 s3873

private theorem l4606 (k : Nat) : ((v k 648 2559) = 2) → ((v k 648 2558) ≠ 0) → ((v k 648 2558) ≠ 1) → False := by
    intro a0 a1 a2
    have s3897 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l3897 k a0 a1 hw)
    have s3898 : (v k 216 853) = 1 := Classical.byContradiction (fun hw => l3898 k a0 a2 hw)
    exact l821 k s3897 s3898

private theorem l4610 (k : Nat) : ((v k 648 2558) = 0) → ((v k 648 2559) ≠ 1) → ((v k 216 853) ≠ 2) → False := by
    intro a0 a1 a2
    have s1444 : (v k 648 2558) ≠ 1 := (fun hw => l1444 k a0 hw)
    exact l4605 k a0 s1444 a1 a2

private theorem l4611 (k : Nat) : ((v k 1296 5115) ≠ 0) → ((v k 1296 5116) ≠ 0) → ((v k 648 2558) ≠ 0) → ((v k 1296 5116) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s4317 : (v k 1296 5116) ≠ 2 := (fun hw => l4317 k hw a0 a2)
    have s4321 : (v k 1296 5116) ≠ 3 := (fun hw => l4321 k hw a0 a2)
    exact l1709 k a1 a3 s4317 s4321

private theorem l4615 (k : Nat) : ((v k 648 2558) = 1) → ((v k 648 2559) ≠ 1) → ((v k 648 2558) ≠ 0) → ((v k 648 2559) ≠ 0) → ((v k 216 854) = 2) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s2903 : (v k 216 853) ≠ 2 := (fun hw => l2903 k a4 hw)
    have s1447 : (v k 648 2558) ≠ 2 := (fun hw => l1447 k a0 hw)
    have s3879 : (v k 324 1279) ≠ 1 := (fun hw => l3879 k a0 hw)
    have s3903 : (v k 648 2559) ≠ 3 := (fun hw => l3903 k hw s1447 s2903)
    have s1450 : (v k 648 2559) = 2 := Classical.byContradiction (fun hw => l1450 k a3 a1 hw s3903)
    have s3897 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l3897 k s1450 a2 hw)
    have s3909 : (v k 648 2560) ≠ 2 := (fun hw => l3909 k hw s1450)
    have s821 : (v k 216 853) ≠ 1 := (fun hw => l821 k s3897 hw)
    have s2906 : (v k 108 427) = 1 := Classical.byContradiction (fun hw => l2906 k a4 s821 hw)
    have s2316 : (v k 108 426) = 0 := Classical.byContradiction (fun hw => l2316 k s2906 hw)
    have s3186 : (v k 324 1278) ≠ 0 := (fun hw => l3186 k hw s2316)
    have s3206 : (v k 324 1279) ≠ 2 := (fun hw => l3206 k hw s3186)
    have s3209 : (v k 324 1279) ≠ 3 := (fun hw => l3209 k hw s3186)
    have s1009 : (v k 324 1279) = 0 := Classical.byContradiction (fun hw => l1009 k hw s3879 s3206 s3209)
    have s3212 : (v k 324 1280) ≠ 0 := (fun hw => l3212 k hw s1009)
    have s3908 : (v k 648 2560) ≠ 1 := (fun hw => l3908 k hw a3 s3212)
    have s3915 : (v k 648 2560) ≠ 3 := (fun hw => l3915 k hw a3 s3212)
    exact l1457 k a5 s3908 s3909 s3915

private theorem l4616 (k : Nat) : ((v k 648 2559) ≠ 1) → ((v k 648 2558) ≠ 0) → ((v k 648 2560) ≠ 0) → ((v k 648 2559) ≠ 0) → ((v k 216 854) = 2) → False := by
    intro a0 a1 a2 a3 a4
    have s4615 : (v k 648 2558) ≠ 1 := (fun hw => l4615 k hw a0 a1 a3 a4 a2)
    have s4606 : (v k 648 2559) ≠ 2 := (fun hw => l4606 k hw a1 s4615)
    have s1450 : (v k 648 2559) = 3 := Classical.byContradiction (fun hw => l1450 k a3 a0 s4606 hw)
    have s3901 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l3901 k s1450 a1 hw)
    have s3902 : (v k 216 853) = 1 := Classical.byContradiction (fun hw => l3902 k s1450 s4615 hw)
    exact l821 k s3901 s3902

private theorem l4617 (k : Nat) : ((v k 648 2559) = 1) → ((v k 648 2559) ≠ 0) → ((v k 216 854) = 2) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3893 : (v k 216 853) ≠ 1 := (fun hw => l3893 k a0 hw)
    have s3906 : (v k 648 2560) ≠ 1 := (fun hw => l3906 k hw a0)
    have s2906 : (v k 108 427) = 1 := Classical.byContradiction (fun hw => l2906 k a2 s3893 hw)
    have s2316 : (v k 108 426) = 0 := Classical.byContradiction (fun hw => l2316 k s2906 hw)
    have s3186 : (v k 324 1278) ≠ 0 := (fun hw => l3186 k hw s2316)
    have s3204 : (v k 324 1279) ≠ 1 := (fun hw => l3204 k hw s3186)
    have s3206 : (v k 324 1279) ≠ 2 := (fun hw => l3206 k hw s3186)
    have s3209 : (v k 324 1279) ≠ 3 := (fun hw => l3209 k hw s3186)
    have s1009 : (v k 324 1279) = 0 := Classical.byContradiction (fun hw => l1009 k hw s3204 s3206 s3209)
    have s3212 : (v k 324 1280) ≠ 0 := (fun hw => l3212 k hw s1009)
    have s3911 : (v k 648 2560) ≠ 2 := (fun hw => l3911 k hw a1 s3212)
    have s3915 : (v k 648 2560) ≠ 3 := (fun hw => l3915 k hw a1 s3212)
    exact l1457 k a3 s3906 s3911 s3915

private theorem l4618 (k : Nat) : ((v k 648 2559) ≠ 0) → ((v k 216 854) = 2) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1 a2
    have s2903 : (v k 216 853) ≠ 2 := (fun hw => l2903 k a1 hw)
    have s4617 : (v k 648 2559) ≠ 1 := (fun hw => l4617 k hw a0 a1 a2)
    have s4610 : (v k 648 2558) ≠ 0 := (fun hw => l4610 k hw s4617 s2903)
    exact l4616 k s4617 s4610 a2 a0 a1

private theorem l4619 (k : Nat) : ((v k 216 854) = 2) → ((v k 324 1281) ≠ 2) → ((v k 324 1281) ≠ 1) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2904 : (v k 108 427) ≠ 2 := (fun hw => l2904 k a0 hw)
    have s4618 : (v k 648 2559) = 0 := Classical.byContradiction (fun hw => l4618 k hw a0 a3)
    have s3891 : (v k 216 853) ≠ 0 := (fun hw => l3891 k s4618 hw)
    have s2905 : (v k 108 427) = 0 := Classical.byContradiction (fun hw => l2905 k a0 s3891 hw)
    have s415 : (v k 108 427) ≠ 1 := (fun hw => l415 k s2905 hw)
    have s3227 : (v k 324 1281) ≠ 0 := (fun hw => l3227 k hw s2905)
    have s1023 : (v k 324 1281) = 3 := Classical.byContradiction (fun hw => l1023 k s3227 a2 a1 hw)
    have s3238 : (v k 324 1280) = 1 := Classical.byContradiction (fun hw => l3238 k s1023 hw s415)
    have s3239 : (v k 324 1280) = 2 := Classical.byContradiction (fun hw => l3239 k s1023 hw s2904)
    exact l1020 k s3238 s3239

private theorem l4620 (k : Nat) : ((v k 108 427) = 0) → ((v k 108 427) ≠ 1) → ((v k 216 854) ≠ 2) → ((v k 216 854) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s416 : (v k 108 427) ≠ 2 := (fun hw => l416 k a0 hw)
    have s2899 : (v k 216 854) ≠ 0 := (fun hw => l2899 k hw a0)
    have s827 : (v k 216 854) = 3 := Classical.byContradiction (fun hw => l827 k s2899 a3 a2 hw)
    have s2910 : (v k 216 853) = 1 := Classical.byContradiction (fun hw => l2910 k s827 hw a1)
    have s2911 : (v k 216 853) = 2 := Classical.byContradiction (fun hw => l2911 k s827 hw s416)
    exact l824 k s2910 s2911

private theorem l4621 (k : Nat) : ((v k 108 427) = 3) → False := by
    intro a0
    have s2321 : (v k 108 426) = 0 := Classical.byContradiction (fun hw => l2321 k a0 hw)
    have s2323 : (v k 108 426) = 2 := Classical.byContradiction (fun hw => l2323 k a0 hw)
    exact l409 k s2321 s2323

private theorem l4622 (k : Nat) : ((v k 108 427) = 2) → False := by
    intro a0
    have s2318 : (v k 108 426) = 0 := Classical.byContradiction (fun hw => l2318 k a0 hw)
    have s2319 : (v k 108 426) = 1 := Classical.byContradiction (fun hw => l2319 k a0 hw)
    exact l408 k s2318 s2319

private theorem l4623 (k : Nat) : ((v k 108 427) ≠ 1) → ((v k 216 854) ≠ 2) → ((v k 216 854) ≠ 1) → False := by
    intro a0 a1 a2
    have s4622 : (v k 108 427) ≠ 2 := (fun hw => l4622 k hw)
    have s4621 : (v k 108 427) ≠ 3 := (fun hw => l4621 k hw)
    have s4620 : (v k 108 427) ≠ 0 := (fun hw => l4620 k hw a0 a1 a2)
    exact l414 k s4620 a0 s4622 s4621

private theorem l4624 (k : Nat) : ((v k 216 854) ≠ 2) → ((v k 216 854) ≠ 1) → False := by
    intro a0 a1
    have s4622 : (v k 108 427) ≠ 2 := (fun hw => l4622 k hw)
    have s4623 : (v k 108 427) = 1 := Classical.byContradiction (fun hw => l4623 k hw a0 a1)
    have s2316 : (v k 108 426) = 0 := Classical.byContradiction (fun hw => l2316 k s4623 hw)
    have s2871 : (v k 216 852) ≠ 0 := (fun hw => l2871 k hw s2316)
    have s2890 : (v k 216 853) ≠ 1 := (fun hw => l2890 k hw s2871)
    have s2892 : (v k 216 853) ≠ 2 := (fun hw => l2892 k hw s2871)
    have s2895 : (v k 216 853) ≠ 3 := (fun hw => l2895 k hw s2871)
    have s2911 : (v k 216 854) ≠ 3 := (fun hw => l2911 k hw s2892 s4622)
    have s820 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l820 k hw s2890 s2892 s2895)
    have s827 : (v k 216 854) = 0 := Classical.byContradiction (fun hw => l827 k hw a1 a0 s2911)
    exact l2898 k s827 s820

private theorem l4625 (k : Nat) (h : Excluded k) : ((v k 1296 5122) = 2) → ((v k 1296 5123) ≠ 1) → ((v k 1296 5124) = 2) → False := by
    intro a0 a1 a2
    have s4422 : (v k 648 2562) ≠ 2 := (fun hw => l4422 k a2 hw)
    have s4603 : (v k 1296 5121) = 1 := Classical.byContradiction (fun hw => l4603 k hw a0 a1 a2)
    have s1745 : (v k 1296 5121) ≠ 0 := (fun hw => l1745 k hw s4603)
    have s4378 : (v k 1296 5120) ≠ 1 := (fun hw => l4378 k s4603 hw)
    have s4397 : (v k 648 2561) = 0 := Classical.byContradiction (fun hw => l4397 k a0 s1745 hw)
    have s3918 : (v k 648 2560) ≠ 0 := (fun hw => l3918 k s4397 hw)
    have s3928 : (v k 648 2562) ≠ 0 := (fun hw => l3928 k hw s4397)
    have s4604 : (v k 648 2562) ≠ 3 := (fun hw => l4604 k h hw a0 a1 a2)
    have s1471 : (v k 648 2562) = 1 := Classical.byContradiction (fun hw => l1471 k s3928 hw s4422 s4604)
    have s3932 : (v k 324 1281) ≠ 1 := (fun hw => l3932 k s1471 hw)
    have s3933 : (v k 216 854) ≠ 1 := (fun hw => l3933 k s1471 hw)
    have s4624 : (v k 216 854) = 2 := Classical.byContradiction (fun hw => l4624 k hw s3933)
    have s4618 : (v k 648 2559) = 0 := Classical.byContradiction (fun hw => l4618 k hw s4624 s3918)
    have s4619 : (v k 324 1281) = 2 := Classical.byContradiction (fun hw => l4619 k s4624 hw s3932 s3918)
    have s3891 : (v k 216 853) ≠ 0 := (fun hw => l3891 k s4618 hw)
    have s4335 : (v k 1296 5118) ≠ 0 := (fun hw => l4335 k hw s4618)
    have s2905 : (v k 108 427) = 0 := Classical.byContradiction (fun hw => l2905 k s4624 s3891 hw)
    have s4354 : (v k 1296 5119) ≠ 1 := (fun hw => l4354 k hw s4335)
    have s4356 : (v k 1296 5119) ≠ 2 := (fun hw => l4356 k hw s4335)
    have s4359 : (v k 1296 5119) ≠ 3 := (fun hw => l4359 k hw s4335)
    have s415 : (v k 108 427) ≠ 1 := (fun hw => l415 k s2905 hw)
    have s1730 : (v k 1296 5119) = 0 := Classical.byContradiction (fun hw => l1730 k hw s4354 s4356 s4359)
    have s3234 : (v k 324 1280) = 1 := Classical.byContradiction (fun hw => l3234 k s4619 hw s415)
    have s4362 : (v k 1296 5120) ≠ 0 := (fun hw => l4362 k hw s1730)
    have s3907 : (v k 648 2560) ≠ 1 := (fun hw => l3907 k hw s3234)
    have s4370 : (v k 1296 5120) ≠ 2 := (fun hw => l4370 k hw s4354 s3907)
    have s4374 : (v k 1296 5120) ≠ 3 := (fun hw => l4374 k hw s4354 s3907)
    exact l1737 k s4362 s4378 s4370 s4374

private theorem l4626 (k : Nat) (h : Excluded k) : ((v k 216 853) = 1) → ((v k 216 853) ≠ 2) → False := by
    intro a0 a1
    have s4589 : (v k 1296 5118) ≠ 3 := (fun hw => l4589 k h hw)
    have s821 : (v k 216 853) ≠ 0 := (fun hw => l821 k hw a0)
    have s2890 : (v k 216 852) = 0 := Classical.byContradiction (fun hw => l2890 k a0 hw)
    have s3495 : (v k 432 1706) ≠ 1 := (fun hw => l3495 k hw a0)
    have s3893 : (v k 648 2559) ≠ 1 := (fun hw => l3893 k hw a0)
    have s3465 : (v k 432 1704) ≠ 0 := (fun hw => l3465 k hw s2890)
    have s4610 : (v k 648 2558) ≠ 0 := (fun hw => l4610 k hw s3893 a1)
    have s3484 : (v k 432 1705) ≠ 1 := (fun hw => l3484 k hw s3465)
    have s3486 : (v k 432 1705) ≠ 2 := (fun hw => l3486 k hw s3465)
    have s3489 : (v k 432 1705) ≠ 3 := (fun hw => l3489 k hw s3465)
    have s3901 : (v k 648 2559) ≠ 3 := (fun hw => l3901 k hw s4610 s821)
    have s3897 : (v k 648 2559) ≠ 2 := (fun hw => l3897 k hw s4610 s821)
    have s3505 : (v k 432 1706) ≠ 3 := (fun hw => l3505 k hw s3486 a1)
    have s1198 : (v k 432 1705) = 0 := Classical.byContradiction (fun hw => l1198 k hw s3484 s3486 s3489)
    have s1450 : (v k 648 2559) = 0 := Classical.byContradiction (fun hw => l1450 k hw s3893 s3897 s3901)
    have s3492 : (v k 432 1706) ≠ 0 := (fun hw => l3492 k hw s1198)
    have s4297 : (v k 1296 5115) ≠ 0 := (fun hw => l4297 k hw s1198)
    have s4335 : (v k 1296 5118) ≠ 0 := (fun hw => l4335 k hw s1450)
    have s1205 : (v k 432 1706) = 2 := Classical.byContradiction (fun hw => l1205 k s3492 s3495 hw s3505)
    have s4314 : (v k 1296 5116) ≠ 1 := (fun hw => l4314 k hw s4297 s4610)
    have s4611 : (v k 1296 5116) = 0 := Classical.byContradiction (fun hw => l4611 k s4297 hw s4610 s4314)
    have s4343 : (v k 1296 5118) ≠ 2 := (fun hw => l4343 k hw s1205)
    have s4329 : (v k 1296 5117) ≠ 2 := (fun hw => l4329 k hw s4314)
    have s4332 : (v k 1296 5117) ≠ 3 := (fun hw => l4332 k hw s4314)
    have s4324 : (v k 1296 5117) ≠ 0 := (fun hw => l4324 k hw s4611)
    have s1723 : (v k 1296 5118) = 1 := Classical.byContradiction (fun hw => l1723 k s4335 hw s4343 s4589)
    have s1716 : (v k 1296 5117) = 1 := Classical.byContradiction (fun hw => l1716 k s4324 hw s4329 s4332)
    exact l4337 k s1723 s1716

private theorem l4627 (k : Nat) : ((v k 648 2560) = 0) → ((v k 648 2561) ≠ 1) → False := by
    intro a0 a1
    have s1458 : (v k 648 2560) ≠ 1 := (fun hw => l1458 k a0 hw)
    have s3918 : (v k 648 2561) ≠ 0 := (fun hw => l3918 k hw a0)
    have s3923 : (v k 648 2561) ≠ 2 := (fun hw => l3923 k hw s1458)
    have s3926 : (v k 648 2561) ≠ 3 := (fun hw => l3926 k hw s1458)
    exact l1464 k s3918 a1 s3923 s3926

private theorem l4628 (k : Nat) (h : Excluded k) : ((v k 216 854) = 2) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1
    have s2903 : (v k 216 853) ≠ 2 := (fun hw => l2903 k a0 hw)
    have s4618 : (v k 648 2559) = 0 := Classical.byContradiction (fun hw => l4618 k hw a0 a1)
    have s4626 : (v k 216 853) ≠ 1 := (fun hw => l4626 k h hw s2903)
    have s3891 : (v k 216 853) ≠ 0 := (fun hw => l3891 k s4618 hw)
    have s2906 : (v k 108 427) = 1 := Classical.byContradiction (fun hw => l2906 k a0 s4626 hw)
    have s2905 : (v k 108 427) = 0 := Classical.byContradiction (fun hw => l2905 k a0 s3891 hw)
    exact l415 k s2905 s2906

private theorem l4629 (k : Nat) : ((v k 216 854) = 1) → ((v k 1296 5123) ≠ 1) → ((v k 1296 5124) = 2) → False := by
    intro a0 a1 a2
    have s3523 : (v k 432 1708) ≠ 1 := (fun hw => l3523 k hw a0)
    have s3933 : (v k 648 2562) ≠ 1 := (fun hw => l3933 k hw a0)
    exact l4425 k a2 a1 s3933 s3523

private theorem l4630 (k : Nat) (h : Excluded k) : ((v k 1296 5123) ≠ 1) → ((v k 1296 5124) = 2) → False := by
    intro a0 a1
    have s4601 : (v k 1296 5123) ≠ 3 := (fun hw => l4601 k hw)
    have s4421 : (v k 1296 5123) ≠ 2 := (fun hw => l4421 k a1 hw)
    have s1758 : (v k 1296 5123) = 0 := Classical.byContradiction (fun hw => l1758 k hw a0 s4421 s4601)
    have s4404 : (v k 1296 5122) ≠ 0 := (fun hw => l4404 k s1758 hw)
    have s4625 : (v k 1296 5122) ≠ 2 := (fun hw => l4625 k h hw a0 a1)
    have s4629 : (v k 216 854) ≠ 1 := (fun hw => l4629 k hw a0 a1)
    have s4624 : (v k 216 854) = 2 := Classical.byContradiction (fun hw => l4624 k hw s4629)
    have s829 : (v k 216 854) ≠ 0 := (fun hw => l829 k hw s4624)
    have s4628 : (v k 648 2560) = 0 := Classical.byContradiction (fun hw => l4628 k h s4624 hw)
    have s3918 : (v k 648 2561) ≠ 0 := (fun hw => l3918 k hw s4628)
    have s4627 : (v k 648 2561) = 1 := Classical.byContradiction (fun hw => l4627 k s4628 hw)
    have s3931 : (v k 648 2562) ≠ 1 := (fun hw => l3931 k hw s4627)
    have s4393 : (v k 1296 5122) ≠ 1 := (fun hw => l4393 k hw s4627)
    have s4425 : (v k 432 1708) = 1 := Classical.byContradiction (fun hw => l4425 k a1 a0 s3931 hw)
    have s1751 : (v k 1296 5122) = 3 := Classical.byContradiction (fun hw => l1751 k s4404 s4393 s4625 hw)
    have s3524 : (v k 432 1707) = 0 := Classical.byContradiction (fun hw => l3524 k s4425 hw s829)
    have s4401 : (v k 1296 5121) = 0 := Classical.byContradiction (fun hw => l4401 k s1751 hw s3918)
    exact l4377 k s4401 s3524

private theorem l4631 (k : Nat) (h : Excluded k) : ((v k 216 854) = 2) → ((v k 1296 5124) = 2) → False := by
    intro a0 a1
    have s4630 : (v k 1296 5123) = 1 := Classical.byContradiction (fun hw => l4630 k h hw a1)
    have s4406 : (v k 1296 5122) = 0 := Classical.byContradiction (fun hw => l4406 k s4630 hw)
    have s4390 : (v k 1296 5121) ≠ 0 := (fun hw => l4390 k s4406 hw)
    have s1759 : (v k 1296 5123) ≠ 0 := (fun hw => l1759 k hw s4630)
    have s2903 : (v k 216 853) ≠ 2 := (fun hw => l2903 k a0 hw)
    have s4628 : (v k 648 2560) = 0 := Classical.byContradiction (fun hw => l4628 k h a0 hw)
    have s4626 : (v k 216 853) ≠ 1 := (fun hw => l4626 k h hw s2903)
    have s3905 : (v k 324 1280) ≠ 0 := (fun hw => l3905 k s4628 hw)
    have s4363 : (v k 1296 5120) ≠ 0 := (fun hw => l4363 k hw s4628)
    have s2906 : (v k 108 427) = 1 := Classical.byContradiction (fun hw => l2906 k a0 s4626 hw)
    have s415 : (v k 108 427) ≠ 0 := (fun hw => l415 k hw s2906)
    have s3229 : (v k 324 1281) ≠ 1 := (fun hw => l3229 k hw s2906)
    have s3237 : (v k 324 1281) ≠ 3 := (fun hw => l3237 k hw s3905 s415)
    have s3233 : (v k 324 1281) ≠ 2 := (fun hw => l3233 k hw s3905 s415)
    have s1023 : (v k 324 1281) = 0 := Classical.byContradiction (fun hw => l1023 k hw s3229 s3233 s3237)
    have s3929 : (v k 648 2562) ≠ 0 := (fun hw => l3929 k hw s1023)
    have s4424 : (v k 432 1708) = 0 := Classical.byContradiction (fun hw => l4424 k a1 s1759 s3929 hw)
    have s3520 : (v k 432 1707) ≠ 0 := (fun hw => l3520 k s4424 hw)
    have s4380 : (v k 1296 5121) ≠ 1 := (fun hw => l4380 k hw s4363 s3520)
    have s4387 : (v k 1296 5121) ≠ 3 := (fun hw => l4387 k hw s4363 s3520)
    have s4383 : (v k 1296 5121) ≠ 2 := (fun hw => l4383 k hw s4363 s3520)
    exact l1744 k s4390 s4380 s4383 s4387

private theorem l4632 (k : Nat) : ((v k 432 1707) ≠ 0) → ((v k 1296 5120) ≠ 0) → ((v k 1296 5121) ≠ 0) → False := by
    intro a0 a1 a2
    have s4380 : (v k 1296 5121) ≠ 1 := (fun hw => l4380 k hw a1 a0)
    have s4387 : (v k 1296 5121) ≠ 3 := (fun hw => l4387 k hw a1 a0)
    have s4383 : (v k 1296 5121) ≠ 2 := (fun hw => l4383 k hw a1 a0)
    exact l1744 k a2 s4380 s4383 s4387

private theorem l4633 (k : Nat) (h : Excluded k) : ((v k 432 1707) = 0) → ((v k 1296 5124) = 2) → False := by
    intro a0 a1
    have s4631 : (v k 216 854) ≠ 2 := (fun hw => l4631 k h hw a1)
    have s4624 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4624 k s4631 hw)
    have s3523 : (v k 432 1708) ≠ 1 := (fun hw => l3523 k hw s4624)
    have s4423 : (v k 432 1708) ≠ 2 := (fun hw => l4423 k a1 hw)
    have s1214 : (v k 432 1707) ≠ 2 := (fun hw => l1214 k a0 hw)
    have s3520 : (v k 432 1708) ≠ 0 := (fun hw => l3520 k hw a0)
    have s3533 : (v k 432 1708) ≠ 3 := (fun hw => l3533 k hw s1214 s4631)
    exact l1219 k s3520 s3523 s4423 s3533

private theorem l4634 (k : Nat) (h : Excluded k) : ((v k 1296 5124) = 2) → False := by
    intro a0
    have s4630 : (v k 1296 5123) = 1 := Classical.byContradiction (fun hw => l4630 k h hw a0)
    have s4406 : (v k 1296 5122) = 0 := Classical.byContradiction (fun hw => l4406 k s4630 hw)
    have s4390 : (v k 1296 5121) ≠ 0 := (fun hw => l4390 k s4406 hw)
    have s4391 : (v k 648 2561) ≠ 0 := (fun hw => l4391 k s4406 hw)
    have s4633 : (v k 432 1707) ≠ 0 := (fun hw => l4633 k h hw a0)
    have s4632 : (v k 1296 5120) = 0 := Classical.byContradiction (fun hw => l4632 k s4633 hw s4390)
    have s4363 : (v k 648 2560) ≠ 0 := (fun hw => l4363 k s4632 hw)
    have s3920 : (v k 648 2561) ≠ 1 := (fun hw => l3920 k hw s4363)
    have s3922 : (v k 648 2561) ≠ 2 := (fun hw => l3922 k hw s4363)
    have s3925 : (v k 648 2561) ≠ 3 := (fun hw => l3925 k hw s4363)
    exact l1464 k s4391 s3920 s3922 s3925

private theorem l4636 (k : Nat) : ((v k 648 2559) ≠ 0) → ((v k 324 1280) = 2) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1 a2
    have s3910 : (v k 648 2560) ≠ 2 := (fun hw => l3910 k hw a1)
    have s1018 : (v k 324 1280) ≠ 0 := (fun hw => l1018 k hw a1)
    have s3908 : (v k 648 2560) ≠ 1 := (fun hw => l3908 k hw a0 s1018)
    have s3915 : (v k 648 2560) ≠ 3 := (fun hw => l3915 k hw a0 s1018)
    exact l1457 k a2 s3908 s3910 s3915

private theorem l4637 (k : Nat) : ((v k 1296 5118) ≠ 0) → ((v k 1296 5119) ≠ 0) → False := by
    intro a0 a1
    have s4354 : (v k 1296 5119) ≠ 1 := (fun hw => l4354 k hw a0)
    have s4356 : (v k 1296 5119) ≠ 2 := (fun hw => l4356 k hw a0)
    have s4359 : (v k 1296 5119) ≠ 3 := (fun hw => l4359 k hw a0)
    exact l1730 k a1 s4354 s4356 s4359

private theorem l4639 (k : Nat) : ((v k 432 1714) ≠ 0) → ((v k 432 1715) ≠ 1) → ((v k 432 1715) ≠ 0) → False := by
    intro a0 a1 a2
    have s3552 : (v k 432 1715) ≠ 2 := (fun hw => l3552 k hw a0)
    have s3555 : (v k 432 1715) ≠ 3 := (fun hw => l3555 k hw a0)
    exact l1240 k a2 a1 s3552 s3555

private theorem l4640 (k : Nat) : ((v k 432 1715) ≠ 1) → ((v k 432 1715) ≠ 0) → False := by
    intro a0 a1
    have s4639 : (v k 432 1714) = 0 := Classical.byContradiction (fun hw => l4639 k hw a0 a1)
    have s1234 : (v k 432 1714) ≠ 1 := (fun hw => l1234 k s4639 hw)
    have s3553 : (v k 432 1715) ≠ 2 := (fun hw => l3553 k hw s1234)
    have s3556 : (v k 432 1715) ≠ 3 := (fun hw => l3556 k hw s1234)
    exact l1240 k a1 a0 s3553 s3556

private theorem l4642 (k : Nat) : ((v k 324 1280) ≠ 0) → ((v k 1296 5120) = 0) → False := by
    intro a0 a1
    have s4362 : (v k 1296 5119) ≠ 0 := (fun hw => l4362 k a1 hw)
    have s4637 : (v k 1296 5118) = 0 := Classical.byContradiction (fun hw => l4637 k hw s4362)
    have s4335 : (v k 648 2559) ≠ 0 := (fun hw => l4335 k s4637 hw)
    have s4363 : (v k 648 2560) ≠ 0 := (fun hw => l4363 k a1 hw)
    have s3911 : (v k 648 2560) ≠ 2 := (fun hw => l3911 k hw s4335 a0)
    have s3908 : (v k 648 2560) ≠ 1 := (fun hw => l3908 k hw s4335 a0)
    have s3915 : (v k 648 2560) ≠ 3 := (fun hw => l3915 k hw s4335 a0)
    exact l1457 k s4363 s3908 s3911 s3915

private theorem l4646 (k : Nat) : ((v k 216 854) = 1) → ((v k 216 855) ≠ 0) → ((v k 72 285) ≠ 0) → False := by
    intro a0 a1 a2
    have s828 : (v k 216 854) ≠ 0 := (fun hw => l828 k hw a0)
    have s2914 : (v k 216 855) ≠ 1 := (fun hw => l2914 k hw a0)
    have s2919 : (v k 216 855) ≠ 2 := (fun hw => l2919 k hw s828 a2)
    have s2923 : (v k 216 855) ≠ 3 := (fun hw => l2923 k hw s828 a2)
    exact l834 k a1 s2914 s2919 s2923

private theorem l4647 (k : Nat) : ((v k 216 855) ≠ 0) → ((v k 72 285) ≠ 0) → False := by
    intro a0 a1
    have s4646 : (v k 216 854) ≠ 1 := (fun hw => l4646 k hw a0 a1)
    have s4624 : (v k 216 854) = 2 := Classical.byContradiction (fun hw => l4624 k hw s4646)
    have s829 : (v k 216 854) ≠ 0 := (fun hw => l829 k hw s4624)
    have s2917 : (v k 216 855) ≠ 2 := (fun hw => l2917 k hw s4624)
    have s2916 : (v k 216 855) ≠ 1 := (fun hw => l2916 k hw s829 a1)
    have s2923 : (v k 216 855) ≠ 3 := (fun hw => l2923 k hw s829 a1)
    exact l834 k a0 s2916 s2917 s2923

private theorem l4648 (k : Nat) : ((v k 72 285) ≠ 0) → ((v k 36 143) ≠ 0) → ((v k 216 858) = 2) → ((v k 108 429) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s2088 : (v k 72 286) ≠ 1 := (fun hw => l2088 k hw a0 a1)
    have s2961 : (v k 216 857) = 1 := Classical.byContradiction (fun hw => l2961 k a2 hw a3 s2088)
    have s2942 : (v k 216 856) = 0 := Classical.byContradiction (fun hw => l2942 k s2961 hw)
    have s2926 : (v k 216 855) ≠ 0 := (fun hw => l2926 k s2942 hw)
    exact l4647 k s2926 a0

private theorem l4649 (k : Nat) : ((v k 36 142) ≠ 0) → ((v k 36 143) ≠ 1) → ((v k 36 143) ≠ 0) → False := by
    intro a0 a1 a2
    have s1950 : (v k 36 143) ≠ 2 := (fun hw => l1950 k hw a0)
    have s1953 : (v k 36 143) ≠ 3 := (fun hw => l1953 k hw a0)
    exact l92 k a2 a1 s1950 s1953

private theorem l4650 (k : Nat) : ((v k 36 143) ≠ 1) → ((v k 36 143) ≠ 0) → False := by
    intro a0 a1
    have s4649 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l4649 k hw a0 a1)
    have s86 : (v k 36 142) ≠ 1 := (fun hw => l86 k s4649 hw)
    have s1951 : (v k 36 143) ≠ 2 := (fun hw => l1951 k hw s86)
    have s1954 : (v k 36 143) ≠ 3 := (fun hw => l1954 k hw s86)
    exact l92 k a1 a0 s1951 s1954

private theorem l4655 (k : Nat) (h : Excluded k) : ((v k 216 854) = 2) → ((v k 108 427) ≠ 1) → False := by
    intro a0 a1
    have s2903 : (v k 216 853) ≠ 2 := (fun hw => l2903 k a0 hw)
    have s2906 : (v k 216 853) = 1 := Classical.byContradiction (fun hw => l2906 k a0 hw a1)
    exact l4626 k h s2906 s2903

private theorem l4657 (k : Nat) : ((v k 324 1286) ≠ 0) → ((v k 648 2571) ≠ 0) → ((v k 648 2572) ≠ 0) → False := by
    intro a0 a1 a2
    have s3964 : (v k 648 2572) ≠ 1 := (fun hw => l3964 k hw a1 a0)
    have s3967 : (v k 648 2572) ≠ 2 := (fun hw => l3967 k hw a1 a0)
    have s3971 : (v k 648 2572) ≠ 3 := (fun hw => l3971 k hw a1 a0)
    exact l1492 k a2 s3964 s3967 s3971

private theorem l4658 (k : Nat) : ((v k 1296 5121) ≠ 0) → ((v k 1296 5122) ≠ 0) → ((v k 1296 5122) ≠ 1) → ((v k 648 2561) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4397 : (v k 1296 5122) ≠ 2 := (fun hw => l4397 k hw a0 a3)
    have s4401 : (v k 1296 5122) ≠ 3 := (fun hw => l4401 k hw a0 a3)
    exact l1751 k a1 a2 s4397 s4401

private theorem l4659 (k : Nat) : ((v k 432 1706) ≠ 0) → ((v k 432 1707) ≠ 0) → ((v k 144 569) ≠ 0) → False := by
    intro a0 a1 a2
    have s3513 : (v k 432 1707) ≠ 2 := (fun hw => l3513 k hw a0 a2)
    have s3510 : (v k 432 1707) ≠ 1 := (fun hw => l3510 k hw a0 a2)
    have s3517 : (v k 432 1707) ≠ 3 := (fun hw => l3517 k hw a0 a2)
    exact l1212 k a1 s3510 s3513 s3517

private theorem l4660 (k : Nat) : ((v k 216 853) = 3) → False := by
    intro a0
    have s2895 : (v k 216 852) = 0 := Classical.byContradiction (fun hw => l2895 k a0 hw)
    have s2897 : (v k 216 852) = 2 := Classical.byContradiction (fun hw => l2897 k a0 hw)
    exact l815 k s2895 s2897

private theorem l4661 (k : Nat) (h : Excluded k) : ((v k 648 2561) ≠ 0) → ((v k 1296 5121) ≠ 0) → ((v k 108 427) ≠ 1) → False := by
    intro a0 a1 a2
    have s4622 : (v k 108 427) ≠ 2 := (fun hw => l4622 k hw)
    have s4621 : (v k 108 427) ≠ 3 := (fun hw => l4621 k hw)
    have s4590 : (v k 1296 5124) ≠ 3 := (fun hw => l4590 k h hw)
    have s4634 : (v k 1296 5124) ≠ 2 := (fun hw => l4634 k h hw)
    have s4601 : (v k 1296 5123) ≠ 3 := (fun hw => l4601 k hw)
    have s4655 : (v k 216 854) ≠ 2 := (fun hw => l4655 k h hw a2)
    have s4624 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4624 k s4655 hw)
    have s3933 : (v k 648 2562) ≠ 1 := (fun hw => l3933 k hw s4624)
    have s414 : (v k 108 427) = 0 := Classical.byContradiction (fun hw => l414 k hw a2 s4622 s4621)
    have s3227 : (v k 324 1281) ≠ 0 := (fun hw => l3227 k hw s414)
    have s2899 : (v k 216 854) ≠ 0 := (fun hw => l2899 k hw s414)
    have s3938 : (v k 648 2562) ≠ 2 := (fun hw => l3938 k hw a0 s3227 s2899)
    have s3943 : (v k 648 2562) ≠ 3 := (fun hw => l3943 k hw a0 s3227 s2899)
    have s4394 : (v k 1296 5122) ≠ 1 := (fun hw => l4394 k hw a1 a0)
    have s1471 : (v k 648 2562) = 0 := Classical.byContradiction (fun hw => l1471 k hw s3933 s3938 s3943)
    have s4409 : (v k 1296 5123) ≠ 2 := (fun hw => l4409 k hw s4394)
    have s4658 : (v k 1296 5122) = 0 := Classical.byContradiction (fun hw => l4658 k a1 hw s4394 a0)
    have s4415 : (v k 1296 5124) ≠ 0 := (fun hw => l4415 k hw s1471)
    have s4404 : (v k 1296 5123) ≠ 0 := (fun hw => l4404 k hw s4658)
    have s1765 : (v k 1296 5124) = 1 := Classical.byContradiction (fun hw => l1765 k s4415 hw s4634 s4590)
    have s1758 : (v k 1296 5123) = 1 := Classical.byContradiction (fun hw => l1758 k s4404 hw s4409 s4601)
    exact l4417 k s1765 s1758

private theorem l4663 (k : Nat) : ((v k 648 2560) ≠ 1) → ((v k 1296 5119) ≠ 1) → ((v k 1296 5120) ≠ 1) → ((v k 1296 5120) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4370 : (v k 1296 5120) ≠ 2 := (fun hw => l4370 k hw a1 a0)
    have s4374 : (v k 1296 5120) ≠ 3 := (fun hw => l4374 k hw a1 a0)
    exact l1737 k a3 a2 s4370 s4374

private theorem l4664 (k : Nat) : ((v k 648 2559) = 3) → ((v k 216 853) ≠ 2) → ((v k 216 853) ≠ 1) → False := by
    intro a0 a1 a2
    have s3902 : (v k 648 2558) = 1 := Classical.byContradiction (fun hw => l3902 k a0 hw a2)
    have s3903 : (v k 648 2558) = 2 := Classical.byContradiction (fun hw => l3903 k a0 hw a1)
    exact l1447 k s3902 s3903

private theorem l4665 (k : Nat) : ((v k 144 568) ≠ 0) → ((v k 144 569) ≠ 0) → False := by
    intro a0 a1
    have s2522 : (v k 144 569) ≠ 1 := (fun hw => l2522 k hw a0)
    have s2524 : (v k 144 569) ≠ 2 := (fun hw => l2524 k hw a0)
    have s2527 : (v k 144 569) ≠ 3 := (fun hw => l2527 k hw a0)
    exact l540 k a1 s2522 s2524 s2527

private theorem l4666 (k : Nat) (h : Excluded k) : ((v k 648 2559) ≠ 1) → ((v k 324 1280) ≠ 1) → ((v k 1296 5120) ≠ 1) → ((v k 1296 5120) ≠ 0) → ((v k 1296 5118) ≠ 1) → ((v k 648 2560) ≠ 0) → ((v k 648 2559) ≠ 3) → ((v k 648 2559) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have s4589 : (v k 1296 5118) ≠ 3 := (fun hw => l4589 k h hw)
    have s4357 : (v k 1296 5119) ≠ 2 := (fun hw => l4357 k hw a4)
    have s3912 : (v k 648 2560) ≠ 2 := (fun hw => l3912 k hw a0 a1)
    have s1450 : (v k 648 2559) = 2 := Classical.byContradiction (fun hw => l1450 k a7 a0 hw a6)
    have s4375 : (v k 1296 5120) ≠ 3 := (fun hw => l4375 k hw s4357 s3912)
    have s4342 : (v k 1296 5118) ≠ 2 := (fun hw => l4342 k hw s1450)
    have s1737 : (v k 1296 5120) = 2 := Classical.byContradiction (fun hw => l1737 k a3 a2 hw s4375)
    have s1723 : (v k 1296 5118) = 0 := Classical.byContradiction (fun hw => l1723 k hw a4 s4342 s4589)
    have s4369 : (v k 1296 5119) = 0 := Classical.byContradiction (fun hw => l4369 k s1737 hw a5)
    exact l4352 k s4369 s1723

private theorem l4667 (k : Nat) : ((v k 648 2559) = 1) → ((v k 1296 5120) ≠ 1) → ((v k 1296 5120) ≠ 0) → ((v k 324 1280) ≠ 2) → ((v k 648 2560) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s1454 : (v k 648 2559) ≠ 2 := (fun hw => l1454 k a0 hw)
    have s3906 : (v k 648 2560) ≠ 1 := (fun hw => l3906 k hw a0)
    have s3917 : (v k 648 2560) ≠ 3 := (fun hw => l3917 k hw s1454 a3)
    have s4663 : (v k 1296 5119) = 1 := Classical.byContradiction (fun hw => l4663 k s3906 hw a1 a2)
    have s1457 : (v k 648 2560) = 2 := Classical.byContradiction (fun hw => l1457 k a4 s3906 hw s3917)
    have s1731 : (v k 1296 5119) ≠ 0 := (fun hw => l1731 k hw s4663)
    have s4368 : (v k 1296 5120) ≠ 2 := (fun hw => l4368 k hw s1457)
    have s4373 : (v k 1296 5120) ≠ 3 := (fun hw => l4373 k hw s1731 a4)
    exact l1737 k a2 a1 s4368 s4373

private theorem l4668 (k : Nat) (h : Excluded k) : ((v k 1296 5120) ≠ 1) → ((v k 1296 5120) ≠ 0) → ((v k 1296 5118) ≠ 1) → ((v k 648 2560) ≠ 0) → ((v k 648 2559) ≠ 3) → ((v k 648 2559) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s4636 : (v k 324 1280) ≠ 2 := (fun hw => l4636 k a5 hw a3)
    have s4667 : (v k 648 2559) ≠ 1 := (fun hw => l4667 k hw a0 a1 s4636 a3)
    have s1450 : (v k 648 2559) = 2 := Classical.byContradiction (fun hw => l1450 k a5 s4667 hw a4)
    have s4666 : (v k 324 1280) = 1 := Classical.byContradiction (fun hw => l4666 k h s4667 hw a0 a1 a2 a3 a4 a5)
    have s3909 : (v k 648 2560) ≠ 2 := (fun hw => l3909 k hw s1450)
    have s1017 : (v k 324 1280) ≠ 0 := (fun hw => l1017 k hw s4666)
    have s3907 : (v k 648 2560) ≠ 1 := (fun hw => l3907 k hw s4666)
    have s1457 : (v k 648 2560) = 3 := Classical.byContradiction (fun hw => l1457 k a3 s3907 s3909 hw)
    exact l3915 k s1457 a5 s1017

private theorem l4669 (k : Nat) : ((v k 648 2558) ≠ 0) → ((v k 1296 5116) ≠ 0) → ((v k 1296 5115) ≠ 0) → False := by
    intro a0 a1 a2
    have s4314 : (v k 1296 5116) ≠ 1 := (fun hw => l4314 k hw a2 a0)
    exact l4611 k a2 a1 a0 s4314

private theorem l4670 (k : Nat) : ((v k 648 2556) ≠ 0) → ((v k 648 2557) ≠ 0) → False := by
    intro a0 a1
    have s3868 : (v k 648 2557) ≠ 1 := (fun hw => l3868 k hw a0)
    have s3870 : (v k 648 2557) ≠ 2 := (fun hw => l3870 k hw a0)
    have s3873 : (v k 648 2557) ≠ 3 := (fun hw => l3873 k hw a0)
    exact l1436 k a1 s3868 s3870 s3873

private theorem l4671 (k : Nat) (h : Excluded k) : ((v k 1296 5120) = 1) → ((v k 1296 5118) ≠ 1) → ((v k 1296 5115) ≠ 0) → ((v k 648 2560) ≠ 0) → ((v k 216 853) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4589 : (v k 1296 5118) ≠ 3 := (fun hw => l4589 k h hw)
    have s3891 : (v k 648 2559) ≠ 0 := (fun hw => l3891 k hw a4)
    have s4636 : (v k 324 1280) ≠ 2 := (fun hw => l4636 k s3891 hw a3)
    have s3493 : (v k 432 1706) ≠ 0 := (fun hw => l3493 k hw a4)
    have s4365 : (v k 648 2560) ≠ 1 := (fun hw => l4365 k a0 hw)
    have s4366 : (v k 1296 5119) = 0 := Classical.byContradiction (fun hw => l4366 k a0 hw a3)
    have s4352 : (v k 1296 5118) ≠ 0 := (fun hw => l4352 k s4366 hw)
    have s1723 : (v k 1296 5118) = 2 := Classical.byContradiction (fun hw => l1723 k s4352 a1 hw s4589)
    have s4342 : (v k 648 2559) ≠ 2 := (fun hw => l4342 k s1723 hw)
    have s4344 : (v k 1296 5117) = 0 := Classical.byContradiction (fun hw => l4344 k s1723 hw s3891 s3493)
    have s3917 : (v k 648 2560) ≠ 3 := (fun hw => l3917 k hw s4342 s4636)
    have s4324 : (v k 1296 5116) ≠ 0 := (fun hw => l4324 k s4344 hw)
    have s1457 : (v k 648 2560) = 2 := Classical.byContradiction (fun hw => l1457 k a3 s4365 hw s3917)
    have s3911 : (v k 324 1280) = 0 := Classical.byContradiction (fun hw => l3911 k s1457 s3891 hw)
    have s3212 : (v k 324 1279) ≠ 0 := (fun hw => l3212 k s3911 hw)
    have s4669 : (v k 648 2558) = 0 := Classical.byContradiction (fun hw => l4669 k hw s4324 a2)
    have s3876 : (v k 648 2557) ≠ 0 := (fun hw => l3876 k s4669 hw)
    have s4670 : (v k 648 2556) = 0 := Classical.byContradiction (fun hw => l4670 k hw s3876)
    have s3849 : (v k 324 1278) ≠ 0 := (fun hw => l3849 k s4670 hw)
    have s3204 : (v k 324 1279) ≠ 1 := (fun hw => l3204 k hw s3849)
    have s3206 : (v k 324 1279) ≠ 2 := (fun hw => l3206 k hw s3849)
    have s3209 : (v k 324 1279) ≠ 3 := (fun hw => l3209 k hw s3849)
    exact l1009 k s3212 s3204 s3206 s3209

private theorem l4673 (k : Nat) : ((v k 324 1278) ≠ 0) → ((v k 324 1279) ≠ 0) → False := by
    intro a0 a1
    have s3204 : (v k 324 1279) ≠ 1 := (fun hw => l3204 k hw a0)
    have s3206 : (v k 324 1279) ≠ 2 := (fun hw => l3206 k hw a0)
    have s3209 : (v k 324 1279) ≠ 3 := (fun hw => l3209 k hw a0)
    exact l1009 k a1 s3204 s3206 s3209

private theorem l4674 (k : Nat) : ((v k 1296 5099) = 3) → False := by
    intro a0
    have s4275 : (v k 1296 5098) = 0 := Classical.byContradiction (fun hw => l4275 k a0 hw)
    have s4277 : (v k 1296 5098) = 2 := Classical.byContradiction (fun hw => l4277 k a0 hw)
    exact l1676 k s4275 s4277

private theorem l4677 (k : Nat) : ((v k 1296 5057) = 3) → False := by
    intro a0
    have s4219 : (v k 1296 5056) = 0 := Classical.byContradiction (fun hw => l4219 k a0 hw)
    have s4221 : (v k 1296 5056) = 2 := Classical.byContradiction (fun hw => l4221 k a0 hw)
    exact l1641 k s4219 s4221

private theorem l4679 (k : Nat) : ((v k 432 1685) = 2) → False := by
    intro a0
    have s3398 : (v k 432 1684) = 0 := Classical.byContradiction (fun hw => l3398 k a0 hw)
    have s3399 : (v k 432 1684) = 1 := Classical.byContradiction (fun hw => l3399 k a0 hw)
    exact l1136 k s3398 s3399

private theorem l4680 (k : Nat) : ((v k 432 1685) = 3) → False := by
    intro a0
    have s3401 : (v k 432 1684) = 0 := Classical.byContradiction (fun hw => l3401 k a0 hw)
    have s3403 : (v k 432 1684) = 2 := Classical.byContradiction (fun hw => l3403 k a0 hw)
    exact l1137 k s3401 s3403

private theorem l4683 (k : Nat) : ((v k 1296 5051) = 3) → False := by
    intro a0
    have s4163 : (v k 1296 5050) = 0 := Classical.byContradiction (fun hw => l4163 k a0 hw)
    have s4165 : (v k 1296 5050) = 2 := Classical.byContradiction (fun hw => l4165 k a0 hw)
    exact l1606 k s4163 s4165

private theorem l4686 (k : Nat) : ((v k 648 2526) ≠ 0) → ((v k 648 2527) ≠ 3) → ((v k 648 2527) ≠ 0) → False := by
    intro a0 a1 a2
    have s3756 : (v k 648 2527) ≠ 1 := (fun hw => l3756 k hw a0)
    have s3758 : (v k 648 2527) ≠ 2 := (fun hw => l3758 k hw a0)
    exact l1366 k a2 s3756 s3758 a1

private theorem l4688 (k : Nat) : ((v k 648 2611) = 3) → False := by
    intro a0
    have s4097 : (v k 648 2610) = 0 := Classical.byContradiction (fun hw => l4097 k a0 hw)
    have s4099 : (v k 648 2610) = 2 := Classical.byContradiction (fun hw => l4099 k a0 hw)
    exact l1564 k s4097 s4099

private theorem l4689 (k : Nat) : ((v k 648 2601) = 3) → ((v k 216 867) ≠ 0) → False := by
    intro a0 a1
    have s4027 : (v k 648 2600) = 0 := Classical.byContradiction (fun hw => l4027 k a0 hw a1)
    have s1521 : (v k 648 2600) ≠ 1 := (fun hw => l1521 k s4027 hw)
    have s1522 : (v k 648 2600) ≠ 2 := (fun hw => l1522 k s4027 hw)
    have s4028 : (v k 216 867) = 1 := Classical.byContradiction (fun hw => l4028 k a0 s1521 hw)
    have s4029 : (v k 216 867) = 2 := Classical.byContradiction (fun hw => l4029 k a0 s1522 hw)
    exact l880 k s4028 s4029

private theorem l4690 (k : Nat) : ((v k 324 1300) ≠ 0) → ((v k 324 1301) ≠ 0) → False := by
    intro a0 a1
    have s3326 : (v k 324 1301) ≠ 1 := (fun hw => l3326 k hw a0)
    have s3328 : (v k 324 1301) ≠ 2 := (fun hw => l3328 k hw a0)
    have s3331 : (v k 324 1301) ≠ 3 := (fun hw => l3331 k hw a0)
    exact l1086 k a1 s3326 s3328 s3331

private theorem l4691 (k : Nat) : ((v k 216 867) ≠ 0) → ((v k 648 2602) = 0) → False := by
    intro a0 a1
    have s4031 : (v k 324 1301) ≠ 0 := (fun hw => l4031 k a1 hw)
    have s4690 : (v k 324 1300) = 0 := Classical.byContradiction (fun hw => l4690 k hw s4031)
    have s4003 : (v k 648 2600) ≠ 0 := (fun hw => l4003 k hw s4690)
    have s4030 : (v k 648 2601) ≠ 0 := (fun hw => l4030 k a1 hw)
    have s4689 : (v k 648 2601) ≠ 3 := (fun hw => l4689 k hw a0)
    have s4020 : (v k 648 2601) ≠ 1 := (fun hw => l4020 k hw s4003 a0)
    have s4023 : (v k 648 2601) ≠ 2 := (fun hw => l4023 k hw s4003 a0)
    exact l1527 k s4030 s4020 s4023 s4689

private theorem l4693 (k : Nat) : ((v k 72 288) ≠ 0) → ((v k 72 289) ≠ 0) → False := by
    intro a0 a1
    have s2128 : (v k 72 289) ≠ 1 := (fun hw => l2128 k hw a0)
    have s2130 : (v k 72 289) ≠ 2 := (fun hw => l2130 k hw a0)
    have s2133 : (v k 72 289) ≠ 3 := (fun hw => l2133 k hw a0)
    exact l288 k a1 s2128 s2130 s2133

private theorem l4694 (k : Nat) : ((v k 72 286) ≠ 0) → ((v k 72 287) ≠ 0) → False := by
    intro a0 a1
    have s2100 : (v k 72 287) ≠ 1 := (fun hw => l2100 k hw a0)
    have s2102 : (v k 72 287) ≠ 2 := (fun hw => l2102 k hw a0)
    have s2105 : (v k 72 287) ≠ 3 := (fun hw => l2105 k hw a0)
    exact l274 k a1 s2100 s2102 s2105

private theorem l4695 (k : Nat) : ((v k 432 1740) ≠ 1) → ((v k 432 1741) ≠ 0) → ((v k 432 1741) ≠ 1) → False := by
    intro a0 a1 a2
    have s3679 : (v k 432 1741) ≠ 2 := (fun hw => l3679 k hw a0)
    have s3682 : (v k 432 1741) ≠ 3 := (fun hw => l3682 k hw a0)
    exact l1317 k a1 a2 s3679 s3682

private theorem l4696 (k : Nat) : ((v k 432 1741) ≠ 0) → ((v k 432 1741) ≠ 1) → False := by
    intro a0 a1
    have s4695 : (v k 432 1740) = 1 := Classical.byContradiction (fun hw => l4695 k hw a0 a1)
    have s1311 : (v k 432 1740) ≠ 0 := (fun hw => l1311 k hw s4695)
    have s3678 : (v k 432 1741) ≠ 2 := (fun hw => l3678 k hw s1311)
    have s3681 : (v k 432 1741) ≠ 3 := (fun hw => l3681 k hw s1311)
    exact l1317 k a0 a1 s3678 s3681

private theorem l4698 (k : Nat) : ((v k 648 2525) = 2) → False := by
    intro a0
    have s3730 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l3730 k a0 hw)
    have s3731 : (v k 648 2524) = 1 := Classical.byContradiction (fun hw => l3731 k a0 hw)
    exact l1346 k s3730 s3731

private theorem l4699 (k : Nat) : ((v k 648 2525) = 3) → False := by
    intro a0
    have s3733 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l3733 k a0 hw)
    have s3735 : (v k 648 2524) = 2 := Classical.byContradiction (fun hw => l3735 k a0 hw)
    exact l1347 k s3733 s3735

private theorem l4701 (k : Nat) : ((v k 216 841) = 2) → False := by
    intro a0
    have s2756 : (v k 216 840) = 0 := Classical.byContradiction (fun hw => l2756 k a0 hw)
    have s2757 : (v k 216 840) = 1 := Classical.byContradiction (fun hw => l2757 k a0 hw)
    exact l737 k s2756 s2757

private theorem l4706 (k : Nat) : ((v k 108 433) = 2) → False := by
    intro a0
    have s2374 : (v k 108 432) = 0 := Classical.byContradiction (fun hw => l2374 k a0 hw)
    have s2375 : (v k 108 432) = 1 := Classical.byContradiction (fun hw => l2375 k a0 hw)
    exact l443 k s2374 s2375

private theorem l4708 (k : Nat) : ((v k 108 434) = 3) → ((v k 108 433) ≠ 1) → False := by
    intro a0 a1
    have s4706 : (v k 108 433) ≠ 2 := (fun hw => l4706 k hw)
    have s2392 : (v k 54 217) = 1 := Classical.byContradiction (fun hw => l2392 k a0 a1 hw)
    have s2393 : (v k 54 217) = 2 := Classical.byContradiction (fun hw => l2393 k a0 s4706 hw)
    exact l215 k s2392 s2393

private theorem l4709 (k : Nat) : ((v k 108 433) = 0) → ((v k 108 434) ≠ 2) → ((v k 108 434) ≠ 1) → False := by
    intro a0 a1 a2
    have s450 : (v k 108 433) ≠ 1 := (fun hw => l450 k a0 hw)
    have s2380 : (v k 108 434) ≠ 0 := (fun hw => l2380 k hw a0)
    have s456 : (v k 108 434) = 3 := Classical.byContradiction (fun hw => l456 k s2380 a2 a1 hw)
    exact l4708 k s456 s450

private theorem l4710 (k : Nat) : ((v k 108 433) = 3) → False := by
    intro a0
    have s2377 : (v k 108 432) = 0 := Classical.byContradiction (fun hw => l2377 k a0 hw)
    have s2379 : (v k 108 432) = 2 := Classical.byContradiction (fun hw => l2379 k a0 hw)
    exact l444 k s2377 s2379

private theorem l4711 (k : Nat) : ((v k 108 434) ≠ 2) → ((v k 108 434) ≠ 1) → False := by
    intro a0 a1
    have s4706 : (v k 108 433) ≠ 2 := (fun hw => l4706 k hw)
    have s4710 : (v k 108 433) ≠ 3 := (fun hw => l4710 k hw)
    have s4709 : (v k 108 433) ≠ 0 := (fun hw => l4709 k hw a0 a1)
    have s449 : (v k 108 433) = 1 := Classical.byContradiction (fun hw => l449 k s4709 hw s4706 s4710)
    have s2372 : (v k 108 432) = 0 := Classical.byContradiction (fun hw => l2372 k s449 hw)
    have s2353 : (v k 54 216) ≠ 0 := (fun hw => l2353 k s2372 hw)
    have s2024 : (v k 54 217) ≠ 1 := (fun hw => l2024 k hw s2353)
    have s2026 : (v k 54 217) ≠ 2 := (fun hw => l2026 k hw s2353)
    have s2029 : (v k 54 217) ≠ 3 := (fun hw => l2029 k hw s2353)
    have s211 : (v k 54 217) = 0 := Classical.byContradiction (fun hw => l211 k hw s2024 s2026 s2029)
    have s2393 : (v k 108 434) ≠ 3 := (fun hw => l2393 k hw s4706 s2026)
    have s2381 : (v k 108 434) ≠ 0 := (fun hw => l2381 k hw s211)
    exact l456 k s2381 a1 a0 s2393

private theorem l4712 (k : Nat) : ((v k 324 1285) = 2) → False := by
    intro a0
    have s3262 : (v k 324 1284) = 0 := Classical.byContradiction (fun hw => l3262 k a0 hw)
    have s3263 : (v k 324 1284) = 1 := Classical.byContradiction (fun hw => l3263 k a0 hw)
    exact l1038 k s3262 s3263

private theorem l4713 (k : Nat) : ((v k 324 1273) = 2) → False := by
    intro a0
    have s3126 : (v k 324 1272) = 0 := Classical.byContradiction (fun hw => l3126 k a0 hw)
    have s3127 : (v k 324 1272) = 1 := Classical.byContradiction (fun hw => l3127 k a0 hw)
    exact l961 k s3126 s3127

private theorem l4714 (k : Nat) : ((v k 162 637) = 2) → False := by
    intro a0
    have s2652 : (v k 162 636) = 0 := Classical.byContradiction (fun hw => l2652 k a0 hw)
    have s2653 : (v k 162 636) = 1 := Classical.byContradiction (fun hw => l2653 k a0 hw)
    exact l632 k s2652 s2653

private theorem l4716 (k : Nat) : ((v k 108 421) ≠ 1) → ((v k 216 842) ≠ 1) → ((v k 216 842) ≠ 0) → ((v k 216 841) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s2774 : (v k 216 842) ≠ 3 := (fun hw => l2774 k hw a3 a0)
    have s2770 : (v k 216 842) ≠ 2 := (fun hw => l2770 k hw a3 a0)
    exact l750 k a2 a1 s2770 s2774

private theorem l4717 (k : Nat) : ((v k 108 421) = 1) → ((v k 648 2526) = 0) → False := by
    intro a0 a1
    have s4699 : (v k 648 2525) ≠ 3 := (fun hw => l4699 k hw)
    have s4698 : (v k 648 2525) ≠ 2 := (fun hw => l4698 k hw)
    have s3736 : (v k 648 2525) ≠ 0 := (fun hw => l3736 k a1 hw)
    have s1352 : (v k 648 2525) = 1 := Classical.byContradiction (fun hw => l1352 k s3736 hw s4698 s4699)
    have s3728 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l3728 k s1352 hw)
    have s3713 : (v k 324 1262) ≠ 0 := (fun hw => l3713 k s3728 hw)
    have s3737 : (v k 324 1263) ≠ 0 := (fun hw => l3737 k a1 hw)
    have s373 : (v k 108 421) ≠ 0 := (fun hw => l373 k hw a0)
    have s3093 : (v k 324 1263) ≠ 1 := (fun hw => l3093 k hw a0)
    have s3097 : (v k 324 1263) ≠ 2 := (fun hw => l3097 k hw s3713 s373)
    have s3101 : (v k 324 1263) ≠ 3 := (fun hw => l3101 k hw s3713 s373)
    exact l939 k s3737 s3093 s3097 s3101

private theorem l4721 (k : Nat) : ((v k 324 1261) = 3) → False := by
    intro a0
    have s3073 : (v k 324 1260) = 0 := Classical.byContradiction (fun hw => l3073 k a0 hw)
    have s3075 : (v k 324 1260) = 2 := Classical.byContradiction (fun hw => l3075 k a0 hw)
    exact l920 k s3073 s3075

private theorem l4723 (k : Nat) : ((v k 162 649) = 2) → False := by
    intro a0
    have s2690 : (v k 162 648) = 0 := Classical.byContradiction (fun hw => l2690 k a0 hw)
    have s2691 : (v k 162 648) = 1 := Classical.byContradiction (fun hw => l2691 k a0 hw)
    exact l688 k s2690 s2691

private theorem l4727 (k : Nat) : ((v k 144 559) = 2) → False := by
    intro a0
    have s2430 : (v k 144 558) = 0 := Classical.byContradiction (fun hw => l2430 k a0 hw)
    have s2431 : (v k 144 558) = 1 := Classical.byContradiction (fun hw => l2431 k a0 hw)
    exact l478 k s2430 s2431

private theorem l4729 (k : Nat) : ((v k 72 280) = 3) → ((v k 36 140) ≠ 1) → False := by
    intro a0 a1
    have s2044 : (v k 72 279) = 1 := Classical.byContradiction (fun hw => l2044 k a0 hw a1)
    have s219 : (v k 72 279) ≠ 0 := (fun hw => l219 k hw s2044)
    have s222 : (v k 72 279) ≠ 2 := (fun hw => l222 k s2044 hw)
    have s2043 : (v k 36 140) = 0 := Classical.byContradiction (fun hw => l2043 k a0 s219 hw)
    have s2045 : (v k 36 140) = 2 := Classical.byContradiction (fun hw => l2045 k a0 s222 hw)
    exact l73 k s2043 s2045

private theorem l4730 (k : Nat) : ((v k 18 70) ≠ 0) → ((v k 18 71) ≠ 0) → False := by
    intro a0 a1
    have s1872 : (v k 18 71) ≠ 1 := (fun hw => l1872 k hw a0)
    have s1874 : (v k 18 71) ≠ 2 := (fun hw => l1874 k hw a0)
    have s1877 : (v k 18 71) ≠ 3 := (fun hw => l1877 k hw a0)
    exact l22 k a1 s1872 s1874 s1877

private theorem l4731 (k : Nat) : ((v k 36 140) = 3) → ((v k 18 70) = 0) → False := by
    intro a0 a1
    have s17 : (v k 18 70) ≠ 2 := (fun hw => l17 k a1 hw)
    have s16 : (v k 18 70) ≠ 1 := (fun hw => l16 k a1 hw)
    have s1916 : (v k 36 139) = 1 := Classical.byContradiction (fun hw => l1916 k a0 hw s16)
    have s1917 : (v k 36 139) = 2 := Classical.byContradiction (fun hw => l1917 k a0 hw s17)
    exact l68 k s1916 s1917

private theorem l4733 (k : Nat) : ((v k 24 94) ≠ 0) → ((v k 48 188) ≠ 0) → ((v k 48 187) ≠ 0) → False := by
    intro a0 a1 a2
    have s1970 : (v k 48 188) ≠ 1 := (fun hw => l1970 k hw a2 a0)
    have s1973 : (v k 48 188) ≠ 2 := (fun hw => l1973 k hw a2 a0)
    have s1977 : (v k 48 188) ≠ 3 := (fun hw => l1977 k hw a2 a0)
    exact l127 k a1 s1970 s1973 s1977

private theorem l4734 (k : Nat) : ((v k 12 47) ≠ 0) → ((v k 36 142) = 0) → False := by
    intro a0 a1
    have s1933 : (v k 18 71) ≠ 0 := (fun hw => l1933 k a1 hw)
    have s4730 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l4730 k hw s1933)
    have s1905 : (v k 36 140) ≠ 0 := (fun hw => l1905 k hw s4730)
    have s1932 : (v k 36 141) ≠ 0 := (fun hw => l1932 k a1 hw)
    have s1925 : (v k 36 141) ≠ 2 := (fun hw => l1925 k hw s1905 a0)
    have s1929 : (v k 36 141) ≠ 3 := (fun hw => l1929 k hw s1905 a0)
    have s1922 : (v k 36 141) ≠ 1 := (fun hw => l1922 k hw s1905 a0)
    exact l78 k s1932 s1922 s1925 s1929

private theorem l4735 (k : Nat) (h : Excluded k) : ((v k 324 1287) = 2) → ((v k 1296 5148) ≠ 2) → ((v k 72 286) = 0) → False := by
    intro a0 a1 a2
    have s4622 : (v k 108 427) ≠ 2 := (fun hw => l4622 k hw)
    have s4621 : (v k 108 427) ≠ 3 := (fun hw => l4621 k hw)
    have s4599 : (v k 1296 5147) ≠ 3 := (fun hw => l4599 k hw)
    have s4591 : (v k 1296 5148) ≠ 3 := (fun hw => l4591 k h hw)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a2 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s2341 : (v k 108 429) ≠ 1 := (fun hw => l2341 k hw s4650)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s2298 : (v k 108 426) ≠ 0 := (fun hw => l2298 k hw s1948)
    have s2316 : (v k 108 427) ≠ 1 := (fun hw => l2316 k hw s2298)
    have s414 : (v k 108 427) = 0 := Classical.byContradiction (fun hw => l414 k hw s2316 s4622 s4621)
    have s2324 : (v k 108 428) ≠ 0 := (fun hw => l2324 k hw s414)
    have s2345 : (v k 108 429) ≠ 2 := (fun hw => l2345 k hw s2324 s2085)
    have s2349 : (v k 108 429) ≠ 3 := (fun hw => l2349 k hw s2324 s2085)
    have s428 : (v k 108 429) = 0 := Classical.byContradiction (fun hw => l428 k hw s2341 s2345 s2349)
    have s3283 : (v k 324 1287) ≠ 0 := (fun hw => l3283 k hw s428)
    have s2084 : (v k 72 285) ≠ 0 := (fun hw => l2084 k a2 hw)
    have s4647 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l4647 k hw s2084)
    have s2926 : (v k 216 856) ≠ 0 := (fun hw => l2926 k hw s4647)
    have s2947 : (v k 216 857) ≠ 3 := (fun hw => l2947 k hw s2926)
    have s2944 : (v k 216 857) ≠ 2 := (fun hw => l2944 k hw s2926)
    have s2942 : (v k 216 857) ≠ 1 := (fun hw => l2942 k hw s2926)
    have s848 : (v k 216 857) = 0 := Classical.byContradiction (fun hw => l848 k hw s2942 s2944 s2947)
    have s3535 : (v k 432 1714) ≠ 0 := (fun hw => l3535 k hw s848)
    have s3550 : (v k 432 1715) ≠ 1 := (fun hw => l3550 k hw s3535)
    have s4640 : (v k 432 1715) = 0 := Classical.byContradiction (fun hw => l4640 k s3550 hw)
    have s4433 : (v k 1296 5145) ≠ 0 := (fun hw => l4433 k hw s4640)
    have s2952 : (v k 216 858) ≠ 0 := (fun hw => l2952 k hw a2)
    have s4648 : (v k 216 858) ≠ 2 := (fun hw => l4648 k s2084 s2085 hw s2341)
    have s268 : (v k 72 286) ≠ 1 := (fun hw => l268 k a2 hw)
    have s2966 : (v k 216 858) ≠ 3 := (fun hw => l2966 k hw s2942 s2341 s268)
    have s855 : (v k 216 858) = 1 := Classical.byContradiction (fun hw => l855 k s2952 hw s4648 s2966)
    have s3989 : (v k 648 2574) ≠ 1 := (fun hw => l3989 k hw s855)
    have s3947 : (v k 648 2571) ≠ 0 := (fun hw => l3947 k hw s848)
    have s3992 : (v k 648 2574) ≠ 2 := (fun hw => l3992 k hw a0)
    have s3290 : (v k 324 1286) = 1 := Classical.byContradiction (fun hw => l3290 k a0 hw s2341)
    have s1052 : (v k 324 1286) ≠ 0 := (fun hw => l1052 k hw s3290)
    have s4657 : (v k 648 2572) = 0 := Classical.byContradiction (fun hw => l4657 k s1052 s3947 hw)
    have s3974 : (v k 648 2573) ≠ 0 := (fun hw => l3974 k hw s4657)
    have s4453 : (v k 1296 5146) ≠ 2 := (fun hw => l4453 k hw s4433 s3974)
    have s4450 : (v k 1296 5146) ≠ 1 := (fun hw => l4450 k hw s4433 s3974)
    have s4457 : (v k 1296 5146) ≠ 3 := (fun hw => l4457 k hw s4433 s3974)
    have s3999 : (v k 648 2574) ≠ 3 := (fun hw => l3999 k hw s3974 s3283 s2952)
    have s1786 : (v k 1296 5146) = 0 := Classical.byContradiction (fun hw => l1786 k hw s4450 s4453 s4457)
    have s4465 : (v k 1296 5147) ≠ 2 := (fun hw => l4465 k hw s4450)
    have s1506 : (v k 648 2574) = 0 := Classical.byContradiction (fun hw => l1506 k hw s3989 s3992 s3999)
    have s4460 : (v k 1296 5147) ≠ 0 := (fun hw => l4460 k hw s1786)
    have s4471 : (v k 1296 5148) ≠ 0 := (fun hw => l4471 k hw s1506)
    have s1793 : (v k 1296 5147) = 1 := Classical.byContradiction (fun hw => l1793 k s4460 hw s4465 s4599)
    have s1800 : (v k 1296 5148) = 1 := Classical.byContradiction (fun hw => l1800 k s4471 hw a1 s4591)
    exact l4473 k s1800 s1793

private theorem l4736 (k : Nat) (h : Excluded k) : ((v k 324 1286) ≠ 0) → ((v k 1296 5148) ≠ 2) → ((v k 72 286) = 0) → False := by
    intro a0 a1 a2
    have s4622 : (v k 108 427) ≠ 2 := (fun hw => l4622 k hw)
    have s4621 : (v k 108 427) ≠ 3 := (fun hw => l4621 k hw)
    have s4591 : (v k 1296 5148) ≠ 3 := (fun hw => l4591 k h hw)
    have s4599 : (v k 1296 5147) ≠ 3 := (fun hw => l4599 k hw)
    have s4735 : (v k 324 1287) ≠ 2 := (fun hw => l4735 k h hw a1 a2)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a2 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s2341 : (v k 108 429) ≠ 1 := (fun hw => l2341 k hw s4650)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s2298 : (v k 108 426) ≠ 0 := (fun hw => l2298 k hw s1948)
    have s2316 : (v k 108 427) ≠ 1 := (fun hw => l2316 k hw s2298)
    have s414 : (v k 108 427) = 0 := Classical.byContradiction (fun hw => l414 k hw s2316 s4622 s4621)
    have s2324 : (v k 108 428) ≠ 0 := (fun hw => l2324 k hw s414)
    have s2345 : (v k 108 429) ≠ 2 := (fun hw => l2345 k hw s2324 s2085)
    have s2349 : (v k 108 429) ≠ 3 := (fun hw => l2349 k hw s2324 s2085)
    have s428 : (v k 108 429) = 0 := Classical.byContradiction (fun hw => l428 k hw s2341 s2345 s2349)
    have s3283 : (v k 324 1287) ≠ 0 := (fun hw => l3283 k hw s428)
    have s2084 : (v k 72 285) ≠ 0 := (fun hw => l2084 k a2 hw)
    have s4647 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l4647 k hw s2084)
    have s2926 : (v k 216 856) ≠ 0 := (fun hw => l2926 k hw s4647)
    have s2947 : (v k 216 857) ≠ 3 := (fun hw => l2947 k hw s2926)
    have s2944 : (v k 216 857) ≠ 2 := (fun hw => l2944 k hw s2926)
    have s2942 : (v k 216 857) ≠ 1 := (fun hw => l2942 k hw s2926)
    have s848 : (v k 216 857) = 0 := Classical.byContradiction (fun hw => l848 k hw s2942 s2944 s2947)
    have s3535 : (v k 432 1714) ≠ 0 := (fun hw => l3535 k hw s848)
    have s3550 : (v k 432 1715) ≠ 1 := (fun hw => l3550 k hw s3535)
    have s4640 : (v k 432 1715) = 0 := Classical.byContradiction (fun hw => l4640 k s3550 hw)
    have s4433 : (v k 1296 5145) ≠ 0 := (fun hw => l4433 k hw s4640)
    have s2952 : (v k 216 858) ≠ 0 := (fun hw => l2952 k hw a2)
    have s4648 : (v k 216 858) ≠ 2 := (fun hw => l4648 k s2084 s2085 hw s2341)
    have s268 : (v k 72 286) ≠ 1 := (fun hw => l268 k a2 hw)
    have s2966 : (v k 216 858) ≠ 3 := (fun hw => l2966 k hw s2942 s2341 s268)
    have s855 : (v k 216 858) = 1 := Classical.byContradiction (fun hw => l855 k s2952 hw s4648 s2966)
    have s3989 : (v k 648 2574) ≠ 1 := (fun hw => l3989 k hw s855)
    have s3947 : (v k 648 2571) ≠ 0 := (fun hw => l3947 k hw s848)
    have s3964 : (v k 648 2572) ≠ 1 := (fun hw => l3964 k hw s3947 a0)
    have s4657 : (v k 648 2572) = 0 := Classical.byContradiction (fun hw => l4657 k a0 s3947 hw)
    have s3979 : (v k 648 2573) ≠ 2 := (fun hw => l3979 k hw s3964)
    have s3974 : (v k 648 2573) ≠ 0 := (fun hw => l3974 k hw s4657)
    have s4001 : (v k 648 2574) ≠ 3 := (fun hw => l4001 k hw s3979 s4735 s4648)
    have s4453 : (v k 1296 5146) ≠ 2 := (fun hw => l4453 k hw s4433 s3974)
    have s4450 : (v k 1296 5146) ≠ 1 := (fun hw => l4450 k hw s4433 s3974)
    have s4457 : (v k 1296 5146) ≠ 3 := (fun hw => l4457 k hw s4433 s3974)
    have s3994 : (v k 648 2574) ≠ 2 := (fun hw => l3994 k hw s3974 s3283 s2952)
    have s1506 : (v k 648 2574) = 0 := Classical.byContradiction (fun hw => l1506 k hw s3989 s3994 s4001)
    have s1786 : (v k 1296 5146) = 0 := Classical.byContradiction (fun hw => l1786 k hw s4450 s4453 s4457)
    have s4465 : (v k 1296 5147) ≠ 2 := (fun hw => l4465 k hw s4450)
    have s4471 : (v k 1296 5148) ≠ 0 := (fun hw => l4471 k hw s1506)
    have s4460 : (v k 1296 5147) ≠ 0 := (fun hw => l4460 k hw s1786)
    have s1800 : (v k 1296 5148) = 1 := Classical.byContradiction (fun hw => l1800 k s4471 hw a1 s4591)
    have s1793 : (v k 1296 5147) = 1 := Classical.byContradiction (fun hw => l1793 k s4460 hw s4465 s4599)
    exact l4473 k s1800 s1793

private theorem l4737 (k : Nat) : ((v k 162 642) ≠ 0) → ((v k 162 643) ≠ 0) → False := by
    intro a0 a1
    have s2660 : (v k 162 643) ≠ 1 := (fun hw => l2660 k hw a0)
    have s2662 : (v k 162 643) ≠ 2 := (fun hw => l2662 k hw a0)
    have s2665 : (v k 162 643) ≠ 3 := (fun hw => l2665 k hw a0)
    exact l673 k a1 s2660 s2662 s2665

private theorem l4738 (k : Nat) : ((v k 324 1286) = 0) → False := by
    intro a0
    have s4712 : (v k 324 1285) ≠ 2 := (fun hw => l4712 k hw)
    have s3268 : (v k 324 1285) ≠ 0 := (fun hw => l3268 k a0 hw)
    have s3269 : (v k 162 643) ≠ 0 := (fun hw => l3269 k a0 hw)
    have s4737 : (v k 162 642) = 0 := Classical.byContradiction (fun hw => l4737 k hw s3269)
    have s3241 : (v k 324 1284) ≠ 0 := (fun hw => l3241 k hw s4737)
    have s3260 : (v k 324 1285) ≠ 1 := (fun hw => l3260 k hw s3241)
    have s3265 : (v k 324 1285) ≠ 3 := (fun hw => l3265 k hw s3241)
    exact l1044 k s3268 s3260 s4712 s3265

private theorem l4739 (k : Nat) : ((v k 144 566) ≠ 0) → ((v k 48 189) ≠ 0) → ((v k 144 567) ≠ 0) → False := by
    intro a0 a1 a2
    have s2496 : (v k 144 567) ≠ 1 := (fun hw => l2496 k hw a0 a1)
    have s2499 : (v k 144 567) ≠ 2 := (fun hw => l2499 k hw a0 a1)
    have s2503 : (v k 144 567) ≠ 3 := (fun hw => l2503 k hw a0 a1)
    exact l526 k a2 s2496 s2499 s2503

private theorem l4741 (k : Nat) : ((v k 324 1274) ≠ 0) → ((v k 648 2548) ≠ 0) → ((v k 648 2547) ≠ 0) → False := by
    intro a0 a1 a2
    have s3810 : (v k 648 2548) ≠ 1 := (fun hw => l3810 k hw a2 a0)
    have s3813 : (v k 648 2548) ≠ 2 := (fun hw => l3813 k hw a2 a0)
    have s3817 : (v k 648 2548) ≠ 3 := (fun hw => l3817 k hw a2 a0)
    exact l1401 k a1 s3810 s3813 s3817

private theorem l4742 (k : Nat) : ((v k 324 1272) ≠ 0) → ((v k 324 1273) ≠ 0) → False := by
    intro a0 a1
    have s4713 : (v k 324 1273) ≠ 2 := (fun hw => l4713 k hw)
    have s3124 : (v k 324 1273) ≠ 1 := (fun hw => l3124 k hw a0)
    have s3129 : (v k 324 1273) ≠ 3 := (fun hw => l3129 k hw a0)
    exact l967 k a1 s3124 s4713 s3129

private theorem l4743 (k : Nat) : ((v k 324 1274) = 0) → False := by
    intro a0
    have s4714 : (v k 162 637) ≠ 2 := (fun hw => l4714 k hw)
    have s3132 : (v k 324 1273) ≠ 0 := (fun hw => l3132 k a0 hw)
    have s3133 : (v k 162 637) ≠ 0 := (fun hw => l3133 k a0 hw)
    have s4742 : (v k 324 1272) = 0 := Classical.byContradiction (fun hw => l4742 k hw s3132)
    have s3105 : (v k 162 636) ≠ 0 := (fun hw => l3105 k s4742 hw)
    have s2650 : (v k 162 637) ≠ 1 := (fun hw => l2650 k hw s3105)
    have s2655 : (v k 162 637) ≠ 3 := (fun hw => l2655 k hw s3105)
    exact l638 k s3133 s2650 s4714 s2655

private theorem l4744 (k : Nat) (h : Excluded k) : ((v k 108 424) ≠ 0) → ((v k 1296 5100) ≠ 1) → ((v k 648 2550) ≠ 1) → ((v k 648 2549) ≠ 0) → ((v k 432 1700) ≠ 0) → ((v k 216 850) ≠ 0) → ((v k 432 1699) ≠ 2) → ((v k 216 849) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have s4588 : (v k 1296 5100) ≠ 3 := (fun hw => l4588 k h hw)
    have s2288 : (v k 108 425) ≠ 1 := (fun hw => l2288 k hw a0)
    have s2290 : (v k 108 425) ≠ 2 := (fun hw => l2290 k hw a0)
    have s2293 : (v k 108 425) ≠ 3 := (fun hw => l2293 k hw a0)
    have s2854 : (v k 216 850) ≠ 2 := (fun hw => l2854 k hw a7 s2288)
    have s2858 : (v k 216 850) ≠ 3 := (fun hw => l2858 k hw a7 s2288)
    have s400 : (v k 108 425) = 0 := Classical.byContradiction (fun hw => l400 k hw s2288 s2290 s2293)
    have s3463 : (v k 432 1700) ≠ 3 := (fun hw => l3463 k hw a6 s2854)
    have s799 : (v k 216 850) = 1 := Classical.byContradiction (fun hw => l799 k a5 hw s2854 s2858)
    have s3147 : (v k 324 1275) ≠ 0 := (fun hw => l3147 k hw s400)
    have s3453 : (v k 432 1700) ≠ 1 := (fun hw => l3453 k hw s799)
    have s3845 : (v k 648 2550) ≠ 3 := (fun hw => l3845 k hw a3 s3147 a5)
    have s3840 : (v k 648 2550) ≠ 2 := (fun hw => l3840 k hw a3 s3147 a5)
    have s1177 : (v k 432 1700) = 2 := Classical.byContradiction (fun hw => l1177 k a4 s3453 hw s3463)
    have s1415 : (v k 648 2550) = 0 := Classical.byContradiction (fun hw => l1415 k hw a2 s3840 s3845)
    have s4287 : (v k 1296 5100) ≠ 2 := (fun hw => l4287 k hw s1177)
    have s4279 : (v k 1296 5100) ≠ 0 := (fun hw => l4279 k hw s1415)
    exact l1688 k s4279 a1 s4287 s4588

private theorem l4745 (k : Nat) (h : Excluded k) : ((v k 144 566) = 0) → ((v k 216 848) ≠ 0) → ((v k 72 286) = 0) → False := by
    intro a0 a1 a2
    have s4738 : (v k 324 1286) ≠ 0 := (fun hw => l4738 k hw)
    have s4660 : (v k 216 853) ≠ 3 := (fun hw => l4660 k hw)
    have s4674 : (v k 1296 5099) ≠ 3 := (fun hw => l4674 k hw)
    have s4743 : (v k 324 1274) ≠ 0 := (fun hw => l4743 k hw)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a2 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s2298 : (v k 108 426) ≠ 0 := (fun hw => l2298 k hw s1948)
    have s2316 : (v k 108 427) ≠ 1 := (fun hw => l2316 k hw s2298)
    have s268 : (v k 72 286) ≠ 1 := (fun hw => l268 k a2 hw)
    have s2084 : (v k 72 285) ≠ 0 := (fun hw => l2084 k a2 hw)
    have s2341 : (v k 108 429) ≠ 1 := (fun hw => l2341 k hw s4650)
    have s4648 : (v k 216 858) ≠ 2 := (fun hw => l4648 k s2084 s2085 hw s2341)
    have s4647 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l4647 k hw s2084)
    have s2926 : (v k 216 856) ≠ 0 := (fun hw => l2926 k hw s4647)
    have s2947 : (v k 216 857) ≠ 3 := (fun hw => l2947 k hw s2926)
    have s2944 : (v k 216 857) ≠ 2 := (fun hw => l2944 k hw s2926)
    have s2942 : (v k 216 857) ≠ 1 := (fun hw => l2942 k hw s2926)
    have s848 : (v k 216 857) = 0 := Classical.byContradiction (fun hw => l848 k hw s2942 s2944 s2947)
    have s3535 : (v k 432 1714) ≠ 0 := (fun hw => l3535 k hw s848)
    have s3552 : (v k 432 1715) ≠ 2 := (fun hw => l3552 k hw s3535)
    have s2952 : (v k 216 858) ≠ 0 := (fun hw => l2952 k hw a2)
    have s2966 : (v k 216 858) ≠ 3 := (fun hw => l2966 k hw s2942 s2341 s268)
    have s855 : (v k 216 858) = 1 := Classical.byContradiction (fun hw => l855 k s2952 hw s4648 s2966)
    have s3562 : (v k 432 1716) ≠ 1 := (fun hw => l3562 k hw s855)
    have s3550 : (v k 432 1715) ≠ 1 := (fun hw => l3550 k hw s3535)
    have s4640 : (v k 432 1715) = 0 := Classical.byContradiction (fun hw => l4640 k s3550 hw)
    have s3558 : (v k 432 1716) ≠ 0 := (fun hw => l3558 k hw s4640)
    have s4736 : (v k 1296 5148) = 2 := Classical.byContradiction (fun hw => l4736 k h s4738 hw a2)
    have s4479 : (v k 432 1716) ≠ 2 := (fun hw => l4479 k s4736 hw)
    have s1247 : (v k 432 1716) = 3 := Classical.byContradiction (fun hw => l1247 k s3558 s3562 s4479 hw)
    have s3575 : (v k 144 572) = 2 := Classical.byContradiction (fun hw => l3575 k s1247 s3552 s4648 hw)
    have s2566 : (v k 144 571) = 1 := Classical.byContradiction (fun hw => l2566 k s3575 hw s268)
    have s2550 : (v k 144 570) = 0 := Classical.byContradiction (fun hw => l2550 k s2566 hw)
    have s2530 : (v k 144 569) ≠ 0 := (fun hw => l2530 k s2550 hw)
    have s4665 : (v k 144 568) = 0 := Classical.byContradiction (fun hw => l4665 k hw s2530)
    have s3466 : (v k 432 1704) ≠ 0 := (fun hw => l3466 k hw s4665)
    have s3489 : (v k 432 1705) ≠ 3 := (fun hw => l3489 k hw s3466)
    have s3486 : (v k 432 1705) ≠ 2 := (fun hw => l3486 k hw s3466)
    have s3484 : (v k 432 1705) ≠ 1 := (fun hw => l3484 k hw s3466)
    have s1198 : (v k 432 1705) = 0 := Classical.byContradiction (fun hw => l1198 k hw s3484 s3486 s3489)
    have s3492 : (v k 432 1706) ≠ 0 := (fun hw => l3492 k hw s1198)
    have s4659 : (v k 432 1707) = 0 := Classical.byContradiction (fun hw => l4659 k s3492 hw s2530)
    have s4377 : (v k 1296 5121) ≠ 0 := (fun hw => l4377 k hw s4659)
    have s4661 : (v k 648 2561) = 0 := Classical.byContradiction (fun hw => l4661 k h hw s4377 s2316)
    have s3918 : (v k 648 2560) ≠ 0 := (fun hw => l3918 k s4661 hw)
    have s4655 : (v k 216 854) ≠ 2 := (fun hw => l4655 k h hw s2316)
    have s4624 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4624 k s4655 hw)
    have s2900 : (v k 216 853) ≠ 1 := (fun hw => l2900 k s4624 hw)
    have s3504 : (v k 432 1706) ≠ 3 := (fun hw => l3504 k hw s3484 s2900)
    have s3500 : (v k 432 1706) ≠ 2 := (fun hw => l3500 k hw s3484 s2900)
    have s1205 : (v k 432 1706) = 1 := Classical.byContradiction (fun hw => l1205 k s3492 hw s3500 s3504)
    have s4339 : (v k 1296 5118) ≠ 1 := (fun hw => l4339 k hw s1205)
    have s4297 : (v k 1296 5115) ≠ 0 := (fun hw => l4297 k hw s1198)
    have s2479 : (v k 72 283) ≠ 0 := (fun hw => l2479 k a0 hw)
    have s3424 : (v k 432 1698) ≠ 0 := (fun hw => l3424 k hw a0)
    have s2836 : (v k 216 849) ≠ 1 := (fun hw => l2836 k hw a1 s2479)
    have s2839 : (v k 216 849) ≠ 2 := (fun hw => l2839 k hw a1 s2479)
    have s2843 : (v k 216 849) ≠ 3 := (fun hw => l2843 k hw a1 s2479)
    have s3444 : (v k 432 1699) ≠ 2 := (fun hw => l3444 k hw s3424)
    have s3447 : (v k 432 1699) ≠ 3 := (fun hw => l3447 k hw s3424)
    have s792 : (v k 216 849) = 0 := Classical.byContradiction (fun hw => l792 k hw s2836 s2839 s2843)
    have s2846 : (v k 216 850) ≠ 0 := (fun hw => l2846 k hw s792)
    have s3793 : (v k 648 2547) ≠ 0 := (fun hw => l3793 k hw s792)
    have s2862 : (v k 216 851) ≠ 1 := (fun hw => l2862 k hw s2846)
    have s2864 : (v k 216 851) ≠ 2 := (fun hw => l2864 k hw s2846)
    have s2867 : (v k 216 851) ≠ 3 := (fun hw => l2867 k hw s2846)
    have s806 : (v k 216 851) = 0 := Classical.byContradiction (fun hw => l806 k hw s2862 s2864 s2867)
    have s2870 : (v k 216 852) ≠ 0 := (fun hw => l2870 k hw s806)
    have s2892 : (v k 216 853) ≠ 2 := (fun hw => l2892 k hw s2870)
    have s4664 : (v k 648 2559) ≠ 3 := (fun hw => l4664 k hw s2892 s2900)
    have s820 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l820 k hw s2900 s2892 s4660)
    have s3891 : (v k 648 2559) ≠ 0 := (fun hw => l3891 k hw s820)
    have s4671 : (v k 1296 5120) ≠ 1 := (fun hw => l4671 k h hw s4339 s4297 s3918 s820)
    have s4668 : (v k 1296 5120) = 0 := Classical.byContradiction (fun hw => l4668 k h s4671 hw s4339 s3918 s4664 s3891)
    have s4642 : (v k 324 1280) = 0 := Classical.byContradiction (fun hw => l4642 k hw s4668)
    have s3212 : (v k 324 1279) ≠ 0 := (fun hw => l3212 k s4642 hw)
    have s4673 : (v k 324 1278) = 0 := Classical.byContradiction (fun hw => l4673 k hw s3212)
    have s3184 : (v k 324 1277) ≠ 0 := (fun hw => l3184 k s4673 hw)
    have s3442 : (v k 432 1699) ≠ 1 := (fun hw => l3442 k hw s3424)
    have s1170 : (v k 432 1699) = 0 := Classical.byContradiction (fun hw => l1170 k hw s3442 s3444 s3447)
    have s3810 : (v k 648 2548) ≠ 1 := (fun hw => l3810 k hw s3793 s4743)
    have s4741 : (v k 648 2548) = 0 := Classical.byContradiction (fun hw => l4741 k s4743 hw s3793)
    have s3450 : (v k 432 1700) ≠ 0 := (fun hw => l3450 k hw s1170)
    have s4241 : (v k 1296 5097) ≠ 0 := (fun hw => l4241 k hw s1170)
    have s3828 : (v k 648 2549) ≠ 3 := (fun hw => l3828 k hw s3810)
    have s3820 : (v k 648 2549) ≠ 0 := (fun hw => l3820 k hw s4741)
    have s4261 : (v k 1296 5098) ≠ 2 := (fun hw => l4261 k hw s4241 s3820)
    have s3825 : (v k 648 2549) ≠ 2 := (fun hw => l3825 k hw s3810)
    have s4258 : (v k 1296 5098) ≠ 1 := (fun hw => l4258 k hw s4241 s3820)
    have s4265 : (v k 1296 5098) ≠ 3 := (fun hw => l4265 k hw s4241 s3820)
    have s1408 : (v k 648 2549) = 1 := Classical.byContradiction (fun hw => l1408 k s3820 hw s3825 s3828)
    have s1674 : (v k 1296 5098) = 0 := Classical.byContradiction (fun hw => l1674 k hw s4258 s4261 s4265)
    have s4273 : (v k 1296 5099) ≠ 2 := (fun hw => l4273 k hw s4258)
    have s3833 : (v k 648 2550) ≠ 1 := (fun hw => l3833 k hw s1408)
    have s4268 : (v k 1296 5099) ≠ 0 := (fun hw => l4268 k hw s1674)
    have s1681 : (v k 1296 5099) = 1 := Classical.byContradiction (fun hw => l1681 k s4268 hw s4273 s4674)
    have s4281 : (v k 1296 5100) ≠ 1 := (fun hw => l4281 k hw s1681)
    have s4744 : (v k 108 424) = 0 := Classical.byContradiction (fun hw => l4744 k h hw s4281 s3833 s3820 s3450 s2846 s3444 s2836)
    have s2286 : (v k 108 425) ≠ 0 := (fun hw => l2286 k hw s4744)
    have s3150 : (v k 324 1275) ≠ 1 := (fun hw => l3150 k hw s4743 s2286)
    have s3153 : (v k 324 1275) ≠ 2 := (fun hw => l3153 k hw s4743 s2286)
    have s3157 : (v k 324 1275) ≠ 3 := (fun hw => l3157 k hw s4743 s2286)
    have s981 : (v k 324 1275) = 0 := Classical.byContradiction (fun hw => l981 k hw s3150 s3153 s3157)
    have s3160 : (v k 324 1276) ≠ 0 := (fun hw => l3160 k hw s981)
    have s3176 : (v k 324 1277) ≠ 1 := (fun hw => l3176 k hw s3160)
    have s3178 : (v k 324 1277) ≠ 2 := (fun hw => l3178 k hw s3160)
    have s3181 : (v k 324 1277) ≠ 3 := (fun hw => l3181 k hw s3160)
    exact l995 k s3184 s3176 s3178 s3181

private theorem l4747 (k : Nat) : ((v k 648 2525) ≠ 0) → ((v k 324 1263) ≠ 0) → ((v k 648 2526) ≠ 1) → ((v k 648 2526) ≠ 0) → ((v k 216 842) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s3746 : (v k 648 2526) ≠ 2 := (fun hw => l3746 k hw a0 a1 a4)
    have s3751 : (v k 648 2526) ≠ 3 := (fun hw => l3751 k hw a0 a1 a4)
    exact l1359 k a3 a2 s3746 s3751

private theorem l4749 (k : Nat) (h : Excluded k) : ((v k 216 853) ≠ 2) → ((v k 1296 5120) ≠ 0) → ((v k 72 286) = 0) → False := by
    intro a0 a1 a2
    have s4738 : (v k 324 1286) ≠ 0 := (fun hw => l4738 k hw)
    have s4660 : (v k 216 853) ≠ 3 := (fun hw => l4660 k hw)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a2 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s2298 : (v k 108 426) ≠ 0 := (fun hw => l2298 k hw s1948)
    have s2316 : (v k 108 427) ≠ 1 := (fun hw => l2316 k hw s2298)
    have s268 : (v k 72 286) ≠ 1 := (fun hw => l268 k a2 hw)
    have s2084 : (v k 72 285) ≠ 0 := (fun hw => l2084 k a2 hw)
    have s2341 : (v k 108 429) ≠ 1 := (fun hw => l2341 k hw s4650)
    have s4648 : (v k 216 858) ≠ 2 := (fun hw => l4648 k s2084 s2085 hw s2341)
    have s4647 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l4647 k hw s2084)
    have s2926 : (v k 216 856) ≠ 0 := (fun hw => l2926 k hw s4647)
    have s2947 : (v k 216 857) ≠ 3 := (fun hw => l2947 k hw s2926)
    have s2944 : (v k 216 857) ≠ 2 := (fun hw => l2944 k hw s2926)
    have s2942 : (v k 216 857) ≠ 1 := (fun hw => l2942 k hw s2926)
    have s848 : (v k 216 857) = 0 := Classical.byContradiction (fun hw => l848 k hw s2942 s2944 s2947)
    have s3535 : (v k 432 1714) ≠ 0 := (fun hw => l3535 k hw s848)
    have s3552 : (v k 432 1715) ≠ 2 := (fun hw => l3552 k hw s3535)
    have s2952 : (v k 216 858) ≠ 0 := (fun hw => l2952 k hw a2)
    have s2966 : (v k 216 858) ≠ 3 := (fun hw => l2966 k hw s2942 s2341 s268)
    have s855 : (v k 216 858) = 1 := Classical.byContradiction (fun hw => l855 k s2952 hw s4648 s2966)
    have s3562 : (v k 432 1716) ≠ 1 := (fun hw => l3562 k hw s855)
    have s3550 : (v k 432 1715) ≠ 1 := (fun hw => l3550 k hw s3535)
    have s4640 : (v k 432 1715) = 0 := Classical.byContradiction (fun hw => l4640 k s3550 hw)
    have s3558 : (v k 432 1716) ≠ 0 := (fun hw => l3558 k hw s4640)
    have s4736 : (v k 1296 5148) = 2 := Classical.byContradiction (fun hw => l4736 k h s4738 hw a2)
    have s4479 : (v k 432 1716) ≠ 2 := (fun hw => l4479 k s4736 hw)
    have s1247 : (v k 432 1716) = 3 := Classical.byContradiction (fun hw => l1247 k s3558 s3562 s4479 hw)
    have s3575 : (v k 144 572) = 2 := Classical.byContradiction (fun hw => l3575 k s1247 s3552 s4648 hw)
    have s2566 : (v k 144 571) = 1 := Classical.byContradiction (fun hw => l2566 k s3575 hw s268)
    have s2550 : (v k 144 570) = 0 := Classical.byContradiction (fun hw => l2550 k s2566 hw)
    have s2530 : (v k 144 569) ≠ 0 := (fun hw => l2530 k s2550 hw)
    have s4665 : (v k 144 568) = 0 := Classical.byContradiction (fun hw => l4665 k hw s2530)
    have s3466 : (v k 432 1704) ≠ 0 := (fun hw => l3466 k hw s4665)
    have s3489 : (v k 432 1705) ≠ 3 := (fun hw => l3489 k hw s3466)
    have s3486 : (v k 432 1705) ≠ 2 := (fun hw => l3486 k hw s3466)
    have s3484 : (v k 432 1705) ≠ 1 := (fun hw => l3484 k hw s3466)
    have s1198 : (v k 432 1705) = 0 := Classical.byContradiction (fun hw => l1198 k hw s3484 s3486 s3489)
    have s3492 : (v k 432 1706) ≠ 0 := (fun hw => l3492 k hw s1198)
    have s4659 : (v k 432 1707) = 0 := Classical.byContradiction (fun hw => l4659 k s3492 hw s2530)
    have s4377 : (v k 1296 5121) ≠ 0 := (fun hw => l4377 k hw s4659)
    have s4661 : (v k 648 2561) = 0 := Classical.byContradiction (fun hw => l4661 k h hw s4377 s2316)
    have s3918 : (v k 648 2560) ≠ 0 := (fun hw => l3918 k s4661 hw)
    have s4655 : (v k 216 854) ≠ 2 := (fun hw => l4655 k h hw s2316)
    have s4624 : (v k 216 854) = 1 := Classical.byContradiction (fun hw => l4624 k s4655 hw)
    have s2900 : (v k 216 853) ≠ 1 := (fun hw => l2900 k s4624 hw)
    have s3504 : (v k 432 1706) ≠ 3 := (fun hw => l3504 k hw s3484 s2900)
    have s3500 : (v k 432 1706) ≠ 2 := (fun hw => l3500 k hw s3484 s2900)
    have s1205 : (v k 432 1706) = 1 := Classical.byContradiction (fun hw => l1205 k s3492 hw s3500 s3504)
    have s4339 : (v k 1296 5118) ≠ 1 := (fun hw => l4339 k hw s1205)
    have s4297 : (v k 1296 5115) ≠ 0 := (fun hw => l4297 k hw s1198)
    have s4664 : (v k 648 2559) ≠ 3 := (fun hw => l4664 k hw a0 s2900)
    have s820 : (v k 216 853) = 0 := Classical.byContradiction (fun hw => l820 k hw s2900 a0 s4660)
    have s3891 : (v k 648 2559) ≠ 0 := (fun hw => l3891 k hw s820)
    have s4671 : (v k 1296 5120) ≠ 1 := (fun hw => l4671 k h hw s4339 s4297 s3918 s820)
    exact l4668 k h s4671 a1 s4339 s3918 s4664 s3891

private theorem l4750 (k : Nat) : ((v k 216 853) = 2) → False := by
    intro a0
    have s2892 : (v k 216 852) = 0 := Classical.byContradiction (fun hw => l2892 k a0 hw)
    have s2893 : (v k 216 852) = 1 := Classical.byContradiction (fun hw => l2893 k a0 hw)
    exact l814 k s2892 s2893

private theorem l4751 (k : Nat) : ((v k 324 1276) ≠ 0) → ((v k 324 1277) ≠ 0) → False := by
    intro a0 a1
    have s3176 : (v k 324 1277) ≠ 1 := (fun hw => l3176 k hw a0)
    have s3178 : (v k 324 1277) ≠ 2 := (fun hw => l3178 k hw a0)
    have s3181 : (v k 324 1277) ≠ 3 := (fun hw => l3181 k hw a0)
    exact l995 k a1 s3176 s3178 s3181

private theorem l4752 (k : Nat) : ((v k 108 425) ≠ 0) → ((v k 324 1275) ≠ 0) → False := by
    intro a0 a1
    have s4743 : (v k 324 1274) ≠ 0 := (fun hw => l4743 k hw)
    have s3150 : (v k 324 1275) ≠ 1 := (fun hw => l3150 k hw s4743 a0)
    have s3153 : (v k 324 1275) ≠ 2 := (fun hw => l3153 k hw s4743 a0)
    have s3157 : (v k 324 1275) ≠ 3 := (fun hw => l3157 k hw s4743 a0)
    exact l981 k a1 s3150 s3153 s3157

private theorem l4754 (k : Nat) (h : Excluded k) : ((v k 216 849) = 0) → ((v k 1296 5098) ≠ 1) → ((v k 648 2550) ≠ 1) → ((v k 648 2549) ≠ 0) → ((v k 108 425) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4674 : (v k 1296 5099) ≠ 3 := (fun hw => l4674 k hw)
    have s4273 : (v k 1296 5099) ≠ 2 := (fun hw => l4273 k hw a1)
    have s2847 : (v k 216 850) ≠ 0 := (fun hw => l2847 k hw a4)
    have s2286 : (v k 108 424) ≠ 0 := (fun hw => l2286 k a4 hw)
    have s793 : (v k 216 849) ≠ 1 := (fun hw => l793 k a0 hw)
    have s3423 : (v k 432 1698) ≠ 0 := (fun hw => l3423 k hw a0)
    have s3442 : (v k 432 1699) ≠ 1 := (fun hw => l3442 k hw s3423)
    have s3444 : (v k 432 1699) ≠ 2 := (fun hw => l3444 k hw s3423)
    have s3447 : (v k 432 1699) ≠ 3 := (fun hw => l3447 k hw s3423)
    have s1170 : (v k 432 1699) = 0 := Classical.byContradiction (fun hw => l1170 k hw s3442 s3444 s3447)
    have s3450 : (v k 432 1700) ≠ 0 := (fun hw => l3450 k hw s1170)
    have s4241 : (v k 1296 5097) ≠ 0 := (fun hw => l4241 k hw s1170)
    have s4744 : (v k 1296 5100) = 1 := Classical.byContradiction (fun hw => l4744 k h s2286 hw a2 a3 s3450 s2847 s3444 s793)
    have s4265 : (v k 1296 5098) ≠ 3 := (fun hw => l4265 k hw s4241 a3)
    have s4261 : (v k 1296 5098) ≠ 2 := (fun hw => l4261 k hw s4241 a3)
    have s4281 : (v k 1296 5099) ≠ 1 := (fun hw => l4281 k s4744 hw)
    have s1674 : (v k 1296 5098) = 0 := Classical.byContradiction (fun hw => l1674 k hw a1 s4261 s4265)
    have s1681 : (v k 1296 5099) = 0 := Classical.byContradiction (fun hw => l1681 k hw s4281 s4273 s4674)
    exact l4268 k s1681 s1674

private theorem l4757 (k : Nat) : ((v k 72 283) ≠ 0) → ((v k 216 849) ≠ 1) → ((v k 216 849) ≠ 0) → ((v k 216 848) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2839 : (v k 216 849) ≠ 2 := (fun hw => l2839 k hw a3 a0)
    have s2843 : (v k 216 849) ≠ 3 := (fun hw => l2843 k hw a3 a0)
    exact l792 k a2 a1 s2839 s2843

private theorem l4758 (k : Nat) : ((v k 162 630) ≠ 0) → ((v k 162 631) ≠ 0) → False := by
    intro a0 a1
    have s2640 : (v k 162 631) ≠ 1 := (fun hw => l2640 k hw a0)
    have s2642 : (v k 162 631) ≠ 2 := (fun hw => l2642 k hw a0)
    have s2645 : (v k 162 631) ≠ 3 := (fun hw => l2645 k hw a0)
    exact l624 k a1 s2640 s2642 s2645

private theorem l4759 (k : Nat) : ((v k 324 1262) = 0) → False := by
    intro a0
    have s4721 : (v k 324 1261) ≠ 3 := (fun hw => l4721 k hw)
    have s3076 : (v k 324 1261) ≠ 0 := (fun hw => l3076 k a0 hw)
    have s3077 : (v k 162 631) ≠ 0 := (fun hw => l3077 k a0 hw)
    have s4758 : (v k 162 630) = 0 := Classical.byContradiction (fun hw => l4758 k hw s3077)
    have s3049 : (v k 324 1260) ≠ 0 := (fun hw => l3049 k hw s4758)
    have s3068 : (v k 324 1261) ≠ 1 := (fun hw => l3068 k hw s3049)
    have s3070 : (v k 324 1261) ≠ 2 := (fun hw => l3070 k hw s3049)
    exact l925 k s3076 s3068 s3070 s4721

private theorem l4760 (k : Nat) : ((v k 108 421) = 2) → False := by
    intro a0
    have s2252 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2252 k a0 hw)
    have s2253 : (v k 108 420) = 1 := Classical.byContradiction (fun hw => l2253 k a0 hw)
    exact l366 k s2252 s2253

private theorem l4762 (k : Nat) : ((v k 108 421) = 3) → False := by
    intro a0
    have s2255 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2255 k a0 hw)
    have s2257 : (v k 108 420) = 2 := Classical.byContradiction (fun hw => l2257 k a0 hw)
    exact l367 k s2255 s2257

private theorem l4763 (k : Nat) (h : Excluded k) : ((v k 108 421) ≠ 1) → ((v k 1296 5052) ≠ 1) → ((v k 648 2525) ≠ 0) → ((v k 432 1684) ≠ 0) → ((v k 432 1683) ≠ 2) → ((v k 216 842) ≠ 0) → ((v k 216 841) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s4699 : (v k 648 2525) ≠ 3 := (fun hw => l4699 k hw)
    have s4698 : (v k 648 2525) ≠ 2 := (fun hw => l4698 k hw)
    have s4760 : (v k 108 421) ≠ 2 := (fun hw => l4760 k hw)
    have s4762 : (v k 108 421) ≠ 3 := (fun hw => l4762 k hw)
    have s4586 : (v k 1296 5052) ≠ 3 := (fun hw => l4586 k h hw)
    have s1352 : (v k 648 2525) = 1 := Classical.byContradiction (fun hw => l1352 k a2 hw s4698 s4699)
    have s3739 : (v k 648 2526) ≠ 1 := (fun hw => l3739 k hw s1352)
    have s2770 : (v k 216 842) ≠ 2 := (fun hw => l2770 k hw a6 a0)
    have s4716 : (v k 216 842) = 1 := Classical.byContradiction (fun hw => l4716 k a0 hw a5 a6)
    have s372 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l372 k hw a0 s4760 s4762)
    have s3393 : (v k 432 1684) ≠ 3 := (fun hw => l3393 k hw a4 s2770)
    have s3383 : (v k 432 1684) ≠ 1 := (fun hw => l3383 k hw s4716)
    have s3091 : (v k 324 1263) ≠ 0 := (fun hw => l3091 k hw s372)
    have s1135 : (v k 432 1684) = 2 := Classical.byContradiction (fun hw => l1135 k a3 s3383 hw s3393)
    have s4747 : (v k 648 2526) = 0 := Classical.byContradiction (fun hw => l4747 k a2 s3091 s3739 hw a5)
    have s4175 : (v k 1296 5052) ≠ 2 := (fun hw => l4175 k hw s1135)
    have s4167 : (v k 1296 5052) ≠ 0 := (fun hw => l4167 k hw s4747)
    exact l1618 k s4167 a1 s4175 s4586

private theorem l4764 (k : Nat) : ((v k 108 418) ≠ 0) → ((v k 108 419) ≠ 0) → False := by
    intro a0 a1
    have s2222 : (v k 108 419) ≠ 1 := (fun hw => l2222 k hw a0)
    have s2224 : (v k 108 419) ≠ 2 := (fun hw => l2224 k hw a0)
    have s2227 : (v k 108 419) ≠ 3 := (fun hw => l2227 k hw a0)
    exact l358 k a1 s2222 s2224 s2227

private theorem l4765 (k : Nat) : ((v k 36 139) = 1) → ((v k 108 417) ≠ 0) → False := by
    intro a0 a1
    have s65 : (v k 36 139) ≠ 0 := (fun hw => l65 k hw a0)
    have s1896 : (v k 36 138) = 0 := Classical.byContradiction (fun hw => l1896 k a0 hw)
    have s2195 : (v k 108 417) ≠ 1 := (fun hw => l2195 k hw a0)
    have s2152 : (v k 108 414) ≠ 0 := (fun hw => l2152 k hw s1896)
    have s2170 : (v k 108 415) ≠ 1 := (fun hw => l2170 k hw s2152)
    have s2172 : (v k 108 415) ≠ 2 := (fun hw => l2172 k hw s2152)
    have s2175 : (v k 108 415) ≠ 3 := (fun hw => l2175 k hw s2152)
    have s330 : (v k 108 415) = 0 := Classical.byContradiction (fun hw => l330 k hw s2170 s2172 s2175)
    have s2178 : (v k 108 416) ≠ 0 := (fun hw => l2178 k hw s330)
    have s2199 : (v k 108 417) ≠ 2 := (fun hw => l2199 k hw s2178 s65)
    have s2203 : (v k 108 417) ≠ 3 := (fun hw => l2203 k hw s2178 s65)
    exact l344 k a1 s2195 s2199 s2203

private theorem l4766 (k : Nat) : ((v k 72 281) ≠ 0) → ((v k 72 282) ≠ 2) → ((v k 72 282) ≠ 0) → ((v k 36 142) = 0) → False := by
    intro a0 a1 a2 a3
    have s4734 : (v k 12 47) = 0 := Classical.byContradiction (fun hw => l4734 k hw a3)
    have s1881 : (v k 24 94) ≠ 0 := (fun hw => l1881 k hw s4734)
    have s1932 : (v k 36 141) ≠ 0 := (fun hw => l1932 k a3 hw)
    have s2062 : (v k 72 282) ≠ 1 := (fun hw => l2062 k hw a0 s1932 s1881)
    have s2071 : (v k 72 282) ≠ 3 := (fun hw => l2071 k hw a0 s1932 s1881)
    exact l239 k a2 s2062 a1 s2071

private theorem l4767 (k : Nat) : ((v k 72 280) = 2) → ((v k 144 560) ≠ 1) → ((v k 72 280) ≠ 1) → ((v k 36 140) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4727 : (v k 144 559) ≠ 2 := (fun hw => l4727 k hw)
    have s2039 : (v k 72 279) = 0 := Classical.byContradiction (fun hw => l2039 k a0 hw a3)
    have s2442 : (v k 144 560) ≠ 2 := (fun hw => l2442 k hw a0)
    have s2409 : (v k 144 558) ≠ 0 := (fun hw => l2409 k hw s2039)
    have s2428 : (v k 144 559) ≠ 1 := (fun hw => l2428 k hw s2409)
    have s2433 : (v k 144 559) ≠ 3 := (fun hw => l2433 k hw s2409)
    have s2448 : (v k 144 560) ≠ 3 := (fun hw => l2448 k hw s2428 a2)
    have s484 : (v k 144 559) = 0 := Classical.byContradiction (fun hw => l484 k hw s2428 s4727 s2433)
    have s491 : (v k 144 560) = 0 := Classical.byContradiction (fun hw => l491 k hw a1 s2442 s2448)
    exact l2436 k s491 s484

private theorem l4768 (k : Nat) : ((v k 72 280) = 3) → ((v k 36 140) ≠ 2) → ((v k 36 140) ≠ 0) → False := by
    intro a0 a1 a2
    have s2043 : (v k 72 279) = 0 := Classical.byContradiction (fun hw => l2043 k a0 hw a2)
    have s2045 : (v k 72 279) = 2 := Classical.byContradiction (fun hw => l2045 k a0 hw a1)
    exact l220 k s2043 s2045

private theorem l4769 (k : Nat) (h : Excluded k) : ((v k 72 281) = 0) → ((v k 72 280) ≠ 3) → ((v k 72 280) ≠ 1) → ((v k 1296 5058) ≠ 1) → ((v k 648 2528) ≠ 0) → ((v k 216 843) ≠ 2) → ((v k 216 842) ≠ 1) → ((v k 432 1686) ≠ 0) → ((v k 36 140) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have s4587 : (v k 1296 5058) ≠ 3 := (fun hw => l4587 k h hw)
    have s4679 : (v k 432 1685) ≠ 2 := (fun hw => l4679 k hw)
    have s233 : (v k 72 281) ≠ 1 := (fun hw => l233 k a0 hw)
    have s2046 : (v k 72 280) ≠ 0 := (fun hw => l2046 k a0 hw)
    have s2777 : (v k 216 843) ≠ 0 := (fun hw => l2777 k hw a0)
    have s2788 : (v k 216 843) ≠ 3 := (fun hw => l2788 k hw a6 s233)
    have s225 : (v k 72 280) = 2 := Classical.byContradiction (fun hw => l225 k s2046 a2 hw a1)
    have s3789 : (v k 648 2529) ≠ 3 := (fun hw => l3789 k hw a4 s2777)
    have s3782 : (v k 648 2529) ≠ 1 := (fun hw => l3782 k hw a4 s2777)
    have s3785 : (v k 648 2529) ≠ 2 := (fun hw => l3785 k hw a4 s2777)
    have s757 : (v k 216 843) = 1 := Classical.byContradiction (fun hw => l757 k s2777 hw a5 s2788)
    have s4767 : (v k 144 560) = 1 := Classical.byContradiction (fun hw => l4767 k s225 hw a2 a8)
    have s1380 : (v k 648 2529) = 0 := Classical.byContradiction (fun hw => l1380 k hw s3782 s3785 s3789)
    have s3408 : (v k 432 1686) ≠ 1 := (fun hw => l3408 k hw s757)
    have s2452 : (v k 144 561) ≠ 1 := (fun hw => l2452 k hw s4767)
    have s4223 : (v k 1296 5058) ≠ 0 := (fun hw => l4223 k hw s1380)
    have s2472 : (v k 144 562) ≠ 2 := (fun hw => l2472 k hw s2452 s233)
    have s1653 : (v k 1296 5058) = 2 := Classical.byContradiction (fun hw => l1653 k s4223 a3 hw s4587)
    have s3421 : (v k 432 1686) ≠ 3 := (fun hw => l3421 k hw s4679 a5 s2472)
    have s4231 : (v k 432 1686) ≠ 2 := (fun hw => l4231 k s1653 hw)
    exact l1149 k a7 s3408 s4231 s3421

private theorem l4770 (k : Nat) (h : Excluded k) : ((v k 648 2549) ≠ 0) → ((v k 216 849) = 0) → ((v k 324 1275) ≠ 0) → False := by
    intro a0 a1 a2
    have s4743 : (v k 324 1274) ≠ 0 := (fun hw => l4743 k hw)
    have s3793 : (v k 648 2547) ≠ 0 := (fun hw => l3793 k hw a1)
    have s3810 : (v k 648 2548) ≠ 1 := (fun hw => l3810 k hw s3793 s4743)
    have s3828 : (v k 648 2549) ≠ 3 := (fun hw => l3828 k hw s3810)
    have s3825 : (v k 648 2549) ≠ 2 := (fun hw => l3825 k hw s3810)
    have s4752 : (v k 108 425) = 0 := Classical.byContradiction (fun hw => l4752 k hw a2)
    have s2847 : (v k 216 850) ≠ 0 := (fun hw => l2847 k hw s4752)
    have s3836 : (v k 648 2550) ≠ 1 := (fun hw => l3836 k hw a0 a2 s2847)
    have s4754 : (v k 1296 5098) = 1 := Classical.byContradiction (fun hw => l4754 k h a1 hw s3836 a0 s4752)
    have s4257 : (v k 648 2549) ≠ 1 := (fun hw => l4257 k s4754 hw)
    exact l1408 k a0 s4257 s3825 s3828

private theorem l4771 (k : Nat) (h : Excluded k) : ((v k 216 849) = 0) → ((v k 324 1275) ≠ 0) → False := by
    intro a0 a1
    have s4743 : (v k 324 1274) ≠ 0 := (fun hw => l4743 k hw)
    have s3793 : (v k 648 2547) ≠ 0 := (fun hw => l3793 k hw a0)
    have s4741 : (v k 648 2548) = 0 := Classical.byContradiction (fun hw => l4741 k s4743 hw s3793)
    have s4770 : (v k 648 2549) = 0 := Classical.byContradiction (fun hw => l4770 k h hw a0 a1)
    exact l3820 k s4770 s4741

private theorem l4772 (k : Nat) (h : Excluded k) : ((v k 72 283) ≠ 0) → ((v k 72 286) = 0) → False := by
    intro a0 a1
    have s4750 : (v k 216 853) ≠ 2 := (fun hw => l4750 k hw)
    have s4749 : (v k 1296 5120) = 0 := Classical.byContradiction (fun hw => l4749 k h s4750 hw a1)
    have s4642 : (v k 324 1280) = 0 := Classical.byContradiction (fun hw => l4642 k hw s4749)
    have s3212 : (v k 324 1279) ≠ 0 := (fun hw => l3212 k s4642 hw)
    have s4673 : (v k 324 1278) = 0 := Classical.byContradiction (fun hw => l4673 k hw s3212)
    have s3184 : (v k 324 1277) ≠ 0 := (fun hw => l3184 k s4673 hw)
    have s4751 : (v k 324 1276) = 0 := Classical.byContradiction (fun hw => l4751 k hw s3184)
    have s3160 : (v k 324 1275) ≠ 0 := (fun hw => l3160 k s4751 hw)
    have s4771 : (v k 216 849) ≠ 0 := (fun hw => l4771 k h hw s3160)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a1 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s1932 : (v k 36 141) ≠ 0 := (fun hw => l1932 k s1948 hw)
    have s1933 : (v k 18 71) ≠ 0 := (fun hw => l1933 k s1948 hw)
    have s4730 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l4730 k hw s1933)
    have s1996 : (v k 54 210) ≠ 0 := (fun hw => l1996 k hw s4730)
    have s2019 : (v k 54 211) ≠ 3 := (fun hw => l2019 k hw s1996)
    have s2016 : (v k 54 211) ≠ 2 := (fun hw => l2016 k hw s1996)
    have s2014 : (v k 54 211) ≠ 1 := (fun hw => l2014 k hw s1996)
    have s183 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l183 k hw s2014 s2016 s2019)
    have s2259 : (v k 108 422) ≠ 0 := (fun hw => l2259 k hw s183)
    have s2283 : (v k 108 423) ≠ 3 := (fun hw => l2283 k hw s2259 s1932)
    have s2276 : (v k 108 423) ≠ 1 := (fun hw => l2276 k hw s2259 s1932)
    have s2279 : (v k 108 423) ≠ 2 := (fun hw => l2279 k hw s2259 s1932)
    have s386 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l386 k hw s2276 s2279 s2283)
    have s2791 : (v k 216 846) ≠ 0 := (fun hw => l2791 k hw s386)
    have s2815 : (v k 216 847) ≠ 3 := (fun hw => l2815 k hw s2791)
    have s2810 : (v k 216 847) ≠ 1 := (fun hw => l2810 k hw s2791)
    have s2812 : (v k 216 847) ≠ 2 := (fun hw => l2812 k hw s2791)
    have s778 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l778 k hw s2810 s2812 s2815)
    have s2818 : (v k 216 848) ≠ 0 := (fun hw => l2818 k hw s778)
    have s2836 : (v k 216 849) ≠ 1 := (fun hw => l2836 k hw s2818 a0)
    exact l4757 k a0 s2836 s4771 s2818

private theorem l4773 (k : Nat) (h : Excluded k) : ((v k 72 281) ≠ 0) → ((v k 72 286) = 0) → False := by
    intro a0 a1
    have s4772 : (v k 72 283) = 0 := Classical.byContradiction (fun hw => l4772 k h hw a1)
    have s2074 : (v k 72 282) ≠ 0 := (fun hw => l2074 k s4772 hw)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a1 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s4734 : (v k 12 47) = 0 := Classical.byContradiction (fun hw => l4734 k hw s1948)
    have s1881 : (v k 24 94) ≠ 0 := (fun hw => l1881 k hw s4734)
    have s1932 : (v k 36 141) ≠ 0 := (fun hw => l1932 k s1948 hw)
    have s2066 : (v k 72 282) ≠ 2 := (fun hw => l2066 k hw a0 s1932 s1881)
    exact l4766 k a0 s2066 s2074 s1948

private theorem l4774 (k : Nat) (h : Excluded k) : ((v k 72 280) = 1) → ((v k 72 286) = 0) → False := by
    intro a0 a1
    have s4738 : (v k 324 1286) ≠ 0 := (fun hw => l4738 k hw)
    have s4760 : (v k 108 421) ≠ 2 := (fun hw => l4760 k hw)
    have s4762 : (v k 108 421) ≠ 3 := (fun hw => l4762 k hw)
    have s4701 : (v k 216 841) ≠ 2 := (fun hw => l4701 k hw)
    have s4759 : (v k 324 1262) ≠ 0 := (fun hw => l4759 k hw)
    have s4683 : (v k 1296 5051) ≠ 3 := (fun hw => l4683 k hw)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a1 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s4734 : (v k 12 47) = 0 := Classical.byContradiction (fun hw => l4734 k hw s1948)
    have s1881 : (v k 24 94) ≠ 0 := (fun hw => l1881 k hw s4734)
    have s268 : (v k 72 286) ≠ 1 := (fun hw => l268 k a1 hw)
    have s2084 : (v k 72 285) ≠ 0 := (fun hw => l2084 k a1 hw)
    have s2341 : (v k 108 429) ≠ 1 := (fun hw => l2341 k hw s4650)
    have s4648 : (v k 216 858) ≠ 2 := (fun hw => l4648 k s2084 s2085 hw s2341)
    have s4647 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l4647 k hw s2084)
    have s2926 : (v k 216 856) ≠ 0 := (fun hw => l2926 k hw s4647)
    have s2947 : (v k 216 857) ≠ 3 := (fun hw => l2947 k hw s2926)
    have s2944 : (v k 216 857) ≠ 2 := (fun hw => l2944 k hw s2926)
    have s2942 : (v k 216 857) ≠ 1 := (fun hw => l2942 k hw s2926)
    have s848 : (v k 216 857) = 0 := Classical.byContradiction (fun hw => l848 k hw s2942 s2944 s2947)
    have s3535 : (v k 432 1714) ≠ 0 := (fun hw => l3535 k hw s848)
    have s3552 : (v k 432 1715) ≠ 2 := (fun hw => l3552 k hw s3535)
    have s2952 : (v k 216 858) ≠ 0 := (fun hw => l2952 k hw a1)
    have s2966 : (v k 216 858) ≠ 3 := (fun hw => l2966 k hw s2942 s2341 s268)
    have s855 : (v k 216 858) = 1 := Classical.byContradiction (fun hw => l855 k s2952 hw s4648 s2966)
    have s3562 : (v k 432 1716) ≠ 1 := (fun hw => l3562 k hw s855)
    have s3550 : (v k 432 1715) ≠ 1 := (fun hw => l3550 k hw s3535)
    have s4640 : (v k 432 1715) = 0 := Classical.byContradiction (fun hw => l4640 k s3550 hw)
    have s3558 : (v k 432 1716) ≠ 0 := (fun hw => l3558 k hw s4640)
    have s4736 : (v k 1296 5148) = 2 := Classical.byContradiction (fun hw => l4736 k h s4738 hw a1)
    have s4479 : (v k 432 1716) ≠ 2 := (fun hw => l4479 k s4736 hw)
    have s1247 : (v k 432 1716) = 3 := Classical.byContradiction (fun hw => l1247 k s3558 s3562 s4479 hw)
    have s3575 : (v k 144 572) = 2 := Classical.byContradiction (fun hw => l3575 k s1247 s3552 s4648 hw)
    have s2566 : (v k 144 571) = 1 := Classical.byContradiction (fun hw => l2566 k s3575 hw s268)
    have s2550 : (v k 144 570) = 0 := Classical.byContradiction (fun hw => l2550 k s2566 hw)
    have s2530 : (v k 144 569) ≠ 0 := (fun hw => l2530 k s2550 hw)
    have s4665 : (v k 144 568) = 0 := Classical.byContradiction (fun hw => l4665 k hw s2530)
    have s2506 : (v k 144 567) ≠ 0 := (fun hw => l2506 k s4665 hw)
    have s1932 : (v k 36 141) ≠ 0 := (fun hw => l1932 k s1948 hw)
    have s1933 : (v k 18 71) ≠ 0 := (fun hw => l1933 k s1948 hw)
    have s4730 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l4730 k hw s1933)
    have s1996 : (v k 54 210) ≠ 0 := (fun hw => l1996 k hw s4730)
    have s2019 : (v k 54 211) ≠ 3 := (fun hw => l2019 k hw s1996)
    have s2016 : (v k 54 211) ≠ 2 := (fun hw => l2016 k hw s1996)
    have s2014 : (v k 54 211) ≠ 1 := (fun hw => l2014 k hw s1996)
    have s183 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l183 k hw s2014 s2016 s2019)
    have s2259 : (v k 108 422) ≠ 0 := (fun hw => l2259 k hw s183)
    have s2283 : (v k 108 423) ≠ 3 := (fun hw => l2283 k hw s2259 s1932)
    have s2276 : (v k 108 423) ≠ 1 := (fun hw => l2276 k hw s2259 s1932)
    have s2279 : (v k 108 423) ≠ 2 := (fun hw => l2279 k hw s2259 s1932)
    have s386 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l386 k hw s2276 s2279 s2283)
    have s2791 : (v k 216 846) ≠ 0 := (fun hw => l2791 k hw s386)
    have s2815 : (v k 216 847) ≠ 3 := (fun hw => l2815 k hw s2791)
    have s2810 : (v k 216 847) ≠ 1 := (fun hw => l2810 k hw s2791)
    have s2812 : (v k 216 847) ≠ 2 := (fun hw => l2812 k hw s2791)
    have s778 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l778 k hw s2810 s2812 s2815)
    have s2818 : (v k 216 848) ≠ 0 := (fun hw => l2818 k hw s778)
    have s4745 : (v k 144 566) ≠ 0 := (fun hw => l4745 k h hw s2818 a1)
    have s4739 : (v k 48 189) = 0 := Classical.byContradiction (fun hw => l4739 k s4745 hw s2506)
    have s1980 : (v k 48 188) ≠ 0 := (fun hw => l1980 k s4739 hw)
    have s4733 : (v k 48 187) = 0 := Classical.byContradiction (fun hw => l4733 k s1881 s1980 hw)
    have s2451 : (v k 144 561) ≠ 0 := (fun hw => l2451 k hw s4733)
    have s121 : (v k 48 187) ≠ 1 := (fun hw => l121 k s4733 hw)
    have s4731 : (v k 36 140) ≠ 3 := (fun hw => l4731 k hw s4730)
    have s1905 : (v k 36 140) ≠ 0 := (fun hw => l1905 k hw s4730)
    have s16 : (v k 18 70) ≠ 1 := (fun hw => l16 k s4730 hw)
    have s2035 : (v k 36 140) ≠ 1 := (fun hw => l2035 k a0 hw)
    have s2439 : (v k 144 560) ≠ 1 := (fun hw => l2439 k hw a0)
    have s2739 : (v k 216 840) ≠ 1 := (fun hw => l2739 k hw a0)
    have s71 : (v k 36 140) = 2 := Classical.byContradiction (fun hw => l71 k s1905 s2035 hw s4731)
    have s2458 : (v k 144 561) ≠ 2 := (fun hw => l2458 k hw s2439 s121)
    have s2462 : (v k 144 561) ≠ 3 := (fun hw => l2462 k hw s2439 s121)
    have s2760 : (v k 216 841) ≠ 3 := (fun hw => l2760 k hw s2739)
    have s1912 : (v k 36 139) = 1 := Classical.byContradiction (fun hw => l1912 k s71 hw s16)
    have s498 : (v k 144 561) = 1 := Classical.byContradiction (fun hw => l498 k s2451 hw s2458 s2462)
    have s4765 : (v k 108 417) = 0 := Classical.byContradiction (fun hw => l4765 k s1912 hw)
    have s3369 : (v k 432 1683) ≠ 1 := (fun hw => l3369 k hw s498)
    have s2206 : (v k 108 418) ≠ 0 := (fun hw => l2206 k hw s4765)
    have s4764 : (v k 108 419) = 0 := Classical.byContradiction (fun hw => l4764 k s2206 hw)
    have s2230 : (v k 108 420) ≠ 0 := (fun hw => l2230 k hw s4764)
    have s2711 : (v k 216 838) ≠ 0 := (fun hw => l2711 k hw s4764)
    have s2250 : (v k 108 421) ≠ 1 := (fun hw => l2250 k hw s2230)
    have s2726 : (v k 216 839) ≠ 1 := (fun hw => l2726 k hw s2711)
    have s2728 : (v k 216 839) ≠ 2 := (fun hw => l2728 k hw s2711)
    have s2731 : (v k 216 839) ≠ 3 := (fun hw => l2731 k hw s2711)
    have s372 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l372 k hw s2250 s4760 s4762)
    have s729 : (v k 216 839) = 0 := Classical.byContradiction (fun hw => l729 k hw s2726 s2728 s2731)
    have s2763 : (v k 216 842) ≠ 0 := (fun hw => l2763 k hw s372)
    have s2734 : (v k 216 840) ≠ 0 := (fun hw => l2734 k hw s729)
    have s2754 : (v k 216 841) ≠ 1 := (fun hw => l2754 k hw s2734)
    have s743 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l743 k hw s2754 s4701 s2760)
    have s3353 : (v k 432 1682) ≠ 0 := (fun hw => l3353 k hw s743)
    have s3699 : (v k 648 2523) ≠ 0 := (fun hw => l3699 k hw s743)
    have s3373 : (v k 432 1683) ≠ 2 := (fun hw => l3373 k hw s3353 s2451)
    have s3377 : (v k 432 1683) ≠ 3 := (fun hw => l3377 k hw s3353 s2451)
    have s3716 : (v k 648 2524) ≠ 1 := (fun hw => l3716 k hw s3699 s4759)
    have s3719 : (v k 648 2524) ≠ 2 := (fun hw => l3719 k hw s3699 s4759)
    have s3723 : (v k 648 2524) ≠ 3 := (fun hw => l3723 k hw s3699 s4759)
    have s1128 : (v k 432 1683) = 0 := Classical.byContradiction (fun hw => l1128 k hw s3369 s3373 s3377)
    have s1345 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l1345 k hw s3716 s3719 s3723)
    have s3380 : (v k 432 1684) ≠ 0 := (fun hw => l3380 k hw s1128)
    have s4129 : (v k 1296 5049) ≠ 0 := (fun hw => l4129 k hw s1128)
    have s3726 : (v k 648 2525) ≠ 0 := (fun hw => l3726 k hw s1345)
    have s4149 : (v k 1296 5050) ≠ 2 := (fun hw => l4149 k hw s4129 s3726)
    have s4146 : (v k 1296 5050) ≠ 1 := (fun hw => l4146 k hw s4129 s3726)
    have s4153 : (v k 1296 5050) ≠ 3 := (fun hw => l4153 k hw s4129 s3726)
    have s4763 : (v k 1296 5052) = 1 := Classical.byContradiction (fun hw => l4763 k h s2250 hw s3726 s3380 s3373 s2763 s2754)
    have s4161 : (v k 1296 5051) ≠ 2 := (fun hw => l4161 k hw s4146)
    have s1604 : (v k 1296 5050) = 0 := Classical.byContradiction (fun hw => l1604 k hw s4146 s4149 s4153)
    have s4169 : (v k 1296 5051) ≠ 1 := (fun hw => l4169 k s4763 hw)
    have s4156 : (v k 1296 5051) ≠ 0 := (fun hw => l4156 k hw s1604)
    exact l1611 k s4156 s4169 s4161 s4683

private theorem l4775 (k : Nat) (h : Excluded k) : ((v k 216 841) ≠ 1) → ((v k 108 421) ≠ 1) → ((v k 432 1683) ≠ 2) → ((v k 216 841) ≠ 3) → ((v k 144 561) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4762 : (v k 108 421) ≠ 3 := (fun hw => l4762 k hw)
    have s4760 : (v k 108 421) ≠ 2 := (fun hw => l4760 k hw)
    have s4701 : (v k 216 841) ≠ 2 := (fun hw => l4701 k hw)
    have s4759 : (v k 324 1262) ≠ 0 := (fun hw => l4759 k hw)
    have s4683 : (v k 1296 5051) ≠ 3 := (fun hw => l4683 k hw)
    have s372 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l372 k hw a1 s4760 s4762)
    have s2763 : (v k 216 842) ≠ 0 := (fun hw => l2763 k hw s372)
    have s743 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l743 k hw a0 s4701 a3)
    have s3353 : (v k 432 1682) ≠ 0 := (fun hw => l3353 k hw s743)
    have s3699 : (v k 648 2523) ≠ 0 := (fun hw => l3699 k hw s743)
    have s3370 : (v k 432 1683) ≠ 1 := (fun hw => l3370 k hw s3353 a4)
    have s3377 : (v k 432 1683) ≠ 3 := (fun hw => l3377 k hw s3353 a4)
    have s3716 : (v k 648 2524) ≠ 1 := (fun hw => l3716 k hw s3699 s4759)
    have s3719 : (v k 648 2524) ≠ 2 := (fun hw => l3719 k hw s3699 s4759)
    have s3723 : (v k 648 2524) ≠ 3 := (fun hw => l3723 k hw s3699 s4759)
    have s1128 : (v k 432 1683) = 0 := Classical.byContradiction (fun hw => l1128 k hw s3370 a2 s3377)
    have s1345 : (v k 648 2524) = 0 := Classical.byContradiction (fun hw => l1345 k hw s3716 s3719 s3723)
    have s3380 : (v k 432 1684) ≠ 0 := (fun hw => l3380 k hw s1128)
    have s4129 : (v k 1296 5049) ≠ 0 := (fun hw => l4129 k hw s1128)
    have s3726 : (v k 648 2525) ≠ 0 := (fun hw => l3726 k hw s1345)
    have s4149 : (v k 1296 5050) ≠ 2 := (fun hw => l4149 k hw s4129 s3726)
    have s4146 : (v k 1296 5050) ≠ 1 := (fun hw => l4146 k hw s4129 s3726)
    have s4153 : (v k 1296 5050) ≠ 3 := (fun hw => l4153 k hw s4129 s3726)
    have s4763 : (v k 1296 5052) = 1 := Classical.byContradiction (fun hw => l4763 k h a1 hw s3726 s3380 a2 s2763 a0)
    have s4161 : (v k 1296 5051) ≠ 2 := (fun hw => l4161 k hw s4146)
    have s1604 : (v k 1296 5050) = 0 := Classical.byContradiction (fun hw => l1604 k hw s4146 s4149 s4153)
    have s4169 : (v k 1296 5051) ≠ 1 := (fun hw => l4169 k s4763 hw)
    have s4156 : (v k 1296 5051) ≠ 0 := (fun hw => l4156 k hw s1604)
    exact l1611 k s4156 s4169 s4161 s4683

private theorem l4776 (k : Nat) : ((v k 216 838) ≠ 0) → ((v k 216 839) ≠ 0) → False := by
    intro a0 a1
    have s2726 : (v k 216 839) ≠ 1 := (fun hw => l2726 k hw a0)
    have s2728 : (v k 216 839) ≠ 2 := (fun hw => l2728 k hw a0)
    have s2731 : (v k 216 839) ≠ 3 := (fun hw => l2731 k hw a0)
    exact l729 k a1 s2726 s2728 s2731

private theorem l4777 (k : Nat) (h : Excluded k) : ((v k 108 421) ≠ 1) → ((v k 72 280) = 2) → ((v k 72 286) = 0) → False := by
    intro a0 a1 a2
    have s4738 : (v k 324 1286) ≠ 0 := (fun hw => l4738 k hw)
    have s4760 : (v k 108 421) ≠ 2 := (fun hw => l4760 k hw)
    have s4762 : (v k 108 421) ≠ 3 := (fun hw => l4762 k hw)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a2 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s4734 : (v k 12 47) = 0 := Classical.byContradiction (fun hw => l4734 k hw s1948)
    have s1881 : (v k 24 94) ≠ 0 := (fun hw => l1881 k hw s4734)
    have s268 : (v k 72 286) ≠ 1 := (fun hw => l268 k a2 hw)
    have s2084 : (v k 72 285) ≠ 0 := (fun hw => l2084 k a2 hw)
    have s2341 : (v k 108 429) ≠ 1 := (fun hw => l2341 k hw s4650)
    have s4648 : (v k 216 858) ≠ 2 := (fun hw => l4648 k s2084 s2085 hw s2341)
    have s4647 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l4647 k hw s2084)
    have s2926 : (v k 216 856) ≠ 0 := (fun hw => l2926 k hw s4647)
    have s2947 : (v k 216 857) ≠ 3 := (fun hw => l2947 k hw s2926)
    have s2944 : (v k 216 857) ≠ 2 := (fun hw => l2944 k hw s2926)
    have s2942 : (v k 216 857) ≠ 1 := (fun hw => l2942 k hw s2926)
    have s848 : (v k 216 857) = 0 := Classical.byContradiction (fun hw => l848 k hw s2942 s2944 s2947)
    have s3535 : (v k 432 1714) ≠ 0 := (fun hw => l3535 k hw s848)
    have s3552 : (v k 432 1715) ≠ 2 := (fun hw => l3552 k hw s3535)
    have s2952 : (v k 216 858) ≠ 0 := (fun hw => l2952 k hw a2)
    have s2966 : (v k 216 858) ≠ 3 := (fun hw => l2966 k hw s2942 s2341 s268)
    have s855 : (v k 216 858) = 1 := Classical.byContradiction (fun hw => l855 k s2952 hw s4648 s2966)
    have s3562 : (v k 432 1716) ≠ 1 := (fun hw => l3562 k hw s855)
    have s3550 : (v k 432 1715) ≠ 1 := (fun hw => l3550 k hw s3535)
    have s4640 : (v k 432 1715) = 0 := Classical.byContradiction (fun hw => l4640 k s3550 hw)
    have s3558 : (v k 432 1716) ≠ 0 := (fun hw => l3558 k hw s4640)
    have s4736 : (v k 1296 5148) = 2 := Classical.byContradiction (fun hw => l4736 k h s4738 hw a2)
    have s4479 : (v k 432 1716) ≠ 2 := (fun hw => l4479 k s4736 hw)
    have s1247 : (v k 432 1716) = 3 := Classical.byContradiction (fun hw => l1247 k s3558 s3562 s4479 hw)
    have s3575 : (v k 144 572) = 2 := Classical.byContradiction (fun hw => l3575 k s1247 s3552 s4648 hw)
    have s2566 : (v k 144 571) = 1 := Classical.byContradiction (fun hw => l2566 k s3575 hw s268)
    have s2550 : (v k 144 570) = 0 := Classical.byContradiction (fun hw => l2550 k s2566 hw)
    have s2530 : (v k 144 569) ≠ 0 := (fun hw => l2530 k s2550 hw)
    have s4665 : (v k 144 568) = 0 := Classical.byContradiction (fun hw => l4665 k hw s2530)
    have s2506 : (v k 144 567) ≠ 0 := (fun hw => l2506 k s4665 hw)
    have s1932 : (v k 36 141) ≠ 0 := (fun hw => l1932 k s1948 hw)
    have s1933 : (v k 18 71) ≠ 0 := (fun hw => l1933 k s1948 hw)
    have s4730 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l4730 k hw s1933)
    have s1996 : (v k 54 210) ≠ 0 := (fun hw => l1996 k hw s4730)
    have s2019 : (v k 54 211) ≠ 3 := (fun hw => l2019 k hw s1996)
    have s2016 : (v k 54 211) ≠ 2 := (fun hw => l2016 k hw s1996)
    have s2014 : (v k 54 211) ≠ 1 := (fun hw => l2014 k hw s1996)
    have s183 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l183 k hw s2014 s2016 s2019)
    have s2259 : (v k 108 422) ≠ 0 := (fun hw => l2259 k hw s183)
    have s2283 : (v k 108 423) ≠ 3 := (fun hw => l2283 k hw s2259 s1932)
    have s2276 : (v k 108 423) ≠ 1 := (fun hw => l2276 k hw s2259 s1932)
    have s2279 : (v k 108 423) ≠ 2 := (fun hw => l2279 k hw s2259 s1932)
    have s386 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l386 k hw s2276 s2279 s2283)
    have s2791 : (v k 216 846) ≠ 0 := (fun hw => l2791 k hw s386)
    have s2815 : (v k 216 847) ≠ 3 := (fun hw => l2815 k hw s2791)
    have s2810 : (v k 216 847) ≠ 1 := (fun hw => l2810 k hw s2791)
    have s2812 : (v k 216 847) ≠ 2 := (fun hw => l2812 k hw s2791)
    have s778 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l778 k hw s2810 s2812 s2815)
    have s2818 : (v k 216 848) ≠ 0 := (fun hw => l2818 k hw s778)
    have s4745 : (v k 144 566) ≠ 0 := (fun hw => l4745 k h hw s2818 a2)
    have s4739 : (v k 48 189) = 0 := Classical.byContradiction (fun hw => l4739 k s4745 hw s2506)
    have s1980 : (v k 48 188) ≠ 0 := (fun hw => l1980 k s4739 hw)
    have s4733 : (v k 48 187) = 0 := Classical.byContradiction (fun hw => l4733 k s1881 s1980 hw)
    have s122 : (v k 48 187) ≠ 2 := (fun hw => l122 k s4733 hw)
    have s2442 : (v k 144 560) ≠ 2 := (fun hw => l2442 k hw a1)
    have s2463 : (v k 144 561) ≠ 3 := (fun hw => l2463 k hw s2442 s122)
    have s2451 : (v k 144 561) ≠ 0 := (fun hw => l2451 k hw s4733)
    have s1905 : (v k 36 140) ≠ 0 := (fun hw => l1905 k hw s4730)
    have s4774 : (v k 72 280) ≠ 1 := (fun hw => l4774 k h hw a2)
    have s4767 : (v k 144 560) = 1 := Classical.byContradiction (fun hw => l4767 k a1 hw s4774 s1905)
    have s2452 : (v k 144 561) ≠ 1 := (fun hw => l2452 k hw s4767)
    have s498 : (v k 144 561) = 2 := Classical.byContradiction (fun hw => l498 k s2451 s2452 hw s2463)
    have s3372 : (v k 432 1683) ≠ 2 := (fun hw => l3372 k hw s498)
    have s4731 : (v k 36 140) ≠ 3 := (fun hw => l4731 k hw s4730)
    have s2038 : (v k 36 140) ≠ 2 := (fun hw => l2038 k a1 hw)
    have s71 : (v k 36 140) = 1 := Classical.byContradiction (fun hw => l71 k s1905 hw s2038 s4731)
    have s2235 : (v k 108 420) ≠ 1 := (fun hw => l2235 k hw s71)
    have s2743 : (v k 216 840) ≠ 2 := (fun hw => l2743 k hw a1)
    have s2761 : (v k 216 841) ≠ 3 := (fun hw => l2761 k hw s2743)
    have s372 : (v k 108 421) = 0 := Classical.byContradiction (fun hw => l372 k hw a0 s4760 s4762)
    have s2248 : (v k 108 420) ≠ 0 := (fun hw => l2248 k s372 hw)
    have s4775 : (v k 216 841) = 1 := Classical.byContradiction (fun hw => l4775 k h hw a0 s3372 s2761 s2451)
    have s2754 : (v k 216 840) = 0 := Classical.byContradiction (fun hw => l2754 k s4775 hw)
    have s2734 : (v k 216 839) ≠ 0 := (fun hw => l2734 k s2754 hw)
    have s4776 : (v k 216 838) = 0 := Classical.byContradiction (fun hw => l4776 k hw s2734)
    have s2711 : (v k 108 419) ≠ 0 := (fun hw => l2711 k s4776 hw)
    have s2240 : (v k 108 420) ≠ 2 := (fun hw => l2240 k hw s2711 s1996 s1905)
    have s2245 : (v k 108 420) ≠ 3 := (fun hw => l2245 k hw s2711 s1996 s1905)
    exact l365 k s2248 s2235 s2240 s2245

private theorem l4778 (k : Nat) (h : Excluded k) : ((v k 72 280) ≠ 3) → ((v k 72 286) = 0) → False := by
    intro a0 a1
    have s4738 : (v k 324 1286) ≠ 0 := (fun hw => l4738 k hw)
    have s4701 : (v k 216 841) ≠ 2 := (fun hw => l4701 k hw)
    have s4679 : (v k 432 1685) ≠ 2 := (fun hw => l4679 k hw)
    have s4680 : (v k 432 1685) ≠ 3 := (fun hw => l4680 k hw)
    have s4677 : (v k 1296 5057) ≠ 3 := (fun hw => l4677 k hw)
    have s4774 : (v k 72 280) ≠ 1 := (fun hw => l4774 k h hw a1)
    have s4773 : (v k 72 281) = 0 := Classical.byContradiction (fun hw => l4773 k h hw a1)
    have s2046 : (v k 72 280) ≠ 0 := (fun hw => l2046 k s4773 hw)
    have s233 : (v k 72 281) ≠ 1 := (fun hw => l233 k s4773 hw)
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a1 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s4734 : (v k 12 47) = 0 := Classical.byContradiction (fun hw => l4734 k hw s1948)
    have s1881 : (v k 24 94) ≠ 0 := (fun hw => l1881 k hw s4734)
    have s268 : (v k 72 286) ≠ 1 := (fun hw => l268 k a1 hw)
    have s2084 : (v k 72 285) ≠ 0 := (fun hw => l2084 k a1 hw)
    have s2341 : (v k 108 429) ≠ 1 := (fun hw => l2341 k hw s4650)
    have s4648 : (v k 216 858) ≠ 2 := (fun hw => l4648 k s2084 s2085 hw s2341)
    have s4647 : (v k 216 855) = 0 := Classical.byContradiction (fun hw => l4647 k hw s2084)
    have s2926 : (v k 216 856) ≠ 0 := (fun hw => l2926 k hw s4647)
    have s2947 : (v k 216 857) ≠ 3 := (fun hw => l2947 k hw s2926)
    have s2944 : (v k 216 857) ≠ 2 := (fun hw => l2944 k hw s2926)
    have s2942 : (v k 216 857) ≠ 1 := (fun hw => l2942 k hw s2926)
    have s848 : (v k 216 857) = 0 := Classical.byContradiction (fun hw => l848 k hw s2942 s2944 s2947)
    have s3535 : (v k 432 1714) ≠ 0 := (fun hw => l3535 k hw s848)
    have s3552 : (v k 432 1715) ≠ 2 := (fun hw => l3552 k hw s3535)
    have s2952 : (v k 216 858) ≠ 0 := (fun hw => l2952 k hw a1)
    have s2966 : (v k 216 858) ≠ 3 := (fun hw => l2966 k hw s2942 s2341 s268)
    have s855 : (v k 216 858) = 1 := Classical.byContradiction (fun hw => l855 k s2952 hw s4648 s2966)
    have s3562 : (v k 432 1716) ≠ 1 := (fun hw => l3562 k hw s855)
    have s3550 : (v k 432 1715) ≠ 1 := (fun hw => l3550 k hw s3535)
    have s4640 : (v k 432 1715) = 0 := Classical.byContradiction (fun hw => l4640 k s3550 hw)
    have s3558 : (v k 432 1716) ≠ 0 := (fun hw => l3558 k hw s4640)
    have s4736 : (v k 1296 5148) = 2 := Classical.byContradiction (fun hw => l4736 k h s4738 hw a1)
    have s4479 : (v k 432 1716) ≠ 2 := (fun hw => l4479 k s4736 hw)
    have s1247 : (v k 432 1716) = 3 := Classical.byContradiction (fun hw => l1247 k s3558 s3562 s4479 hw)
    have s3575 : (v k 144 572) = 2 := Classical.byContradiction (fun hw => l3575 k s1247 s3552 s4648 hw)
    have s2566 : (v k 144 571) = 1 := Classical.byContradiction (fun hw => l2566 k s3575 hw s268)
    have s2550 : (v k 144 570) = 0 := Classical.byContradiction (fun hw => l2550 k s2566 hw)
    have s2530 : (v k 144 569) ≠ 0 := (fun hw => l2530 k s2550 hw)
    have s4665 : (v k 144 568) = 0 := Classical.byContradiction (fun hw => l4665 k hw s2530)
    have s2506 : (v k 144 567) ≠ 0 := (fun hw => l2506 k s4665 hw)
    have s1932 : (v k 36 141) ≠ 0 := (fun hw => l1932 k s1948 hw)
    have s1933 : (v k 18 71) ≠ 0 := (fun hw => l1933 k s1948 hw)
    have s4730 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l4730 k hw s1933)
    have s1996 : (v k 54 210) ≠ 0 := (fun hw => l1996 k hw s4730)
    have s2019 : (v k 54 211) ≠ 3 := (fun hw => l2019 k hw s1996)
    have s2016 : (v k 54 211) ≠ 2 := (fun hw => l2016 k hw s1996)
    have s2014 : (v k 54 211) ≠ 1 := (fun hw => l2014 k hw s1996)
    have s183 : (v k 54 211) = 0 := Classical.byContradiction (fun hw => l183 k hw s2014 s2016 s2019)
    have s2259 : (v k 108 422) ≠ 0 := (fun hw => l2259 k hw s183)
    have s2283 : (v k 108 423) ≠ 3 := (fun hw => l2283 k hw s2259 s1932)
    have s2276 : (v k 108 423) ≠ 1 := (fun hw => l2276 k hw s2259 s1932)
    have s2279 : (v k 108 423) ≠ 2 := (fun hw => l2279 k hw s2259 s1932)
    have s386 : (v k 108 423) = 0 := Classical.byContradiction (fun hw => l386 k hw s2276 s2279 s2283)
    have s2791 : (v k 216 846) ≠ 0 := (fun hw => l2791 k hw s386)
    have s2815 : (v k 216 847) ≠ 3 := (fun hw => l2815 k hw s2791)
    have s2810 : (v k 216 847) ≠ 1 := (fun hw => l2810 k hw s2791)
    have s2812 : (v k 216 847) ≠ 2 := (fun hw => l2812 k hw s2791)
    have s778 : (v k 216 847) = 0 := Classical.byContradiction (fun hw => l778 k hw s2810 s2812 s2815)
    have s2818 : (v k 216 848) ≠ 0 := (fun hw => l2818 k hw s778)
    have s4745 : (v k 144 566) ≠ 0 := (fun hw => l4745 k h hw s2818 a1)
    have s4739 : (v k 48 189) = 0 := Classical.byContradiction (fun hw => l4739 k s4745 hw s2506)
    have s1980 : (v k 48 188) ≠ 0 := (fun hw => l1980 k s4739 hw)
    have s4733 : (v k 48 187) = 0 := Classical.byContradiction (fun hw => l4733 k s1881 s1980 hw)
    have s2451 : (v k 144 561) ≠ 0 := (fun hw => l2451 k hw s4733)
    have s122 : (v k 48 187) ≠ 2 := (fun hw => l122 k s4733 hw)
    have s1905 : (v k 36 140) ≠ 0 := (fun hw => l1905 k hw s4730)
    have s225 : (v k 72 280) = 2 := Classical.byContradiction (fun hw => l225 k s2046 s4774 hw a0)
    have s2442 : (v k 144 560) ≠ 2 := (fun hw => l2442 k hw s225)
    have s2743 : (v k 216 840) ≠ 2 := (fun hw => l2743 k hw s225)
    have s4767 : (v k 144 560) = 1 := Classical.byContradiction (fun hw => l4767 k s225 hw s4774 s1905)
    have s2463 : (v k 144 561) ≠ 3 := (fun hw => l2463 k hw s2442 s122)
    have s2761 : (v k 216 841) ≠ 3 := (fun hw => l2761 k hw s2743)
    have s2452 : (v k 144 561) ≠ 1 := (fun hw => l2452 k hw s4767)
    have s498 : (v k 144 561) = 2 := Classical.byContradiction (fun hw => l498 k s2451 s2452 hw s2463)
    have s3372 : (v k 432 1683) ≠ 2 := (fun hw => l3372 k hw s498)
    have s4777 : (v k 108 421) = 1 := Classical.byContradiction (fun hw => l4777 k h hw s225 a1)
    have s2250 : (v k 108 420) = 0 := Classical.byContradiction (fun hw => l2250 k s4777 hw)
    have s2765 : (v k 216 842) ≠ 1 := (fun hw => l2765 k hw s4777)
    have s4717 : (v k 648 2526) ≠ 0 := (fun hw => l4717 k s4777 hw)
    have s2735 : (v k 216 840) ≠ 0 := (fun hw => l2735 k hw s2250)
    have s2784 : (v k 216 843) ≠ 2 := (fun hw => l2784 k hw s2765 s233)
    have s3761 : (v k 648 2527) ≠ 3 := (fun hw => l3761 k hw s4717)
    have s4686 : (v k 648 2527) = 0 := Classical.byContradiction (fun hw => l4686 k s4717 s3761 hw)
    have s2754 : (v k 216 841) ≠ 1 := (fun hw => l2754 k hw s2735)
    have s3764 : (v k 648 2528) ≠ 0 := (fun hw => l3764 k hw s4686)
    have s743 : (v k 216 841) = 0 := Classical.byContradiction (fun hw => l743 k hw s2754 s4701 s2761)
    have s3353 : (v k 432 1682) ≠ 0 := (fun hw => l3353 k hw s743)
    have s3370 : (v k 432 1683) ≠ 1 := (fun hw => l3370 k hw s3353 s2451)
    have s3377 : (v k 432 1683) ≠ 3 := (fun hw => l3377 k hw s3353 s2451)
    have s1128 : (v k 432 1683) = 0 := Classical.byContradiction (fun hw => l1128 k hw s3370 s3372 s3377)
    have s3380 : (v k 432 1684) ≠ 0 := (fun hw => l3380 k hw s1128)
    have s3396 : (v k 432 1685) ≠ 1 := (fun hw => l3396 k hw s3380)
    have s1142 : (v k 432 1685) = 0 := Classical.byContradiction (fun hw => l1142 k hw s3396 s4679 s4680)
    have s3404 : (v k 432 1686) ≠ 0 := (fun hw => l3404 k hw s1142)
    have s4185 : (v k 1296 5055) ≠ 0 := (fun hw => l4185 k hw s1142)
    have s4769 : (v k 1296 5058) = 1 := Classical.byContradiction (fun hw => l4769 k h s4773 a0 s4774 hw s3764 s2784 s2765 s3404 s1905)
    have s4202 : (v k 1296 5056) ≠ 1 := (fun hw => l4202 k hw s4185 s3764)
    have s4205 : (v k 1296 5056) ≠ 2 := (fun hw => l4205 k hw s4185 s3764)
    have s4209 : (v k 1296 5056) ≠ 3 := (fun hw => l4209 k hw s4185 s3764)
    have s4225 : (v k 1296 5057) ≠ 1 := (fun hw => l4225 k s4769 hw)
    have s1639 : (v k 1296 5056) = 0 := Classical.byContradiction (fun hw => l1639 k hw s4202 s4205 s4209)
    have s4217 : (v k 1296 5057) ≠ 2 := (fun hw => l4217 k hw s4202)
    have s1646 : (v k 1296 5057) = 0 := Classical.byContradiction (fun hw => l1646 k hw s4225 s4217 s4677)
    exact l4212 k s1646 s1639

private theorem l4779 (k : Nat) (h : Excluded k) : ((v k 72 286) = 0) → False := by
    intro a0
    have s2085 : (v k 36 143) ≠ 0 := (fun hw => l2085 k a0 hw)
    have s4650 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l4650 k hw s2085)
    have s1948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l1948 k s4650 hw)
    have s1933 : (v k 18 71) ≠ 0 := (fun hw => l1933 k s1948 hw)
    have s4730 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l4730 k hw s1933)
    have s1905 : (v k 36 140) ≠ 0 := (fun hw => l1905 k hw s4730)
    have s4778 : (v k 72 280) = 3 := Classical.byContradiction (fun hw => l4778 k h hw a0)
    have s4729 : (v k 36 140) = 1 := Classical.byContradiction (fun hw => l4729 k s4778 hw)
    have s4768 : (v k 36 140) = 2 := Classical.byContradiction (fun hw => l4768 k s4778 hw s1905)
    exact l75 k s4729 s4768

private theorem l4787 (k : Nat) (h : Excluded k) : ((v k 72 287) ≠ 0) → False := by
    intro a0
    have s4779 : (v k 72 286) ≠ 0 := (fun hw => l4779 k h hw)
    exact l4694 k s4779 a0

private theorem l4792 (k : Nat) (h : Excluded k) : ((v k 72 288) = 0) → False := by
    intro a0
    have s4787 : (v k 72 287) = 0 := Classical.byContradiction (fun hw => l4787 k h hw)
    exact l2108 k a0 s4787

private theorem l4793 (k : Nat) (h : Excluded k) : ((v k 144 574) = 0) → False := by
    intro a0
    have s4787 : (v k 72 287) = 0 := Classical.byContradiction (fun hw => l4787 k h hw)
    exact l2573 k a0 s4787

private theorem l4794 (k : Nat) (h : Excluded k) : ((v k 72 289) = 1) → False := by
    intro a0
    have s4792 : (v k 72 288) ≠ 0 := (fun hw => l4792 k h hw)
    exact l2128 k a0 s4792

private theorem l4797 (k : Nat) (h : Excluded k) : ((v k 72 289) ≠ 0) → False := by
    intro a0
    have s4792 : (v k 72 288) ≠ 0 := (fun hw => l4792 k h hw)
    exact l4693 k s4792 a0

private theorem l4798 (k : Nat) (h : Excluded k) : ((v k 144 575) = 1) → False := by
    intro a0
    have s4793 : (v k 144 574) ≠ 0 := (fun hw => l4793 k h hw)
    exact l2588 k a0 s4793

private theorem l4799 (k : Nat) (h : Excluded k) : ((v k 144 575) = 2) → False := by
    intro a0
    have s4793 : (v k 144 574) ≠ 0 := (fun hw => l4793 k h hw)
    exact l2590 k a0 s4793

private theorem l4800 (k : Nat) (h : Excluded k) : ((v k 144 575) = 3) → False := by
    intro a0
    have s4793 : (v k 144 574) ≠ 0 := (fun hw => l4793 k h hw)
    exact l2593 k a0 s4793

private theorem l4801 (k : Nat) (h : Excluded k) : ((v k 72 290) = 0) → False := by
    intro a0
    have s4797 : (v k 72 289) = 0 := Classical.byContradiction (fun hw => l4797 k h hw)
    exact l2136 k a0 s4797

private theorem l4802 (k : Nat) (h : Excluded k) : ((v k 144 578) = 0) → False := by
    intro a0
    have s4797 : (v k 72 289) = 0 := Classical.byContradiction (fun hw => l4797 k h hw)
    exact l2625 k a0 s4797

private theorem l4803 (k : Nat) (h : Excluded k) : ((v k 216 867) = 0) → False := by
    intro a0
    have s4797 : (v k 72 289) = 0 := Classical.byContradiction (fun hw => l4797 k h hw)
    exact l2983 k a0 s4797

private theorem l4804 (k : Nat) (h : Excluded k) : ((v k 144 575) ≠ 0) → False := by
    intro a0
    have s4798 : (v k 144 575) ≠ 1 := (fun hw => l4798 k h hw)
    have s4799 : (v k 144 575) ≠ 2 := (fun hw => l4799 k h hw)
    have s4800 : (v k 144 575) ≠ 3 := (fun hw => l4800 k h hw)
    exact l582 k a0 s4798 s4799 s4800

private theorem l4806 (k : Nat) (h : Excluded k) : ((v k 648 2602) = 0) → False := by
    intro a0
    have s4803 : (v k 216 867) ≠ 0 := (fun hw => l4803 k h hw)
    exact l4691 k s4803 a0

private theorem l4807 (k : Nat) (h : Excluded k) : ((v k 144 576) = 0) → False := by
    intro a0
    have s4804 : (v k 144 575) = 0 := Classical.byContradiction (fun hw => l4804 k h hw)
    exact l2596 k a0 s4804

private theorem l4808 (k : Nat) (h : Excluded k) : ((v k 648 2603) = 1) → False := by
    intro a0
    have s4806 : (v k 648 2602) ≠ 0 := (fun hw => l4806 k h hw)
    exact l4046 k a0 s4806

private theorem l4809 (k : Nat) (h : Excluded k) : ((v k 648 2603) = 2) → False := by
    intro a0
    have s4806 : (v k 648 2602) ≠ 0 := (fun hw => l4806 k h hw)
    exact l4048 k a0 s4806

private theorem l4810 (k : Nat) (h : Excluded k) : ((v k 648 2603) = 3) → False := by
    intro a0
    have s4806 : (v k 648 2602) ≠ 0 := (fun hw => l4806 k h hw)
    exact l4051 k a0 s4806

private theorem l4811 (k : Nat) (h : Excluded k) : ((v k 144 577) = 1) → False := by
    intro a0
    have s4807 : (v k 144 576) ≠ 0 := (fun hw => l4807 k h hw)
    exact l2616 k a0 s4807

private theorem l4812 (k : Nat) (h : Excluded k) : ((v k 144 577) = 2) → False := by
    intro a0
    have s4807 : (v k 144 576) ≠ 0 := (fun hw => l4807 k h hw)
    exact l2618 k a0 s4807

private theorem l4813 (k : Nat) (h : Excluded k) : ((v k 144 577) = 3) → False := by
    intro a0
    have s4807 : (v k 144 576) ≠ 0 := (fun hw => l4807 k h hw)
    exact l2621 k a0 s4807

private theorem l4815 (k : Nat) (h : Excluded k) : ((v k 648 2603) ≠ 0) → False := by
    intro a0
    have s4808 : (v k 648 2603) ≠ 1 := (fun hw => l4808 k h hw)
    have s4809 : (v k 648 2603) ≠ 2 := (fun hw => l4809 k h hw)
    have s4810 : (v k 648 2603) ≠ 3 := (fun hw => l4810 k h hw)
    exact l1541 k a0 s4808 s4809 s4810

private theorem l4816 (k : Nat) (h : Excluded k) : ((v k 144 577) ≠ 0) → False := by
    intro a0
    have s4811 : (v k 144 577) ≠ 1 := (fun hw => l4811 k h hw)
    have s4812 : (v k 144 577) ≠ 2 := (fun hw => l4812 k h hw)
    have s4813 : (v k 144 577) ≠ 3 := (fun hw => l4813 k h hw)
    exact l596 k a0 s4811 s4812 s4813

private theorem l4817 (k : Nat) (h : Excluded k) : ((v k 144 578) = 2) → False := by
    intro a0
    have s4811 : (v k 144 577) ≠ 1 := (fun hw => l4811 k h hw)
    have s4794 : (v k 72 289) ≠ 1 := (fun hw => l4794 k h hw)
    exact l2632 k a0 s4811 s4794

private theorem l4818 (k : Nat) (h : Excluded k) : ((v k 144 578) = 3) → False := by
    intro a0
    have s4811 : (v k 144 577) ≠ 1 := (fun hw => l4811 k h hw)
    have s4794 : (v k 72 289) ≠ 1 := (fun hw => l4794 k h hw)
    exact l2636 k a0 s4811 s4794

private theorem l4819 (k : Nat) (h : Excluded k) : ((v k 648 2604) = 0) → False := by
    intro a0
    have s4815 : (v k 648 2603) = 0 := Classical.byContradiction (fun hw => l4815 k h hw)
    exact l4054 k a0 s4815

private theorem l4820 (k : Nat) (h : Excluded k) : ((v k 1296 5206) = 0) → False := by
    intro a0
    have s4815 : (v k 648 2603) = 0 := Classical.byContradiction (fun hw => l4815 k h hw)
    exact l4489 k a0 s4815

private theorem l4821 (k : Nat) (h : Excluded k) : ((v k 432 1731) = 0) → False := by
    intro a0
    have s4816 : (v k 144 577) = 0 := Classical.byContradiction (fun hw => l4816 k h hw)
    exact l3577 k a0 s4816

private theorem l4822 (k : Nat) (h : Excluded k) : ((v k 144 578) ≠ 1) → False := by
    intro a0
    have s4817 : (v k 144 578) ≠ 2 := (fun hw => l4817 k h hw)
    have s4802 : (v k 144 578) ≠ 0 := (fun hw => l4802 k h hw)
    have s4818 : (v k 144 578) ≠ 3 := (fun hw => l4818 k h hw)
    exact l603 k s4802 a0 s4817 s4818

private theorem l4823 (k : Nat) (h : Excluded k) : ((v k 1296 5207) = 1) → False := by
    intro a0
    have s4820 : (v k 1296 5206) ≠ 0 := (fun hw => l4820 k h hw)
    exact l4504 k a0 s4820

private theorem l4824 (k : Nat) (h : Excluded k) : ((v k 1296 5207) = 2) → False := by
    intro a0
    have s4820 : (v k 1296 5206) ≠ 0 := (fun hw => l4820 k h hw)
    exact l4506 k a0 s4820

private theorem l4825 (k : Nat) (h : Excluded k) : ((v k 432 1734) = 1) → False := by
    intro a0
    have s4822 : (v k 144 578) = 1 := Classical.byContradiction (fun hw => l4822 k h hw)
    exact l3619 k a0 s4822

private theorem l4826 (k : Nat) (h : Excluded k) : ((v k 1296 5207) ≠ 0) → False := by
    intro a0
    have s4823 : (v k 1296 5207) ≠ 1 := (fun hw => l4823 k h hw)
    have s4824 : (v k 1296 5207) ≠ 2 := (fun hw => l4824 k h hw)
    have s4597 : (v k 1296 5207) ≠ 3 := (fun hw => l4597 k hw)
    exact l1821 k a0 s4823 s4824 s4597

private theorem l4827 (k : Nat) (h : Excluded k) : ((v k 432 1735) = 2) → False := by
    intro a0
    have s4825 : (v k 432 1734) ≠ 1 := (fun hw => l4825 k h hw)
    exact l3637 k a0 s4825

private theorem l4828 (k : Nat) (h : Excluded k) : ((v k 432 1735) = 3) → False := by
    intro a0
    have s4825 : (v k 432 1734) ≠ 1 := (fun hw => l4825 k h hw)
    exact l3640 k a0 s4825

private theorem l4829 (k : Nat) (h : Excluded k) : ((v k 1296 5208) = 0) → False := by
    intro a0
    have s4826 : (v k 1296 5207) = 0 := Classical.byContradiction (fun hw => l4826 k h hw)
    exact l4512 k a0 s4826

private theorem l4832 (k : Nat) (h : Excluded k) : ((v k 108 433) = 1) → ((v k 216 870) ≠ 0) → ((v k 216 870) ≠ 1) → False := by
    intro a0 a1 a2
    have s4794 : (v k 72 289) ≠ 1 := (fun hw => l4794 k h hw)
    have s4803 : (v k 216 867) ≠ 0 := (fun hw => l4803 k h hw)
    have s4801 : (v k 72 290) ≠ 0 := (fun hw => l4801 k h hw)
    have s2372 : (v k 108 432) = 0 := Classical.byContradiction (fun hw => l2372 k a0 hw)
    have s2382 : (v k 108 434) ≠ 1 := (fun hw => l2382 k hw a0)
    have s2354 : (v k 36 144) ≠ 0 := (fun hw => l2354 k s2372 hw)
    have s4711 : (v k 108 434) = 2 := Classical.byContradiction (fun hw => l4711 k hw s2382)
    have s1958 : (v k 36 145) ≠ 1 := (fun hw => l1958 k hw s2354)
    have s1960 : (v k 36 145) ≠ 2 := (fun hw => l1960 k hw s2354)
    have s1963 : (v k 36 145) ≠ 3 := (fun hw => l1963 k hw s2354)
    have s458 : (v k 108 434) ≠ 0 := (fun hw => l458 k hw s4711)
    have s2399 : (v k 108 435) ≠ 2 := (fun hw => l2399 k hw s4711)
    have s3002 : (v k 216 868) ≠ 2 := (fun hw => l3002 k hw s4711)
    have s106 : (v k 36 145) = 0 := Classical.byContradiction (fun hw => l106 k hw s1958 s1960 s1963)
    have s2144 : (v k 72 290) ≠ 2 := (fun hw => l2144 k hw s4794 s1958)
    have s3000 : (v k 216 868) ≠ 1 := (fun hw => l3000 k hw s4803 s458)
    have s3007 : (v k 216 868) ≠ 3 := (fun hw => l3007 k hw s4803 s458)
    have s2395 : (v k 108 435) ≠ 0 := (fun hw => l2395 k hw s106)
    have s3015 : (v k 216 869) ≠ 2 := (fun hw => l3015 k hw s3000)
    have s883 : (v k 216 868) = 0 := Classical.byContradiction (fun hw => l883 k hw s3000 s3002 s3007)
    have s3037 : (v k 216 870) ≠ 3 := (fun hw => l3037 k hw s3015 s2399 s2144)
    have s3010 : (v k 216 869) ≠ 0 := (fun hw => l3010 k hw s883)
    have s897 : (v k 216 870) = 2 := Classical.byContradiction (fun hw => l897 k a1 a2 hw s3037)
    exact l3030 k s897 s3010 s2395 s4801

private theorem l4833 (k : Nat) (h : Excluded k) : ((v k 108 434) = 2) → ((v k 108 433) ≠ 1) → False := by
    intro a0 a1
    have s4825 : (v k 432 1734) ≠ 1 := (fun hw => l4825 k h hw)
    have s4821 : (v k 432 1731) ≠ 0 := (fun hw => l4821 k h hw)
    have s4802 : (v k 144 578) ≠ 0 := (fun hw => l4802 k h hw)
    have s4828 : (v k 432 1735) ≠ 3 := (fun hw => l4828 k h hw)
    have s4706 : (v k 108 433) ≠ 2 := (fun hw => l4706 k hw)
    have s4710 : (v k 108 433) ≠ 3 := (fun hw => l4710 k hw)
    have s4803 : (v k 216 867) ≠ 0 := (fun hw => l4803 k h hw)
    have s4827 : (v k 432 1735) ≠ 2 := (fun hw => l4827 k h hw)
    have s4829 : (v k 1296 5208) ≠ 0 := (fun hw => l4829 k h hw)
    have s4592 : (v k 1296 5208) ≠ 3 := (fun hw => l4592 k h hw)
    have s4809 : (v k 648 2603) ≠ 2 := (fun hw => l4809 k h hw)
    have s4819 : (v k 648 2604) ≠ 0 := (fun hw => l4819 k h hw)
    have s4808 : (v k 648 2603) ≠ 1 := (fun hw => l4808 k h hw)
    have s4723 : (v k 162 649) ≠ 2 := (fun hw => l4723 k hw)
    have s449 : (v k 108 433) = 0 := Classical.byContradiction (fun hw => l449 k hw a1 s4706 s4710)
    have s2380 : (v k 108 434) ≠ 0 := (fun hw => l2380 k hw s449)
    have s3003 : (v k 216 868) ≠ 2 := (fun hw => l3003 k hw s4803 s2380)
    have s3655 : (v k 432 1736) ≠ 3 := (fun hw => l3655 k hw s4827 s3003)
    have s3000 : (v k 216 868) ≠ 1 := (fun hw => l3000 k hw s4803 s2380)
    have s3007 : (v k 216 868) ≠ 3 := (fun hw => l3007 k hw s4803 s2380)
    have s883 : (v k 216 868) = 0 := Classical.byContradiction (fun hw => l883 k hw s3000 s3003 s3007)
    have s3643 : (v k 432 1736) ≠ 0 := (fun hw => l3643 k hw s883)
    have s2969 : (v k 216 866) ≠ 0 := (fun hw => l2969 k hw s449)
    have s3601 : (v k 432 1732) ≠ 3 := (fun hw => l3601 k hw s4821 s2969)
    have s3597 : (v k 432 1732) ≠ 2 := (fun hw => l3597 k hw s4821 s2969)
    have s3594 : (v k 432 1732) ≠ 1 := (fun hw => l3594 k hw s4821 s2969)
    have s1268 : (v k 432 1732) = 0 := Classical.byContradiction (fun hw => l1268 k hw s3594 s3597 s3601)
    have s3604 : (v k 432 1733) ≠ 0 := (fun hw => l3604 k hw s1268)
    have s3624 : (v k 432 1734) ≠ 2 := (fun hw => l3624 k hw s3604 s4803 s4802)
    have s3629 : (v k 432 1734) ≠ 3 := (fun hw => l3629 k hw s3604 s4803 s4802)
    have s1282 : (v k 432 1734) = 0 := Classical.byContradiction (fun hw => l1282 k hw s4825 s3624 s3629)
    have s3632 : (v k 432 1735) ≠ 0 := (fun hw => l3632 k hw s1282)
    have s1289 : (v k 432 1735) = 1 := Classical.byContradiction (fun hw => l1289 k s3632 hw s4827 s4828)
    have s3644 : (v k 432 1736) ≠ 1 := (fun hw => l3644 k hw s1289)
    have s1296 : (v k 432 1736) = 2 := Classical.byContradiction (fun hw => l1296 k s3643 s3644 hw s3655)
    have s4521 : (v k 1296 5208) ≠ 2 := (fun hw => l4521 k hw s1296)
    have s1828 : (v k 1296 5208) = 1 := Classical.byContradiction (fun hw => l1828 k s4829 hw s4521 s4592)
    have s4516 : (v k 648 2604) ≠ 1 := (fun hw => l4516 k s1828 hw)
    have s3297 : (v k 324 1299) ≠ 0 := (fun hw => l3297 k hw s449)
    have s3343 : (v k 324 1302) ≠ 2 := (fun hw => l3343 k hw a0)
    have s2388 : (v k 54 217) = 1 := Classical.byContradiction (fun hw => l2388 k a0 a1 hw)
    have s4071 : (v k 648 2604) ≠ 3 := (fun hw => l4071 k hw s4809 s3343 s3003)
    have s2024 : (v k 54 216) = 0 := Classical.byContradiction (fun hw => l2024 k s2388 hw)
    have s1548 : (v k 648 2604) = 2 := Classical.byContradiction (fun hw => l1548 k s4819 s4516 hw s4071)
    have s2670 : (v k 162 648) ≠ 0 := (fun hw => l2670 k hw s2024)
    have s4065 : (v k 324 1302) = 1 := Classical.byContradiction (fun hw => l4065 k s1548 s4808 hw s3000)
    have s2688 : (v k 162 649) ≠ 1 := (fun hw => l2688 k hw s2670)
    have s2693 : (v k 162 649) ≠ 3 := (fun hw => l2693 k hw s2670)
    have s3337 : (v k 324 1301) ≠ 1 := (fun hw => l3337 k s4065 hw)
    have s694 : (v k 162 649) = 0 := Classical.byContradiction (fun hw => l694 k hw s2688 s4723 s2693)
    have s2696 : (v k 162 650) ≠ 0 := (fun hw => l2696 k hw s694)
    have s3314 : (v k 324 1300) ≠ 1 := (fun hw => l3314 k hw s3297 s2696)
    have s3317 : (v k 324 1300) ≠ 2 := (fun hw => l3317 k hw s3297 s2696)
    have s3321 : (v k 324 1300) ≠ 3 := (fun hw => l3321 k hw s3297 s2696)
    have s3329 : (v k 324 1301) ≠ 2 := (fun hw => l3329 k hw s3314)
    have s3332 : (v k 324 1301) ≠ 3 := (fun hw => l3332 k hw s3314)
    have s1079 : (v k 324 1300) = 0 := Classical.byContradiction (fun hw => l1079 k hw s3314 s3317 s3321)
    have s1086 : (v k 324 1301) = 0 := Classical.byContradiction (fun hw => l1086 k hw s3337 s3329 s3332)
    exact l3324 k s1086 s1079

private theorem l4834 (k : Nat) (h : Excluded k) : ((v k 108 433) ≠ 1) → False := by
    intro a0
    have s4710 : (v k 108 433) ≠ 3 := (fun hw => l4710 k hw)
    have s4706 : (v k 108 433) ≠ 2 := (fun hw => l4706 k hw)
    have s4821 : (v k 432 1731) ≠ 0 := (fun hw => l4821 k h hw)
    have s4802 : (v k 144 578) ≠ 0 := (fun hw => l4802 k h hw)
    have s4803 : (v k 216 867) ≠ 0 := (fun hw => l4803 k h hw)
    have s4825 : (v k 432 1734) ≠ 1 := (fun hw => l4825 k h hw)
    have s4828 : (v k 432 1735) ≠ 3 := (fun hw => l4828 k h hw)
    have s4827 : (v k 432 1735) ≠ 2 := (fun hw => l4827 k h hw)
    have s4592 : (v k 1296 5208) ≠ 3 := (fun hw => l4592 k h hw)
    have s4829 : (v k 1296 5208) ≠ 0 := (fun hw => l4829 k h hw)
    have s4808 : (v k 648 2603) ≠ 1 := (fun hw => l4808 k h hw)
    have s4819 : (v k 648 2604) ≠ 0 := (fun hw => l4819 k h hw)
    have s449 : (v k 108 433) = 0 := Classical.byContradiction (fun hw => l449 k hw a0 s4706 s4710)
    have s2380 : (v k 108 434) ≠ 0 := (fun hw => l2380 k hw s449)
    have s2969 : (v k 216 866) ≠ 0 := (fun hw => l2969 k hw s449)
    have s3000 : (v k 216 868) ≠ 1 := (fun hw => l3000 k hw s4803 s2380)
    have s3003 : (v k 216 868) ≠ 2 := (fun hw => l3003 k hw s4803 s2380)
    have s3007 : (v k 216 868) ≠ 3 := (fun hw => l3007 k hw s4803 s2380)
    have s3594 : (v k 432 1732) ≠ 1 := (fun hw => l3594 k hw s4821 s2969)
    have s3597 : (v k 432 1732) ≠ 2 := (fun hw => l3597 k hw s4821 s2969)
    have s3601 : (v k 432 1732) ≠ 3 := (fun hw => l3601 k hw s4821 s2969)
    have s3655 : (v k 432 1736) ≠ 3 := (fun hw => l3655 k hw s4827 s3003)
    have s883 : (v k 216 868) = 0 := Classical.byContradiction (fun hw => l883 k hw s3000 s3003 s3007)
    have s1268 : (v k 432 1732) = 0 := Classical.byContradiction (fun hw => l1268 k hw s3594 s3597 s3601)
    have s3643 : (v k 432 1736) ≠ 0 := (fun hw => l3643 k hw s883)
    have s3604 : (v k 432 1733) ≠ 0 := (fun hw => l3604 k hw s1268)
    have s3624 : (v k 432 1734) ≠ 2 := (fun hw => l3624 k hw s3604 s4803 s4802)
    have s3629 : (v k 432 1734) ≠ 3 := (fun hw => l3629 k hw s3604 s4803 s4802)
    have s1282 : (v k 432 1734) = 0 := Classical.byContradiction (fun hw => l1282 k hw s4825 s3624 s3629)
    have s3632 : (v k 432 1735) ≠ 0 := (fun hw => l3632 k hw s1282)
    have s1289 : (v k 432 1735) = 1 := Classical.byContradiction (fun hw => l1289 k s3632 hw s4827 s4828)
    have s3644 : (v k 432 1736) ≠ 1 := (fun hw => l3644 k hw s1289)
    have s1296 : (v k 432 1736) = 2 := Classical.byContradiction (fun hw => l1296 k s3643 s3644 hw s3655)
    have s4521 : (v k 1296 5208) ≠ 2 := (fun hw => l4521 k hw s1296)
    have s1828 : (v k 1296 5208) = 1 := Classical.byContradiction (fun hw => l1828 k s4829 hw s4521 s4592)
    have s4516 : (v k 648 2604) ≠ 1 := (fun hw => l4516 k s1828 hw)
    have s4833 : (v k 108 434) ≠ 2 := (fun hw => l4833 k h hw a0)
    have s4711 : (v k 108 434) = 1 := Classical.byContradiction (fun hw => l4711 k s4833 hw)
    have s3339 : (v k 324 1302) ≠ 1 := (fun hw => l3339 k hw s4711)
    have s4065 : (v k 648 2604) ≠ 2 := (fun hw => l4065 k hw s4808 s3339 s3000)
    have s4070 : (v k 648 2604) ≠ 3 := (fun hw => l4070 k hw s4808 s3339 s3000)
    exact l1548 k s4819 s4516 s4065 s4070

private theorem l4837 (k : Nat) (h : Excluded k) : ((v k 108 432) ≠ 0) → False := by
    intro a0
    have s4834 : (v k 108 433) = 1 := Classical.byContradiction (fun hw => l4834 k h hw)
    exact l2372 k s4834 a0

private theorem l4845 (k : Nat) (h : Excluded k) : ((v k 36 144) = 0) → False := by
    intro a0
    have s4837 : (v k 108 432) = 0 := Classical.byContradiction (fun hw => l4837 k h hw)
    exact l2354 k s4837 a0

private theorem l4852 (k : Nat) (h : Excluded k) : ((v k 36 145) = 1) → False := by
    intro a0
    have s4845 : (v k 36 144) ≠ 0 := (fun hw => l4845 k h hw)
    exact l1958 k a0 s4845

private theorem l4863 (k : Nat) (h : Excluded k) : ((v k 72 290) = 2) → False := by
    intro a0
    have s4852 : (v k 36 145) ≠ 1 := (fun hw => l4852 k h hw)
    have s4794 : (v k 72 289) ≠ 1 := (fun hw => l4794 k h hw)
    exact l2144 k a0 s4794 s4852

private theorem l4864 (k : Nat) (h : Excluded k) : ((v k 72 290) = 3) → False := by
    intro a0
    have s4852 : (v k 36 145) ≠ 1 := (fun hw => l4852 k h hw)
    have s4794 : (v k 72 289) ≠ 1 := (fun hw => l4794 k h hw)
    exact l2148 k a0 s4794 s4852

private theorem l4873 (k : Nat) (h : Excluded k) : ((v k 72 290) ≠ 1) → False := by
    intro a0
    have s4863 : (v k 72 290) ≠ 2 := (fun hw => l4863 k h hw)
    have s4801 : (v k 72 290) ≠ 0 := (fun hw => l4801 k h hw)
    have s4864 : (v k 72 290) ≠ 3 := (fun hw => l4864 k h hw)
    exact l295 k s4801 a0 s4863 s4864

private theorem l4877 (k : Nat) (h : Excluded k) : ((v k 216 870) = 1) → False := by
    intro a0
    have s4873 : (v k 72 290) = 1 := Classical.byContradiction (fun hw => l4873 k h hw)
    exact l3025 k a0 s4873

private theorem l4881 (k : Nat) (h : Excluded k) : ((v k 216 871) = 2) → False := by
    intro a0
    have s4877 : (v k 216 870) ≠ 1 := (fun hw => l4877 k h hw)
    exact l3043 k a0 s4877

private theorem l4882 (k : Nat) (h : Excluded k) : ((v k 216 871) = 3) → False := by
    intro a0
    have s4877 : (v k 216 870) ≠ 1 := (fun hw => l4877 k h hw)
    exact l3046 k a0 s4877

private theorem l4883 (k : Nat) (h : Excluded k) : ((v k 216 870) ≠ 0) → False := by
    intro a0
    have s4877 : (v k 216 870) ≠ 1 := (fun hw => l4877 k h hw)
    have s4834 : (v k 108 433) = 1 := Classical.byContradiction (fun hw => l4834 k h hw)
    exact l4832 k h s4834 a0 s4877

private theorem l4886 (k : Nat) (h : Excluded k) : ((v k 648 2610) = 0) → False := by
    intro a0
    have s4883 : (v k 216 870) = 0 := Classical.byContradiction (fun hw => l4883 k h hw)
    exact l4074 k a0 s4883

private theorem l4887 (k : Nat) (h : Excluded k) : ((v k 216 871) = 0) → False := by
    intro a0
    have s4883 : (v k 216 870) = 0 := Classical.byContradiction (fun hw => l4883 k h hw)
    exact l3038 k a0 s4883

private theorem l4888 (k : Nat) (h : Excluded k) : ((v k 648 2611) = 1) → False := by
    intro a0
    have s4886 : (v k 648 2610) ≠ 0 := (fun hw => l4886 k h hw)
    exact l4092 k a0 s4886

private theorem l4889 (k : Nat) (h : Excluded k) : ((v k 648 2611) = 2) → False := by
    intro a0
    have s4886 : (v k 648 2610) ≠ 0 := (fun hw => l4886 k h hw)
    exact l4094 k a0 s4886

private theorem l4890 (k : Nat) (h : Excluded k) : ((v k 216 871) ≠ 1) → False := by
    intro a0
    have s4887 : (v k 216 871) ≠ 0 := (fun hw => l4887 k h hw)
    have s4881 : (v k 216 871) ≠ 2 := (fun hw => l4881 k h hw)
    have s4882 : (v k 216 871) ≠ 3 := (fun hw => l4882 k h hw)
    exact l904 k s4887 a0 s4881 s4882

private theorem l4891 (k : Nat) (h : Excluded k) : ((v k 648 2611) ≠ 0) → False := by
    intro a0
    have s4888 : (v k 648 2611) ≠ 1 := (fun hw => l4888 k h hw)
    have s4889 : (v k 648 2611) ≠ 2 := (fun hw => l4889 k h hw)
    have s4688 : (v k 648 2611) ≠ 3 := (fun hw => l4688 k hw)
    exact l1569 k a0 s4888 s4889 s4688

private theorem l4892 (k : Nat) (h : Excluded k) : ((v k 432 1740) = 0) → False := by
    intro a0
    have s4883 : (v k 216 870) = 0 := Classical.byContradiction (fun hw => l4883 k h hw)
    exact l3657 k a0 s4883

private theorem l4893 (k : Nat) (h : Excluded k) : ((v k 432 1742) = 1) → False := by
    intro a0
    have s4890 : (v k 216 871) = 1 := Classical.byContradiction (fun hw => l4890 k h hw)
    exact l3687 k a0 s4890

private theorem l4894 (k : Nat) (h : Excluded k) : ((v k 648 2613) = 1) → False := by
    intro a0
    have s4890 : (v k 216 871) = 1 := Classical.byContradiction (fun hw => l4890 k h hw)
    exact l4117 k a0 s4890

private theorem l4895 (k : Nat) (h : Excluded k) : ((v k 648 2612) = 0) → False := by
    intro a0
    have s4891 : (v k 648 2611) = 0 := Classical.byContradiction (fun hw => l4891 k h hw)
    exact l4100 k a0 s4891

private theorem l4896 (k : Nat) (h : Excluded k) : ((v k 432 1741) = 1) → False := by
    intro a0
    have s4892 : (v k 432 1740) ≠ 0 := (fun hw => l4892 k h hw)
    exact l3676 k a0 s4892

private theorem l4897 (k : Nat) (h : Excluded k) : ((v k 432 1741) = 2) → False := by
    intro a0
    have s4892 : (v k 432 1740) ≠ 0 := (fun hw => l4892 k h hw)
    exact l3678 k a0 s4892

private theorem l4899 (k : Nat) (h : Excluded k) : ((v k 648 2613) = 3) → False := by
    intro a0
    have s4895 : (v k 648 2612) ≠ 0 := (fun hw => l4895 k h hw)
    have s4887 : (v k 216 871) ≠ 0 := (fun hw => l4887 k h hw)
    exact l4125 k a0 s4895 s4887

private theorem l4900 (k : Nat) (h : Excluded k) : ((v k 432 1741) ≠ 0) → False := by
    intro a0
    have s4896 : (v k 432 1741) ≠ 1 := (fun hw => l4896 k h hw)
    exact l4696 k a0 s4896

private theorem l4901 (k : Nat) (h : Excluded k) : ((v k 432 1742) = 3) → False := by
    intro a0
    have s4897 : (v k 432 1741) ≠ 2 := (fun hw => l4897 k h hw)
    have s4881 : (v k 216 871) ≠ 2 := (fun hw => l4881 k h hw)
    exact l3697 k a0 s4897 s4881

private theorem l4902 (k : Nat) (h : Excluded k) : ((v k 432 1742) = 0) → False := by
    intro a0
    have s4900 : (v k 432 1741) = 0 := Classical.byContradiction (fun hw => l4900 k h hw)
    exact l3684 k a0 s4900

private theorem l4903 (k : Nat) (h : Excluded k) : ((v k 1296 5223) = 0) → False := by
    intro a0
    have s4900 : (v k 432 1741) = 0 := Classical.byContradiction (fun hw => l4900 k h hw)
    exact l4531 k a0 s4900

private theorem l4904 (k : Nat) (h : Excluded k) : ((v k 432 1742) ≠ 2) → False := by
    intro a0
    have s4901 : (v k 432 1742) ≠ 3 := (fun hw => l4901 k h hw)
    have s4902 : (v k 432 1742) ≠ 0 := (fun hw => l4902 k h hw)
    have s4893 : (v k 432 1742) ≠ 1 := (fun hw => l4893 k h hw)
    exact l1324 k s4902 s4893 a0 s4901

private theorem l4905 (k : Nat) (h : Excluded k) : ((v k 648 2613) = 2) → False := by
    intro a0
    have s4895 : (v k 648 2612) ≠ 0 := (fun hw => l4895 k h hw)
    have s4887 : (v k 216 871) ≠ 0 := (fun hw => l4887 k h hw)
    exact l4121 k a0 s4895 s4887

private theorem l4906 (k : Nat) (h : Excluded k) : ((v k 648 2613) ≠ 0) → False := by
    intro a0
    have s4899 : (v k 648 2613) ≠ 3 := (fun hw => l4899 k h hw)
    have s4905 : (v k 648 2613) ≠ 2 := (fun hw => l4905 k h hw)
    have s4894 : (v k 648 2613) ≠ 1 := (fun hw => l4894 k h hw)
    exact l1583 k a0 s4894 s4905 s4899

private theorem l4907 (k : Nat) (h : Excluded k) : ((v k 1296 5224) = 1) → False := by
    intro a0
    have s4903 : (v k 1296 5223) ≠ 0 := (fun hw => l4903 k h hw)
    have s4895 : (v k 648 2612) ≠ 0 := (fun hw => l4895 k h hw)
    exact l4548 k a0 s4903 s4895

private theorem l4908 (k : Nat) (h : Excluded k) : ((v k 1296 5224) = 2) → False := by
    intro a0
    have s4903 : (v k 1296 5223) ≠ 0 := (fun hw => l4903 k h hw)
    have s4895 : (v k 648 2612) ≠ 0 := (fun hw => l4895 k h hw)
    exact l4551 k a0 s4903 s4895

private theorem l4909 (k : Nat) (h : Excluded k) : ((v k 1296 5224) = 3) → False := by
    intro a0
    have s4903 : (v k 1296 5223) ≠ 0 := (fun hw => l4903 k h hw)
    have s4895 : (v k 648 2612) ≠ 0 := (fun hw => l4895 k h hw)
    exact l4555 k a0 s4903 s4895

private theorem l4910 (k : Nat) (h : Excluded k) : ((v k 1296 5226) = 2) → False := by
    intro a0
    have s4904 : (v k 432 1742) = 2 := Classical.byContradiction (fun hw => l4904 k h hw)
    exact l4577 k a0 s4904

private theorem l4911 (k : Nat) (h : Excluded k) : ((v k 1296 5226) = 0) → False := by
    intro a0
    have s4906 : (v k 648 2613) = 0 := Classical.byContradiction (fun hw => l4906 k h hw)
    exact l4569 k a0 s4906

private theorem l4912 (k : Nat) (h : Excluded k) : ((v k 1296 5225) = 2) → False := by
    intro a0
    have s4907 : (v k 1296 5224) ≠ 1 := (fun hw => l4907 k h hw)
    exact l4563 k a0 s4907

private theorem l4913 (k : Nat) (h : Excluded k) : ((v k 1296 5224) ≠ 0) → False := by
    intro a0
    have s4908 : (v k 1296 5224) ≠ 2 := (fun hw => l4908 k h hw)
    have s4907 : (v k 1296 5224) ≠ 1 := (fun hw => l4907 k h hw)
    have s4909 : (v k 1296 5224) ≠ 3 := (fun hw => l4909 k h hw)
    exact l1849 k a0 s4907 s4908 s4909

private theorem l4914 (k : Nat) (h : Excluded k) : ((v k 1296 5226) ≠ 1) → False := by
    intro a0
    have s4911 : (v k 1296 5226) ≠ 0 := (fun hw => l4911 k h hw)
    have s4910 : (v k 1296 5226) ≠ 2 := (fun hw => l4910 k h hw)
    have s4593 : (v k 1296 5226) ≠ 3 := (fun hw => l4593 k h hw)
    exact l1863 k s4911 a0 s4910 s4593

private theorem l4915 (k : Nat) (h : Excluded k) : ((v k 1296 5225) = 0) → False := by
    intro a0
    have s4913 : (v k 1296 5224) = 0 := Classical.byContradiction (fun hw => l4913 k h hw)
    exact l4558 k a0 s4913

private theorem l4916 (k : Nat) (h : Excluded k) : ((v k 1296 5225) = 1) → False := by
    intro a0
    have s4914 : (v k 1296 5226) = 1 := Classical.byContradiction (fun hw => l4914 k h hw)
    exact l4571 k s4914 a0

private theorem l4917 (k : Nat) (h : Excluded k) : False := by
    have s4916 : (v k 1296 5225) ≠ 1 := (fun hw => l4916 k h hw)
    have s4915 : (v k 1296 5225) ≠ 0 := (fun hw => l4915 k h hw)
    have s4912 : (v k 1296 5225) ≠ 2 := (fun hw => l4912 k h hw)
    have s4594 : (v k 1296 5225) ≠ 3 := (fun hw => l4594 k hw)
    exact l1856 k s4915 s4916 s4912 s4594

end W11

/-- A certified window for indices in [5010,5052), modulo translation by 1296. -/

theorem window11 (k n : Nat) (lo : 1296*k+5010 ≤ n) (hi : n < 1296*k+5052) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W11.l4917 k
  exact ⟨avoid 5052 (by omega) (by omega),
    avoid 5058 (by omega) (by omega),
    avoid 5100 (by omega) (by omega),
    avoid 5118 (by omega) (by omega),
    avoid 5124 (by omega) (by omega),
    avoid 5148 (by omega) (by omega),
    avoid 5208 (by omega) (by omega),
    avoid 5226 (by omega) (by omega)⟩

end IMark

end NHLocal
