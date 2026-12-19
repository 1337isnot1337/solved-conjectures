import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow12

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow12.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W12

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 5226 ≠ 3 ∧ v k 1296 5292 ≠ 3

private theorem l26 (k : Nat) : ((v k 12 47) = 1) → ((v k 12 47) = 2) → False := distinct12 (v k 12 47)

private theorem l30 (k : Nat) : ((v k 12 48) = 0) → ((v k 12 48) = 1) → False := distinct01 (v k 12 48)

private theorem l36 (k : Nat) : ((v k 12 49) ≠ 0) → ((v k 12 49) ≠ 1) → ((v k 12 49) ≠ 2) → ((v k 12 49) ≠ 3) → False := allVals (v k 12 49)

private theorem l38 (k : Nat) : ((v k 12 49) = 0) → ((v k 12 49) = 2) → False := distinct02 (v k 12 49)

private theorem l50 (k : Nat) : ((v k 18 71) ≠ 0) → ((v k 18 71) ≠ 1) → ((v k 18 71) ≠ 2) → ((v k 18 71) ≠ 3) → False := allVals (v k 18 71)

private theorem l58 (k : Nat) : ((v k 18 72) = 0) → ((v k 18 72) = 1) → False := distinct01 (v k 18 72)

private theorem l64 (k : Nat) : ((v k 18 73) ≠ 0) → ((v k 18 73) ≠ 1) → ((v k 18 73) ≠ 2) → ((v k 18 73) ≠ 3) → False := allVals (v k 18 73)

private theorem l65 (k : Nat) : ((v k 18 73) = 0) → ((v k 18 73) = 1) → False := distinct01 (v k 18 73)

private theorem l66 (k : Nat) : ((v k 18 73) = 0) → ((v k 18 73) = 2) → False := distinct02 (v k 18 73)

private theorem l85 (k : Nat) : ((v k 24 95) ≠ 0) → ((v k 24 95) ≠ 1) → ((v k 24 95) ≠ 2) → ((v k 24 95) ≠ 3) → False := allVals (v k 24 95)

private theorem l99 (k : Nat) : ((v k 24 97) ≠ 0) → ((v k 24 97) ≠ 1) → ((v k 24 97) ≠ 2) → ((v k 24 97) ≠ 3) → False := allVals (v k 24 97)

private theorem l106 (k : Nat) : ((v k 24 98) ≠ 0) → ((v k 24 98) ≠ 1) → ((v k 24 98) ≠ 2) → ((v k 24 98) ≠ 3) → False := allVals (v k 24 98)

private theorem l110 (k : Nat) : ((v k 24 98) = 1) → ((v k 24 98) = 2) → False := distinct12 (v k 24 98)

private theorem l135 (k : Nat) : ((v k 36 140) = 0) → ((v k 36 140) = 1) → False := distinct01 (v k 36 140)

private theorem l136 (k : Nat) : ((v k 36 140) = 0) → ((v k 36 140) = 2) → False := distinct02 (v k 36 140)

private theorem l141 (k : Nat) : ((v k 36 141) ≠ 0) → ((v k 36 141) ≠ 1) → ((v k 36 141) ≠ 2) → ((v k 36 141) ≠ 3) → False := allVals (v k 36 141)

private theorem l149 (k : Nat) : ((v k 36 142) = 0) → ((v k 36 142) = 1) → False := distinct01 (v k 36 142)

private theorem l150 (k : Nat) : ((v k 36 142) = 0) → ((v k 36 142) = 2) → False := distinct02 (v k 36 142)

private theorem l155 (k : Nat) : ((v k 36 143) ≠ 0) → ((v k 36 143) ≠ 1) → ((v k 36 143) ≠ 2) → ((v k 36 143) ≠ 3) → False := allVals (v k 36 143)

private theorem l162 (k : Nat) : ((v k 36 144) ≠ 0) → ((v k 36 144) ≠ 1) → ((v k 36 144) ≠ 2) → ((v k 36 144) ≠ 3) → False := allVals (v k 36 144)

private theorem l163 (k : Nat) : ((v k 36 144) = 0) → ((v k 36 144) = 1) → False := distinct01 (v k 36 144)

private theorem l164 (k : Nat) : ((v k 36 144) = 0) → ((v k 36 144) = 2) → False := distinct02 (v k 36 144)

private theorem l169 (k : Nat) : ((v k 36 145) ≠ 0) → ((v k 36 145) ≠ 1) → ((v k 36 145) ≠ 2) → ((v k 36 145) ≠ 3) → False := allVals (v k 36 145)

private theorem l170 (k : Nat) : ((v k 36 145) = 0) → ((v k 36 145) = 1) → False := distinct01 (v k 36 145)

private theorem l176 (k : Nat) : ((v k 36 146) ≠ 0) → ((v k 36 146) ≠ 1) → ((v k 36 146) ≠ 2) → ((v k 36 146) ≠ 3) → False := allVals (v k 36 146)

private theorem l180 (k : Nat) : ((v k 36 146) = 1) → ((v k 36 146) = 2) → False := distinct12 (v k 36 146)

private theorem l183 (k : Nat) : ((v k 36 147) ≠ 0) → ((v k 36 147) ≠ 1) → ((v k 36 147) ≠ 2) → ((v k 36 147) ≠ 3) → False := allVals (v k 36 147)

private theorem l191 (k : Nat) : ((v k 48 195) = 0) → ((v k 48 195) = 1) → False := distinct01 (v k 48 195)

private theorem l192 (k : Nat) : ((v k 48 195) = 0) → ((v k 48 195) = 2) → False := distinct02 (v k 48 195)

private theorem l197 (k : Nat) : ((v k 48 196) ≠ 0) → ((v k 48 196) ≠ 1) → ((v k 48 196) ≠ 2) → ((v k 48 196) ≠ 3) → False := allVals (v k 48 196)

private theorem l212 (k : Nat) : ((v k 54 216) = 0) → ((v k 54 216) = 1) → False := distinct01 (v k 54 216)

private theorem l213 (k : Nat) : ((v k 54 216) = 0) → ((v k 54 216) = 2) → False := distinct02 (v k 54 216)

private theorem l218 (k : Nat) : ((v k 54 217) ≠ 0) → ((v k 54 217) ≠ 1) → ((v k 54 217) ≠ 2) → ((v k 54 217) ≠ 3) → False := allVals (v k 54 217)

private theorem l232 (k : Nat) : ((v k 54 219) ≠ 0) → ((v k 54 219) ≠ 1) → ((v k 54 219) ≠ 2) → ((v k 54 219) ≠ 3) → False := allVals (v k 54 219)

private theorem l255 (k : Nat) : ((v k 72 286) = 0) → ((v k 72 286) = 2) → False := distinct02 (v k 72 286)

private theorem l260 (k : Nat) : ((v k 72 287) ≠ 0) → ((v k 72 287) ≠ 1) → ((v k 72 287) ≠ 2) → ((v k 72 287) ≠ 3) → False := allVals (v k 72 287)

private theorem l268 (k : Nat) : ((v k 72 288) = 0) → ((v k 72 288) = 1) → False := distinct01 (v k 72 288)

private theorem l274 (k : Nat) : ((v k 72 289) ≠ 0) → ((v k 72 289) ≠ 1) → ((v k 72 289) ≠ 2) → ((v k 72 289) ≠ 3) → False := allVals (v k 72 289)

private theorem l281 (k : Nat) : ((v k 72 290) ≠ 0) → ((v k 72 290) ≠ 1) → ((v k 72 290) ≠ 2) → ((v k 72 290) ≠ 3) → False := allVals (v k 72 290)

private theorem l285 (k : Nat) : ((v k 72 290) = 1) → ((v k 72 290) = 2) → False := distinct12 (v k 72 290)

private theorem l288 (k : Nat) : ((v k 72 291) ≠ 0) → ((v k 72 291) ≠ 1) → ((v k 72 291) ≠ 2) → ((v k 72 291) ≠ 3) → False := allVals (v k 72 291)

private theorem l295 (k : Nat) : ((v k 72 292) ≠ 0) → ((v k 72 292) ≠ 1) → ((v k 72 292) ≠ 2) → ((v k 72 292) ≠ 3) → False := allVals (v k 72 292)

private theorem l296 (k : Nat) : ((v k 72 292) = 0) → ((v k 72 292) = 1) → False := distinct01 (v k 72 292)

private theorem l302 (k : Nat) : ((v k 72 293) ≠ 0) → ((v k 72 293) ≠ 1) → ((v k 72 293) ≠ 2) → ((v k 72 293) ≠ 3) → False := allVals (v k 72 293)

private theorem l303 (k : Nat) : ((v k 72 293) = 0) → ((v k 72 293) = 1) → False := distinct01 (v k 72 293)

private theorem l309 (k : Nat) : ((v k 72 294) ≠ 0) → ((v k 72 294) ≠ 1) → ((v k 72 294) ≠ 2) → ((v k 72 294) ≠ 3) → False := allVals (v k 72 294)

private theorem l325 (k : Nat) : ((v k 108 432) = 0) → ((v k 108 432) = 2) → False := distinct02 (v k 108 432)

private theorem l330 (k : Nat) : ((v k 108 433) ≠ 0) → ((v k 108 433) ≠ 1) → ((v k 108 433) ≠ 2) → ((v k 108 433) ≠ 3) → False := allVals (v k 108 433)

private theorem l344 (k : Nat) : ((v k 108 435) ≠ 0) → ((v k 108 435) ≠ 1) → ((v k 108 435) ≠ 2) → ((v k 108 435) ≠ 3) → False := allVals (v k 108 435)

private theorem l352 (k : Nat) : ((v k 108 436) = 0) → ((v k 108 436) = 1) → False := distinct01 (v k 108 436)

private theorem l358 (k : Nat) : ((v k 108 437) ≠ 0) → ((v k 108 437) ≠ 1) → ((v k 108 437) ≠ 2) → ((v k 108 437) ≠ 3) → False := allVals (v k 108 437)

private theorem l367 (k : Nat) : ((v k 108 438) = 0) → ((v k 108 438) = 2) → False := distinct02 (v k 108 438)

private theorem l372 (k : Nat) : ((v k 108 439) ≠ 0) → ((v k 108 439) ≠ 1) → ((v k 108 439) ≠ 2) → ((v k 108 439) ≠ 3) → False := allVals (v k 108 439)

private theorem l380 (k : Nat) : ((v k 108 440) = 0) → ((v k 108 440) = 1) → False := distinct01 (v k 108 440)

private theorem l386 (k : Nat) : ((v k 108 441) ≠ 0) → ((v k 108 441) ≠ 1) → ((v k 108 441) ≠ 2) → ((v k 108 441) ≠ 3) → False := allVals (v k 108 441)

private theorem l414 (k : Nat) : ((v k 144 585) ≠ 0) → ((v k 144 585) ≠ 1) → ((v k 144 585) ≠ 2) → ((v k 144 585) ≠ 3) → False := allVals (v k 144 585)

private theorem l443 (k : Nat) : ((v k 162 660) = 0) → ((v k 162 660) = 1) → False := distinct01 (v k 162 660)

private theorem l449 (k : Nat) : ((v k 162 661) ≠ 0) → ((v k 162 661) ≠ 1) → ((v k 162 661) ≠ 2) → ((v k 162 661) ≠ 3) → False := allVals (v k 162 661)

private theorem l470 (k : Nat) : ((v k 216 868) ≠ 0) → ((v k 216 868) ≠ 1) → ((v k 216 868) ≠ 2) → ((v k 216 868) ≠ 3) → False := allVals (v k 216 868)

private theorem l472 (k : Nat) : ((v k 216 868) = 0) → ((v k 216 868) = 2) → False := distinct02 (v k 216 868)

private theorem l477 (k : Nat) : ((v k 216 869) ≠ 0) → ((v k 216 869) ≠ 1) → ((v k 216 869) ≠ 2) → ((v k 216 869) ≠ 3) → False := allVals (v k 216 869)

private theorem l484 (k : Nat) : ((v k 216 870) ≠ 0) → ((v k 216 870) ≠ 1) → ((v k 216 870) ≠ 2) → ((v k 216 870) ≠ 3) → False := allVals (v k 216 870)

private theorem l491 (k : Nat) : ((v k 216 871) ≠ 0) → ((v k 216 871) ≠ 1) → ((v k 216 871) ≠ 2) → ((v k 216 871) ≠ 3) → False := allVals (v k 216 871)

private theorem l507 (k : Nat) : ((v k 216 878) = 0) → ((v k 216 878) = 2) → False := distinct02 (v k 216 878)

private theorem l509 (k : Nat) : ((v k 216 878) = 1) → ((v k 216 878) = 2) → False := distinct12 (v k 216 878)

private theorem l512 (k : Nat) : ((v k 216 879) ≠ 0) → ((v k 216 879) ≠ 1) → ((v k 216 879) ≠ 2) → ((v k 216 879) ≠ 3) → False := allVals (v k 216 879)

private theorem l520 (k : Nat) : ((v k 216 880) = 0) → ((v k 216 880) = 1) → False := distinct01 (v k 216 880)

private theorem l521 (k : Nat) : ((v k 216 880) = 0) → ((v k 216 880) = 2) → False := distinct02 (v k 216 880)

private theorem l526 (k : Nat) : ((v k 216 881) ≠ 0) → ((v k 216 881) ≠ 1) → ((v k 216 881) ≠ 2) → ((v k 216 881) ≠ 3) → False := allVals (v k 216 881)

private theorem l533 (k : Nat) : ((v k 216 882) ≠ 0) → ((v k 216 882) ≠ 1) → ((v k 216 882) ≠ 2) → ((v k 216 882) ≠ 3) → False := allVals (v k 216 882)

private theorem l562 (k : Nat) : ((v k 324 1320) = 0) → ((v k 324 1320) = 1) → False := distinct01 (v k 324 1320)

private theorem l568 (k : Nat) : ((v k 324 1321) ≠ 0) → ((v k 324 1321) ≠ 1) → ((v k 324 1321) ≠ 2) → ((v k 324 1321) ≠ 3) → False := allVals (v k 324 1321)

private theorem l597 (k : Nat) : ((v k 432 1740) = 0) → ((v k 432 1740) = 1) → False := distinct01 (v k 432 1740)

private theorem l598 (k : Nat) : ((v k 432 1740) = 0) → ((v k 432 1740) = 2) → False := distinct02 (v k 432 1740)

private theorem l603 (k : Nat) : ((v k 432 1741) ≠ 0) → ((v k 432 1741) ≠ 1) → ((v k 432 1741) ≠ 2) → ((v k 432 1741) ≠ 3) → False := allVals (v k 432 1741)

private theorem l610 (k : Nat) : ((v k 432 1742) ≠ 0) → ((v k 432 1742) ≠ 1) → ((v k 432 1742) ≠ 2) → ((v k 432 1742) ≠ 3) → False := allVals (v k 432 1742)

private theorem l625 (k : Nat) : ((v k 432 1762) = 0) → ((v k 432 1762) = 1) → False := distinct01 (v k 432 1762)

private theorem l631 (k : Nat) : ((v k 432 1763) ≠ 0) → ((v k 432 1763) ≠ 1) → ((v k 432 1763) ≠ 2) → ((v k 432 1763) ≠ 3) → False := allVals (v k 432 1763)

private theorem l633 (k : Nat) : ((v k 432 1763) = 0) → ((v k 432 1763) = 2) → False := distinct02 (v k 432 1763)

private theorem l638 (k : Nat) : ((v k 432 1764) ≠ 0) → ((v k 432 1764) ≠ 1) → ((v k 432 1764) ≠ 2) → ((v k 432 1764) ≠ 3) → False := allVals (v k 432 1764)

private theorem l654 (k : Nat) : ((v k 648 2610) = 0) → ((v k 648 2610) = 2) → False := distinct02 (v k 648 2610)

private theorem l659 (k : Nat) : ((v k 648 2611) ≠ 0) → ((v k 648 2611) ≠ 1) → ((v k 648 2611) ≠ 2) → ((v k 648 2611) ≠ 3) → False := allVals (v k 648 2611)

private theorem l673 (k : Nat) : ((v k 648 2613) ≠ 0) → ((v k 648 2613) ≠ 1) → ((v k 648 2613) ≠ 2) → ((v k 648 2613) ≠ 3) → False := allVals (v k 648 2613)

private theorem l694 (k : Nat) : ((v k 648 2644) ≠ 0) → ((v k 648 2644) ≠ 1) → ((v k 648 2644) ≠ 2) → ((v k 648 2644) ≠ 3) → False := allVals (v k 648 2644)

private theorem l708 (k : Nat) : ((v k 648 2646) ≠ 0) → ((v k 648 2646) ≠ 1) → ((v k 648 2646) ≠ 2) → ((v k 648 2646) ≠ 3) → False := allVals (v k 648 2646)

private theorem l729 (k : Nat) : ((v k 1296 5224) ≠ 0) → ((v k 1296 5224) ≠ 1) → ((v k 1296 5224) ≠ 2) → ((v k 1296 5224) ≠ 3) → False := allVals (v k 1296 5224)

private theorem l731 (k : Nat) : ((v k 1296 5224) = 0) → ((v k 1296 5224) = 2) → False := distinct02 (v k 1296 5224)

private theorem l736 (k : Nat) : ((v k 1296 5225) ≠ 0) → ((v k 1296 5225) ≠ 1) → ((v k 1296 5225) ≠ 2) → ((v k 1296 5225) ≠ 3) → False := allVals (v k 1296 5225)

private theorem l743 (k : Nat) : ((v k 1296 5226) ≠ 0) → ((v k 1296 5226) ≠ 1) → ((v k 1296 5226) ≠ 2) → ((v k 1296 5226) ≠ 3) → False := allVals (v k 1296 5226)

private theorem l764 (k : Nat) : ((v k 1296 5290) ≠ 0) → ((v k 1296 5290) ≠ 1) → ((v k 1296 5290) ≠ 2) → ((v k 1296 5290) ≠ 3) → False := allVals (v k 1296 5290)

private theorem l766 (k : Nat) : ((v k 1296 5290) = 0) → ((v k 1296 5290) = 2) → False := distinct02 (v k 1296 5290)

private theorem l771 (k : Nat) : ((v k 1296 5291) ≠ 0) → ((v k 1296 5291) ≠ 1) → ((v k 1296 5291) ≠ 2) → ((v k 1296 5291) ≠ 3) → False := allVals (v k 1296 5291)

private theorem l778 (k : Nat) : ((v k 1296 5292) ≠ 0) → ((v k 1296 5292) ≠ 1) → ((v k 1296 5292) ≠ 2) → ((v k 1296 5292) ≠ 3) → False := allVals (v k 1296 5292)

private theorem l785 (k : Nat) : ((v k 12 48) = 0) → ((v k 12 47) = 0) → False := m23x00 (v k 12 47) (v k 6 24) (v k 4 16) (eqAt k 2 47)

private theorem l805 (k : Nat) : ((v k 12 49) = 1) → ((v k 12 48) ≠ 0) → False := money10 (v k 12 48) (eqAt k 2 48)

private theorem l807 (k : Nat) : ((v k 12 49) = 2) → ((v k 12 48) ≠ 0) → False := money20 (v k 12 48) (eqAt k 2 48)

private theorem l808 (k : Nat) : ((v k 12 49) = 2) → ((v k 12 48) ≠ 1) → False := money21 (v k 12 48) (eqAt k 2 48)

private theorem l810 (k : Nat) : ((v k 12 49) = 3) → ((v k 12 48) ≠ 0) → False := money30 (v k 12 48) (eqAt k 2 48)

private theorem l811 (k : Nat) : ((v k 12 49) = 3) → ((v k 12 48) ≠ 1) → False := money31 (v k 12 48) (eqAt k 2 48)

private theorem l815 (k : Nat) : ((v k 18 71) = 1) → ((v k 18 70) ≠ 0) → False := money10 (v k 18 70) (eqAt k 3 70)

private theorem l817 (k : Nat) : ((v k 18 71) = 2) → ((v k 18 70) ≠ 0) → False := money20 (v k 18 70) (eqAt k 3 70)

private theorem l820 (k : Nat) : ((v k 18 71) = 3) → ((v k 18 70) ≠ 0) → False := money30 (v k 18 70) (eqAt k 3 70)

private theorem l823 (k : Nat) : ((v k 18 73) = 0) → ((v k 18 72) = 0) → False := monex00 (v k 18 72) (eqAt k 3 72)

private theorem l824 (k : Nat) : ((v k 18 73) = 1) → ((v k 18 72) = 1) → False := monex10 (v k 18 72) (eqAt k 3 72)

private theorem l825 (k : Nat) : ((v k 18 73) = 1) → ((v k 18 72) ≠ 0) → False := money10 (v k 18 72) (eqAt k 3 72)

private theorem l827 (k : Nat) : ((v k 18 73) = 2) → ((v k 18 72) ≠ 0) → False := money20 (v k 18 72) (eqAt k 3 72)

private theorem l828 (k : Nat) : ((v k 18 73) = 2) → ((v k 18 72) ≠ 1) → False := money21 (v k 18 72) (eqAt k 3 72)

private theorem l830 (k : Nat) : ((v k 18 73) = 3) → ((v k 18 72) ≠ 0) → False := money30 (v k 18 72) (eqAt k 3 72)

private theorem l831 (k : Nat) : ((v k 18 73) = 3) → ((v k 18 72) ≠ 1) → False := money31 (v k 18 72) (eqAt k 3 72)

private theorem l834 (k : Nat) : ((v k 24 94) = 0) → ((v k 12 47) = 0) → False := m2x01 (v k 24 93) (v k 12 47) (eqAt k 4 93)

private theorem l849 (k : Nat) : ((v k 24 95) = 1) → ((v k 24 94) ≠ 0) → False := money10 (v k 24 94) (eqAt k 4 94)

private theorem l851 (k : Nat) : ((v k 24 95) = 2) → ((v k 24 94) ≠ 0) → False := money20 (v k 24 94) (eqAt k 4 94)

private theorem l854 (k : Nat) : ((v k 24 95) = 3) → ((v k 24 94) ≠ 0) → False := money30 (v k 24 94) (eqAt k 4 94)

private theorem l857 (k : Nat) : ((v k 24 96) = 0) → ((v k 24 95) = 0) → False := m23x00 (v k 24 95) (v k 12 48) (v k 8 32) (eqAt k 4 95)

private theorem l877 (k : Nat) : ((v k 24 97) = 1) → ((v k 24 96) ≠ 0) → False := money10 (v k 24 96) (eqAt k 4 96)

private theorem l879 (k : Nat) : ((v k 24 97) = 2) → ((v k 24 96) ≠ 0) → False := money20 (v k 24 96) (eqAt k 4 96)

private theorem l882 (k : Nat) : ((v k 24 97) = 3) → ((v k 24 96) ≠ 0) → False := money30 (v k 24 96) (eqAt k 4 96)

private theorem l886 (k : Nat) : ((v k 24 98) = 0) → ((v k 12 49) = 0) → False := m2x01 (v k 24 97) (v k 12 49) (eqAt k 4 97)

private theorem l893 (k : Nat) : ((v k 24 98) = 2) → ((v k 24 97) ≠ 1) → ((v k 12 49) ≠ 1) → False := m2y21 (v k 24 97) (v k 12 49) (eqAt k 4 97)

private theorem l897 (k : Nat) : ((v k 24 98) = 3) → ((v k 24 97) ≠ 1) → ((v k 12 49) ≠ 1) → False := m2y31 (v k 24 97) (v k 12 49) (eqAt k 4 97)

private theorem l900 (k : Nat) : ((v k 36 140) = 0) → ((v k 18 70) = 0) → False := m2x01 (v k 36 139) (v k 18 70) (eqAt k 6 139)

private theorem l917 (k : Nat) : ((v k 36 141) = 1) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y10 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l920 (k : Nat) : ((v k 36 141) = 2) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y20 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l924 (k : Nat) : ((v k 36 141) = 3) → ((v k 36 140) ≠ 0) → ((v k 12 47) ≠ 0) → False := m3y30 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l925 (k : Nat) : ((v k 36 141) = 3) → ((v k 36 140) ≠ 1) → ((v k 12 47) ≠ 1) → False := m3y31 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l926 (k : Nat) : ((v k 36 141) = 3) → ((v k 36 140) ≠ 2) → ((v k 12 47) ≠ 2) → False := m3y32 (v k 36 140) (v k 12 47) (eqAt k 6 140)

private theorem l927 (k : Nat) : ((v k 36 142) = 0) → ((v k 36 141) = 0) → False := m2x00 (v k 36 141) (v k 18 71) (eqAt k 6 141)

private theorem l928 (k : Nat) : ((v k 36 142) = 0) → ((v k 18 71) = 0) → False := m2x01 (v k 36 141) (v k 18 71) (eqAt k 6 141)

private theorem l943 (k : Nat) : ((v k 36 143) = 1) → ((v k 36 142) ≠ 0) → False := money10 (v k 36 142) (eqAt k 6 142)

private theorem l945 (k : Nat) : ((v k 36 143) = 2) → ((v k 36 142) ≠ 0) → False := money20 (v k 36 142) (eqAt k 6 142)

private theorem l946 (k : Nat) : ((v k 36 143) = 2) → ((v k 36 142) ≠ 1) → False := money21 (v k 36 142) (eqAt k 6 142)

private theorem l948 (k : Nat) : ((v k 36 143) = 3) → ((v k 36 142) ≠ 0) → False := money30 (v k 36 142) (eqAt k 6 142)

private theorem l950 (k : Nat) : ((v k 36 143) = 3) → ((v k 36 142) ≠ 2) → False := money32 (v k 36 142) (eqAt k 6 142)

private theorem l951 (k : Nat) : ((v k 36 144) = 0) → ((v k 36 143) = 0) → False := m23x00 (v k 36 143) (v k 18 72) (v k 12 48) (eqAt k 6 143)

private theorem l952 (k : Nat) : ((v k 36 144) = 0) → ((v k 18 72) = 0) → False := m23x01 (v k 36 143) (v k 18 72) (v k 12 48) (eqAt k 6 143)

private theorem l953 (k : Nat) : ((v k 36 144) = 0) → ((v k 12 48) = 0) → False := m23x02 (v k 36 143) (v k 18 72) (v k 12 48) (eqAt k 6 143)

private theorem l957 (k : Nat) : ((v k 36 144) = 1) → ((v k 36 143) ≠ 0) → ((v k 18 72) ≠ 0) → ((v k 12 48) ≠ 0) → False := m23y10 (v k 36 143) (v k 18 72) (v k 12 48) (eqAt k 6 143)

private theorem l961 (k : Nat) : ((v k 36 144) = 2) → ((v k 36 143) ≠ 0) → ((v k 18 72) ≠ 0) → ((v k 12 48) ≠ 0) → False := m23y20 (v k 36 143) (v k 18 72) (v k 12 48) (eqAt k 6 143)

private theorem l966 (k : Nat) : ((v k 36 144) = 3) → ((v k 36 143) ≠ 0) → ((v k 18 72) ≠ 0) → ((v k 12 48) ≠ 0) → False := m23y30 (v k 36 143) (v k 18 72) (v k 12 48) (eqAt k 6 143)

private theorem l971 (k : Nat) : ((v k 36 145) = 1) → ((v k 36 144) ≠ 0) → False := money10 (v k 36 144) (eqAt k 6 144)

private theorem l973 (k : Nat) : ((v k 36 145) = 2) → ((v k 36 144) ≠ 0) → False := money20 (v k 36 144) (eqAt k 6 144)

private theorem l974 (k : Nat) : ((v k 36 145) = 2) → ((v k 36 144) ≠ 1) → False := money21 (v k 36 144) (eqAt k 6 144)

private theorem l976 (k : Nat) : ((v k 36 145) = 3) → ((v k 36 144) ≠ 0) → False := money30 (v k 36 144) (eqAt k 6 144)

private theorem l978 (k : Nat) : ((v k 36 145) = 3) → ((v k 36 144) ≠ 2) → False := money32 (v k 36 144) (eqAt k 6 144)

private theorem l979 (k : Nat) : ((v k 36 146) = 0) → ((v k 36 145) = 0) → False := m2x00 (v k 36 145) (v k 18 73) (eqAt k 6 145)

private theorem l980 (k : Nat) : ((v k 36 146) = 0) → ((v k 18 73) = 0) → False := m2x01 (v k 36 145) (v k 18 73) (eqAt k 6 145)

private theorem l981 (k : Nat) : ((v k 36 146) = 1) → ((v k 36 145) = 1) → False := m2x10 (v k 36 145) (v k 18 73) (eqAt k 6 145)

private theorem l982 (k : Nat) : ((v k 36 146) = 1) → ((v k 18 73) = 1) → False := m2x11 (v k 36 145) (v k 18 73) (eqAt k 6 145)

private theorem l986 (k : Nat) : ((v k 36 146) = 2) → ((v k 36 145) ≠ 0) → ((v k 18 73) ≠ 0) → False := m2y20 (v k 36 145) (v k 18 73) (eqAt k 6 145)

private theorem l987 (k : Nat) : ((v k 36 146) = 2) → ((v k 36 145) ≠ 1) → ((v k 18 73) ≠ 1) → False := m2y21 (v k 36 145) (v k 18 73) (eqAt k 6 145)

private theorem l992 (k : Nat) : ((v k 36 146) = 3) → ((v k 36 145) ≠ 2) → ((v k 18 73) ≠ 2) → False := m2y32 (v k 36 145) (v k 18 73) (eqAt k 6 145)

private theorem l994 (k : Nat) : ((v k 36 147) = 0) → ((v k 12 49) = 0) → False := m3x01 (v k 36 146) (v k 12 49) (eqAt k 6 146)

private theorem l995 (k : Nat) : ((v k 36 147) = 1) → ((v k 36 146) = 1) → False := m3x10 (v k 36 146) (v k 12 49) (eqAt k 6 146)

private theorem l998 (k : Nat) : ((v k 36 147) = 2) → ((v k 36 146) = 2) → False := m3x20 (v k 36 146) (v k 12 49) (eqAt k 6 146)

private theorem l1001 (k : Nat) : ((v k 36 147) = 2) → ((v k 36 146) ≠ 1) → ((v k 12 49) ≠ 1) → False := m3y21 (v k 36 146) (v k 12 49) (eqAt k 6 146)

private theorem l1005 (k : Nat) : ((v k 36 147) = 3) → ((v k 36 146) ≠ 1) → ((v k 12 49) ≠ 1) → False := m3y31 (v k 36 146) (v k 12 49) (eqAt k 6 146)

private theorem l1006 (k : Nat) : ((v k 36 147) = 3) → ((v k 36 146) ≠ 2) → ((v k 12 49) ≠ 2) → False := m3y32 (v k 36 146) (v k 12 49) (eqAt k 6 146)

private theorem l1007 (k : Nat) : ((v k 48 196) = 0) → ((v k 48 195) = 0) → False := m2x00 (v k 48 195) (v k 24 98) (eqAt k 8 195)

private theorem l1010 (k : Nat) : ((v k 48 196) = 1) → ((v k 24 98) = 1) → False := m2x11 (v k 48 195) (v k 24 98) (eqAt k 8 195)

private theorem l1019 (k : Nat) : ((v k 48 196) = 3) → ((v k 48 195) ≠ 1) → ((v k 24 98) ≠ 1) → False := m2y31 (v k 48 195) (v k 24 98) (eqAt k 8 195)

private theorem l1020 (k : Nat) : ((v k 48 196) = 3) → ((v k 48 195) ≠ 2) → ((v k 24 98) ≠ 2) → False := m2y32 (v k 48 195) (v k 24 98) (eqAt k 8 195)

private theorem l1023 (k : Nat) : ((v k 54 216) = 0) → ((v k 18 72) = 0) → False := m23x02 (v k 54 215) (v k 27 108) (v k 18 72) (eqAt k 9 215)

private theorem l1041 (k : Nat) : ((v k 54 217) = 1) → ((v k 54 216) ≠ 0) → False := money10 (v k 54 216) (eqAt k 9 216)

private theorem l1043 (k : Nat) : ((v k 54 217) = 2) → ((v k 54 216) ≠ 0) → False := money20 (v k 54 216) (eqAt k 9 216)

private theorem l1044 (k : Nat) : ((v k 54 217) = 2) → ((v k 54 216) ≠ 1) → False := money21 (v k 54 216) (eqAt k 9 216)

private theorem l1046 (k : Nat) : ((v k 54 217) = 3) → ((v k 54 216) ≠ 0) → False := money30 (v k 54 216) (eqAt k 9 216)

private theorem l1048 (k : Nat) : ((v k 54 217) = 3) → ((v k 54 216) ≠ 2) → False := money32 (v k 54 216) (eqAt k 9 216)

private theorem l1049 (k : Nat) : ((v k 54 218) = 0) → ((v k 54 217) = 0) → False := m2x00 (v k 54 217) (v k 27 109) (eqAt k 9 217)

private theorem l1066 (k : Nat) : ((v k 54 219) = 1) → ((v k 18 73) = 1) → False := m3x11 (v k 54 218) (v k 18 73) (eqAt k 9 218)

private theorem l1070 (k : Nat) : ((v k 54 219) = 2) → ((v k 54 218) ≠ 0) → ((v k 18 73) ≠ 0) → False := m3y20 (v k 54 218) (v k 18 73) (eqAt k 9 218)

private theorem l1074 (k : Nat) : ((v k 54 219) = 3) → ((v k 54 218) ≠ 0) → ((v k 18 73) ≠ 0) → False := m3y30 (v k 54 218) (v k 18 73) (eqAt k 9 218)

private theorem l1078 (k : Nat) : ((v k 72 286) = 0) → ((v k 36 143) = 0) → False := m2x01 (v k 72 285) (v k 36 143) (eqAt k 12 285)

private theorem l1093 (k : Nat) : ((v k 72 287) = 1) → ((v k 72 286) ≠ 0) → False := money10 (v k 72 286) (eqAt k 12 286)

private theorem l1095 (k : Nat) : ((v k 72 287) = 2) → ((v k 72 286) ≠ 0) → False := money20 (v k 72 286) (eqAt k 12 286)

private theorem l1098 (k : Nat) : ((v k 72 287) = 3) → ((v k 72 286) ≠ 0) → False := money30 (v k 72 286) (eqAt k 12 286)

private theorem l1100 (k : Nat) : ((v k 72 287) = 3) → ((v k 72 286) ≠ 2) → False := money32 (v k 72 286) (eqAt k 12 286)

private theorem l1101 (k : Nat) : ((v k 72 288) = 0) → ((v k 72 287) = 0) → False := m23x00 (v k 72 287) (v k 36 144) (v k 24 96) (eqAt k 12 287)

private theorem l1102 (k : Nat) : ((v k 72 288) = 0) → ((v k 36 144) = 0) → False := m23x01 (v k 72 287) (v k 36 144) (v k 24 96) (eqAt k 12 287)

private theorem l1103 (k : Nat) : ((v k 72 288) = 0) → ((v k 24 96) = 0) → False := m23x02 (v k 72 287) (v k 36 144) (v k 24 96) (eqAt k 12 287)

private theorem l1119 (k : Nat) : ((v k 72 289) = 0) → ((v k 72 288) = 0) → False := monex00 (v k 72 288) (eqAt k 12 288)

private theorem l1121 (k : Nat) : ((v k 72 289) = 1) → ((v k 72 288) ≠ 0) → False := money10 (v k 72 288) (eqAt k 12 288)

private theorem l1123 (k : Nat) : ((v k 72 289) = 2) → ((v k 72 288) ≠ 0) → False := money20 (v k 72 288) (eqAt k 12 288)

private theorem l1124 (k : Nat) : ((v k 72 289) = 2) → ((v k 72 288) ≠ 1) → False := money21 (v k 72 288) (eqAt k 12 288)

private theorem l1126 (k : Nat) : ((v k 72 289) = 3) → ((v k 72 288) ≠ 0) → False := money30 (v k 72 288) (eqAt k 12 288)

private theorem l1127 (k : Nat) : ((v k 72 289) = 3) → ((v k 72 288) ≠ 1) → False := money31 (v k 72 288) (eqAt k 12 288)

private theorem l1129 (k : Nat) : ((v k 72 290) = 0) → ((v k 72 289) = 0) → False := m2x00 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l1130 (k : Nat) : ((v k 72 290) = 0) → ((v k 36 145) = 0) → False := m2x01 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l1131 (k : Nat) : ((v k 72 290) = 1) → ((v k 72 289) = 1) → False := m2x10 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l1132 (k : Nat) : ((v k 72 290) = 1) → ((v k 36 145) = 1) → False := m2x11 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l1137 (k : Nat) : ((v k 72 290) = 2) → ((v k 72 289) ≠ 1) → ((v k 36 145) ≠ 1) → False := m2y21 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l1142 (k : Nat) : ((v k 72 290) = 3) → ((v k 72 289) ≠ 2) → ((v k 36 145) ≠ 2) → False := m2y32 (v k 72 289) (v k 36 145) (eqAt k 12 289)

private theorem l1144 (k : Nat) : ((v k 72 291) = 0) → ((v k 24 97) = 0) → False := m3x01 (v k 72 290) (v k 24 97) (eqAt k 12 290)

private theorem l1148 (k : Nat) : ((v k 72 291) = 2) → ((v k 72 290) = 2) → False := m3x20 (v k 72 290) (v k 24 97) (eqAt k 12 290)

private theorem l1155 (k : Nat) : ((v k 72 291) = 3) → ((v k 72 290) ≠ 1) → ((v k 24 97) ≠ 1) → False := m3y31 (v k 72 290) (v k 24 97) (eqAt k 12 290)

private theorem l1158 (k : Nat) : ((v k 72 292) = 0) → ((v k 36 146) = 0) → False := m2x01 (v k 72 291) (v k 36 146) (eqAt k 12 291)

private theorem l1159 (k : Nat) : ((v k 72 292) = 1) → ((v k 72 291) = 1) → False := m2x10 (v k 72 291) (v k 36 146) (eqAt k 12 291)

private theorem l1161 (k : Nat) : ((v k 72 292) = 1) → ((v k 72 291) ≠ 0) → ((v k 36 146) ≠ 0) → False := m2y10 (v k 72 291) (v k 36 146) (eqAt k 12 291)

private theorem l1164 (k : Nat) : ((v k 72 292) = 2) → ((v k 72 291) ≠ 0) → ((v k 36 146) ≠ 0) → False := m2y20 (v k 72 291) (v k 36 146) (eqAt k 12 291)

private theorem l1168 (k : Nat) : ((v k 72 292) = 3) → ((v k 72 291) ≠ 0) → ((v k 36 146) ≠ 0) → False := m2y30 (v k 72 291) (v k 36 146) (eqAt k 12 291)

private theorem l1171 (k : Nat) : ((v k 72 293) = 0) → ((v k 72 292) = 0) → False := monex00 (v k 72 292) (eqAt k 12 292)

private theorem l1175 (k : Nat) : ((v k 72 293) = 2) → ((v k 72 292) ≠ 0) → False := money20 (v k 72 292) (eqAt k 12 292)

private theorem l1176 (k : Nat) : ((v k 72 293) = 2) → ((v k 72 292) ≠ 1) → False := money21 (v k 72 292) (eqAt k 12 292)

private theorem l1179 (k : Nat) : ((v k 72 293) = 3) → ((v k 72 292) ≠ 1) → False := money31 (v k 72 292) (eqAt k 12 292)

private theorem l1186 (k : Nat) : ((v k 72 294) = 1) → ((v k 24 98) = 1) → False := m23x12 (v k 72 293) (v k 36 147) (v k 24 98) (eqAt k 12 293)

private theorem l1191 (k : Nat) : ((v k 72 294) = 2) → ((v k 72 293) ≠ 0) → ((v k 36 147) ≠ 0) → ((v k 24 98) ≠ 0) → False := m23y20 (v k 72 293) (v k 36 147) (v k 24 98) (eqAt k 12 293)

private theorem l1196 (k : Nat) : ((v k 72 294) = 3) → ((v k 72 293) ≠ 0) → ((v k 36 147) ≠ 0) → ((v k 24 98) ≠ 0) → False := m23y30 (v k 72 293) (v k 36 147) (v k 24 98) (eqAt k 12 293)

private theorem l1198 (k : Nat) : ((v k 72 294) = 3) → ((v k 72 293) ≠ 2) → ((v k 36 147) ≠ 2) → ((v k 24 98) ≠ 2) → False := m23y32 (v k 72 293) (v k 36 147) (v k 24 98) (eqAt k 12 293)

private theorem l1200 (k : Nat) : ((v k 108 432) = 0) → ((v k 54 216) = 0) → False := m23x01 (v k 108 431) (v k 54 216) (v k 36 144) (eqAt k 18 431)

private theorem l1201 (k : Nat) : ((v k 108 432) = 0) → ((v k 36 144) = 0) → False := m23x02 (v k 108 431) (v k 54 216) (v k 36 144) (eqAt k 18 431)

private theorem l1219 (k : Nat) : ((v k 108 433) = 1) → ((v k 108 432) ≠ 0) → False := money10 (v k 108 432) (eqAt k 18 432)

private theorem l1221 (k : Nat) : ((v k 108 433) = 2) → ((v k 108 432) ≠ 0) → False := money20 (v k 108 432) (eqAt k 18 432)

private theorem l1224 (k : Nat) : ((v k 108 433) = 3) → ((v k 108 432) ≠ 0) → False := money30 (v k 108 432) (eqAt k 18 432)

private theorem l1226 (k : Nat) : ((v k 108 433) = 3) → ((v k 108 432) ≠ 2) → False := money32 (v k 108 432) (eqAt k 18 432)

private theorem l1227 (k : Nat) : ((v k 108 434) = 0) → ((v k 108 433) = 0) → False := m2x00 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l1228 (k : Nat) : ((v k 108 434) = 0) → ((v k 54 217) = 0) → False := m2x01 (v k 108 433) (v k 54 217) (eqAt k 18 433)

private theorem l1242 (k : Nat) : ((v k 108 435) = 0) → ((v k 36 145) = 0) → False := m3x01 (v k 108 434) (v k 36 145) (eqAt k 18 434)

private theorem l1244 (k : Nat) : ((v k 108 435) = 1) → ((v k 36 145) = 1) → False := m3x11 (v k 108 434) (v k 36 145) (eqAt k 18 434)

private theorem l1245 (k : Nat) : ((v k 108 435) = 1) → ((v k 108 434) ≠ 0) → ((v k 36 145) ≠ 0) → False := m3y10 (v k 108 434) (v k 36 145) (eqAt k 18 434)

private theorem l1248 (k : Nat) : ((v k 108 435) = 2) → ((v k 108 434) ≠ 0) → ((v k 36 145) ≠ 0) → False := m3y20 (v k 108 434) (v k 36 145) (eqAt k 18 434)

private theorem l1252 (k : Nat) : ((v k 108 435) = 3) → ((v k 108 434) ≠ 0) → ((v k 36 145) ≠ 0) → False := m3y30 (v k 108 434) (v k 36 145) (eqAt k 18 434)

private theorem l1255 (k : Nat) : ((v k 108 436) = 0) → ((v k 108 435) = 0) → False := m2x00 (v k 108 435) (v k 54 218) (eqAt k 18 435)

private theorem l1271 (k : Nat) : ((v k 108 437) = 1) → ((v k 108 436) ≠ 0) → False := money10 (v k 108 436) (eqAt k 18 436)

private theorem l1273 (k : Nat) : ((v k 108 437) = 2) → ((v k 108 436) ≠ 0) → False := money20 (v k 108 436) (eqAt k 18 436)

private theorem l1274 (k : Nat) : ((v k 108 437) = 2) → ((v k 108 436) ≠ 1) → False := money21 (v k 108 436) (eqAt k 18 436)

private theorem l1276 (k : Nat) : ((v k 108 437) = 3) → ((v k 108 436) ≠ 0) → False := money30 (v k 108 436) (eqAt k 18 436)

private theorem l1279 (k : Nat) : ((v k 108 438) = 0) → ((v k 108 437) = 0) → False := m23x00 (v k 108 437) (v k 54 219) (v k 36 146) (eqAt k 18 437)

private theorem l1280 (k : Nat) : ((v k 108 438) = 0) → ((v k 54 219) = 0) → False := m23x01 (v k 108 437) (v k 54 219) (v k 36 146) (eqAt k 18 437)

private theorem l1299 (k : Nat) : ((v k 108 439) = 1) → ((v k 108 438) ≠ 0) → False := money10 (v k 108 438) (eqAt k 18 438)

private theorem l1301 (k : Nat) : ((v k 108 439) = 2) → ((v k 108 438) ≠ 0) → False := money20 (v k 108 438) (eqAt k 18 438)

private theorem l1304 (k : Nat) : ((v k 108 439) = 3) → ((v k 108 438) ≠ 0) → False := money30 (v k 108 438) (eqAt k 18 438)

private theorem l1306 (k : Nat) : ((v k 108 439) = 3) → ((v k 108 438) ≠ 2) → False := money32 (v k 108 438) (eqAt k 18 438)

private theorem l1307 (k : Nat) : ((v k 108 440) = 0) → ((v k 108 439) = 0) → False := m2x00 (v k 108 439) (v k 54 220) (eqAt k 18 439)

private theorem l1321 (k : Nat) : ((v k 108 441) = 0) → ((v k 108 440) = 0) → False := m3x00 (v k 108 440) (v k 36 147) (eqAt k 18 440)

private theorem l1324 (k : Nat) : ((v k 108 441) = 1) → ((v k 36 147) = 1) → False := m3x11 (v k 108 440) (v k 36 147) (eqAt k 18 440)

private theorem l1327 (k : Nat) : ((v k 108 441) = 2) → ((v k 36 147) = 2) → False := m3x21 (v k 108 440) (v k 36 147) (eqAt k 18 440)

private theorem l1328 (k : Nat) : ((v k 108 441) = 2) → ((v k 108 440) ≠ 0) → ((v k 36 147) ≠ 0) → False := m3y20 (v k 108 440) (v k 36 147) (eqAt k 18 440)

private theorem l1332 (k : Nat) : ((v k 108 441) = 3) → ((v k 108 440) ≠ 0) → ((v k 36 147) ≠ 0) → False := m3y30 (v k 108 440) (v k 36 147) (eqAt k 18 440)

private theorem l1333 (k : Nat) : ((v k 108 441) = 3) → ((v k 108 440) ≠ 1) → ((v k 36 147) ≠ 1) → False := m3y31 (v k 108 440) (v k 36 147) (eqAt k 18 440)

private theorem l1336 (k : Nat) : ((v k 144 584) = 0) → ((v k 72 292) = 0) → False := m2x01 (v k 144 583) (v k 72 292) (eqAt k 24 583)

private theorem l1353 (k : Nat) : ((v k 144 585) = 1) → ((v k 144 584) ≠ 0) → ((v k 48 195) ≠ 0) → False := m3y10 (v k 144 584) (v k 48 195) (eqAt k 24 584)

private theorem l1355 (k : Nat) : ((v k 144 585) = 2) → ((v k 48 195) = 2) → False := m3x21 (v k 144 584) (v k 48 195) (eqAt k 24 584)

private theorem l1356 (k : Nat) : ((v k 144 585) = 2) → ((v k 144 584) ≠ 0) → ((v k 48 195) ≠ 0) → False := m3y20 (v k 144 584) (v k 48 195) (eqAt k 24 584)

private theorem l1360 (k : Nat) : ((v k 144 585) = 3) → ((v k 144 584) ≠ 0) → ((v k 48 195) ≠ 0) → False := m3y30 (v k 144 584) (v k 48 195) (eqAt k 24 584)

private theorem l1363 (k : Nat) : ((v k 144 586) = 0) → ((v k 144 585) = 0) → False := m2x00 (v k 144 585) (v k 72 293) (eqAt k 24 585)

private theorem l1379 (k : Nat) : ((v k 144 587) = 1) → ((v k 144 586) ≠ 0) → False := money10 (v k 144 586) (eqAt k 24 586)

private theorem l1388 (k : Nat) : ((v k 144 588) = 0) → ((v k 72 294) = 0) → False := m23x01 (v k 144 587) (v k 72 294) (v k 48 196) (eqAt k 24 587)

private theorem l1396 (k : Nat) : ((v k 144 588) = 2) → ((v k 48 196) = 2) → False := m23x22 (v k 144 587) (v k 72 294) (v k 48 196) (eqAt k 24 587)

private theorem l1398 (k : Nat) : ((v k 144 588) = 2) → ((v k 144 587) ≠ 1) → ((v k 72 294) ≠ 1) → ((v k 48 196) ≠ 1) → False := m23y21 (v k 144 587) (v k 72 294) (v k 48 196) (eqAt k 24 587)

private theorem l1407 (k : Nat) : ((v k 162 661) = 1) → ((v k 162 660) ≠ 0) → False := money10 (v k 162 660) (eqAt k 27 660)

private theorem l1409 (k : Nat) : ((v k 162 661) = 2) → ((v k 162 660) ≠ 0) → False := money20 (v k 162 660) (eqAt k 27 660)

private theorem l1410 (k : Nat) : ((v k 162 661) = 2) → ((v k 162 660) ≠ 1) → False := money21 (v k 162 660) (eqAt k 27 660)

private theorem l1412 (k : Nat) : ((v k 162 661) = 3) → ((v k 162 660) ≠ 0) → False := money30 (v k 162 660) (eqAt k 27 660)

private theorem l1416 (k : Nat) : ((v k 216 867) = 0) → ((v k 72 289) = 0) → False := m3x01 (v k 216 866) (v k 72 289) (eqAt k 36 866)

private theorem l1433 (k : Nat) : ((v k 216 868) = 1) → ((v k 216 867) ≠ 0) → ((v k 108 434) ≠ 0) → False := m2y10 (v k 216 867) (v k 108 434) (eqAt k 36 867)

private theorem l1436 (k : Nat) : ((v k 216 868) = 2) → ((v k 216 867) ≠ 0) → ((v k 108 434) ≠ 0) → False := m2y20 (v k 216 867) (v k 108 434) (eqAt k 36 867)

private theorem l1440 (k : Nat) : ((v k 216 868) = 3) → ((v k 216 867) ≠ 0) → ((v k 108 434) ≠ 0) → False := m2y30 (v k 216 867) (v k 108 434) (eqAt k 36 867)

private theorem l1443 (k : Nat) : ((v k 216 869) = 0) → ((v k 216 868) = 0) → False := monex00 (v k 216 868) (eqAt k 36 868)

private theorem l1448 (k : Nat) : ((v k 216 869) = 2) → ((v k 216 868) ≠ 1) → False := money21 (v k 216 868) (eqAt k 36 868)

private theorem l1450 (k : Nat) : ((v k 216 869) = 3) → ((v k 216 868) ≠ 0) → False := money30 (v k 216 868) (eqAt k 36 868)

private theorem l1452 (k : Nat) : ((v k 216 869) = 3) → ((v k 216 868) ≠ 2) → False := money32 (v k 216 868) (eqAt k 36 868)

private theorem l1456 (k : Nat) : ((v k 216 870) = 1) → ((v k 216 869) = 1) → False := m23x10 (v k 216 869) (v k 108 435) (v k 72 290) (eqAt k 36 869)

private theorem l1458 (k : Nat) : ((v k 216 870) = 1) → ((v k 72 290) = 1) → False := m23x12 (v k 216 869) (v k 108 435) (v k 72 290) (eqAt k 36 869)

private theorem l1463 (k : Nat) : ((v k 216 870) = 2) → ((v k 216 869) ≠ 0) → ((v k 108 435) ≠ 0) → ((v k 72 290) ≠ 0) → False := m23y20 (v k 216 869) (v k 108 435) (v k 72 290) (eqAt k 36 869)

private theorem l1468 (k : Nat) : ((v k 216 870) = 3) → ((v k 216 869) ≠ 0) → ((v k 108 435) ≠ 0) → ((v k 72 290) ≠ 0) → False := m23y30 (v k 216 869) (v k 108 435) (v k 72 290) (eqAt k 36 869)

private theorem l1471 (k : Nat) : ((v k 216 871) = 0) → ((v k 216 870) = 0) → False := monex00 (v k 216 870) (eqAt k 36 870)

private theorem l1476 (k : Nat) : ((v k 216 871) = 2) → ((v k 216 870) ≠ 1) → False := money21 (v k 216 870) (eqAt k 36 870)

private theorem l1479 (k : Nat) : ((v k 216 871) = 3) → ((v k 216 870) ≠ 1) → False := money31 (v k 216 870) (eqAt k 36 870)

private theorem l1482 (k : Nat) : ((v k 216 878) = 0) → ((v k 108 439) = 0) → False := m2x01 (v k 216 877) (v k 108 439) (eqAt k 36 877)

private theorem l1498 (k : Nat) : ((v k 216 879) = 1) → ((v k 72 293) = 1) → False := m3x11 (v k 216 878) (v k 72 293) (eqAt k 36 878)

private theorem l1499 (k : Nat) : ((v k 216 879) = 1) → ((v k 216 878) ≠ 0) → ((v k 72 293) ≠ 0) → False := m3y10 (v k 216 878) (v k 72 293) (eqAt k 36 878)

private theorem l1502 (k : Nat) : ((v k 216 879) = 2) → ((v k 216 878) ≠ 0) → ((v k 72 293) ≠ 0) → False := m3y20 (v k 216 878) (v k 72 293) (eqAt k 36 878)

private theorem l1506 (k : Nat) : ((v k 216 879) = 3) → ((v k 216 878) ≠ 0) → ((v k 72 293) ≠ 0) → False := m3y30 (v k 216 878) (v k 72 293) (eqAt k 36 878)

private theorem l1507 (k : Nat) : ((v k 216 879) = 3) → ((v k 216 878) ≠ 1) → ((v k 72 293) ≠ 1) → False := m3y31 (v k 216 878) (v k 72 293) (eqAt k 36 878)

private theorem l1508 (k : Nat) : ((v k 216 879) = 3) → ((v k 216 878) ≠ 2) → ((v k 72 293) ≠ 2) → False := m3y32 (v k 216 878) (v k 72 293) (eqAt k 36 878)

private theorem l1509 (k : Nat) : ((v k 216 880) = 0) → ((v k 216 879) = 0) → False := m2x00 (v k 216 879) (v k 108 440) (eqAt k 36 879)

private theorem l1525 (k : Nat) : ((v k 216 881) = 1) → ((v k 216 880) ≠ 0) → False := money10 (v k 216 880) (eqAt k 36 880)

private theorem l1527 (k : Nat) : ((v k 216 881) = 2) → ((v k 216 880) ≠ 0) → False := money20 (v k 216 880) (eqAt k 36 880)

private theorem l1528 (k : Nat) : ((v k 216 881) = 2) → ((v k 216 880) ≠ 1) → False := money21 (v k 216 880) (eqAt k 36 880)

private theorem l1530 (k : Nat) : ((v k 216 881) = 3) → ((v k 216 880) ≠ 0) → False := money30 (v k 216 880) (eqAt k 36 880)

private theorem l1532 (k : Nat) : ((v k 216 881) = 3) → ((v k 216 880) ≠ 2) → False := money32 (v k 216 880) (eqAt k 36 880)

private theorem l1534 (k : Nat) : ((v k 216 882) = 0) → ((v k 108 441) = 0) → False := m23x01 (v k 216 881) (v k 108 441) (v k 72 294) (eqAt k 36 881)

private theorem l1535 (k : Nat) : ((v k 216 882) = 0) → ((v k 72 294) = 0) → False := m23x02 (v k 216 881) (v k 108 441) (v k 72 294) (eqAt k 36 881)

private theorem l1536 (k : Nat) : ((v k 216 882) = 1) → ((v k 216 881) = 1) → False := m23x10 (v k 216 881) (v k 108 441) (v k 72 294) (eqAt k 36 881)

private theorem l1537 (k : Nat) : ((v k 216 882) = 1) → ((v k 108 441) = 1) → False := m23x11 (v k 216 881) (v k 108 441) (v k 72 294) (eqAt k 36 881)

private theorem l1544 (k : Nat) : ((v k 216 882) = 2) → ((v k 216 881) ≠ 1) → ((v k 108 441) ≠ 1) → ((v k 72 294) ≠ 1) → False := m23y21 (v k 216 881) (v k 108 441) (v k 72 294) (eqAt k 36 881)

private theorem l1550 (k : Nat) : ((v k 216 882) = 3) → ((v k 216 881) ≠ 2) → ((v k 108 441) ≠ 2) → ((v k 72 294) ≠ 2) → False := m23y32 (v k 216 881) (v k 108 441) (v k 72 294) (eqAt k 36 881)

private theorem l1552 (k : Nat) : ((v k 324 1320) = 0) → ((v k 162 660) = 0) → False := m23x01 (v k 324 1319) (v k 162 660) (v k 108 440) (eqAt k 54 1319)

private theorem l1571 (k : Nat) : ((v k 324 1321) = 1) → ((v k 324 1320) ≠ 0) → False := money10 (v k 324 1320) (eqAt k 54 1320)

private theorem l1573 (k : Nat) : ((v k 324 1321) = 2) → ((v k 324 1320) ≠ 0) → False := money20 (v k 324 1320) (eqAt k 54 1320)

private theorem l1574 (k : Nat) : ((v k 324 1321) = 2) → ((v k 324 1320) ≠ 1) → False := money21 (v k 324 1320) (eqAt k 54 1320)

private theorem l1576 (k : Nat) : ((v k 324 1321) = 3) → ((v k 324 1320) ≠ 0) → False := money30 (v k 324 1320) (eqAt k 54 1320)

private theorem l1579 (k : Nat) : ((v k 324 1322) = 0) → ((v k 324 1321) = 0) → False := m2x00 (v k 324 1321) (v k 162 661) (eqAt k 54 1321)

private theorem l1580 (k : Nat) : ((v k 324 1322) = 0) → ((v k 162 661) = 0) → False := m2x01 (v k 324 1321) (v k 162 661) (eqAt k 54 1321)

private theorem l1594 (k : Nat) : ((v k 324 1323) = 0) → ((v k 108 441) = 0) → False := m3x01 (v k 324 1322) (v k 108 441) (eqAt k 54 1322)

private theorem l1608 (k : Nat) : ((v k 432 1740) = 0) → ((v k 216 870) = 0) → False := m23x01 (v k 432 1739) (v k 216 870) (v k 144 580) (eqAt k 72 1739)

private theorem l1627 (k : Nat) : ((v k 432 1741) = 1) → ((v k 432 1740) ≠ 0) → False := money10 (v k 432 1740) (eqAt k 72 1740)

private theorem l1629 (k : Nat) : ((v k 432 1741) = 2) → ((v k 432 1740) ≠ 0) → False := money20 (v k 432 1740) (eqAt k 72 1740)

private theorem l1630 (k : Nat) : ((v k 432 1741) = 2) → ((v k 432 1740) ≠ 1) → False := money21 (v k 432 1740) (eqAt k 72 1740)

private theorem l1632 (k : Nat) : ((v k 432 1741) = 3) → ((v k 432 1740) ≠ 0) → False := money30 (v k 432 1740) (eqAt k 72 1740)

private theorem l1634 (k : Nat) : ((v k 432 1741) = 3) → ((v k 432 1740) ≠ 2) → False := money32 (v k 432 1740) (eqAt k 72 1740)

private theorem l1635 (k : Nat) : ((v k 432 1742) = 0) → ((v k 432 1741) = 0) → False := m2x00 (v k 432 1741) (v k 216 871) (eqAt k 72 1741)

private theorem l1638 (k : Nat) : ((v k 432 1742) = 1) → ((v k 216 871) = 1) → False := m2x11 (v k 432 1741) (v k 216 871) (eqAt k 72 1741)

private theorem l1648 (k : Nat) : ((v k 432 1742) = 3) → ((v k 432 1741) ≠ 2) → ((v k 216 871) ≠ 2) → False := m2y32 (v k 432 1741) (v k 216 871) (eqAt k 72 1741)

private theorem l1650 (k : Nat) : ((v k 432 1762) = 0) → ((v k 216 881) = 0) → False := m2x01 (v k 432 1761) (v k 216 881) (eqAt k 72 1761)

private theorem l1665 (k : Nat) : ((v k 432 1763) = 1) → ((v k 432 1762) ≠ 0) → False := money10 (v k 432 1762) (eqAt k 72 1762)

private theorem l1667 (k : Nat) : ((v k 432 1763) = 2) → ((v k 432 1762) ≠ 0) → False := money20 (v k 432 1762) (eqAt k 72 1762)

private theorem l1668 (k : Nat) : ((v k 432 1763) = 2) → ((v k 432 1762) ≠ 1) → False := money21 (v k 432 1762) (eqAt k 72 1762)

private theorem l1670 (k : Nat) : ((v k 432 1763) = 3) → ((v k 432 1762) ≠ 0) → False := money30 (v k 432 1762) (eqAt k 72 1762)

private theorem l1671 (k : Nat) : ((v k 432 1763) = 3) → ((v k 432 1762) ≠ 1) → False := money31 (v k 432 1762) (eqAt k 72 1762)

private theorem l1673 (k : Nat) : ((v k 432 1764) = 0) → ((v k 432 1763) = 0) → False := m23x00 (v k 432 1763) (v k 216 882) (v k 144 588) (eqAt k 72 1763)

private theorem l1677 (k : Nat) : ((v k 432 1764) = 1) → ((v k 216 882) = 1) → False := m23x11 (v k 432 1763) (v k 216 882) (v k 144 588) (eqAt k 72 1763)

private theorem l1688 (k : Nat) : ((v k 432 1764) = 3) → ((v k 432 1763) ≠ 0) → ((v k 216 882) ≠ 0) → ((v k 144 588) ≠ 0) → False := m23y30 (v k 432 1763) (v k 216 882) (v k 144 588) (eqAt k 72 1763)

private theorem l1690 (k : Nat) : ((v k 432 1764) = 3) → ((v k 432 1763) ≠ 2) → ((v k 216 882) ≠ 2) → ((v k 144 588) ≠ 2) → False := m23y32 (v k 432 1763) (v k 216 882) (v k 144 588) (eqAt k 72 1763)

private theorem l1693 (k : Nat) : ((v k 648 2610) = 0) → ((v k 216 870) = 0) → False := m23x02 (v k 648 2609) (v k 324 1305) (v k 216 870) (eqAt k 108 2609)

private theorem l1711 (k : Nat) : ((v k 648 2611) = 1) → ((v k 648 2610) ≠ 0) → False := money10 (v k 648 2610) (eqAt k 108 2610)

private theorem l1713 (k : Nat) : ((v k 648 2611) = 2) → ((v k 648 2610) ≠ 0) → False := money20 (v k 648 2610) (eqAt k 108 2610)

private theorem l1716 (k : Nat) : ((v k 648 2611) = 3) → ((v k 648 2610) ≠ 0) → False := money30 (v k 648 2610) (eqAt k 108 2610)

private theorem l1718 (k : Nat) : ((v k 648 2611) = 3) → ((v k 648 2610) ≠ 2) → False := money32 (v k 648 2610) (eqAt k 108 2610)

private theorem l1719 (k : Nat) : ((v k 648 2612) = 0) → ((v k 648 2611) = 0) → False := m2x00 (v k 648 2611) (v k 324 1306) (eqAt k 108 2611)

private theorem l1736 (k : Nat) : ((v k 648 2613) = 1) → ((v k 216 871) = 1) → False := m3x11 (v k 648 2612) (v k 216 871) (eqAt k 108 2612)

private theorem l1740 (k : Nat) : ((v k 648 2613) = 2) → ((v k 648 2612) ≠ 0) → ((v k 216 871) ≠ 0) → False := m3y20 (v k 648 2612) (v k 216 871) (eqAt k 108 2612)

private theorem l1744 (k : Nat) : ((v k 648 2613) = 3) → ((v k 648 2612) ≠ 0) → ((v k 216 871) ≠ 0) → False := m3y30 (v k 648 2612) (v k 216 871) (eqAt k 108 2612)

private theorem l1748 (k : Nat) : ((v k 648 2643) = 0) → ((v k 216 881) = 0) → False := m3x01 (v k 648 2642) (v k 216 881) (eqAt k 108 2642)

private theorem l1765 (k : Nat) : ((v k 648 2644) = 1) → ((v k 648 2643) ≠ 0) → ((v k 324 1322) ≠ 0) → False := m2y10 (v k 648 2643) (v k 324 1322) (eqAt k 108 2643)

private theorem l1768 (k : Nat) : ((v k 648 2644) = 2) → ((v k 648 2643) ≠ 0) → ((v k 324 1322) ≠ 0) → False := m2y20 (v k 648 2643) (v k 324 1322) (eqAt k 108 2643)

private theorem l1772 (k : Nat) : ((v k 648 2644) = 3) → ((v k 648 2643) ≠ 0) → ((v k 324 1322) ≠ 0) → False := m2y30 (v k 648 2643) (v k 324 1322) (eqAt k 108 2643)

private theorem l1775 (k : Nat) : ((v k 648 2645) = 0) → ((v k 648 2644) = 0) → False := monex00 (v k 648 2644) (eqAt k 108 2644)

private theorem l1790 (k : Nat) : ((v k 648 2646) = 1) → ((v k 216 882) = 1) → False := m23x12 (v k 648 2645) (v k 324 1323) (v k 216 882) (eqAt k 108 2645)

private theorem l1795 (k : Nat) : ((v k 648 2646) = 2) → ((v k 648 2645) ≠ 0) → ((v k 324 1323) ≠ 0) → ((v k 216 882) ≠ 0) → False := m23y20 (v k 648 2645) (v k 324 1323) (v k 216 882) (eqAt k 108 2645)

private theorem l1800 (k : Nat) : ((v k 648 2646) = 3) → ((v k 648 2645) ≠ 0) → ((v k 324 1323) ≠ 0) → ((v k 216 882) ≠ 0) → False := m23y30 (v k 648 2645) (v k 324 1323) (v k 216 882) (eqAt k 108 2645)

private theorem l1804 (k : Nat) : ((v k 1296 5223) = 0) → ((v k 432 1741) = 0) → False := m3x01 (v k 1296 5222) (v k 432 1741) (eqAt k 216 5222)

private theorem l1821 (k : Nat) : ((v k 1296 5224) = 1) → ((v k 1296 5223) ≠ 0) → ((v k 648 2612) ≠ 0) → False := m2y10 (v k 1296 5223) (v k 648 2612) (eqAt k 216 5223)

private theorem l1824 (k : Nat) : ((v k 1296 5224) = 2) → ((v k 1296 5223) ≠ 0) → ((v k 648 2612) ≠ 0) → False := m2y20 (v k 1296 5223) (v k 648 2612) (eqAt k 216 5223)

private theorem l1828 (k : Nat) : ((v k 1296 5224) = 3) → ((v k 1296 5223) ≠ 0) → ((v k 648 2612) ≠ 0) → False := m2y30 (v k 1296 5223) (v k 648 2612) (eqAt k 216 5223)

private theorem l1831 (k : Nat) : ((v k 1296 5225) = 0) → ((v k 1296 5224) = 0) → False := monex00 (v k 1296 5224) (eqAt k 216 5224)

private theorem l1836 (k : Nat) : ((v k 1296 5225) = 2) → ((v k 1296 5224) ≠ 1) → False := money21 (v k 1296 5224) (eqAt k 216 5224)

private theorem l1838 (k : Nat) : ((v k 1296 5225) = 3) → ((v k 1296 5224) ≠ 0) → False := money30 (v k 1296 5224) (eqAt k 216 5224)

private theorem l1840 (k : Nat) : ((v k 1296 5225) = 3) → ((v k 1296 5224) ≠ 2) → False := money32 (v k 1296 5224) (eqAt k 216 5224)

private theorem l1842 (k : Nat) : ((v k 1296 5226) = 0) → ((v k 648 2613) = 0) → False := m23x01 (v k 1296 5225) (v k 648 2613) (v k 432 1742) (eqAt k 216 5225)

private theorem l1844 (k : Nat) : ((v k 1296 5226) = 1) → ((v k 1296 5225) = 1) → False := m23x10 (v k 1296 5225) (v k 648 2613) (v k 432 1742) (eqAt k 216 5225)

private theorem l1850 (k : Nat) : ((v k 1296 5226) = 2) → ((v k 432 1742) = 2) → False := m23x22 (v k 1296 5225) (v k 648 2613) (v k 432 1742) (eqAt k 216 5225)

private theorem l1860 (k : Nat) : ((v k 1296 5289) = 0) → ((v k 432 1763) = 0) → False := m3x01 (v k 1296 5288) (v k 432 1763) (eqAt k 216 5288)

private theorem l1877 (k : Nat) : ((v k 1296 5290) = 1) → ((v k 1296 5289) ≠ 0) → ((v k 648 2645) ≠ 0) → False := m2y10 (v k 1296 5289) (v k 648 2645) (eqAt k 216 5289)

private theorem l1880 (k : Nat) : ((v k 1296 5290) = 2) → ((v k 1296 5289) ≠ 0) → ((v k 648 2645) ≠ 0) → False := m2y20 (v k 1296 5289) (v k 648 2645) (eqAt k 216 5289)

private theorem l1884 (k : Nat) : ((v k 1296 5290) = 3) → ((v k 1296 5289) ≠ 0) → ((v k 648 2645) ≠ 0) → False := m2y30 (v k 1296 5289) (v k 648 2645) (eqAt k 216 5289)

private theorem l1887 (k : Nat) : ((v k 1296 5291) = 0) → ((v k 1296 5290) = 0) → False := monex00 (v k 1296 5290) (eqAt k 216 5290)

private theorem l1892 (k : Nat) : ((v k 1296 5291) = 2) → ((v k 1296 5290) ≠ 1) → False := money21 (v k 1296 5290) (eqAt k 216 5290)

private theorem l1894 (k : Nat) : ((v k 1296 5291) = 3) → ((v k 1296 5290) ≠ 0) → False := money30 (v k 1296 5290) (eqAt k 216 5290)

private theorem l1896 (k : Nat) : ((v k 1296 5291) = 3) → ((v k 1296 5290) ≠ 2) → False := money32 (v k 1296 5290) (eqAt k 216 5290)

private theorem l1898 (k : Nat) : ((v k 1296 5292) = 0) → ((v k 648 2646) = 0) → False := m23x01 (v k 1296 5291) (v k 648 2646) (v k 432 1764) (eqAt k 216 5291)

private theorem l1900 (k : Nat) : ((v k 1296 5292) = 1) → ((v k 1296 5291) = 1) → False := m23x10 (v k 1296 5291) (v k 648 2646) (v k 432 1764) (eqAt k 216 5291)

private theorem l1906 (k : Nat) : ((v k 1296 5292) = 2) → ((v k 432 1764) = 2) → False := m23x22 (v k 1296 5291) (v k 648 2646) (v k 432 1764) (eqAt k 216 5291)

private theorem l1915 (k : Nat) (h : Excluded k) : ((v k 1296 5226) = 3) → False := h.1

private theorem l1916 (k : Nat) (h : Excluded k) : ((v k 1296 5292) = 3) → False := h.2

private theorem l1917 (k : Nat) : ((v k 1296 5291) = 3) → False := by
    intro a0
    have s1894 : (v k 1296 5290) = 0 := Classical.byContradiction (fun hw => l1894 k a0 hw)
    have s1896 : (v k 1296 5290) = 2 := Classical.byContradiction (fun hw => l1896 k a0 hw)
    exact l766 k s1894 s1896

private theorem l1919 (k : Nat) : ((v k 1296 5225) = 3) → False := by
    intro a0
    have s1838 : (v k 1296 5224) = 0 := Classical.byContradiction (fun hw => l1838 k a0 hw)
    have s1840 : (v k 1296 5224) = 2 := Classical.byContradiction (fun hw => l1840 k a0 hw)
    exact l731 k s1838 s1840

private theorem l1923 (k : Nat) : ((v k 216 881) = 2) → False := by
    intro a0
    have s1527 : (v k 216 880) = 0 := Classical.byContradiction (fun hw => l1527 k a0 hw)
    have s1528 : (v k 216 880) = 1 := Classical.byContradiction (fun hw => l1528 k a0 hw)
    exact l520 k s1527 s1528

private theorem l1925 (k : Nat) : ((v k 432 1762) ≠ 0) → ((v k 432 1763) ≠ 1) → ((v k 432 1763) ≠ 0) → False := by
    intro a0 a1 a2
    have s1667 : (v k 432 1763) ≠ 2 := (fun hw => l1667 k hw a0)
    have s1670 : (v k 432 1763) ≠ 3 := (fun hw => l1670 k hw a0)
    exact l631 k a2 a1 s1667 s1670

private theorem l1926 (k : Nat) : ((v k 432 1763) ≠ 1) → ((v k 432 1763) ≠ 0) → False := by
    intro a0 a1
    have s1925 : (v k 432 1762) = 0 := Classical.byContradiction (fun hw => l1925 k hw a0 a1)
    have s625 : (v k 432 1762) ≠ 1 := (fun hw => l625 k s1925 hw)
    have s1668 : (v k 432 1763) ≠ 2 := (fun hw => l1668 k hw s625)
    have s1671 : (v k 432 1763) ≠ 3 := (fun hw => l1671 k hw s625)
    exact l631 k a1 a0 s1668 s1671

private theorem l1928 (k : Nat) : ((v k 216 881) = 3) → False := by
    intro a0
    have s1530 : (v k 216 880) = 0 := Classical.byContradiction (fun hw => l1530 k a0 hw)
    have s1532 : (v k 216 880) = 2 := Classical.byContradiction (fun hw => l1532 k a0 hw)
    exact l521 k s1530 s1532

private theorem l1929 (k : Nat) : ((v k 648 2611) = 3) → False := by
    intro a0
    have s1716 : (v k 648 2610) = 0 := Classical.byContradiction (fun hw => l1716 k a0 hw)
    have s1718 : (v k 648 2610) = 2 := Classical.byContradiction (fun hw => l1718 k a0 hw)
    exact l654 k s1716 s1718

private theorem l1930 (k : Nat) : ((v k 432 1741) = 2) → False := by
    intro a0
    have s1629 : (v k 432 1740) = 0 := Classical.byContradiction (fun hw => l1629 k a0 hw)
    have s1630 : (v k 432 1740) = 1 := Classical.byContradiction (fun hw => l1630 k a0 hw)
    exact l597 k s1629 s1630

private theorem l1931 (k : Nat) : ((v k 432 1741) = 3) → False := by
    intro a0
    have s1632 : (v k 432 1740) = 0 := Classical.byContradiction (fun hw => l1632 k a0 hw)
    have s1634 : (v k 432 1740) = 2 := Classical.byContradiction (fun hw => l1634 k a0 hw)
    exact l598 k s1632 s1634

private theorem l1932 (k : Nat) : ((v k 324 1321) = 2) → False := by
    intro a0
    have s1573 : (v k 324 1320) = 0 := Classical.byContradiction (fun hw => l1573 k a0 hw)
    have s1574 : (v k 324 1320) = 1 := Classical.byContradiction (fun hw => l1574 k a0 hw)
    exact l562 k s1573 s1574

private theorem l1933 (k : Nat) : ((v k 162 661) = 2) → False := by
    intro a0
    have s1409 : (v k 162 660) = 0 := Classical.byContradiction (fun hw => l1409 k a0 hw)
    have s1410 : (v k 162 660) = 1 := Classical.byContradiction (fun hw => l1410 k a0 hw)
    exact l443 k s1409 s1410

private theorem l1935 (k : Nat) : ((v k 162 660) ≠ 0) → ((v k 162 661) ≠ 0) → False := by
    intro a0 a1
    have s1933 : (v k 162 661) ≠ 2 := (fun hw => l1933 k hw)
    have s1407 : (v k 162 661) ≠ 1 := (fun hw => l1407 k hw a0)
    have s1412 : (v k 162 661) ≠ 3 := (fun hw => l1412 k hw a0)
    exact l449 k a1 s1407 s1933 s1412

private theorem l1936 (k : Nat) : ((v k 324 1322) = 0) → False := by
    intro a0
    have s1932 : (v k 324 1321) ≠ 2 := (fun hw => l1932 k hw)
    have s1579 : (v k 324 1321) ≠ 0 := (fun hw => l1579 k a0 hw)
    have s1580 : (v k 162 661) ≠ 0 := (fun hw => l1580 k a0 hw)
    have s1935 : (v k 162 660) = 0 := Classical.byContradiction (fun hw => l1935 k hw s1580)
    have s1552 : (v k 324 1320) ≠ 0 := (fun hw => l1552 k hw s1935)
    have s1571 : (v k 324 1321) ≠ 1 := (fun hw => l1571 k hw s1552)
    have s1576 : (v k 324 1321) ≠ 3 := (fun hw => l1576 k hw s1552)
    exact l568 k s1579 s1571 s1932 s1576

private theorem l1937 (k : Nat) : ((v k 216 878) = 2) → ((v k 216 879) = 3) → False := by
    intro a0 a1
    have s507 : (v k 216 878) ≠ 0 := (fun hw => l507 k hw a0)
    have s509 : (v k 216 878) ≠ 1 := (fun hw => l509 k hw a0)
    have s1506 : (v k 72 293) = 0 := Classical.byContradiction (fun hw => l1506 k a1 s507 hw)
    have s1507 : (v k 72 293) = 1 := Classical.byContradiction (fun hw => l1507 k a1 s509 hw)
    exact l303 k s1506 s1507

private theorem l1938 (k : Nat) : ((v k 72 293) = 2) → False := by
    intro a0
    have s1175 : (v k 72 292) = 0 := Classical.byContradiction (fun hw => l1175 k a0 hw)
    have s1176 : (v k 72 292) = 1 := Classical.byContradiction (fun hw => l1176 k a0 hw)
    exact l296 k s1175 s1176

private theorem l1939 (k : Nat) : ((v k 216 879) = 3) → False := by
    intro a0
    have s1938 : (v k 72 293) ≠ 2 := (fun hw => l1938 k hw)
    have s1937 : (v k 216 878) ≠ 2 := (fun hw => l1937 k hw a0)
    exact l1508 k a0 s1937 s1938

private theorem l1940 (k : Nat) : ((v k 216 869) = 3) → False := by
    intro a0
    have s1450 : (v k 216 868) = 0 := Classical.byContradiction (fun hw => l1450 k a0 hw)
    have s1452 : (v k 216 868) = 2 := Classical.byContradiction (fun hw => l1452 k a0 hw)
    exact l472 k s1450 s1452

private theorem l1945 (k : Nat) : ((v k 108 437) = 2) → False := by
    intro a0
    have s1273 : (v k 108 436) = 0 := Classical.byContradiction (fun hw => l1273 k a0 hw)
    have s1274 : (v k 108 436) = 1 := Classical.byContradiction (fun hw => l1274 k a0 hw)
    exact l352 k s1273 s1274

private theorem l1947 (k : Nat) : ((v k 36 145) = 2) → False := by
    intro a0
    have s973 : (v k 36 144) = 0 := Classical.byContradiction (fun hw => l973 k a0 hw)
    have s974 : (v k 36 144) = 1 := Classical.byContradiction (fun hw => l974 k a0 hw)
    exact l163 k s973 s974

private theorem l1948 (k : Nat) : ((v k 108 433) = 3) → False := by
    intro a0
    have s1224 : (v k 108 432) = 0 := Classical.byContradiction (fun hw => l1224 k a0 hw)
    have s1226 : (v k 108 432) = 2 := Classical.byContradiction (fun hw => l1226 k a0 hw)
    exact l325 k s1224 s1226

private theorem l1949 (k : Nat) : ((v k 72 288) ≠ 0) → ((v k 72 289) ≠ 0) → False := by
    intro a0 a1
    have s1121 : (v k 72 289) ≠ 1 := (fun hw => l1121 k hw a0)
    have s1123 : (v k 72 289) ≠ 2 := (fun hw => l1123 k hw a0)
    have s1126 : (v k 72 289) ≠ 3 := (fun hw => l1126 k hw a0)
    exact l274 k a1 s1121 s1123 s1126

private theorem l1950 (k : Nat) : ((v k 72 288) = 0) → ((v k 72 292) ≠ 0) → False := by
    intro a0 a1
    have s1947 : (v k 36 145) ≠ 2 := (fun hw => l1947 k hw)
    have s1102 : (v k 36 144) ≠ 0 := (fun hw => l1102 k a0 hw)
    have s1103 : (v k 24 96) ≠ 0 := (fun hw => l1103 k a0 hw)
    have s971 : (v k 36 145) ≠ 1 := (fun hw => l971 k hw s1102)
    have s976 : (v k 36 145) ≠ 3 := (fun hw => l976 k hw s1102)
    have s877 : (v k 24 97) ≠ 1 := (fun hw => l877 k hw s1103)
    have s879 : (v k 24 97) ≠ 2 := (fun hw => l879 k hw s1103)
    have s882 : (v k 24 97) ≠ 3 := (fun hw => l882 k hw s1103)
    have s169 : (v k 36 145) = 0 := Classical.byContradiction (fun hw => l169 k hw s971 s1947 s976)
    have s99 : (v k 24 97) = 0 := Classical.byContradiction (fun hw => l99 k hw s877 s879 s882)
    have s979 : (v k 36 146) ≠ 0 := (fun hw => l979 k hw s169)
    have s1144 : (v k 72 291) ≠ 0 := (fun hw => l1144 k hw s99)
    have s1161 : (v k 72 292) ≠ 1 := (fun hw => l1161 k hw s1144 s979)
    have s1164 : (v k 72 292) ≠ 2 := (fun hw => l1164 k hw s1144 s979)
    have s1168 : (v k 72 292) ≠ 3 := (fun hw => l1168 k hw s1144 s979)
    exact l295 k a1 s1161 s1164 s1168

private theorem l1952 (k : Nat) : ((v k 72 288) ≠ 0) → ((v k 216 870) = 1) → False := by
    intro a0 a1
    have s1947 : (v k 36 145) ≠ 2 := (fun hw => l1947 k hw)
    have s1948 : (v k 108 433) ≠ 3 := (fun hw => l1948 k hw)
    have s1940 : (v k 216 869) ≠ 3 := (fun hw => l1940 k hw)
    have s1458 : (v k 72 290) ≠ 1 := (fun hw => l1458 k a1 hw)
    have s1456 : (v k 216 869) ≠ 1 := (fun hw => l1456 k a1 hw)
    have s1121 : (v k 72 289) ≠ 1 := (fun hw => l1121 k hw a0)
    have s1123 : (v k 72 289) ≠ 2 := (fun hw => l1123 k hw a0)
    have s1949 : (v k 72 289) = 0 := Classical.byContradiction (fun hw => l1949 k a0 hw)
    have s1142 : (v k 72 290) ≠ 3 := (fun hw => l1142 k hw s1123 s1947)
    have s1129 : (v k 72 290) ≠ 0 := (fun hw => l1129 k hw s1949)
    have s1416 : (v k 216 867) ≠ 0 := (fun hw => l1416 k hw s1949)
    have s281 : (v k 72 290) = 2 := Classical.byContradiction (fun hw => l281 k s1129 s1458 hw s1142)
    have s1137 : (v k 36 145) = 1 := Classical.byContradiction (fun hw => l1137 k s281 s1121 hw)
    have s971 : (v k 36 144) = 0 := Classical.byContradiction (fun hw => l971 k s1137 hw)
    have s1201 : (v k 108 432) ≠ 0 := (fun hw => l1201 k hw s971)
    have s1219 : (v k 108 433) ≠ 1 := (fun hw => l1219 k hw s1201)
    have s1221 : (v k 108 433) ≠ 2 := (fun hw => l1221 k hw s1201)
    have s330 : (v k 108 433) = 0 := Classical.byContradiction (fun hw => l330 k hw s1219 s1221 s1948)
    have s1227 : (v k 108 434) ≠ 0 := (fun hw => l1227 k hw s330)
    have s1433 : (v k 216 868) ≠ 1 := (fun hw => l1433 k hw s1416 s1227)
    have s1436 : (v k 216 868) ≠ 2 := (fun hw => l1436 k hw s1416 s1227)
    have s1440 : (v k 216 868) ≠ 3 := (fun hw => l1440 k hw s1416 s1227)
    have s1448 : (v k 216 869) ≠ 2 := (fun hw => l1448 k hw s1433)
    have s470 : (v k 216 868) = 0 := Classical.byContradiction (fun hw => l470 k hw s1433 s1436 s1440)
    have s477 : (v k 216 869) = 0 := Classical.byContradiction (fun hw => l477 k hw s1456 s1448 s1940)
    exact l1443 k s477 s470

private theorem l1953 (k : Nat) : ((v k 108 434) ≠ 0) → ((v k 216 868) ≠ 2) → ((v k 216 867) ≠ 0) → ((v k 216 868) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1433 : (v k 216 868) ≠ 1 := (fun hw => l1433 k hw a2 a0)
    have s1440 : (v k 216 868) ≠ 3 := (fun hw => l1440 k hw a2 a0)
    exact l470 k a3 s1433 a1 s1440

private theorem l1956 (k : Nat) : ((v k 48 196) = 3) → ((v k 48 195) ≠ 1) → ((v k 48 195) ≠ 2) → False := by
    intro a0 a1 a2
    have s1019 : (v k 24 98) = 1 := Classical.byContradiction (fun hw => l1019 k a0 a1 hw)
    have s1020 : (v k 24 98) = 2 := Classical.byContradiction (fun hw => l1020 k a0 a2 hw)
    exact l110 k s1019 s1020

private theorem l1958 (k : Nat) : ((v k 108 439) = 3) → False := by
    intro a0
    have s1304 : (v k 108 438) = 0 := Classical.byContradiction (fun hw => l1304 k a0 hw)
    have s1306 : (v k 108 438) = 2 := Classical.byContradiction (fun hw => l1306 k a0 hw)
    exact l367 k s1304 s1306

private theorem l1960 (k : Nat) : ((v k 54 217) = 2) → False := by
    intro a0
    have s1043 : (v k 54 216) = 0 := Classical.byContradiction (fun hw => l1043 k a0 hw)
    have s1044 : (v k 54 216) = 1 := Classical.byContradiction (fun hw => l1044 k a0 hw)
    exact l212 k s1043 s1044

private theorem l1961 (k : Nat) : ((v k 54 217) = 3) → False := by
    intro a0
    have s1046 : (v k 54 216) = 0 := Classical.byContradiction (fun hw => l1046 k a0 hw)
    have s1048 : (v k 54 216) = 2 := Classical.byContradiction (fun hw => l1048 k a0 hw)
    exact l213 k s1046 s1048

private theorem l1962 (k : Nat) : ((v k 72 287) = 3) → False := by
    intro a0
    have s1098 : (v k 72 286) = 0 := Classical.byContradiction (fun hw => l1098 k a0 hw)
    have s1100 : (v k 72 286) = 2 := Classical.byContradiction (fun hw => l1100 k a0 hw)
    exact l255 k s1098 s1100

private theorem l1963 (k : Nat) : ((v k 18 72) ≠ 1) → ((v k 18 73) ≠ 0) → ((v k 36 146) ≠ 2) → ((v k 36 146) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1947 : (v k 36 145) ≠ 2 := (fun hw => l1947 k hw)
    have s828 : (v k 18 73) ≠ 2 := (fun hw => l828 k hw a0)
    have s831 : (v k 18 73) ≠ 3 := (fun hw => l831 k hw a0)
    have s992 : (v k 36 146) ≠ 3 := (fun hw => l992 k hw s1947 s828)
    have s64 : (v k 18 73) = 1 := Classical.byContradiction (fun hw => l64 k a1 hw s828 s831)
    have s176 : (v k 36 146) = 1 := Classical.byContradiction (fun hw => l176 k a3 hw a2 s992)
    exact l982 k s176 s64

private theorem l1964 (k : Nat) : ((v k 18 73) ≠ 0) → ((v k 36 146) ≠ 2) → ((v k 36 146) ≠ 0) → False := by
    intro a0 a1 a2
    have s1963 : (v k 18 72) = 1 := Classical.byContradiction (fun hw => l1963 k hw a0 a1 a2)
    have s58 : (v k 18 72) ≠ 0 := (fun hw => l58 k hw s1963)
    have s824 : (v k 18 73) ≠ 1 := (fun hw => l824 k hw s1963)
    have s827 : (v k 18 73) ≠ 2 := (fun hw => l827 k hw s58)
    have s830 : (v k 18 73) ≠ 3 := (fun hw => l830 k hw s58)
    exact l64 k a0 s824 s827 s830

private theorem l1966 (k : Nat) : ((v k 12 48) ≠ 1) → ((v k 12 49) ≠ 1) → ((v k 12 49) ≠ 0) → False := by
    intro a0 a1 a2
    have s808 : (v k 12 49) ≠ 2 := (fun hw => l808 k hw a0)
    have s811 : (v k 12 49) ≠ 3 := (fun hw => l811 k hw a0)
    exact l36 k a2 a1 s808 s811

private theorem l1967 (k : Nat) : ((v k 12 49) ≠ 1) → ((v k 12 49) ≠ 0) → False := by
    intro a0 a1
    have s1966 : (v k 12 48) = 1 := Classical.byContradiction (fun hw => l1966 k hw a0 a1)
    have s30 : (v k 12 48) ≠ 0 := (fun hw => l30 k hw s1966)
    have s807 : (v k 12 49) ≠ 2 := (fun hw => l807 k hw s30)
    have s810 : (v k 12 49) ≠ 3 := (fun hw => l810 k hw s30)
    exact l36 k a1 a0 s807 s810

private theorem l1969 (k : Nat) : ((v k 144 585) = 2) → ((v k 48 196) ≠ 2) → ((v k 144 584) ≠ 0) → ((v k 48 196) ≠ 1) → ((v k 24 98) ≠ 2) → False := by
    intro a0 a1 a2 a3 a4
    have s1355 : (v k 48 195) ≠ 2 := (fun hw => l1355 k a0 hw)
    have s1356 : (v k 48 195) = 0 := Classical.byContradiction (fun hw => l1356 k a0 a2 hw)
    have s1020 : (v k 48 196) ≠ 3 := (fun hw => l1020 k hw s1355 a4)
    have s1007 : (v k 48 196) ≠ 0 := (fun hw => l1007 k hw s1356)
    exact l197 k s1007 a3 a1 s1020

private theorem l1970 (k : Nat) : ((v k 48 195) = 0) → ((v k 48 196) ≠ 2) → ((v k 48 196) ≠ 1) → False := by
    intro a0 a1 a2
    have s191 : (v k 48 195) ≠ 1 := (fun hw => l191 k a0 hw)
    have s192 : (v k 48 195) ≠ 2 := (fun hw => l192 k a0 hw)
    have s1007 : (v k 48 196) ≠ 0 := (fun hw => l1007 k hw a0)
    have s1956 : (v k 48 196) ≠ 3 := (fun hw => l1956 k hw s191 s192)
    exact l197 k s1007 a2 a1 s1956

private theorem l1971 (k : Nat) : ((v k 144 588) = 2) → ((v k 144 584) ≠ 0) → ((v k 24 98) = 1) → ((v k 24 98) ≠ 2) → False := by
    intro a0 a1 a2 a3
    have s1186 : (v k 72 294) ≠ 1 := (fun hw => l1186 k hw a2)
    have s1010 : (v k 48 196) ≠ 1 := (fun hw => l1010 k hw a2)
    have s1396 : (v k 48 196) ≠ 2 := (fun hw => l1396 k a0 hw)
    have s1398 : (v k 144 587) = 1 := Classical.byContradiction (fun hw => l1398 k a0 hw s1186 s1010)
    have s1379 : (v k 144 586) = 0 := Classical.byContradiction (fun hw => l1379 k s1398 hw)
    have s1363 : (v k 144 585) ≠ 0 := (fun hw => l1363 k s1379 hw)
    have s1969 : (v k 144 585) ≠ 2 := (fun hw => l1969 k hw s1396 a1 s1010 a3)
    have s1970 : (v k 48 195) ≠ 0 := (fun hw => l1970 k hw s1396 s1010)
    have s1353 : (v k 144 585) ≠ 1 := (fun hw => l1353 k hw a1 s1970)
    have s1360 : (v k 144 585) ≠ 3 := (fun hw => l1360 k hw a1 s1970)
    exact l414 k s1363 s1353 s1969 s1360

private theorem l1972 (k : Nat) (h : Excluded k) : ((v k 108 440) ≠ 0) → ((v k 108 441) ≠ 1) → ((v k 432 1764) ≠ 3) → ((v k 216 882) ≠ 2) → ((v k 432 1764) ≠ 1) → ((v k 216 882) ≠ 0) → ((v k 72 294) ≠ 2) → ((v k 36 147) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have s1928 : (v k 216 881) ≠ 3 := (fun hw => l1928 k hw)
    have s1923 : (v k 216 881) ≠ 2 := (fun hw => l1923 k hw)
    have s1936 : (v k 324 1322) ≠ 0 := (fun hw => l1936 k hw)
    have s1917 : (v k 1296 5291) ≠ 3 := (fun hw => l1917 k hw)
    have s1916 : (v k 1296 5292) ≠ 3 := (fun hw => l1916 k h hw)
    have s1328 : (v k 108 441) ≠ 2 := (fun hw => l1328 k hw a0 a7)
    have s1332 : (v k 108 441) ≠ 3 := (fun hw => l1332 k hw a0 a7)
    have s1550 : (v k 216 882) ≠ 3 := (fun hw => l1550 k hw s1923 s1328 a6)
    have s386 : (v k 108 441) = 0 := Classical.byContradiction (fun hw => l386 k hw a1 s1328 s1332)
    have s533 : (v k 216 882) = 1 := Classical.byContradiction (fun hw => l533 k a5 hw a3 s1550)
    have s1594 : (v k 324 1323) ≠ 0 := (fun hw => l1594 k hw s386)
    have s1536 : (v k 216 881) ≠ 1 := (fun hw => l1536 k s533 hw)
    have s1790 : (v k 648 2646) ≠ 1 := (fun hw => l1790 k hw s533)
    have s526 : (v k 216 881) = 0 := Classical.byContradiction (fun hw => l526 k hw s1536 s1923 s1928)
    have s1650 : (v k 432 1762) ≠ 0 := (fun hw => l1650 k hw s526)
    have s1748 : (v k 648 2643) ≠ 0 := (fun hw => l1748 k hw s526)
    have s1665 : (v k 432 1763) ≠ 1 := (fun hw => l1665 k hw s1650)
    have s1765 : (v k 648 2644) ≠ 1 := (fun hw => l1765 k hw s1748 s1936)
    have s1768 : (v k 648 2644) ≠ 2 := (fun hw => l1768 k hw s1748 s1936)
    have s1772 : (v k 648 2644) ≠ 3 := (fun hw => l1772 k hw s1748 s1936)
    have s1926 : (v k 432 1763) = 0 := Classical.byContradiction (fun hw => l1926 k s1665 hw)
    have s694 : (v k 648 2644) = 0 := Classical.byContradiction (fun hw => l694 k hw s1765 s1768 s1772)
    have s1673 : (v k 432 1764) ≠ 0 := (fun hw => l1673 k hw s1926)
    have s1860 : (v k 1296 5289) ≠ 0 := (fun hw => l1860 k hw s1926)
    have s1775 : (v k 648 2645) ≠ 0 := (fun hw => l1775 k hw s694)
    have s638 : (v k 432 1764) = 2 := Classical.byContradiction (fun hw => l638 k s1673 a4 hw a2)
    have s1877 : (v k 1296 5290) ≠ 1 := (fun hw => l1877 k hw s1860 s1775)
    have s1880 : (v k 1296 5290) ≠ 2 := (fun hw => l1880 k hw s1860 s1775)
    have s1884 : (v k 1296 5290) ≠ 3 := (fun hw => l1884 k hw s1860 s1775)
    have s1800 : (v k 648 2646) ≠ 3 := (fun hw => l1800 k hw s1775 s1594 a5)
    have s1795 : (v k 648 2646) ≠ 2 := (fun hw => l1795 k hw s1775 s1594 a5)
    have s1906 : (v k 1296 5292) ≠ 2 := (fun hw => l1906 k hw s638)
    have s1892 : (v k 1296 5291) ≠ 2 := (fun hw => l1892 k hw s1877)
    have s764 : (v k 1296 5290) = 0 := Classical.byContradiction (fun hw => l764 k hw s1877 s1880 s1884)
    have s708 : (v k 648 2646) = 0 := Classical.byContradiction (fun hw => l708 k hw s1790 s1795 s1800)
    have s1887 : (v k 1296 5291) ≠ 0 := (fun hw => l1887 k hw s764)
    have s1898 : (v k 1296 5292) ≠ 0 := (fun hw => l1898 k hw s708)
    have s771 : (v k 1296 5291) = 1 := Classical.byContradiction (fun hw => l771 k s1887 hw s1892 s1917)
    have s778 : (v k 1296 5292) = 1 := Classical.byContradiction (fun hw => l778 k s1898 hw s1906 s1916)
    exact l1900 k s778 s771

private theorem l1973 (k : Nat) : ((v k 108 438) ≠ 0) → ((v k 108 439) ≠ 0) → False := by
    intro a0 a1
    have s1958 : (v k 108 439) ≠ 3 := (fun hw => l1958 k hw)
    have s1299 : (v k 108 439) ≠ 1 := (fun hw => l1299 k hw a0)
    have s1301 : (v k 108 439) ≠ 2 := (fun hw => l1301 k hw a0)
    exact l372 k a1 s1299 s1301 s1958

private theorem l1974 (k : Nat) : ((v k 18 73) ≠ 0) → ((v k 54 219) ≠ 0) → ((v k 36 146) = 2) → False := by
    intro a0 a1 a2
    have s1960 : (v k 54 217) ≠ 2 := (fun hw => l1960 k hw)
    have s1961 : (v k 54 217) ≠ 3 := (fun hw => l1961 k hw)
    have s986 : (v k 36 145) = 0 := Classical.byContradiction (fun hw => l986 k a2 hw a0)
    have s170 : (v k 36 145) ≠ 1 := (fun hw => l170 k s986 hw)
    have s987 : (v k 18 73) = 1 := Classical.byContradiction (fun hw => l987 k a2 s170 hw)
    have s825 : (v k 18 72) = 0 := Classical.byContradiction (fun hw => l825 k s987 hw)
    have s1066 : (v k 54 219) ≠ 1 := (fun hw => l1066 k hw s987)
    have s1023 : (v k 54 216) ≠ 0 := (fun hw => l1023 k hw s825)
    have s1041 : (v k 54 217) ≠ 1 := (fun hw => l1041 k hw s1023)
    have s218 : (v k 54 217) = 0 := Classical.byContradiction (fun hw => l218 k hw s1041 s1960 s1961)
    have s1049 : (v k 54 218) ≠ 0 := (fun hw => l1049 k hw s218)
    have s1070 : (v k 54 219) ≠ 2 := (fun hw => l1070 k hw s1049 a0)
    have s1074 : (v k 54 219) ≠ 3 := (fun hw => l1074 k hw s1049 a0)
    exact l232 k a1 s1066 s1070 s1074

private theorem l1975 (k : Nat) (h : Excluded k) : ((v k 36 146) = 2) → ((v k 432 1764) ≠ 3) → ((v k 216 882) ≠ 2) → ((v k 432 1764) ≠ 1) → ((v k 216 882) ≠ 0) → ((v k 72 294) ≠ 2) → ((v k 12 49) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s1948 : (v k 108 433) ≠ 3 := (fun hw => l1948 k hw)
    have s1945 : (v k 108 437) ≠ 2 := (fun hw => l1945 k hw)
    have s1967 : (v k 12 49) = 0 := Classical.byContradiction (fun hw => l1967 k a6 hw)
    have s994 : (v k 36 147) ≠ 0 := (fun hw => l994 k hw s1967)
    have s180 : (v k 36 146) ≠ 1 := (fun hw => l180 k hw a0)
    have s998 : (v k 36 147) ≠ 2 := (fun hw => l998 k hw a0)
    have s1005 : (v k 36 147) ≠ 3 := (fun hw => l1005 k hw s180 a6)
    have s183 : (v k 36 147) = 1 := Classical.byContradiction (fun hw => l183 k s994 hw s998 s1005)
    have s1324 : (v k 108 441) ≠ 1 := (fun hw => l1324 k hw s183)
    have s1972 : (v k 108 440) = 0 := Classical.byContradiction (fun hw => l1972 k h hw s1324 a1 a2 a3 a4 a5 s994)
    have s1307 : (v k 108 439) ≠ 0 := (fun hw => l1307 k s1972 hw)
    have s1973 : (v k 108 438) = 0 := Classical.byContradiction (fun hw => l1973 k hw s1307)
    have s1279 : (v k 108 437) ≠ 0 := (fun hw => l1279 k s1973 hw)
    have s1280 : (v k 54 219) ≠ 0 := (fun hw => l1280 k s1973 hw)
    have s1974 : (v k 18 73) = 0 := Classical.byContradiction (fun hw => l1974 k hw s1280 a0)
    have s65 : (v k 18 73) ≠ 1 := (fun hw => l65 k s1974 hw)
    have s987 : (v k 36 145) = 1 := Classical.byContradiction (fun hw => l987 k a0 hw s65)
    have s170 : (v k 36 145) ≠ 0 := (fun hw => l170 k hw s987)
    have s971 : (v k 36 144) = 0 := Classical.byContradiction (fun hw => l971 k s987 hw)
    have s1244 : (v k 108 435) ≠ 1 := (fun hw => l1244 k hw s987)
    have s1201 : (v k 108 432) ≠ 0 := (fun hw => l1201 k hw s971)
    have s1219 : (v k 108 433) ≠ 1 := (fun hw => l1219 k hw s1201)
    have s1221 : (v k 108 433) ≠ 2 := (fun hw => l1221 k hw s1201)
    have s330 : (v k 108 433) = 0 := Classical.byContradiction (fun hw => l330 k hw s1219 s1221 s1948)
    have s1227 : (v k 108 434) ≠ 0 := (fun hw => l1227 k hw s330)
    have s1248 : (v k 108 435) ≠ 2 := (fun hw => l1248 k hw s1227 s170)
    have s1252 : (v k 108 435) ≠ 3 := (fun hw => l1252 k hw s1227 s170)
    have s344 : (v k 108 435) = 0 := Classical.byContradiction (fun hw => l344 k hw s1244 s1248 s1252)
    have s1255 : (v k 108 436) ≠ 0 := (fun hw => l1255 k hw s344)
    have s1271 : (v k 108 437) ≠ 1 := (fun hw => l1271 k hw s1255)
    have s1276 : (v k 108 437) ≠ 3 := (fun hw => l1276 k hw s1255)
    exact l358 k s1279 s1271 s1945 s1276

private theorem l1976 (k : Nat) (h : Excluded k) : ((v k 432 1764) ≠ 3) → ((v k 216 882) ≠ 2) → ((v k 432 1764) ≠ 1) → ((v k 216 882) ≠ 0) → ((v k 72 294) ≠ 2) → ((v k 36 146) ≠ 0) → ((v k 12 49) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s1947 : (v k 36 145) ≠ 2 := (fun hw => l1947 k hw)
    have s1923 : (v k 216 881) ≠ 2 := (fun hw => l1923 k hw)
    have s1967 : (v k 12 49) = 0 := Classical.byContradiction (fun hw => l1967 k a6 hw)
    have s994 : (v k 36 147) ≠ 0 := (fun hw => l994 k hw s1967)
    have s38 : (v k 12 49) ≠ 2 := (fun hw => l38 k s1967 hw)
    have s1975 : (v k 36 146) ≠ 2 := (fun hw => l1975 k h hw a0 a1 a2 a3 a4 a6)
    have s1006 : (v k 36 147) ≠ 3 := (fun hw => l1006 k hw s1975 s38)
    have s1964 : (v k 18 73) = 0 := Classical.byContradiction (fun hw => l1964 k hw s1975 a5)
    have s66 : (v k 18 73) ≠ 2 := (fun hw => l66 k s1964 hw)
    have s992 : (v k 36 146) ≠ 3 := (fun hw => l992 k hw s1947 s66)
    have s176 : (v k 36 146) = 1 := Classical.byContradiction (fun hw => l176 k a5 hw s1975 s992)
    have s995 : (v k 36 147) ≠ 1 := (fun hw => l995 k hw s176)
    have s183 : (v k 36 147) = 2 := Classical.byContradiction (fun hw => l183 k s994 s995 hw s1006)
    have s1327 : (v k 108 441) ≠ 2 := (fun hw => l1327 k hw s183)
    have s1550 : (v k 216 882) ≠ 3 := (fun hw => l1550 k hw s1923 s1327 a4)
    have s533 : (v k 216 882) = 1 := Classical.byContradiction (fun hw => l533 k a3 hw a1 s1550)
    have s1537 : (v k 108 441) ≠ 1 := (fun hw => l1537 k s533 hw)
    have s1972 : (v k 108 440) = 0 := Classical.byContradiction (fun hw => l1972 k h hw s1537 a0 a1 a2 a3 a4 s994)
    have s380 : (v k 108 440) ≠ 1 := (fun hw => l380 k s1972 hw)
    have s1321 : (v k 108 441) ≠ 0 := (fun hw => l1321 k hw s1972)
    have s1333 : (v k 108 441) ≠ 3 := (fun hw => l1333 k hw s380 s995)
    exact l386 k s1321 s1537 s1327 s1333

private theorem l1977 (k : Nat) (h : Excluded k) : ((v k 216 882) ≠ 2) → ((v k 432 1764) ≠ 1) → ((v k 216 882) ≠ 0) → ((v k 72 294) ≠ 2) → ((v k 36 146) ≠ 0) → ((v k 144 588) ≠ 2) → ((v k 144 588) ≠ 0) → ((v k 12 49) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7
    have s1976 : (v k 432 1764) = 3 := Classical.byContradiction (fun hw => l1976 k h hw a0 a1 a2 a3 a4 a7)
    have s1688 : (v k 432 1763) = 0 := Classical.byContradiction (fun hw => l1688 k s1976 hw a2 a6)
    have s1690 : (v k 432 1763) = 2 := Classical.byContradiction (fun hw => l1690 k s1976 hw a0 a5)
    exact l633 k s1688 s1690

private theorem l1979 (k : Nat) : ((v k 108 436) ≠ 0) → ((v k 108 437) ≠ 0) → False := by
    intro a0 a1
    have s1945 : (v k 108 437) ≠ 2 := (fun hw => l1945 k hw)
    have s1271 : (v k 108 437) ≠ 1 := (fun hw => l1271 k hw a0)
    have s1276 : (v k 108 437) ≠ 3 := (fun hw => l1276 k hw a0)
    exact l358 k a1 s1271 s1945 s1276

private theorem l1980 (k : Nat) (h : Excluded k) : ((v k 216 870) = 0) → ((v k 432 1741) = 0) → ((v k 216 870) ≠ 1) → False := by
    intro a0 a1 a2
    have s1930 : (v k 432 1741) ≠ 2 := (fun hw => l1930 k hw)
    have s1929 : (v k 648 2611) ≠ 3 := (fun hw => l1929 k hw)
    have s1919 : (v k 1296 5225) ≠ 3 := (fun hw => l1919 k hw)
    have s1915 : (v k 1296 5226) ≠ 3 := (fun hw => l1915 k h hw)
    have s1804 : (v k 1296 5223) ≠ 0 := (fun hw => l1804 k hw a1)
    have s1635 : (v k 432 1742) ≠ 0 := (fun hw => l1635 k hw a1)
    have s1476 : (v k 216 871) ≠ 2 := (fun hw => l1476 k hw a2)
    have s1648 : (v k 432 1742) ≠ 3 := (fun hw => l1648 k hw s1930 s1476)
    have s1479 : (v k 216 871) ≠ 3 := (fun hw => l1479 k hw a2)
    have s1471 : (v k 216 871) ≠ 0 := (fun hw => l1471 k hw a0)
    have s1693 : (v k 648 2610) ≠ 0 := (fun hw => l1693 k hw a0)
    have s491 : (v k 216 871) = 1 := Classical.byContradiction (fun hw => l491 k s1471 hw s1476 s1479)
    have s1711 : (v k 648 2611) ≠ 1 := (fun hw => l1711 k hw s1693)
    have s1713 : (v k 648 2611) ≠ 2 := (fun hw => l1713 k hw s1693)
    have s1638 : (v k 432 1742) ≠ 1 := (fun hw => l1638 k hw s491)
    have s1736 : (v k 648 2613) ≠ 1 := (fun hw => l1736 k hw s491)
    have s659 : (v k 648 2611) = 0 := Classical.byContradiction (fun hw => l659 k hw s1711 s1713 s1929)
    have s610 : (v k 432 1742) = 2 := Classical.byContradiction (fun hw => l610 k s1635 s1638 hw s1648)
    have s1719 : (v k 648 2612) ≠ 0 := (fun hw => l1719 k hw s659)
    have s1850 : (v k 1296 5226) ≠ 2 := (fun hw => l1850 k hw s610)
    have s1740 : (v k 648 2613) ≠ 2 := (fun hw => l1740 k hw s1719 s1471)
    have s1824 : (v k 1296 5224) ≠ 2 := (fun hw => l1824 k hw s1804 s1719)
    have s1821 : (v k 1296 5224) ≠ 1 := (fun hw => l1821 k hw s1804 s1719)
    have s1828 : (v k 1296 5224) ≠ 3 := (fun hw => l1828 k hw s1804 s1719)
    have s1744 : (v k 648 2613) ≠ 3 := (fun hw => l1744 k hw s1719 s1471)
    have s729 : (v k 1296 5224) = 0 := Classical.byContradiction (fun hw => l729 k hw s1821 s1824 s1828)
    have s1836 : (v k 1296 5225) ≠ 2 := (fun hw => l1836 k hw s1821)
    have s673 : (v k 648 2613) = 0 := Classical.byContradiction (fun hw => l673 k hw s1736 s1740 s1744)
    have s1831 : (v k 1296 5225) ≠ 0 := (fun hw => l1831 k hw s729)
    have s1842 : (v k 1296 5226) ≠ 0 := (fun hw => l1842 k hw s673)
    have s736 : (v k 1296 5225) = 1 := Classical.byContradiction (fun hw => l736 k s1831 hw s1836 s1919)
    have s743 : (v k 1296 5226) = 1 := Classical.byContradiction (fun hw => l743 k s1842 hw s1850 s1915)
    exact l1844 k s743 s736

private theorem l1985 (k : Nat) : ((v k 108 434) ≠ 0) → ((v k 216 868) ≠ 0) → ((v k 216 867) ≠ 0) → False := by
    intro a0 a1 a2
    have s1953 : (v k 216 868) = 2 := Classical.byContradiction (fun hw => l1953 k a0 hw a2 a1)
    exact l1436 k s1953 a2 a0

private theorem l1986 (k : Nat) : ((v k 108 434) = 0) → False := by
    intro a0
    have s1960 : (v k 54 217) ≠ 2 := (fun hw => l1960 k hw)
    have s1961 : (v k 54 217) ≠ 3 := (fun hw => l1961 k hw)
    have s1948 : (v k 108 433) ≠ 3 := (fun hw => l1948 k hw)
    have s1227 : (v k 108 433) ≠ 0 := (fun hw => l1227 k a0 hw)
    have s1228 : (v k 54 217) ≠ 0 := (fun hw => l1228 k a0 hw)
    have s218 : (v k 54 217) = 1 := Classical.byContradiction (fun hw => l218 k s1228 hw s1960 s1961)
    have s1041 : (v k 54 216) = 0 := Classical.byContradiction (fun hw => l1041 k s218 hw)
    have s1200 : (v k 108 432) ≠ 0 := (fun hw => l1200 k hw s1041)
    have s1219 : (v k 108 433) ≠ 1 := (fun hw => l1219 k hw s1200)
    have s1221 : (v k 108 433) ≠ 2 := (fun hw => l1221 k hw s1200)
    exact l330 k s1227 s1219 s1221 s1948

private theorem l1987 (k : Nat) (h : Excluded k) : ((v k 216 870) = 0) → ((v k 216 870) ≠ 1) → False := by
    intro a0 a1
    have s1930 : (v k 432 1741) ≠ 2 := (fun hw => l1930 k hw)
    have s1931 : (v k 432 1741) ≠ 3 := (fun hw => l1931 k hw)
    have s1608 : (v k 432 1740) ≠ 0 := (fun hw => l1608 k hw a0)
    have s1980 : (v k 432 1741) ≠ 0 := (fun hw => l1980 k h a0 hw a1)
    have s1627 : (v k 432 1741) ≠ 1 := (fun hw => l1627 k hw s1608)
    exact l603 k s1980 s1627 s1930 s1931

private theorem l1988 (k : Nat) (h : Excluded k) : ((v k 72 288) ≠ 0) → ((v k 36 145) = 0) → False := by
    intro a0 a1
    have s1986 : (v k 108 434) ≠ 0 := (fun hw => l1986 k hw)
    have s1242 : (v k 108 435) ≠ 0 := (fun hw => l1242 k hw a1)
    have s1130 : (v k 72 290) ≠ 0 := (fun hw => l1130 k hw a1)
    have s1949 : (v k 72 289) = 0 := Classical.byContradiction (fun hw => l1949 k a0 hw)
    have s1952 : (v k 216 870) ≠ 1 := (fun hw => l1952 k a0 hw)
    have s1416 : (v k 216 867) ≠ 0 := (fun hw => l1416 k hw s1949)
    have s1985 : (v k 216 868) = 0 := Classical.byContradiction (fun hw => l1985 k s1986 hw s1416)
    have s1443 : (v k 216 869) ≠ 0 := (fun hw => l1443 k hw s1985)
    have s1463 : (v k 216 870) ≠ 2 := (fun hw => l1463 k hw s1443 s1242 s1130)
    have s1987 : (v k 216 870) ≠ 0 := (fun hw => l1987 k h hw s1952)
    have s1468 : (v k 216 870) ≠ 3 := (fun hw => l1468 k hw s1443 s1242 s1130)
    exact l484 k s1987 s1952 s1463 s1468

private theorem l1989 (k : Nat) : ((v k 72 288) = 0) → ((v k 72 290) ≠ 2) → False := by
    intro a0 a1
    have s1947 : (v k 36 145) ≠ 2 := (fun hw => l1947 k hw)
    have s268 : (v k 72 288) ≠ 1 := (fun hw => l268 k a0 hw)
    have s1102 : (v k 36 144) ≠ 0 := (fun hw => l1102 k a0 hw)
    have s1119 : (v k 72 289) ≠ 0 := (fun hw => l1119 k hw a0)
    have s1124 : (v k 72 289) ≠ 2 := (fun hw => l1124 k hw s268)
    have s1127 : (v k 72 289) ≠ 3 := (fun hw => l1127 k hw s268)
    have s971 : (v k 36 145) ≠ 1 := (fun hw => l971 k hw s1102)
    have s976 : (v k 36 145) ≠ 3 := (fun hw => l976 k hw s1102)
    have s1142 : (v k 72 290) ≠ 3 := (fun hw => l1142 k hw s1124 s1947)
    have s274 : (v k 72 289) = 1 := Classical.byContradiction (fun hw => l274 k s1119 hw s1124 s1127)
    have s169 : (v k 36 145) = 0 := Classical.byContradiction (fun hw => l169 k hw s971 s1947 s976)
    have s1131 : (v k 72 290) ≠ 1 := (fun hw => l1131 k hw s274)
    have s1130 : (v k 72 290) ≠ 0 := (fun hw => l1130 k hw s169)
    exact l281 k s1130 s1131 a1 s1142

private theorem l1990 (k : Nat) : ((v k 36 145) = 3) → False := by
    intro a0
    have s976 : (v k 36 144) = 0 := Classical.byContradiction (fun hw => l976 k a0 hw)
    have s978 : (v k 36 144) = 2 := Classical.byContradiction (fun hw => l978 k a0 hw)
    exact l164 k s976 s978

private theorem l1991 (k : Nat) (h : Excluded k) : ((v k 72 290) ≠ 2) → False := by
    intro a0
    have s1990 : (v k 36 145) ≠ 3 := (fun hw => l1990 k hw)
    have s1947 : (v k 36 145) ≠ 2 := (fun hw => l1947 k hw)
    have s1989 : (v k 72 288) ≠ 0 := (fun hw => l1989 k hw a0)
    have s1123 : (v k 72 289) ≠ 2 := (fun hw => l1123 k hw s1989)
    have s1949 : (v k 72 289) = 0 := Classical.byContradiction (fun hw => l1949 k s1989 hw)
    have s1988 : (v k 36 145) ≠ 0 := (fun hw => l1988 k h s1989 hw)
    have s1142 : (v k 72 290) ≠ 3 := (fun hw => l1142 k hw s1123 s1947)
    have s1129 : (v k 72 290) ≠ 0 := (fun hw => l1129 k hw s1949)
    have s169 : (v k 36 145) = 1 := Classical.byContradiction (fun hw => l169 k s1988 hw s1947 s1990)
    have s281 : (v k 72 290) = 1 := Classical.byContradiction (fun hw => l281 k s1129 hw a0 s1142)
    exact l1132 k s281 s169

private theorem l1993 (k : Nat) (h : Excluded k) : ((v k 72 290) = 1) → False := by
    intro a0
    have s1991 : (v k 72 290) = 2 := Classical.byContradiction (fun hw => l1991 k h hw)
    exact l285 k a0 s1991

private theorem l1996 (k : Nat) (h : Excluded k) : ((v k 72 291) = 2) → False := by
    intro a0
    have s1991 : (v k 72 290) = 2 := Classical.byContradiction (fun hw => l1991 k h hw)
    exact l1148 k a0 s1991

private theorem l2000 (k : Nat) : ((v k 72 286) ≠ 0) → ((v k 72 287) ≠ 0) → False := by
    intro a0 a1
    have s1962 : (v k 72 287) ≠ 3 := (fun hw => l1962 k hw)
    have s1093 : (v k 72 287) ≠ 1 := (fun hw => l1093 k hw a0)
    have s1095 : (v k 72 287) ≠ 2 := (fun hw => l1095 k hw a0)
    exact l260 k a1 s1093 s1095 s1962

private theorem l2001 (k : Nat) : ((v k 12 48) ≠ 0) → ((v k 18 72) ≠ 0) → ((v k 72 288) = 0) → False := by
    intro a0 a1 a2
    have s1101 : (v k 72 287) ≠ 0 := (fun hw => l1101 k a2 hw)
    have s2000 : (v k 72 286) = 0 := Classical.byContradiction (fun hw => l2000 k hw s1101)
    have s1078 : (v k 36 143) ≠ 0 := (fun hw => l1078 k s2000 hw)
    have s1102 : (v k 36 144) ≠ 0 := (fun hw => l1102 k a2 hw)
    have s961 : (v k 36 144) ≠ 2 := (fun hw => l961 k hw s1078 a1 a0)
    have s966 : (v k 36 144) ≠ 3 := (fun hw => l966 k hw s1078 a1 a0)
    have s162 : (v k 36 144) = 1 := Classical.byContradiction (fun hw => l162 k s1102 hw s961 s966)
    exact l957 k s162 s1078 a1 a0

private theorem l2003 (k : Nat) : ((v k 36 143) = 2) → False := by
    intro a0
    have s945 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l945 k a0 hw)
    have s946 : (v k 36 142) = 1 := Classical.byContradiction (fun hw => l946 k a0 hw)
    exact l149 k s945 s946

private theorem l2004 (k : Nat) : ((v k 36 143) = 3) → False := by
    intro a0
    have s948 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l948 k a0 hw)
    have s950 : (v k 36 142) = 2 := Classical.byContradiction (fun hw => l950 k a0 hw)
    exact l150 k s948 s950

private theorem l2006 (k : Nat) : ((v k 36 141) = 3) → ((v k 12 47) ≠ 0) → False := by
    intro a0 a1
    have s924 : (v k 36 140) = 0 := Classical.byContradiction (fun hw => l924 k a0 hw a1)
    have s135 : (v k 36 140) ≠ 1 := (fun hw => l135 k s924 hw)
    have s136 : (v k 36 140) ≠ 2 := (fun hw => l136 k s924 hw)
    have s925 : (v k 12 47) = 1 := Classical.byContradiction (fun hw => l925 k a0 s135 hw)
    have s926 : (v k 12 47) = 2 := Classical.byContradiction (fun hw => l926 k a0 s136 hw)
    exact l26 k s925 s926

private theorem l2007 (k : Nat) : ((v k 18 70) ≠ 0) → ((v k 18 71) ≠ 0) → False := by
    intro a0 a1
    have s815 : (v k 18 71) ≠ 1 := (fun hw => l815 k hw a0)
    have s817 : (v k 18 71) ≠ 2 := (fun hw => l817 k hw a0)
    have s820 : (v k 18 71) ≠ 3 := (fun hw => l820 k hw a0)
    exact l50 k a1 s815 s817 s820

private theorem l2009 (k : Nat) : ((v k 12 47) ≠ 0) → ((v k 36 141) ≠ 3) → ((v k 36 141) ≠ 0) → ((v k 36 140) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s917 : (v k 36 141) ≠ 1 := (fun hw => l917 k hw a3 a0)
    have s920 : (v k 36 141) ≠ 2 := (fun hw => l920 k hw a3 a0)
    exact l141 k a2 s917 s920 a1

private theorem l2010 (k : Nat) (h : Excluded k) : ((v k 72 288) ≠ 0) → ((v k 24 96) ≠ 0) → ((v k 12 49) ≠ 1) → False := by
    intro a0 a1 a2
    have s1996 : (v k 72 291) ≠ 2 := (fun hw => l1996 k h hw)
    have s1993 : (v k 72 290) ≠ 1 := (fun hw => l1993 k h hw)
    have s1991 : (v k 72 290) = 2 := Classical.byContradiction (fun hw => l1991 k h hw)
    have s1986 : (v k 108 434) ≠ 0 := (fun hw => l1986 k hw)
    have s1938 : (v k 72 293) ≠ 2 := (fun hw => l1938 k hw)
    have s1923 : (v k 216 881) ≠ 2 := (fun hw => l1923 k hw)
    have s1939 : (v k 216 879) ≠ 3 := (fun hw => l1939 k hw)
    have s877 : (v k 24 97) ≠ 1 := (fun hw => l877 k hw a1)
    have s1155 : (v k 72 291) ≠ 3 := (fun hw => l1155 k hw s1993 s877)
    have s882 : (v k 24 97) ≠ 3 := (fun hw => l882 k hw a1)
    have s879 : (v k 24 97) ≠ 2 := (fun hw => l879 k hw a1)
    have s99 : (v k 24 97) = 0 := Classical.byContradiction (fun hw => l99 k hw s877 s879 s882)
    have s1144 : (v k 72 291) ≠ 0 := (fun hw => l1144 k hw s99)
    have s288 : (v k 72 291) = 1 := Classical.byContradiction (fun hw => l288 k s1144 hw s1996 s1155)
    have s1159 : (v k 72 292) ≠ 1 := (fun hw => l1159 k hw s288)
    have s893 : (v k 24 98) ≠ 2 := (fun hw => l893 k hw s877 a2)
    have s1967 : (v k 12 49) = 0 := Classical.byContradiction (fun hw => l1967 k a2 hw)
    have s886 : (v k 24 98) ≠ 0 := (fun hw => l886 k hw s1967)
    have s897 : (v k 24 98) ≠ 3 := (fun hw => l897 k hw s877 a2)
    have s106 : (v k 24 98) = 1 := Classical.byContradiction (fun hw => l106 k s886 hw s893 s897)
    have s1186 : (v k 72 294) ≠ 1 := (fun hw => l1186 k hw s106)
    have s994 : (v k 36 147) ≠ 0 := (fun hw => l994 k hw s1967)
    have s1121 : (v k 72 289) ≠ 1 := (fun hw => l1121 k hw a0)
    have s1988 : (v k 36 145) ≠ 0 := (fun hw => l1988 k h a0 hw)
    have s1137 : (v k 36 145) = 1 := Classical.byContradiction (fun hw => l1137 k s1991 s1121 hw)
    have s1245 : (v k 108 435) ≠ 1 := (fun hw => l1245 k hw s1986 s1988)
    have s1248 : (v k 108 435) ≠ 2 := (fun hw => l1248 k hw s1986 s1988)
    have s1252 : (v k 108 435) ≠ 3 := (fun hw => l1252 k hw s1986 s1988)
    have s971 : (v k 36 144) = 0 := Classical.byContradiction (fun hw => l971 k s1137 hw)
    have s981 : (v k 36 146) ≠ 1 := (fun hw => l981 k hw s1137)
    have s344 : (v k 108 435) = 0 := Classical.byContradiction (fun hw => l344 k hw s1245 s1248 s1252)
    have s952 : (v k 18 72) ≠ 0 := (fun hw => l952 k s971 hw)
    have s1001 : (v k 36 147) ≠ 2 := (fun hw => l1001 k hw s981 a2)
    have s1005 : (v k 36 147) ≠ 3 := (fun hw => l1005 k hw s981 a2)
    have s1255 : (v k 108 436) ≠ 0 := (fun hw => l1255 k hw s344)
    have s825 : (v k 18 73) ≠ 1 := (fun hw => l825 k hw s952)
    have s827 : (v k 18 73) ≠ 2 := (fun hw => l827 k hw s952)
    have s830 : (v k 18 73) ≠ 3 := (fun hw => l830 k hw s952)
    have s1198 : (v k 72 294) ≠ 3 := (fun hw => l1198 k hw s1938 s1001 s893)
    have s183 : (v k 36 147) = 1 := Classical.byContradiction (fun hw => l183 k s994 hw s1001 s1005)
    have s1979 : (v k 108 437) = 0 := Classical.byContradiction (fun hw => l1979 k s1255 hw)
    have s64 : (v k 18 73) = 0 := Classical.byContradiction (fun hw => l64 k hw s825 s827 s830)
    have s1324 : (v k 108 441) ≠ 1 := (fun hw => l1324 k hw s183)
    have s1279 : (v k 108 438) ≠ 0 := (fun hw => l1279 k hw s1979)
    have s980 : (v k 36 146) ≠ 0 := (fun hw => l980 k hw s64)
    have s1973 : (v k 108 439) = 0 := Classical.byContradiction (fun hw => l1973 k s1279 hw)
    have s1164 : (v k 72 292) ≠ 2 := (fun hw => l1164 k hw s1144 s980)
    have s1168 : (v k 72 292) ≠ 3 := (fun hw => l1168 k hw s1144 s980)
    have s1307 : (v k 108 440) ≠ 0 := (fun hw => l1307 k hw s1973)
    have s1482 : (v k 216 878) ≠ 0 := (fun hw => l1482 k hw s1973)
    have s295 : (v k 72 292) = 0 := Classical.byContradiction (fun hw => l295 k hw s1159 s1164 s1168)
    have s1328 : (v k 108 441) ≠ 2 := (fun hw => l1328 k hw s1307 s994)
    have s1332 : (v k 108 441) ≠ 3 := (fun hw => l1332 k hw s1307 s994)
    have s1171 : (v k 72 293) ≠ 0 := (fun hw => l1171 k hw s295)
    have s1336 : (v k 144 584) ≠ 0 := (fun hw => l1336 k hw s295)
    have s386 : (v k 108 441) = 0 := Classical.byContradiction (fun hw => l386 k hw s1324 s1328 s1332)
    have s1191 : (v k 72 294) ≠ 2 := (fun hw => l1191 k hw s1171 s994 s886)
    have s1499 : (v k 216 879) ≠ 1 := (fun hw => l1499 k hw s1482 s1171)
    have s1502 : (v k 216 879) ≠ 2 := (fun hw => l1502 k hw s1482 s1171)
    have s1971 : (v k 144 588) ≠ 2 := (fun hw => l1971 k hw s1336 s106 s893)
    have s1534 : (v k 216 882) ≠ 0 := (fun hw => l1534 k hw s386)
    have s1550 : (v k 216 882) ≠ 3 := (fun hw => l1550 k hw s1923 s1328 s1191)
    have s309 : (v k 72 294) = 0 := Classical.byContradiction (fun hw => l309 k hw s1186 s1191 s1198)
    have s512 : (v k 216 879) = 0 := Classical.byContradiction (fun hw => l512 k hw s1499 s1502 s1939)
    have s1388 : (v k 144 588) ≠ 0 := (fun hw => l1388 k hw s309)
    have s1509 : (v k 216 880) ≠ 0 := (fun hw => l1509 k hw s512)
    have s1525 : (v k 216 881) ≠ 1 := (fun hw => l1525 k hw s1509)
    have s1544 : (v k 216 882) ≠ 2 := (fun hw => l1544 k hw s1525 s1324 s1186)
    have s1977 : (v k 432 1764) = 1 := Classical.byContradiction (fun hw => l1977 k h s1544 hw s1534 s1191 s980 s1971 s1388 a2)
    have s533 : (v k 216 882) = 1 := Classical.byContradiction (fun hw => l533 k s1534 hw s1544 s1550)
    exact l1677 k s1977 s533

private theorem l2011 (k : Nat) (h : Excluded k) : ((v k 24 96) ≠ 0) → ((v k 12 48) ≠ 0) → False := by
    intro a0 a1
    have s1993 : (v k 72 290) ≠ 1 := (fun hw => l1993 k h hw)
    have s1996 : (v k 72 291) ≠ 2 := (fun hw => l1996 k h hw)
    have s1938 : (v k 72 293) ≠ 2 := (fun hw => l1938 k hw)
    have s1923 : (v k 216 881) ≠ 2 := (fun hw => l1923 k hw)
    have s1939 : (v k 216 879) ≠ 3 := (fun hw => l1939 k hw)
    have s805 : (v k 12 49) ≠ 1 := (fun hw => l805 k hw a1)
    have s1967 : (v k 12 49) = 0 := Classical.byContradiction (fun hw => l1967 k s805 hw)
    have s994 : (v k 36 147) ≠ 0 := (fun hw => l994 k hw s1967)
    have s886 : (v k 24 98) ≠ 0 := (fun hw => l886 k hw s1967)
    have s877 : (v k 24 97) ≠ 1 := (fun hw => l877 k hw a0)
    have s879 : (v k 24 97) ≠ 2 := (fun hw => l879 k hw a0)
    have s882 : (v k 24 97) ≠ 3 := (fun hw => l882 k hw a0)
    have s1155 : (v k 72 291) ≠ 3 := (fun hw => l1155 k hw s1993 s877)
    have s897 : (v k 24 98) ≠ 3 := (fun hw => l897 k hw s877 s805)
    have s893 : (v k 24 98) ≠ 2 := (fun hw => l893 k hw s877 s805)
    have s99 : (v k 24 97) = 0 := Classical.byContradiction (fun hw => l99 k hw s877 s879 s882)
    have s106 : (v k 24 98) = 1 := Classical.byContradiction (fun hw => l106 k s886 hw s893 s897)
    have s1144 : (v k 72 291) ≠ 0 := (fun hw => l1144 k hw s99)
    have s1186 : (v k 72 294) ≠ 1 := (fun hw => l1186 k hw s106)
    have s288 : (v k 72 291) = 1 := Classical.byContradiction (fun hw => l288 k s1144 hw s1996 s1155)
    have s1159 : (v k 72 292) ≠ 1 := (fun hw => l1159 k hw s288)
    have s1179 : (v k 72 293) ≠ 3 := (fun hw => l1179 k hw s1159)
    have s2010 : (v k 72 288) = 0 := Classical.byContradiction (fun hw => l2010 k h hw a0 s805)
    have s1950 : (v k 72 292) = 0 := Classical.byContradiction (fun hw => l1950 k s2010 hw)
    have s2001 : (v k 18 72) = 0 := Classical.byContradiction (fun hw => l2001 k a1 hw s2010)
    have s1158 : (v k 36 146) ≠ 0 := (fun hw => l1158 k s1950 hw)
    have s1171 : (v k 72 293) ≠ 0 := (fun hw => l1171 k hw s1950)
    have s1336 : (v k 144 584) ≠ 0 := (fun hw => l1336 k hw s1950)
    have s823 : (v k 18 73) ≠ 0 := (fun hw => l823 k hw s2001)
    have s302 : (v k 72 293) = 1 := Classical.byContradiction (fun hw => l302 k s1171 hw s1938 s1179)
    have s1191 : (v k 72 294) ≠ 2 := (fun hw => l1191 k hw s1171 s994 s886)
    have s1196 : (v k 72 294) ≠ 3 := (fun hw => l1196 k hw s1171 s994 s886)
    have s1971 : (v k 144 588) ≠ 2 := (fun hw => l1971 k hw s1336 s106 s893)
    have s1964 : (v k 36 146) = 2 := Classical.byContradiction (fun hw => l1964 k s823 hw s1158)
    have s1498 : (v k 216 879) ≠ 1 := (fun hw => l1498 k hw s302)
    have s309 : (v k 72 294) = 0 := Classical.byContradiction (fun hw => l309 k hw s1186 s1191 s1196)
    have s180 : (v k 36 146) ≠ 1 := (fun hw => l180 k hw s1964)
    have s998 : (v k 36 147) ≠ 2 := (fun hw => l998 k hw s1964)
    have s1974 : (v k 54 219) = 0 := Classical.byContradiction (fun hw => l1974 k s823 hw s1964)
    have s1388 : (v k 144 588) ≠ 0 := (fun hw => l1388 k hw s309)
    have s1535 : (v k 216 882) ≠ 0 := (fun hw => l1535 k hw s309)
    have s1005 : (v k 36 147) ≠ 3 := (fun hw => l1005 k hw s180 s805)
    have s1280 : (v k 108 438) ≠ 0 := (fun hw => l1280 k hw s1974)
    have s183 : (v k 36 147) = 1 := Classical.byContradiction (fun hw => l183 k s994 hw s998 s1005)
    have s1973 : (v k 108 439) = 0 := Classical.byContradiction (fun hw => l1973 k s1280 hw)
    have s1324 : (v k 108 441) ≠ 1 := (fun hw => l1324 k hw s183)
    have s1307 : (v k 108 440) ≠ 0 := (fun hw => l1307 k hw s1973)
    have s1482 : (v k 216 878) ≠ 0 := (fun hw => l1482 k hw s1973)
    have s1328 : (v k 108 441) ≠ 2 := (fun hw => l1328 k hw s1307 s994)
    have s1502 : (v k 216 879) ≠ 2 := (fun hw => l1502 k hw s1482 s1171)
    have s1550 : (v k 216 882) ≠ 3 := (fun hw => l1550 k hw s1923 s1328 s1191)
    have s512 : (v k 216 879) = 0 := Classical.byContradiction (fun hw => l512 k hw s1498 s1502 s1939)
    have s1509 : (v k 216 880) ≠ 0 := (fun hw => l1509 k hw s512)
    have s1525 : (v k 216 881) ≠ 1 := (fun hw => l1525 k hw s1509)
    have s1544 : (v k 216 882) ≠ 2 := (fun hw => l1544 k hw s1525 s1324 s1186)
    have s1977 : (v k 432 1764) = 1 := Classical.byContradiction (fun hw => l1977 k h s1544 hw s1535 s1191 s1158 s1971 s1388 s805)
    have s533 : (v k 216 882) = 1 := Classical.byContradiction (fun hw => l533 k s1535 hw s1544 s1550)
    exact l1677 k s1977 s533

private theorem l2012 (k : Nat) : ((v k 24 94) ≠ 0) → ((v k 24 95) ≠ 0) → False := by
    intro a0 a1
    have s849 : (v k 24 95) ≠ 1 := (fun hw => l849 k hw a0)
    have s851 : (v k 24 95) ≠ 2 := (fun hw => l851 k hw a0)
    have s854 : (v k 24 95) ≠ 3 := (fun hw => l854 k hw a0)
    exact l85 k a1 s849 s851 s854

private theorem l2013 (k : Nat) (h : Excluded k) : ((v k 24 96) = 0) → False := by
    intro a0
    have s1991 : (v k 72 290) = 2 := Classical.byContradiction (fun hw => l1991 k h hw)
    have s2003 : (v k 36 143) ≠ 2 := (fun hw => l2003 k hw)
    have s2004 : (v k 36 143) ≠ 3 := (fun hw => l2004 k hw)
    have s857 : (v k 24 95) ≠ 0 := (fun hw => l857 k a0 hw)
    have s1103 : (v k 72 288) ≠ 0 := (fun hw => l1103 k hw a0)
    have s1121 : (v k 72 289) ≠ 1 := (fun hw => l1121 k hw s1103)
    have s1137 : (v k 36 145) = 1 := Classical.byContradiction (fun hw => l1137 k s1991 s1121 hw)
    have s971 : (v k 36 144) = 0 := Classical.byContradiction (fun hw => l971 k s1137 hw)
    have s951 : (v k 36 143) ≠ 0 := (fun hw => l951 k s971 hw)
    have s155 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l155 k s951 hw s2003 s2004)
    have s943 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l943 k s155 hw)
    have s927 : (v k 36 141) ≠ 0 := (fun hw => l927 k s943 hw)
    have s928 : (v k 18 71) ≠ 0 := (fun hw => l928 k s943 hw)
    have s2007 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l2007 k hw s928)
    have s900 : (v k 36 140) ≠ 0 := (fun hw => l900 k hw s2007)
    have s2012 : (v k 24 94) = 0 := Classical.byContradiction (fun hw => l2012 k hw s857)
    have s834 : (v k 12 47) ≠ 0 := (fun hw => l834 k s2012 hw)
    have s2006 : (v k 36 141) ≠ 3 := (fun hw => l2006 k hw s834)
    exact l2009 k s834 s2006 s927 s900

private theorem l2017 (k : Nat) (h : Excluded k) : ((v k 12 48) ≠ 0) → False := by
    intro a0
    have s2013 : (v k 24 96) ≠ 0 := (fun hw => l2013 k h hw)
    exact l2011 k h s2013 a0

private theorem l2023 (k : Nat) (h : Excluded k) : ((v k 12 47) = 0) → False := by
    intro a0
    have s2017 : (v k 12 48) = 0 := Classical.byContradiction (fun hw => l2017 k h hw)
    exact l785 k s2017 a0

private theorem l2027 (k : Nat) (h : Excluded k) : ((v k 36 144) = 0) → False := by
    intro a0
    have s2017 : (v k 12 48) = 0 := Classical.byContradiction (fun hw => l2017 k h hw)
    exact l953 k a0 s2017

private theorem l2032 (k : Nat) (h : Excluded k) : ((v k 36 141) = 3) → False := by
    intro a0
    have s2023 : (v k 12 47) ≠ 0 := (fun hw => l2023 k h hw)
    exact l2006 k a0 s2023

private theorem l2034 (k : Nat) (h : Excluded k) : ((v k 36 145) = 1) → False := by
    intro a0
    have s2027 : (v k 36 144) ≠ 0 := (fun hw => l2027 k h hw)
    exact l971 k a0 s2027

private theorem l2040 (k : Nat) (h : Excluded k) : ((v k 36 145) ≠ 0) → False := by
    intro a0
    have s2034 : (v k 36 145) ≠ 1 := (fun hw => l2034 k h hw)
    have s1947 : (v k 36 145) ≠ 2 := (fun hw => l1947 k hw)
    have s1990 : (v k 36 145) ≠ 3 := (fun hw => l1990 k hw)
    exact l169 k a0 s2034 s1947 s1990

private theorem l2047 (k : Nat) (h : Excluded k) : ((v k 72 288) ≠ 0) → False := by
    intro a0
    have s2040 : (v k 36 145) = 0 := Classical.byContradiction (fun hw => l2040 k h hw)
    exact l1988 k h a0 s2040

private theorem l2060 (k : Nat) (h : Excluded k) : ((v k 72 287) = 0) → False := by
    intro a0
    have s2047 : (v k 72 288) = 0 := Classical.byContradiction (fun hw => l2047 k h hw)
    exact l1101 k s2047 a0

private theorem l2064 (k : Nat) (h : Excluded k) : ((v k 72 286) ≠ 0) → False := by
    intro a0
    have s2060 : (v k 72 287) ≠ 0 := (fun hw => l2060 k h hw)
    exact l2000 k a0 s2060

private theorem l2074 (k : Nat) (h : Excluded k) : ((v k 36 143) = 0) → False := by
    intro a0
    have s2064 : (v k 72 286) = 0 := Classical.byContradiction (fun hw => l2064 k h hw)
    exact l1078 k s2064 a0

private theorem l2078 (k : Nat) (h : Excluded k) : ((v k 36 143) ≠ 1) → False := by
    intro a0
    have s2074 : (v k 36 143) ≠ 0 := (fun hw => l2074 k h hw)
    have s2004 : (v k 36 143) ≠ 3 := (fun hw => l2004 k hw)
    have s2003 : (v k 36 143) ≠ 2 := (fun hw => l2003 k hw)
    exact l155 k s2074 a0 s2003 s2004

private theorem l2085 (k : Nat) (h : Excluded k) : ((v k 36 142) ≠ 0) → False := by
    intro a0
    have s2078 : (v k 36 143) = 1 := Classical.byContradiction (fun hw => l2078 k h hw)
    exact l943 k s2078 a0

private theorem l2092 (k : Nat) (h : Excluded k) : ((v k 36 141) = 0) → False := by
    intro a0
    have s2085 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l2085 k h hw)
    exact l927 k s2085 a0

private theorem l2093 (k : Nat) (h : Excluded k) : ((v k 18 71) = 0) → False := by
    intro a0
    have s2085 : (v k 36 142) = 0 := Classical.byContradiction (fun hw => l2085 k h hw)
    exact l928 k s2085 a0

private theorem l2096 (k : Nat) (h : Excluded k) : ((v k 36 140) ≠ 0) → False := by
    intro a0
    have s2092 : (v k 36 141) ≠ 0 := (fun hw => l2092 k h hw)
    have s2023 : (v k 12 47) ≠ 0 := (fun hw => l2023 k h hw)
    have s2032 : (v k 36 141) ≠ 3 := (fun hw => l2032 k h hw)
    exact l2009 k s2023 s2032 s2092 a0

private theorem l2097 (k : Nat) (h : Excluded k) : ((v k 18 70) ≠ 0) → False := by
    intro a0
    have s2093 : (v k 18 71) ≠ 0 := (fun hw => l2093 k h hw)
    exact l2007 k a0 s2093

private theorem l2102 (k : Nat) (h : Excluded k) : False := by
    have s2096 : (v k 36 140) = 0 := Classical.byContradiction (fun hw => l2096 k h hw)
    have s2097 : (v k 18 70) = 0 := Classical.byContradiction (fun hw => l2097 k h hw)
    exact l900 k s2096 s2097

end W12

/-- A certified window for indices in [5052,5226), modulo translation by 1296. -/

theorem window12 (k n : Nat) (lo : 1296*k+5052 ≤ n) (hi : n < 1296*k+5226) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W12.l2102 k
  exact ⟨avoid 5226 (by omega) (by omega),
    avoid 5292 (by omega) (by omega)⟩

end IMark

end NHLocal
