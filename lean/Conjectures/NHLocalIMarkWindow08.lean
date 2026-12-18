import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow08

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow08.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W08

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4884 ≠ 3 ∧ v k 1296 4890 ≠ 3 ∧ v k 1296 4902 ≠ 3 ∧ v k 1296 4908 ≠ 3 ∧ v k 1296 4914 ≠ 3 ∧ v k 1296 4974 ≠ 3

private theorem l36 (k : Nat) : ((v k 24 91) ≠ 0) → ((v k 24 91) ≠ 1) → ((v k 24 91) ≠ 2) → ((v k 24 91) ≠ 3) → False := allVals (v k 24 91)

private theorem l71 (k : Nat) : ((v k 36 136) ≠ 0) → ((v k 36 136) ≠ 1) → ((v k 36 136) ≠ 2) → ((v k 36 136) ≠ 3) → False := allVals (v k 36 136)

private theorem l78 (k : Nat) : ((v k 36 137) ≠ 0) → ((v k 36 137) ≠ 1) → ((v k 36 137) ≠ 2) → ((v k 36 137) ≠ 3) → False := allVals (v k 36 137)

private theorem l100 (k : Nat) : ((v k 48 180) = 0) → ((v k 48 180) = 1) → False := distinct01 (v k 48 180)

private theorem l101 (k : Nat) : ((v k 48 180) = 0) → ((v k 48 180) = 2) → False := distinct02 (v k 48 180)

private theorem l106 (k : Nat) : ((v k 48 181) ≠ 0) → ((v k 48 181) ≠ 1) → ((v k 48 181) ≠ 2) → ((v k 48 181) ≠ 3) → False := allVals (v k 48 181)

private theorem l113 (k : Nat) : ((v k 48 182) ≠ 0) → ((v k 48 182) ≠ 1) → ((v k 48 182) ≠ 2) → ((v k 48 182) ≠ 3) → False := allVals (v k 48 182)

private theorem l128 (k : Nat) : ((v k 54 204) = 0) → ((v k 54 204) = 1) → False := distinct01 (v k 54 204)

private theorem l134 (k : Nat) : ((v k 54 205) ≠ 0) → ((v k 54 205) ≠ 1) → ((v k 54 205) ≠ 2) → ((v k 54 205) ≠ 3) → False := allVals (v k 54 205)

private theorem l148 (k : Nat) : ((v k 54 207) ≠ 0) → ((v k 54 207) ≠ 1) → ((v k 54 207) ≠ 2) → ((v k 54 207) ≠ 3) → False := allVals (v k 54 207)

private theorem l163 (k : Nat) : ((v k 72 270) = 0) → ((v k 72 270) = 1) → False := distinct01 (v k 72 270)

private theorem l169 (k : Nat) : ((v k 72 271) ≠ 0) → ((v k 72 271) ≠ 1) → ((v k 72 271) ≠ 2) → ((v k 72 271) ≠ 3) → False := allVals (v k 72 271)

private theorem l176 (k : Nat) : ((v k 72 272) ≠ 0) → ((v k 72 272) ≠ 1) → ((v k 72 272) ≠ 2) → ((v k 72 272) ≠ 3) → False := allVals (v k 72 272)

private theorem l197 (k : Nat) : ((v k 72 275) ≠ 0) → ((v k 72 275) ≠ 1) → ((v k 72 275) ≠ 2) → ((v k 72 275) ≠ 3) → False := allVals (v k 72 275)

private theorem l212 (k : Nat) : ((v k 108 406) = 0) → ((v k 108 406) = 1) → False := distinct01 (v k 108 406)

private theorem l213 (k : Nat) : ((v k 108 406) = 0) → ((v k 108 406) = 2) → False := distinct02 (v k 108 406)

private theorem l218 (k : Nat) : ((v k 108 407) ≠ 0) → ((v k 108 407) ≠ 1) → ((v k 108 407) ≠ 2) → ((v k 108 407) ≠ 3) → False := allVals (v k 108 407)

private theorem l226 (k : Nat) : ((v k 108 408) = 0) → ((v k 108 408) = 1) → False := distinct01 (v k 108 408)

private theorem l227 (k : Nat) : ((v k 108 408) = 0) → ((v k 108 408) = 2) → False := distinct02 (v k 108 408)

private theorem l232 (k : Nat) : ((v k 108 409) ≠ 0) → ((v k 108 409) ≠ 1) → ((v k 108 409) ≠ 2) → ((v k 108 409) ≠ 3) → False := allVals (v k 108 409)

private theorem l233 (k : Nat) : ((v k 108 409) = 0) → ((v k 108 409) = 1) → False := distinct01 (v k 108 409)

private theorem l234 (k : Nat) : ((v k 108 409) = 0) → ((v k 108 409) = 2) → False := distinct02 (v k 108 409)

private theorem l236 (k : Nat) : ((v k 108 409) = 1) → ((v k 108 409) = 2) → False := distinct12 (v k 108 409)

private theorem l253 (k : Nat) : ((v k 108 412) ≠ 0) → ((v k 108 412) ≠ 1) → ((v k 108 412) ≠ 2) → ((v k 108 412) ≠ 3) → False := allVals (v k 108 412)

private theorem l254 (k : Nat) : ((v k 108 412) = 0) → ((v k 108 412) = 1) → False := distinct01 (v k 108 412)

private theorem l260 (k : Nat) : ((v k 108 413) ≠ 0) → ((v k 108 413) ≠ 1) → ((v k 108 413) ≠ 2) → ((v k 108 413) ≠ 3) → False := allVals (v k 108 413)

private theorem l261 (k : Nat) : ((v k 108 413) = 0) → ((v k 108 413) = 1) → False := distinct01 (v k 108 413)

private theorem l282 (k : Nat) : ((v k 144 540) = 0) → ((v k 144 540) = 1) → False := distinct01 (v k 144 540)

private theorem l283 (k : Nat) : ((v k 144 540) = 0) → ((v k 144 540) = 2) → False := distinct02 (v k 144 540)

private theorem l288 (k : Nat) : ((v k 144 541) ≠ 0) → ((v k 144 541) ≠ 1) → ((v k 144 541) ≠ 2) → ((v k 144 541) ≠ 3) → False := allVals (v k 144 541)

private theorem l304 (k : Nat) : ((v k 144 543) = 0) → ((v k 144 543) = 2) → False := distinct02 (v k 144 543)

private theorem l309 (k : Nat) : ((v k 144 544) ≠ 0) → ((v k 144 544) ≠ 1) → ((v k 144 544) ≠ 2) → ((v k 144 544) ≠ 3) → False := allVals (v k 144 544)

private theorem l316 (k : Nat) : ((v k 144 545) ≠ 0) → ((v k 144 545) ≠ 1) → ((v k 144 545) ≠ 2) → ((v k 144 545) ≠ 3) → False := allVals (v k 144 545)

private theorem l345 (k : Nat) : ((v k 162 612) = 0) → ((v k 162 612) = 1) → False := distinct01 (v k 162 612)

private theorem l351 (k : Nat) : ((v k 162 613) ≠ 0) → ((v k 162 613) ≠ 1) → ((v k 162 613) ≠ 2) → ((v k 162 613) ≠ 3) → False := allVals (v k 162 613)

private theorem l401 (k : Nat) : ((v k 216 813) = 0) → ((v k 216 813) = 1) → False := distinct01 (v k 216 813)

private theorem l402 (k : Nat) : ((v k 216 813) = 0) → ((v k 216 813) = 2) → False := distinct02 (v k 216 813)

private theorem l404 (k : Nat) : ((v k 216 813) = 1) → ((v k 216 813) = 2) → False := distinct12 (v k 216 813)

private theorem l407 (k : Nat) : ((v k 216 814) ≠ 0) → ((v k 216 814) ≠ 1) → ((v k 216 814) ≠ 2) → ((v k 216 814) ≠ 3) → False := allVals (v k 216 814)

private theorem l414 (k : Nat) : ((v k 216 815) ≠ 0) → ((v k 216 815) ≠ 1) → ((v k 216 815) ≠ 2) → ((v k 216 815) ≠ 3) → False := allVals (v k 216 815)

private theorem l422 (k : Nat) : ((v k 216 816) = 0) → ((v k 216 816) = 1) → False := distinct01 (v k 216 816)

private theorem l423 (k : Nat) : ((v k 216 816) = 0) → ((v k 216 816) = 2) → False := distinct02 (v k 216 816)

private theorem l428 (k : Nat) : ((v k 216 817) ≠ 0) → ((v k 216 817) ≠ 1) → ((v k 216 817) ≠ 2) → ((v k 216 817) ≠ 3) → False := allVals (v k 216 817)

private theorem l429 (k : Nat) : ((v k 216 817) = 0) → ((v k 216 817) = 1) → False := distinct01 (v k 216 817)

private theorem l430 (k : Nat) : ((v k 216 817) = 0) → ((v k 216 817) = 2) → False := distinct02 (v k 216 817)

private theorem l432 (k : Nat) : ((v k 216 817) = 1) → ((v k 216 817) = 2) → False := distinct12 (v k 216 817)

private theorem l435 (k : Nat) : ((v k 216 818) ≠ 0) → ((v k 216 818) ≠ 1) → ((v k 216 818) ≠ 2) → ((v k 216 818) ≠ 3) → False := allVals (v k 216 818)

private theorem l439 (k : Nat) : ((v k 216 818) = 1) → ((v k 216 818) = 2) → False := distinct12 (v k 216 818)

private theorem l442 (k : Nat) : ((v k 216 819) ≠ 0) → ((v k 216 819) ≠ 1) → ((v k 216 819) ≠ 2) → ((v k 216 819) ≠ 3) → False := allVals (v k 216 819)

private theorem l463 (k : Nat) : ((v k 216 826) ≠ 0) → ((v k 216 826) ≠ 1) → ((v k 216 826) ≠ 2) → ((v k 216 826) ≠ 3) → False := allVals (v k 216 826)

private theorem l477 (k : Nat) : ((v k 216 828) ≠ 0) → ((v k 216 828) ≠ 1) → ((v k 216 828) ≠ 2) → ((v k 216 828) ≠ 3) → False := allVals (v k 216 828)

private theorem l478 (k : Nat) : ((v k 216 828) = 0) → ((v k 216 828) = 1) → False := distinct01 (v k 216 828)

private theorem l479 (k : Nat) : ((v k 216 828) = 0) → ((v k 216 828) = 2) → False := distinct02 (v k 216 828)

private theorem l484 (k : Nat) : ((v k 216 829) ≠ 0) → ((v k 216 829) ≠ 1) → ((v k 216 829) ≠ 2) → ((v k 216 829) ≠ 3) → False := allVals (v k 216 829)

private theorem l505 (k : Nat) : ((v k 324 1219) ≠ 0) → ((v k 324 1219) ≠ 1) → ((v k 324 1219) ≠ 2) → ((v k 324 1219) ≠ 3) → False := allVals (v k 324 1219)

private theorem l541 (k : Nat) : ((v k 324 1224) = 0) → ((v k 324 1224) = 1) → False := distinct01 (v k 324 1224)

private theorem l547 (k : Nat) : ((v k 324 1225) ≠ 0) → ((v k 324 1225) ≠ 1) → ((v k 324 1225) ≠ 2) → ((v k 324 1225) ≠ 3) → False := allVals (v k 324 1225)

private theorem l584 (k : Nat) : ((v k 324 1236) = 0) → ((v k 324 1236) = 2) → False := distinct02 (v k 324 1236)

private theorem l589 (k : Nat) : ((v k 324 1237) ≠ 0) → ((v k 324 1237) ≠ 1) → ((v k 324 1237) ≠ 2) → ((v k 324 1237) ≠ 3) → False := allVals (v k 324 1237)

private theorem l598 (k : Nat) : ((v k 324 1238) = 0) → ((v k 324 1238) = 2) → False := distinct02 (v k 324 1238)

private theorem l600 (k : Nat) : ((v k 324 1238) = 1) → ((v k 324 1238) = 2) → False := distinct12 (v k 324 1238)

private theorem l603 (k : Nat) : ((v k 324 1239) ≠ 0) → ((v k 324 1239) ≠ 1) → ((v k 324 1239) ≠ 2) → ((v k 324 1239) ≠ 3) → False := allVals (v k 324 1239)

private theorem l617 (k : Nat) : ((v k 324 1241) ≠ 0) → ((v k 324 1241) ≠ 1) → ((v k 324 1241) ≠ 2) → ((v k 324 1241) ≠ 3) → False := allVals (v k 324 1241)

private theorem l631 (k : Nat) : ((v k 324 1243) ≠ 0) → ((v k 324 1243) ≠ 1) → ((v k 324 1243) ≠ 2) → ((v k 324 1243) ≠ 3) → False := allVals (v k 324 1243)

private theorem l652 (k : Nat) : ((v k 432 1624) ≠ 0) → ((v k 432 1624) ≠ 1) → ((v k 432 1624) ≠ 2) → ((v k 432 1624) ≠ 3) → False := allVals (v k 432 1624)

private theorem l666 (k : Nat) : ((v k 432 1626) ≠ 0) → ((v k 432 1626) ≠ 1) → ((v k 432 1626) ≠ 2) → ((v k 432 1626) ≠ 3) → False := allVals (v k 432 1626)

private theorem l667 (k : Nat) : ((v k 432 1626) = 0) → ((v k 432 1626) = 1) → False := distinct01 (v k 432 1626)

private theorem l668 (k : Nat) : ((v k 432 1626) = 0) → ((v k 432 1626) = 2) → False := distinct02 (v k 432 1626)

private theorem l673 (k : Nat) : ((v k 432 1627) ≠ 0) → ((v k 432 1627) ≠ 1) → ((v k 432 1627) ≠ 2) → ((v k 432 1627) ≠ 3) → False := allVals (v k 432 1627)

private theorem l677 (k : Nat) : ((v k 432 1627) = 1) → ((v k 432 1627) = 2) → False := distinct12 (v k 432 1627)

private theorem l680 (k : Nat) : ((v k 432 1628) ≠ 0) → ((v k 432 1628) ≠ 1) → ((v k 432 1628) ≠ 2) → ((v k 432 1628) ≠ 3) → False := allVals (v k 432 1628)

private theorem l681 (k : Nat) : ((v k 432 1628) = 0) → ((v k 432 1628) = 1) → False := distinct01 (v k 432 1628)

private theorem l684 (k : Nat) : ((v k 432 1628) = 1) → ((v k 432 1628) = 2) → False := distinct12 (v k 432 1628)

private theorem l687 (k : Nat) : ((v k 432 1629) ≠ 0) → ((v k 432 1629) ≠ 1) → ((v k 432 1629) ≠ 2) → ((v k 432 1629) ≠ 3) → False := allVals (v k 432 1629)

private theorem l689 (k : Nat) : ((v k 432 1629) = 0) → ((v k 432 1629) = 2) → False := distinct02 (v k 432 1629)

private theorem l694 (k : Nat) : ((v k 432 1630) ≠ 0) → ((v k 432 1630) ≠ 1) → ((v k 432 1630) ≠ 2) → ((v k 432 1630) ≠ 3) → False := allVals (v k 432 1630)

private theorem l715 (k : Nat) : ((v k 432 1633) ≠ 0) → ((v k 432 1633) ≠ 1) → ((v k 432 1633) ≠ 2) → ((v k 432 1633) ≠ 3) → False := allVals (v k 432 1633)

private theorem l722 (k : Nat) : ((v k 432 1634) ≠ 0) → ((v k 432 1634) ≠ 1) → ((v k 432 1634) ≠ 2) → ((v k 432 1634) ≠ 3) → False := allVals (v k 432 1634)

private theorem l729 (k : Nat) : ((v k 432 1635) ≠ 0) → ((v k 432 1635) ≠ 1) → ((v k 432 1635) ≠ 2) → ((v k 432 1635) ≠ 3) → False := allVals (v k 432 1635)

private theorem l730 (k : Nat) : ((v k 432 1635) = 0) → ((v k 432 1635) = 1) → False := distinct01 (v k 432 1635)

private theorem l731 (k : Nat) : ((v k 432 1635) = 0) → ((v k 432 1635) = 2) → False := distinct02 (v k 432 1635)

private theorem l736 (k : Nat) : ((v k 432 1636) ≠ 0) → ((v k 432 1636) ≠ 1) → ((v k 432 1636) ≠ 2) → ((v k 432 1636) ≠ 3) → False := allVals (v k 432 1636)

private theorem l737 (k : Nat) : ((v k 432 1636) = 0) → ((v k 432 1636) = 1) → False := distinct01 (v k 432 1636)

private theorem l743 (k : Nat) : ((v k 432 1637) ≠ 0) → ((v k 432 1637) ≠ 1) → ((v k 432 1637) ≠ 2) → ((v k 432 1637) ≠ 3) → False := allVals (v k 432 1637)

private theorem l750 (k : Nat) : ((v k 432 1638) ≠ 0) → ((v k 432 1638) ≠ 1) → ((v k 432 1638) ≠ 2) → ((v k 432 1638) ≠ 3) → False := allVals (v k 432 1638)

private theorem l765 (k : Nat) : ((v k 432 1656) = 0) → ((v k 432 1656) = 1) → False := distinct01 (v k 432 1656)

private theorem l766 (k : Nat) : ((v k 432 1656) = 0) → ((v k 432 1656) = 2) → False := distinct02 (v k 432 1656)

private theorem l771 (k : Nat) : ((v k 432 1657) ≠ 0) → ((v k 432 1657) ≠ 1) → ((v k 432 1657) ≠ 2) → ((v k 432 1657) ≠ 3) → False := allVals (v k 432 1657)

private theorem l778 (k : Nat) : ((v k 432 1658) ≠ 0) → ((v k 432 1658) ≠ 1) → ((v k 432 1658) ≠ 2) → ((v k 432 1658) ≠ 3) → False := allVals (v k 432 1658)

private theorem l793 (k : Nat) : ((v k 648 2438) = 0) → ((v k 648 2438) = 1) → False := distinct01 (v k 648 2438)

private theorem l794 (k : Nat) : ((v k 648 2438) = 0) → ((v k 648 2438) = 2) → False := distinct02 (v k 648 2438)

private theorem l796 (k : Nat) : ((v k 648 2438) = 1) → ((v k 648 2438) = 2) → False := distinct12 (v k 648 2438)

private theorem l799 (k : Nat) : ((v k 648 2439) ≠ 0) → ((v k 648 2439) ≠ 1) → ((v k 648 2439) ≠ 2) → ((v k 648 2439) ≠ 3) → False := allVals (v k 648 2439)

private theorem l813 (k : Nat) : ((v k 648 2441) ≠ 0) → ((v k 648 2441) ≠ 1) → ((v k 648 2441) ≠ 2) → ((v k 648 2441) ≠ 3) → False := allVals (v k 648 2441)

private theorem l820 (k : Nat) : ((v k 648 2442) ≠ 0) → ((v k 648 2442) ≠ 1) → ((v k 648 2442) ≠ 2) → ((v k 648 2442) ≠ 3) → False := allVals (v k 648 2442)

private theorem l827 (k : Nat) : ((v k 648 2443) ≠ 0) → ((v k 648 2443) ≠ 1) → ((v k 648 2443) ≠ 2) → ((v k 648 2443) ≠ 3) → False := allVals (v k 648 2443)

private theorem l841 (k : Nat) : ((v k 648 2445) ≠ 0) → ((v k 648 2445) ≠ 1) → ((v k 648 2445) ≠ 2) → ((v k 648 2445) ≠ 3) → False := allVals (v k 648 2445)

private theorem l862 (k : Nat) : ((v k 648 2449) ≠ 0) → ((v k 648 2449) ≠ 1) → ((v k 648 2449) ≠ 2) → ((v k 648 2449) ≠ 3) → False := allVals (v k 648 2449)

private theorem l876 (k : Nat) : ((v k 648 2451) ≠ 0) → ((v k 648 2451) ≠ 1) → ((v k 648 2451) ≠ 2) → ((v k 648 2451) ≠ 3) → False := allVals (v k 648 2451)

private theorem l883 (k : Nat) : ((v k 648 2452) ≠ 0) → ((v k 648 2452) ≠ 1) → ((v k 648 2452) ≠ 2) → ((v k 648 2452) ≠ 3) → False := allVals (v k 648 2452)

private theorem l890 (k : Nat) : ((v k 648 2453) ≠ 0) → ((v k 648 2453) ≠ 1) → ((v k 648 2453) ≠ 2) → ((v k 648 2453) ≠ 3) → False := allVals (v k 648 2453)

private theorem l897 (k : Nat) : ((v k 648 2454) ≠ 0) → ((v k 648 2454) ≠ 1) → ((v k 648 2454) ≠ 2) → ((v k 648 2454) ≠ 3) → False := allVals (v k 648 2454)

private theorem l904 (k : Nat) : ((v k 648 2455) ≠ 0) → ((v k 648 2455) ≠ 1) → ((v k 648 2455) ≠ 2) → ((v k 648 2455) ≠ 3) → False := allVals (v k 648 2455)

private theorem l918 (k : Nat) : ((v k 648 2457) ≠ 0) → ((v k 648 2457) ≠ 1) → ((v k 648 2457) ≠ 2) → ((v k 648 2457) ≠ 3) → False := allVals (v k 648 2457)

private theorem l934 (k : Nat) : ((v k 648 2482) = 0) → ((v k 648 2482) = 2) → False := distinct02 (v k 648 2482)

private theorem l939 (k : Nat) : ((v k 648 2483) ≠ 0) → ((v k 648 2483) ≠ 1) → ((v k 648 2483) ≠ 2) → ((v k 648 2483) ≠ 3) → False := allVals (v k 648 2483)

private theorem l948 (k : Nat) : ((v k 648 2484) = 0) → ((v k 648 2484) = 2) → False := distinct02 (v k 648 2484)

private theorem l953 (k : Nat) : ((v k 648 2485) ≠ 0) → ((v k 648 2485) ≠ 1) → ((v k 648 2485) ≠ 2) → ((v k 648 2485) ≠ 3) → False := allVals (v k 648 2485)

private theorem l960 (k : Nat) : ((v k 648 2486) ≠ 0) → ((v k 648 2486) ≠ 1) → ((v k 648 2486) ≠ 2) → ((v k 648 2486) ≠ 3) → False := allVals (v k 648 2486)

private theorem l967 (k : Nat) : ((v k 648 2487) ≠ 0) → ((v k 648 2487) ≠ 1) → ((v k 648 2487) ≠ 2) → ((v k 648 2487) ≠ 3) → False := allVals (v k 648 2487)

private theorem l983 (k : Nat) : ((v k 1296 4882) = 0) → ((v k 1296 4882) = 2) → False := distinct02 (v k 1296 4882)

private theorem l988 (k : Nat) : ((v k 1296 4883) ≠ 0) → ((v k 1296 4883) ≠ 1) → ((v k 1296 4883) ≠ 2) → ((v k 1296 4883) ≠ 3) → False := allVals (v k 1296 4883)

private theorem l995 (k : Nat) : ((v k 1296 4884) ≠ 0) → ((v k 1296 4884) ≠ 1) → ((v k 1296 4884) ≠ 2) → ((v k 1296 4884) ≠ 3) → False := allVals (v k 1296 4884)

private theorem l1016 (k : Nat) : ((v k 1296 4888) ≠ 0) → ((v k 1296 4888) ≠ 1) → ((v k 1296 4888) ≠ 2) → ((v k 1296 4888) ≠ 3) → False := allVals (v k 1296 4888)

private theorem l1018 (k : Nat) : ((v k 1296 4888) = 0) → ((v k 1296 4888) = 2) → False := distinct02 (v k 1296 4888)

private theorem l1023 (k : Nat) : ((v k 1296 4889) ≠ 0) → ((v k 1296 4889) ≠ 1) → ((v k 1296 4889) ≠ 2) → ((v k 1296 4889) ≠ 3) → False := allVals (v k 1296 4889)

private theorem l1030 (k : Nat) : ((v k 1296 4890) ≠ 0) → ((v k 1296 4890) ≠ 1) → ((v k 1296 4890) ≠ 2) → ((v k 1296 4890) ≠ 3) → False := allVals (v k 1296 4890)

private theorem l1051 (k : Nat) : ((v k 1296 4900) ≠ 0) → ((v k 1296 4900) ≠ 1) → ((v k 1296 4900) ≠ 2) → ((v k 1296 4900) ≠ 3) → False := allVals (v k 1296 4900)

private theorem l1053 (k : Nat) : ((v k 1296 4900) = 0) → ((v k 1296 4900) = 2) → False := distinct02 (v k 1296 4900)

private theorem l1058 (k : Nat) : ((v k 1296 4901) ≠ 0) → ((v k 1296 4901) ≠ 1) → ((v k 1296 4901) ≠ 2) → ((v k 1296 4901) ≠ 3) → False := allVals (v k 1296 4901)

private theorem l1065 (k : Nat) : ((v k 1296 4902) ≠ 0) → ((v k 1296 4902) ≠ 1) → ((v k 1296 4902) ≠ 2) → ((v k 1296 4902) ≠ 3) → False := allVals (v k 1296 4902)

private theorem l1086 (k : Nat) : ((v k 1296 4906) ≠ 0) → ((v k 1296 4906) ≠ 1) → ((v k 1296 4906) ≠ 2) → ((v k 1296 4906) ≠ 3) → False := allVals (v k 1296 4906)

private theorem l1088 (k : Nat) : ((v k 1296 4906) = 0) → ((v k 1296 4906) = 2) → False := distinct02 (v k 1296 4906)

private theorem l1093 (k : Nat) : ((v k 1296 4907) ≠ 0) → ((v k 1296 4907) ≠ 1) → ((v k 1296 4907) ≠ 2) → ((v k 1296 4907) ≠ 3) → False := allVals (v k 1296 4907)

private theorem l1100 (k : Nat) : ((v k 1296 4908) ≠ 0) → ((v k 1296 4908) ≠ 1) → ((v k 1296 4908) ≠ 2) → ((v k 1296 4908) ≠ 3) → False := allVals (v k 1296 4908)

private theorem l1107 (k : Nat) : ((v k 1296 4909) ≠ 0) → ((v k 1296 4909) ≠ 1) → ((v k 1296 4909) ≠ 2) → ((v k 1296 4909) ≠ 3) → False := allVals (v k 1296 4909)

private theorem l1121 (k : Nat) : ((v k 1296 4911) ≠ 0) → ((v k 1296 4911) ≠ 1) → ((v k 1296 4911) ≠ 2) → ((v k 1296 4911) ≠ 3) → False := allVals (v k 1296 4911)

private theorem l1130 (k : Nat) : ((v k 1296 4912) = 0) → ((v k 1296 4912) = 2) → False := distinct02 (v k 1296 4912)

private theorem l1135 (k : Nat) : ((v k 1296 4913) ≠ 0) → ((v k 1296 4913) ≠ 1) → ((v k 1296 4913) ≠ 2) → ((v k 1296 4913) ≠ 3) → False := allVals (v k 1296 4913)

private theorem l1142 (k : Nat) : ((v k 1296 4914) ≠ 0) → ((v k 1296 4914) ≠ 1) → ((v k 1296 4914) ≠ 2) → ((v k 1296 4914) ≠ 3) → False := allVals (v k 1296 4914)

private theorem l1163 (k : Nat) : ((v k 1296 4972) ≠ 0) → ((v k 1296 4972) ≠ 1) → ((v k 1296 4972) ≠ 2) → ((v k 1296 4972) ≠ 3) → False := allVals (v k 1296 4972)

private theorem l1165 (k : Nat) : ((v k 1296 4972) = 0) → ((v k 1296 4972) = 2) → False := distinct02 (v k 1296 4972)

private theorem l1170 (k : Nat) : ((v k 1296 4973) ≠ 0) → ((v k 1296 4973) ≠ 1) → ((v k 1296 4973) ≠ 2) → ((v k 1296 4973) ≠ 3) → False := allVals (v k 1296 4973)

private theorem l1171 (k : Nat) : ((v k 1296 4973) = 0) → ((v k 1296 4973) = 1) → False := distinct01 (v k 1296 4973)

private theorem l1177 (k : Nat) : ((v k 1296 4974) ≠ 0) → ((v k 1296 4974) ≠ 1) → ((v k 1296 4974) ≠ 2) → ((v k 1296 4974) ≠ 3) → False := allVals (v k 1296 4974)

private theorem l1184 (k : Nat) : ((v k 18 69) = 0) → ((v k 18 68) = 0) → False := m3x00 (v k 18 68) (v k 6 23) (eqAt k 3 68)

private theorem l1200 (k : Nat) : ((v k 24 91) = 1) → ((v k 24 90) ≠ 0) → False := money10 (v k 24 90) (eqAt k 4 90)

private theorem l1202 (k : Nat) : ((v k 24 91) = 2) → ((v k 24 90) ≠ 0) → False := money20 (v k 24 90) (eqAt k 4 90)

private theorem l1205 (k : Nat) : ((v k 24 91) = 3) → ((v k 24 90) ≠ 0) → False := money30 (v k 24 90) (eqAt k 4 90)

private theorem l1212 (k : Nat) : ((v k 36 136) = 1) → ((v k 36 135) ≠ 0) → ((v k 18 68) ≠ 0) → False := m2y10 (v k 36 135) (v k 18 68) (eqAt k 6 135)

private theorem l1215 (k : Nat) : ((v k 36 136) = 2) → ((v k 36 135) ≠ 0) → ((v k 18 68) ≠ 0) → False := m2y20 (v k 36 135) (v k 18 68) (eqAt k 6 135)

private theorem l1219 (k : Nat) : ((v k 36 136) = 3) → ((v k 36 135) ≠ 0) → ((v k 18 68) ≠ 0) → False := m2y30 (v k 36 135) (v k 18 68) (eqAt k 6 135)

private theorem l1224 (k : Nat) : ((v k 36 137) = 1) → ((v k 36 136) ≠ 0) → False := money10 (v k 36 136) (eqAt k 6 136)

private theorem l1226 (k : Nat) : ((v k 36 137) = 2) → ((v k 36 136) ≠ 0) → False := money20 (v k 36 136) (eqAt k 6 136)

private theorem l1229 (k : Nat) : ((v k 36 137) = 3) → ((v k 36 136) ≠ 0) → False := money30 (v k 36 136) (eqAt k 6 136)

private theorem l1233 (k : Nat) : ((v k 48 180) = 0) → ((v k 24 90) = 0) → False := m23x01 (v k 48 179) (v k 24 90) (v k 16 60) (eqAt k 8 179)

private theorem l1252 (k : Nat) : ((v k 48 181) = 1) → ((v k 48 180) ≠ 0) → False := money10 (v k 48 180) (eqAt k 8 180)

private theorem l1254 (k : Nat) : ((v k 48 181) = 2) → ((v k 48 180) ≠ 0) → False := money20 (v k 48 180) (eqAt k 8 180)

private theorem l1255 (k : Nat) : ((v k 48 181) = 2) → ((v k 48 180) ≠ 1) → False := money21 (v k 48 180) (eqAt k 8 180)

private theorem l1257 (k : Nat) : ((v k 48 181) = 3) → ((v k 48 180) ≠ 0) → False := money30 (v k 48 180) (eqAt k 8 180)

private theorem l1259 (k : Nat) : ((v k 48 181) = 3) → ((v k 48 180) ≠ 2) → False := money32 (v k 48 180) (eqAt k 8 180)

private theorem l1261 (k : Nat) : ((v k 48 182) = 0) → ((v k 24 91) = 0) → False := m2x01 (v k 48 181) (v k 24 91) (eqAt k 8 181)

private theorem l1262 (k : Nat) : ((v k 48 182) = 1) → ((v k 48 181) = 1) → False := m2x10 (v k 48 181) (v k 24 91) (eqAt k 8 181)

private theorem l1273 (k : Nat) : ((v k 48 182) = 3) → ((v k 48 181) ≠ 2) → ((v k 24 91) ≠ 2) → False := m2y32 (v k 48 181) (v k 24 91) (eqAt k 8 181)

private theorem l1276 (k : Nat) : ((v k 54 204) = 0) → ((v k 18 68) = 0) → False := m23x02 (v k 54 203) (v k 27 102) (v k 18 68) (eqAt k 9 203)

private theorem l1294 (k : Nat) : ((v k 54 205) = 1) → ((v k 54 204) ≠ 0) → False := money10 (v k 54 204) (eqAt k 9 204)

private theorem l1296 (k : Nat) : ((v k 54 205) = 2) → ((v k 54 204) ≠ 0) → False := money20 (v k 54 204) (eqAt k 9 204)

private theorem l1297 (k : Nat) : ((v k 54 205) = 2) → ((v k 54 204) ≠ 1) → False := money21 (v k 54 204) (eqAt k 9 204)

private theorem l1299 (k : Nat) : ((v k 54 205) = 3) → ((v k 54 204) ≠ 0) → False := money30 (v k 54 204) (eqAt k 9 204)

private theorem l1302 (k : Nat) : ((v k 54 206) = 0) → ((v k 54 205) = 0) → False := m2x00 (v k 54 205) (v k 27 103) (eqAt k 9 205)

private theorem l1320 (k : Nat) : ((v k 54 207) = 1) → ((v k 54 206) ≠ 0) → ((v k 18 69) ≠ 0) → False := m3y10 (v k 54 206) (v k 18 69) (eqAt k 9 206)

private theorem l1323 (k : Nat) : ((v k 54 207) = 2) → ((v k 54 206) ≠ 0) → ((v k 18 69) ≠ 0) → False := m3y20 (v k 54 206) (v k 18 69) (eqAt k 9 206)

private theorem l1327 (k : Nat) : ((v k 54 207) = 3) → ((v k 54 206) ≠ 0) → ((v k 18 69) ≠ 0) → False := m3y30 (v k 54 206) (v k 18 69) (eqAt k 9 206)

private theorem l1331 (k : Nat) : ((v k 72 270) = 0) → ((v k 36 135) = 0) → False := m23x01 (v k 72 269) (v k 36 135) (v k 24 90) (eqAt k 12 269)

private theorem l1350 (k : Nat) : ((v k 72 271) = 1) → ((v k 72 270) ≠ 0) → False := money10 (v k 72 270) (eqAt k 12 270)

private theorem l1352 (k : Nat) : ((v k 72 271) = 2) → ((v k 72 270) ≠ 0) → False := money20 (v k 72 270) (eqAt k 12 270)

private theorem l1353 (k : Nat) : ((v k 72 271) = 2) → ((v k 72 270) ≠ 1) → False := money21 (v k 72 270) (eqAt k 12 270)

private theorem l1355 (k : Nat) : ((v k 72 271) = 3) → ((v k 72 270) ≠ 0) → False := money30 (v k 72 270) (eqAt k 12 270)

private theorem l1356 (k : Nat) : ((v k 72 271) = 3) → ((v k 72 270) ≠ 1) → False := money31 (v k 72 270) (eqAt k 12 270)

private theorem l1358 (k : Nat) : ((v k 72 272) = 0) → ((v k 72 271) = 0) → False := m2x00 (v k 72 271) (v k 36 136) (eqAt k 12 271)

private theorem l1359 (k : Nat) : ((v k 72 272) = 0) → ((v k 36 136) = 0) → False := m2x01 (v k 72 271) (v k 36 136) (eqAt k 12 271)

private theorem l1362 (k : Nat) : ((v k 72 272) = 1) → ((v k 72 271) ≠ 0) → ((v k 36 136) ≠ 0) → False := m2y10 (v k 72 271) (v k 36 136) (eqAt k 12 271)

private theorem l1365 (k : Nat) : ((v k 72 272) = 2) → ((v k 72 271) ≠ 0) → ((v k 36 136) ≠ 0) → False := m2y20 (v k 72 271) (v k 36 136) (eqAt k 12 271)

private theorem l1369 (k : Nat) : ((v k 72 272) = 3) → ((v k 72 271) ≠ 0) → ((v k 36 136) ≠ 0) → False := m2y30 (v k 72 271) (v k 36 136) (eqAt k 12 271)

private theorem l1373 (k : Nat) : ((v k 72 273) = 0) → ((v k 24 91) = 0) → False := m3x01 (v k 72 272) (v k 24 91) (eqAt k 12 272)

private theorem l1387 (k : Nat) : ((v k 72 274) = 0) → ((v k 36 137) = 0) → False := m2x01 (v k 72 273) (v k 36 137) (eqAt k 12 273)

private theorem l1402 (k : Nat) : ((v k 72 275) = 1) → ((v k 72 274) ≠ 0) → False := money10 (v k 72 274) (eqAt k 12 274)

private theorem l1404 (k : Nat) : ((v k 72 275) = 2) → ((v k 72 274) ≠ 0) → False := money20 (v k 72 274) (eqAt k 12 274)

private theorem l1407 (k : Nat) : ((v k 72 275) = 3) → ((v k 72 274) ≠ 0) → False := money30 (v k 72 274) (eqAt k 12 274)

private theorem l1410 (k : Nat) : ((v k 72 276) = 0) → ((v k 72 275) = 0) → False := m23x00 (v k 72 275) (v k 36 138) (v k 24 92) (eqAt k 12 275)

private theorem l1430 (k : Nat) : ((v k 108 407) = 1) → ((v k 108 406) ≠ 0) → False := money10 (v k 108 406) (eqAt k 18 406)

private theorem l1432 (k : Nat) : ((v k 108 407) = 2) → ((v k 108 406) ≠ 0) → False := money20 (v k 108 406) (eqAt k 18 406)

private theorem l1433 (k : Nat) : ((v k 108 407) = 2) → ((v k 108 406) ≠ 1) → False := money21 (v k 108 406) (eqAt k 18 406)

private theorem l1435 (k : Nat) : ((v k 108 407) = 3) → ((v k 108 406) ≠ 0) → False := money30 (v k 108 406) (eqAt k 18 406)

private theorem l1437 (k : Nat) : ((v k 108 407) = 3) → ((v k 108 406) ≠ 2) → False := money32 (v k 108 406) (eqAt k 18 406)

private theorem l1438 (k : Nat) : ((v k 108 408) = 0) → ((v k 108 407) = 0) → False := m23x00 (v k 108 407) (v k 54 204) (v k 36 136) (eqAt k 18 407)

private theorem l1440 (k : Nat) : ((v k 108 408) = 0) → ((v k 36 136) = 0) → False := m23x02 (v k 108 407) (v k 54 204) (v k 36 136) (eqAt k 18 407)

private theorem l1458 (k : Nat) : ((v k 108 409) = 1) → ((v k 108 408) ≠ 0) → False := money10 (v k 108 408) (eqAt k 18 408)

private theorem l1460 (k : Nat) : ((v k 108 409) = 2) → ((v k 108 408) ≠ 0) → False := money20 (v k 108 408) (eqAt k 18 408)

private theorem l1461 (k : Nat) : ((v k 108 409) = 2) → ((v k 108 408) ≠ 1) → False := money21 (v k 108 408) (eqAt k 18 408)

private theorem l1463 (k : Nat) : ((v k 108 409) = 3) → ((v k 108 408) ≠ 0) → False := money30 (v k 108 408) (eqAt k 18 408)

private theorem l1465 (k : Nat) : ((v k 108 409) = 3) → ((v k 108 408) ≠ 2) → False := money32 (v k 108 408) (eqAt k 18 408)

private theorem l1467 (k : Nat) : ((v k 108 411) = 0) → ((v k 36 137) = 0) → False := m3x01 (v k 108 410) (v k 36 137) (eqAt k 18 410)

private theorem l1484 (k : Nat) : ((v k 108 412) = 1) → ((v k 108 411) ≠ 0) → ((v k 54 206) ≠ 0) → False := m2y10 (v k 108 411) (v k 54 206) (eqAt k 18 411)

private theorem l1487 (k : Nat) : ((v k 108 412) = 2) → ((v k 108 411) ≠ 0) → ((v k 54 206) ≠ 0) → False := m2y20 (v k 108 411) (v k 54 206) (eqAt k 18 411)

private theorem l1491 (k : Nat) : ((v k 108 412) = 3) → ((v k 108 411) ≠ 0) → ((v k 54 206) ≠ 0) → False := m2y30 (v k 108 411) (v k 54 206) (eqAt k 18 411)

private theorem l1494 (k : Nat) : ((v k 108 413) = 0) → ((v k 108 412) = 0) → False := monex00 (v k 108 412) (eqAt k 18 412)

private theorem l1498 (k : Nat) : ((v k 108 413) = 2) → ((v k 108 412) ≠ 0) → False := money20 (v k 108 412) (eqAt k 18 412)

private theorem l1499 (k : Nat) : ((v k 108 413) = 2) → ((v k 108 412) ≠ 1) → False := money21 (v k 108 412) (eqAt k 18 412)

private theorem l1502 (k : Nat) : ((v k 108 413) = 3) → ((v k 108 412) ≠ 1) → False := money31 (v k 108 412) (eqAt k 18 412)

private theorem l1505 (k : Nat) : ((v k 108 414) = 0) → ((v k 54 207) = 0) → False := m23x01 (v k 108 413) (v k 54 207) (v k 36 138) (eqAt k 18 413)

private theorem l1524 (k : Nat) : ((v k 144 540) = 0) → ((v k 48 180) = 0) → False := m23x02 (v k 144 539) (v k 72 270) (v k 48 180) (eqAt k 24 539)

private theorem l1542 (k : Nat) : ((v k 144 541) = 1) → ((v k 144 540) ≠ 0) → False := money10 (v k 144 540) (eqAt k 24 540)

private theorem l1544 (k : Nat) : ((v k 144 541) = 2) → ((v k 144 540) ≠ 0) → False := money20 (v k 144 540) (eqAt k 24 540)

private theorem l1545 (k : Nat) : ((v k 144 541) = 2) → ((v k 144 540) ≠ 1) → False := money21 (v k 144 540) (eqAt k 24 540)

private theorem l1547 (k : Nat) : ((v k 144 541) = 3) → ((v k 144 540) ≠ 0) → False := money30 (v k 144 540) (eqAt k 24 540)

private theorem l1549 (k : Nat) : ((v k 144 541) = 3) → ((v k 144 540) ≠ 2) → False := money32 (v k 144 540) (eqAt k 24 540)

private theorem l1550 (k : Nat) : ((v k 144 543) = 0) → ((v k 144 542) = 0) → False := m3x00 (v k 144 542) (v k 48 181) (eqAt k 24 542)

private theorem l1551 (k : Nat) : ((v k 144 543) = 0) → ((v k 48 181) = 0) → False := m3x01 (v k 144 542) (v k 48 181) (eqAt k 24 542)

private theorem l1564 (k : Nat) : ((v k 144 544) = 0) → ((v k 144 543) = 0) → False := m2x00 (v k 144 543) (v k 72 272) (eqAt k 24 543)

private theorem l1565 (k : Nat) : ((v k 144 544) = 0) → ((v k 72 272) = 0) → False := m2x01 (v k 144 543) (v k 72 272) (eqAt k 24 543)

private theorem l1568 (k : Nat) : ((v k 144 544) = 1) → ((v k 144 543) ≠ 0) → ((v k 72 272) ≠ 0) → False := m2y10 (v k 144 543) (v k 72 272) (eqAt k 24 543)

private theorem l1571 (k : Nat) : ((v k 144 544) = 2) → ((v k 144 543) ≠ 0) → ((v k 72 272) ≠ 0) → False := m2y20 (v k 144 543) (v k 72 272) (eqAt k 24 543)

private theorem l1575 (k : Nat) : ((v k 144 544) = 3) → ((v k 144 543) ≠ 0) → ((v k 72 272) ≠ 0) → False := m2y30 (v k 144 543) (v k 72 272) (eqAt k 24 543)

private theorem l1578 (k : Nat) : ((v k 144 545) = 0) → ((v k 144 544) = 0) → False := monex00 (v k 144 544) (eqAt k 24 544)

private theorem l1580 (k : Nat) : ((v k 144 545) = 1) → ((v k 144 544) ≠ 0) → False := money10 (v k 144 544) (eqAt k 24 544)

private theorem l1582 (k : Nat) : ((v k 144 545) = 2) → ((v k 144 544) ≠ 0) → False := money20 (v k 144 544) (eqAt k 24 544)

private theorem l1585 (k : Nat) : ((v k 144 545) = 3) → ((v k 144 544) ≠ 0) → False := money30 (v k 144 544) (eqAt k 24 544)

private theorem l1597 (k : Nat) : ((v k 144 546) = 2) → ((v k 48 182) = 2) → False := m23x22 (v k 144 545) (v k 72 273) (v k 48 182) (eqAt k 24 545)

private theorem l1608 (k : Nat) : ((v k 162 613) = 1) → ((v k 162 612) ≠ 0) → False := money10 (v k 162 612) (eqAt k 27 612)

private theorem l1610 (k : Nat) : ((v k 162 613) = 2) → ((v k 162 612) ≠ 0) → False := money20 (v k 162 612) (eqAt k 27 612)

private theorem l1611 (k : Nat) : ((v k 162 613) = 2) → ((v k 162 612) ≠ 1) → False := money21 (v k 162 612) (eqAt k 27 612)

private theorem l1613 (k : Nat) : ((v k 162 613) = 3) → ((v k 162 612) ≠ 0) → False := money30 (v k 162 612) (eqAt k 27 612)

private theorem l1617 (k : Nat) : ((v k 216 812) = 0) → ((v k 108 406) = 0) → False := m2x01 (v k 216 811) (v k 108 406) (eqAt k 36 811)

private theorem l1631 (k : Nat) : ((v k 216 813) = 0) → ((v k 72 271) = 0) → False := m3x01 (v k 216 812) (v k 72 271) (eqAt k 36 812)

private theorem l1647 (k : Nat) : ((v k 216 814) = 1) → ((v k 108 407) = 1) → False := m2x11 (v k 216 813) (v k 108 407) (eqAt k 36 813)

private theorem l1648 (k : Nat) : ((v k 216 814) = 1) → ((v k 216 813) ≠ 0) → ((v k 108 407) ≠ 0) → False := m2y10 (v k 216 813) (v k 108 407) (eqAt k 36 813)

private theorem l1651 (k : Nat) : ((v k 216 814) = 2) → ((v k 216 813) ≠ 0) → ((v k 108 407) ≠ 0) → False := m2y20 (v k 216 813) (v k 108 407) (eqAt k 36 813)

private theorem l1655 (k : Nat) : ((v k 216 814) = 3) → ((v k 216 813) ≠ 0) → ((v k 108 407) ≠ 0) → False := m2y30 (v k 216 813) (v k 108 407) (eqAt k 36 813)

private theorem l1658 (k : Nat) : ((v k 216 815) = 0) → ((v k 216 814) = 0) → False := monex00 (v k 216 814) (eqAt k 36 814)

private theorem l1663 (k : Nat) : ((v k 216 815) = 2) → ((v k 216 814) ≠ 1) → False := money21 (v k 216 814) (eqAt k 36 814)

private theorem l1666 (k : Nat) : ((v k 216 815) = 3) → ((v k 216 814) ≠ 1) → False := money31 (v k 216 814) (eqAt k 36 814)

private theorem l1670 (k : Nat) : ((v k 216 817) = 1) → ((v k 216 816) ≠ 0) → False := money10 (v k 216 816) (eqAt k 36 816)

private theorem l1672 (k : Nat) : ((v k 216 817) = 2) → ((v k 216 816) ≠ 0) → False := money20 (v k 216 816) (eqAt k 36 816)

private theorem l1673 (k : Nat) : ((v k 216 817) = 2) → ((v k 216 816) ≠ 1) → False := money21 (v k 216 816) (eqAt k 36 816)

private theorem l1675 (k : Nat) : ((v k 216 817) = 3) → ((v k 216 816) ≠ 0) → False := money30 (v k 216 816) (eqAt k 36 816)

private theorem l1677 (k : Nat) : ((v k 216 817) = 3) → ((v k 216 816) ≠ 2) → False := money32 (v k 216 816) (eqAt k 36 816)

private theorem l1678 (k : Nat) : ((v k 216 818) = 0) → ((v k 216 817) = 0) → False := m2x00 (v k 216 817) (v k 108 409) (eqAt k 36 817)

private theorem l1686 (k : Nat) : ((v k 216 818) = 2) → ((v k 216 817) ≠ 1) → ((v k 108 409) ≠ 1) → False := m2y21 (v k 216 817) (v k 108 409) (eqAt k 36 817)

private theorem l1689 (k : Nat) : ((v k 216 818) = 3) → ((v k 216 817) ≠ 0) → ((v k 108 409) ≠ 0) → False := m2y30 (v k 216 817) (v k 108 409) (eqAt k 36 817)

private theorem l1690 (k : Nat) : ((v k 216 818) = 3) → ((v k 216 817) ≠ 1) → ((v k 108 409) ≠ 1) → False := m2y31 (v k 216 817) (v k 108 409) (eqAt k 36 817)

private theorem l1691 (k : Nat) : ((v k 216 818) = 3) → ((v k 216 817) ≠ 2) → ((v k 108 409) ≠ 2) → False := m2y32 (v k 216 817) (v k 108 409) (eqAt k 36 817)

private theorem l1696 (k : Nat) : ((v k 216 819) = 1) → ((v k 216 818) ≠ 0) → ((v k 72 273) ≠ 0) → False := m3y10 (v k 216 818) (v k 72 273) (eqAt k 36 818)

private theorem l1699 (k : Nat) : ((v k 216 819) = 2) → ((v k 216 818) ≠ 0) → ((v k 72 273) ≠ 0) → False := m3y20 (v k 216 818) (v k 72 273) (eqAt k 36 818)

private theorem l1703 (k : Nat) : ((v k 216 819) = 3) → ((v k 216 818) ≠ 0) → ((v k 72 273) ≠ 0) → False := m3y30 (v k 216 818) (v k 72 273) (eqAt k 36 818)

private theorem l1707 (k : Nat) : ((v k 216 825) = 0) → ((v k 72 275) = 0) → False := m3x01 (v k 216 824) (v k 72 275) (eqAt k 36 824)

private theorem l1724 (k : Nat) : ((v k 216 826) = 1) → ((v k 216 825) ≠ 0) → ((v k 108 413) ≠ 0) → False := m2y10 (v k 216 825) (v k 108 413) (eqAt k 36 825)

private theorem l1727 (k : Nat) : ((v k 216 826) = 2) → ((v k 216 825) ≠ 0) → ((v k 108 413) ≠ 0) → False := m2y20 (v k 216 825) (v k 108 413) (eqAt k 36 825)

private theorem l1731 (k : Nat) : ((v k 216 826) = 3) → ((v k 216 825) ≠ 0) → ((v k 108 413) ≠ 0) → False := m2y30 (v k 216 825) (v k 108 413) (eqAt k 36 825)

private theorem l1734 (k : Nat) : ((v k 216 827) = 0) → ((v k 216 826) = 0) → False := monex00 (v k 216 826) (eqAt k 36 826)

private theorem l1750 (k : Nat) : ((v k 216 828) = 1) → ((v k 216 827) ≠ 0) → ((v k 108 414) ≠ 0) → ((v k 72 276) ≠ 0) → False := m23y10 (v k 216 827) (v k 108 414) (v k 72 276) (eqAt k 36 827)

private theorem l1754 (k : Nat) : ((v k 216 828) = 2) → ((v k 216 827) ≠ 0) → ((v k 108 414) ≠ 0) → ((v k 72 276) ≠ 0) → False := m23y20 (v k 216 827) (v k 108 414) (v k 72 276) (eqAt k 36 827)

private theorem l1759 (k : Nat) : ((v k 216 828) = 3) → ((v k 216 827) ≠ 0) → ((v k 108 414) ≠ 0) → ((v k 72 276) ≠ 0) → False := m23y30 (v k 216 827) (v k 108 414) (v k 72 276) (eqAt k 36 827)

private theorem l1762 (k : Nat) : ((v k 216 829) = 0) → ((v k 216 828) = 0) → False := monex00 (v k 216 828) (eqAt k 36 828)

private theorem l1764 (k : Nat) : ((v k 216 829) = 1) → ((v k 216 828) ≠ 0) → False := money10 (v k 216 828) (eqAt k 36 828)

private theorem l1766 (k : Nat) : ((v k 216 829) = 2) → ((v k 216 828) ≠ 0) → False := money20 (v k 216 828) (eqAt k 36 828)

private theorem l1767 (k : Nat) : ((v k 216 829) = 2) → ((v k 216 828) ≠ 1) → False := money21 (v k 216 828) (eqAt k 36 828)

private theorem l1769 (k : Nat) : ((v k 216 829) = 3) → ((v k 216 828) ≠ 0) → False := money30 (v k 216 828) (eqAt k 36 828)

private theorem l1771 (k : Nat) : ((v k 216 829) = 3) → ((v k 216 828) ≠ 2) → False := money32 (v k 216 828) (eqAt k 36 828)

private theorem l1774 (k : Nat) : ((v k 324 1218) = 0) → ((v k 108 406) = 0) → False := m23x02 (v k 324 1217) (v k 162 609) (v k 108 406) (eqAt k 54 1217)

private theorem l1792 (k : Nat) : ((v k 324 1219) = 1) → ((v k 324 1218) ≠ 0) → False := money10 (v k 324 1218) (eqAt k 54 1218)

private theorem l1794 (k : Nat) : ((v k 324 1219) = 2) → ((v k 324 1218) ≠ 0) → False := money20 (v k 324 1218) (eqAt k 54 1218)

private theorem l1797 (k : Nat) : ((v k 324 1219) = 3) → ((v k 324 1218) ≠ 0) → False := money30 (v k 324 1218) (eqAt k 54 1218)

private theorem l1803 (k : Nat) : ((v k 324 1221) = 1) → ((v k 108 407) = 1) → False := m3x11 (v k 324 1220) (v k 108 407) (eqAt k 54 1220)

private theorem l1815 (k : Nat) : ((v k 324 1224) = 0) → ((v k 162 612) = 0) → False := m23x01 (v k 324 1223) (v k 162 612) (v k 108 408) (eqAt k 54 1223)

private theorem l1834 (k : Nat) : ((v k 324 1225) = 1) → ((v k 324 1224) ≠ 0) → False := money10 (v k 324 1224) (eqAt k 54 1224)

private theorem l1836 (k : Nat) : ((v k 324 1225) = 2) → ((v k 324 1224) ≠ 0) → False := money20 (v k 324 1224) (eqAt k 54 1224)

private theorem l1837 (k : Nat) : ((v k 324 1225) = 2) → ((v k 324 1224) ≠ 1) → False := money21 (v k 324 1224) (eqAt k 54 1224)

private theorem l1839 (k : Nat) : ((v k 324 1225) = 3) → ((v k 324 1224) ≠ 0) → False := money30 (v k 324 1224) (eqAt k 54 1224)

private theorem l1842 (k : Nat) : ((v k 324 1226) = 0) → ((v k 324 1225) = 0) → False := m2x00 (v k 324 1225) (v k 162 613) (eqAt k 54 1225)

private theorem l1843 (k : Nat) : ((v k 324 1226) = 0) → ((v k 162 613) = 0) → False := m2x01 (v k 324 1225) (v k 162 613) (eqAt k 54 1225)

private theorem l1857 (k : Nat) : ((v k 324 1227) = 0) → ((v k 108 409) = 0) → False := m3x01 (v k 324 1226) (v k 108 409) (eqAt k 54 1226)

private theorem l1872 (k : Nat) : ((v k 324 1236) = 0) → ((v k 108 412) = 0) → False := m23x02 (v k 324 1235) (v k 162 618) (v k 108 412) (eqAt k 54 1235)

private theorem l1890 (k : Nat) : ((v k 324 1237) = 1) → ((v k 324 1236) ≠ 0) → False := money10 (v k 324 1236) (eqAt k 54 1236)

private theorem l1892 (k : Nat) : ((v k 324 1237) = 2) → ((v k 324 1236) ≠ 0) → False := money20 (v k 324 1236) (eqAt k 54 1236)

private theorem l1895 (k : Nat) : ((v k 324 1237) = 3) → ((v k 324 1236) ≠ 0) → False := money30 (v k 324 1236) (eqAt k 54 1236)

private theorem l1897 (k : Nat) : ((v k 324 1237) = 3) → ((v k 324 1236) ≠ 2) → False := money32 (v k 324 1236) (eqAt k 54 1236)

private theorem l1898 (k : Nat) : ((v k 324 1238) = 0) → ((v k 324 1237) = 0) → False := m2x00 (v k 324 1237) (v k 162 619) (eqAt k 54 1237)

private theorem l1915 (k : Nat) : ((v k 324 1239) = 1) → ((v k 108 413) = 1) → False := m3x11 (v k 324 1238) (v k 108 413) (eqAt k 54 1238)

private theorem l1919 (k : Nat) : ((v k 324 1239) = 2) → ((v k 324 1238) ≠ 0) → ((v k 108 413) ≠ 0) → False := m3y20 (v k 324 1238) (v k 108 413) (eqAt k 54 1238)

private theorem l1923 (k : Nat) : ((v k 324 1239) = 3) → ((v k 324 1238) ≠ 0) → ((v k 108 413) ≠ 0) → False := m3y30 (v k 324 1238) (v k 108 413) (eqAt k 54 1238)

private theorem l1924 (k : Nat) : ((v k 324 1239) = 3) → ((v k 324 1238) ≠ 1) → ((v k 108 413) ≠ 1) → False := m3y31 (v k 324 1238) (v k 108 413) (eqAt k 54 1238)

private theorem l1925 (k : Nat) : ((v k 324 1239) = 3) → ((v k 324 1238) ≠ 2) → ((v k 108 413) ≠ 2) → False := m3y32 (v k 324 1238) (v k 108 413) (eqAt k 54 1238)

private theorem l1926 (k : Nat) : ((v k 324 1240) = 0) → ((v k 324 1239) = 0) → False := m2x00 (v k 324 1239) (v k 162 620) (eqAt k 54 1239)

private theorem l1942 (k : Nat) : ((v k 324 1241) = 1) → ((v k 324 1240) ≠ 0) → False := money10 (v k 324 1240) (eqAt k 54 1240)

private theorem l1944 (k : Nat) : ((v k 324 1241) = 2) → ((v k 324 1240) ≠ 0) → False := money20 (v k 324 1240) (eqAt k 54 1240)

private theorem l1947 (k : Nat) : ((v k 324 1241) = 3) → ((v k 324 1240) ≠ 0) → False := money30 (v k 324 1240) (eqAt k 54 1240)

private theorem l1950 (k : Nat) : ((v k 324 1242) = 0) → ((v k 324 1241) = 0) → False := m23x00 (v k 324 1241) (v k 162 621) (v k 108 414) (eqAt k 54 1241)

private theorem l1970 (k : Nat) : ((v k 324 1243) = 1) → ((v k 324 1242) ≠ 0) → False := money10 (v k 324 1242) (eqAt k 54 1242)

private theorem l1972 (k : Nat) : ((v k 324 1243) = 2) → ((v k 324 1242) ≠ 0) → False := money20 (v k 324 1242) (eqAt k 54 1242)

private theorem l1975 (k : Nat) : ((v k 324 1243) = 3) → ((v k 324 1242) ≠ 0) → False := money30 (v k 324 1242) (eqAt k 54 1242)

private theorem l1979 (k : Nat) : ((v k 432 1623) = 0) → ((v k 144 541) = 0) → False := m3x01 (v k 432 1622) (v k 144 541) (eqAt k 72 1622)

private theorem l1996 (k : Nat) : ((v k 432 1624) = 1) → ((v k 432 1623) ≠ 0) → ((v k 216 812) ≠ 0) → False := m2y10 (v k 432 1623) (v k 216 812) (eqAt k 72 1623)

private theorem l1999 (k : Nat) : ((v k 432 1624) = 2) → ((v k 432 1623) ≠ 0) → ((v k 216 812) ≠ 0) → False := m2y20 (v k 432 1623) (v k 216 812) (eqAt k 72 1623)

private theorem l2003 (k : Nat) : ((v k 432 1624) = 3) → ((v k 432 1623) ≠ 0) → ((v k 216 812) ≠ 0) → False := m2y30 (v k 432 1623) (v k 216 812) (eqAt k 72 1623)

private theorem l2006 (k : Nat) : ((v k 432 1625) = 0) → ((v k 432 1624) = 0) → False := monex00 (v k 432 1624) (eqAt k 72 1624)

private theorem l2022 (k : Nat) : ((v k 432 1626) = 1) → ((v k 432 1625) ≠ 0) → ((v k 216 813) ≠ 0) → ((v k 144 542) ≠ 0) → False := m23y10 (v k 432 1625) (v k 216 813) (v k 144 542) (eqAt k 72 1625)

private theorem l2026 (k : Nat) : ((v k 432 1626) = 2) → ((v k 432 1625) ≠ 0) → ((v k 216 813) ≠ 0) → ((v k 144 542) ≠ 0) → False := m23y20 (v k 432 1625) (v k 216 813) (v k 144 542) (eqAt k 72 1625)

private theorem l2031 (k : Nat) : ((v k 432 1626) = 3) → ((v k 432 1625) ≠ 0) → ((v k 216 813) ≠ 0) → ((v k 144 542) ≠ 0) → False := m23y30 (v k 432 1625) (v k 216 813) (v k 144 542) (eqAt k 72 1625)

private theorem l2034 (k : Nat) : ((v k 432 1627) = 0) → ((v k 432 1626) = 0) → False := monex00 (v k 432 1626) (eqAt k 72 1626)

private theorem l2038 (k : Nat) : ((v k 432 1627) = 2) → ((v k 432 1626) ≠ 0) → False := money20 (v k 432 1626) (eqAt k 72 1626)

private theorem l2039 (k : Nat) : ((v k 432 1627) = 2) → ((v k 432 1626) ≠ 1) → False := money21 (v k 432 1626) (eqAt k 72 1626)

private theorem l2041 (k : Nat) : ((v k 432 1627) = 3) → ((v k 432 1626) ≠ 0) → False := money30 (v k 432 1626) (eqAt k 72 1626)

private theorem l2043 (k : Nat) : ((v k 432 1627) = 3) → ((v k 432 1626) ≠ 2) → False := money32 (v k 432 1626) (eqAt k 72 1626)

private theorem l2045 (k : Nat) : ((v k 432 1628) = 0) → ((v k 216 814) = 0) → False := m2x01 (v k 432 1627) (v k 216 814) (eqAt k 72 1627)

private theorem l2046 (k : Nat) : ((v k 432 1628) = 1) → ((v k 432 1627) = 1) → False := m2x10 (v k 432 1627) (v k 216 814) (eqAt k 72 1627)

private theorem l2056 (k : Nat) : ((v k 432 1628) = 3) → ((v k 432 1627) ≠ 1) → ((v k 216 814) ≠ 1) → False := m2y31 (v k 432 1627) (v k 216 814) (eqAt k 72 1627)

private theorem l2057 (k : Nat) : ((v k 432 1628) = 3) → ((v k 432 1627) ≠ 2) → ((v k 216 814) ≠ 2) → False := m2y32 (v k 432 1627) (v k 216 814) (eqAt k 72 1627)

private theorem l2060 (k : Nat) : ((v k 432 1629) = 1) → ((v k 432 1628) = 1) → False := m3x10 (v k 432 1628) (v k 144 543) (eqAt k 72 1628)

private theorem l2062 (k : Nat) : ((v k 432 1629) = 1) → ((v k 432 1628) ≠ 0) → ((v k 144 543) ≠ 0) → False := m3y10 (v k 432 1628) (v k 144 543) (eqAt k 72 1628)

private theorem l2065 (k : Nat) : ((v k 432 1629) = 2) → ((v k 432 1628) ≠ 0) → ((v k 144 543) ≠ 0) → False := m3y20 (v k 432 1628) (v k 144 543) (eqAt k 72 1628)

private theorem l2069 (k : Nat) : ((v k 432 1629) = 3) → ((v k 432 1628) ≠ 0) → ((v k 144 543) ≠ 0) → False := m3y30 (v k 432 1628) (v k 144 543) (eqAt k 72 1628)

private theorem l2071 (k : Nat) : ((v k 432 1629) = 3) → ((v k 432 1628) ≠ 2) → ((v k 144 543) ≠ 2) → False := m3y32 (v k 432 1628) (v k 144 543) (eqAt k 72 1628)

private theorem l2072 (k : Nat) : ((v k 432 1630) = 0) → ((v k 432 1629) = 0) → False := m2x00 (v k 432 1629) (v k 216 815) (eqAt k 72 1629)

private theorem l2075 (k : Nat) : ((v k 432 1630) = 1) → ((v k 216 815) = 1) → False := m2x11 (v k 432 1629) (v k 216 815) (eqAt k 72 1629)

private theorem l2085 (k : Nat) : ((v k 432 1630) = 3) → ((v k 432 1629) ≠ 2) → ((v k 216 815) ≠ 2) → False := m2y32 (v k 432 1629) (v k 216 815) (eqAt k 72 1629)

private theorem l2087 (k : Nat) : ((v k 432 1632) = 0) → ((v k 216 816) = 0) → False := m23x01 (v k 432 1631) (v k 216 816) (v k 144 544) (eqAt k 72 1631)

private theorem l2106 (k : Nat) : ((v k 432 1633) = 1) → ((v k 432 1632) ≠ 0) → False := money10 (v k 432 1632) (eqAt k 72 1632)

private theorem l2108 (k : Nat) : ((v k 432 1633) = 2) → ((v k 432 1632) ≠ 0) → False := money20 (v k 432 1632) (eqAt k 72 1632)

private theorem l2111 (k : Nat) : ((v k 432 1633) = 3) → ((v k 432 1632) ≠ 0) → False := money30 (v k 432 1632) (eqAt k 72 1632)

private theorem l2114 (k : Nat) : ((v k 432 1634) = 0) → ((v k 432 1633) = 0) → False := m2x00 (v k 432 1633) (v k 216 817) (eqAt k 72 1633)

private theorem l2115 (k : Nat) : ((v k 432 1634) = 0) → ((v k 216 817) = 0) → False := m2x01 (v k 432 1633) (v k 216 817) (eqAt k 72 1633)

private theorem l2117 (k : Nat) : ((v k 432 1634) = 1) → ((v k 216 817) = 1) → False := m2x11 (v k 432 1633) (v k 216 817) (eqAt k 72 1633)

private theorem l2127 (k : Nat) : ((v k 432 1634) = 3) → ((v k 432 1633) ≠ 2) → ((v k 216 817) ≠ 2) → False := m2y32 (v k 432 1633) (v k 216 817) (eqAt k 72 1633)

private theorem l2129 (k : Nat) : ((v k 432 1635) = 0) → ((v k 144 545) = 0) → False := m3x01 (v k 432 1634) (v k 144 545) (eqAt k 72 1634)

private theorem l2132 (k : Nat) : ((v k 432 1635) = 1) → ((v k 432 1634) ≠ 0) → ((v k 144 545) ≠ 0) → False := m3y10 (v k 432 1634) (v k 144 545) (eqAt k 72 1634)

private theorem l2135 (k : Nat) : ((v k 432 1635) = 2) → ((v k 432 1634) ≠ 0) → ((v k 144 545) ≠ 0) → False := m3y20 (v k 432 1634) (v k 144 545) (eqAt k 72 1634)

private theorem l2139 (k : Nat) : ((v k 432 1635) = 3) → ((v k 432 1634) ≠ 0) → ((v k 144 545) ≠ 0) → False := m3y30 (v k 432 1634) (v k 144 545) (eqAt k 72 1634)

private theorem l2142 (k : Nat) : ((v k 432 1636) = 0) → ((v k 432 1635) = 0) → False := m2x00 (v k 432 1635) (v k 216 818) (eqAt k 72 1635)

private theorem l2145 (k : Nat) : ((v k 432 1636) = 1) → ((v k 216 818) = 1) → False := m2x11 (v k 432 1635) (v k 216 818) (eqAt k 72 1635)

private theorem l2146 (k : Nat) : ((v k 432 1636) = 1) → ((v k 432 1635) ≠ 0) → ((v k 216 818) ≠ 0) → False := m2y10 (v k 432 1635) (v k 216 818) (eqAt k 72 1635)

private theorem l2149 (k : Nat) : ((v k 432 1636) = 2) → ((v k 432 1635) ≠ 0) → ((v k 216 818) ≠ 0) → False := m2y20 (v k 432 1635) (v k 216 818) (eqAt k 72 1635)

private theorem l2153 (k : Nat) : ((v k 432 1636) = 3) → ((v k 432 1635) ≠ 0) → ((v k 216 818) ≠ 0) → False := m2y30 (v k 432 1635) (v k 216 818) (eqAt k 72 1635)

private theorem l2154 (k : Nat) : ((v k 432 1636) = 3) → ((v k 432 1635) ≠ 1) → ((v k 216 818) ≠ 1) → False := m2y31 (v k 432 1635) (v k 216 818) (eqAt k 72 1635)

private theorem l2155 (k : Nat) : ((v k 432 1636) = 3) → ((v k 432 1635) ≠ 2) → ((v k 216 818) ≠ 2) → False := m2y32 (v k 432 1635) (v k 216 818) (eqAt k 72 1635)

private theorem l2156 (k : Nat) : ((v k 432 1637) = 0) → ((v k 432 1636) = 0) → False := monex00 (v k 432 1636) (eqAt k 72 1636)

private theorem l2160 (k : Nat) : ((v k 432 1637) = 2) → ((v k 432 1636) ≠ 0) → False := money20 (v k 432 1636) (eqAt k 72 1636)

private theorem l2161 (k : Nat) : ((v k 432 1637) = 2) → ((v k 432 1636) ≠ 1) → False := money21 (v k 432 1636) (eqAt k 72 1636)

private theorem l2163 (k : Nat) : ((v k 432 1637) = 3) → ((v k 432 1636) ≠ 0) → False := money30 (v k 432 1636) (eqAt k 72 1636)

private theorem l2164 (k : Nat) : ((v k 432 1637) = 3) → ((v k 432 1636) ≠ 1) → False := money31 (v k 432 1636) (eqAt k 72 1636)

private theorem l2167 (k : Nat) : ((v k 432 1638) = 0) → ((v k 216 819) = 0) → False := m23x01 (v k 432 1637) (v k 216 819) (v k 144 546) (eqAt k 72 1637)

private theorem l2169 (k : Nat) : ((v k 432 1638) = 1) → ((v k 432 1637) = 1) → False := m23x10 (v k 432 1637) (v k 216 819) (v k 144 546) (eqAt k 72 1637)

private theorem l2183 (k : Nat) : ((v k 432 1638) = 3) → ((v k 432 1637) ≠ 2) → ((v k 216 819) ≠ 2) → ((v k 144 546) ≠ 2) → False := m23y32 (v k 432 1637) (v k 216 819) (v k 144 546) (eqAt k 72 1637)

private theorem l2185 (k : Nat) : ((v k 432 1656) = 0) → ((v k 216 828) = 0) → False := m23x01 (v k 432 1655) (v k 216 828) (v k 144 552) (eqAt k 72 1655)

private theorem l2204 (k : Nat) : ((v k 432 1657) = 1) → ((v k 432 1656) ≠ 0) → False := money10 (v k 432 1656) (eqAt k 72 1656)

private theorem l2206 (k : Nat) : ((v k 432 1657) = 2) → ((v k 432 1656) ≠ 0) → False := money20 (v k 432 1656) (eqAt k 72 1656)

private theorem l2207 (k : Nat) : ((v k 432 1657) = 2) → ((v k 432 1656) ≠ 1) → False := money21 (v k 432 1656) (eqAt k 72 1656)

private theorem l2209 (k : Nat) : ((v k 432 1657) = 3) → ((v k 432 1656) ≠ 0) → False := money30 (v k 432 1656) (eqAt k 72 1656)

private theorem l2211 (k : Nat) : ((v k 432 1657) = 3) → ((v k 432 1656) ≠ 2) → False := money32 (v k 432 1656) (eqAt k 72 1656)

private theorem l2212 (k : Nat) : ((v k 432 1658) = 0) → ((v k 432 1657) = 0) → False := m2x00 (v k 432 1657) (v k 216 829) (eqAt k 72 1657)

private theorem l2213 (k : Nat) : ((v k 432 1658) = 0) → ((v k 216 829) = 0) → False := m2x01 (v k 432 1657) (v k 216 829) (eqAt k 72 1657)

private theorem l2214 (k : Nat) : ((v k 432 1658) = 1) → ((v k 432 1657) = 1) → False := m2x10 (v k 432 1657) (v k 216 829) (eqAt k 72 1657)

private theorem l2215 (k : Nat) : ((v k 432 1658) = 1) → ((v k 216 829) = 1) → False := m2x11 (v k 432 1657) (v k 216 829) (eqAt k 72 1657)

private theorem l2225 (k : Nat) : ((v k 432 1658) = 3) → ((v k 432 1657) ≠ 2) → ((v k 216 829) ≠ 2) → False := m2y32 (v k 432 1657) (v k 216 829) (eqAt k 72 1657)

private theorem l2227 (k : Nat) : ((v k 648 2438) = 0) → ((v k 324 1219) = 0) → False := m2x01 (v k 648 2437) (v k 324 1219) (eqAt k 108 2437)

private theorem l2244 (k : Nat) : ((v k 648 2439) = 1) → ((v k 648 2438) ≠ 0) → ((v k 216 813) ≠ 0) → False := m3y10 (v k 648 2438) (v k 216 813) (eqAt k 108 2438)

private theorem l2247 (k : Nat) : ((v k 648 2439) = 2) → ((v k 648 2438) ≠ 0) → ((v k 216 813) ≠ 0) → False := m3y20 (v k 648 2438) (v k 216 813) (eqAt k 108 2438)

private theorem l2251 (k : Nat) : ((v k 648 2439) = 3) → ((v k 648 2438) ≠ 0) → ((v k 216 813) ≠ 0) → False := m3y30 (v k 648 2438) (v k 216 813) (eqAt k 108 2438)

private theorem l2252 (k : Nat) : ((v k 648 2439) = 3) → ((v k 648 2438) ≠ 1) → ((v k 216 813) ≠ 1) → False := m3y31 (v k 648 2438) (v k 216 813) (eqAt k 108 2438)

private theorem l2253 (k : Nat) : ((v k 648 2439) = 3) → ((v k 648 2438) ≠ 2) → ((v k 216 813) ≠ 2) → False := m3y32 (v k 648 2438) (v k 216 813) (eqAt k 108 2438)

private theorem l2254 (k : Nat) : ((v k 648 2440) = 0) → ((v k 648 2439) = 0) → False := m2x00 (v k 648 2439) (v k 324 1220) (eqAt k 108 2439)

private theorem l2270 (k : Nat) : ((v k 648 2441) = 1) → ((v k 648 2440) ≠ 0) → False := money10 (v k 648 2440) (eqAt k 108 2440)

private theorem l2272 (k : Nat) : ((v k 648 2441) = 2) → ((v k 648 2440) ≠ 0) → False := money20 (v k 648 2440) (eqAt k 108 2440)

private theorem l2275 (k : Nat) : ((v k 648 2441) = 3) → ((v k 648 2440) ≠ 0) → False := money30 (v k 648 2440) (eqAt k 108 2440)

private theorem l2280 (k : Nat) : ((v k 648 2442) = 0) → ((v k 216 814) = 0) → False := m23x02 (v k 648 2441) (v k 324 1221) (v k 216 814) (eqAt k 108 2441)

private theorem l2289 (k : Nat) : ((v k 648 2442) = 2) → ((v k 648 2441) ≠ 1) → ((v k 324 1221) ≠ 1) → ((v k 216 814) ≠ 1) → False := m23y21 (v k 648 2441) (v k 324 1221) (v k 216 814) (eqAt k 108 2441)

private theorem l2294 (k : Nat) : ((v k 648 2442) = 3) → ((v k 648 2441) ≠ 1) → ((v k 324 1221) ≠ 1) → ((v k 216 814) ≠ 1) → False := m23y31 (v k 648 2441) (v k 324 1221) (v k 216 814) (eqAt k 108 2441)

private theorem l2298 (k : Nat) : ((v k 648 2443) = 1) → ((v k 648 2442) ≠ 0) → False := money10 (v k 648 2442) (eqAt k 108 2442)

private theorem l2300 (k : Nat) : ((v k 648 2443) = 2) → ((v k 648 2442) ≠ 0) → False := money20 (v k 648 2442) (eqAt k 108 2442)

private theorem l2303 (k : Nat) : ((v k 648 2443) = 3) → ((v k 648 2442) ≠ 0) → False := money30 (v k 648 2442) (eqAt k 108 2442)

private theorem l2306 (k : Nat) : ((v k 648 2444) = 0) → ((v k 648 2443) = 0) → False := m2x00 (v k 648 2443) (v k 324 1222) (eqAt k 108 2443)

private theorem l2320 (k : Nat) : ((v k 648 2445) = 0) → ((v k 648 2444) = 0) → False := m3x00 (v k 648 2444) (v k 216 815) (eqAt k 108 2444)

private theorem l2321 (k : Nat) : ((v k 648 2445) = 0) → ((v k 216 815) = 0) → False := m3x01 (v k 648 2444) (v k 216 815) (eqAt k 108 2444)

private theorem l2323 (k : Nat) : ((v k 648 2445) = 1) → ((v k 216 815) = 1) → False := m3x11 (v k 648 2444) (v k 216 815) (eqAt k 108 2444)

private theorem l2327 (k : Nat) : ((v k 648 2445) = 2) → ((v k 648 2444) ≠ 0) → ((v k 216 815) ≠ 0) → False := m3y20 (v k 648 2444) (v k 216 815) (eqAt k 108 2444)

private theorem l2331 (k : Nat) : ((v k 648 2445) = 3) → ((v k 648 2444) ≠ 0) → ((v k 216 815) ≠ 0) → False := m3y30 (v k 648 2444) (v k 216 815) (eqAt k 108 2444)

private theorem l2336 (k : Nat) : ((v k 648 2448) = 0) → ((v k 216 816) = 0) → False := m23x02 (v k 648 2447) (v k 324 1224) (v k 216 816) (eqAt k 108 2447)

private theorem l2354 (k : Nat) : ((v k 648 2449) = 1) → ((v k 648 2448) ≠ 0) → False := money10 (v k 648 2448) (eqAt k 108 2448)

private theorem l2356 (k : Nat) : ((v k 648 2449) = 2) → ((v k 648 2448) ≠ 0) → False := money20 (v k 648 2448) (eqAt k 108 2448)

private theorem l2359 (k : Nat) : ((v k 648 2449) = 3) → ((v k 648 2448) ≠ 0) → False := money30 (v k 648 2448) (eqAt k 108 2448)

private theorem l2362 (k : Nat) : ((v k 648 2450) = 0) → ((v k 648 2449) = 0) → False := m2x00 (v k 648 2449) (v k 324 1225) (eqAt k 108 2449)

private theorem l2377 (k : Nat) : ((v k 648 2451) = 0) → ((v k 216 817) = 0) → False := m3x01 (v k 648 2450) (v k 216 817) (eqAt k 108 2450)

private theorem l2379 (k : Nat) : ((v k 648 2451) = 1) → ((v k 216 817) = 1) → False := m3x11 (v k 648 2450) (v k 216 817) (eqAt k 108 2450)

private theorem l2383 (k : Nat) : ((v k 648 2451) = 2) → ((v k 648 2450) ≠ 0) → ((v k 216 817) ≠ 0) → False := m3y20 (v k 648 2450) (v k 216 817) (eqAt k 108 2450)

private theorem l2387 (k : Nat) : ((v k 648 2451) = 3) → ((v k 648 2450) ≠ 0) → ((v k 216 817) ≠ 0) → False := m3y30 (v k 648 2450) (v k 216 817) (eqAt k 108 2450)

private theorem l2394 (k : Nat) : ((v k 648 2452) = 1) → ((v k 648 2451) ≠ 0) → ((v k 324 1226) ≠ 0) → False := m2y10 (v k 648 2451) (v k 324 1226) (eqAt k 108 2451)

private theorem l2397 (k : Nat) : ((v k 648 2452) = 2) → ((v k 648 2451) ≠ 0) → ((v k 324 1226) ≠ 0) → False := m2y20 (v k 648 2451) (v k 324 1226) (eqAt k 108 2451)

private theorem l2401 (k : Nat) : ((v k 648 2452) = 3) → ((v k 648 2451) ≠ 0) → ((v k 324 1226) ≠ 0) → False := m2y30 (v k 648 2451) (v k 324 1226) (eqAt k 108 2451)

private theorem l2404 (k : Nat) : ((v k 648 2453) = 0) → ((v k 648 2452) = 0) → False := monex00 (v k 648 2452) (eqAt k 108 2452)

private theorem l2409 (k : Nat) : ((v k 648 2453) = 2) → ((v k 648 2452) ≠ 1) → False := money21 (v k 648 2452) (eqAt k 108 2452)

private theorem l2412 (k : Nat) : ((v k 648 2453) = 3) → ((v k 648 2452) ≠ 1) → False := money31 (v k 648 2452) (eqAt k 108 2452)

private theorem l2414 (k : Nat) : ((v k 648 2454) = 0) → ((v k 648 2453) = 0) → False := m23x00 (v k 648 2453) (v k 324 1227) (v k 216 818) (eqAt k 108 2453)

private theorem l2416 (k : Nat) : ((v k 648 2454) = 0) → ((v k 216 818) = 0) → False := m23x02 (v k 648 2453) (v k 324 1227) (v k 216 818) (eqAt k 108 2453)

private theorem l2417 (k : Nat) : ((v k 648 2454) = 1) → ((v k 648 2453) = 1) → False := m23x10 (v k 648 2453) (v k 324 1227) (v k 216 818) (eqAt k 108 2453)

private theorem l2419 (k : Nat) : ((v k 648 2454) = 1) → ((v k 216 818) = 1) → False := m23x12 (v k 648 2453) (v k 324 1227) (v k 216 818) (eqAt k 108 2453)

private theorem l2424 (k : Nat) : ((v k 648 2454) = 2) → ((v k 648 2453) ≠ 0) → ((v k 324 1227) ≠ 0) → ((v k 216 818) ≠ 0) → False := m23y20 (v k 648 2453) (v k 324 1227) (v k 216 818) (eqAt k 108 2453)

private theorem l2429 (k : Nat) : ((v k 648 2454) = 3) → ((v k 648 2453) ≠ 0) → ((v k 324 1227) ≠ 0) → ((v k 216 818) ≠ 0) → False := m23y30 (v k 648 2453) (v k 324 1227) (v k 216 818) (eqAt k 108 2453)

private theorem l2432 (k : Nat) : ((v k 648 2455) = 0) → ((v k 648 2454) = 0) → False := monex00 (v k 648 2454) (eqAt k 108 2454)

private theorem l2437 (k : Nat) : ((v k 648 2455) = 2) → ((v k 648 2454) ≠ 1) → False := money21 (v k 648 2454) (eqAt k 108 2454)

private theorem l2440 (k : Nat) : ((v k 648 2455) = 3) → ((v k 648 2454) ≠ 1) → False := money31 (v k 648 2454) (eqAt k 108 2454)

private theorem l2444 (k : Nat) : ((v k 648 2456) = 1) → ((v k 648 2455) = 1) → False := m2x10 (v k 648 2455) (v k 324 1228) (eqAt k 108 2455)

private theorem l2457 (k : Nat) : ((v k 648 2457) = 0) → ((v k 216 819) = 0) → False := m3x01 (v k 648 2456) (v k 216 819) (eqAt k 108 2456)

private theorem l2464 (k : Nat) : ((v k 648 2457) = 2) → ((v k 648 2456) ≠ 1) → ((v k 216 819) ≠ 1) → False := m3y21 (v k 648 2456) (v k 216 819) (eqAt k 108 2456)

private theorem l2468 (k : Nat) : ((v k 648 2457) = 3) → ((v k 648 2456) ≠ 1) → ((v k 216 819) ≠ 1) → False := m3y31 (v k 648 2456) (v k 216 819) (eqAt k 108 2456)

private theorem l2471 (k : Nat) : ((v k 648 2482) = 0) → ((v k 324 1241) = 0) → False := m2x01 (v k 648 2481) (v k 324 1241) (eqAt k 108 2481)

private theorem l2486 (k : Nat) : ((v k 648 2483) = 1) → ((v k 648 2482) ≠ 0) → False := money10 (v k 648 2482) (eqAt k 108 2482)

private theorem l2488 (k : Nat) : ((v k 648 2483) = 2) → ((v k 648 2482) ≠ 0) → False := money20 (v k 648 2482) (eqAt k 108 2482)

private theorem l2491 (k : Nat) : ((v k 648 2483) = 3) → ((v k 648 2482) ≠ 0) → False := money30 (v k 648 2482) (eqAt k 108 2482)

private theorem l2493 (k : Nat) : ((v k 648 2483) = 3) → ((v k 648 2482) ≠ 2) → False := money32 (v k 648 2482) (eqAt k 108 2482)

private theorem l2494 (k : Nat) : ((v k 648 2484) = 0) → ((v k 648 2483) = 0) → False := m23x00 (v k 648 2483) (v k 324 1242) (v k 216 828) (eqAt k 108 2483)

private theorem l2495 (k : Nat) : ((v k 648 2484) = 0) → ((v k 324 1242) = 0) → False := m23x01 (v k 648 2483) (v k 324 1242) (v k 216 828) (eqAt k 108 2483)

private theorem l2514 (k : Nat) : ((v k 648 2485) = 1) → ((v k 648 2484) ≠ 0) → False := money10 (v k 648 2484) (eqAt k 108 2484)

private theorem l2516 (k : Nat) : ((v k 648 2485) = 2) → ((v k 648 2484) ≠ 0) → False := money20 (v k 648 2484) (eqAt k 108 2484)

private theorem l2519 (k : Nat) : ((v k 648 2485) = 3) → ((v k 648 2484) ≠ 0) → False := money30 (v k 648 2484) (eqAt k 108 2484)

private theorem l2521 (k : Nat) : ((v k 648 2485) = 3) → ((v k 648 2484) ≠ 2) → False := money32 (v k 648 2484) (eqAt k 108 2484)

private theorem l2522 (k : Nat) : ((v k 648 2486) = 0) → ((v k 648 2485) = 0) → False := m2x00 (v k 648 2485) (v k 324 1243) (eqAt k 108 2485)

private theorem l2523 (k : Nat) : ((v k 648 2486) = 0) → ((v k 324 1243) = 0) → False := m2x01 (v k 648 2485) (v k 324 1243) (eqAt k 108 2485)

private theorem l2530 (k : Nat) : ((v k 648 2486) = 2) → ((v k 648 2485) ≠ 1) → ((v k 324 1243) ≠ 1) → False := m2y21 (v k 648 2485) (v k 324 1243) (eqAt k 108 2485)

private theorem l2534 (k : Nat) : ((v k 648 2486) = 3) → ((v k 648 2485) ≠ 1) → ((v k 324 1243) ≠ 1) → False := m2y31 (v k 648 2485) (v k 324 1243) (eqAt k 108 2485)

private theorem l2537 (k : Nat) : ((v k 648 2487) = 0) → ((v k 216 829) = 0) → False := m3x01 (v k 648 2486) (v k 216 829) (eqAt k 108 2486)

private theorem l2538 (k : Nat) : ((v k 648 2487) = 1) → ((v k 648 2486) = 1) → False := m3x10 (v k 648 2486) (v k 216 829) (eqAt k 108 2486)

private theorem l2540 (k : Nat) : ((v k 648 2487) = 1) → ((v k 648 2486) ≠ 0) → ((v k 216 829) ≠ 0) → False := m3y10 (v k 648 2486) (v k 216 829) (eqAt k 108 2486)

private theorem l2543 (k : Nat) : ((v k 648 2487) = 2) → ((v k 648 2486) ≠ 0) → ((v k 216 829) ≠ 0) → False := m3y20 (v k 648 2486) (v k 216 829) (eqAt k 108 2486)

private theorem l2549 (k : Nat) : ((v k 648 2487) = 3) → ((v k 648 2486) ≠ 2) → ((v k 216 829) ≠ 2) → False := m3y32 (v k 648 2486) (v k 216 829) (eqAt k 108 2486)

private theorem l2551 (k : Nat) : ((v k 1296 4882) = 0) → ((v k 648 2441) = 0) → False := m2x01 (v k 1296 4881) (v k 648 2441) (eqAt k 216 4881)

private theorem l2566 (k : Nat) : ((v k 1296 4883) = 1) → ((v k 1296 4882) ≠ 0) → False := money10 (v k 1296 4882) (eqAt k 216 4882)

private theorem l2568 (k : Nat) : ((v k 1296 4883) = 2) → ((v k 1296 4882) ≠ 0) → False := money20 (v k 1296 4882) (eqAt k 216 4882)

private theorem l2571 (k : Nat) : ((v k 1296 4883) = 3) → ((v k 1296 4882) ≠ 0) → False := money30 (v k 1296 4882) (eqAt k 216 4882)

private theorem l2573 (k : Nat) : ((v k 1296 4883) = 3) → ((v k 1296 4882) ≠ 2) → False := money32 (v k 1296 4882) (eqAt k 216 4882)

private theorem l2574 (k : Nat) : ((v k 1296 4884) = 0) → ((v k 1296 4883) = 0) → False := m23x00 (v k 1296 4883) (v k 648 2442) (v k 432 1628) (eqAt k 216 4883)

private theorem l2578 (k : Nat) : ((v k 1296 4884) = 1) → ((v k 648 2442) = 1) → False := m23x11 (v k 1296 4883) (v k 648 2442) (v k 432 1628) (eqAt k 216 4883)

private theorem l2583 (k : Nat) : ((v k 1296 4884) = 2) → ((v k 432 1628) = 2) → False := m23x22 (v k 1296 4883) (v k 648 2442) (v k 432 1628) (eqAt k 216 4883)

private theorem l2593 (k : Nat) : ((v k 1296 4887) = 0) → ((v k 432 1629) = 0) → False := m3x01 (v k 1296 4886) (v k 432 1629) (eqAt k 216 4886)

private theorem l2610 (k : Nat) : ((v k 1296 4888) = 1) → ((v k 1296 4887) ≠ 0) → ((v k 648 2444) ≠ 0) → False := m2y10 (v k 1296 4887) (v k 648 2444) (eqAt k 216 4887)

private theorem l2613 (k : Nat) : ((v k 1296 4888) = 2) → ((v k 1296 4887) ≠ 0) → ((v k 648 2444) ≠ 0) → False := m2y20 (v k 1296 4887) (v k 648 2444) (eqAt k 216 4887)

private theorem l2617 (k : Nat) : ((v k 1296 4888) = 3) → ((v k 1296 4887) ≠ 0) → ((v k 648 2444) ≠ 0) → False := m2y30 (v k 1296 4887) (v k 648 2444) (eqAt k 216 4887)

private theorem l2620 (k : Nat) : ((v k 1296 4889) = 0) → ((v k 1296 4888) = 0) → False := monex00 (v k 1296 4888) (eqAt k 216 4888)

private theorem l2625 (k : Nat) : ((v k 1296 4889) = 2) → ((v k 1296 4888) ≠ 1) → False := money21 (v k 1296 4888) (eqAt k 216 4888)

private theorem l2627 (k : Nat) : ((v k 1296 4889) = 3) → ((v k 1296 4888) ≠ 0) → False := money30 (v k 1296 4888) (eqAt k 216 4888)

private theorem l2629 (k : Nat) : ((v k 1296 4889) = 3) → ((v k 1296 4888) ≠ 2) → False := money32 (v k 1296 4888) (eqAt k 216 4888)

private theorem l2631 (k : Nat) : ((v k 1296 4890) = 0) → ((v k 648 2445) = 0) → False := m23x01 (v k 1296 4889) (v k 648 2445) (v k 432 1630) (eqAt k 216 4889)

private theorem l2633 (k : Nat) : ((v k 1296 4890) = 1) → ((v k 1296 4889) = 1) → False := m23x10 (v k 1296 4889) (v k 648 2445) (v k 432 1630) (eqAt k 216 4889)

private theorem l2639 (k : Nat) : ((v k 1296 4890) = 2) → ((v k 432 1630) = 2) → False := m23x22 (v k 1296 4889) (v k 648 2445) (v k 432 1630) (eqAt k 216 4889)

private theorem l2649 (k : Nat) : ((v k 1296 4899) = 0) → ((v k 432 1633) = 0) → False := m3x01 (v k 1296 4898) (v k 432 1633) (eqAt k 216 4898)

private theorem l2666 (k : Nat) : ((v k 1296 4900) = 1) → ((v k 1296 4899) ≠ 0) → ((v k 648 2450) ≠ 0) → False := m2y10 (v k 1296 4899) (v k 648 2450) (eqAt k 216 4899)

private theorem l2669 (k : Nat) : ((v k 1296 4900) = 2) → ((v k 1296 4899) ≠ 0) → ((v k 648 2450) ≠ 0) → False := m2y20 (v k 1296 4899) (v k 648 2450) (eqAt k 216 4899)

private theorem l2673 (k : Nat) : ((v k 1296 4900) = 3) → ((v k 1296 4899) ≠ 0) → ((v k 648 2450) ≠ 0) → False := m2y30 (v k 1296 4899) (v k 648 2450) (eqAt k 216 4899)

private theorem l2676 (k : Nat) : ((v k 1296 4901) = 0) → ((v k 1296 4900) = 0) → False := monex00 (v k 1296 4900) (eqAt k 216 4900)

private theorem l2681 (k : Nat) : ((v k 1296 4901) = 2) → ((v k 1296 4900) ≠ 1) → False := money21 (v k 1296 4900) (eqAt k 216 4900)

private theorem l2683 (k : Nat) : ((v k 1296 4901) = 3) → ((v k 1296 4900) ≠ 0) → False := money30 (v k 1296 4900) (eqAt k 216 4900)

private theorem l2685 (k : Nat) : ((v k 1296 4901) = 3) → ((v k 1296 4900) ≠ 2) → False := money32 (v k 1296 4900) (eqAt k 216 4900)

private theorem l2687 (k : Nat) : ((v k 1296 4902) = 0) → ((v k 648 2451) = 0) → False := m23x01 (v k 1296 4901) (v k 648 2451) (v k 432 1634) (eqAt k 216 4901)

private theorem l2689 (k : Nat) : ((v k 1296 4902) = 1) → ((v k 1296 4901) = 1) → False := m23x10 (v k 1296 4901) (v k 648 2451) (v k 432 1634) (eqAt k 216 4901)

private theorem l2695 (k : Nat) : ((v k 1296 4902) = 2) → ((v k 432 1634) = 2) → False := m23x22 (v k 1296 4901) (v k 648 2451) (v k 432 1634) (eqAt k 216 4901)

private theorem l2705 (k : Nat) : ((v k 1296 4905) = 0) → ((v k 432 1635) = 0) → False := m3x01 (v k 1296 4904) (v k 432 1635) (eqAt k 216 4904)

private theorem l2722 (k : Nat) : ((v k 1296 4906) = 1) → ((v k 1296 4905) ≠ 0) → ((v k 648 2453) ≠ 0) → False := m2y10 (v k 1296 4905) (v k 648 2453) (eqAt k 216 4905)

private theorem l2725 (k : Nat) : ((v k 1296 4906) = 2) → ((v k 1296 4905) ≠ 0) → ((v k 648 2453) ≠ 0) → False := m2y20 (v k 1296 4905) (v k 648 2453) (eqAt k 216 4905)

private theorem l2729 (k : Nat) : ((v k 1296 4906) = 3) → ((v k 1296 4905) ≠ 0) → ((v k 648 2453) ≠ 0) → False := m2y30 (v k 1296 4905) (v k 648 2453) (eqAt k 216 4905)

private theorem l2732 (k : Nat) : ((v k 1296 4907) = 0) → ((v k 1296 4906) = 0) → False := monex00 (v k 1296 4906) (eqAt k 216 4906)

private theorem l2737 (k : Nat) : ((v k 1296 4907) = 2) → ((v k 1296 4906) ≠ 1) → False := money21 (v k 1296 4906) (eqAt k 216 4906)

private theorem l2739 (k : Nat) : ((v k 1296 4907) = 3) → ((v k 1296 4906) ≠ 0) → False := money30 (v k 1296 4906) (eqAt k 216 4906)

private theorem l2741 (k : Nat) : ((v k 1296 4907) = 3) → ((v k 1296 4906) ≠ 2) → False := money32 (v k 1296 4906) (eqAt k 216 4906)

private theorem l2743 (k : Nat) : ((v k 1296 4908) = 0) → ((v k 648 2454) = 0) → False := m23x01 (v k 1296 4907) (v k 648 2454) (v k 432 1636) (eqAt k 216 4907)

private theorem l2744 (k : Nat) : ((v k 1296 4908) = 0) → ((v k 432 1636) = 0) → False := m23x02 (v k 1296 4907) (v k 648 2454) (v k 432 1636) (eqAt k 216 4907)

private theorem l2745 (k : Nat) : ((v k 1296 4908) = 1) → ((v k 1296 4907) = 1) → False := m23x10 (v k 1296 4907) (v k 648 2454) (v k 432 1636) (eqAt k 216 4907)

private theorem l2751 (k : Nat) : ((v k 1296 4908) = 2) → ((v k 432 1636) = 2) → False := m23x22 (v k 1296 4907) (v k 648 2454) (v k 432 1636) (eqAt k 216 4907)

private theorem l2762 (k : Nat) : ((v k 1296 4909) = 1) → ((v k 1296 4908) ≠ 0) → False := money10 (v k 1296 4908) (eqAt k 216 4908)

private theorem l2764 (k : Nat) : ((v k 1296 4909) = 2) → ((v k 1296 4908) ≠ 0) → False := money20 (v k 1296 4908) (eqAt k 216 4908)

private theorem l2767 (k : Nat) : ((v k 1296 4909) = 3) → ((v k 1296 4908) ≠ 0) → False := money30 (v k 1296 4908) (eqAt k 216 4908)

private theorem l2770 (k : Nat) : ((v k 1296 4910) = 0) → ((v k 1296 4909) = 0) → False := m2x00 (v k 1296 4909) (v k 648 2455) (eqAt k 216 4909)

private theorem l2787 (k : Nat) : ((v k 1296 4911) = 1) → ((v k 432 1637) = 1) → False := m3x11 (v k 1296 4910) (v k 432 1637) (eqAt k 216 4910)

private theorem l2791 (k : Nat) : ((v k 1296 4911) = 2) → ((v k 1296 4910) ≠ 0) → ((v k 432 1637) ≠ 0) → False := m3y20 (v k 1296 4910) (v k 432 1637) (eqAt k 216 4910)

private theorem l2795 (k : Nat) : ((v k 1296 4911) = 3) → ((v k 1296 4910) ≠ 0) → ((v k 432 1637) ≠ 0) → False := m3y30 (v k 1296 4910) (v k 432 1637) (eqAt k 216 4910)

private theorem l2798 (k : Nat) : ((v k 1296 4912) = 0) → ((v k 1296 4911) = 0) → False := m2x00 (v k 1296 4911) (v k 648 2456) (eqAt k 216 4911)

private theorem l2814 (k : Nat) : ((v k 1296 4913) = 1) → ((v k 1296 4912) ≠ 0) → False := money10 (v k 1296 4912) (eqAt k 216 4912)

private theorem l2816 (k : Nat) : ((v k 1296 4913) = 2) → ((v k 1296 4912) ≠ 0) → False := money20 (v k 1296 4912) (eqAt k 216 4912)

private theorem l2819 (k : Nat) : ((v k 1296 4913) = 3) → ((v k 1296 4912) ≠ 0) → False := money30 (v k 1296 4912) (eqAt k 216 4912)

private theorem l2821 (k : Nat) : ((v k 1296 4913) = 3) → ((v k 1296 4912) ≠ 2) → False := money32 (v k 1296 4912) (eqAt k 216 4912)

private theorem l2822 (k : Nat) : ((v k 1296 4914) = 0) → ((v k 1296 4913) = 0) → False := m23x00 (v k 1296 4913) (v k 648 2457) (v k 432 1638) (eqAt k 216 4913)

private theorem l2826 (k : Nat) : ((v k 1296 4914) = 1) → ((v k 648 2457) = 1) → False := m23x11 (v k 1296 4913) (v k 648 2457) (v k 432 1638) (eqAt k 216 4913)

private theorem l2831 (k : Nat) : ((v k 1296 4914) = 2) → ((v k 432 1638) = 2) → False := m23x22 (v k 1296 4913) (v k 648 2457) (v k 432 1638) (eqAt k 216 4913)

private theorem l2841 (k : Nat) : ((v k 1296 4971) = 0) → ((v k 432 1657) = 0) → False := m3x01 (v k 1296 4970) (v k 432 1657) (eqAt k 216 4970)

private theorem l2857 (k : Nat) : ((v k 1296 4972) = 1) → ((v k 648 2486) = 1) → False := m2x11 (v k 1296 4971) (v k 648 2486) (eqAt k 216 4971)

private theorem l2858 (k : Nat) : ((v k 1296 4972) = 1) → ((v k 1296 4971) ≠ 0) → ((v k 648 2486) ≠ 0) → False := m2y10 (v k 1296 4971) (v k 648 2486) (eqAt k 216 4971)

private theorem l2861 (k : Nat) : ((v k 1296 4972) = 2) → ((v k 1296 4971) ≠ 0) → ((v k 648 2486) ≠ 0) → False := m2y20 (v k 1296 4971) (v k 648 2486) (eqAt k 216 4971)

private theorem l2865 (k : Nat) : ((v k 1296 4972) = 3) → ((v k 1296 4971) ≠ 0) → ((v k 648 2486) ≠ 0) → False := m2y30 (v k 1296 4971) (v k 648 2486) (eqAt k 216 4971)

private theorem l2868 (k : Nat) : ((v k 1296 4973) = 0) → ((v k 1296 4972) = 0) → False := monex00 (v k 1296 4972) (eqAt k 216 4972)

private theorem l2873 (k : Nat) : ((v k 1296 4973) = 2) → ((v k 1296 4972) ≠ 1) → False := money21 (v k 1296 4972) (eqAt k 216 4972)

private theorem l2875 (k : Nat) : ((v k 1296 4973) = 3) → ((v k 1296 4972) ≠ 0) → False := money30 (v k 1296 4972) (eqAt k 216 4972)

private theorem l2877 (k : Nat) : ((v k 1296 4973) = 3) → ((v k 1296 4972) ≠ 2) → False := money32 (v k 1296 4972) (eqAt k 216 4972)

private theorem l2879 (k : Nat) : ((v k 1296 4974) = 0) → ((v k 648 2487) = 0) → False := m23x01 (v k 1296 4973) (v k 648 2487) (v k 432 1658) (eqAt k 216 4973)

private theorem l2881 (k : Nat) : ((v k 1296 4974) = 1) → ((v k 1296 4973) = 1) → False := m23x10 (v k 1296 4973) (v k 648 2487) (v k 432 1658) (eqAt k 216 4973)

private theorem l2885 (k : Nat) : ((v k 1296 4974) = 2) → ((v k 1296 4973) = 2) → False := m23x20 (v k 1296 4973) (v k 648 2487) (v k 432 1658) (eqAt k 216 4973)

private theorem l2887 (k : Nat) : ((v k 1296 4974) = 2) → ((v k 432 1658) = 2) → False := m23x22 (v k 1296 4973) (v k 648 2487) (v k 432 1658) (eqAt k 216 4973)

private theorem l2888 (k : Nat) : ((v k 1296 4974) = 2) → ((v k 1296 4973) ≠ 0) → ((v k 648 2487) ≠ 0) → ((v k 432 1658) ≠ 0) → False := m23y20 (v k 1296 4973) (v k 648 2487) (v k 432 1658) (eqAt k 216 4973)

private theorem l2889 (k : Nat) : ((v k 1296 4974) = 2) → ((v k 1296 4973) ≠ 1) → ((v k 648 2487) ≠ 1) → ((v k 432 1658) ≠ 1) → False := m23y21 (v k 1296 4973) (v k 648 2487) (v k 432 1658) (eqAt k 216 4973)

private theorem l2896 (k : Nat) (h : Excluded k) : ((v k 1296 4884) = 3) → False := h.1

private theorem l2897 (k : Nat) (h : Excluded k) : ((v k 1296 4890) = 3) → False := h.2.1

private theorem l2898 (k : Nat) (h : Excluded k) : ((v k 1296 4902) = 3) → False := h.2.2.1

private theorem l2899 (k : Nat) (h : Excluded k) : ((v k 1296 4908) = 3) → False := h.2.2.2.1

private theorem l2900 (k : Nat) (h : Excluded k) : ((v k 1296 4914) = 3) → False := h.2.2.2.2.1

private theorem l2901 (k : Nat) (h : Excluded k) : ((v k 1296 4974) = 3) → False := h.2.2.2.2.2

private theorem l2902 (k : Nat) : ((v k 1296 4973) = 3) → False := by
    intro a0
    have s2875 : (v k 1296 4972) = 0 := Classical.byContradiction (fun hw => l2875 k a0 hw)
    have s2877 : (v k 1296 4972) = 2 := Classical.byContradiction (fun hw => l2877 k a0 hw)
    exact l1165 k s2875 s2877

private theorem l2905 (k : Nat) : ((v k 1296 4913) = 3) → False := by
    intro a0
    have s2819 : (v k 1296 4912) = 0 := Classical.byContradiction (fun hw => l2819 k a0 hw)
    have s2821 : (v k 1296 4912) = 2 := Classical.byContradiction (fun hw => l2821 k a0 hw)
    exact l1130 k s2819 s2821

private theorem l2907 (k : Nat) : ((v k 432 1636) ≠ 0) → ((v k 432 1637) ≠ 1) → ((v k 432 1637) ≠ 0) → False := by
    intro a0 a1 a2
    have s2160 : (v k 432 1637) ≠ 2 := (fun hw => l2160 k hw a0)
    have s2163 : (v k 432 1637) ≠ 3 := (fun hw => l2163 k hw a0)
    exact l743 k a2 a1 s2160 s2163

private theorem l2908 (k : Nat) : ((v k 432 1637) ≠ 1) → ((v k 432 1637) ≠ 0) → False := by
    intro a0 a1
    have s2907 : (v k 432 1636) = 0 := Classical.byContradiction (fun hw => l2907 k hw a0 a1)
    have s737 : (v k 432 1636) ≠ 1 := (fun hw => l737 k s2907 hw)
    have s2161 : (v k 432 1637) ≠ 2 := (fun hw => l2161 k hw s737)
    have s2164 : (v k 432 1637) ≠ 3 := (fun hw => l2164 k hw s737)
    exact l743 k a1 a0 s2161 s2164

private theorem l2910 (k : Nat) : ((v k 1296 4907) = 3) → False := by
    intro a0
    have s2739 : (v k 1296 4906) = 0 := Classical.byContradiction (fun hw => l2739 k a0 hw)
    have s2741 : (v k 1296 4906) = 2 := Classical.byContradiction (fun hw => l2741 k a0 hw)
    exact l1088 k s2739 s2741

private theorem l2911 (k : Nat) : ((v k 432 1635) ≠ 0) → ((v k 216 818) ≠ 0) → ((v k 432 1636) ≠ 1) → ((v k 432 1636) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2149 : (v k 432 1636) ≠ 2 := (fun hw => l2149 k hw a0 a1)
    have s2153 : (v k 432 1636) ≠ 3 := (fun hw => l2153 k hw a0 a1)
    exact l736 k a3 a2 s2149 s2153

private theorem l2912 (k : Nat) (h : Excluded k) : ((v k 648 2454) = 0) → ((v k 1296 4908) ≠ 0) → ((v k 432 1636) ≠ 1) → ((v k 432 1636) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2910 : (v k 1296 4907) ≠ 3 := (fun hw => l2910 k hw)
    have s2899 : (v k 1296 4908) ≠ 3 := (fun hw => l2899 k h hw)
    have s2414 : (v k 648 2453) ≠ 0 := (fun hw => l2414 k a0 hw)
    have s2416 : (v k 216 818) ≠ 0 := (fun hw => l2416 k a0 hw)
    have s2911 : (v k 432 1635) = 0 := Classical.byContradiction (fun hw => l2911 k hw s2416 a2 a3)
    have s730 : (v k 432 1635) ≠ 1 := (fun hw => l730 k s2911 hw)
    have s731 : (v k 432 1635) ≠ 2 := (fun hw => l731 k s2911 hw)
    have s2705 : (v k 1296 4905) ≠ 0 := (fun hw => l2705 k hw s2911)
    have s2722 : (v k 1296 4906) ≠ 1 := (fun hw => l2722 k hw s2705 s2414)
    have s2725 : (v k 1296 4906) ≠ 2 := (fun hw => l2725 k hw s2705 s2414)
    have s2729 : (v k 1296 4906) ≠ 3 := (fun hw => l2729 k hw s2705 s2414)
    have s2737 : (v k 1296 4907) ≠ 2 := (fun hw => l2737 k hw s2722)
    have s1086 : (v k 1296 4906) = 0 := Classical.byContradiction (fun hw => l1086 k hw s2722 s2725 s2729)
    have s2732 : (v k 1296 4907) ≠ 0 := (fun hw => l2732 k hw s1086)
    have s1093 : (v k 1296 4907) = 1 := Classical.byContradiction (fun hw => l1093 k s2732 hw s2737 s2910)
    have s2745 : (v k 1296 4908) ≠ 1 := (fun hw => l2745 k hw s1093)
    have s1100 : (v k 1296 4908) = 2 := Classical.byContradiction (fun hw => l1100 k a1 s2745 hw s2899)
    have s2751 : (v k 432 1636) ≠ 2 := (fun hw => l2751 k s1100 hw)
    have s736 : (v k 432 1636) = 3 := Classical.byContradiction (fun hw => l736 k a3 a2 s2751 hw)
    have s2154 : (v k 216 818) = 1 := Classical.byContradiction (fun hw => l2154 k s736 s730 hw)
    have s2155 : (v k 216 818) = 2 := Classical.byContradiction (fun hw => l2155 k s736 s731 hw)
    exact l439 k s2154 s2155

private theorem l2914 (k : Nat) : ((v k 1296 4901) = 3) → False := by
    intro a0
    have s2683 : (v k 1296 4900) = 0 := Classical.byContradiction (fun hw => l2683 k a0 hw)
    have s2685 : (v k 1296 4900) = 2 := Classical.byContradiction (fun hw => l2685 k a0 hw)
    exact l1053 k s2683 s2685

private theorem l2923 (k : Nat) (h : Excluded k) : ((v k 216 817) = 1) → ((v k 1296 4902) ≠ 2) → ((v k 648 2451) ≠ 1) → False := by
    intro a0 a1 a2
    have s2914 : (v k 1296 4901) ≠ 3 := (fun hw => l2914 k hw)
    have s2898 : (v k 1296 4902) ≠ 3 := (fun hw => l2898 k h hw)
    have s429 : (v k 216 817) ≠ 0 := (fun hw => l429 k hw a0)
    have s1670 : (v k 216 816) = 0 := Classical.byContradiction (fun hw => l1670 k a0 hw)
    have s2087 : (v k 432 1632) ≠ 0 := (fun hw => l2087 k hw s1670)
    have s2336 : (v k 648 2448) ≠ 0 := (fun hw => l2336 k hw s1670)
    have s2106 : (v k 432 1633) ≠ 1 := (fun hw => l2106 k hw s2087)
    have s2108 : (v k 432 1633) ≠ 2 := (fun hw => l2108 k hw s2087)
    have s2111 : (v k 432 1633) ≠ 3 := (fun hw => l2111 k hw s2087)
    have s2354 : (v k 648 2449) ≠ 1 := (fun hw => l2354 k hw s2336)
    have s2356 : (v k 648 2449) ≠ 2 := (fun hw => l2356 k hw s2336)
    have s2359 : (v k 648 2449) ≠ 3 := (fun hw => l2359 k hw s2336)
    have s715 : (v k 432 1633) = 0 := Classical.byContradiction (fun hw => l715 k hw s2106 s2108 s2111)
    have s862 : (v k 648 2449) = 0 := Classical.byContradiction (fun hw => l862 k hw s2354 s2356 s2359)
    have s2649 : (v k 1296 4899) ≠ 0 := (fun hw => l2649 k hw s715)
    have s2362 : (v k 648 2450) ≠ 0 := (fun hw => l2362 k hw s862)
    have s2666 : (v k 1296 4900) ≠ 1 := (fun hw => l2666 k hw s2649 s2362)
    have s2669 : (v k 1296 4900) ≠ 2 := (fun hw => l2669 k hw s2649 s2362)
    have s2673 : (v k 1296 4900) ≠ 3 := (fun hw => l2673 k hw s2649 s2362)
    have s2383 : (v k 648 2451) ≠ 2 := (fun hw => l2383 k hw s2362 s429)
    have s2387 : (v k 648 2451) ≠ 3 := (fun hw => l2387 k hw s2362 s429)
    have s2681 : (v k 1296 4901) ≠ 2 := (fun hw => l2681 k hw s2666)
    have s1051 : (v k 1296 4900) = 0 := Classical.byContradiction (fun hw => l1051 k hw s2666 s2669 s2673)
    have s876 : (v k 648 2451) = 0 := Classical.byContradiction (fun hw => l876 k hw a2 s2383 s2387)
    have s2676 : (v k 1296 4901) ≠ 0 := (fun hw => l2676 k hw s1051)
    have s2687 : (v k 1296 4902) ≠ 0 := (fun hw => l2687 k hw s876)
    have s1058 : (v k 1296 4901) = 1 := Classical.byContradiction (fun hw => l1058 k s2676 hw s2681 s2914)
    have s1065 : (v k 1296 4902) = 1 := Classical.byContradiction (fun hw => l1065 k s2687 hw a1 s2898)
    exact l2689 k s1065 s1058

private theorem l2925 (k : Nat) : ((v k 108 409) = 1) → ((v k 216 818) = 3) → False := by
    intro a0 a1
    have s233 : (v k 108 409) ≠ 0 := (fun hw => l233 k hw a0)
    have s236 : (v k 108 409) ≠ 2 := (fun hw => l236 k a0 hw)
    have s1689 : (v k 216 817) = 0 := Classical.byContradiction (fun hw => l1689 k a1 hw s233)
    have s1691 : (v k 216 817) = 2 := Classical.byContradiction (fun hw => l1691 k a1 hw s236)
    exact l430 k s1689 s1691

private theorem l2926 (k : Nat) : ((v k 108 409) ≠ 1) → ((v k 216 818) = 3) → False := by
    intro a0 a1
    have s1690 : (v k 216 817) = 1 := Classical.byContradiction (fun hw => l1690 k a1 hw a0)
    have s429 : (v k 216 817) ≠ 0 := (fun hw => l429 k hw s1690)
    have s432 : (v k 216 817) ≠ 2 := (fun hw => l432 k s1690 hw)
    have s1689 : (v k 108 409) = 0 := Classical.byContradiction (fun hw => l1689 k a1 s429 hw)
    have s1691 : (v k 108 409) = 2 := Classical.byContradiction (fun hw => l1691 k a1 s432 hw)
    exact l234 k s1689 s1691

private theorem l2927 (k : Nat) : ((v k 216 818) = 3) → False := by
    intro a0
    have s2925 : (v k 108 409) ≠ 1 := (fun hw => l2925 k hw a0)
    exact l2926 k s2925 a0

private theorem l2928 (k : Nat) (h : Excluded k) : ((v k 216 817) = 1) → False := by
    intro a0
    have s432 : (v k 216 817) ≠ 2 := (fun hw => l432 k a0 hw)
    have s1670 : (v k 216 816) = 0 := Classical.byContradiction (fun hw => l1670 k a0 hw)
    have s2117 : (v k 432 1634) ≠ 1 := (fun hw => l2117 k hw a0)
    have s2379 : (v k 648 2451) ≠ 1 := (fun hw => l2379 k hw a0)
    have s2923 : (v k 1296 4902) = 2 := Classical.byContradiction (fun hw => l2923 k h a0 hw s2379)
    have s2087 : (v k 432 1632) ≠ 0 := (fun hw => l2087 k hw s1670)
    have s2695 : (v k 432 1634) ≠ 2 := (fun hw => l2695 k s2923 hw)
    have s2106 : (v k 432 1633) ≠ 1 := (fun hw => l2106 k hw s2087)
    have s2108 : (v k 432 1633) ≠ 2 := (fun hw => l2108 k hw s2087)
    have s2111 : (v k 432 1633) ≠ 3 := (fun hw => l2111 k hw s2087)
    have s2127 : (v k 432 1634) ≠ 3 := (fun hw => l2127 k hw s2108 s432)
    have s715 : (v k 432 1633) = 0 := Classical.byContradiction (fun hw => l715 k hw s2106 s2108 s2111)
    have s722 : (v k 432 1634) = 0 := Classical.byContradiction (fun hw => l722 k hw s2117 s2695 s2127)
    exact l2114 k s722 s715

private theorem l2929 (k : Nat) : ((v k 216 817) = 3) → False := by
    intro a0
    have s1675 : (v k 216 816) = 0 := Classical.byContradiction (fun hw => l1675 k a0 hw)
    have s1677 : (v k 216 816) = 2 := Classical.byContradiction (fun hw => l1677 k a0 hw)
    exact l423 k s1675 s1677

private theorem l2930 (k : Nat) : ((v k 216 817) = 2) → False := by
    intro a0
    have s1672 : (v k 216 816) = 0 := Classical.byContradiction (fun hw => l1672 k a0 hw)
    have s1673 : (v k 216 816) = 1 := Classical.byContradiction (fun hw => l1673 k a0 hw)
    exact l422 k s1672 s1673

private theorem l2931 (k : Nat) (h : Excluded k) : ((v k 216 817) ≠ 0) → False := by
    intro a0
    have s2930 : (v k 216 817) ≠ 2 := (fun hw => l2930 k hw)
    have s2928 : (v k 216 817) ≠ 1 := (fun hw => l2928 k h hw)
    have s2929 : (v k 216 817) ≠ 3 := (fun hw => l2929 k hw)
    exact l428 k a0 s2928 s2930 s2929

private theorem l2933 (k : Nat) (h : Excluded k) : ((v k 216 818) = 0) → False := by
    intro a0
    have s2931 : (v k 216 817) = 0 := Classical.byContradiction (fun hw => l2931 k h hw)
    exact l1678 k a0 s2931

private theorem l2934 (k : Nat) (h : Excluded k) : ((v k 432 1634) = 0) → False := by
    intro a0
    have s2931 : (v k 216 817) = 0 := Classical.byContradiction (fun hw => l2931 k h hw)
    exact l2115 k a0 s2931

private theorem l2935 (k : Nat) (h : Excluded k) : ((v k 648 2451) = 0) → False := by
    intro a0
    have s2931 : (v k 216 817) = 0 := Classical.byContradiction (fun hw => l2931 k h hw)
    exact l2377 k a0 s2931

private theorem l2938 (k : Nat) : ((v k 1296 4889) = 3) → False := by
    intro a0
    have s2627 : (v k 1296 4888) = 0 := Classical.byContradiction (fun hw => l2627 k a0 hw)
    have s2629 : (v k 1296 4888) = 2 := Classical.byContradiction (fun hw => l2629 k a0 hw)
    exact l1018 k s2627 s2629

private theorem l2941 (k : Nat) : ((v k 1296 4883) = 3) → False := by
    intro a0
    have s2571 : (v k 1296 4882) = 0 := Classical.byContradiction (fun hw => l2571 k a0 hw)
    have s2573 : (v k 1296 4882) = 2 := Classical.byContradiction (fun hw => l2573 k a0 hw)
    exact l983 k s2571 s2573

private theorem l2943 (k : Nat) : ((v k 648 2485) = 3) → False := by
    intro a0
    have s2519 : (v k 648 2484) = 0 := Classical.byContradiction (fun hw => l2519 k a0 hw)
    have s2521 : (v k 648 2484) = 2 := Classical.byContradiction (fun hw => l2521 k a0 hw)
    exact l948 k s2519 s2521

private theorem l2944 (k : Nat) : ((v k 324 1242) ≠ 0) → ((v k 324 1243) ≠ 0) → False := by
    intro a0 a1
    have s1970 : (v k 324 1243) ≠ 1 := (fun hw => l1970 k hw a0)
    have s1972 : (v k 324 1243) ≠ 2 := (fun hw => l1972 k hw a0)
    have s1975 : (v k 324 1243) ≠ 3 := (fun hw => l1975 k hw a0)
    exact l631 k a1 s1970 s1972 s1975

private theorem l2945 (k : Nat) : ((v k 648 2486) = 0) → False := by
    intro a0
    have s2943 : (v k 648 2485) ≠ 3 := (fun hw => l2943 k hw)
    have s2522 : (v k 648 2485) ≠ 0 := (fun hw => l2522 k a0 hw)
    have s2523 : (v k 324 1243) ≠ 0 := (fun hw => l2523 k a0 hw)
    have s2944 : (v k 324 1242) = 0 := Classical.byContradiction (fun hw => l2944 k hw s2523)
    have s2495 : (v k 648 2484) ≠ 0 := (fun hw => l2495 k hw s2944)
    have s2514 : (v k 648 2485) ≠ 1 := (fun hw => l2514 k hw s2495)
    have s2516 : (v k 648 2485) ≠ 2 := (fun hw => l2516 k hw s2495)
    exact l953 k s2522 s2514 s2516 s2943

private theorem l2946 (k : Nat) : ((v k 648 2483) = 3) → False := by
    intro a0
    have s2491 : (v k 648 2482) = 0 := Classical.byContradiction (fun hw => l2491 k a0 hw)
    have s2493 : (v k 648 2482) = 2 := Classical.byContradiction (fun hw => l2493 k a0 hw)
    exact l934 k s2491 s2493

private theorem l2947 (k : Nat) : ((v k 648 2438) = 2) → ((v k 648 2439) = 3) → False := by
    intro a0 a1
    have s794 : (v k 648 2438) ≠ 0 := (fun hw => l794 k hw a0)
    have s796 : (v k 648 2438) ≠ 1 := (fun hw => l796 k hw a0)
    have s2251 : (v k 216 813) = 0 := Classical.byContradiction (fun hw => l2251 k a1 s794 hw)
    have s2252 : (v k 216 813) = 1 := Classical.byContradiction (fun hw => l2252 k a1 s796 hw)
    exact l401 k s2251 s2252

private theorem l2948 (k : Nat) : ((v k 648 2438) ≠ 2) → ((v k 648 2439) = 3) → False := by
    intro a0 a1
    have s2253 : (v k 216 813) = 2 := Classical.byContradiction (fun hw => l2253 k a1 a0 hw)
    have s402 : (v k 216 813) ≠ 0 := (fun hw => l402 k hw s2253)
    have s404 : (v k 216 813) ≠ 1 := (fun hw => l404 k hw s2253)
    have s2251 : (v k 648 2438) = 0 := Classical.byContradiction (fun hw => l2251 k a1 hw s402)
    have s2252 : (v k 648 2438) = 1 := Classical.byContradiction (fun hw => l2252 k a1 hw s404)
    exact l793 k s2251 s2252

private theorem l2949 (k : Nat) : ((v k 648 2439) = 3) → False := by
    intro a0
    have s2947 : (v k 648 2438) ≠ 2 := (fun hw => l2947 k hw a0)
    exact l2948 k s2947 a0

private theorem l2950 (k : Nat) : ((v k 432 1657) = 2) → False := by
    intro a0
    have s2206 : (v k 432 1656) = 0 := Classical.byContradiction (fun hw => l2206 k a0 hw)
    have s2207 : (v k 432 1656) = 1 := Classical.byContradiction (fun hw => l2207 k a0 hw)
    exact l765 k s2206 s2207

private theorem l2951 (k : Nat) : ((v k 432 1657) = 3) → False := by
    intro a0
    have s2209 : (v k 432 1656) = 0 := Classical.byContradiction (fun hw => l2209 k a0 hw)
    have s2211 : (v k 432 1656) = 2 := Classical.byContradiction (fun hw => l2211 k a0 hw)
    exact l766 k s2209 s2211

private theorem l2952 (k : Nat) : ((v k 432 1657) = 1) → ((v k 1296 4973) ≠ 1) → ((v k 1296 4974) = 2) → False := by
    intro a0 a1 a2
    have s2945 : (v k 648 2486) ≠ 0 := (fun hw => l2945 k hw)
    have s2950 : (v k 432 1657) ≠ 2 := (fun hw => l2950 k hw)
    have s2887 : (v k 432 1658) ≠ 2 := (fun hw => l2887 k a2 hw)
    have s2204 : (v k 432 1656) = 0 := Classical.byContradiction (fun hw => l2204 k a0 hw)
    have s2214 : (v k 432 1658) ≠ 1 := (fun hw => l2214 k hw a0)
    have s2185 : (v k 216 828) ≠ 0 := (fun hw => l2185 k s2204 hw)
    have s2889 : (v k 648 2487) = 1 := Classical.byContradiction (fun hw => l2889 k a2 a1 hw s2214)
    have s1766 : (v k 216 829) ≠ 2 := (fun hw => l1766 k hw s2185)
    have s2540 : (v k 216 829) = 0 := Classical.byContradiction (fun hw => l2540 k s2889 s2945 hw)
    have s2225 : (v k 432 1658) ≠ 3 := (fun hw => l2225 k hw s2950 s1766)
    have s2213 : (v k 432 1658) ≠ 0 := (fun hw => l2213 k hw s2540)
    exact l778 k s2213 s2214 s2887 s2225

private theorem l2953 (k : Nat) : ((v k 1296 4973) ≠ 1) → ((v k 1296 4974) = 2) → False := by
    intro a0 a1
    have s2902 : (v k 1296 4973) ≠ 3 := (fun hw => l2902 k hw)
    have s2950 : (v k 432 1657) ≠ 2 := (fun hw => l2950 k hw)
    have s2951 : (v k 432 1657) ≠ 3 := (fun hw => l2951 k hw)
    have s2945 : (v k 648 2486) ≠ 0 := (fun hw => l2945 k hw)
    have s2885 : (v k 1296 4973) ≠ 2 := (fun hw => l2885 k a1 hw)
    have s1170 : (v k 1296 4973) = 0 := Classical.byContradiction (fun hw => l1170 k hw a0 s2885 s2902)
    have s2868 : (v k 1296 4972) ≠ 0 := (fun hw => l2868 k s1170 hw)
    have s2952 : (v k 432 1657) ≠ 1 := (fun hw => l2952 k hw a0 a1)
    have s771 : (v k 432 1657) = 0 := Classical.byContradiction (fun hw => l771 k hw s2952 s2950 s2951)
    have s2841 : (v k 1296 4971) ≠ 0 := (fun hw => l2841 k hw s771)
    have s2858 : (v k 1296 4972) ≠ 1 := (fun hw => l2858 k hw s2841 s2945)
    have s2861 : (v k 1296 4972) ≠ 2 := (fun hw => l2861 k hw s2841 s2945)
    have s1163 : (v k 1296 4972) = 3 := Classical.byContradiction (fun hw => l1163 k s2868 s2858 s2861 hw)
    exact l2865 k s1163 s2841 s2945

private theorem l2955 (k : Nat) : ((v k 216 829) = 2) → False := by
    intro a0
    have s1766 : (v k 216 828) = 0 := Classical.byContradiction (fun hw => l1766 k a0 hw)
    have s1767 : (v k 216 828) = 1 := Classical.byContradiction (fun hw => l1767 k a0 hw)
    exact l478 k s1766 s1767

private theorem l2956 (k : Nat) : ((v k 216 829) = 3) → False := by
    intro a0
    have s1769 : (v k 216 828) = 0 := Classical.byContradiction (fun hw => l1769 k a0 hw)
    have s1771 : (v k 216 828) = 2 := Classical.byContradiction (fun hw => l1771 k a0 hw)
    exact l479 k s1769 s1771

private theorem l2957 (k : Nat) : ((v k 432 1658) = 3) → False := by
    intro a0
    have s2955 : (v k 216 829) ≠ 2 := (fun hw => l2955 k hw)
    have s2950 : (v k 432 1657) ≠ 2 := (fun hw => l2950 k hw)
    exact l2225 k a0 s2950 s2955

private theorem l2958 (k : Nat) : ((v k 432 1658) ≠ 0) → ((v k 1296 4974) = 2) → False := by
    intro a0 a1
    have s2957 : (v k 432 1658) ≠ 3 := (fun hw => l2957 k hw)
    have s2955 : (v k 216 829) ≠ 2 := (fun hw => l2955 k hw)
    have s2956 : (v k 216 829) ≠ 3 := (fun hw => l2956 k hw)
    have s2953 : (v k 1296 4973) = 1 := Classical.byContradiction (fun hw => l2953 k hw a1)
    have s1171 : (v k 1296 4973) ≠ 0 := (fun hw => l1171 k hw s2953)
    have s2887 : (v k 432 1658) ≠ 2 := (fun hw => l2887 k a1 hw)
    have s2888 : (v k 648 2487) = 0 := Classical.byContradiction (fun hw => l2888 k a1 s1171 hw a0)
    have s778 : (v k 432 1658) = 1 := Classical.byContradiction (fun hw => l778 k a0 hw s2887 s2957)
    have s2537 : (v k 216 829) ≠ 0 := (fun hw => l2537 k s2888 hw)
    have s2215 : (v k 216 829) ≠ 1 := (fun hw => l2215 k s778 hw)
    exact l484 k s2537 s2215 s2955 s2956

private theorem l2959 (k : Nat) : ((v k 432 1658) = 0) → False := by
    intro a0
    have s2950 : (v k 432 1657) ≠ 2 := (fun hw => l2950 k hw)
    have s2951 : (v k 432 1657) ≠ 3 := (fun hw => l2951 k hw)
    have s2955 : (v k 216 829) ≠ 2 := (fun hw => l2955 k hw)
    have s2956 : (v k 216 829) ≠ 3 := (fun hw => l2956 k hw)
    have s2212 : (v k 432 1657) ≠ 0 := (fun hw => l2212 k a0 hw)
    have s2213 : (v k 216 829) ≠ 0 := (fun hw => l2213 k a0 hw)
    have s771 : (v k 432 1657) = 1 := Classical.byContradiction (fun hw => l771 k s2212 hw s2950 s2951)
    have s484 : (v k 216 829) = 1 := Classical.byContradiction (fun hw => l484 k s2213 hw s2955 s2956)
    have s2204 : (v k 432 1656) = 0 := Classical.byContradiction (fun hw => l2204 k s771 hw)
    have s1764 : (v k 216 828) = 0 := Classical.byContradiction (fun hw => l1764 k s484 hw)
    exact l2185 k s2204 s1764

private theorem l2960 (k : Nat) : ((v k 1296 4974) = 2) → False := by
    intro a0
    have s2959 : (v k 432 1658) ≠ 0 := (fun hw => l2959 k hw)
    exact l2958 k s2959 a0

private theorem l2964 (k : Nat) : ((v k 144 541) = 2) → False := by
    intro a0
    have s1544 : (v k 144 540) = 0 := Classical.byContradiction (fun hw => l1544 k a0 hw)
    have s1545 : (v k 144 540) = 1 := Classical.byContradiction (fun hw => l1545 k a0 hw)
    exact l282 k s1544 s1545

private theorem l2966 (k : Nat) : ((v k 324 1238) = 2) → ((v k 324 1239) = 3) → False := by
    intro a0 a1
    have s598 : (v k 324 1238) ≠ 0 := (fun hw => l598 k hw a0)
    have s600 : (v k 324 1238) ≠ 1 := (fun hw => l600 k hw a0)
    have s1923 : (v k 108 413) = 0 := Classical.byContradiction (fun hw => l1923 k a1 s598 hw)
    have s1924 : (v k 108 413) = 1 := Classical.byContradiction (fun hw => l1924 k a1 s600 hw)
    exact l261 k s1923 s1924

private theorem l2967 (k : Nat) : ((v k 108 413) = 2) → False := by
    intro a0
    have s1498 : (v k 108 412) = 0 := Classical.byContradiction (fun hw => l1498 k a0 hw)
    have s1499 : (v k 108 412) = 1 := Classical.byContradiction (fun hw => l1499 k a0 hw)
    exact l254 k s1498 s1499

private theorem l2968 (k : Nat) : ((v k 324 1239) = 3) → False := by
    intro a0
    have s2967 : (v k 108 413) ≠ 2 := (fun hw => l2967 k hw)
    have s2966 : (v k 324 1238) ≠ 2 := (fun hw => l2966 k hw a0)
    exact l1925 k a0 s2966 s2967

private theorem l2969 (k : Nat) : ((v k 324 1237) = 3) → False := by
    intro a0
    have s1895 : (v k 324 1236) = 0 := Classical.byContradiction (fun hw => l1895 k a0 hw)
    have s1897 : (v k 324 1236) = 2 := Classical.byContradiction (fun hw => l1897 k a0 hw)
    exact l584 k s1895 s1897

private theorem l2974 (k : Nat) (h : Excluded k) : ((v k 72 273) ≠ 0) → ((v k 216 819) ≠ 0) → ((v k 216 819) ≠ 1) → False := by
    intro a0 a1 a2
    have s2933 : (v k 216 818) ≠ 0 := (fun hw => l2933 k h hw)
    have s1699 : (v k 216 819) ≠ 2 := (fun hw => l1699 k hw s2933 a0)
    have s1703 : (v k 216 819) ≠ 3 := (fun hw => l1703 k hw s2933 a0)
    exact l442 k a1 a2 s1699 s1703

private theorem l2975 (k : Nat) : ((v k 72 272) ≠ 0) → ((v k 144 544) ≠ 0) → ((v k 144 544) ≠ 1) → ((v k 144 543) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1571 : (v k 144 544) ≠ 2 := (fun hw => l1571 k hw a3 a0)
    have s1575 : (v k 144 544) ≠ 3 := (fun hw => l1575 k hw a3 a0)
    exact l309 k a1 a2 s1571 s1575

private theorem l2981 (k : Nat) : ((v k 54 205) = 2) → False := by
    intro a0
    have s1296 : (v k 54 204) = 0 := Classical.byContradiction (fun hw => l1296 k a0 hw)
    have s1297 : (v k 54 204) = 1 := Classical.byContradiction (fun hw => l1297 k a0 hw)
    exact l128 k s1296 s1297

private theorem l2984 (k : Nat) : ((v k 108 407) = 2) → False := by
    intro a0
    have s1432 : (v k 108 406) = 0 := Classical.byContradiction (fun hw => l1432 k a0 hw)
    have s1433 : (v k 108 406) = 1 := Classical.byContradiction (fun hw => l1433 k a0 hw)
    exact l212 k s1432 s1433

private theorem l2986 (k : Nat) (h : Excluded k) : ((v k 216 828) = 0) → ((v k 324 1241) = 0) → False := by
    intro a0 a1
    have s2955 : (v k 216 829) ≠ 2 := (fun hw => l2955 k hw)
    have s2946 : (v k 648 2483) ≠ 3 := (fun hw => l2946 k hw)
    have s2950 : (v k 432 1657) ≠ 2 := (fun hw => l2950 k hw)
    have s2951 : (v k 432 1657) ≠ 3 := (fun hw => l2951 k hw)
    have s2901 : (v k 1296 4974) ≠ 3 := (fun hw => l2901 k h hw)
    have s2960 : (v k 1296 4974) ≠ 2 := (fun hw => l2960 k hw)
    have s2945 : (v k 648 2486) ≠ 0 := (fun hw => l2945 k hw)
    have s2902 : (v k 1296 4973) ≠ 3 := (fun hw => l2902 k hw)
    have s1950 : (v k 324 1242) ≠ 0 := (fun hw => l1950 k hw a1)
    have s1970 : (v k 324 1243) ≠ 1 := (fun hw => l1970 k hw s1950)
    have s2471 : (v k 648 2482) ≠ 0 := (fun hw => l2471 k hw a1)
    have s2486 : (v k 648 2483) ≠ 1 := (fun hw => l2486 k hw s2471)
    have s2488 : (v k 648 2483) ≠ 2 := (fun hw => l2488 k hw s2471)
    have s939 : (v k 648 2483) = 0 := Classical.byContradiction (fun hw => l939 k hw s2486 s2488 s2946)
    have s2494 : (v k 648 2484) ≠ 0 := (fun hw => l2494 k hw s939)
    have s2514 : (v k 648 2485) ≠ 1 := (fun hw => l2514 k hw s2494)
    have s2534 : (v k 648 2486) ≠ 3 := (fun hw => l2534 k hw s2514 s1970)
    have s2530 : (v k 648 2486) ≠ 2 := (fun hw => l2530 k hw s2514 s1970)
    have s960 : (v k 648 2486) = 1 := Classical.byContradiction (fun hw => l960 k s2945 hw s2530 s2534)
    have s2857 : (v k 1296 4972) ≠ 1 := (fun hw => l2857 k hw s960)
    have s2873 : (v k 1296 4973) ≠ 2 := (fun hw => l2873 k hw s2857)
    have s2538 : (v k 648 2487) ≠ 1 := (fun hw => l2538 k hw s960)
    have s2549 : (v k 648 2487) ≠ 3 := (fun hw => l2549 k hw s2530 s2955)
    have s1762 : (v k 216 829) ≠ 0 := (fun hw => l1762 k hw a0)
    have s2185 : (v k 432 1656) ≠ 0 := (fun hw => l2185 k hw a0)
    have s2543 : (v k 648 2487) ≠ 2 := (fun hw => l2543 k hw s2945 s1762)
    have s2204 : (v k 432 1657) ≠ 1 := (fun hw => l2204 k hw s2185)
    have s967 : (v k 648 2487) = 0 := Classical.byContradiction (fun hw => l967 k hw s2538 s2543 s2549)
    have s771 : (v k 432 1657) = 0 := Classical.byContradiction (fun hw => l771 k hw s2204 s2950 s2951)
    have s2879 : (v k 1296 4974) ≠ 0 := (fun hw => l2879 k hw s967)
    have s2841 : (v k 1296 4971) ≠ 0 := (fun hw => l2841 k hw s771)
    have s1177 : (v k 1296 4974) = 1 := Classical.byContradiction (fun hw => l1177 k s2879 hw s2960 s2901)
    have s2861 : (v k 1296 4972) ≠ 2 := (fun hw => l2861 k hw s2841 s2945)
    have s2865 : (v k 1296 4972) ≠ 3 := (fun hw => l2865 k hw s2841 s2945)
    have s2881 : (v k 1296 4973) ≠ 1 := (fun hw => l2881 k s1177 hw)
    have s1163 : (v k 1296 4972) = 0 := Classical.byContradiction (fun hw => l1163 k hw s2857 s2861 s2865)
    have s1170 : (v k 1296 4973) = 0 := Classical.byContradiction (fun hw => l1170 k hw s2881 s2873 s2902)
    exact l2868 k s1170 s1163

private theorem l2987 (k : Nat) : ((v k 18 69) ≠ 0) → ((v k 54 207) ≠ 0) → ((v k 54 206) ≠ 0) → False := by
    intro a0 a1 a2
    have s1320 : (v k 54 207) ≠ 1 := (fun hw => l1320 k hw a2 a0)
    have s1323 : (v k 54 207) ≠ 2 := (fun hw => l1323 k hw a2 a0)
    have s1327 : (v k 54 207) ≠ 3 := (fun hw => l1327 k hw a2 a0)
    exact l148 k a1 s1320 s1323 s1327

private theorem l2990 (k : Nat) (h : Excluded k) : ((v k 648 2454) = 0) → ((v k 432 1636) ≠ 0) → ((v k 432 1636) ≠ 1) → False := by
    intro a0 a1 a2
    have s2743 : (v k 1296 4908) ≠ 0 := (fun hw => l2743 k hw a0)
    exact l2912 k h a0 s2743 a2 a1

private theorem l2994 (k : Nat) : ((v k 162 613) = 2) → False := by
    intro a0
    have s1610 : (v k 162 612) = 0 := Classical.byContradiction (fun hw => l1610 k a0 hw)
    have s1611 : (v k 162 612) = 1 := Classical.byContradiction (fun hw => l1611 k a0 hw)
    exact l345 k s1610 s1611

private theorem l2995 (k : Nat) : ((v k 324 1225) = 2) → False := by
    intro a0
    have s1836 : (v k 324 1224) = 0 := Classical.byContradiction (fun hw => l1836 k a0 hw)
    have s1837 : (v k 324 1224) = 1 := Classical.byContradiction (fun hw => l1837 k a0 hw)
    exact l541 k s1836 s1837

private theorem l2998 (k : Nat) : ((v k 108 409) = 3) → False := by
    intro a0
    have s1463 : (v k 108 408) = 0 := Classical.byContradiction (fun hw => l1463 k a0 hw)
    have s1465 : (v k 108 408) = 2 := Classical.byContradiction (fun hw => l1465 k a0 hw)
    exact l227 k s1463 s1465

private theorem l2999 (k : Nat) : ((v k 108 409) = 2) → False := by
    intro a0
    have s1460 : (v k 108 408) = 0 := Classical.byContradiction (fun hw => l1460 k a0 hw)
    have s1461 : (v k 108 408) = 1 := Classical.byContradiction (fun hw => l1461 k a0 hw)
    exact l226 k s1460 s1461

private theorem l3000 (k : Nat) : ((v k 108 407) = 3) → False := by
    intro a0
    have s1435 : (v k 108 406) = 0 := Classical.byContradiction (fun hw => l1435 k a0 hw)
    have s1437 : (v k 108 406) = 2 := Classical.byContradiction (fun hw => l1437 k a0 hw)
    exact l213 k s1435 s1437

private theorem l3001 (k : Nat) (h : Excluded k) : ((v k 432 1629) = 0) → ((v k 1296 4890) ≠ 0) → ((v k 648 2444) ≠ 0) → ((v k 432 1630) ≠ 1) → ((v k 216 815) ≠ 2) → False := by
    intro a0 a1 a2 a3 a4
    have s2897 : (v k 1296 4890) ≠ 3 := (fun hw => l2897 k h hw)
    have s2938 : (v k 1296 4889) ≠ 3 := (fun hw => l2938 k hw)
    have s689 : (v k 432 1629) ≠ 2 := (fun hw => l689 k a0 hw)
    have s2072 : (v k 432 1630) ≠ 0 := (fun hw => l2072 k hw a0)
    have s2593 : (v k 1296 4887) ≠ 0 := (fun hw => l2593 k hw a0)
    have s2085 : (v k 432 1630) ≠ 3 := (fun hw => l2085 k hw s689 a4)
    have s694 : (v k 432 1630) = 2 := Classical.byContradiction (fun hw => l694 k s2072 a3 hw s2085)
    have s2613 : (v k 1296 4888) ≠ 2 := (fun hw => l2613 k hw s2593 a2)
    have s2610 : (v k 1296 4888) ≠ 1 := (fun hw => l2610 k hw s2593 a2)
    have s2617 : (v k 1296 4888) ≠ 3 := (fun hw => l2617 k hw s2593 a2)
    have s2639 : (v k 1296 4890) ≠ 2 := (fun hw => l2639 k hw s694)
    have s1016 : (v k 1296 4888) = 0 := Classical.byContradiction (fun hw => l1016 k hw s2610 s2613 s2617)
    have s2625 : (v k 1296 4889) ≠ 2 := (fun hw => l2625 k hw s2610)
    have s1030 : (v k 1296 4890) = 1 := Classical.byContradiction (fun hw => l1030 k a1 hw s2639 s2897)
    have s2620 : (v k 1296 4889) ≠ 0 := (fun hw => l2620 k hw s1016)
    have s2633 : (v k 1296 4889) ≠ 1 := (fun hw => l2633 k s1030 hw)
    exact l1023 k s2620 s2633 s2625 s2938

private theorem l3002 (k : Nat) : ((v k 432 1629) = 3) → ((v k 432 1628) = 1) → False := by
    intro a0 a1
    have s684 : (v k 432 1628) ≠ 2 := (fun hw => l684 k a1 hw)
    have s681 : (v k 432 1628) ≠ 0 := (fun hw => l681 k hw a1)
    have s2069 : (v k 144 543) = 0 := Classical.byContradiction (fun hw => l2069 k a0 s681 hw)
    have s2071 : (v k 144 543) = 2 := Classical.byContradiction (fun hw => l2071 k a0 s684 hw)
    exact l304 k s2069 s2071

private theorem l3003 (k : Nat) : ((v k 144 544) ≠ 0) → ((v k 144 545) ≠ 0) → False := by
    intro a0 a1
    have s1580 : (v k 144 545) ≠ 1 := (fun hw => l1580 k hw a0)
    have s1582 : (v k 144 545) ≠ 2 := (fun hw => l1582 k hw a0)
    have s316 : (v k 144 545) = 3 := Classical.byContradiction (fun hw => l316 k a1 s1580 s1582 hw)
    exact l1585 k s316 a0

private theorem l3004 (k : Nat) (h : Excluded k) : ((v k 648 2445) = 0) → ((v k 432 1629) = 0) → ((v k 216 814) ≠ 1) → False := by
    intro a0 a1 a2
    have s1666 : (v k 216 815) ≠ 3 := (fun hw => l1666 k hw a2)
    have s1663 : (v k 216 815) ≠ 2 := (fun hw => l1663 k hw a2)
    have s2320 : (v k 648 2444) ≠ 0 := (fun hw => l2320 k a0 hw)
    have s2321 : (v k 216 815) ≠ 0 := (fun hw => l2321 k a0 hw)
    have s2631 : (v k 1296 4890) ≠ 0 := (fun hw => l2631 k hw a0)
    have s414 : (v k 216 815) = 1 := Classical.byContradiction (fun hw => l414 k s2321 hw s1663 s1666)
    have s3001 : (v k 432 1630) = 1 := Classical.byContradiction (fun hw => l3001 k h a1 s2631 s2320 hw s1663)
    exact l2075 k s3001 s414

private theorem l3005 (k : Nat) : ((v k 216 813) ≠ 0) → ((v k 216 814) ≠ 0) → ((v k 108 407) ≠ 0) → False := by
    intro a0 a1 a2
    have s2984 : (v k 108 407) ≠ 2 := (fun hw => l2984 k hw)
    have s3000 : (v k 108 407) ≠ 3 := (fun hw => l3000 k hw)
    have s218 : (v k 108 407) = 1 := Classical.byContradiction (fun hw => l218 k a2 hw s2984 s3000)
    have s1647 : (v k 216 814) ≠ 1 := (fun hw => l1647 k hw s218)
    have s1651 : (v k 216 814) ≠ 2 := (fun hw => l1651 k hw a0 a2)
    have s1655 : (v k 216 814) ≠ 3 := (fun hw => l1655 k hw a0 a2)
    exact l407 k a1 s1647 s1651 s1655

private theorem l3006 (k : Nat) : ((v k 72 271) ≠ 0) → ((v k 72 272) ≠ 0) → ((v k 36 136) ≠ 0) → False := by
    intro a0 a1 a2
    have s1365 : (v k 72 272) ≠ 2 := (fun hw => l1365 k hw a0 a2)
    have s1369 : (v k 72 272) ≠ 3 := (fun hw => l1369 k hw a0 a2)
    have s1362 : (v k 72 272) ≠ 1 := (fun hw => l1362 k hw a0 a2)
    exact l176 k a1 s1362 s1365 s1369

private theorem l3007 (k : Nat) (h : Excluded k) : ((v k 144 544) = 0) → ((v k 108 408) = 0) → False := by
    intro a0 a1
    have s2984 : (v k 108 407) ≠ 2 := (fun hw => l2984 k hw)
    have s3000 : (v k 108 407) ≠ 3 := (fun hw => l3000 k hw)
    have s1438 : (v k 108 407) ≠ 0 := (fun hw => l1438 k a1 hw)
    have s218 : (v k 108 407) = 1 := Classical.byContradiction (fun hw => l218 k s1438 hw s2984 s3000)
    have s1647 : (v k 216 814) ≠ 1 := (fun hw => l1647 k hw s218)
    have s1666 : (v k 216 815) ≠ 3 := (fun hw => l1666 k hw s1647)
    have s1663 : (v k 216 815) ≠ 2 := (fun hw => l1663 k hw s1647)
    have s1440 : (v k 36 136) ≠ 0 := (fun hw => l1440 k a1 hw)
    have s1564 : (v k 144 543) ≠ 0 := (fun hw => l1564 k a0 hw)
    have s1565 : (v k 72 272) ≠ 0 := (fun hw => l1565 k a0 hw)
    have s3006 : (v k 72 271) = 0 := Classical.byContradiction (fun hw => l3006 k hw s1565 s1440)
    have s1631 : (v k 216 813) ≠ 0 := (fun hw => l1631 k hw s3006)
    have s3005 : (v k 216 814) = 0 := Classical.byContradiction (fun hw => l3005 k s1631 hw s1438)
    have s1658 : (v k 216 815) ≠ 0 := (fun hw => l1658 k hw s3005)
    have s2280 : (v k 648 2442) ≠ 0 := (fun hw => l2280 k hw s3005)
    have s414 : (v k 216 815) = 1 := Classical.byContradiction (fun hw => l414 k s1658 hw s1663 s1666)
    have s2298 : (v k 648 2443) ≠ 1 := (fun hw => l2298 k hw s2280)
    have s2300 : (v k 648 2443) ≠ 2 := (fun hw => l2300 k hw s2280)
    have s2303 : (v k 648 2443) ≠ 3 := (fun hw => l2303 k hw s2280)
    have s2323 : (v k 648 2445) ≠ 1 := (fun hw => l2323 k hw s414)
    have s827 : (v k 648 2443) = 0 := Classical.byContradiction (fun hw => l827 k hw s2298 s2300 s2303)
    have s2306 : (v k 648 2444) ≠ 0 := (fun hw => l2306 k hw s827)
    have s2327 : (v k 648 2445) ≠ 2 := (fun hw => l2327 k hw s2306 s1658)
    have s2331 : (v k 648 2445) ≠ 3 := (fun hw => l2331 k hw s2306 s1658)
    have s841 : (v k 648 2445) = 0 := Classical.byContradiction (fun hw => l841 k hw s2323 s2327 s2331)
    have s2045 : (v k 432 1628) ≠ 0 := (fun hw => l2045 k hw s3005)
    have s3004 : (v k 432 1629) ≠ 0 := (fun hw => l3004 k h s841 hw s1647)
    have s2065 : (v k 432 1629) ≠ 2 := (fun hw => l2065 k hw s2045 s1564)
    have s2069 : (v k 432 1629) ≠ 3 := (fun hw => l2069 k hw s2045 s1564)
    have s2062 : (v k 432 1629) ≠ 1 := (fun hw => l2062 k hw s2045 s1564)
    exact l687 k s3004 s2062 s2065 s2069

private theorem l3008 (k : Nat) : ((v k 432 1628) = 3) → ((v k 216 814) ≠ 2) → ((v k 216 814) ≠ 1) → False := by
    intro a0 a1 a2
    have s2056 : (v k 432 1627) = 1 := Classical.byContradiction (fun hw => l2056 k a0 hw a2)
    have s2057 : (v k 432 1627) = 2 := Classical.byContradiction (fun hw => l2057 k a0 hw a1)
    exact l677 k s2056 s2057

private theorem l3009 (k : Nat) : ((v k 432 1627) = 2) → False := by
    intro a0
    have s2038 : (v k 432 1626) = 0 := Classical.byContradiction (fun hw => l2038 k a0 hw)
    have s2039 : (v k 432 1626) = 1 := Classical.byContradiction (fun hw => l2039 k a0 hw)
    exact l667 k s2038 s2039

private theorem l3010 (k : Nat) : ((v k 432 1627) = 3) → False := by
    intro a0
    have s2041 : (v k 432 1626) = 0 := Classical.byContradiction (fun hw => l2041 k a0 hw)
    have s2043 : (v k 432 1626) = 2 := Classical.byContradiction (fun hw => l2043 k a0 hw)
    exact l668 k s2041 s2043

private theorem l3012 (k : Nat) : ((v k 432 1625) ≠ 0) → ((v k 144 542) ≠ 0) → ((v k 432 1626) ≠ 0) → ((v k 216 813) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2022 : (v k 432 1626) ≠ 1 := (fun hw => l2022 k hw a0 a3 a1)
    have s2026 : (v k 432 1626) ≠ 2 := (fun hw => l2026 k hw a0 a3 a1)
    have s2031 : (v k 432 1626) ≠ 3 := (fun hw => l2031 k hw a0 a3 a1)
    exact l666 k a2 s2022 s2026 s2031

private theorem l3013 (k : Nat) : ((v k 432 1623) ≠ 0) → ((v k 432 1624) ≠ 0) → ((v k 216 812) ≠ 0) → False := by
    intro a0 a1 a2
    have s1996 : (v k 432 1624) ≠ 1 := (fun hw => l1996 k hw a0 a2)
    have s1999 : (v k 432 1624) ≠ 2 := (fun hw => l1999 k hw a0 a2)
    have s2003 : (v k 432 1624) ≠ 3 := (fun hw => l2003 k hw a0 a2)
    exact l652 k a1 s1996 s1999 s2003

private theorem l3014 (k : Nat) : ((v k 144 541) = 3) → False := by
    intro a0
    have s1547 : (v k 144 540) = 0 := Classical.byContradiction (fun hw => l1547 k a0 hw)
    have s1549 : (v k 144 540) = 2 := Classical.byContradiction (fun hw => l1549 k a0 hw)
    exact l283 k s1547 s1549

private theorem l3015 (k : Nat) (h : Excluded k) : ((v k 108 407) ≠ 0) → ((v k 216 814) ≠ 1) → ((v k 216 813) ≠ 0) → False := by
    intro a0 a1 a2
    have s3000 : (v k 108 407) ≠ 3 := (fun hw => l3000 k hw)
    have s2984 : (v k 108 407) ≠ 2 := (fun hw => l2984 k hw)
    have s2949 : (v k 648 2439) ≠ 3 := (fun hw => l2949 k hw)
    have s2941 : (v k 1296 4883) ≠ 3 := (fun hw => l2941 k hw)
    have s2896 : (v k 1296 4884) ≠ 3 := (fun hw => l2896 k h hw)
    have s3010 : (v k 432 1627) ≠ 3 := (fun hw => l3010 k hw)
    have s3009 : (v k 432 1627) ≠ 2 := (fun hw => l3009 k hw)
    have s2964 : (v k 144 541) ≠ 2 := (fun hw => l2964 k hw)
    have s3014 : (v k 144 541) ≠ 3 := (fun hw => l3014 k hw)
    have s1666 : (v k 216 815) ≠ 3 := (fun hw => l1666 k hw a1)
    have s1663 : (v k 216 815) ≠ 2 := (fun hw => l1663 k hw a1)
    have s218 : (v k 108 407) = 1 := Classical.byContradiction (fun hw => l218 k a0 hw s2984 s3000)
    have s1651 : (v k 216 814) ≠ 2 := (fun hw => l1651 k hw a2 a0)
    have s3005 : (v k 216 814) = 0 := Classical.byContradiction (fun hw => l3005 k a2 hw a0)
    have s1430 : (v k 108 406) = 0 := Classical.byContradiction (fun hw => l1430 k s218 hw)
    have s1803 : (v k 324 1221) ≠ 1 := (fun hw => l1803 k hw s218)
    have s3008 : (v k 432 1628) ≠ 3 := (fun hw => l3008 k hw s1651 a1)
    have s1658 : (v k 216 815) ≠ 0 := (fun hw => l1658 k hw s3005)
    have s2045 : (v k 432 1628) ≠ 0 := (fun hw => l2045 k hw s3005)
    have s2280 : (v k 648 2442) ≠ 0 := (fun hw => l2280 k hw s3005)
    have s1617 : (v k 216 812) ≠ 0 := (fun hw => l1617 k hw s1430)
    have s1774 : (v k 324 1218) ≠ 0 := (fun hw => l1774 k hw s1430)
    have s414 : (v k 216 815) = 1 := Classical.byContradiction (fun hw => l414 k s1658 hw s1663 s1666)
    have s2298 : (v k 648 2443) ≠ 1 := (fun hw => l2298 k hw s2280)
    have s2300 : (v k 648 2443) ≠ 2 := (fun hw => l2300 k hw s2280)
    have s2303 : (v k 648 2443) ≠ 3 := (fun hw => l2303 k hw s2280)
    have s1792 : (v k 324 1219) ≠ 1 := (fun hw => l1792 k hw s1774)
    have s1794 : (v k 324 1219) ≠ 2 := (fun hw => l1794 k hw s1774)
    have s1797 : (v k 324 1219) ≠ 3 := (fun hw => l1797 k hw s1774)
    have s2323 : (v k 648 2445) ≠ 1 := (fun hw => l2323 k hw s414)
    have s827 : (v k 648 2443) = 0 := Classical.byContradiction (fun hw => l827 k hw s2298 s2300 s2303)
    have s505 : (v k 324 1219) = 0 := Classical.byContradiction (fun hw => l505 k hw s1792 s1794 s1797)
    have s2306 : (v k 648 2444) ≠ 0 := (fun hw => l2306 k hw s827)
    have s2227 : (v k 648 2438) ≠ 0 := (fun hw => l2227 k hw s505)
    have s2327 : (v k 648 2445) ≠ 2 := (fun hw => l2327 k hw s2306 s1658)
    have s2331 : (v k 648 2445) ≠ 3 := (fun hw => l2331 k hw s2306 s1658)
    have s2244 : (v k 648 2439) ≠ 1 := (fun hw => l2244 k hw s2227 a2)
    have s2247 : (v k 648 2439) ≠ 2 := (fun hw => l2247 k hw s2227 a2)
    have s841 : (v k 648 2445) = 0 := Classical.byContradiction (fun hw => l841 k hw s2323 s2327 s2331)
    have s799 : (v k 648 2439) = 0 := Classical.byContradiction (fun hw => l799 k hw s2244 s2247 s2949)
    have s3004 : (v k 432 1629) ≠ 0 := (fun hw => l3004 k h s841 hw a1)
    have s2254 : (v k 648 2440) ≠ 0 := (fun hw => l2254 k hw s799)
    have s2270 : (v k 648 2441) ≠ 1 := (fun hw => l2270 k hw s2254)
    have s2272 : (v k 648 2441) ≠ 2 := (fun hw => l2272 k hw s2254)
    have s2275 : (v k 648 2441) ≠ 3 := (fun hw => l2275 k hw s2254)
    have s2289 : (v k 648 2442) ≠ 2 := (fun hw => l2289 k hw s2270 s1803 a1)
    have s2294 : (v k 648 2442) ≠ 3 := (fun hw => l2294 k hw s2270 s1803 a1)
    have s813 : (v k 648 2441) = 0 := Classical.byContradiction (fun hw => l813 k hw s2270 s2272 s2275)
    have s820 : (v k 648 2442) = 1 := Classical.byContradiction (fun hw => l820 k s2280 hw s2289 s2294)
    have s2551 : (v k 1296 4882) ≠ 0 := (fun hw => l2551 k hw s813)
    have s2578 : (v k 1296 4884) ≠ 1 := (fun hw => l2578 k hw s820)
    have s2566 : (v k 1296 4883) ≠ 1 := (fun hw => l2566 k hw s2551)
    have s2568 : (v k 1296 4883) ≠ 2 := (fun hw => l2568 k hw s2551)
    have s988 : (v k 1296 4883) = 0 := Classical.byContradiction (fun hw => l988 k hw s2566 s2568 s2941)
    have s2574 : (v k 1296 4884) ≠ 0 := (fun hw => l2574 k hw s988)
    have s995 : (v k 1296 4884) = 2 := Classical.byContradiction (fun hw => l995 k s2574 s2578 hw s2896)
    have s2583 : (v k 432 1628) ≠ 2 := (fun hw => l2583 k s995 hw)
    have s680 : (v k 432 1628) = 1 := Classical.byContradiction (fun hw => l680 k s2045 hw s2583 s3008)
    have s2046 : (v k 432 1627) ≠ 1 := (fun hw => l2046 k s680 hw)
    have s2060 : (v k 432 1629) ≠ 1 := (fun hw => l2060 k hw s680)
    have s3002 : (v k 432 1629) ≠ 3 := (fun hw => l3002 k hw s680)
    have s673 : (v k 432 1627) = 0 := Classical.byContradiction (fun hw => l673 k hw s2046 s3009 s3010)
    have s687 : (v k 432 1629) = 2 := Classical.byContradiction (fun hw => l687 k s3004 s2060 hw s3002)
    have s2034 : (v k 432 1626) ≠ 0 := (fun hw => l2034 k s673 hw)
    have s2065 : (v k 144 543) = 0 := Classical.byContradiction (fun hw => l2065 k s687 s2045 hw)
    have s1550 : (v k 144 542) ≠ 0 := (fun hw => l1550 k s2065 hw)
    have s1551 : (v k 48 181) ≠ 0 := (fun hw => l1551 k s2065 hw)
    have s3012 : (v k 432 1625) = 0 := Classical.byContradiction (fun hw => l3012 k hw s1550 s2034 a2)
    have s2006 : (v k 432 1624) ≠ 0 := (fun hw => l2006 k s3012 hw)
    have s3013 : (v k 432 1623) = 0 := Classical.byContradiction (fun hw => l3013 k hw s2006 s1617)
    have s1979 : (v k 144 541) ≠ 0 := (fun hw => l1979 k s3013 hw)
    have s288 : (v k 144 541) = 1 := Classical.byContradiction (fun hw => l288 k s1979 hw s2964 s3014)
    have s1542 : (v k 144 540) = 0 := Classical.byContradiction (fun hw => l1542 k s288 hw)
    have s1524 : (v k 48 180) ≠ 0 := (fun hw => l1524 k s1542 hw)
    have s1252 : (v k 48 181) ≠ 1 := (fun hw => l1252 k hw s1524)
    have s1254 : (v k 48 181) ≠ 2 := (fun hw => l1254 k hw s1524)
    have s1257 : (v k 48 181) ≠ 3 := (fun hw => l1257 k hw s1524)
    exact l106 k s1551 s1252 s1254 s1257

private theorem l3016 (k : Nat) (h : Excluded k) : ((v k 648 2453) ≠ 0) → ((v k 648 2454) ≠ 0) → ((v k 108 409) ≠ 1) → False := by
    intro a0 a1 a2
    have s2999 : (v k 108 409) ≠ 2 := (fun hw => l2999 k hw)
    have s2998 : (v k 108 409) ≠ 3 := (fun hw => l2998 k hw)
    have s2928 : (v k 216 817) ≠ 1 := (fun hw => l2928 k h hw)
    have s2927 : (v k 216 818) ≠ 3 := (fun hw => l2927 k hw)
    have s2933 : (v k 216 818) ≠ 0 := (fun hw => l2933 k h hw)
    have s1686 : (v k 216 818) ≠ 2 := (fun hw => l1686 k hw s2928 a2)
    have s435 : (v k 216 818) = 1 := Classical.byContradiction (fun hw => l435 k s2933 hw s1686 s2927)
    have s2419 : (v k 648 2454) ≠ 1 := (fun hw => l2419 k hw s435)
    have s232 : (v k 108 409) = 0 := Classical.byContradiction (fun hw => l232 k hw a2 s2999 s2998)
    have s1857 : (v k 324 1227) ≠ 0 := (fun hw => l1857 k hw s232)
    have s2424 : (v k 648 2454) ≠ 2 := (fun hw => l2424 k hw a0 s1857 s2933)
    have s2429 : (v k 648 2454) ≠ 3 := (fun hw => l2429 k hw a0 s1857 s2933)
    exact l897 k a1 s2419 s2424 s2429

private theorem l3017 (k : Nat) (h : Excluded k) : ((v k 324 1226) ≠ 0) → ((v k 648 2452) ≠ 0) → False := by
    intro a0 a1
    have s2935 : (v k 648 2451) ≠ 0 := (fun hw => l2935 k h hw)
    have s2394 : (v k 648 2452) ≠ 1 := (fun hw => l2394 k hw s2935 a0)
    have s2397 : (v k 648 2452) ≠ 2 := (fun hw => l2397 k hw s2935 a0)
    have s2401 : (v k 648 2452) ≠ 3 := (fun hw => l2401 k hw s2935 a0)
    exact l883 k a1 s2394 s2397 s2401

private theorem l3018 (k : Nat) : ((v k 162 612) ≠ 0) → ((v k 162 613) ≠ 0) → False := by
    intro a0 a1
    have s2994 : (v k 162 613) ≠ 2 := (fun hw => l2994 k hw)
    have s1608 : (v k 162 613) ≠ 1 := (fun hw => l1608 k hw a0)
    have s1613 : (v k 162 613) ≠ 3 := (fun hw => l1613 k hw a0)
    exact l351 k a1 s1608 s2994 s1613

private theorem l3019 (k : Nat) : ((v k 324 1226) = 0) → False := by
    intro a0
    have s2995 : (v k 324 1225) ≠ 2 := (fun hw => l2995 k hw)
    have s1842 : (v k 324 1225) ≠ 0 := (fun hw => l1842 k a0 hw)
    have s1843 : (v k 162 613) ≠ 0 := (fun hw => l1843 k a0 hw)
    have s3018 : (v k 162 612) = 0 := Classical.byContradiction (fun hw => l3018 k hw s1843)
    have s1815 : (v k 324 1224) ≠ 0 := (fun hw => l1815 k hw s3018)
    have s1834 : (v k 324 1225) ≠ 1 := (fun hw => l1834 k hw s1815)
    have s1839 : (v k 324 1225) ≠ 3 := (fun hw => l1839 k hw s1815)
    exact l547 k s1842 s1834 s2995 s1839

private theorem l3020 (k : Nat) (h : Excluded k) : ((v k 648 2452) = 1) → False := by
    intro a0
    have s3019 : (v k 324 1226) ≠ 0 := (fun hw => l3019 k hw)
    have s2935 : (v k 648 2451) ≠ 0 := (fun hw => l2935 k h hw)
    exact l2394 k a0 s2935 s3019

private theorem l3023 (k : Nat) (h : Excluded k) : ((v k 648 2452) ≠ 0) → False := by
    intro a0
    have s3019 : (v k 324 1226) ≠ 0 := (fun hw => l3019 k hw)
    exact l3017 k h s3019 a0

private theorem l3024 (k : Nat) (h : Excluded k) : ((v k 648 2453) = 2) → False := by
    intro a0
    have s3020 : (v k 648 2452) ≠ 1 := (fun hw => l3020 k h hw)
    exact l2409 k a0 s3020

private theorem l3025 (k : Nat) (h : Excluded k) : ((v k 648 2453) = 3) → False := by
    intro a0
    have s3020 : (v k 648 2452) ≠ 1 := (fun hw => l3020 k h hw)
    exact l2412 k a0 s3020

private theorem l3026 (k : Nat) (h : Excluded k) : ((v k 648 2453) = 0) → False := by
    intro a0
    have s3023 : (v k 648 2452) = 0 := Classical.byContradiction (fun hw => l3023 k h hw)
    exact l2404 k a0 s3023

private theorem l3027 (k : Nat) (h : Excluded k) : ((v k 648 2453) ≠ 1) → False := by
    intro a0
    have s3026 : (v k 648 2453) ≠ 0 := (fun hw => l3026 k h hw)
    have s3024 : (v k 648 2453) ≠ 2 := (fun hw => l3024 k h hw)
    have s3025 : (v k 648 2453) ≠ 3 := (fun hw => l3025 k h hw)
    exact l890 k s3026 a0 s3024 s3025

private theorem l3030 (k : Nat) (h : Excluded k) : ((v k 144 545) ≠ 0) → ((v k 432 1635) ≠ 0) → False := by
    intro a0 a1
    have s2934 : (v k 432 1634) ≠ 0 := (fun hw => l2934 k h hw)
    have s2132 : (v k 432 1635) ≠ 1 := (fun hw => l2132 k hw s2934 a0)
    have s2135 : (v k 432 1635) ≠ 2 := (fun hw => l2135 k hw s2934 a0)
    have s2139 : (v k 432 1635) ≠ 3 := (fun hw => l2139 k hw s2934 a0)
    exact l729 k a1 s2132 s2135 s2139

private theorem l3033 (k : Nat) : ((v k 72 272) ≠ 0) → ((v k 144 543) ≠ 0) → ((v k 144 544) ≠ 0) → False := by
    intro a0 a1 a2
    have s1568 : (v k 144 544) ≠ 1 := (fun hw => l1568 k hw a1 a0)
    exact l2975 k a0 a2 s1568 a1

private theorem l3034 (k : Nat) : ((v k 72 270) ≠ 0) → ((v k 72 271) ≠ 0) → ((v k 72 271) ≠ 1) → False := by
    intro a0 a1 a2
    have s1352 : (v k 72 271) ≠ 2 := (fun hw => l1352 k hw a0)
    have s1355 : (v k 72 271) ≠ 3 := (fun hw => l1355 k hw a0)
    exact l169 k a1 a2 s1352 s1355

private theorem l3035 (k : Nat) : ((v k 72 271) ≠ 0) → ((v k 72 271) ≠ 1) → False := by
    intro a0 a1
    have s3034 : (v k 72 270) = 0 := Classical.byContradiction (fun hw => l3034 k hw a0 a1)
    have s163 : (v k 72 270) ≠ 1 := (fun hw => l163 k s3034 hw)
    have s1353 : (v k 72 271) ≠ 2 := (fun hw => l1353 k hw s163)
    have s1356 : (v k 72 271) ≠ 3 := (fun hw => l1356 k hw s163)
    exact l169 k a0 a1 s1353 s1356

private theorem l3036 (k : Nat) (h : Excluded k) : ((v k 48 181) ≠ 2) → ((v k 48 181) ≠ 3) → ((v k 48 181) ≠ 0) → ((v k 1296 4914) ≠ 0) → ((v k 432 1638) ≠ 1) → ((v k 648 2457) ≠ 3) → ((v k 648 2457) ≠ 2) → ((v k 432 1637) ≠ 2) → ((v k 216 819) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8
    have s2933 : (v k 216 818) ≠ 0 := (fun hw => l2933 k h hw)
    have s2900 : (v k 1296 4914) ≠ 3 := (fun hw => l2900 k h hw)
    have s106 : (v k 48 181) = 1 := Classical.byContradiction (fun hw => l106 k a2 hw a0 a1)
    have s1252 : (v k 48 180) = 0 := Classical.byContradiction (fun hw => l1252 k s106 hw)
    have s1262 : (v k 48 182) ≠ 1 := (fun hw => l1262 k hw s106)
    have s1233 : (v k 24 90) ≠ 0 := (fun hw => l1233 k s1252 hw)
    have s1200 : (v k 24 91) ≠ 1 := (fun hw => l1200 k hw s1233)
    have s1202 : (v k 24 91) ≠ 2 := (fun hw => l1202 k hw s1233)
    have s1205 : (v k 24 91) ≠ 3 := (fun hw => l1205 k hw s1233)
    have s36 : (v k 24 91) = 0 := Classical.byContradiction (fun hw => l36 k hw s1200 s1202 s1205)
    have s1273 : (v k 48 182) ≠ 3 := (fun hw => l1273 k hw a0 s1202)
    have s1261 : (v k 48 182) ≠ 0 := (fun hw => l1261 k hw s36)
    have s1373 : (v k 72 273) ≠ 0 := (fun hw => l1373 k hw s36)
    have s113 : (v k 48 182) = 2 := Classical.byContradiction (fun hw => l113 k s1261 s1262 hw s1273)
    have s1699 : (v k 216 819) ≠ 2 := (fun hw => l1699 k hw s2933 s1373)
    have s2974 : (v k 216 819) = 0 := Classical.byContradiction (fun hw => l2974 k h s1373 hw a8)
    have s1597 : (v k 144 546) ≠ 2 := (fun hw => l1597 k hw s113)
    have s2167 : (v k 432 1638) ≠ 0 := (fun hw => l2167 k hw s2974)
    have s2457 : (v k 648 2457) ≠ 0 := (fun hw => l2457 k hw s2974)
    have s2183 : (v k 432 1638) ≠ 3 := (fun hw => l2183 k hw a7 s1699 s1597)
    have s918 : (v k 648 2457) = 1 := Classical.byContradiction (fun hw => l918 k s2457 hw a6 a5)
    have s750 : (v k 432 1638) = 2 := Classical.byContradiction (fun hw => l750 k s2167 a4 hw s2183)
    have s2826 : (v k 1296 4914) ≠ 1 := (fun hw => l2826 k hw s918)
    have s2831 : (v k 1296 4914) ≠ 2 := (fun hw => l2831 k hw s750)
    exact l1142 k a3 s2826 s2831 s2900

private theorem l3037 (k : Nat) : ((v k 48 181) = 2) → False := by
    intro a0
    have s1254 : (v k 48 180) = 0 := Classical.byContradiction (fun hw => l1254 k a0 hw)
    have s1255 : (v k 48 180) = 1 := Classical.byContradiction (fun hw => l1255 k a0 hw)
    exact l100 k s1254 s1255

private theorem l3038 (k : Nat) : ((v k 48 181) = 3) → False := by
    intro a0
    have s1257 : (v k 48 180) = 0 := Classical.byContradiction (fun hw => l1257 k a0 hw)
    have s1259 : (v k 48 180) = 2 := Classical.byContradiction (fun hw => l1259 k a0 hw)
    exact l101 k s1257 s1259

private theorem l3039 (k : Nat) (h : Excluded k) : ((v k 648 2454) = 1) → False := by
    intro a0
    have s3027 : (v k 648 2453) = 1 := Classical.byContradiction (fun hw => l3027 k h hw)
    exact l2417 k a0 s3027

private theorem l3040 (k : Nat) (h : Excluded k) : ((v k 648 2455) = 2) → False := by
    intro a0
    have s3039 : (v k 648 2454) ≠ 1 := (fun hw => l3039 k h hw)
    exact l2437 k a0 s3039

private theorem l3041 (k : Nat) (h : Excluded k) : ((v k 648 2455) = 3) → False := by
    intro a0
    have s3039 : (v k 648 2454) ≠ 1 := (fun hw => l3039 k h hw)
    exact l2440 k a0 s3039

private theorem l3042 (k : Nat) (h : Excluded k) : ((v k 648 2456) ≠ 1) → ((v k 144 543) = 0) → False := by
    intro a0 a1
    have s2933 : (v k 216 818) ≠ 0 := (fun hw => l2933 k h hw)
    have s2905 : (v k 1296 4913) ≠ 3 := (fun hw => l2905 k hw)
    have s3038 : (v k 48 181) ≠ 3 := (fun hw => l3038 k hw)
    have s3037 : (v k 48 181) ≠ 2 := (fun hw => l3037 k hw)
    have s1564 : (v k 144 544) ≠ 0 := (fun hw => l1564 k hw a1)
    have s3003 : (v k 144 545) = 0 := Classical.byContradiction (fun hw => l3003 k s1564 hw)
    have s2129 : (v k 432 1635) ≠ 0 := (fun hw => l2129 k hw s3003)
    have s2146 : (v k 432 1636) ≠ 1 := (fun hw => l2146 k hw s2129 s2933)
    have s2911 : (v k 432 1636) = 0 := Classical.byContradiction (fun hw => l2911 k s2129 s2933 s2146 hw)
    have s2156 : (v k 432 1637) ≠ 0 := (fun hw => l2156 k hw s2911)
    have s2908 : (v k 432 1637) = 1 := Classical.byContradiction (fun hw => l2908 k hw s2156)
    have s2787 : (v k 1296 4911) ≠ 1 := (fun hw => l2787 k hw s2908)
    have s2744 : (v k 1296 4908) ≠ 0 := (fun hw => l2744 k hw s2911)
    have s2767 : (v k 1296 4909) ≠ 3 := (fun hw => l2767 k hw s2744)
    have s2764 : (v k 1296 4909) ≠ 2 := (fun hw => l2764 k hw s2744)
    have s2762 : (v k 1296 4909) ≠ 1 := (fun hw => l2762 k hw s2744)
    have s1107 : (v k 1296 4909) = 0 := Classical.byContradiction (fun hw => l1107 k hw s2762 s2764 s2767)
    have s2770 : (v k 1296 4910) ≠ 0 := (fun hw => l2770 k hw s1107)
    have s2795 : (v k 1296 4911) ≠ 3 := (fun hw => l2795 k hw s2770 s2156)
    have s2791 : (v k 1296 4911) ≠ 2 := (fun hw => l2791 k hw s2770 s2156)
    have s1121 : (v k 1296 4911) = 0 := Classical.byContradiction (fun hw => l1121 k hw s2787 s2791 s2795)
    have s2798 : (v k 1296 4912) ≠ 0 := (fun hw => l2798 k hw s1121)
    have s2816 : (v k 1296 4913) ≠ 2 := (fun hw => l2816 k hw s2798)
    have s2814 : (v k 1296 4913) ≠ 1 := (fun hw => l2814 k hw s2798)
    have s1135 : (v k 1296 4913) = 0 := Classical.byContradiction (fun hw => l1135 k hw s2814 s2816 s2905)
    have s2822 : (v k 1296 4914) ≠ 0 := (fun hw => l2822 k hw s1135)
    have s1551 : (v k 48 181) ≠ 0 := (fun hw => l1551 k a1 hw)
    have s106 : (v k 48 181) = 1 := Classical.byContradiction (fun hw => l106 k s1551 hw s3037 s3038)
    have s1252 : (v k 48 180) = 0 := Classical.byContradiction (fun hw => l1252 k s106 hw)
    have s1233 : (v k 24 90) ≠ 0 := (fun hw => l1233 k s1252 hw)
    have s1205 : (v k 24 91) ≠ 3 := (fun hw => l1205 k hw s1233)
    have s1200 : (v k 24 91) ≠ 1 := (fun hw => l1200 k hw s1233)
    have s1202 : (v k 24 91) ≠ 2 := (fun hw => l1202 k hw s1233)
    have s36 : (v k 24 91) = 0 := Classical.byContradiction (fun hw => l36 k hw s1200 s1202 s1205)
    have s1373 : (v k 72 273) ≠ 0 := (fun hw => l1373 k hw s36)
    have s1696 : (v k 216 819) ≠ 1 := (fun hw => l1696 k hw s2933 s1373)
    have s2169 : (v k 432 1638) ≠ 1 := (fun hw => l2169 k hw s2908)
    have s2161 : (v k 432 1637) ≠ 2 := (fun hw => l2161 k hw s2146)
    have s2464 : (v k 648 2457) ≠ 2 := (fun hw => l2464 k hw a0 s1696)
    have s2468 : (v k 648 2457) ≠ 3 := (fun hw => l2468 k hw a0 s1696)
    exact l3036 k h s3037 s3038 s1551 s2822 s2169 s2468 s2464 s2161 s1696

private theorem l3043 (k : Nat) (h : Excluded k) : ((v k 108 407) ≠ 0) → ((v k 216 813) ≠ 0) → False := by
    intro a0 a1
    have s1648 : (v k 216 814) ≠ 1 := (fun hw => l1648 k hw a1 a0)
    exact l3015 k h a0 s1648 a1

private theorem l3045 (k : Nat) : ((v k 18 68) ≠ 0) → ((v k 72 272) = 0) → False := by
    intro a0 a1
    have s1358 : (v k 72 271) ≠ 0 := (fun hw => l1358 k a1 hw)
    have s3035 : (v k 72 271) = 1 := Classical.byContradiction (fun hw => l3035 k s1358 hw)
    have s1350 : (v k 72 270) = 0 := Classical.byContradiction (fun hw => l1350 k s3035 hw)
    have s1331 : (v k 36 135) ≠ 0 := (fun hw => l1331 k s1350 hw)
    have s1359 : (v k 36 136) ≠ 0 := (fun hw => l1359 k a1 hw)
    have s1219 : (v k 36 136) ≠ 3 := (fun hw => l1219 k hw s1331 a0)
    have s1215 : (v k 36 136) ≠ 2 := (fun hw => l1215 k hw s1331 a0)
    have s1212 : (v k 36 136) ≠ 1 := (fun hw => l1212 k hw s1331 a0)
    exact l71 k s1359 s1212 s1215 s1219

private theorem l3046 (k : Nat) (h : Excluded k) : ((v k 72 272) = 0) → False := by
    intro a0
    have s2981 : (v k 54 205) ≠ 2 := (fun hw => l2981 k hw)
    have s2967 : (v k 108 413) ≠ 2 := (fun hw => l2967 k hw)
    have s2969 : (v k 324 1237) ≠ 3 := (fun hw => l2969 k hw)
    have s2968 : (v k 324 1239) ≠ 3 := (fun hw => l2968 k hw)
    have s1359 : (v k 36 136) ≠ 0 := (fun hw => l1359 k a0 hw)
    have s1224 : (v k 36 137) ≠ 1 := (fun hw => l1224 k hw s1359)
    have s1226 : (v k 36 137) ≠ 2 := (fun hw => l1226 k hw s1359)
    have s1229 : (v k 36 137) ≠ 3 := (fun hw => l1229 k hw s1359)
    have s78 : (v k 36 137) = 0 := Classical.byContradiction (fun hw => l78 k hw s1224 s1226 s1229)
    have s1387 : (v k 72 274) ≠ 0 := (fun hw => l1387 k hw s78)
    have s1467 : (v k 108 411) ≠ 0 := (fun hw => l1467 k hw s78)
    have s1402 : (v k 72 275) ≠ 1 := (fun hw => l1402 k hw s1387)
    have s1404 : (v k 72 275) ≠ 2 := (fun hw => l1404 k hw s1387)
    have s1407 : (v k 72 275) ≠ 3 := (fun hw => l1407 k hw s1387)
    have s197 : (v k 72 275) = 0 := Classical.byContradiction (fun hw => l197 k hw s1402 s1404 s1407)
    have s1410 : (v k 72 276) ≠ 0 := (fun hw => l1410 k hw s197)
    have s1707 : (v k 216 825) ≠ 0 := (fun hw => l1707 k hw s197)
    have s3045 : (v k 18 68) = 0 := Classical.byContradiction (fun hw => l3045 k hw a0)
    have s1184 : (v k 18 69) ≠ 0 := (fun hw => l1184 k hw s3045)
    have s1276 : (v k 54 204) ≠ 0 := (fun hw => l1276 k hw s3045)
    have s1294 : (v k 54 205) ≠ 1 := (fun hw => l1294 k hw s1276)
    have s1299 : (v k 54 205) ≠ 3 := (fun hw => l1299 k hw s1276)
    have s134 : (v k 54 205) = 0 := Classical.byContradiction (fun hw => l134 k hw s1294 s2981 s1299)
    have s1302 : (v k 54 206) ≠ 0 := (fun hw => l1302 k hw s134)
    have s1484 : (v k 108 412) ≠ 1 := (fun hw => l1484 k hw s1467 s1302)
    have s1487 : (v k 108 412) ≠ 2 := (fun hw => l1487 k hw s1467 s1302)
    have s1491 : (v k 108 412) ≠ 3 := (fun hw => l1491 k hw s1467 s1302)
    have s2987 : (v k 54 207) = 0 := Classical.byContradiction (fun hw => l2987 k s1184 hw s1302)
    have s1502 : (v k 108 413) ≠ 3 := (fun hw => l1502 k hw s1484)
    have s253 : (v k 108 412) = 0 := Classical.byContradiction (fun hw => l253 k hw s1484 s1487 s1491)
    have s1505 : (v k 108 414) ≠ 0 := (fun hw => l1505 k hw s2987)
    have s1494 : (v k 108 413) ≠ 0 := (fun hw => l1494 k hw s253)
    have s1872 : (v k 324 1236) ≠ 0 := (fun hw => l1872 k hw s253)
    have s260 : (v k 108 413) = 1 := Classical.byContradiction (fun hw => l260 k s1494 hw s2967 s1502)
    have s1724 : (v k 216 826) ≠ 1 := (fun hw => l1724 k hw s1707 s1494)
    have s1727 : (v k 216 826) ≠ 2 := (fun hw => l1727 k hw s1707 s1494)
    have s1731 : (v k 216 826) ≠ 3 := (fun hw => l1731 k hw s1707 s1494)
    have s1890 : (v k 324 1237) ≠ 1 := (fun hw => l1890 k hw s1872)
    have s1892 : (v k 324 1237) ≠ 2 := (fun hw => l1892 k hw s1872)
    have s1915 : (v k 324 1239) ≠ 1 := (fun hw => l1915 k hw s260)
    have s463 : (v k 216 826) = 0 := Classical.byContradiction (fun hw => l463 k hw s1724 s1727 s1731)
    have s589 : (v k 324 1237) = 0 := Classical.byContradiction (fun hw => l589 k hw s1890 s1892 s2969)
    have s1734 : (v k 216 827) ≠ 0 := (fun hw => l1734 k hw s463)
    have s1898 : (v k 324 1238) ≠ 0 := (fun hw => l1898 k hw s589)
    have s1750 : (v k 216 828) ≠ 1 := (fun hw => l1750 k hw s1734 s1505 s1410)
    have s1754 : (v k 216 828) ≠ 2 := (fun hw => l1754 k hw s1734 s1505 s1410)
    have s1759 : (v k 216 828) ≠ 3 := (fun hw => l1759 k hw s1734 s1505 s1410)
    have s1919 : (v k 324 1239) ≠ 2 := (fun hw => l1919 k hw s1898 s1494)
    have s477 : (v k 216 828) = 0 := Classical.byContradiction (fun hw => l477 k hw s1750 s1754 s1759)
    have s603 : (v k 324 1239) = 0 := Classical.byContradiction (fun hw => l603 k hw s1915 s1919 s2968)
    have s2986 : (v k 324 1241) ≠ 0 := (fun hw => l2986 k h s477 hw)
    have s1926 : (v k 324 1240) ≠ 0 := (fun hw => l1926 k hw s603)
    have s1942 : (v k 324 1241) ≠ 1 := (fun hw => l1942 k hw s1926)
    have s1944 : (v k 324 1241) ≠ 2 := (fun hw => l1944 k hw s1926)
    have s1947 : (v k 324 1241) ≠ 3 := (fun hw => l1947 k hw s1926)
    exact l617 k s2986 s1942 s1944 s1947

private theorem l3047 (k : Nat) (h : Excluded k) : ((v k 144 544) = 0) → False := by
    intro a0
    have s2928 : (v k 216 817) ≠ 1 := (fun hw => l2928 k h hw)
    have s3026 : (v k 648 2453) ≠ 0 := (fun hw => l3026 k h hw)
    have s2927 : (v k 216 818) ≠ 3 := (fun hw => l2927 k hw)
    have s2933 : (v k 216 818) ≠ 0 := (fun hw => l2933 k h hw)
    have s1578 : (v k 144 545) ≠ 0 := (fun hw => l1578 k hw a0)
    have s3007 : (v k 108 408) ≠ 0 := (fun hw => l3007 k h a0 hw)
    have s3030 : (v k 432 1635) = 0 := Classical.byContradiction (fun hw => l3030 k h s1578 hw)
    have s1458 : (v k 108 409) ≠ 1 := (fun hw => l1458 k hw s3007)
    have s2142 : (v k 432 1636) ≠ 0 := (fun hw => l2142 k hw s3030)
    have s1686 : (v k 216 818) ≠ 2 := (fun hw => l1686 k hw s2928 s1458)
    have s3016 : (v k 648 2454) = 0 := Classical.byContradiction (fun hw => l3016 k h s3026 hw s1458)
    have s2990 : (v k 432 1636) = 1 := Classical.byContradiction (fun hw => l2990 k h s3016 s2142 hw)
    have s435 : (v k 216 818) = 1 := Classical.byContradiction (fun hw => l435 k s2933 hw s1686 s2927)
    exact l2145 k s2990 s435

private theorem l3052 (k : Nat) (h : Excluded k) : ((v k 144 543) ≠ 0) → False := by
    intro a0
    have s3047 : (v k 144 544) ≠ 0 := (fun hw => l3047 k h hw)
    have s3046 : (v k 72 272) ≠ 0 := (fun hw => l3046 k h hw)
    exact l3033 k s3046 a0 s3047

private theorem l3062 (k : Nat) (h : Excluded k) : ((v k 648 2456) ≠ 1) → False := by
    intro a0
    have s3052 : (v k 144 543) = 0 := Classical.byContradiction (fun hw => l3052 k h hw)
    exact l3042 k h a0 s3052

private theorem l3071 (k : Nat) (h : Excluded k) : ((v k 648 2455) = 1) → False := by
    intro a0
    have s3062 : (v k 648 2456) = 1 := Classical.byContradiction (fun hw => l3062 k h hw)
    exact l2444 k s3062 a0

private theorem l3082 (k : Nat) (h : Excluded k) : ((v k 648 2455) ≠ 0) → False := by
    intro a0
    have s3071 : (v k 648 2455) ≠ 1 := (fun hw => l3071 k h hw)
    have s3040 : (v k 648 2455) ≠ 2 := (fun hw => l3040 k h hw)
    have s3041 : (v k 648 2455) ≠ 3 := (fun hw => l3041 k h hw)
    exact l904 k a0 s3071 s3040 s3041

private theorem l3094 (k : Nat) (h : Excluded k) : ((v k 648 2454) = 0) → False := by
    intro a0
    have s3082 : (v k 648 2455) = 0 := Classical.byContradiction (fun hw => l3082 k h hw)
    exact l2432 k s3082 a0

private theorem l3105 (k : Nat) (h : Excluded k) : ((v k 108 409) ≠ 1) → False := by
    intro a0
    have s3094 : (v k 648 2454) ≠ 0 := (fun hw => l3094 k h hw)
    have s3026 : (v k 648 2453) ≠ 0 := (fun hw => l3026 k h hw)
    exact l3016 k h s3026 s3094 a0

private theorem l3114 (k : Nat) (h : Excluded k) : ((v k 108 408) ≠ 0) → False := by
    intro a0
    have s3105 : (v k 108 409) = 1 := Classical.byContradiction (fun hw => l3105 k h hw)
    exact l1458 k s3105 a0

private theorem l3126 (k : Nat) (h : Excluded k) : ((v k 108 407) = 0) → False := by
    intro a0
    have s3114 : (v k 108 408) = 0 := Classical.byContradiction (fun hw => l3114 k h hw)
    exact l1438 k s3114 a0

private theorem l3128 (k : Nat) (h : Excluded k) : ((v k 36 136) = 0) → False := by
    intro a0
    have s3114 : (v k 108 408) = 0 := Classical.byContradiction (fun hw => l3114 k h hw)
    exact l1440 k s3114 a0

private theorem l3139 (k : Nat) (h : Excluded k) : ((v k 216 813) ≠ 0) → False := by
    intro a0
    have s3126 : (v k 108 407) ≠ 0 := (fun hw => l3126 k h hw)
    exact l3043 k h s3126 a0

private theorem l3146 (k : Nat) (h : Excluded k) : ((v k 72 271) ≠ 0) → False := by
    intro a0
    have s3128 : (v k 36 136) ≠ 0 := (fun hw => l3128 k h hw)
    have s3046 : (v k 72 272) ≠ 0 := (fun hw => l3046 k h hw)
    exact l3006 k a0 s3046 s3128

private theorem l3167 (k : Nat) (h : Excluded k) : False := by
    have s3139 : (v k 216 813) = 0 := Classical.byContradiction (fun hw => l3139 k h hw)
    have s3146 : (v k 72 271) = 0 := Classical.byContradiction (fun hw => l3146 k h hw)
    exact l1631 k s3139 s3146

end W08

/-- A certified window for indices in [4776,4884), modulo translation by 1296. -/

theorem window08 (k n : Nat) (lo : 1296*k+4776 ≤ n) (hi : n < 1296*k+4884) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W08.l3167 k
  exact ⟨avoid 4884 (by omega) (by omega),
    avoid 4890 (by omega) (by omega),
    avoid 4902 (by omega) (by omega),
    avoid 4908 (by omega) (by omega),
    avoid 4914 (by omega) (by omega),
    avoid 4974 (by omega) (by omega)⟩

end IMark

end NHLocal
