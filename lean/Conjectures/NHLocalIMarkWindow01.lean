import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow01

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow01.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W01

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4164 ≠ 3 ∧ v k 1296 4182 ≠ 3 ∧ v k 1296 4188 ≠ 3 ∧ v k 1296 4194 ≠ 3 ∧ v k 1296 4200 ≠ 3 ∧ v k 1296 4236 ≠ 3 ∧ v k 1296 4242 ≠ 3 ∧ v k 1296 4254 ≠ 3 ∧ v k 1296 4260 ≠ 3 ∧ v k 1296 4266 ≠ 3

private theorem l23 (k : Nat) : ((v k 18 58) = 0) → ((v k 18 58) = 1) → False := distinct01 (v k 18 58)

private theorem l24 (k : Nat) : ((v k 18 58) = 0) → ((v k 18 58) = 2) → False := distinct02 (v k 18 58)

private theorem l29 (k : Nat) : ((v k 18 59) ≠ 0) → ((v k 18 59) ≠ 1) → ((v k 18 59) ≠ 2) → ((v k 18 59) ≠ 3) → False := allVals (v k 18 59)

private theorem l37 (k : Nat) : ((v k 24 76) = 0) → ((v k 24 76) = 1) → False := distinct01 (v k 24 76)

private theorem l43 (k : Nat) : ((v k 24 77) ≠ 0) → ((v k 24 77) ≠ 1) → ((v k 24 77) ≠ 2) → ((v k 24 77) ≠ 3) → False := allVals (v k 24 77)

private theorem l57 (k : Nat) : ((v k 24 79) ≠ 0) → ((v k 24 79) ≠ 1) → ((v k 24 79) ≠ 2) → ((v k 24 79) ≠ 3) → False := allVals (v k 24 79)

private theorem l79 (k : Nat) : ((v k 36 115) = 0) → ((v k 36 115) = 1) → False := distinct01 (v k 36 115)

private theorem l82 (k : Nat) : ((v k 36 115) = 1) → ((v k 36 115) = 2) → False := distinct12 (v k 36 115)

private theorem l85 (k : Nat) : ((v k 36 116) ≠ 0) → ((v k 36 116) ≠ 1) → ((v k 36 116) ≠ 2) → ((v k 36 116) ≠ 3) → False := allVals (v k 36 116)

private theorem l92 (k : Nat) : ((v k 36 117) ≠ 0) → ((v k 36 117) ≠ 1) → ((v k 36 117) ≠ 2) → ((v k 36 117) ≠ 3) → False := allVals (v k 36 117)

private theorem l115 (k : Nat) : ((v k 48 154) = 0) → ((v k 48 154) = 2) → False := distinct02 (v k 48 154)

private theorem l120 (k : Nat) : ((v k 48 155) ≠ 0) → ((v k 48 155) ≠ 1) → ((v k 48 155) ≠ 2) → ((v k 48 155) ≠ 3) → False := allVals (v k 48 155)

private theorem l128 (k : Nat) : ((v k 48 156) = 0) → ((v k 48 156) = 1) → False := distinct01 (v k 48 156)

private theorem l129 (k : Nat) : ((v k 48 156) = 0) → ((v k 48 156) = 2) → False := distinct02 (v k 48 156)

private theorem l134 (k : Nat) : ((v k 48 157) ≠ 0) → ((v k 48 157) ≠ 1) → ((v k 48 157) ≠ 2) → ((v k 48 157) ≠ 3) → False := allVals (v k 48 157)

private theorem l141 (k : Nat) : ((v k 48 158) ≠ 0) → ((v k 48 158) ≠ 1) → ((v k 48 158) ≠ 2) → ((v k 48 158) ≠ 3) → False := allVals (v k 48 158)

private theorem l176 (k : Nat) : ((v k 54 175) ≠ 0) → ((v k 54 175) ≠ 1) → ((v k 54 175) ≠ 2) → ((v k 54 175) ≠ 3) → False := allVals (v k 54 175)

private theorem l211 (k : Nat) : ((v k 72 229) ≠ 0) → ((v k 72 229) ≠ 1) → ((v k 72 229) ≠ 2) → ((v k 72 229) ≠ 3) → False := allVals (v k 72 229)

private theorem l226 (k : Nat) : ((v k 72 231) = 0) → ((v k 72 231) = 1) → False := distinct01 (v k 72 231)

private theorem l227 (k : Nat) : ((v k 72 231) = 0) → ((v k 72 231) = 2) → False := distinct02 (v k 72 231)

private theorem l232 (k : Nat) : ((v k 72 232) ≠ 0) → ((v k 72 232) ≠ 1) → ((v k 72 232) ≠ 2) → ((v k 72 232) ≠ 3) → False := allVals (v k 72 232)

private theorem l240 (k : Nat) : ((v k 72 233) = 0) → ((v k 72 233) = 1) → False := distinct01 (v k 72 233)

private theorem l246 (k : Nat) : ((v k 72 234) ≠ 0) → ((v k 72 234) ≠ 1) → ((v k 72 234) ≠ 2) → ((v k 72 234) ≠ 3) → False := allVals (v k 72 234)

private theorem l247 (k : Nat) : ((v k 72 234) = 0) → ((v k 72 234) = 1) → False := distinct01 (v k 72 234)

private theorem l253 (k : Nat) : ((v k 72 235) ≠ 0) → ((v k 72 235) ≠ 1) → ((v k 72 235) ≠ 2) → ((v k 72 235) ≠ 3) → False := allVals (v k 72 235)

private theorem l254 (k : Nat) : ((v k 72 235) = 0) → ((v k 72 235) = 1) → False := distinct01 (v k 72 235)

private theorem l255 (k : Nat) : ((v k 72 235) = 0) → ((v k 72 235) = 2) → False := distinct02 (v k 72 235)

private theorem l283 (k : Nat) : ((v k 108 342) = 0) → ((v k 108 342) = 2) → False := distinct02 (v k 108 342)

private theorem l288 (k : Nat) : ((v k 108 343) ≠ 0) → ((v k 108 343) ≠ 1) → ((v k 108 343) ≠ 2) → ((v k 108 343) ≠ 3) → False := allVals (v k 108 343)

private theorem l302 (k : Nat) : ((v k 108 345) ≠ 0) → ((v k 108 345) ≠ 1) → ((v k 108 345) ≠ 2) → ((v k 108 345) ≠ 3) → False := allVals (v k 108 345)

private theorem l310 (k : Nat) : ((v k 108 346) = 0) → ((v k 108 346) = 1) → False := distinct01 (v k 108 346)

private theorem l316 (k : Nat) : ((v k 108 347) ≠ 0) → ((v k 108 347) ≠ 1) → ((v k 108 347) ≠ 2) → ((v k 108 347) ≠ 3) → False := allVals (v k 108 347)

private theorem l330 (k : Nat) : ((v k 108 349) ≠ 0) → ((v k 108 349) ≠ 1) → ((v k 108 349) ≠ 2) → ((v k 108 349) ≠ 3) → False := allVals (v k 108 349)

private theorem l331 (k : Nat) : ((v k 108 349) = 0) → ((v k 108 349) = 1) → False := distinct01 (v k 108 349)

private theorem l332 (k : Nat) : ((v k 108 349) = 0) → ((v k 108 349) = 2) → False := distinct02 (v k 108 349)

private theorem l337 (k : Nat) : ((v k 108 350) ≠ 0) → ((v k 108 350) ≠ 1) → ((v k 108 350) ≠ 2) → ((v k 108 350) ≠ 3) → False := allVals (v k 108 350)

private theorem l344 (k : Nat) : ((v k 108 351) ≠ 0) → ((v k 108 351) ≠ 1) → ((v k 108 351) ≠ 2) → ((v k 108 351) ≠ 3) → False := allVals (v k 108 351)

private theorem l351 (k : Nat) : ((v k 108 352) ≠ 0) → ((v k 108 352) ≠ 1) → ((v k 108 352) ≠ 2) → ((v k 108 352) ≠ 3) → False := allVals (v k 108 352)

private theorem l352 (k : Nat) : ((v k 108 352) = 0) → ((v k 108 352) = 1) → False := distinct01 (v k 108 352)

private theorem l353 (k : Nat) : ((v k 108 352) = 0) → ((v k 108 352) = 2) → False := distinct02 (v k 108 352)

private theorem l355 (k : Nat) : ((v k 108 352) = 1) → ((v k 108 352) = 2) → False := distinct12 (v k 108 352)

private theorem l358 (k : Nat) : ((v k 108 353) ≠ 0) → ((v k 108 353) ≠ 1) → ((v k 108 353) ≠ 2) → ((v k 108 353) ≠ 3) → False := allVals (v k 108 353)

private theorem l372 (k : Nat) : ((v k 108 355) ≠ 0) → ((v k 108 355) ≠ 1) → ((v k 108 355) ≠ 2) → ((v k 108 355) ≠ 3) → False := allVals (v k 108 355)

private theorem l373 (k : Nat) : ((v k 108 355) = 0) → ((v k 108 355) = 1) → False := distinct01 (v k 108 355)

private theorem l374 (k : Nat) : ((v k 108 355) = 0) → ((v k 108 355) = 2) → False := distinct02 (v k 108 355)

private theorem l376 (k : Nat) : ((v k 108 355) = 1) → ((v k 108 355) = 2) → False := distinct12 (v k 108 355)

private theorem l393 (k : Nat) : ((v k 144 459) ≠ 0) → ((v k 144 459) ≠ 1) → ((v k 144 459) ≠ 2) → ((v k 144 459) ≠ 3) → False := allVals (v k 144 459)

private theorem l401 (k : Nat) : ((v k 144 460) = 0) → ((v k 144 460) = 1) → False := distinct01 (v k 144 460)

private theorem l407 (k : Nat) : ((v k 144 461) ≠ 0) → ((v k 144 461) ≠ 1) → ((v k 144 461) ≠ 2) → ((v k 144 461) ≠ 3) → False := allVals (v k 144 461)

private theorem l414 (k : Nat) : ((v k 144 462) ≠ 0) → ((v k 144 462) ≠ 1) → ((v k 144 462) ≠ 2) → ((v k 144 462) ≠ 3) → False := allVals (v k 144 462)

private theorem l421 (k : Nat) : ((v k 144 463) ≠ 0) → ((v k 144 463) ≠ 1) → ((v k 144 463) ≠ 2) → ((v k 144 463) ≠ 3) → False := allVals (v k 144 463)

private theorem l428 (k : Nat) : ((v k 144 464) ≠ 0) → ((v k 144 464) ≠ 1) → ((v k 144 464) ≠ 2) → ((v k 144 464) ≠ 3) → False := allVals (v k 144 464)

private theorem l457 (k : Nat) : ((v k 144 468) = 0) → ((v k 144 468) = 1) → False := distinct01 (v k 144 468)

private theorem l463 (k : Nat) : ((v k 144 469) ≠ 0) → ((v k 144 469) ≠ 1) → ((v k 144 469) ≠ 2) → ((v k 144 469) ≠ 3) → False := allVals (v k 144 469)

private theorem l467 (k : Nat) : ((v k 144 469) = 1) → ((v k 144 469) = 2) → False := distinct12 (v k 144 469)

private theorem l470 (k : Nat) : ((v k 144 470) ≠ 0) → ((v k 144 470) ≠ 1) → ((v k 144 470) ≠ 2) → ((v k 144 470) ≠ 3) → False := allVals (v k 144 470)

private theorem l484 (k : Nat) : ((v k 144 472) ≠ 0) → ((v k 144 472) ≠ 1) → ((v k 144 472) ≠ 2) → ((v k 144 472) ≠ 3) → False := allVals (v k 144 472)

private theorem l519 (k : Nat) : ((v k 162 523) ≠ 0) → ((v k 162 523) ≠ 1) → ((v k 162 523) ≠ 2) → ((v k 162 523) ≠ 3) → False := allVals (v k 162 523)

private theorem l540 (k : Nat) : ((v k 162 529) ≠ 0) → ((v k 162 529) ≠ 1) → ((v k 162 529) ≠ 2) → ((v k 162 529) ≠ 3) → False := allVals (v k 162 529)

private theorem l554 (k : Nat) : ((v k 162 531) ≠ 0) → ((v k 162 531) ≠ 1) → ((v k 162 531) ≠ 2) → ((v k 162 531) ≠ 3) → False := allVals (v k 162 531)

private theorem l583 (k : Nat) : ((v k 216 693) = 0) → ((v k 216 693) = 1) → False := distinct01 (v k 216 693)

private theorem l584 (k : Nat) : ((v k 216 693) = 0) → ((v k 216 693) = 2) → False := distinct02 (v k 216 693)

private theorem l586 (k : Nat) : ((v k 216 693) = 1) → ((v k 216 693) = 2) → False := distinct12 (v k 216 693)

private theorem l589 (k : Nat) : ((v k 216 694) ≠ 0) → ((v k 216 694) ≠ 1) → ((v k 216 694) ≠ 2) → ((v k 216 694) ≠ 3) → False := allVals (v k 216 694)

private theorem l604 (k : Nat) : ((v k 216 696) = 0) → ((v k 216 696) = 1) → False := distinct01 (v k 216 696)

private theorem l605 (k : Nat) : ((v k 216 696) = 0) → ((v k 216 696) = 2) → False := distinct02 (v k 216 696)

private theorem l610 (k : Nat) : ((v k 216 697) ≠ 0) → ((v k 216 697) ≠ 1) → ((v k 216 697) ≠ 2) → ((v k 216 697) ≠ 3) → False := allVals (v k 216 697)

private theorem l611 (k : Nat) : ((v k 216 697) = 0) → ((v k 216 697) = 1) → False := distinct01 (v k 216 697)

private theorem l617 (k : Nat) : ((v k 216 698) ≠ 0) → ((v k 216 698) ≠ 1) → ((v k 216 698) ≠ 2) → ((v k 216 698) ≠ 3) → False := allVals (v k 216 698)

private theorem l624 (k : Nat) : ((v k 216 699) ≠ 0) → ((v k 216 699) ≠ 1) → ((v k 216 699) ≠ 2) → ((v k 216 699) ≠ 3) → False := allVals (v k 216 699)

private theorem l625 (k : Nat) : ((v k 216 699) = 0) → ((v k 216 699) = 1) → False := distinct01 (v k 216 699)

private theorem l631 (k : Nat) : ((v k 216 700) ≠ 0) → ((v k 216 700) ≠ 1) → ((v k 216 700) ≠ 2) → ((v k 216 700) ≠ 3) → False := allVals (v k 216 700)

private theorem l632 (k : Nat) : ((v k 216 700) = 0) → ((v k 216 700) = 1) → False := distinct01 (v k 216 700)

private theorem l633 (k : Nat) : ((v k 216 700) = 0) → ((v k 216 700) = 2) → False := distinct02 (v k 216 700)

private theorem l638 (k : Nat) : ((v k 216 701) ≠ 0) → ((v k 216 701) ≠ 1) → ((v k 216 701) ≠ 2) → ((v k 216 701) ≠ 3) → False := allVals (v k 216 701)

private theorem l645 (k : Nat) : ((v k 216 702) ≠ 0) → ((v k 216 702) ≠ 1) → ((v k 216 702) ≠ 2) → ((v k 216 702) ≠ 3) → False := allVals (v k 216 702)

private theorem l646 (k : Nat) : ((v k 216 702) = 0) → ((v k 216 702) = 1) → False := distinct01 (v k 216 702)

private theorem l652 (k : Nat) : ((v k 216 703) ≠ 0) → ((v k 216 703) ≠ 1) → ((v k 216 703) ≠ 2) → ((v k 216 703) ≠ 3) → False := allVals (v k 216 703)

private theorem l659 (k : Nat) : ((v k 216 704) ≠ 0) → ((v k 216 704) ≠ 1) → ((v k 216 704) ≠ 2) → ((v k 216 704) ≠ 3) → False := allVals (v k 216 704)

private theorem l663 (k : Nat) : ((v k 216 704) = 1) → ((v k 216 704) = 2) → False := distinct12 (v k 216 704)

private theorem l666 (k : Nat) : ((v k 216 705) ≠ 0) → ((v k 216 705) ≠ 1) → ((v k 216 705) ≠ 2) → ((v k 216 705) ≠ 3) → False := allVals (v k 216 705)

private theorem l667 (k : Nat) : ((v k 216 705) = 0) → ((v k 216 705) = 1) → False := distinct01 (v k 216 705)

private theorem l668 (k : Nat) : ((v k 216 705) = 0) → ((v k 216 705) = 2) → False := distinct02 (v k 216 705)

private theorem l670 (k : Nat) : ((v k 216 705) = 1) → ((v k 216 705) = 2) → False := distinct12 (v k 216 705)

private theorem l673 (k : Nat) : ((v k 216 706) ≠ 0) → ((v k 216 706) ≠ 1) → ((v k 216 706) ≠ 2) → ((v k 216 706) ≠ 3) → False := allVals (v k 216 706)

private theorem l677 (k : Nat) : ((v k 216 706) = 1) → ((v k 216 706) = 2) → False := distinct12 (v k 216 706)

private theorem l680 (k : Nat) : ((v k 216 707) ≠ 0) → ((v k 216 707) ≠ 1) → ((v k 216 707) ≠ 2) → ((v k 216 707) ≠ 3) → False := allVals (v k 216 707)

private theorem l688 (k : Nat) : ((v k 216 708) = 0) → ((v k 216 708) = 1) → False := distinct01 (v k 216 708)

private theorem l689 (k : Nat) : ((v k 216 708) = 0) → ((v k 216 708) = 2) → False := distinct02 (v k 216 708)

private theorem l694 (k : Nat) : ((v k 216 709) ≠ 0) → ((v k 216 709) ≠ 1) → ((v k 216 709) ≠ 2) → ((v k 216 709) ≠ 3) → False := allVals (v k 216 709)

private theorem l695 (k : Nat) : ((v k 216 709) = 0) → ((v k 216 709) = 1) → False := distinct01 (v k 216 709)

private theorem l696 (k : Nat) : ((v k 216 709) = 0) → ((v k 216 709) = 2) → False := distinct02 (v k 216 709)

private theorem l698 (k : Nat) : ((v k 216 709) = 1) → ((v k 216 709) = 2) → False := distinct12 (v k 216 709)

private theorem l701 (k : Nat) : ((v k 216 710) ≠ 0) → ((v k 216 710) ≠ 1) → ((v k 216 710) ≠ 2) → ((v k 216 710) ≠ 3) → False := allVals (v k 216 710)

private theorem l705 (k : Nat) : ((v k 216 710) = 1) → ((v k 216 710) = 2) → False := distinct12 (v k 216 710)

private theorem l708 (k : Nat) : ((v k 216 711) ≠ 0) → ((v k 216 711) ≠ 1) → ((v k 216 711) ≠ 2) → ((v k 216 711) ≠ 3) → False := allVals (v k 216 711)

private theorem l729 (k : Nat) : ((v k 324 1039) ≠ 0) → ((v k 324 1039) ≠ 1) → ((v k 324 1039) ≠ 2) → ((v k 324 1039) ≠ 3) → False := allVals (v k 324 1039)

private theorem l764 (k : Nat) : ((v k 324 1045) ≠ 0) → ((v k 324 1045) ≠ 1) → ((v k 324 1045) ≠ 2) → ((v k 324 1045) ≠ 3) → False := allVals (v k 324 1045)

private theorem l778 (k : Nat) : ((v k 324 1047) ≠ 0) → ((v k 324 1047) ≠ 1) → ((v k 324 1047) ≠ 2) → ((v k 324 1047) ≠ 3) → False := allVals (v k 324 1047)

private theorem l792 (k : Nat) : ((v k 324 1049) ≠ 0) → ((v k 324 1049) ≠ 1) → ((v k 324 1049) ≠ 2) → ((v k 324 1049) ≠ 3) → False := allVals (v k 324 1049)

private theorem l814 (k : Nat) : ((v k 324 1056) = 0) → ((v k 324 1056) = 1) → False := distinct01 (v k 324 1056)

private theorem l820 (k : Nat) : ((v k 324 1057) ≠ 0) → ((v k 324 1057) ≠ 1) → ((v k 324 1057) ≠ 2) → ((v k 324 1057) ≠ 3) → False := allVals (v k 324 1057)

private theorem l834 (k : Nat) : ((v k 324 1059) ≠ 0) → ((v k 324 1059) ≠ 1) → ((v k 324 1059) ≠ 2) → ((v k 324 1059) ≠ 3) → False := allVals (v k 324 1059)

private theorem l848 (k : Nat) : ((v k 324 1061) ≠ 0) → ((v k 324 1061) ≠ 1) → ((v k 324 1061) ≠ 2) → ((v k 324 1061) ≠ 3) → False := allVals (v k 324 1061)

private theorem l862 (k : Nat) : ((v k 324 1063) ≠ 0) → ((v k 324 1063) ≠ 1) → ((v k 324 1063) ≠ 2) → ((v k 324 1063) ≠ 3) → False := allVals (v k 324 1063)

private theorem l904 (k : Nat) : ((v k 432 1384) ≠ 0) → ((v k 432 1384) ≠ 1) → ((v k 432 1384) ≠ 2) → ((v k 432 1384) ≠ 3) → False := allVals (v k 432 1384)

private theorem l918 (k : Nat) : ((v k 432 1386) ≠ 0) → ((v k 432 1386) ≠ 1) → ((v k 432 1386) ≠ 2) → ((v k 432 1386) ≠ 3) → False := allVals (v k 432 1386)

private theorem l925 (k : Nat) : ((v k 432 1387) ≠ 0) → ((v k 432 1387) ≠ 1) → ((v k 432 1387) ≠ 2) → ((v k 432 1387) ≠ 3) → False := allVals (v k 432 1387)

private theorem l932 (k : Nat) : ((v k 432 1388) ≠ 0) → ((v k 432 1388) ≠ 1) → ((v k 432 1388) ≠ 2) → ((v k 432 1388) ≠ 3) → False := allVals (v k 432 1388)

private theorem l953 (k : Nat) : ((v k 432 1393) ≠ 0) → ((v k 432 1393) ≠ 1) → ((v k 432 1393) ≠ 2) → ((v k 432 1393) ≠ 3) → False := allVals (v k 432 1393)

private theorem l960 (k : Nat) : ((v k 432 1394) ≠ 0) → ((v k 432 1394) ≠ 1) → ((v k 432 1394) ≠ 2) → ((v k 432 1394) ≠ 3) → False := allVals (v k 432 1394)

private theorem l967 (k : Nat) : ((v k 432 1395) ≠ 0) → ((v k 432 1395) ≠ 1) → ((v k 432 1395) ≠ 2) → ((v k 432 1395) ≠ 3) → False := allVals (v k 432 1395)

private theorem l969 (k : Nat) : ((v k 432 1395) = 0) → ((v k 432 1395) = 2) → False := distinct02 (v k 432 1395)

private theorem l974 (k : Nat) : ((v k 432 1396) ≠ 0) → ((v k 432 1396) ≠ 1) → ((v k 432 1396) ≠ 2) → ((v k 432 1396) ≠ 3) → False := allVals (v k 432 1396)

private theorem l975 (k : Nat) : ((v k 432 1396) = 0) → ((v k 432 1396) = 1) → False := distinct01 (v k 432 1396)

private theorem l981 (k : Nat) : ((v k 432 1397) ≠ 0) → ((v k 432 1397) ≠ 1) → ((v k 432 1397) ≠ 2) → ((v k 432 1397) ≠ 3) → False := allVals (v k 432 1397)

private theorem l988 (k : Nat) : ((v k 432 1398) ≠ 0) → ((v k 432 1398) ≠ 1) → ((v k 432 1398) ≠ 2) → ((v k 432 1398) ≠ 3) → False := allVals (v k 432 1398)

private theorem l989 (k : Nat) : ((v k 432 1398) = 0) → ((v k 432 1398) = 1) → False := distinct01 (v k 432 1398)

private theorem l995 (k : Nat) : ((v k 432 1399) ≠ 0) → ((v k 432 1399) ≠ 1) → ((v k 432 1399) ≠ 2) → ((v k 432 1399) ≠ 3) → False := allVals (v k 432 1399)

private theorem l996 (k : Nat) : ((v k 432 1399) = 0) → ((v k 432 1399) = 1) → False := distinct01 (v k 432 1399)

private theorem l1002 (k : Nat) : ((v k 432 1400) ≠ 0) → ((v k 432 1400) ≠ 1) → ((v k 432 1400) ≠ 2) → ((v k 432 1400) ≠ 3) → False := allVals (v k 432 1400)

private theorem l1023 (k : Nat) : ((v k 432 1408) ≠ 0) → ((v k 432 1408) ≠ 1) → ((v k 432 1408) ≠ 2) → ((v k 432 1408) ≠ 3) → False := allVals (v k 432 1408)

private theorem l1037 (k : Nat) : ((v k 432 1410) ≠ 0) → ((v k 432 1410) ≠ 1) → ((v k 432 1410) ≠ 2) → ((v k 432 1410) ≠ 3) → False := allVals (v k 432 1410)

private theorem l1044 (k : Nat) : ((v k 432 1411) ≠ 0) → ((v k 432 1411) ≠ 1) → ((v k 432 1411) ≠ 2) → ((v k 432 1411) ≠ 3) → False := allVals (v k 432 1411)

private theorem l1048 (k : Nat) : ((v k 432 1411) = 1) → ((v k 432 1411) = 2) → False := distinct12 (v k 432 1411)

private theorem l1051 (k : Nat) : ((v k 432 1412) ≠ 0) → ((v k 432 1412) ≠ 1) → ((v k 432 1412) ≠ 2) → ((v k 432 1412) ≠ 3) → False := allVals (v k 432 1412)

private theorem l1058 (k : Nat) : ((v k 432 1413) ≠ 0) → ((v k 432 1413) ≠ 1) → ((v k 432 1413) ≠ 2) → ((v k 432 1413) ≠ 3) → False := allVals (v k 432 1413)

private theorem l1060 (k : Nat) : ((v k 432 1413) = 0) → ((v k 432 1413) = 2) → False := distinct02 (v k 432 1413)

private theorem l1065 (k : Nat) : ((v k 432 1414) ≠ 0) → ((v k 432 1414) ≠ 1) → ((v k 432 1414) ≠ 2) → ((v k 432 1414) ≠ 3) → False := allVals (v k 432 1414)

private theorem l1086 (k : Nat) : ((v k 432 1417) ≠ 0) → ((v k 432 1417) ≠ 1) → ((v k 432 1417) ≠ 2) → ((v k 432 1417) ≠ 3) → False := allVals (v k 432 1417)

private theorem l1093 (k : Nat) : ((v k 432 1418) ≠ 0) → ((v k 432 1418) ≠ 1) → ((v k 432 1418) ≠ 2) → ((v k 432 1418) ≠ 3) → False := allVals (v k 432 1418)

private theorem l1100 (k : Nat) : ((v k 432 1419) ≠ 0) → ((v k 432 1419) ≠ 1) → ((v k 432 1419) ≠ 2) → ((v k 432 1419) ≠ 3) → False := allVals (v k 432 1419)

private theorem l1101 (k : Nat) : ((v k 432 1419) = 0) → ((v k 432 1419) = 1) → False := distinct01 (v k 432 1419)

private theorem l1102 (k : Nat) : ((v k 432 1419) = 0) → ((v k 432 1419) = 2) → False := distinct02 (v k 432 1419)

private theorem l1107 (k : Nat) : ((v k 432 1420) ≠ 0) → ((v k 432 1420) ≠ 1) → ((v k 432 1420) ≠ 2) → ((v k 432 1420) ≠ 3) → False := allVals (v k 432 1420)

private theorem l1108 (k : Nat) : ((v k 432 1420) = 0) → ((v k 432 1420) = 1) → False := distinct01 (v k 432 1420)

private theorem l1114 (k : Nat) : ((v k 432 1421) ≠ 0) → ((v k 432 1421) ≠ 1) → ((v k 432 1421) ≠ 2) → ((v k 432 1421) ≠ 3) → False := allVals (v k 432 1421)

private theorem l1121 (k : Nat) : ((v k 432 1422) ≠ 0) → ((v k 432 1422) ≠ 1) → ((v k 432 1422) ≠ 2) → ((v k 432 1422) ≠ 3) → False := allVals (v k 432 1422)

private theorem l1136 (k : Nat) : ((v k 648 2078) = 0) → ((v k 648 2078) = 1) → False := distinct01 (v k 648 2078)

private theorem l1137 (k : Nat) : ((v k 648 2078) = 0) → ((v k 648 2078) = 2) → False := distinct02 (v k 648 2078)

private theorem l1139 (k : Nat) : ((v k 648 2078) = 1) → ((v k 648 2078) = 2) → False := distinct12 (v k 648 2078)

private theorem l1142 (k : Nat) : ((v k 648 2079) ≠ 0) → ((v k 648 2079) ≠ 1) → ((v k 648 2079) ≠ 2) → ((v k 648 2079) ≠ 3) → False := allVals (v k 648 2079)

private theorem l1156 (k : Nat) : ((v k 648 2081) ≠ 0) → ((v k 648 2081) ≠ 1) → ((v k 648 2081) ≠ 2) → ((v k 648 2081) ≠ 3) → False := allVals (v k 648 2081)

private theorem l1163 (k : Nat) : ((v k 648 2082) ≠ 0) → ((v k 648 2082) ≠ 1) → ((v k 648 2082) ≠ 2) → ((v k 648 2082) ≠ 3) → False := allVals (v k 648 2082)

private theorem l1178 (k : Nat) : ((v k 648 2088) = 0) → ((v k 648 2088) = 1) → False := distinct01 (v k 648 2088)

private theorem l1179 (k : Nat) : ((v k 648 2088) = 0) → ((v k 648 2088) = 2) → False := distinct02 (v k 648 2088)

private theorem l1184 (k : Nat) : ((v k 648 2089) ≠ 0) → ((v k 648 2089) ≠ 1) → ((v k 648 2089) ≠ 2) → ((v k 648 2089) ≠ 3) → False := allVals (v k 648 2089)

private theorem l1198 (k : Nat) : ((v k 648 2091) ≠ 0) → ((v k 648 2091) ≠ 1) → ((v k 648 2091) ≠ 2) → ((v k 648 2091) ≠ 3) → False := allVals (v k 648 2091)

private theorem l1205 (k : Nat) : ((v k 648 2092) ≠ 0) → ((v k 648 2092) ≠ 1) → ((v k 648 2092) ≠ 2) → ((v k 648 2092) ≠ 3) → False := allVals (v k 648 2092)

private theorem l1206 (k : Nat) : ((v k 648 2092) = 0) → ((v k 648 2092) = 1) → False := distinct01 (v k 648 2092)

private theorem l1207 (k : Nat) : ((v k 648 2092) = 0) → ((v k 648 2092) = 2) → False := distinct02 (v k 648 2092)

private theorem l1212 (k : Nat) : ((v k 648 2093) ≠ 0) → ((v k 648 2093) ≠ 1) → ((v k 648 2093) ≠ 2) → ((v k 648 2093) ≠ 3) → False := allVals (v k 648 2093)

private theorem l1219 (k : Nat) : ((v k 648 2094) ≠ 0) → ((v k 648 2094) ≠ 1) → ((v k 648 2094) ≠ 2) → ((v k 648 2094) ≠ 3) → False := allVals (v k 648 2094)

private theorem l1226 (k : Nat) : ((v k 648 2095) ≠ 0) → ((v k 648 2095) ≠ 1) → ((v k 648 2095) ≠ 2) → ((v k 648 2095) ≠ 3) → False := allVals (v k 648 2095)

private theorem l1240 (k : Nat) : ((v k 648 2097) ≠ 0) → ((v k 648 2097) ≠ 1) → ((v k 648 2097) ≠ 2) → ((v k 648 2097) ≠ 3) → False := allVals (v k 648 2097)

private theorem l1254 (k : Nat) : ((v k 648 2099) ≠ 0) → ((v k 648 2099) ≠ 1) → ((v k 648 2099) ≠ 2) → ((v k 648 2099) ≠ 3) → False := allVals (v k 648 2099)

private theorem l1261 (k : Nat) : ((v k 648 2100) ≠ 0) → ((v k 648 2100) ≠ 1) → ((v k 648 2100) ≠ 2) → ((v k 648 2100) ≠ 3) → False := allVals (v k 648 2100)

private theorem l1276 (k : Nat) : ((v k 648 2114) = 0) → ((v k 648 2114) = 1) → False := distinct01 (v k 648 2114)

private theorem l1277 (k : Nat) : ((v k 648 2114) = 0) → ((v k 648 2114) = 2) → False := distinct02 (v k 648 2114)

private theorem l1279 (k : Nat) : ((v k 648 2114) = 1) → ((v k 648 2114) = 2) → False := distinct12 (v k 648 2114)

private theorem l1282 (k : Nat) : ((v k 648 2115) ≠ 0) → ((v k 648 2115) ≠ 1) → ((v k 648 2115) ≠ 2) → ((v k 648 2115) ≠ 3) → False := allVals (v k 648 2115)

private theorem l1289 (k : Nat) : ((v k 648 2116) ≠ 0) → ((v k 648 2116) ≠ 1) → ((v k 648 2116) ≠ 2) → ((v k 648 2116) ≠ 3) → False := allVals (v k 648 2116)

private theorem l1290 (k : Nat) : ((v k 648 2116) = 0) → ((v k 648 2116) = 1) → False := distinct01 (v k 648 2116)

private theorem l1291 (k : Nat) : ((v k 648 2116) = 0) → ((v k 648 2116) = 2) → False := distinct02 (v k 648 2116)

private theorem l1296 (k : Nat) : ((v k 648 2117) ≠ 0) → ((v k 648 2117) ≠ 1) → ((v k 648 2117) ≠ 2) → ((v k 648 2117) ≠ 3) → False := allVals (v k 648 2117)

private theorem l1303 (k : Nat) : ((v k 648 2118) ≠ 0) → ((v k 648 2118) ≠ 1) → ((v k 648 2118) ≠ 2) → ((v k 648 2118) ≠ 3) → False := allVals (v k 648 2118)

private theorem l1310 (k : Nat) : ((v k 648 2119) ≠ 0) → ((v k 648 2119) ≠ 1) → ((v k 648 2119) ≠ 2) → ((v k 648 2119) ≠ 3) → False := allVals (v k 648 2119)

private theorem l1324 (k : Nat) : ((v k 648 2121) ≠ 0) → ((v k 648 2121) ≠ 1) → ((v k 648 2121) ≠ 2) → ((v k 648 2121) ≠ 3) → False := allVals (v k 648 2121)

private theorem l1345 (k : Nat) : ((v k 648 2125) ≠ 0) → ((v k 648 2125) ≠ 1) → ((v k 648 2125) ≠ 2) → ((v k 648 2125) ≠ 3) → False := allVals (v k 648 2125)

private theorem l1359 (k : Nat) : ((v k 648 2127) ≠ 0) → ((v k 648 2127) ≠ 1) → ((v k 648 2127) ≠ 2) → ((v k 648 2127) ≠ 3) → False := allVals (v k 648 2127)

private theorem l1366 (k : Nat) : ((v k 648 2128) ≠ 0) → ((v k 648 2128) ≠ 1) → ((v k 648 2128) ≠ 2) → ((v k 648 2128) ≠ 3) → False := allVals (v k 648 2128)

private theorem l1380 (k : Nat) : ((v k 648 2130) ≠ 0) → ((v k 648 2130) ≠ 1) → ((v k 648 2130) ≠ 2) → ((v k 648 2130) ≠ 3) → False := allVals (v k 648 2130)

private theorem l1387 (k : Nat) : ((v k 648 2131) ≠ 0) → ((v k 648 2131) ≠ 1) → ((v k 648 2131) ≠ 2) → ((v k 648 2131) ≠ 3) → False := allVals (v k 648 2131)

private theorem l1401 (k : Nat) : ((v k 648 2133) ≠ 0) → ((v k 648 2133) ≠ 1) → ((v k 648 2133) ≠ 2) → ((v k 648 2133) ≠ 3) → False := allVals (v k 648 2133)

private theorem l1417 (k : Nat) : ((v k 1296 4162) = 0) → ((v k 1296 4162) = 2) → False := distinct02 (v k 1296 4162)

private theorem l1422 (k : Nat) : ((v k 1296 4163) ≠ 0) → ((v k 1296 4163) ≠ 1) → ((v k 1296 4163) ≠ 2) → ((v k 1296 4163) ≠ 3) → False := allVals (v k 1296 4163)

private theorem l1429 (k : Nat) : ((v k 1296 4164) ≠ 0) → ((v k 1296 4164) ≠ 1) → ((v k 1296 4164) ≠ 2) → ((v k 1296 4164) ≠ 3) → False := allVals (v k 1296 4164)

private theorem l1450 (k : Nat) : ((v k 1296 4180) ≠ 0) → ((v k 1296 4180) ≠ 1) → ((v k 1296 4180) ≠ 2) → ((v k 1296 4180) ≠ 3) → False := allVals (v k 1296 4180)

private theorem l1457 (k : Nat) : ((v k 1296 4181) ≠ 0) → ((v k 1296 4181) ≠ 1) → ((v k 1296 4181) ≠ 2) → ((v k 1296 4181) ≠ 3) → False := allVals (v k 1296 4181)

private theorem l1464 (k : Nat) : ((v k 1296 4182) ≠ 0) → ((v k 1296 4182) ≠ 1) → ((v k 1296 4182) ≠ 2) → ((v k 1296 4182) ≠ 3) → False := allVals (v k 1296 4182)

private theorem l1480 (k : Nat) : ((v k 1296 4185) = 0) → ((v k 1296 4185) = 2) → False := distinct02 (v k 1296 4185)

private theorem l1485 (k : Nat) : ((v k 1296 4186) ≠ 0) → ((v k 1296 4186) ≠ 1) → ((v k 1296 4186) ≠ 2) → ((v k 1296 4186) ≠ 3) → False := allVals (v k 1296 4186)

private theorem l1487 (k : Nat) : ((v k 1296 4186) = 0) → ((v k 1296 4186) = 2) → False := distinct02 (v k 1296 4186)

private theorem l1492 (k : Nat) : ((v k 1296 4187) ≠ 0) → ((v k 1296 4187) ≠ 1) → ((v k 1296 4187) ≠ 2) → ((v k 1296 4187) ≠ 3) → False := allVals (v k 1296 4187)

private theorem l1499 (k : Nat) : ((v k 1296 4188) ≠ 0) → ((v k 1296 4188) ≠ 1) → ((v k 1296 4188) ≠ 2) → ((v k 1296 4188) ≠ 3) → False := allVals (v k 1296 4188)

private theorem l1520 (k : Nat) : ((v k 1296 4192) ≠ 0) → ((v k 1296 4192) ≠ 1) → ((v k 1296 4192) ≠ 2) → ((v k 1296 4192) ≠ 3) → False := allVals (v k 1296 4192)

private theorem l1522 (k : Nat) : ((v k 1296 4192) = 0) → ((v k 1296 4192) = 2) → False := distinct02 (v k 1296 4192)

private theorem l1527 (k : Nat) : ((v k 1296 4193) ≠ 0) → ((v k 1296 4193) ≠ 1) → ((v k 1296 4193) ≠ 2) → ((v k 1296 4193) ≠ 3) → False := allVals (v k 1296 4193)

private theorem l1534 (k : Nat) : ((v k 1296 4194) ≠ 0) → ((v k 1296 4194) ≠ 1) → ((v k 1296 4194) ≠ 2) → ((v k 1296 4194) ≠ 3) → False := allVals (v k 1296 4194)

private theorem l1541 (k : Nat) : ((v k 1296 4195) ≠ 0) → ((v k 1296 4195) ≠ 1) → ((v k 1296 4195) ≠ 2) → ((v k 1296 4195) ≠ 3) → False := allVals (v k 1296 4195)

private theorem l1555 (k : Nat) : ((v k 1296 4197) ≠ 0) → ((v k 1296 4197) ≠ 1) → ((v k 1296 4197) ≠ 2) → ((v k 1296 4197) ≠ 3) → False := allVals (v k 1296 4197)

private theorem l1564 (k : Nat) : ((v k 1296 4198) = 0) → ((v k 1296 4198) = 2) → False := distinct02 (v k 1296 4198)

private theorem l1569 (k : Nat) : ((v k 1296 4199) ≠ 0) → ((v k 1296 4199) ≠ 1) → ((v k 1296 4199) ≠ 2) → ((v k 1296 4199) ≠ 3) → False := allVals (v k 1296 4199)

private theorem l1576 (k : Nat) : ((v k 1296 4200) ≠ 0) → ((v k 1296 4200) ≠ 1) → ((v k 1296 4200) ≠ 2) → ((v k 1296 4200) ≠ 3) → False := allVals (v k 1296 4200)

private theorem l1597 (k : Nat) : ((v k 1296 4234) ≠ 0) → ((v k 1296 4234) ≠ 1) → ((v k 1296 4234) ≠ 2) → ((v k 1296 4234) ≠ 3) → False := allVals (v k 1296 4234)

private theorem l1599 (k : Nat) : ((v k 1296 4234) = 0) → ((v k 1296 4234) = 2) → False := distinct02 (v k 1296 4234)

private theorem l1604 (k : Nat) : ((v k 1296 4235) ≠ 0) → ((v k 1296 4235) ≠ 1) → ((v k 1296 4235) ≠ 2) → ((v k 1296 4235) ≠ 3) → False := allVals (v k 1296 4235)

private theorem l1611 (k : Nat) : ((v k 1296 4236) ≠ 0) → ((v k 1296 4236) ≠ 1) → ((v k 1296 4236) ≠ 2) → ((v k 1296 4236) ≠ 3) → False := allVals (v k 1296 4236)

private theorem l1632 (k : Nat) : ((v k 1296 4240) ≠ 0) → ((v k 1296 4240) ≠ 1) → ((v k 1296 4240) ≠ 2) → ((v k 1296 4240) ≠ 3) → False := allVals (v k 1296 4240)

private theorem l1634 (k : Nat) : ((v k 1296 4240) = 0) → ((v k 1296 4240) = 2) → False := distinct02 (v k 1296 4240)

private theorem l1639 (k : Nat) : ((v k 1296 4241) ≠ 0) → ((v k 1296 4241) ≠ 1) → ((v k 1296 4241) ≠ 2) → ((v k 1296 4241) ≠ 3) → False := allVals (v k 1296 4241)

private theorem l1646 (k : Nat) : ((v k 1296 4242) ≠ 0) → ((v k 1296 4242) ≠ 1) → ((v k 1296 4242) ≠ 2) → ((v k 1296 4242) ≠ 3) → False := allVals (v k 1296 4242)

private theorem l1667 (k : Nat) : ((v k 1296 4252) ≠ 0) → ((v k 1296 4252) ≠ 1) → ((v k 1296 4252) ≠ 2) → ((v k 1296 4252) ≠ 3) → False := allVals (v k 1296 4252)

private theorem l1669 (k : Nat) : ((v k 1296 4252) = 0) → ((v k 1296 4252) = 2) → False := distinct02 (v k 1296 4252)

private theorem l1674 (k : Nat) : ((v k 1296 4253) ≠ 0) → ((v k 1296 4253) ≠ 1) → ((v k 1296 4253) ≠ 2) → ((v k 1296 4253) ≠ 3) → False := allVals (v k 1296 4253)

private theorem l1681 (k : Nat) : ((v k 1296 4254) ≠ 0) → ((v k 1296 4254) ≠ 1) → ((v k 1296 4254) ≠ 2) → ((v k 1296 4254) ≠ 3) → False := allVals (v k 1296 4254)

private theorem l1702 (k : Nat) : ((v k 1296 4258) ≠ 0) → ((v k 1296 4258) ≠ 1) → ((v k 1296 4258) ≠ 2) → ((v k 1296 4258) ≠ 3) → False := allVals (v k 1296 4258)

private theorem l1704 (k : Nat) : ((v k 1296 4258) = 0) → ((v k 1296 4258) = 2) → False := distinct02 (v k 1296 4258)

private theorem l1709 (k : Nat) : ((v k 1296 4259) ≠ 0) → ((v k 1296 4259) ≠ 1) → ((v k 1296 4259) ≠ 2) → ((v k 1296 4259) ≠ 3) → False := allVals (v k 1296 4259)

private theorem l1716 (k : Nat) : ((v k 1296 4260) ≠ 0) → ((v k 1296 4260) ≠ 1) → ((v k 1296 4260) ≠ 2) → ((v k 1296 4260) ≠ 3) → False := allVals (v k 1296 4260)

private theorem l1723 (k : Nat) : ((v k 1296 4261) ≠ 0) → ((v k 1296 4261) ≠ 1) → ((v k 1296 4261) ≠ 2) → ((v k 1296 4261) ≠ 3) → False := allVals (v k 1296 4261)

private theorem l1737 (k : Nat) : ((v k 1296 4263) ≠ 0) → ((v k 1296 4263) ≠ 1) → ((v k 1296 4263) ≠ 2) → ((v k 1296 4263) ≠ 3) → False := allVals (v k 1296 4263)

private theorem l1746 (k : Nat) : ((v k 1296 4264) = 0) → ((v k 1296 4264) = 2) → False := distinct02 (v k 1296 4264)

private theorem l1751 (k : Nat) : ((v k 1296 4265) ≠ 0) → ((v k 1296 4265) ≠ 1) → ((v k 1296 4265) ≠ 2) → ((v k 1296 4265) ≠ 3) → False := allVals (v k 1296 4265)

private theorem l1758 (k : Nat) : ((v k 1296 4266) ≠ 0) → ((v k 1296 4266) ≠ 1) → ((v k 1296 4266) ≠ 2) → ((v k 1296 4266) ≠ 3) → False := allVals (v k 1296 4266)

private theorem l1767 (k : Nat) : ((v k 18 59) = 1) → ((v k 18 58) ≠ 0) → False := money10 (v k 18 58) (eqAt k 3 58)

private theorem l1769 (k : Nat) : ((v k 18 59) = 2) → ((v k 18 58) ≠ 0) → False := money20 (v k 18 58) (eqAt k 3 58)

private theorem l1772 (k : Nat) : ((v k 18 59) = 3) → ((v k 18 58) ≠ 0) → False := money30 (v k 18 58) (eqAt k 3 58)

private theorem l1777 (k : Nat) : ((v k 24 77) = 1) → ((v k 24 76) ≠ 0) → False := money10 (v k 24 76) (eqAt k 4 76)

private theorem l1779 (k : Nat) : ((v k 24 77) = 2) → ((v k 24 76) ≠ 0) → False := money20 (v k 24 76) (eqAt k 4 76)

private theorem l1780 (k : Nat) : ((v k 24 77) = 2) → ((v k 24 76) ≠ 1) → False := money21 (v k 24 76) (eqAt k 4 76)

private theorem l1782 (k : Nat) : ((v k 24 77) = 3) → ((v k 24 76) ≠ 0) → False := money30 (v k 24 76) (eqAt k 4 76)

private theorem l1783 (k : Nat) : ((v k 24 77) = 3) → ((v k 24 76) ≠ 1) → False := money31 (v k 24 76) (eqAt k 4 76)

private theorem l1786 (k : Nat) : ((v k 24 78) = 0) → ((v k 12 39) = 0) → False := m23x01 (v k 24 77) (v k 12 39) (v k 8 26) (eqAt k 4 77)

private theorem l1805 (k : Nat) : ((v k 24 79) = 1) → ((v k 24 78) ≠ 0) → False := money10 (v k 24 78) (eqAt k 4 78)

private theorem l1807 (k : Nat) : ((v k 24 79) = 2) → ((v k 24 78) ≠ 0) → False := money20 (v k 24 78) (eqAt k 4 78)

private theorem l1810 (k : Nat) : ((v k 24 79) = 3) → ((v k 24 78) ≠ 0) → False := money30 (v k 24 78) (eqAt k 4 78)

private theorem l1815 (k : Nat) : ((v k 36 115) = 1) → ((v k 36 114) ≠ 0) → False := money10 (v k 36 114) (eqAt k 6 114)

private theorem l1824 (k : Nat) : ((v k 36 116) = 0) → ((v k 18 58) = 0) → False := m2x01 (v k 36 115) (v k 18 58) (eqAt k 6 115)

private theorem l1831 (k : Nat) : ((v k 36 116) = 2) → ((v k 36 115) ≠ 1) → ((v k 18 58) ≠ 1) → False := m2y21 (v k 36 115) (v k 18 58) (eqAt k 6 115)

private theorem l1835 (k : Nat) : ((v k 36 116) = 3) → ((v k 36 115) ≠ 1) → ((v k 18 58) ≠ 1) → False := m2y31 (v k 36 115) (v k 18 58) (eqAt k 6 115)

private theorem l1836 (k : Nat) : ((v k 36 116) = 3) → ((v k 36 115) ≠ 2) → ((v k 18 58) ≠ 2) → False := m2y32 (v k 36 115) (v k 18 58) (eqAt k 6 115)

private theorem l1841 (k : Nat) : ((v k 36 117) = 1) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y10 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1844 (k : Nat) : ((v k 36 117) = 2) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y20 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1848 (k : Nat) : ((v k 36 117) = 3) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y30 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1851 (k : Nat) : ((v k 48 154) = 0) → ((v k 48 153) = 0) → False := m2x00 (v k 48 153) (v k 24 77) (eqAt k 8 153)

private theorem l1854 (k : Nat) : ((v k 48 154) = 1) → ((v k 24 77) = 1) → False := m2x11 (v k 48 153) (v k 24 77) (eqAt k 8 153)

private theorem l1867 (k : Nat) : ((v k 48 155) = 1) → ((v k 48 154) ≠ 0) → False := money10 (v k 48 154) (eqAt k 8 154)

private theorem l1870 (k : Nat) : ((v k 48 155) = 2) → ((v k 48 154) ≠ 1) → False := money21 (v k 48 154) (eqAt k 8 154)

private theorem l1873 (k : Nat) : ((v k 48 155) = 3) → ((v k 48 154) ≠ 1) → False := money31 (v k 48 154) (eqAt k 8 154)

private theorem l1876 (k : Nat) : ((v k 48 156) = 0) → ((v k 24 78) = 0) → False := m23x01 (v k 48 155) (v k 24 78) (v k 16 52) (eqAt k 8 155)

private theorem l1895 (k : Nat) : ((v k 48 157) = 1) → ((v k 48 156) ≠ 0) → False := money10 (v k 48 156) (eqAt k 8 156)

private theorem l1897 (k : Nat) : ((v k 48 157) = 2) → ((v k 48 156) ≠ 0) → False := money20 (v k 48 156) (eqAt k 8 156)

private theorem l1898 (k : Nat) : ((v k 48 157) = 2) → ((v k 48 156) ≠ 1) → False := money21 (v k 48 156) (eqAt k 8 156)

private theorem l1900 (k : Nat) : ((v k 48 157) = 3) → ((v k 48 156) ≠ 0) → False := money30 (v k 48 156) (eqAt k 8 156)

private theorem l1902 (k : Nat) : ((v k 48 157) = 3) → ((v k 48 156) ≠ 2) → False := money32 (v k 48 156) (eqAt k 8 156)

private theorem l1904 (k : Nat) : ((v k 48 158) = 0) → ((v k 24 79) = 0) → False := m2x01 (v k 48 157) (v k 24 79) (eqAt k 8 157)

private theorem l1905 (k : Nat) : ((v k 48 158) = 1) → ((v k 48 157) = 1) → False := m2x10 (v k 48 157) (v k 24 79) (eqAt k 8 157)

private theorem l1916 (k : Nat) : ((v k 48 158) = 3) → ((v k 48 157) ≠ 2) → ((v k 24 79) ≠ 2) → False := m2y32 (v k 48 157) (v k 24 79) (eqAt k 8 157)

private theorem l1919 (k : Nat) : ((v k 54 174) = 0) → ((v k 18 58) = 0) → False := m23x02 (v k 54 173) (v k 27 87) (v k 18 58) (eqAt k 9 173)

private theorem l1937 (k : Nat) : ((v k 54 175) = 1) → ((v k 54 174) ≠ 0) → False := money10 (v k 54 174) (eqAt k 9 174)

private theorem l1939 (k : Nat) : ((v k 54 175) = 2) → ((v k 54 174) ≠ 0) → False := money20 (v k 54 174) (eqAt k 9 174)

private theorem l1942 (k : Nat) : ((v k 54 175) = 3) → ((v k 54 174) ≠ 0) → False := money30 (v k 54 174) (eqAt k 9 174)

private theorem l1945 (k : Nat) : ((v k 54 177) = 0) → ((v k 54 176) = 0) → False := m3x00 (v k 54 176) (v k 18 59) (eqAt k 9 176)

private theorem l1946 (k : Nat) : ((v k 54 177) = 0) → ((v k 18 59) = 0) → False := m3x01 (v k 54 176) (v k 18 59) (eqAt k 9 176)

private theorem l1961 (k : Nat) : ((v k 72 228) = 0) → ((v k 24 76) = 0) → False := m23x02 (v k 72 227) (v k 36 114) (v k 24 76) (eqAt k 12 227)

private theorem l1979 (k : Nat) : ((v k 72 229) = 1) → ((v k 72 228) ≠ 0) → False := money10 (v k 72 228) (eqAt k 12 228)

private theorem l1981 (k : Nat) : ((v k 72 229) = 2) → ((v k 72 228) ≠ 0) → False := money20 (v k 72 228) (eqAt k 12 228)

private theorem l1984 (k : Nat) : ((v k 72 229) = 3) → ((v k 72 228) ≠ 0) → False := money30 (v k 72 228) (eqAt k 12 228)

private theorem l1988 (k : Nat) : ((v k 72 231) = 0) → ((v k 24 77) = 0) → False := m3x01 (v k 72 230) (v k 24 77) (eqAt k 12 230)

private theorem l2004 (k : Nat) : ((v k 72 232) = 1) → ((v k 36 116) = 1) → False := m2x11 (v k 72 231) (v k 36 116) (eqAt k 12 231)

private theorem l2008 (k : Nat) : ((v k 72 232) = 2) → ((v k 72 231) ≠ 0) → ((v k 36 116) ≠ 0) → False := m2y20 (v k 72 231) (v k 36 116) (eqAt k 12 231)

private theorem l2012 (k : Nat) : ((v k 72 232) = 3) → ((v k 72 231) ≠ 0) → ((v k 36 116) ≠ 0) → False := m2y30 (v k 72 231) (v k 36 116) (eqAt k 12 231)

private theorem l2015 (k : Nat) : ((v k 72 233) = 0) → ((v k 72 232) = 0) → False := monex00 (v k 72 232) (eqAt k 12 232)

private theorem l2025 (k : Nat) : ((v k 72 234) = 0) → ((v k 72 233) = 0) → False := m23x00 (v k 72 233) (v k 36 117) (v k 24 78) (eqAt k 12 233)

private theorem l2026 (k : Nat) : ((v k 72 234) = 0) → ((v k 36 117) = 0) → False := m23x01 (v k 72 233) (v k 36 117) (v k 24 78) (eqAt k 12 233)

private theorem l2031 (k : Nat) : ((v k 72 234) = 1) → ((v k 72 233) ≠ 0) → ((v k 36 117) ≠ 0) → ((v k 24 78) ≠ 0) → False := m23y10 (v k 72 233) (v k 36 117) (v k 24 78) (eqAt k 12 233)

private theorem l2035 (k : Nat) : ((v k 72 234) = 2) → ((v k 72 233) ≠ 0) → ((v k 36 117) ≠ 0) → ((v k 24 78) ≠ 0) → False := m23y20 (v k 72 233) (v k 36 117) (v k 24 78) (eqAt k 12 233)

private theorem l2040 (k : Nat) : ((v k 72 234) = 3) → ((v k 72 233) ≠ 0) → ((v k 36 117) ≠ 0) → ((v k 24 78) ≠ 0) → False := m23y30 (v k 72 233) (v k 36 117) (v k 24 78) (eqAt k 12 233)

private theorem l2043 (k : Nat) : ((v k 72 235) = 0) → ((v k 72 234) = 0) → False := monex00 (v k 72 234) (eqAt k 12 234)

private theorem l2045 (k : Nat) : ((v k 72 235) = 1) → ((v k 72 234) ≠ 0) → False := money10 (v k 72 234) (eqAt k 12 234)

private theorem l2047 (k : Nat) : ((v k 72 235) = 2) → ((v k 72 234) ≠ 0) → False := money20 (v k 72 234) (eqAt k 12 234)

private theorem l2048 (k : Nat) : ((v k 72 235) = 2) → ((v k 72 234) ≠ 1) → False := money21 (v k 72 234) (eqAt k 12 234)

private theorem l2050 (k : Nat) : ((v k 72 235) = 3) → ((v k 72 234) ≠ 0) → False := money30 (v k 72 234) (eqAt k 12 234)

private theorem l2051 (k : Nat) : ((v k 72 235) = 3) → ((v k 72 234) ≠ 1) → False := money31 (v k 72 234) (eqAt k 12 234)

private theorem l2053 (k : Nat) : ((v k 72 236) = 0) → ((v k 72 235) = 0) → False := m2x00 (v k 72 235) (v k 36 118) (eqAt k 12 235)

private theorem l2068 (k : Nat) : ((v k 72 237) = 0) → ((v k 24 79) = 0) → False := m3x01 (v k 72 236) (v k 24 79) (eqAt k 12 236)

private theorem l2083 (k : Nat) : ((v k 108 342) = 0) → ((v k 36 114) = 0) → False := m23x02 (v k 108 341) (v k 54 171) (v k 36 114) (eqAt k 18 341)

private theorem l2101 (k : Nat) : ((v k 108 343) = 1) → ((v k 108 342) ≠ 0) → False := money10 (v k 108 342) (eqAt k 18 342)

private theorem l2103 (k : Nat) : ((v k 108 343) = 2) → ((v k 108 342) ≠ 0) → False := money20 (v k 108 342) (eqAt k 18 342)

private theorem l2106 (k : Nat) : ((v k 108 343) = 3) → ((v k 108 342) ≠ 0) → False := money30 (v k 108 342) (eqAt k 18 342)

private theorem l2108 (k : Nat) : ((v k 108 343) = 3) → ((v k 108 342) ≠ 2) → False := money32 (v k 108 342) (eqAt k 18 342)

private theorem l2109 (k : Nat) : ((v k 108 344) = 0) → ((v k 108 343) = 0) → False := m2x00 (v k 108 343) (v k 54 172) (eqAt k 18 343)

private theorem l2126 (k : Nat) : ((v k 108 345) = 1) → ((v k 36 115) = 1) → False := m3x11 (v k 108 344) (v k 36 115) (eqAt k 18 344)

private theorem l2130 (k : Nat) : ((v k 108 345) = 2) → ((v k 108 344) ≠ 0) → ((v k 36 115) ≠ 0) → False := m3y20 (v k 108 344) (v k 36 115) (eqAt k 18 344)

private theorem l2134 (k : Nat) : ((v k 108 345) = 3) → ((v k 108 344) ≠ 0) → ((v k 36 115) ≠ 0) → False := m3y30 (v k 108 344) (v k 36 115) (eqAt k 18 344)

private theorem l2137 (k : Nat) : ((v k 108 346) = 0) → ((v k 108 345) = 0) → False := m2x00 (v k 108 345) (v k 54 173) (eqAt k 18 345)

private theorem l2153 (k : Nat) : ((v k 108 347) = 1) → ((v k 108 346) ≠ 0) → False := money10 (v k 108 346) (eqAt k 18 346)

private theorem l2155 (k : Nat) : ((v k 108 347) = 2) → ((v k 108 346) ≠ 0) → False := money20 (v k 108 346) (eqAt k 18 346)

private theorem l2156 (k : Nat) : ((v k 108 347) = 2) → ((v k 108 346) ≠ 1) → False := money21 (v k 108 346) (eqAt k 18 346)

private theorem l2158 (k : Nat) : ((v k 108 347) = 3) → ((v k 108 346) ≠ 0) → False := money30 (v k 108 346) (eqAt k 18 346)

private theorem l2159 (k : Nat) : ((v k 108 347) = 3) → ((v k 108 346) ≠ 1) → False := money31 (v k 108 346) (eqAt k 18 346)

private theorem l2161 (k : Nat) : ((v k 108 348) = 0) → ((v k 108 347) = 0) → False := m23x00 (v k 108 347) (v k 54 174) (v k 36 116) (eqAt k 18 347)

private theorem l2162 (k : Nat) : ((v k 108 348) = 0) → ((v k 54 174) = 0) → False := m23x01 (v k 108 347) (v k 54 174) (v k 36 116) (eqAt k 18 347)

private theorem l2166 (k : Nat) : ((v k 108 348) = 1) → ((v k 36 116) = 1) → False := m23x12 (v k 108 347) (v k 54 174) (v k 36 116) (eqAt k 18 347)

private theorem l2170 (k : Nat) : ((v k 108 348) = 2) → ((v k 36 116) = 2) → False := m23x22 (v k 108 347) (v k 54 174) (v k 36 116) (eqAt k 18 347)

private theorem l2181 (k : Nat) : ((v k 108 349) = 1) → ((v k 108 348) ≠ 0) → False := money10 (v k 108 348) (eqAt k 18 348)

private theorem l2183 (k : Nat) : ((v k 108 349) = 2) → ((v k 108 348) ≠ 0) → False := money20 (v k 108 348) (eqAt k 18 348)

private theorem l2184 (k : Nat) : ((v k 108 349) = 2) → ((v k 108 348) ≠ 1) → False := money21 (v k 108 348) (eqAt k 18 348)

private theorem l2186 (k : Nat) : ((v k 108 349) = 3) → ((v k 108 348) ≠ 0) → False := money30 (v k 108 348) (eqAt k 18 348)

private theorem l2187 (k : Nat) : ((v k 108 349) = 3) → ((v k 108 348) ≠ 1) → False := money31 (v k 108 348) (eqAt k 18 348)

private theorem l2188 (k : Nat) : ((v k 108 349) = 3) → ((v k 108 348) ≠ 2) → False := money32 (v k 108 348) (eqAt k 18 348)

private theorem l2189 (k : Nat) : ((v k 108 350) = 0) → ((v k 108 349) = 0) → False := m2x00 (v k 108 349) (v k 54 175) (eqAt k 18 349)

private theorem l2190 (k : Nat) : ((v k 108 350) = 0) → ((v k 54 175) = 0) → False := m2x01 (v k 108 349) (v k 54 175) (eqAt k 18 349)

private theorem l2191 (k : Nat) : ((v k 108 350) = 1) → ((v k 108 349) = 1) → False := m2x10 (v k 108 349) (v k 54 175) (eqAt k 18 349)

private theorem l2197 (k : Nat) : ((v k 108 350) = 2) → ((v k 108 349) ≠ 1) → ((v k 54 175) ≠ 1) → False := m2y21 (v k 108 349) (v k 54 175) (eqAt k 18 349)

private theorem l2201 (k : Nat) : ((v k 108 350) = 3) → ((v k 108 349) ≠ 1) → ((v k 54 175) ≠ 1) → False := m2y31 (v k 108 349) (v k 54 175) (eqAt k 18 349)

private theorem l2204 (k : Nat) : ((v k 108 351) = 0) → ((v k 36 117) = 0) → False := m3x01 (v k 108 350) (v k 36 117) (eqAt k 18 350)

private theorem l2207 (k : Nat) : ((v k 108 351) = 1) → ((v k 108 350) ≠ 0) → ((v k 36 117) ≠ 0) → False := m3y10 (v k 108 350) (v k 36 117) (eqAt k 18 350)

private theorem l2210 (k : Nat) : ((v k 108 351) = 2) → ((v k 108 350) ≠ 0) → ((v k 36 117) ≠ 0) → False := m3y20 (v k 108 350) (v k 36 117) (eqAt k 18 350)

private theorem l2214 (k : Nat) : ((v k 108 351) = 3) → ((v k 108 350) ≠ 0) → ((v k 36 117) ≠ 0) → False := m3y30 (v k 108 350) (v k 36 117) (eqAt k 18 350)

private theorem l2217 (k : Nat) : ((v k 108 352) = 0) → ((v k 108 351) = 0) → False := m2x00 (v k 108 351) (v k 54 176) (eqAt k 18 351)

private theorem l2221 (k : Nat) : ((v k 108 352) = 1) → ((v k 108 351) ≠ 0) → ((v k 54 176) ≠ 0) → False := m2y10 (v k 108 351) (v k 54 176) (eqAt k 18 351)

private theorem l2224 (k : Nat) : ((v k 108 352) = 2) → ((v k 108 351) ≠ 0) → ((v k 54 176) ≠ 0) → False := m2y20 (v k 108 351) (v k 54 176) (eqAt k 18 351)

private theorem l2228 (k : Nat) : ((v k 108 352) = 3) → ((v k 108 351) ≠ 0) → ((v k 54 176) ≠ 0) → False := m2y30 (v k 108 351) (v k 54 176) (eqAt k 18 351)

private theorem l2231 (k : Nat) : ((v k 108 353) = 0) → ((v k 108 352) = 0) → False := monex00 (v k 108 352) (eqAt k 18 352)

private theorem l2233 (k : Nat) : ((v k 108 353) = 1) → ((v k 108 352) ≠ 0) → False := money10 (v k 108 352) (eqAt k 18 352)

private theorem l2235 (k : Nat) : ((v k 108 353) = 2) → ((v k 108 352) ≠ 0) → False := money20 (v k 108 352) (eqAt k 18 352)

private theorem l2236 (k : Nat) : ((v k 108 353) = 2) → ((v k 108 352) ≠ 1) → False := money21 (v k 108 352) (eqAt k 18 352)

private theorem l2238 (k : Nat) : ((v k 108 353) = 3) → ((v k 108 352) ≠ 0) → False := money30 (v k 108 352) (eqAt k 18 352)

private theorem l2239 (k : Nat) : ((v k 108 353) = 3) → ((v k 108 352) ≠ 1) → False := money31 (v k 108 352) (eqAt k 18 352)

private theorem l2241 (k : Nat) : ((v k 108 354) = 0) → ((v k 108 353) = 0) → False := m23x00 (v k 108 353) (v k 54 177) (v k 36 118) (eqAt k 18 353)

private theorem l2261 (k : Nat) : ((v k 108 355) = 1) → ((v k 108 354) ≠ 0) → False := money10 (v k 108 354) (eqAt k 18 354)

private theorem l2263 (k : Nat) : ((v k 108 355) = 2) → ((v k 108 354) ≠ 0) → False := money20 (v k 108 354) (eqAt k 18 354)

private theorem l2266 (k : Nat) : ((v k 108 355) = 3) → ((v k 108 354) ≠ 0) → False := money30 (v k 108 354) (eqAt k 18 354)

private theorem l2270 (k : Nat) : ((v k 144 458) = 0) → ((v k 72 229) = 0) → False := m2x01 (v k 144 457) (v k 72 229) (eqAt k 24 457)

private theorem l2287 (k : Nat) : ((v k 144 459) = 1) → ((v k 144 458) ≠ 0) → ((v k 48 153) ≠ 0) → False := m3y10 (v k 144 458) (v k 48 153) (eqAt k 24 458)

private theorem l2290 (k : Nat) : ((v k 144 459) = 2) → ((v k 144 458) ≠ 0) → ((v k 48 153) ≠ 0) → False := m3y20 (v k 144 458) (v k 48 153) (eqAt k 24 458)

private theorem l2294 (k : Nat) : ((v k 144 459) = 3) → ((v k 144 458) ≠ 0) → ((v k 48 153) ≠ 0) → False := m3y30 (v k 144 458) (v k 48 153) (eqAt k 24 458)

private theorem l2297 (k : Nat) : ((v k 144 460) = 0) → ((v k 144 459) = 0) → False := m2x00 (v k 144 459) (v k 72 230) (eqAt k 24 459)

private theorem l2313 (k : Nat) : ((v k 144 461) = 1) → ((v k 144 460) ≠ 0) → False := money10 (v k 144 460) (eqAt k 24 460)

private theorem l2315 (k : Nat) : ((v k 144 461) = 2) → ((v k 144 460) ≠ 0) → False := money20 (v k 144 460) (eqAt k 24 460)

private theorem l2316 (k : Nat) : ((v k 144 461) = 2) → ((v k 144 460) ≠ 1) → False := money21 (v k 144 460) (eqAt k 24 460)

private theorem l2318 (k : Nat) : ((v k 144 461) = 3) → ((v k 144 460) ≠ 0) → False := money30 (v k 144 460) (eqAt k 24 460)

private theorem l2322 (k : Nat) : ((v k 144 462) = 0) → ((v k 72 231) = 0) → False := m23x01 (v k 144 461) (v k 72 231) (v k 48 154) (eqAt k 24 461)

private theorem l2332 (k : Nat) : ((v k 144 462) = 2) → ((v k 144 461) ≠ 1) → ((v k 72 231) ≠ 1) → ((v k 48 154) ≠ 1) → False := m23y21 (v k 144 461) (v k 72 231) (v k 48 154) (eqAt k 24 461)

private theorem l2338 (k : Nat) : ((v k 144 462) = 3) → ((v k 144 461) ≠ 2) → ((v k 72 231) ≠ 2) → ((v k 48 154) ≠ 2) → False := m23y32 (v k 144 461) (v k 72 231) (v k 48 154) (eqAt k 24 461)

private theorem l2341 (k : Nat) : ((v k 144 463) = 1) → ((v k 144 462) ≠ 0) → False := money10 (v k 144 462) (eqAt k 24 462)

private theorem l2343 (k : Nat) : ((v k 144 463) = 2) → ((v k 144 462) ≠ 0) → False := money20 (v k 144 462) (eqAt k 24 462)

private theorem l2346 (k : Nat) : ((v k 144 463) = 3) → ((v k 144 462) ≠ 0) → False := money30 (v k 144 462) (eqAt k 24 462)

private theorem l2349 (k : Nat) : ((v k 144 464) = 0) → ((v k 144 463) = 0) → False := m2x00 (v k 144 463) (v k 72 232) (eqAt k 24 463)

private theorem l2357 (k : Nat) : ((v k 144 464) = 2) → ((v k 144 463) ≠ 1) → ((v k 72 232) ≠ 1) → False := m2y21 (v k 144 463) (v k 72 232) (eqAt k 24 463)

private theorem l2361 (k : Nat) : ((v k 144 464) = 3) → ((v k 144 463) ≠ 1) → ((v k 72 232) ≠ 1) → False := m2y31 (v k 144 463) (v k 72 232) (eqAt k 24 463)

private theorem l2364 (k : Nat) : ((v k 144 465) = 0) → ((v k 48 155) = 0) → False := m3x01 (v k 144 464) (v k 48 155) (eqAt k 24 464)

private theorem l2365 (k : Nat) : ((v k 144 465) = 1) → ((v k 144 464) = 1) → False := m3x10 (v k 144 464) (v k 48 155) (eqAt k 24 464)

private theorem l2378 (k : Nat) : ((v k 144 466) = 0) → ((v k 72 233) = 0) → False := m2x01 (v k 144 465) (v k 72 233) (eqAt k 24 465)

private theorem l2385 (k : Nat) : ((v k 144 466) = 2) → ((v k 144 465) ≠ 1) → ((v k 72 233) ≠ 1) → False := m2y21 (v k 144 465) (v k 72 233) (eqAt k 24 465)

private theorem l2392 (k : Nat) : ((v k 144 468) = 0) → ((v k 72 234) = 0) → False := m23x01 (v k 144 467) (v k 72 234) (v k 48 156) (eqAt k 24 467)

private theorem l2393 (k : Nat) : ((v k 144 468) = 0) → ((v k 48 156) = 0) → False := m23x02 (v k 144 467) (v k 72 234) (v k 48 156) (eqAt k 24 467)

private theorem l2409 (k : Nat) : ((v k 144 469) = 0) → ((v k 144 468) = 0) → False := monex00 (v k 144 468) (eqAt k 24 468)

private theorem l2411 (k : Nat) : ((v k 144 469) = 1) → ((v k 144 468) ≠ 0) → False := money10 (v k 144 468) (eqAt k 24 468)

private theorem l2413 (k : Nat) : ((v k 144 469) = 2) → ((v k 144 468) ≠ 0) → False := money20 (v k 144 468) (eqAt k 24 468)

private theorem l2414 (k : Nat) : ((v k 144 469) = 2) → ((v k 144 468) ≠ 1) → False := money21 (v k 144 468) (eqAt k 24 468)

private theorem l2416 (k : Nat) : ((v k 144 469) = 3) → ((v k 144 468) ≠ 0) → False := money30 (v k 144 468) (eqAt k 24 468)

private theorem l2417 (k : Nat) : ((v k 144 469) = 3) → ((v k 144 468) ≠ 1) → False := money31 (v k 144 468) (eqAt k 24 468)

private theorem l2420 (k : Nat) : ((v k 144 470) = 0) → ((v k 72 235) = 0) → False := m2x01 (v k 144 469) (v k 72 235) (eqAt k 24 469)

private theorem l2421 (k : Nat) : ((v k 144 470) = 1) → ((v k 144 469) = 1) → False := m2x10 (v k 144 469) (v k 72 235) (eqAt k 24 469)

private theorem l2427 (k : Nat) : ((v k 144 470) = 2) → ((v k 144 469) ≠ 1) → ((v k 72 235) ≠ 1) → False := m2y21 (v k 144 469) (v k 72 235) (eqAt k 24 469)

private theorem l2432 (k : Nat) : ((v k 144 470) = 3) → ((v k 144 469) ≠ 2) → ((v k 72 235) ≠ 2) → False := m2y32 (v k 144 469) (v k 72 235) (eqAt k 24 469)

private theorem l2434 (k : Nat) : ((v k 144 471) = 0) → ((v k 48 157) = 0) → False := m3x01 (v k 144 470) (v k 48 157) (eqAt k 24 470)

private theorem l2438 (k : Nat) : ((v k 144 471) = 2) → ((v k 144 470) = 2) → False := m3x20 (v k 144 470) (v k 48 157) (eqAt k 24 470)

private theorem l2451 (k : Nat) : ((v k 144 472) = 1) → ((v k 144 471) ≠ 0) → ((v k 72 236) ≠ 0) → False := m2y10 (v k 144 471) (v k 72 236) (eqAt k 24 471)

private theorem l2454 (k : Nat) : ((v k 144 472) = 2) → ((v k 144 471) ≠ 0) → ((v k 72 236) ≠ 0) → False := m2y20 (v k 144 471) (v k 72 236) (eqAt k 24 471)

private theorem l2458 (k : Nat) : ((v k 144 472) = 3) → ((v k 144 471) ≠ 0) → ((v k 72 236) ≠ 0) → False := m2y30 (v k 144 471) (v k 72 236) (eqAt k 24 471)

private theorem l2461 (k : Nat) : ((v k 144 473) = 0) → ((v k 144 472) = 0) → False := monex00 (v k 144 472) (eqAt k 24 472)

private theorem l2471 (k : Nat) : ((v k 144 474) = 0) → ((v k 144 473) = 0) → False := m23x00 (v k 144 473) (v k 72 237) (v k 48 158) (eqAt k 24 473)

private theorem l2480 (k : Nat) : ((v k 144 474) = 2) → ((v k 48 158) = 2) → False := m23x22 (v k 144 473) (v k 72 237) (v k 48 158) (eqAt k 24 473)

private theorem l2491 (k : Nat) : ((v k 162 523) = 1) → ((v k 162 522) ≠ 0) → False := money10 (v k 162 522) (eqAt k 27 522)

private theorem l2493 (k : Nat) : ((v k 162 523) = 2) → ((v k 162 522) ≠ 0) → False := money20 (v k 162 522) (eqAt k 27 522)

private theorem l2496 (k : Nat) : ((v k 162 523) = 3) → ((v k 162 522) ≠ 0) → False := money30 (v k 162 522) (eqAt k 27 522)

private theorem l2501 (k : Nat) : ((v k 162 529) = 1) → ((v k 162 528) ≠ 0) → False := money10 (v k 162 528) (eqAt k 27 528)

private theorem l2503 (k : Nat) : ((v k 162 529) = 2) → ((v k 162 528) ≠ 0) → False := money20 (v k 162 528) (eqAt k 27 528)

private theorem l2506 (k : Nat) : ((v k 162 529) = 3) → ((v k 162 528) ≠ 0) → False := money30 (v k 162 528) (eqAt k 27 528)

private theorem l2513 (k : Nat) : ((v k 162 531) = 1) → ((v k 162 530) ≠ 0) → ((v k 54 177) ≠ 0) → False := m3y10 (v k 162 530) (v k 54 177) (eqAt k 27 530)

private theorem l2516 (k : Nat) : ((v k 162 531) = 2) → ((v k 162 530) ≠ 0) → ((v k 54 177) ≠ 0) → False := m3y20 (v k 162 530) (v k 54 177) (eqAt k 27 530)

private theorem l2520 (k : Nat) : ((v k 162 531) = 3) → ((v k 162 530) ≠ 0) → ((v k 54 177) ≠ 0) → False := m3y30 (v k 162 530) (v k 54 177) (eqAt k 27 530)

private theorem l2524 (k : Nat) : ((v k 216 692) = 0) → ((v k 108 346) = 0) → False := m2x01 (v k 216 691) (v k 108 346) (eqAt k 36 691)

private theorem l2538 (k : Nat) : ((v k 216 693) = 0) → ((v k 72 231) = 0) → False := m3x01 (v k 216 692) (v k 72 231) (eqAt k 36 692)

private theorem l2555 (k : Nat) : ((v k 216 694) = 1) → ((v k 216 693) ≠ 0) → ((v k 108 347) ≠ 0) → False := m2y10 (v k 216 693) (v k 108 347) (eqAt k 36 693)

private theorem l2558 (k : Nat) : ((v k 216 694) = 2) → ((v k 216 693) ≠ 0) → ((v k 108 347) ≠ 0) → False := m2y20 (v k 216 693) (v k 108 347) (eqAt k 36 693)

private theorem l2562 (k : Nat) : ((v k 216 694) = 3) → ((v k 216 693) ≠ 0) → ((v k 108 347) ≠ 0) → False := m2y30 (v k 216 693) (v k 108 347) (eqAt k 36 693)

private theorem l2566 (k : Nat) : ((v k 216 696) = 0) → ((v k 108 348) = 0) → False := m23x01 (v k 216 695) (v k 108 348) (v k 72 232) (eqAt k 36 695)

private theorem l2585 (k : Nat) : ((v k 216 697) = 1) → ((v k 216 696) ≠ 0) → False := money10 (v k 216 696) (eqAt k 36 696)

private theorem l2587 (k : Nat) : ((v k 216 697) = 2) → ((v k 216 696) ≠ 0) → False := money20 (v k 216 696) (eqAt k 36 696)

private theorem l2588 (k : Nat) : ((v k 216 697) = 2) → ((v k 216 696) ≠ 1) → False := money21 (v k 216 696) (eqAt k 36 696)

private theorem l2590 (k : Nat) : ((v k 216 697) = 3) → ((v k 216 696) ≠ 0) → False := money30 (v k 216 696) (eqAt k 36 696)

private theorem l2592 (k : Nat) : ((v k 216 697) = 3) → ((v k 216 696) ≠ 2) → False := money32 (v k 216 696) (eqAt k 36 696)

private theorem l2593 (k : Nat) : ((v k 216 698) = 0) → ((v k 216 697) = 0) → False := m2x00 (v k 216 697) (v k 108 349) (eqAt k 36 697)

private theorem l2594 (k : Nat) : ((v k 216 698) = 0) → ((v k 108 349) = 0) → False := m2x01 (v k 216 697) (v k 108 349) (eqAt k 36 697)

private theorem l2596 (k : Nat) : ((v k 216 698) = 1) → ((v k 108 349) = 1) → False := m2x11 (v k 216 697) (v k 108 349) (eqAt k 36 697)

private theorem l2601 (k : Nat) : ((v k 216 698) = 2) → ((v k 216 697) ≠ 1) → ((v k 108 349) ≠ 1) → False := m2y21 (v k 216 697) (v k 108 349) (eqAt k 36 697)

private theorem l2606 (k : Nat) : ((v k 216 698) = 3) → ((v k 216 697) ≠ 2) → ((v k 108 349) ≠ 2) → False := m2y32 (v k 216 697) (v k 108 349) (eqAt k 36 697)

private theorem l2608 (k : Nat) : ((v k 216 699) = 0) → ((v k 72 233) = 0) → False := m3x01 (v k 216 698) (v k 72 233) (eqAt k 36 698)

private theorem l2611 (k : Nat) : ((v k 216 699) = 1) → ((v k 216 698) ≠ 0) → ((v k 72 233) ≠ 0) → False := m3y10 (v k 216 698) (v k 72 233) (eqAt k 36 698)

private theorem l2614 (k : Nat) : ((v k 216 699) = 2) → ((v k 216 698) ≠ 0) → ((v k 72 233) ≠ 0) → False := m3y20 (v k 216 698) (v k 72 233) (eqAt k 36 698)

private theorem l2615 (k : Nat) : ((v k 216 699) = 2) → ((v k 216 698) ≠ 1) → ((v k 72 233) ≠ 1) → False := m3y21 (v k 216 698) (v k 72 233) (eqAt k 36 698)

private theorem l2618 (k : Nat) : ((v k 216 699) = 3) → ((v k 216 698) ≠ 0) → ((v k 72 233) ≠ 0) → False := m3y30 (v k 216 698) (v k 72 233) (eqAt k 36 698)

private theorem l2619 (k : Nat) : ((v k 216 699) = 3) → ((v k 216 698) ≠ 1) → ((v k 72 233) ≠ 1) → False := m3y31 (v k 216 698) (v k 72 233) (eqAt k 36 698)

private theorem l2621 (k : Nat) : ((v k 216 700) = 0) → ((v k 216 699) = 0) → False := m2x00 (v k 216 699) (v k 108 350) (eqAt k 36 699)

private theorem l2624 (k : Nat) : ((v k 216 700) = 1) → ((v k 108 350) = 1) → False := m2x11 (v k 216 699) (v k 108 350) (eqAt k 36 699)

private theorem l2625 (k : Nat) : ((v k 216 700) = 1) → ((v k 216 699) ≠ 0) → ((v k 108 350) ≠ 0) → False := m2y10 (v k 216 699) (v k 108 350) (eqAt k 36 699)

private theorem l2628 (k : Nat) : ((v k 216 700) = 2) → ((v k 216 699) ≠ 0) → ((v k 108 350) ≠ 0) → False := m2y20 (v k 216 699) (v k 108 350) (eqAt k 36 699)

private theorem l2632 (k : Nat) : ((v k 216 700) = 3) → ((v k 216 699) ≠ 0) → ((v k 108 350) ≠ 0) → False := m2y30 (v k 216 699) (v k 108 350) (eqAt k 36 699)

private theorem l2635 (k : Nat) : ((v k 216 701) = 0) → ((v k 216 700) = 0) → False := monex00 (v k 216 700) (eqAt k 36 700)

private theorem l2637 (k : Nat) : ((v k 216 701) = 1) → ((v k 216 700) ≠ 0) → False := money10 (v k 216 700) (eqAt k 36 700)

private theorem l2639 (k : Nat) : ((v k 216 701) = 2) → ((v k 216 700) ≠ 0) → False := money20 (v k 216 700) (eqAt k 36 700)

private theorem l2640 (k : Nat) : ((v k 216 701) = 2) → ((v k 216 700) ≠ 1) → False := money21 (v k 216 700) (eqAt k 36 700)

private theorem l2642 (k : Nat) : ((v k 216 701) = 3) → ((v k 216 700) ≠ 0) → False := money30 (v k 216 700) (eqAt k 36 700)

private theorem l2643 (k : Nat) : ((v k 216 701) = 3) → ((v k 216 700) ≠ 1) → False := money31 (v k 216 700) (eqAt k 36 700)

private theorem l2645 (k : Nat) : ((v k 216 702) = 0) → ((v k 216 701) = 0) → False := m23x00 (v k 216 701) (v k 108 351) (v k 72 234) (eqAt k 36 701)

private theorem l2647 (k : Nat) : ((v k 216 702) = 0) → ((v k 72 234) = 0) → False := m23x02 (v k 216 701) (v k 108 351) (v k 72 234) (eqAt k 36 701)

private theorem l2648 (k : Nat) : ((v k 216 702) = 1) → ((v k 216 701) = 1) → False := m23x10 (v k 216 701) (v k 108 351) (v k 72 234) (eqAt k 36 701)

private theorem l2655 (k : Nat) : ((v k 216 702) = 2) → ((v k 216 701) ≠ 0) → ((v k 108 351) ≠ 0) → ((v k 72 234) ≠ 0) → False := m23y20 (v k 216 701) (v k 108 351) (v k 72 234) (eqAt k 36 701)

private theorem l2660 (k : Nat) : ((v k 216 702) = 3) → ((v k 216 701) ≠ 0) → ((v k 108 351) ≠ 0) → ((v k 72 234) ≠ 0) → False := m23y30 (v k 216 701) (v k 108 351) (v k 72 234) (eqAt k 36 701)

private theorem l2663 (k : Nat) : ((v k 216 703) = 0) → ((v k 216 702) = 0) → False := monex00 (v k 216 702) (eqAt k 36 702)

private theorem l2665 (k : Nat) : ((v k 216 703) = 1) → ((v k 216 702) ≠ 0) → False := money10 (v k 216 702) (eqAt k 36 702)

private theorem l2667 (k : Nat) : ((v k 216 703) = 2) → ((v k 216 702) ≠ 0) → False := money20 (v k 216 702) (eqAt k 36 702)

private theorem l2668 (k : Nat) : ((v k 216 703) = 2) → ((v k 216 702) ≠ 1) → False := money21 (v k 216 702) (eqAt k 36 702)

private theorem l2670 (k : Nat) : ((v k 216 703) = 3) → ((v k 216 702) ≠ 0) → False := money30 (v k 216 702) (eqAt k 36 702)

private theorem l2671 (k : Nat) : ((v k 216 703) = 3) → ((v k 216 702) ≠ 1) → False := money31 (v k 216 702) (eqAt k 36 702)

private theorem l2673 (k : Nat) : ((v k 216 704) = 0) → ((v k 216 703) = 0) → False := m2x00 (v k 216 703) (v k 108 352) (eqAt k 36 703)

private theorem l2674 (k : Nat) : ((v k 216 704) = 0) → ((v k 108 352) = 0) → False := m2x01 (v k 216 703) (v k 108 352) (eqAt k 36 703)

private theorem l2675 (k : Nat) : ((v k 216 704) = 1) → ((v k 216 703) = 1) → False := m2x10 (v k 216 703) (v k 108 352) (eqAt k 36 703)

private theorem l2681 (k : Nat) : ((v k 216 704) = 2) → ((v k 216 703) ≠ 1) → ((v k 108 352) ≠ 1) → False := m2y21 (v k 216 703) (v k 108 352) (eqAt k 36 703)

private theorem l2685 (k : Nat) : ((v k 216 704) = 3) → ((v k 216 703) ≠ 1) → ((v k 108 352) ≠ 1) → False := m2y31 (v k 216 703) (v k 108 352) (eqAt k 36 703)

private theorem l2686 (k : Nat) : ((v k 216 704) = 3) → ((v k 216 703) ≠ 2) → ((v k 108 352) ≠ 2) → False := m2y32 (v k 216 703) (v k 108 352) (eqAt k 36 703)

private theorem l2688 (k : Nat) : ((v k 216 705) = 0) → ((v k 72 235) = 0) → False := m3x01 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2689 (k : Nat) : ((v k 216 705) = 1) → ((v k 216 704) = 1) → False := m3x10 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2690 (k : Nat) : ((v k 216 705) = 1) → ((v k 72 235) = 1) → False := m3x11 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2694 (k : Nat) : ((v k 216 705) = 2) → ((v k 216 704) ≠ 0) → ((v k 72 235) ≠ 0) → False := m3y20 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2695 (k : Nat) : ((v k 216 705) = 2) → ((v k 216 704) ≠ 1) → ((v k 72 235) ≠ 1) → False := m3y21 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2698 (k : Nat) : ((v k 216 705) = 3) → ((v k 216 704) ≠ 0) → ((v k 72 235) ≠ 0) → False := m3y30 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2699 (k : Nat) : ((v k 216 705) = 3) → ((v k 216 704) ≠ 1) → ((v k 72 235) ≠ 1) → False := m3y31 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2700 (k : Nat) : ((v k 216 705) = 3) → ((v k 216 704) ≠ 2) → ((v k 72 235) ≠ 2) → False := m3y32 (v k 216 704) (v k 72 235) (eqAt k 36 704)

private theorem l2701 (k : Nat) : ((v k 216 706) = 0) → ((v k 216 705) = 0) → False := m2x00 (v k 216 705) (v k 108 353) (eqAt k 36 705)

private theorem l2705 (k : Nat) : ((v k 216 706) = 1) → ((v k 216 705) ≠ 0) → ((v k 108 353) ≠ 0) → False := m2y10 (v k 216 705) (v k 108 353) (eqAt k 36 705)

private theorem l2708 (k : Nat) : ((v k 216 706) = 2) → ((v k 216 705) ≠ 0) → ((v k 108 353) ≠ 0) → False := m2y20 (v k 216 705) (v k 108 353) (eqAt k 36 705)

private theorem l2709 (k : Nat) : ((v k 216 706) = 2) → ((v k 216 705) ≠ 1) → ((v k 108 353) ≠ 1) → False := m2y21 (v k 216 705) (v k 108 353) (eqAt k 36 705)

private theorem l2712 (k : Nat) : ((v k 216 706) = 3) → ((v k 216 705) ≠ 0) → ((v k 108 353) ≠ 0) → False := m2y30 (v k 216 705) (v k 108 353) (eqAt k 36 705)

private theorem l2713 (k : Nat) : ((v k 216 706) = 3) → ((v k 216 705) ≠ 1) → ((v k 108 353) ≠ 1) → False := m2y31 (v k 216 705) (v k 108 353) (eqAt k 36 705)

private theorem l2715 (k : Nat) : ((v k 216 707) = 0) → ((v k 216 706) = 0) → False := monex00 (v k 216 706) (eqAt k 36 706)

private theorem l2720 (k : Nat) : ((v k 216 707) = 2) → ((v k 216 706) ≠ 1) → False := money21 (v k 216 706) (eqAt k 36 706)

private theorem l2724 (k : Nat) : ((v k 216 707) = 3) → ((v k 216 706) ≠ 2) → False := money32 (v k 216 706) (eqAt k 36 706)

private theorem l2727 (k : Nat) : ((v k 216 709) = 1) → ((v k 216 708) ≠ 0) → False := money10 (v k 216 708) (eqAt k 36 708)

private theorem l2729 (k : Nat) : ((v k 216 709) = 2) → ((v k 216 708) ≠ 0) → False := money20 (v k 216 708) (eqAt k 36 708)

private theorem l2730 (k : Nat) : ((v k 216 709) = 2) → ((v k 216 708) ≠ 1) → False := money21 (v k 216 708) (eqAt k 36 708)

private theorem l2732 (k : Nat) : ((v k 216 709) = 3) → ((v k 216 708) ≠ 0) → False := money30 (v k 216 708) (eqAt k 36 708)

private theorem l2734 (k : Nat) : ((v k 216 709) = 3) → ((v k 216 708) ≠ 2) → False := money32 (v k 216 708) (eqAt k 36 708)

private theorem l2735 (k : Nat) : ((v k 216 710) = 0) → ((v k 216 709) = 0) → False := m2x00 (v k 216 709) (v k 108 355) (eqAt k 36 709)

private theorem l2743 (k : Nat) : ((v k 216 710) = 2) → ((v k 216 709) ≠ 1) → ((v k 108 355) ≠ 1) → False := m2y21 (v k 216 709) (v k 108 355) (eqAt k 36 709)

private theorem l2746 (k : Nat) : ((v k 216 710) = 3) → ((v k 216 709) ≠ 0) → ((v k 108 355) ≠ 0) → False := m2y30 (v k 216 709) (v k 108 355) (eqAt k 36 709)

private theorem l2747 (k : Nat) : ((v k 216 710) = 3) → ((v k 216 709) ≠ 1) → ((v k 108 355) ≠ 1) → False := m2y31 (v k 216 709) (v k 108 355) (eqAt k 36 709)

private theorem l2748 (k : Nat) : ((v k 216 710) = 3) → ((v k 216 709) ≠ 2) → ((v k 108 355) ≠ 2) → False := m2y32 (v k 216 709) (v k 108 355) (eqAt k 36 709)

private theorem l2751 (k : Nat) : ((v k 216 711) = 1) → ((v k 216 710) = 1) → False := m3x10 (v k 216 710) (v k 72 237) (eqAt k 36 710)

private theorem l2756 (k : Nat) : ((v k 216 711) = 2) → ((v k 216 710) ≠ 0) → ((v k 72 237) ≠ 0) → False := m3y20 (v k 216 710) (v k 72 237) (eqAt k 36 710)

private theorem l2760 (k : Nat) : ((v k 216 711) = 3) → ((v k 216 710) ≠ 0) → ((v k 72 237) ≠ 0) → False := m3y30 (v k 216 710) (v k 72 237) (eqAt k 36 710)

private theorem l2765 (k : Nat) : ((v k 324 1038) = 0) → ((v k 108 346) = 0) → False := m23x02 (v k 324 1037) (v k 162 519) (v k 108 346) (eqAt k 54 1037)

private theorem l2783 (k : Nat) : ((v k 324 1039) = 1) → ((v k 324 1038) ≠ 0) → False := money10 (v k 324 1038) (eqAt k 54 1038)

private theorem l2785 (k : Nat) : ((v k 324 1039) = 2) → ((v k 324 1038) ≠ 0) → False := money20 (v k 324 1038) (eqAt k 54 1038)

private theorem l2788 (k : Nat) : ((v k 324 1039) = 3) → ((v k 324 1038) ≠ 0) → False := money30 (v k 324 1038) (eqAt k 54 1038)

private theorem l2794 (k : Nat) : ((v k 324 1041) = 1) → ((v k 108 347) = 1) → False := m3x11 (v k 324 1040) (v k 108 347) (eqAt k 54 1040)

private theorem l2806 (k : Nat) : ((v k 324 1044) = 0) → ((v k 162 522) = 0) → False := m23x01 (v k 324 1043) (v k 162 522) (v k 108 348) (eqAt k 54 1043)

private theorem l2825 (k : Nat) : ((v k 324 1045) = 1) → ((v k 324 1044) ≠ 0) → False := money10 (v k 324 1044) (eqAt k 54 1044)

private theorem l2827 (k : Nat) : ((v k 324 1045) = 2) → ((v k 324 1044) ≠ 0) → False := money20 (v k 324 1044) (eqAt k 54 1044)

private theorem l2830 (k : Nat) : ((v k 324 1045) = 3) → ((v k 324 1044) ≠ 0) → False := money30 (v k 324 1044) (eqAt k 54 1044)

private theorem l2833 (k : Nat) : ((v k 324 1046) = 0) → ((v k 324 1045) = 0) → False := m2x00 (v k 324 1045) (v k 162 523) (eqAt k 54 1045)

private theorem l2834 (k : Nat) : ((v k 324 1046) = 0) → ((v k 162 523) = 0) → False := m2x01 (v k 324 1045) (v k 162 523) (eqAt k 54 1045)

private theorem l2848 (k : Nat) : ((v k 324 1047) = 0) → ((v k 108 349) = 0) → False := m3x01 (v k 324 1046) (v k 108 349) (eqAt k 54 1046)

private theorem l2851 (k : Nat) : ((v k 324 1047) = 1) → ((v k 324 1046) ≠ 0) → ((v k 108 349) ≠ 0) → False := m3y10 (v k 324 1046) (v k 108 349) (eqAt k 54 1046)

private theorem l2854 (k : Nat) : ((v k 324 1047) = 2) → ((v k 324 1046) ≠ 0) → ((v k 108 349) ≠ 0) → False := m3y20 (v k 324 1046) (v k 108 349) (eqAt k 54 1046)

private theorem l2858 (k : Nat) : ((v k 324 1047) = 3) → ((v k 324 1046) ≠ 0) → ((v k 108 349) ≠ 0) → False := m3y30 (v k 324 1046) (v k 108 349) (eqAt k 54 1046)

private theorem l2863 (k : Nat) : ((v k 324 1049) = 1) → ((v k 324 1048) ≠ 0) → False := money10 (v k 324 1048) (eqAt k 54 1048)

private theorem l2865 (k : Nat) : ((v k 324 1049) = 2) → ((v k 324 1048) ≠ 0) → False := money20 (v k 324 1048) (eqAt k 54 1048)

private theorem l2868 (k : Nat) : ((v k 324 1049) = 3) → ((v k 324 1048) ≠ 0) → False := money30 (v k 324 1048) (eqAt k 54 1048)

private theorem l2876 (k : Nat) : ((v k 324 1050) = 1) → ((v k 108 350) = 1) → False := m23x12 (v k 324 1049) (v k 162 525) (v k 108 350) (eqAt k 54 1049)

private theorem l2890 (k : Nat) : ((v k 324 1056) = 0) → ((v k 162 528) = 0) → False := m23x01 (v k 324 1055) (v k 162 528) (v k 108 352) (eqAt k 54 1055)

private theorem l2891 (k : Nat) : ((v k 324 1056) = 0) → ((v k 108 352) = 0) → False := m23x02 (v k 324 1055) (v k 162 528) (v k 108 352) (eqAt k 54 1055)

private theorem l2908 (k : Nat) : ((v k 324 1057) = 1) → ((v k 324 1056) = 1) → False := monex10 (v k 324 1056) (eqAt k 54 1056)

private theorem l2909 (k : Nat) : ((v k 324 1057) = 1) → ((v k 324 1056) ≠ 0) → False := money10 (v k 324 1056) (eqAt k 54 1056)

private theorem l2911 (k : Nat) : ((v k 324 1057) = 2) → ((v k 324 1056) ≠ 0) → False := money20 (v k 324 1056) (eqAt k 54 1056)

private theorem l2912 (k : Nat) : ((v k 324 1057) = 2) → ((v k 324 1056) ≠ 1) → False := money21 (v k 324 1056) (eqAt k 54 1056)

private theorem l2914 (k : Nat) : ((v k 324 1057) = 3) → ((v k 324 1056) ≠ 0) → False := money30 (v k 324 1056) (eqAt k 54 1056)

private theorem l2915 (k : Nat) : ((v k 324 1057) = 3) → ((v k 324 1056) ≠ 1) → False := money31 (v k 324 1056) (eqAt k 54 1056)

private theorem l2917 (k : Nat) : ((v k 324 1058) = 0) → ((v k 324 1057) = 0) → False := m2x00 (v k 324 1057) (v k 162 529) (eqAt k 54 1057)

private theorem l2918 (k : Nat) : ((v k 324 1058) = 0) → ((v k 162 529) = 0) → False := m2x01 (v k 324 1057) (v k 162 529) (eqAt k 54 1057)

private theorem l2932 (k : Nat) : ((v k 324 1059) = 0) → ((v k 108 353) = 0) → False := m3x01 (v k 324 1058) (v k 108 353) (eqAt k 54 1058)

private theorem l2934 (k : Nat) : ((v k 324 1059) = 1) → ((v k 108 353) = 1) → False := m3x11 (v k 324 1058) (v k 108 353) (eqAt k 54 1058)

private theorem l2935 (k : Nat) : ((v k 324 1059) = 1) → ((v k 324 1058) ≠ 0) → ((v k 108 353) ≠ 0) → False := m3y10 (v k 324 1058) (v k 108 353) (eqAt k 54 1058)

private theorem l2938 (k : Nat) : ((v k 324 1059) = 2) → ((v k 324 1058) ≠ 0) → ((v k 108 353) ≠ 0) → False := m3y20 (v k 324 1058) (v k 108 353) (eqAt k 54 1058)

private theorem l2942 (k : Nat) : ((v k 324 1059) = 3) → ((v k 324 1058) ≠ 0) → ((v k 108 353) ≠ 0) → False := m3y30 (v k 324 1058) (v k 108 353) (eqAt k 54 1058)

private theorem l2945 (k : Nat) : ((v k 324 1060) = 0) → ((v k 324 1059) = 0) → False := m2x00 (v k 324 1059) (v k 162 530) (eqAt k 54 1059)

private theorem l2946 (k : Nat) : ((v k 324 1060) = 0) → ((v k 162 530) = 0) → False := m2x01 (v k 324 1059) (v k 162 530) (eqAt k 54 1059)

private theorem l2961 (k : Nat) : ((v k 324 1061) = 1) → ((v k 324 1060) ≠ 0) → False := money10 (v k 324 1060) (eqAt k 54 1060)

private theorem l2963 (k : Nat) : ((v k 324 1061) = 2) → ((v k 324 1060) ≠ 0) → False := money20 (v k 324 1060) (eqAt k 54 1060)

private theorem l2966 (k : Nat) : ((v k 324 1061) = 3) → ((v k 324 1060) ≠ 0) → False := money30 (v k 324 1060) (eqAt k 54 1060)

private theorem l2969 (k : Nat) : ((v k 324 1062) = 0) → ((v k 324 1061) = 0) → False := m23x00 (v k 324 1061) (v k 162 531) (v k 108 354) (eqAt k 54 1061)

private theorem l2970 (k : Nat) : ((v k 324 1062) = 0) → ((v k 162 531) = 0) → False := m23x01 (v k 324 1061) (v k 162 531) (v k 108 354) (eqAt k 54 1061)

private theorem l2989 (k : Nat) : ((v k 324 1063) = 1) → ((v k 324 1062) ≠ 0) → False := money10 (v k 324 1062) (eqAt k 54 1062)

private theorem l2991 (k : Nat) : ((v k 324 1063) = 2) → ((v k 324 1062) ≠ 0) → False := money20 (v k 324 1062) (eqAt k 54 1062)

private theorem l2994 (k : Nat) : ((v k 324 1063) = 3) → ((v k 324 1062) ≠ 0) → False := money30 (v k 324 1062) (eqAt k 54 1062)

private theorem l2997 (k : Nat) : ((v k 324 1064) = 0) → ((v k 324 1063) = 0) → False := m2x00 (v k 324 1063) (v k 162 532) (eqAt k 54 1063)

private theorem l3012 (k : Nat) : ((v k 324 1065) = 0) → ((v k 108 355) = 0) → False := m3x01 (v k 324 1064) (v k 108 355) (eqAt k 54 1064)

private theorem l3026 (k : Nat) : ((v k 432 1383) = 0) → ((v k 144 461) = 0) → False := m3x01 (v k 432 1382) (v k 144 461) (eqAt k 72 1382)

private theorem l3043 (k : Nat) : ((v k 432 1384) = 1) → ((v k 432 1383) ≠ 0) → ((v k 216 692) ≠ 0) → False := m2y10 (v k 432 1383) (v k 216 692) (eqAt k 72 1383)

private theorem l3046 (k : Nat) : ((v k 432 1384) = 2) → ((v k 432 1383) ≠ 0) → ((v k 216 692) ≠ 0) → False := m2y20 (v k 432 1383) (v k 216 692) (eqAt k 72 1383)

private theorem l3050 (k : Nat) : ((v k 432 1384) = 3) → ((v k 432 1383) ≠ 0) → ((v k 216 692) ≠ 0) → False := m2y30 (v k 432 1383) (v k 216 692) (eqAt k 72 1383)

private theorem l3053 (k : Nat) : ((v k 432 1385) = 0) → ((v k 432 1384) = 0) → False := monex00 (v k 432 1384) (eqAt k 72 1384)

private theorem l3068 (k : Nat) : ((v k 432 1386) = 1) → ((v k 144 462) = 1) → False := m23x12 (v k 432 1385) (v k 216 693) (v k 144 462) (eqAt k 72 1385)

private theorem l3073 (k : Nat) : ((v k 432 1386) = 2) → ((v k 432 1385) ≠ 0) → ((v k 216 693) ≠ 0) → ((v k 144 462) ≠ 0) → False := m23y20 (v k 432 1385) (v k 216 693) (v k 144 462) (eqAt k 72 1385)

private theorem l3078 (k : Nat) : ((v k 432 1386) = 3) → ((v k 432 1385) ≠ 0) → ((v k 216 693) ≠ 0) → ((v k 144 462) ≠ 0) → False := m23y30 (v k 432 1385) (v k 216 693) (v k 144 462) (eqAt k 72 1385)

private theorem l3081 (k : Nat) : ((v k 432 1387) = 0) → ((v k 432 1386) = 0) → False := monex00 (v k 432 1386) (eqAt k 72 1386)

private theorem l3086 (k : Nat) : ((v k 432 1387) = 2) → ((v k 432 1386) ≠ 1) → False := money21 (v k 432 1386) (eqAt k 72 1386)

private theorem l3089 (k : Nat) : ((v k 432 1387) = 3) → ((v k 432 1386) ≠ 1) → False := money31 (v k 432 1386) (eqAt k 72 1386)

private theorem l3092 (k : Nat) : ((v k 432 1388) = 0) → ((v k 216 694) = 0) → False := m2x01 (v k 432 1387) (v k 216 694) (eqAt k 72 1387)

private theorem l3093 (k : Nat) : ((v k 432 1388) = 1) → ((v k 432 1387) = 1) → False := m2x10 (v k 432 1387) (v k 216 694) (eqAt k 72 1387)

private theorem l3104 (k : Nat) : ((v k 432 1388) = 3) → ((v k 432 1387) ≠ 2) → ((v k 216 694) ≠ 2) → False := m2y32 (v k 432 1387) (v k 216 694) (eqAt k 72 1387)

private theorem l3106 (k : Nat) : ((v k 432 1392) = 0) → ((v k 216 696) = 0) → False := m23x01 (v k 432 1391) (v k 216 696) (v k 144 464) (eqAt k 72 1391)

private theorem l3125 (k : Nat) : ((v k 432 1393) = 1) → ((v k 432 1392) ≠ 0) → False := money10 (v k 432 1392) (eqAt k 72 1392)

private theorem l3127 (k : Nat) : ((v k 432 1393) = 2) → ((v k 432 1392) ≠ 0) → False := money20 (v k 432 1392) (eqAt k 72 1392)

private theorem l3130 (k : Nat) : ((v k 432 1393) = 3) → ((v k 432 1392) ≠ 0) → False := money30 (v k 432 1392) (eqAt k 72 1392)

private theorem l3134 (k : Nat) : ((v k 432 1394) = 0) → ((v k 216 697) = 0) → False := m2x01 (v k 432 1393) (v k 216 697) (eqAt k 72 1393)

private theorem l3136 (k : Nat) : ((v k 432 1394) = 1) → ((v k 216 697) = 1) → False := m2x11 (v k 432 1393) (v k 216 697) (eqAt k 72 1393)

private theorem l3146 (k : Nat) : ((v k 432 1394) = 3) → ((v k 432 1393) ≠ 2) → ((v k 216 697) ≠ 2) → False := m2y32 (v k 432 1393) (v k 216 697) (eqAt k 72 1393)

private theorem l3147 (k : Nat) : ((v k 432 1395) = 0) → ((v k 432 1394) = 0) → False := m3x00 (v k 432 1394) (v k 144 465) (eqAt k 72 1394)

private theorem l3151 (k : Nat) : ((v k 432 1395) = 1) → ((v k 432 1394) ≠ 0) → ((v k 144 465) ≠ 0) → False := m3y10 (v k 432 1394) (v k 144 465) (eqAt k 72 1394)

private theorem l3154 (k : Nat) : ((v k 432 1395) = 2) → ((v k 432 1394) ≠ 0) → ((v k 144 465) ≠ 0) → False := m3y20 (v k 432 1394) (v k 144 465) (eqAt k 72 1394)

private theorem l3158 (k : Nat) : ((v k 432 1395) = 3) → ((v k 432 1394) ≠ 0) → ((v k 144 465) ≠ 0) → False := m3y30 (v k 432 1394) (v k 144 465) (eqAt k 72 1394)

private theorem l3161 (k : Nat) : ((v k 432 1396) = 0) → ((v k 432 1395) = 0) → False := m2x00 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3162 (k : Nat) : ((v k 432 1396) = 0) → ((v k 216 698) = 0) → False := m2x01 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3164 (k : Nat) : ((v k 432 1396) = 1) → ((v k 216 698) = 1) → False := m2x11 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3165 (k : Nat) : ((v k 432 1396) = 1) → ((v k 432 1395) ≠ 0) → ((v k 216 698) ≠ 0) → False := m2y10 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3167 (k : Nat) : ((v k 432 1396) = 2) → ((v k 216 698) = 2) → False := m2x21 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3168 (k : Nat) : ((v k 432 1396) = 2) → ((v k 432 1395) ≠ 0) → ((v k 216 698) ≠ 0) → False := m2y20 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3172 (k : Nat) : ((v k 432 1396) = 3) → ((v k 432 1395) ≠ 0) → ((v k 216 698) ≠ 0) → False := m2y30 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3174 (k : Nat) : ((v k 432 1396) = 3) → ((v k 432 1395) ≠ 2) → ((v k 216 698) ≠ 2) → False := m2y32 (v k 432 1395) (v k 216 698) (eqAt k 72 1395)

private theorem l3175 (k : Nat) : ((v k 432 1397) = 0) → ((v k 432 1396) = 0) → False := monex00 (v k 432 1396) (eqAt k 72 1396)

private theorem l3176 (k : Nat) : ((v k 432 1397) = 1) → ((v k 432 1396) = 1) → False := monex10 (v k 432 1396) (eqAt k 72 1396)

private theorem l3177 (k : Nat) : ((v k 432 1397) = 1) → ((v k 432 1396) ≠ 0) → False := money10 (v k 432 1396) (eqAt k 72 1396)

private theorem l3179 (k : Nat) : ((v k 432 1397) = 2) → ((v k 432 1396) ≠ 0) → False := money20 (v k 432 1396) (eqAt k 72 1396)

private theorem l3180 (k : Nat) : ((v k 432 1397) = 2) → ((v k 432 1396) ≠ 1) → False := money21 (v k 432 1396) (eqAt k 72 1396)

private theorem l3182 (k : Nat) : ((v k 432 1397) = 3) → ((v k 432 1396) ≠ 0) → False := money30 (v k 432 1396) (eqAt k 72 1396)

private theorem l3184 (k : Nat) : ((v k 432 1397) = 3) → ((v k 432 1396) ≠ 2) → False := money32 (v k 432 1396) (eqAt k 72 1396)

private theorem l3185 (k : Nat) : ((v k 432 1398) = 0) → ((v k 432 1397) = 0) → False := m23x00 (v k 432 1397) (v k 216 699) (v k 144 466) (eqAt k 72 1397)

private theorem l3188 (k : Nat) : ((v k 432 1398) = 1) → ((v k 432 1397) = 1) → False := m23x10 (v k 432 1397) (v k 216 699) (v k 144 466) (eqAt k 72 1397)

private theorem l3189 (k : Nat) : ((v k 432 1398) = 1) → ((v k 216 699) = 1) → False := m23x11 (v k 432 1397) (v k 216 699) (v k 144 466) (eqAt k 72 1397)

private theorem l3195 (k : Nat) : ((v k 432 1398) = 2) → ((v k 432 1397) ≠ 0) → ((v k 216 699) ≠ 0) → ((v k 144 466) ≠ 0) → False := m23y20 (v k 432 1397) (v k 216 699) (v k 144 466) (eqAt k 72 1397)

private theorem l3200 (k : Nat) : ((v k 432 1398) = 3) → ((v k 432 1397) ≠ 0) → ((v k 216 699) ≠ 0) → ((v k 144 466) ≠ 0) → False := m23y30 (v k 432 1397) (v k 216 699) (v k 144 466) (eqAt k 72 1397)

private theorem l3202 (k : Nat) : ((v k 432 1398) = 3) → ((v k 432 1397) ≠ 2) → ((v k 216 699) ≠ 2) → ((v k 144 466) ≠ 2) → False := m23y32 (v k 432 1397) (v k 216 699) (v k 144 466) (eqAt k 72 1397)

private theorem l3203 (k : Nat) : ((v k 432 1399) = 0) → ((v k 432 1398) = 0) → False := monex00 (v k 432 1398) (eqAt k 72 1398)

private theorem l3205 (k : Nat) : ((v k 432 1399) = 1) → ((v k 432 1398) ≠ 0) → False := money10 (v k 432 1398) (eqAt k 72 1398)

private theorem l3207 (k : Nat) : ((v k 432 1399) = 2) → ((v k 432 1398) ≠ 0) → False := money20 (v k 432 1398) (eqAt k 72 1398)

private theorem l3208 (k : Nat) : ((v k 432 1399) = 2) → ((v k 432 1398) ≠ 1) → False := money21 (v k 432 1398) (eqAt k 72 1398)

private theorem l3210 (k : Nat) : ((v k 432 1399) = 3) → ((v k 432 1398) ≠ 0) → False := money30 (v k 432 1398) (eqAt k 72 1398)

private theorem l3211 (k : Nat) : ((v k 432 1399) = 3) → ((v k 432 1398) ≠ 1) → False := money31 (v k 432 1398) (eqAt k 72 1398)

private theorem l3214 (k : Nat) : ((v k 432 1400) = 0) → ((v k 216 700) = 0) → False := m2x01 (v k 432 1399) (v k 216 700) (eqAt k 72 1399)

private theorem l3215 (k : Nat) : ((v k 432 1400) = 1) → ((v k 432 1399) = 1) → False := m2x10 (v k 432 1399) (v k 216 700) (eqAt k 72 1399)

private theorem l3221 (k : Nat) : ((v k 432 1400) = 2) → ((v k 432 1399) ≠ 1) → ((v k 216 700) ≠ 1) → False := m2y21 (v k 432 1399) (v k 216 700) (eqAt k 72 1399)

private theorem l3226 (k : Nat) : ((v k 432 1400) = 3) → ((v k 432 1399) ≠ 2) → ((v k 216 700) ≠ 2) → False := m2y32 (v k 432 1399) (v k 216 700) (eqAt k 72 1399)

private theorem l3228 (k : Nat) : ((v k 432 1407) = 0) → ((v k 144 469) = 0) → False := m3x01 (v k 432 1406) (v k 144 469) (eqAt k 72 1406)

private theorem l3245 (k : Nat) : ((v k 432 1408) = 1) → ((v k 432 1407) ≠ 0) → ((v k 216 704) ≠ 0) → False := m2y10 (v k 432 1407) (v k 216 704) (eqAt k 72 1407)

private theorem l3247 (k : Nat) : ((v k 432 1408) = 2) → ((v k 216 704) = 2) → False := m2x21 (v k 432 1407) (v k 216 704) (eqAt k 72 1407)

private theorem l3248 (k : Nat) : ((v k 432 1408) = 2) → ((v k 432 1407) ≠ 0) → ((v k 216 704) ≠ 0) → False := m2y20 (v k 432 1407) (v k 216 704) (eqAt k 72 1407)

private theorem l3252 (k : Nat) : ((v k 432 1408) = 3) → ((v k 432 1407) ≠ 0) → ((v k 216 704) ≠ 0) → False := m2y30 (v k 432 1407) (v k 216 704) (eqAt k 72 1407)

private theorem l3255 (k : Nat) : ((v k 432 1409) = 0) → ((v k 432 1408) = 0) → False := monex00 (v k 432 1408) (eqAt k 72 1408)

private theorem l3266 (k : Nat) : ((v k 432 1410) = 0) → ((v k 216 705) = 0) → False := m23x01 (v k 432 1409) (v k 216 705) (v k 144 470) (eqAt k 72 1409)

private theorem l3269 (k : Nat) : ((v k 432 1410) = 1) → ((v k 216 705) = 1) → False := m23x11 (v k 432 1409) (v k 216 705) (v k 144 470) (eqAt k 72 1409)

private theorem l3270 (k : Nat) : ((v k 432 1410) = 1) → ((v k 144 470) = 1) → False := m23x12 (v k 432 1409) (v k 216 705) (v k 144 470) (eqAt k 72 1409)

private theorem l3273 (k : Nat) : ((v k 432 1410) = 2) → ((v k 216 705) = 2) → False := m23x21 (v k 432 1409) (v k 216 705) (v k 144 470) (eqAt k 72 1409)

private theorem l3275 (k : Nat) : ((v k 432 1410) = 2) → ((v k 432 1409) ≠ 0) → ((v k 216 705) ≠ 0) → ((v k 144 470) ≠ 0) → False := m23y20 (v k 432 1409) (v k 216 705) (v k 144 470) (eqAt k 72 1409)

private theorem l3280 (k : Nat) : ((v k 432 1410) = 3) → ((v k 432 1409) ≠ 0) → ((v k 216 705) ≠ 0) → ((v k 144 470) ≠ 0) → False := m23y30 (v k 432 1409) (v k 216 705) (v k 144 470) (eqAt k 72 1409)

private theorem l3283 (k : Nat) : ((v k 432 1411) = 0) → ((v k 432 1410) = 0) → False := monex00 (v k 432 1410) (eqAt k 72 1410)

private theorem l3285 (k : Nat) : ((v k 432 1411) = 1) → ((v k 432 1410) ≠ 0) → False := money10 (v k 432 1410) (eqAt k 72 1410)

private theorem l3287 (k : Nat) : ((v k 432 1411) = 2) → ((v k 432 1410) ≠ 0) → False := money20 (v k 432 1410) (eqAt k 72 1410)

private theorem l3288 (k : Nat) : ((v k 432 1411) = 2) → ((v k 432 1410) ≠ 1) → False := money21 (v k 432 1410) (eqAt k 72 1410)

private theorem l3290 (k : Nat) : ((v k 432 1411) = 3) → ((v k 432 1410) ≠ 0) → False := money30 (v k 432 1410) (eqAt k 72 1410)

private theorem l3291 (k : Nat) : ((v k 432 1411) = 3) → ((v k 432 1410) ≠ 1) → False := money31 (v k 432 1410) (eqAt k 72 1410)

private theorem l3292 (k : Nat) : ((v k 432 1411) = 3) → ((v k 432 1410) ≠ 2) → False := money32 (v k 432 1410) (eqAt k 72 1410)

private theorem l3293 (k : Nat) : ((v k 432 1412) = 0) → ((v k 432 1411) = 0) → False := m2x00 (v k 432 1411) (v k 216 706) (eqAt k 72 1411)

private theorem l3294 (k : Nat) : ((v k 432 1412) = 0) → ((v k 216 706) = 0) → False := m2x01 (v k 432 1411) (v k 216 706) (eqAt k 72 1411)

private theorem l3295 (k : Nat) : ((v k 432 1412) = 1) → ((v k 432 1411) = 1) → False := m2x10 (v k 432 1411) (v k 216 706) (eqAt k 72 1411)

private theorem l3296 (k : Nat) : ((v k 432 1412) = 1) → ((v k 216 706) = 1) → False := m2x11 (v k 432 1411) (v k 216 706) (eqAt k 72 1411)

private theorem l3305 (k : Nat) : ((v k 432 1412) = 3) → ((v k 432 1411) ≠ 1) → ((v k 216 706) ≠ 1) → False := m2y31 (v k 432 1411) (v k 216 706) (eqAt k 72 1411)

private theorem l3306 (k : Nat) : ((v k 432 1412) = 3) → ((v k 432 1411) ≠ 2) → ((v k 216 706) ≠ 2) → False := m2y32 (v k 432 1411) (v k 216 706) (eqAt k 72 1411)

private theorem l3309 (k : Nat) : ((v k 432 1413) = 1) → ((v k 432 1412) = 1) → False := m3x10 (v k 432 1412) (v k 144 471) (eqAt k 72 1412)

private theorem l3314 (k : Nat) : ((v k 432 1413) = 2) → ((v k 432 1412) ≠ 0) → ((v k 144 471) ≠ 0) → False := m3y20 (v k 432 1412) (v k 144 471) (eqAt k 72 1412)

private theorem l3320 (k : Nat) : ((v k 432 1413) = 3) → ((v k 432 1412) ≠ 2) → ((v k 144 471) ≠ 2) → False := m3y32 (v k 432 1412) (v k 144 471) (eqAt k 72 1412)

private theorem l3321 (k : Nat) : ((v k 432 1414) = 0) → ((v k 432 1413) = 0) → False := m2x00 (v k 432 1413) (v k 216 707) (eqAt k 72 1413)

private theorem l3324 (k : Nat) : ((v k 432 1414) = 1) → ((v k 216 707) = 1) → False := m2x11 (v k 432 1413) (v k 216 707) (eqAt k 72 1413)

private theorem l3334 (k : Nat) : ((v k 432 1414) = 3) → ((v k 432 1413) ≠ 2) → ((v k 216 707) ≠ 2) → False := m2y32 (v k 432 1413) (v k 216 707) (eqAt k 72 1413)

private theorem l3336 (k : Nat) : ((v k 432 1416) = 0) → ((v k 216 708) = 0) → False := m23x01 (v k 432 1415) (v k 216 708) (v k 144 472) (eqAt k 72 1415)

private theorem l3355 (k : Nat) : ((v k 432 1417) = 1) → ((v k 432 1416) ≠ 0) → False := money10 (v k 432 1416) (eqAt k 72 1416)

private theorem l3357 (k : Nat) : ((v k 432 1417) = 2) → ((v k 432 1416) ≠ 0) → False := money20 (v k 432 1416) (eqAt k 72 1416)

private theorem l3360 (k : Nat) : ((v k 432 1417) = 3) → ((v k 432 1416) ≠ 0) → False := money30 (v k 432 1416) (eqAt k 72 1416)

private theorem l3363 (k : Nat) : ((v k 432 1418) = 0) → ((v k 432 1417) = 0) → False := m2x00 (v k 432 1417) (v k 216 709) (eqAt k 72 1417)

private theorem l3364 (k : Nat) : ((v k 432 1418) = 0) → ((v k 216 709) = 0) → False := m2x01 (v k 432 1417) (v k 216 709) (eqAt k 72 1417)

private theorem l3366 (k : Nat) : ((v k 432 1418) = 1) → ((v k 216 709) = 1) → False := m2x11 (v k 432 1417) (v k 216 709) (eqAt k 72 1417)

private theorem l3376 (k : Nat) : ((v k 432 1418) = 3) → ((v k 432 1417) ≠ 2) → ((v k 216 709) ≠ 2) → False := m2y32 (v k 432 1417) (v k 216 709) (eqAt k 72 1417)

private theorem l3381 (k : Nat) : ((v k 432 1419) = 1) → ((v k 432 1418) ≠ 0) → ((v k 144 473) ≠ 0) → False := m3y10 (v k 432 1418) (v k 144 473) (eqAt k 72 1418)

private theorem l3384 (k : Nat) : ((v k 432 1419) = 2) → ((v k 432 1418) ≠ 0) → ((v k 144 473) ≠ 0) → False := m3y20 (v k 432 1418) (v k 144 473) (eqAt k 72 1418)

private theorem l3388 (k : Nat) : ((v k 432 1419) = 3) → ((v k 432 1418) ≠ 0) → ((v k 144 473) ≠ 0) → False := m3y30 (v k 432 1418) (v k 144 473) (eqAt k 72 1418)

private theorem l3391 (k : Nat) : ((v k 432 1420) = 0) → ((v k 432 1419) = 0) → False := m2x00 (v k 432 1419) (v k 216 710) (eqAt k 72 1419)

private theorem l3394 (k : Nat) : ((v k 432 1420) = 1) → ((v k 216 710) = 1) → False := m2x11 (v k 432 1419) (v k 216 710) (eqAt k 72 1419)

private theorem l3398 (k : Nat) : ((v k 432 1420) = 2) → ((v k 432 1419) ≠ 0) → ((v k 216 710) ≠ 0) → False := m2y20 (v k 432 1419) (v k 216 710) (eqAt k 72 1419)

private theorem l3402 (k : Nat) : ((v k 432 1420) = 3) → ((v k 432 1419) ≠ 0) → ((v k 216 710) ≠ 0) → False := m2y30 (v k 432 1419) (v k 216 710) (eqAt k 72 1419)

private theorem l3403 (k : Nat) : ((v k 432 1420) = 3) → ((v k 432 1419) ≠ 1) → ((v k 216 710) ≠ 1) → False := m2y31 (v k 432 1419) (v k 216 710) (eqAt k 72 1419)

private theorem l3404 (k : Nat) : ((v k 432 1420) = 3) → ((v k 432 1419) ≠ 2) → ((v k 216 710) ≠ 2) → False := m2y32 (v k 432 1419) (v k 216 710) (eqAt k 72 1419)

private theorem l3405 (k : Nat) : ((v k 432 1421) = 0) → ((v k 432 1420) = 0) → False := monex00 (v k 432 1420) (eqAt k 72 1420)

private theorem l3409 (k : Nat) : ((v k 432 1421) = 2) → ((v k 432 1420) ≠ 0) → False := money20 (v k 432 1420) (eqAt k 72 1420)

private theorem l3410 (k : Nat) : ((v k 432 1421) = 2) → ((v k 432 1420) ≠ 1) → False := money21 (v k 432 1420) (eqAt k 72 1420)

private theorem l3412 (k : Nat) : ((v k 432 1421) = 3) → ((v k 432 1420) ≠ 0) → False := money30 (v k 432 1420) (eqAt k 72 1420)

private theorem l3413 (k : Nat) : ((v k 432 1421) = 3) → ((v k 432 1420) ≠ 1) → False := money31 (v k 432 1420) (eqAt k 72 1420)

private theorem l3416 (k : Nat) : ((v k 432 1422) = 0) → ((v k 216 711) = 0) → False := m23x01 (v k 432 1421) (v k 216 711) (v k 144 474) (eqAt k 72 1421)

private theorem l3418 (k : Nat) : ((v k 432 1422) = 1) → ((v k 432 1421) = 1) → False := m23x10 (v k 432 1421) (v k 216 711) (v k 144 474) (eqAt k 72 1421)

private theorem l3425 (k : Nat) : ((v k 432 1422) = 2) → ((v k 432 1421) ≠ 0) → ((v k 216 711) ≠ 0) → ((v k 144 474) ≠ 0) → False := m23y20 (v k 432 1421) (v k 216 711) (v k 144 474) (eqAt k 72 1421)

private theorem l3432 (k : Nat) : ((v k 432 1422) = 3) → ((v k 432 1421) ≠ 2) → ((v k 216 711) ≠ 2) → ((v k 144 474) ≠ 2) → False := m23y32 (v k 432 1421) (v k 216 711) (v k 144 474) (eqAt k 72 1421)

private theorem l3434 (k : Nat) : ((v k 648 2078) = 0) → ((v k 324 1039) = 0) → False := m2x01 (v k 648 2077) (v k 324 1039) (eqAt k 108 2077)

private theorem l3451 (k : Nat) : ((v k 648 2079) = 1) → ((v k 648 2078) ≠ 0) → ((v k 216 693) ≠ 0) → False := m3y10 (v k 648 2078) (v k 216 693) (eqAt k 108 2078)

private theorem l3454 (k : Nat) : ((v k 648 2079) = 2) → ((v k 648 2078) ≠ 0) → ((v k 216 693) ≠ 0) → False := m3y20 (v k 648 2078) (v k 216 693) (eqAt k 108 2078)

private theorem l3458 (k : Nat) : ((v k 648 2079) = 3) → ((v k 648 2078) ≠ 0) → ((v k 216 693) ≠ 0) → False := m3y30 (v k 648 2078) (v k 216 693) (eqAt k 108 2078)

private theorem l3459 (k : Nat) : ((v k 648 2079) = 3) → ((v k 648 2078) ≠ 1) → ((v k 216 693) ≠ 1) → False := m3y31 (v k 648 2078) (v k 216 693) (eqAt k 108 2078)

private theorem l3460 (k : Nat) : ((v k 648 2079) = 3) → ((v k 648 2078) ≠ 2) → ((v k 216 693) ≠ 2) → False := m3y32 (v k 648 2078) (v k 216 693) (eqAt k 108 2078)

private theorem l3461 (k : Nat) : ((v k 648 2080) = 0) → ((v k 648 2079) = 0) → False := m2x00 (v k 648 2079) (v k 324 1040) (eqAt k 108 2079)

private theorem l3477 (k : Nat) : ((v k 648 2081) = 1) → ((v k 648 2080) ≠ 0) → False := money10 (v k 648 2080) (eqAt k 108 2080)

private theorem l3479 (k : Nat) : ((v k 648 2081) = 2) → ((v k 648 2080) ≠ 0) → False := money20 (v k 648 2080) (eqAt k 108 2080)

private theorem l3482 (k : Nat) : ((v k 648 2081) = 3) → ((v k 648 2080) ≠ 0) → False := money30 (v k 648 2080) (eqAt k 108 2080)

private theorem l3487 (k : Nat) : ((v k 648 2082) = 0) → ((v k 216 694) = 0) → False := m23x02 (v k 648 2081) (v k 324 1041) (v k 216 694) (eqAt k 108 2081)

private theorem l3496 (k : Nat) : ((v k 648 2082) = 2) → ((v k 648 2081) ≠ 1) → ((v k 324 1041) ≠ 1) → ((v k 216 694) ≠ 1) → False := m23y21 (v k 648 2081) (v k 324 1041) (v k 216 694) (eqAt k 108 2081)

private theorem l3501 (k : Nat) : ((v k 648 2082) = 3) → ((v k 648 2081) ≠ 1) → ((v k 324 1041) ≠ 1) → ((v k 216 694) ≠ 1) → False := m23y31 (v k 648 2081) (v k 324 1041) (v k 216 694) (eqAt k 108 2081)

private theorem l3505 (k : Nat) : ((v k 648 2088) = 0) → ((v k 216 696) = 0) → False := m23x02 (v k 648 2087) (v k 324 1044) (v k 216 696) (eqAt k 108 2087)

private theorem l3523 (k : Nat) : ((v k 648 2089) = 1) → ((v k 648 2088) ≠ 0) → False := money10 (v k 648 2088) (eqAt k 108 2088)

private theorem l3525 (k : Nat) : ((v k 648 2089) = 2) → ((v k 648 2088) ≠ 0) → False := money20 (v k 648 2088) (eqAt k 108 2088)

private theorem l3526 (k : Nat) : ((v k 648 2089) = 2) → ((v k 648 2088) ≠ 1) → False := money21 (v k 648 2088) (eqAt k 108 2088)

private theorem l3528 (k : Nat) : ((v k 648 2089) = 3) → ((v k 648 2088) ≠ 0) → False := money30 (v k 648 2088) (eqAt k 108 2088)

private theorem l3530 (k : Nat) : ((v k 648 2089) = 3) → ((v k 648 2088) ≠ 2) → False := money32 (v k 648 2088) (eqAt k 108 2088)

private theorem l3531 (k : Nat) : ((v k 648 2090) = 0) → ((v k 648 2089) = 0) → False := m2x00 (v k 648 2089) (v k 324 1045) (eqAt k 108 2089)

private theorem l3546 (k : Nat) : ((v k 648 2091) = 0) → ((v k 216 697) = 0) → False := m3x01 (v k 648 2090) (v k 216 697) (eqAt k 108 2090)

private theorem l3548 (k : Nat) : ((v k 648 2091) = 1) → ((v k 216 697) = 1) → False := m3x11 (v k 648 2090) (v k 216 697) (eqAt k 108 2090)

private theorem l3552 (k : Nat) : ((v k 648 2091) = 2) → ((v k 648 2090) ≠ 0) → ((v k 216 697) ≠ 0) → False := m3y20 (v k 648 2090) (v k 216 697) (eqAt k 108 2090)

private theorem l3556 (k : Nat) : ((v k 648 2091) = 3) → ((v k 648 2090) ≠ 0) → ((v k 216 697) ≠ 0) → False := m3y30 (v k 648 2090) (v k 216 697) (eqAt k 108 2090)

private theorem l3560 (k : Nat) : ((v k 648 2092) = 0) → ((v k 324 1046) = 0) → False := m2x01 (v k 648 2091) (v k 324 1046) (eqAt k 108 2091)

private theorem l3563 (k : Nat) : ((v k 648 2092) = 1) → ((v k 648 2091) ≠ 0) → ((v k 324 1046) ≠ 0) → False := m2y10 (v k 648 2091) (v k 324 1046) (eqAt k 108 2091)

private theorem l3566 (k : Nat) : ((v k 648 2092) = 2) → ((v k 648 2091) ≠ 0) → ((v k 324 1046) ≠ 0) → False := m2y20 (v k 648 2091) (v k 324 1046) (eqAt k 108 2091)

private theorem l3570 (k : Nat) : ((v k 648 2092) = 3) → ((v k 648 2091) ≠ 0) → ((v k 324 1046) ≠ 0) → False := m2y30 (v k 648 2091) (v k 324 1046) (eqAt k 108 2091)

private theorem l3573 (k : Nat) : ((v k 648 2093) = 0) → ((v k 648 2092) = 0) → False := monex00 (v k 648 2092) (eqAt k 108 2092)

private theorem l3575 (k : Nat) : ((v k 648 2093) = 1) → ((v k 648 2092) ≠ 0) → False := money10 (v k 648 2092) (eqAt k 108 2092)

private theorem l3577 (k : Nat) : ((v k 648 2093) = 2) → ((v k 648 2092) ≠ 0) → False := money20 (v k 648 2092) (eqAt k 108 2092)

private theorem l3578 (k : Nat) : ((v k 648 2093) = 2) → ((v k 648 2092) ≠ 1) → False := money21 (v k 648 2092) (eqAt k 108 2092)

private theorem l3580 (k : Nat) : ((v k 648 2093) = 3) → ((v k 648 2092) ≠ 0) → False := money30 (v k 648 2092) (eqAt k 108 2092)

private theorem l3582 (k : Nat) : ((v k 648 2093) = 3) → ((v k 648 2092) ≠ 2) → False := money32 (v k 648 2092) (eqAt k 108 2092)

private theorem l3583 (k : Nat) : ((v k 648 2094) = 0) → ((v k 648 2093) = 0) → False := m23x00 (v k 648 2093) (v k 324 1047) (v k 216 698) (eqAt k 108 2093)

private theorem l3584 (k : Nat) : ((v k 648 2094) = 0) → ((v k 324 1047) = 0) → False := m23x01 (v k 648 2093) (v k 324 1047) (v k 216 698) (eqAt k 108 2093)

private theorem l3585 (k : Nat) : ((v k 648 2094) = 0) → ((v k 216 698) = 0) → False := m23x02 (v k 648 2093) (v k 324 1047) (v k 216 698) (eqAt k 108 2093)

private theorem l3586 (k : Nat) : ((v k 648 2094) = 1) → ((v k 648 2093) = 1) → False := m23x10 (v k 648 2093) (v k 324 1047) (v k 216 698) (eqAt k 108 2093)

private theorem l3593 (k : Nat) : ((v k 648 2094) = 2) → ((v k 648 2093) ≠ 0) → ((v k 324 1047) ≠ 0) → ((v k 216 698) ≠ 0) → False := m23y20 (v k 648 2093) (v k 324 1047) (v k 216 698) (eqAt k 108 2093)

private theorem l3598 (k : Nat) : ((v k 648 2094) = 3) → ((v k 648 2093) ≠ 0) → ((v k 324 1047) ≠ 0) → ((v k 216 698) ≠ 0) → False := m23y30 (v k 648 2093) (v k 324 1047) (v k 216 698) (eqAt k 108 2093)

private theorem l3603 (k : Nat) : ((v k 648 2095) = 1) → ((v k 648 2094) ≠ 0) → False := money10 (v k 648 2094) (eqAt k 108 2094)

private theorem l3605 (k : Nat) : ((v k 648 2095) = 2) → ((v k 648 2094) ≠ 0) → False := money20 (v k 648 2094) (eqAt k 108 2094)

private theorem l3608 (k : Nat) : ((v k 648 2095) = 3) → ((v k 648 2094) ≠ 0) → False := money30 (v k 648 2094) (eqAt k 108 2094)

private theorem l3611 (k : Nat) : ((v k 648 2096) = 0) → ((v k 648 2095) = 0) → False := m2x00 (v k 648 2095) (v k 324 1048) (eqAt k 108 2095)

private theorem l3612 (k : Nat) : ((v k 648 2096) = 0) → ((v k 324 1048) = 0) → False := m2x01 (v k 648 2095) (v k 324 1048) (eqAt k 108 2095)

private theorem l3629 (k : Nat) : ((v k 648 2097) = 1) → ((v k 648 2096) ≠ 0) → ((v k 216 699) ≠ 0) → False := m3y10 (v k 648 2096) (v k 216 699) (eqAt k 108 2096)

private theorem l3632 (k : Nat) : ((v k 648 2097) = 2) → ((v k 648 2096) ≠ 0) → ((v k 216 699) ≠ 0) → False := m3y20 (v k 648 2096) (v k 216 699) (eqAt k 108 2096)

private theorem l3636 (k : Nat) : ((v k 648 2097) = 3) → ((v k 648 2096) ≠ 0) → ((v k 216 699) ≠ 0) → False := m3y30 (v k 648 2096) (v k 216 699) (eqAt k 108 2096)

private theorem l3639 (k : Nat) : ((v k 648 2098) = 0) → ((v k 648 2097) = 0) → False := m2x00 (v k 648 2097) (v k 324 1049) (eqAt k 108 2097)

private theorem l3640 (k : Nat) : ((v k 648 2098) = 0) → ((v k 324 1049) = 0) → False := m2x01 (v k 648 2097) (v k 324 1049) (eqAt k 108 2097)

private theorem l3655 (k : Nat) : ((v k 648 2099) = 1) → ((v k 648 2098) ≠ 0) → False := money10 (v k 648 2098) (eqAt k 108 2098)

private theorem l3657 (k : Nat) : ((v k 648 2099) = 2) → ((v k 648 2098) ≠ 0) → False := money20 (v k 648 2098) (eqAt k 108 2098)

private theorem l3660 (k : Nat) : ((v k 648 2099) = 3) → ((v k 648 2098) ≠ 0) → False := money30 (v k 648 2098) (eqAt k 108 2098)

private theorem l3665 (k : Nat) : ((v k 648 2100) = 0) → ((v k 216 700) = 0) → False := m23x02 (v k 648 2099) (v k 324 1050) (v k 216 700) (eqAt k 108 2099)

private theorem l3674 (k : Nat) : ((v k 648 2100) = 2) → ((v k 648 2099) ≠ 1) → ((v k 324 1050) ≠ 1) → ((v k 216 700) ≠ 1) → False := m23y21 (v k 648 2099) (v k 324 1050) (v k 216 700) (eqAt k 108 2099)

private theorem l3679 (k : Nat) : ((v k 648 2100) = 3) → ((v k 648 2099) ≠ 1) → ((v k 324 1050) ≠ 1) → ((v k 216 700) ≠ 1) → False := m23y31 (v k 648 2099) (v k 324 1050) (v k 216 700) (eqAt k 108 2099)

private theorem l3682 (k : Nat) : ((v k 648 2114) = 0) → ((v k 324 1057) = 0) → False := m2x01 (v k 648 2113) (v k 324 1057) (eqAt k 108 2113)

private theorem l3696 (k : Nat) : ((v k 648 2115) = 0) → ((v k 216 705) = 0) → False := m3x01 (v k 648 2114) (v k 216 705) (eqAt k 108 2114)

private theorem l3699 (k : Nat) : ((v k 648 2115) = 1) → ((v k 648 2114) ≠ 0) → ((v k 216 705) ≠ 0) → False := m3y10 (v k 648 2114) (v k 216 705) (eqAt k 108 2114)

private theorem l3702 (k : Nat) : ((v k 648 2115) = 2) → ((v k 648 2114) ≠ 0) → ((v k 216 705) ≠ 0) → False := m3y20 (v k 648 2114) (v k 216 705) (eqAt k 108 2114)

private theorem l3706 (k : Nat) : ((v k 648 2115) = 3) → ((v k 648 2114) ≠ 0) → ((v k 216 705) ≠ 0) → False := m3y30 (v k 648 2114) (v k 216 705) (eqAt k 108 2114)

private theorem l3707 (k : Nat) : ((v k 648 2115) = 3) → ((v k 648 2114) ≠ 1) → ((v k 216 705) ≠ 1) → False := m3y31 (v k 648 2114) (v k 216 705) (eqAt k 108 2114)

private theorem l3708 (k : Nat) : ((v k 648 2115) = 3) → ((v k 648 2114) ≠ 2) → ((v k 216 705) ≠ 2) → False := m3y32 (v k 648 2114) (v k 216 705) (eqAt k 108 2114)

private theorem l3709 (k : Nat) : ((v k 648 2116) = 0) → ((v k 648 2115) = 0) → False := m2x00 (v k 648 2115) (v k 324 1058) (eqAt k 108 2115)

private theorem l3713 (k : Nat) : ((v k 648 2116) = 1) → ((v k 648 2115) ≠ 0) → ((v k 324 1058) ≠ 0) → False := m2y10 (v k 648 2115) (v k 324 1058) (eqAt k 108 2115)

private theorem l3716 (k : Nat) : ((v k 648 2116) = 2) → ((v k 648 2115) ≠ 0) → ((v k 324 1058) ≠ 0) → False := m2y20 (v k 648 2115) (v k 324 1058) (eqAt k 108 2115)

private theorem l3720 (k : Nat) : ((v k 648 2116) = 3) → ((v k 648 2115) ≠ 0) → ((v k 324 1058) ≠ 0) → False := m2y30 (v k 648 2115) (v k 324 1058) (eqAt k 108 2115)

private theorem l3723 (k : Nat) : ((v k 648 2117) = 0) → ((v k 648 2116) = 0) → False := monex00 (v k 648 2116) (eqAt k 108 2116)

private theorem l3725 (k : Nat) : ((v k 648 2117) = 1) → ((v k 648 2116) ≠ 0) → False := money10 (v k 648 2116) (eqAt k 108 2116)

private theorem l3727 (k : Nat) : ((v k 648 2117) = 2) → ((v k 648 2116) ≠ 0) → False := money20 (v k 648 2116) (eqAt k 108 2116)

private theorem l3728 (k : Nat) : ((v k 648 2117) = 2) → ((v k 648 2116) ≠ 1) → False := money21 (v k 648 2116) (eqAt k 108 2116)

private theorem l3730 (k : Nat) : ((v k 648 2117) = 3) → ((v k 648 2116) ≠ 0) → False := money30 (v k 648 2116) (eqAt k 108 2116)

private theorem l3732 (k : Nat) : ((v k 648 2117) = 3) → ((v k 648 2116) ≠ 2) → False := money32 (v k 648 2116) (eqAt k 108 2116)

private theorem l3735 (k : Nat) : ((v k 648 2118) = 0) → ((v k 216 706) = 0) → False := m23x02 (v k 648 2117) (v k 324 1059) (v k 216 706) (eqAt k 108 2117)

private theorem l3738 (k : Nat) : ((v k 648 2118) = 1) → ((v k 216 706) = 1) → False := m23x12 (v k 648 2117) (v k 324 1059) (v k 216 706) (eqAt k 108 2117)

private theorem l3743 (k : Nat) : ((v k 648 2118) = 2) → ((v k 648 2117) ≠ 0) → ((v k 324 1059) ≠ 0) → ((v k 216 706) ≠ 0) → False := m23y20 (v k 648 2117) (v k 324 1059) (v k 216 706) (eqAt k 108 2117)

private theorem l3744 (k : Nat) : ((v k 648 2118) = 2) → ((v k 648 2117) ≠ 1) → ((v k 324 1059) ≠ 1) → ((v k 216 706) ≠ 1) → False := m23y21 (v k 648 2117) (v k 324 1059) (v k 216 706) (eqAt k 108 2117)

private theorem l3748 (k : Nat) : ((v k 648 2118) = 3) → ((v k 648 2117) ≠ 0) → ((v k 324 1059) ≠ 0) → ((v k 216 706) ≠ 0) → False := m23y30 (v k 648 2117) (v k 324 1059) (v k 216 706) (eqAt k 108 2117)

private theorem l3750 (k : Nat) : ((v k 648 2118) = 3) → ((v k 648 2117) ≠ 2) → ((v k 324 1059) ≠ 2) → ((v k 216 706) ≠ 2) → False := m23y32 (v k 648 2117) (v k 324 1059) (v k 216 706) (eqAt k 108 2117)

private theorem l3753 (k : Nat) : ((v k 648 2119) = 1) → ((v k 648 2118) ≠ 0) → False := money10 (v k 648 2118) (eqAt k 108 2118)

private theorem l3755 (k : Nat) : ((v k 648 2119) = 2) → ((v k 648 2118) ≠ 0) → False := money20 (v k 648 2118) (eqAt k 108 2118)

private theorem l3758 (k : Nat) : ((v k 648 2119) = 3) → ((v k 648 2118) ≠ 0) → False := money30 (v k 648 2118) (eqAt k 108 2118)

private theorem l3761 (k : Nat) : ((v k 648 2120) = 0) → ((v k 648 2119) = 0) → False := m2x00 (v k 648 2119) (v k 324 1060) (eqAt k 108 2119)

private theorem l3778 (k : Nat) : ((v k 648 2121) = 1) → ((v k 216 707) = 1) → False := m3x11 (v k 648 2120) (v k 216 707) (eqAt k 108 2120)

private theorem l3782 (k : Nat) : ((v k 648 2121) = 2) → ((v k 648 2120) ≠ 0) → ((v k 216 707) ≠ 0) → False := m3y20 (v k 648 2120) (v k 216 707) (eqAt k 108 2120)

private theorem l3786 (k : Nat) : ((v k 648 2121) = 3) → ((v k 648 2120) ≠ 0) → ((v k 216 707) ≠ 0) → False := m3y30 (v k 648 2120) (v k 216 707) (eqAt k 108 2120)

private theorem l3791 (k : Nat) : ((v k 648 2124) = 0) → ((v k 216 708) = 0) → False := m23x02 (v k 648 2123) (v k 324 1062) (v k 216 708) (eqAt k 108 2123)

private theorem l3809 (k : Nat) : ((v k 648 2125) = 1) → ((v k 648 2124) ≠ 0) → False := money10 (v k 648 2124) (eqAt k 108 2124)

private theorem l3811 (k : Nat) : ((v k 648 2125) = 2) → ((v k 648 2124) ≠ 0) → False := money20 (v k 648 2124) (eqAt k 108 2124)

private theorem l3814 (k : Nat) : ((v k 648 2125) = 3) → ((v k 648 2124) ≠ 0) → False := money30 (v k 648 2124) (eqAt k 108 2124)

private theorem l3817 (k : Nat) : ((v k 648 2126) = 0) → ((v k 648 2125) = 0) → False := m2x00 (v k 648 2125) (v k 324 1063) (eqAt k 108 2125)

private theorem l3832 (k : Nat) : ((v k 648 2127) = 0) → ((v k 216 709) = 0) → False := m3x01 (v k 648 2126) (v k 216 709) (eqAt k 108 2126)

private theorem l3834 (k : Nat) : ((v k 648 2127) = 1) → ((v k 216 709) = 1) → False := m3x11 (v k 648 2126) (v k 216 709) (eqAt k 108 2126)

private theorem l3838 (k : Nat) : ((v k 648 2127) = 2) → ((v k 648 2126) ≠ 0) → ((v k 216 709) ≠ 0) → False := m3y20 (v k 648 2126) (v k 216 709) (eqAt k 108 2126)

private theorem l3842 (k : Nat) : ((v k 648 2127) = 3) → ((v k 648 2126) ≠ 0) → ((v k 216 709) ≠ 0) → False := m3y30 (v k 648 2126) (v k 216 709) (eqAt k 108 2126)

private theorem l3849 (k : Nat) : ((v k 648 2128) = 1) → ((v k 648 2127) ≠ 0) → ((v k 324 1064) ≠ 0) → False := m2y10 (v k 648 2127) (v k 324 1064) (eqAt k 108 2127)

private theorem l3852 (k : Nat) : ((v k 648 2128) = 2) → ((v k 648 2127) ≠ 0) → ((v k 324 1064) ≠ 0) → False := m2y20 (v k 648 2127) (v k 324 1064) (eqAt k 108 2127)

private theorem l3856 (k : Nat) : ((v k 648 2128) = 3) → ((v k 648 2127) ≠ 0) → ((v k 324 1064) ≠ 0) → False := m2y30 (v k 648 2127) (v k 324 1064) (eqAt k 108 2127)

private theorem l3859 (k : Nat) : ((v k 648 2129) = 0) → ((v k 648 2128) = 0) → False := monex00 (v k 648 2128) (eqAt k 108 2128)

private theorem l3869 (k : Nat) : ((v k 648 2130) = 0) → ((v k 648 2129) = 0) → False := m23x00 (v k 648 2129) (v k 324 1065) (v k 216 710) (eqAt k 108 2129)

private theorem l3871 (k : Nat) : ((v k 648 2130) = 0) → ((v k 216 710) = 0) → False := m23x02 (v k 648 2129) (v k 324 1065) (v k 216 710) (eqAt k 108 2129)

private theorem l3874 (k : Nat) : ((v k 648 2130) = 1) → ((v k 216 710) = 1) → False := m23x12 (v k 648 2129) (v k 324 1065) (v k 216 710) (eqAt k 108 2129)

private theorem l3879 (k : Nat) : ((v k 648 2130) = 2) → ((v k 648 2129) ≠ 0) → ((v k 324 1065) ≠ 0) → ((v k 216 710) ≠ 0) → False := m23y20 (v k 648 2129) (v k 324 1065) (v k 216 710) (eqAt k 108 2129)

private theorem l3884 (k : Nat) : ((v k 648 2130) = 3) → ((v k 648 2129) ≠ 0) → ((v k 324 1065) ≠ 0) → ((v k 216 710) ≠ 0) → False := m23y30 (v k 648 2129) (v k 324 1065) (v k 216 710) (eqAt k 108 2129)

private theorem l3887 (k : Nat) : ((v k 648 2131) = 0) → ((v k 648 2130) = 0) → False := monex00 (v k 648 2130) (eqAt k 108 2130)

private theorem l3892 (k : Nat) : ((v k 648 2131) = 2) → ((v k 648 2130) ≠ 1) → False := money21 (v k 648 2130) (eqAt k 108 2130)

private theorem l3895 (k : Nat) : ((v k 648 2131) = 3) → ((v k 648 2130) ≠ 1) → False := money31 (v k 648 2130) (eqAt k 108 2130)

private theorem l3899 (k : Nat) : ((v k 648 2132) = 1) → ((v k 648 2131) = 1) → False := m2x10 (v k 648 2131) (v k 324 1066) (eqAt k 108 2131)

private theorem l3912 (k : Nat) : ((v k 648 2133) = 0) → ((v k 216 711) = 0) → False := m3x01 (v k 648 2132) (v k 216 711) (eqAt k 108 2132)

private theorem l3919 (k : Nat) : ((v k 648 2133) = 2) → ((v k 648 2132) ≠ 1) → ((v k 216 711) ≠ 1) → False := m3y21 (v k 648 2132) (v k 216 711) (eqAt k 108 2132)

private theorem l3923 (k : Nat) : ((v k 648 2133) = 3) → ((v k 648 2132) ≠ 1) → ((v k 216 711) ≠ 1) → False := m3y31 (v k 648 2132) (v k 216 711) (eqAt k 108 2132)

private theorem l3926 (k : Nat) : ((v k 1296 4162) = 0) → ((v k 648 2081) = 0) → False := m2x01 (v k 1296 4161) (v k 648 2081) (eqAt k 216 4161)

private theorem l3941 (k : Nat) : ((v k 1296 4163) = 1) → ((v k 1296 4162) ≠ 0) → False := money10 (v k 1296 4162) (eqAt k 216 4162)

private theorem l3943 (k : Nat) : ((v k 1296 4163) = 2) → ((v k 1296 4162) ≠ 0) → False := money20 (v k 1296 4162) (eqAt k 216 4162)

private theorem l3946 (k : Nat) : ((v k 1296 4163) = 3) → ((v k 1296 4162) ≠ 0) → False := money30 (v k 1296 4162) (eqAt k 216 4162)

private theorem l3948 (k : Nat) : ((v k 1296 4163) = 3) → ((v k 1296 4162) ≠ 2) → False := money32 (v k 1296 4162) (eqAt k 216 4162)

private theorem l3949 (k : Nat) : ((v k 1296 4164) = 0) → ((v k 1296 4163) = 0) → False := m23x00 (v k 1296 4163) (v k 648 2082) (v k 432 1388) (eqAt k 216 4163)

private theorem l3953 (k : Nat) : ((v k 1296 4164) = 1) → ((v k 648 2082) = 1) → False := m23x11 (v k 1296 4163) (v k 648 2082) (v k 432 1388) (eqAt k 216 4163)

private theorem l3958 (k : Nat) : ((v k 1296 4164) = 2) → ((v k 432 1388) = 2) → False := m23x22 (v k 1296 4163) (v k 648 2082) (v k 432 1388) (eqAt k 216 4163)

private theorem l3968 (k : Nat) : ((v k 1296 4179) = 0) → ((v k 432 1393) = 0) → False := m3x01 (v k 1296 4178) (v k 432 1393) (eqAt k 216 4178)

private theorem l3985 (k : Nat) : ((v k 1296 4180) = 1) → ((v k 1296 4179) ≠ 0) → ((v k 648 2090) ≠ 0) → False := m2y10 (v k 1296 4179) (v k 648 2090) (eqAt k 216 4179)

private theorem l3988 (k : Nat) : ((v k 1296 4180) = 2) → ((v k 1296 4179) ≠ 0) → ((v k 648 2090) ≠ 0) → False := m2y20 (v k 1296 4179) (v k 648 2090) (eqAt k 216 4179)

private theorem l3992 (k : Nat) : ((v k 1296 4180) = 3) → ((v k 1296 4179) ≠ 0) → ((v k 648 2090) ≠ 0) → False := m2y30 (v k 1296 4179) (v k 648 2090) (eqAt k 216 4179)

private theorem l3995 (k : Nat) : ((v k 1296 4181) = 0) → ((v k 1296 4180) = 0) → False := monex00 (v k 1296 4180) (eqAt k 216 4180)

private theorem l4000 (k : Nat) : ((v k 1296 4181) = 2) → ((v k 1296 4180) ≠ 1) → False := money21 (v k 1296 4180) (eqAt k 216 4180)

private theorem l4003 (k : Nat) : ((v k 1296 4181) = 3) → ((v k 1296 4180) ≠ 1) → False := money31 (v k 1296 4180) (eqAt k 216 4180)

private theorem l4006 (k : Nat) : ((v k 1296 4182) = 0) → ((v k 648 2091) = 0) → False := m23x01 (v k 1296 4181) (v k 648 2091) (v k 432 1394) (eqAt k 216 4181)

private theorem l4008 (k : Nat) : ((v k 1296 4182) = 1) → ((v k 1296 4181) = 1) → False := m23x10 (v k 1296 4181) (v k 648 2091) (v k 432 1394) (eqAt k 216 4181)

private theorem l4014 (k : Nat) : ((v k 1296 4182) = 2) → ((v k 432 1394) = 2) → False := m23x22 (v k 1296 4181) (v k 648 2091) (v k 432 1394) (eqAt k 216 4181)

private theorem l4024 (k : Nat) : ((v k 1296 4185) = 0) → ((v k 432 1395) = 0) → False := m3x01 (v k 1296 4184) (v k 432 1395) (eqAt k 216 4184)

private theorem l4040 (k : Nat) : ((v k 1296 4186) = 1) → ((v k 648 2093) = 1) → False := m2x11 (v k 1296 4185) (v k 648 2093) (eqAt k 216 4185)

private theorem l4044 (k : Nat) : ((v k 1296 4186) = 2) → ((v k 1296 4185) ≠ 0) → ((v k 648 2093) ≠ 0) → False := m2y20 (v k 1296 4185) (v k 648 2093) (eqAt k 216 4185)

private theorem l4048 (k : Nat) : ((v k 1296 4186) = 3) → ((v k 1296 4185) ≠ 0) → ((v k 648 2093) ≠ 0) → False := m2y30 (v k 1296 4185) (v k 648 2093) (eqAt k 216 4185)

private theorem l4050 (k : Nat) : ((v k 1296 4186) = 3) → ((v k 1296 4185) ≠ 2) → ((v k 648 2093) ≠ 2) → False := m2y32 (v k 1296 4185) (v k 648 2093) (eqAt k 216 4185)

private theorem l4051 (k : Nat) : ((v k 1296 4187) = 0) → ((v k 1296 4186) = 0) → False := monex00 (v k 1296 4186) (eqAt k 216 4186)

private theorem l4056 (k : Nat) : ((v k 1296 4187) = 2) → ((v k 1296 4186) ≠ 1) → False := money21 (v k 1296 4186) (eqAt k 216 4186)

private theorem l4058 (k : Nat) : ((v k 1296 4187) = 3) → ((v k 1296 4186) ≠ 0) → False := money30 (v k 1296 4186) (eqAt k 216 4186)

private theorem l4060 (k : Nat) : ((v k 1296 4187) = 3) → ((v k 1296 4186) ≠ 2) → False := money32 (v k 1296 4186) (eqAt k 216 4186)

private theorem l4062 (k : Nat) : ((v k 1296 4188) = 0) → ((v k 648 2094) = 0) → False := m23x01 (v k 1296 4187) (v k 648 2094) (v k 432 1396) (eqAt k 216 4187)

private theorem l4064 (k : Nat) : ((v k 1296 4188) = 1) → ((v k 1296 4187) = 1) → False := m23x10 (v k 1296 4187) (v k 648 2094) (v k 432 1396) (eqAt k 216 4187)

private theorem l4070 (k : Nat) : ((v k 1296 4188) = 2) → ((v k 432 1396) = 2) → False := m23x22 (v k 1296 4187) (v k 648 2094) (v k 432 1396) (eqAt k 216 4187)

private theorem l4080 (k : Nat) : ((v k 1296 4191) = 0) → ((v k 432 1397) = 0) → False := m3x01 (v k 1296 4190) (v k 432 1397) (eqAt k 216 4190)

private theorem l4097 (k : Nat) : ((v k 1296 4192) = 1) → ((v k 1296 4191) ≠ 0) → ((v k 648 2096) ≠ 0) → False := m2y10 (v k 1296 4191) (v k 648 2096) (eqAt k 216 4191)

private theorem l4100 (k : Nat) : ((v k 1296 4192) = 2) → ((v k 1296 4191) ≠ 0) → ((v k 648 2096) ≠ 0) → False := m2y20 (v k 1296 4191) (v k 648 2096) (eqAt k 216 4191)

private theorem l4104 (k : Nat) : ((v k 1296 4192) = 3) → ((v k 1296 4191) ≠ 0) → ((v k 648 2096) ≠ 0) → False := m2y30 (v k 1296 4191) (v k 648 2096) (eqAt k 216 4191)

private theorem l4107 (k : Nat) : ((v k 1296 4193) = 0) → ((v k 1296 4192) = 0) → False := monex00 (v k 1296 4192) (eqAt k 216 4192)

private theorem l4112 (k : Nat) : ((v k 1296 4193) = 2) → ((v k 1296 4192) ≠ 1) → False := money21 (v k 1296 4192) (eqAt k 216 4192)

private theorem l4114 (k : Nat) : ((v k 1296 4193) = 3) → ((v k 1296 4192) ≠ 0) → False := money30 (v k 1296 4192) (eqAt k 216 4192)

private theorem l4116 (k : Nat) : ((v k 1296 4193) = 3) → ((v k 1296 4192) ≠ 2) → False := money32 (v k 1296 4192) (eqAt k 216 4192)

private theorem l4118 (k : Nat) : ((v k 1296 4194) = 0) → ((v k 648 2097) = 0) → False := m23x01 (v k 1296 4193) (v k 648 2097) (v k 432 1398) (eqAt k 216 4193)

private theorem l4119 (k : Nat) : ((v k 1296 4194) = 0) → ((v k 432 1398) = 0) → False := m23x02 (v k 1296 4193) (v k 648 2097) (v k 432 1398) (eqAt k 216 4193)

private theorem l4120 (k : Nat) : ((v k 1296 4194) = 1) → ((v k 1296 4193) = 1) → False := m23x10 (v k 1296 4193) (v k 648 2097) (v k 432 1398) (eqAt k 216 4193)

private theorem l4126 (k : Nat) : ((v k 1296 4194) = 2) → ((v k 432 1398) = 2) → False := m23x22 (v k 1296 4193) (v k 648 2097) (v k 432 1398) (eqAt k 216 4193)

private theorem l4137 (k : Nat) : ((v k 1296 4195) = 1) → ((v k 1296 4194) ≠ 0) → False := money10 (v k 1296 4194) (eqAt k 216 4194)

private theorem l4139 (k : Nat) : ((v k 1296 4195) = 2) → ((v k 1296 4194) ≠ 0) → False := money20 (v k 1296 4194) (eqAt k 216 4194)

private theorem l4142 (k : Nat) : ((v k 1296 4195) = 3) → ((v k 1296 4194) ≠ 0) → False := money30 (v k 1296 4194) (eqAt k 216 4194)

private theorem l4145 (k : Nat) : ((v k 1296 4196) = 0) → ((v k 1296 4195) = 0) → False := m2x00 (v k 1296 4195) (v k 648 2098) (eqAt k 216 4195)

private theorem l4162 (k : Nat) : ((v k 1296 4197) = 1) → ((v k 432 1399) = 1) → False := m3x11 (v k 1296 4196) (v k 432 1399) (eqAt k 216 4196)

private theorem l4166 (k : Nat) : ((v k 1296 4197) = 2) → ((v k 1296 4196) ≠ 0) → ((v k 432 1399) ≠ 0) → False := m3y20 (v k 1296 4196) (v k 432 1399) (eqAt k 216 4196)

private theorem l4170 (k : Nat) : ((v k 1296 4197) = 3) → ((v k 1296 4196) ≠ 0) → ((v k 432 1399) ≠ 0) → False := m3y30 (v k 1296 4196) (v k 432 1399) (eqAt k 216 4196)

private theorem l4173 (k : Nat) : ((v k 1296 4198) = 0) → ((v k 1296 4197) = 0) → False := m2x00 (v k 1296 4197) (v k 648 2099) (eqAt k 216 4197)

private theorem l4174 (k : Nat) : ((v k 1296 4198) = 0) → ((v k 648 2099) = 0) → False := m2x01 (v k 1296 4197) (v k 648 2099) (eqAt k 216 4197)

private theorem l4189 (k : Nat) : ((v k 1296 4199) = 1) → ((v k 1296 4198) ≠ 0) → False := money10 (v k 1296 4198) (eqAt k 216 4198)

private theorem l4191 (k : Nat) : ((v k 1296 4199) = 2) → ((v k 1296 4198) ≠ 0) → False := money20 (v k 1296 4198) (eqAt k 216 4198)

private theorem l4194 (k : Nat) : ((v k 1296 4199) = 3) → ((v k 1296 4198) ≠ 0) → False := money30 (v k 1296 4198) (eqAt k 216 4198)

private theorem l4196 (k : Nat) : ((v k 1296 4199) = 3) → ((v k 1296 4198) ≠ 2) → False := money32 (v k 1296 4198) (eqAt k 216 4198)

private theorem l4197 (k : Nat) : ((v k 1296 4200) = 0) → ((v k 1296 4199) = 0) → False := m23x00 (v k 1296 4199) (v k 648 2100) (v k 432 1400) (eqAt k 216 4199)

private theorem l4201 (k : Nat) : ((v k 1296 4200) = 1) → ((v k 648 2100) = 1) → False := m23x11 (v k 1296 4199) (v k 648 2100) (v k 432 1400) (eqAt k 216 4199)

private theorem l4206 (k : Nat) : ((v k 1296 4200) = 2) → ((v k 432 1400) = 2) → False := m23x22 (v k 1296 4199) (v k 648 2100) (v k 432 1400) (eqAt k 216 4199)

private theorem l4216 (k : Nat) : ((v k 1296 4233) = 0) → ((v k 432 1411) = 0) → False := m3x01 (v k 1296 4232) (v k 432 1411) (eqAt k 216 4232)

private theorem l4230 (k : Nat) : ((v k 1296 4234) = 0) → ((v k 648 2117) = 0) → False := m2x01 (v k 1296 4233) (v k 648 2117) (eqAt k 216 4233)

private theorem l4233 (k : Nat) : ((v k 1296 4234) = 1) → ((v k 1296 4233) ≠ 0) → ((v k 648 2117) ≠ 0) → False := m2y10 (v k 1296 4233) (v k 648 2117) (eqAt k 216 4233)

private theorem l4236 (k : Nat) : ((v k 1296 4234) = 2) → ((v k 1296 4233) ≠ 0) → ((v k 648 2117) ≠ 0) → False := m2y20 (v k 1296 4233) (v k 648 2117) (eqAt k 216 4233)

private theorem l4240 (k : Nat) : ((v k 1296 4234) = 3) → ((v k 1296 4233) ≠ 0) → ((v k 648 2117) ≠ 0) → False := m2y30 (v k 1296 4233) (v k 648 2117) (eqAt k 216 4233)

private theorem l4243 (k : Nat) : ((v k 1296 4235) = 0) → ((v k 1296 4234) = 0) → False := monex00 (v k 1296 4234) (eqAt k 216 4234)

private theorem l4245 (k : Nat) : ((v k 1296 4235) = 1) → ((v k 1296 4234) ≠ 0) → False := money10 (v k 1296 4234) (eqAt k 216 4234)

private theorem l4247 (k : Nat) : ((v k 1296 4235) = 2) → ((v k 1296 4234) ≠ 0) → False := money20 (v k 1296 4234) (eqAt k 216 4234)

private theorem l4248 (k : Nat) : ((v k 1296 4235) = 2) → ((v k 1296 4234) ≠ 1) → False := money21 (v k 1296 4234) (eqAt k 216 4234)

private theorem l4250 (k : Nat) : ((v k 1296 4235) = 3) → ((v k 1296 4234) ≠ 0) → False := money30 (v k 1296 4234) (eqAt k 216 4234)

private theorem l4252 (k : Nat) : ((v k 1296 4235) = 3) → ((v k 1296 4234) ≠ 2) → False := money32 (v k 1296 4234) (eqAt k 216 4234)

private theorem l4253 (k : Nat) : ((v k 1296 4236) = 0) → ((v k 1296 4235) = 0) → False := m23x00 (v k 1296 4235) (v k 648 2118) (v k 432 1412) (eqAt k 216 4235)

private theorem l4254 (k : Nat) : ((v k 1296 4236) = 0) → ((v k 648 2118) = 0) → False := m23x01 (v k 1296 4235) (v k 648 2118) (v k 432 1412) (eqAt k 216 4235)

private theorem l4256 (k : Nat) : ((v k 1296 4236) = 1) → ((v k 1296 4235) = 1) → False := m23x10 (v k 1296 4235) (v k 648 2118) (v k 432 1412) (eqAt k 216 4235)

private theorem l4257 (k : Nat) : ((v k 1296 4236) = 1) → ((v k 648 2118) = 1) → False := m23x11 (v k 1296 4235) (v k 648 2118) (v k 432 1412) (eqAt k 216 4235)

private theorem l4262 (k : Nat) : ((v k 1296 4236) = 2) → ((v k 432 1412) = 2) → False := m23x22 (v k 1296 4235) (v k 648 2118) (v k 432 1412) (eqAt k 216 4235)

private theorem l4272 (k : Nat) : ((v k 1296 4239) = 0) → ((v k 432 1413) = 0) → False := m3x01 (v k 1296 4238) (v k 432 1413) (eqAt k 216 4238)

private theorem l4289 (k : Nat) : ((v k 1296 4240) = 1) → ((v k 1296 4239) ≠ 0) → ((v k 648 2120) ≠ 0) → False := m2y10 (v k 1296 4239) (v k 648 2120) (eqAt k 216 4239)

private theorem l4292 (k : Nat) : ((v k 1296 4240) = 2) → ((v k 1296 4239) ≠ 0) → ((v k 648 2120) ≠ 0) → False := m2y20 (v k 1296 4239) (v k 648 2120) (eqAt k 216 4239)

private theorem l4296 (k : Nat) : ((v k 1296 4240) = 3) → ((v k 1296 4239) ≠ 0) → ((v k 648 2120) ≠ 0) → False := m2y30 (v k 1296 4239) (v k 648 2120) (eqAt k 216 4239)

private theorem l4299 (k : Nat) : ((v k 1296 4241) = 0) → ((v k 1296 4240) = 0) → False := monex00 (v k 1296 4240) (eqAt k 216 4240)

private theorem l4304 (k : Nat) : ((v k 1296 4241) = 2) → ((v k 1296 4240) ≠ 1) → False := money21 (v k 1296 4240) (eqAt k 216 4240)

private theorem l4306 (k : Nat) : ((v k 1296 4241) = 3) → ((v k 1296 4240) ≠ 0) → False := money30 (v k 1296 4240) (eqAt k 216 4240)

private theorem l4308 (k : Nat) : ((v k 1296 4241) = 3) → ((v k 1296 4240) ≠ 2) → False := money32 (v k 1296 4240) (eqAt k 216 4240)

private theorem l4310 (k : Nat) : ((v k 1296 4242) = 0) → ((v k 648 2121) = 0) → False := m23x01 (v k 1296 4241) (v k 648 2121) (v k 432 1414) (eqAt k 216 4241)

private theorem l4312 (k : Nat) : ((v k 1296 4242) = 1) → ((v k 1296 4241) = 1) → False := m23x10 (v k 1296 4241) (v k 648 2121) (v k 432 1414) (eqAt k 216 4241)

private theorem l4318 (k : Nat) : ((v k 1296 4242) = 2) → ((v k 432 1414) = 2) → False := m23x22 (v k 1296 4241) (v k 648 2121) (v k 432 1414) (eqAt k 216 4241)

private theorem l4328 (k : Nat) : ((v k 1296 4251) = 0) → ((v k 432 1417) = 0) → False := m3x01 (v k 1296 4250) (v k 432 1417) (eqAt k 216 4250)

private theorem l4345 (k : Nat) : ((v k 1296 4252) = 1) → ((v k 1296 4251) ≠ 0) → ((v k 648 2126) ≠ 0) → False := m2y10 (v k 1296 4251) (v k 648 2126) (eqAt k 216 4251)

private theorem l4348 (k : Nat) : ((v k 1296 4252) = 2) → ((v k 1296 4251) ≠ 0) → ((v k 648 2126) ≠ 0) → False := m2y20 (v k 1296 4251) (v k 648 2126) (eqAt k 216 4251)

private theorem l4352 (k : Nat) : ((v k 1296 4252) = 3) → ((v k 1296 4251) ≠ 0) → ((v k 648 2126) ≠ 0) → False := m2y30 (v k 1296 4251) (v k 648 2126) (eqAt k 216 4251)

private theorem l4355 (k : Nat) : ((v k 1296 4253) = 0) → ((v k 1296 4252) = 0) → False := monex00 (v k 1296 4252) (eqAt k 216 4252)

private theorem l4360 (k : Nat) : ((v k 1296 4253) = 2) → ((v k 1296 4252) ≠ 1) → False := money21 (v k 1296 4252) (eqAt k 216 4252)

private theorem l4362 (k : Nat) : ((v k 1296 4253) = 3) → ((v k 1296 4252) ≠ 0) → False := money30 (v k 1296 4252) (eqAt k 216 4252)

private theorem l4364 (k : Nat) : ((v k 1296 4253) = 3) → ((v k 1296 4252) ≠ 2) → False := money32 (v k 1296 4252) (eqAt k 216 4252)

private theorem l4366 (k : Nat) : ((v k 1296 4254) = 0) → ((v k 648 2127) = 0) → False := m23x01 (v k 1296 4253) (v k 648 2127) (v k 432 1418) (eqAt k 216 4253)

private theorem l4368 (k : Nat) : ((v k 1296 4254) = 1) → ((v k 1296 4253) = 1) → False := m23x10 (v k 1296 4253) (v k 648 2127) (v k 432 1418) (eqAt k 216 4253)

private theorem l4374 (k : Nat) : ((v k 1296 4254) = 2) → ((v k 432 1418) = 2) → False := m23x22 (v k 1296 4253) (v k 648 2127) (v k 432 1418) (eqAt k 216 4253)

private theorem l4384 (k : Nat) : ((v k 1296 4257) = 0) → ((v k 432 1419) = 0) → False := m3x01 (v k 1296 4256) (v k 432 1419) (eqAt k 216 4256)

private theorem l4401 (k : Nat) : ((v k 1296 4258) = 1) → ((v k 1296 4257) ≠ 0) → ((v k 648 2129) ≠ 0) → False := m2y10 (v k 1296 4257) (v k 648 2129) (eqAt k 216 4257)

private theorem l4404 (k : Nat) : ((v k 1296 4258) = 2) → ((v k 1296 4257) ≠ 0) → ((v k 648 2129) ≠ 0) → False := m2y20 (v k 1296 4257) (v k 648 2129) (eqAt k 216 4257)

private theorem l4408 (k : Nat) : ((v k 1296 4258) = 3) → ((v k 1296 4257) ≠ 0) → ((v k 648 2129) ≠ 0) → False := m2y30 (v k 1296 4257) (v k 648 2129) (eqAt k 216 4257)

private theorem l4411 (k : Nat) : ((v k 1296 4259) = 0) → ((v k 1296 4258) = 0) → False := monex00 (v k 1296 4258) (eqAt k 216 4258)

private theorem l4416 (k : Nat) : ((v k 1296 4259) = 2) → ((v k 1296 4258) ≠ 1) → False := money21 (v k 1296 4258) (eqAt k 216 4258)

private theorem l4418 (k : Nat) : ((v k 1296 4259) = 3) → ((v k 1296 4258) ≠ 0) → False := money30 (v k 1296 4258) (eqAt k 216 4258)

private theorem l4420 (k : Nat) : ((v k 1296 4259) = 3) → ((v k 1296 4258) ≠ 2) → False := money32 (v k 1296 4258) (eqAt k 216 4258)

private theorem l4422 (k : Nat) : ((v k 1296 4260) = 0) → ((v k 648 2130) = 0) → False := m23x01 (v k 1296 4259) (v k 648 2130) (v k 432 1420) (eqAt k 216 4259)

private theorem l4424 (k : Nat) : ((v k 1296 4260) = 1) → ((v k 1296 4259) = 1) → False := m23x10 (v k 1296 4259) (v k 648 2130) (v k 432 1420) (eqAt k 216 4259)

private theorem l4430 (k : Nat) : ((v k 1296 4260) = 2) → ((v k 432 1420) = 2) → False := m23x22 (v k 1296 4259) (v k 648 2130) (v k 432 1420) (eqAt k 216 4259)

private theorem l4441 (k : Nat) : ((v k 1296 4261) = 1) → ((v k 1296 4260) ≠ 0) → False := money10 (v k 1296 4260) (eqAt k 216 4260)

private theorem l4443 (k : Nat) : ((v k 1296 4261) = 2) → ((v k 1296 4260) ≠ 0) → False := money20 (v k 1296 4260) (eqAt k 216 4260)

private theorem l4446 (k : Nat) : ((v k 1296 4261) = 3) → ((v k 1296 4260) ≠ 0) → False := money30 (v k 1296 4260) (eqAt k 216 4260)

private theorem l4449 (k : Nat) : ((v k 1296 4262) = 0) → ((v k 1296 4261) = 0) → False := m2x00 (v k 1296 4261) (v k 648 2131) (eqAt k 216 4261)

private theorem l4466 (k : Nat) : ((v k 1296 4263) = 1) → ((v k 432 1421) = 1) → False := m3x11 (v k 1296 4262) (v k 432 1421) (eqAt k 216 4262)

private theorem l4470 (k : Nat) : ((v k 1296 4263) = 2) → ((v k 1296 4262) ≠ 0) → ((v k 432 1421) ≠ 0) → False := m3y20 (v k 1296 4262) (v k 432 1421) (eqAt k 216 4262)

private theorem l4474 (k : Nat) : ((v k 1296 4263) = 3) → ((v k 1296 4262) ≠ 0) → ((v k 432 1421) ≠ 0) → False := m3y30 (v k 1296 4262) (v k 432 1421) (eqAt k 216 4262)

private theorem l4477 (k : Nat) : ((v k 1296 4264) = 0) → ((v k 1296 4263) = 0) → False := m2x00 (v k 1296 4263) (v k 648 2132) (eqAt k 216 4263)

private theorem l4493 (k : Nat) : ((v k 1296 4265) = 1) → ((v k 1296 4264) ≠ 0) → False := money10 (v k 1296 4264) (eqAt k 216 4264)

private theorem l4495 (k : Nat) : ((v k 1296 4265) = 2) → ((v k 1296 4264) ≠ 0) → False := money20 (v k 1296 4264) (eqAt k 216 4264)

private theorem l4498 (k : Nat) : ((v k 1296 4265) = 3) → ((v k 1296 4264) ≠ 0) → False := money30 (v k 1296 4264) (eqAt k 216 4264)

private theorem l4500 (k : Nat) : ((v k 1296 4265) = 3) → ((v k 1296 4264) ≠ 2) → False := money32 (v k 1296 4264) (eqAt k 216 4264)

private theorem l4501 (k : Nat) : ((v k 1296 4266) = 0) → ((v k 1296 4265) = 0) → False := m23x00 (v k 1296 4265) (v k 648 2133) (v k 432 1422) (eqAt k 216 4265)

private theorem l4505 (k : Nat) : ((v k 1296 4266) = 1) → ((v k 648 2133) = 1) → False := m23x11 (v k 1296 4265) (v k 648 2133) (v k 432 1422) (eqAt k 216 4265)

private theorem l4510 (k : Nat) : ((v k 1296 4266) = 2) → ((v k 432 1422) = 2) → False := m23x22 (v k 1296 4265) (v k 648 2133) (v k 432 1422) (eqAt k 216 4265)

private theorem l4519 (k : Nat) (h : Excluded k) : ((v k 1296 4164) = 3) → False := h.1

private theorem l4520 (k : Nat) (h : Excluded k) : ((v k 1296 4182) = 3) → False := h.2.1

private theorem l4521 (k : Nat) (h : Excluded k) : ((v k 1296 4188) = 3) → False := h.2.2.1

private theorem l4522 (k : Nat) (h : Excluded k) : ((v k 1296 4194) = 3) → False := h.2.2.2.1

private theorem l4523 (k : Nat) (h : Excluded k) : ((v k 1296 4200) = 3) → False := h.2.2.2.2.1

private theorem l4524 (k : Nat) (h : Excluded k) : ((v k 1296 4236) = 3) → False := h.2.2.2.2.2.1

private theorem l4525 (k : Nat) (h : Excluded k) : ((v k 1296 4242) = 3) → False := h.2.2.2.2.2.2.1

private theorem l4526 (k : Nat) (h : Excluded k) : ((v k 1296 4254) = 3) → False := h.2.2.2.2.2.2.2.1

private theorem l4527 (k : Nat) (h : Excluded k) : ((v k 1296 4260) = 3) → False := h.2.2.2.2.2.2.2.2.1

private theorem l4528 (k : Nat) (h : Excluded k) : ((v k 1296 4266) = 3) → False := h.2.2.2.2.2.2.2.2.2

private theorem l4529 (k : Nat) : ((v k 1296 4265) = 3) → False := by
    intro a0
    have s4498 : (v k 1296 4264) = 0 := Classical.byContradiction (fun hw => l4498 k a0 hw)
    have s4500 : (v k 1296 4264) = 2 := Classical.byContradiction (fun hw => l4500 k a0 hw)
    exact l1746 k s4498 s4500

private theorem l4531 (k : Nat) : ((v k 432 1420) ≠ 0) → ((v k 432 1421) ≠ 1) → ((v k 432 1421) ≠ 0) → False := by
    intro a0 a1 a2
    have s3409 : (v k 432 1421) ≠ 2 := (fun hw => l3409 k hw a0)
    have s3412 : (v k 432 1421) ≠ 3 := (fun hw => l3412 k hw a0)
    exact l1114 k a2 a1 s3409 s3412

private theorem l4532 (k : Nat) : ((v k 432 1421) ≠ 1) → ((v k 432 1421) ≠ 0) → False := by
    intro a0 a1
    have s4531 : (v k 432 1420) = 0 := Classical.byContradiction (fun hw => l4531 k hw a0 a1)
    have s1108 : (v k 432 1420) ≠ 1 := (fun hw => l1108 k s4531 hw)
    have s3410 : (v k 432 1421) ≠ 2 := (fun hw => l3410 k hw s1108)
    have s3413 : (v k 432 1421) ≠ 3 := (fun hw => l3413 k hw s1108)
    exact l1114 k a1 a0 s3410 s3413

private theorem l4534 (k : Nat) : ((v k 1296 4259) = 3) → False := by
    intro a0
    have s4418 : (v k 1296 4258) = 0 := Classical.byContradiction (fun hw => l4418 k a0 hw)
    have s4420 : (v k 1296 4258) = 2 := Classical.byContradiction (fun hw => l4420 k a0 hw)
    exact l1704 k s4418 s4420

private theorem l4535 (k : Nat) : ((v k 432 1419) ≠ 0) → ((v k 216 710) ≠ 0) → ((v k 432 1420) ≠ 1) → ((v k 432 1420) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3398 : (v k 432 1420) ≠ 2 := (fun hw => l3398 k hw a0 a1)
    have s3402 : (v k 432 1420) ≠ 3 := (fun hw => l3402 k hw a0 a1)
    exact l1107 k a3 a2 s3398 s3402

private theorem l4536 (k : Nat) (h : Excluded k) : ((v k 648 2130) = 0) → ((v k 1296 4260) ≠ 0) → ((v k 432 1420) ≠ 1) → ((v k 432 1420) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4534 : (v k 1296 4259) ≠ 3 := (fun hw => l4534 k hw)
    have s4527 : (v k 1296 4260) ≠ 3 := (fun hw => l4527 k h hw)
    have s3869 : (v k 648 2129) ≠ 0 := (fun hw => l3869 k a0 hw)
    have s3871 : (v k 216 710) ≠ 0 := (fun hw => l3871 k a0 hw)
    have s4535 : (v k 432 1419) = 0 := Classical.byContradiction (fun hw => l4535 k hw s3871 a2 a3)
    have s1101 : (v k 432 1419) ≠ 1 := (fun hw => l1101 k s4535 hw)
    have s1102 : (v k 432 1419) ≠ 2 := (fun hw => l1102 k s4535 hw)
    have s4384 : (v k 1296 4257) ≠ 0 := (fun hw => l4384 k hw s4535)
    have s4401 : (v k 1296 4258) ≠ 1 := (fun hw => l4401 k hw s4384 s3869)
    have s4404 : (v k 1296 4258) ≠ 2 := (fun hw => l4404 k hw s4384 s3869)
    have s4408 : (v k 1296 4258) ≠ 3 := (fun hw => l4408 k hw s4384 s3869)
    have s4416 : (v k 1296 4259) ≠ 2 := (fun hw => l4416 k hw s4401)
    have s1702 : (v k 1296 4258) = 0 := Classical.byContradiction (fun hw => l1702 k hw s4401 s4404 s4408)
    have s4411 : (v k 1296 4259) ≠ 0 := (fun hw => l4411 k hw s1702)
    have s1709 : (v k 1296 4259) = 1 := Classical.byContradiction (fun hw => l1709 k s4411 hw s4416 s4534)
    have s4424 : (v k 1296 4260) ≠ 1 := (fun hw => l4424 k hw s1709)
    have s1716 : (v k 1296 4260) = 2 := Classical.byContradiction (fun hw => l1716 k a1 s4424 hw s4527)
    have s4430 : (v k 432 1420) ≠ 2 := (fun hw => l4430 k s1716 hw)
    have s1107 : (v k 432 1420) = 3 := Classical.byContradiction (fun hw => l1107 k a3 a2 s4430 hw)
    have s3403 : (v k 216 710) = 1 := Classical.byContradiction (fun hw => l3403 k s1107 s1101 hw)
    have s3404 : (v k 216 710) = 2 := Classical.byContradiction (fun hw => l3404 k s1107 s1102 hw)
    exact l705 k s3403 s3404

private theorem l4538 (k : Nat) : ((v k 1296 4253) = 3) → False := by
    intro a0
    have s4362 : (v k 1296 4252) = 0 := Classical.byContradiction (fun hw => l4362 k a0 hw)
    have s4364 : (v k 1296 4252) = 2 := Classical.byContradiction (fun hw => l4364 k a0 hw)
    exact l1669 k s4362 s4364

private theorem l4547 (k : Nat) (h : Excluded k) : ((v k 216 709) = 1) → ((v k 1296 4254) ≠ 2) → ((v k 648 2127) ≠ 1) → False := by
    intro a0 a1 a2
    have s4538 : (v k 1296 4253) ≠ 3 := (fun hw => l4538 k hw)
    have s4526 : (v k 1296 4254) ≠ 3 := (fun hw => l4526 k h hw)
    have s695 : (v k 216 709) ≠ 0 := (fun hw => l695 k hw a0)
    have s2727 : (v k 216 708) = 0 := Classical.byContradiction (fun hw => l2727 k a0 hw)
    have s3336 : (v k 432 1416) ≠ 0 := (fun hw => l3336 k hw s2727)
    have s3791 : (v k 648 2124) ≠ 0 := (fun hw => l3791 k hw s2727)
    have s3355 : (v k 432 1417) ≠ 1 := (fun hw => l3355 k hw s3336)
    have s3357 : (v k 432 1417) ≠ 2 := (fun hw => l3357 k hw s3336)
    have s3360 : (v k 432 1417) ≠ 3 := (fun hw => l3360 k hw s3336)
    have s3809 : (v k 648 2125) ≠ 1 := (fun hw => l3809 k hw s3791)
    have s3811 : (v k 648 2125) ≠ 2 := (fun hw => l3811 k hw s3791)
    have s3814 : (v k 648 2125) ≠ 3 := (fun hw => l3814 k hw s3791)
    have s1086 : (v k 432 1417) = 0 := Classical.byContradiction (fun hw => l1086 k hw s3355 s3357 s3360)
    have s1345 : (v k 648 2125) = 0 := Classical.byContradiction (fun hw => l1345 k hw s3809 s3811 s3814)
    have s4328 : (v k 1296 4251) ≠ 0 := (fun hw => l4328 k hw s1086)
    have s3817 : (v k 648 2126) ≠ 0 := (fun hw => l3817 k hw s1345)
    have s4348 : (v k 1296 4252) ≠ 2 := (fun hw => l4348 k hw s4328 s3817)
    have s4345 : (v k 1296 4252) ≠ 1 := (fun hw => l4345 k hw s4328 s3817)
    have s4352 : (v k 1296 4252) ≠ 3 := (fun hw => l4352 k hw s4328 s3817)
    have s3838 : (v k 648 2127) ≠ 2 := (fun hw => l3838 k hw s3817 s695)
    have s3842 : (v k 648 2127) ≠ 3 := (fun hw => l3842 k hw s3817 s695)
    have s4360 : (v k 1296 4253) ≠ 2 := (fun hw => l4360 k hw s4345)
    have s1667 : (v k 1296 4252) = 0 := Classical.byContradiction (fun hw => l1667 k hw s4345 s4348 s4352)
    have s1359 : (v k 648 2127) = 0 := Classical.byContradiction (fun hw => l1359 k hw a2 s3838 s3842)
    have s4355 : (v k 1296 4253) ≠ 0 := (fun hw => l4355 k hw s1667)
    have s4366 : (v k 1296 4254) ≠ 0 := (fun hw => l4366 k hw s1359)
    have s1674 : (v k 1296 4253) = 1 := Classical.byContradiction (fun hw => l1674 k s4355 hw s4360 s4538)
    have s1681 : (v k 1296 4254) = 1 := Classical.byContradiction (fun hw => l1681 k s4366 hw a1 s4526)
    exact l4368 k s1681 s1674

private theorem l4549 (k : Nat) : ((v k 108 355) = 1) → ((v k 216 710) = 3) → False := by
    intro a0 a1
    have s373 : (v k 108 355) ≠ 0 := (fun hw => l373 k hw a0)
    have s376 : (v k 108 355) ≠ 2 := (fun hw => l376 k a0 hw)
    have s2746 : (v k 216 709) = 0 := Classical.byContradiction (fun hw => l2746 k a1 hw s373)
    have s2748 : (v k 216 709) = 2 := Classical.byContradiction (fun hw => l2748 k a1 hw s376)
    exact l696 k s2746 s2748

private theorem l4550 (k : Nat) : ((v k 108 355) ≠ 1) → ((v k 216 710) = 3) → False := by
    intro a0 a1
    have s2747 : (v k 216 709) = 1 := Classical.byContradiction (fun hw => l2747 k a1 hw a0)
    have s695 : (v k 216 709) ≠ 0 := (fun hw => l695 k hw s2747)
    have s698 : (v k 216 709) ≠ 2 := (fun hw => l698 k s2747 hw)
    have s2746 : (v k 108 355) = 0 := Classical.byContradiction (fun hw => l2746 k a1 s695 hw)
    have s2748 : (v k 108 355) = 2 := Classical.byContradiction (fun hw => l2748 k a1 s698 hw)
    exact l374 k s2746 s2748

private theorem l4551 (k : Nat) : ((v k 216 710) = 3) → False := by
    intro a0
    have s4549 : (v k 108 355) ≠ 1 := (fun hw => l4549 k hw a0)
    exact l4550 k s4549 a0

private theorem l4552 (k : Nat) (h : Excluded k) : ((v k 216 709) = 1) → False := by
    intro a0
    have s698 : (v k 216 709) ≠ 2 := (fun hw => l698 k a0 hw)
    have s2727 : (v k 216 708) = 0 := Classical.byContradiction (fun hw => l2727 k a0 hw)
    have s3366 : (v k 432 1418) ≠ 1 := (fun hw => l3366 k hw a0)
    have s3834 : (v k 648 2127) ≠ 1 := (fun hw => l3834 k hw a0)
    have s4547 : (v k 1296 4254) = 2 := Classical.byContradiction (fun hw => l4547 k h a0 hw s3834)
    have s3336 : (v k 432 1416) ≠ 0 := (fun hw => l3336 k hw s2727)
    have s4374 : (v k 432 1418) ≠ 2 := (fun hw => l4374 k s4547 hw)
    have s3355 : (v k 432 1417) ≠ 1 := (fun hw => l3355 k hw s3336)
    have s3357 : (v k 432 1417) ≠ 2 := (fun hw => l3357 k hw s3336)
    have s3360 : (v k 432 1417) ≠ 3 := (fun hw => l3360 k hw s3336)
    have s3376 : (v k 432 1418) ≠ 3 := (fun hw => l3376 k hw s3357 s698)
    have s1086 : (v k 432 1417) = 0 := Classical.byContradiction (fun hw => l1086 k hw s3355 s3357 s3360)
    have s1093 : (v k 432 1418) = 0 := Classical.byContradiction (fun hw => l1093 k hw s3366 s4374 s3376)
    exact l3363 k s1093 s1086

private theorem l4553 (k : Nat) : ((v k 216 709) = 3) → False := by
    intro a0
    have s2732 : (v k 216 708) = 0 := Classical.byContradiction (fun hw => l2732 k a0 hw)
    have s2734 : (v k 216 708) = 2 := Classical.byContradiction (fun hw => l2734 k a0 hw)
    exact l689 k s2732 s2734

private theorem l4554 (k : Nat) : ((v k 216 709) = 2) → False := by
    intro a0
    have s2729 : (v k 216 708) = 0 := Classical.byContradiction (fun hw => l2729 k a0 hw)
    have s2730 : (v k 216 708) = 1 := Classical.byContradiction (fun hw => l2730 k a0 hw)
    exact l688 k s2729 s2730

private theorem l4555 (k : Nat) (h : Excluded k) : ((v k 216 709) ≠ 0) → False := by
    intro a0
    have s4554 : (v k 216 709) ≠ 2 := (fun hw => l4554 k hw)
    have s4552 : (v k 216 709) ≠ 1 := (fun hw => l4552 k h hw)
    have s4553 : (v k 216 709) ≠ 3 := (fun hw => l4553 k hw)
    exact l694 k a0 s4552 s4554 s4553

private theorem l4557 (k : Nat) (h : Excluded k) : ((v k 216 710) = 0) → False := by
    intro a0
    have s4555 : (v k 216 709) = 0 := Classical.byContradiction (fun hw => l4555 k h hw)
    exact l2735 k a0 s4555

private theorem l4558 (k : Nat) (h : Excluded k) : ((v k 432 1418) = 0) → False := by
    intro a0
    have s4555 : (v k 216 709) = 0 := Classical.byContradiction (fun hw => l4555 k h hw)
    exact l3364 k a0 s4555

private theorem l4559 (k : Nat) (h : Excluded k) : ((v k 648 2127) = 0) → False := by
    intro a0
    have s4555 : (v k 216 709) = 0 := Classical.byContradiction (fun hw => l4555 k h hw)
    exact l3832 k a0 s4555

private theorem l4562 (k : Nat) : ((v k 1296 4241) = 3) → False := by
    intro a0
    have s4306 : (v k 1296 4240) = 0 := Classical.byContradiction (fun hw => l4306 k a0 hw)
    have s4308 : (v k 1296 4240) = 2 := Classical.byContradiction (fun hw => l4308 k a0 hw)
    exact l1634 k s4306 s4308

private theorem l4565 (k : Nat) : ((v k 1296 4235) = 3) → False := by
    intro a0
    have s4250 : (v k 1296 4234) = 0 := Classical.byContradiction (fun hw => l4250 k a0 hw)
    have s4252 : (v k 1296 4234) = 2 := Classical.byContradiction (fun hw => l4252 k a0 hw)
    exact l1599 k s4250 s4252

private theorem l4568 (k : Nat) : ((v k 648 2118) ≠ 0) → ((v k 648 2119) ≠ 3) → ((v k 648 2119) ≠ 0) → False := by
    intro a0 a1 a2
    have s3753 : (v k 648 2119) ≠ 1 := (fun hw => l3753 k hw a0)
    have s3755 : (v k 648 2119) ≠ 2 := (fun hw => l3755 k hw a0)
    exact l1310 k a2 s3753 s3755 a1

private theorem l4570 (k : Nat) : ((v k 1296 4199) = 3) → False := by
    intro a0
    have s4194 : (v k 1296 4198) = 0 := Classical.byContradiction (fun hw => l4194 k a0 hw)
    have s4196 : (v k 1296 4198) = 2 := Classical.byContradiction (fun hw => l4196 k a0 hw)
    exact l1564 k s4194 s4196

private theorem l4572 (k : Nat) : ((v k 432 1398) ≠ 0) → ((v k 432 1399) ≠ 1) → ((v k 432 1399) ≠ 0) → False := by
    intro a0 a1 a2
    have s3207 : (v k 432 1399) ≠ 2 := (fun hw => l3207 k hw a0)
    have s3210 : (v k 432 1399) ≠ 3 := (fun hw => l3210 k hw a0)
    exact l995 k a2 a1 s3207 s3210

private theorem l4573 (k : Nat) : ((v k 432 1399) ≠ 1) → ((v k 432 1399) ≠ 0) → False := by
    intro a0 a1
    have s4572 : (v k 432 1398) = 0 := Classical.byContradiction (fun hw => l4572 k hw a0 a1)
    have s989 : (v k 432 1398) ≠ 1 := (fun hw => l989 k s4572 hw)
    have s3208 : (v k 432 1399) ≠ 2 := (fun hw => l3208 k hw s989)
    have s3211 : (v k 432 1399) ≠ 3 := (fun hw => l3211 k hw s989)
    exact l995 k a1 a0 s3208 s3211

private theorem l4575 (k : Nat) : ((v k 1296 4193) = 3) → False := by
    intro a0
    have s4114 : (v k 1296 4192) = 0 := Classical.byContradiction (fun hw => l4114 k a0 hw)
    have s4116 : (v k 1296 4192) = 2 := Classical.byContradiction (fun hw => l4116 k a0 hw)
    exact l1522 k s4114 s4116

private theorem l4577 (k : Nat) : ((v k 1296 4187) = 3) → False := by
    intro a0
    have s4058 : (v k 1296 4186) = 0 := Classical.byContradiction (fun hw => l4058 k a0 hw)
    have s4060 : (v k 1296 4186) = 2 := Classical.byContradiction (fun hw => l4060 k a0 hw)
    exact l1487 k s4058 s4060

private theorem l4580 (k : Nat) : ((v k 432 1396) = 1) → ((v k 432 1397) ≠ 3) → ((v k 432 1397) ≠ 0) → False := by
    intro a0 a1 a2
    have s975 : (v k 432 1396) ≠ 0 := (fun hw => l975 k hw a0)
    have s3176 : (v k 432 1397) ≠ 1 := (fun hw => l3176 k hw a0)
    have s3179 : (v k 432 1397) ≠ 2 := (fun hw => l3179 k hw s975)
    exact l981 k a2 s3176 s3179 a1

private theorem l4581 (k : Nat) : ((v k 144 466) ≠ 0) → ((v k 432 1397) ≠ 0) → ((v k 216 699) = 1) → ((v k 432 1398) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3189 : (v k 432 1398) ≠ 1 := (fun hw => l3189 k hw a2)
    have s625 : (v k 216 699) ≠ 0 := (fun hw => l625 k hw a2)
    have s3195 : (v k 432 1398) ≠ 2 := (fun hw => l3195 k hw a1 s625 a0)
    have s3200 : (v k 432 1398) ≠ 3 := (fun hw => l3200 k hw a1 s625 a0)
    exact l988 k a3 s3189 s3195 s3200

private theorem l4582 (k : Nat) : ((v k 432 1397) ≠ 0) → ((v k 216 699) = 1) → ((v k 432 1398) ≠ 0) → False := by
    intro a0 a1 a2
    have s4581 : (v k 144 466) = 0 := Classical.byContradiction (fun hw => l4581 k hw a0 a1 a2)
    have s2378 : (v k 72 233) ≠ 0 := (fun hw => l2378 k s4581 hw)
    have s2611 : (v k 216 698) = 0 := Classical.byContradiction (fun hw => l2611 k a1 hw s2378)
    have s3162 : (v k 432 1396) ≠ 0 := (fun hw => l3162 k hw s2611)
    have s3177 : (v k 432 1397) ≠ 1 := (fun hw => l3177 k hw s3162)
    have s3179 : (v k 432 1397) ≠ 2 := (fun hw => l3179 k hw s3162)
    have s3182 : (v k 432 1397) ≠ 3 := (fun hw => l3182 k hw s3162)
    exact l981 k a0 s3177 s3179 s3182

private theorem l4583 (k : Nat) : ((v k 648 2094) ≠ 0) → ((v k 648 2095) ≠ 0) → False := by
    intro a0 a1
    have s3603 : (v k 648 2095) ≠ 1 := (fun hw => l3603 k hw a0)
    have s3605 : (v k 648 2095) ≠ 2 := (fun hw => l3605 k hw a0)
    have s3608 : (v k 648 2095) ≠ 3 := (fun hw => l3608 k hw a0)
    exact l1226 k a1 s3603 s3605 s3608

private theorem l4585 (k : Nat) : ((v k 648 2093) = 3) → False := by
    intro a0
    have s3580 : (v k 648 2092) = 0 := Classical.byContradiction (fun hw => l3580 k a0 hw)
    have s3582 : (v k 648 2092) = 2 := Classical.byContradiction (fun hw => l3582 k a0 hw)
    exact l1207 k s3580 s3582

private theorem l4586 (k : Nat) : ((v k 648 2093) = 2) → False := by
    intro a0
    have s3577 : (v k 648 2092) = 0 := Classical.byContradiction (fun hw => l3577 k a0 hw)
    have s3578 : (v k 648 2092) = 1 := Classical.byContradiction (fun hw => l3578 k a0 hw)
    exact l1206 k s3577 s3578

private theorem l4587 (k : Nat) : ((v k 648 2094) = 0) → ((v k 108 349) ≠ 0) → False := by
    intro a0 a1
    have s4585 : (v k 648 2093) ≠ 3 := (fun hw => l4585 k hw)
    have s4586 : (v k 648 2093) ≠ 2 := (fun hw => l4586 k hw)
    have s3583 : (v k 648 2093) ≠ 0 := (fun hw => l3583 k a0 hw)
    have s3584 : (v k 324 1047) ≠ 0 := (fun hw => l3584 k a0 hw)
    have s1212 : (v k 648 2093) = 1 := Classical.byContradiction (fun hw => l1212 k s3583 hw s4586 s4585)
    have s3575 : (v k 648 2092) = 0 := Classical.byContradiction (fun hw => l3575 k s1212 hw)
    have s3560 : (v k 324 1046) ≠ 0 := (fun hw => l3560 k s3575 hw)
    have s2851 : (v k 324 1047) ≠ 1 := (fun hw => l2851 k hw s3560 a1)
    have s2854 : (v k 324 1047) ≠ 2 := (fun hw => l2854 k hw s3560 a1)
    have s2858 : (v k 324 1047) ≠ 3 := (fun hw => l2858 k hw s3560 a1)
    exact l778 k s3584 s2851 s2854 s2858

private theorem l4589 (k : Nat) : ((v k 54 174) ≠ 0) → ((v k 54 175) ≠ 0) → False := by
    intro a0 a1
    have s1937 : (v k 54 175) ≠ 1 := (fun hw => l1937 k hw a0)
    have s1939 : (v k 54 175) ≠ 2 := (fun hw => l1939 k hw a0)
    have s1942 : (v k 54 175) ≠ 3 := (fun hw => l1942 k hw a0)
    exact l176 k a1 s1937 s1939 s1942

private theorem l4590 (k : Nat) : ((v k 108 350) = 0) → False := by
    intro a0
    have s2189 : (v k 108 349) ≠ 0 := (fun hw => l2189 k a0 hw)
    have s2190 : (v k 54 175) ≠ 0 := (fun hw => l2190 k a0 hw)
    have s4589 : (v k 54 174) = 0 := Classical.byContradiction (fun hw => l4589 k hw s2190)
    have s2162 : (v k 108 348) ≠ 0 := (fun hw => l2162 k hw s4589)
    have s2181 : (v k 108 349) ≠ 1 := (fun hw => l2181 k hw s2162)
    have s2183 : (v k 108 349) ≠ 2 := (fun hw => l2183 k hw s2162)
    have s2186 : (v k 108 349) ≠ 3 := (fun hw => l2186 k hw s2162)
    exact l330 k s2189 s2181 s2183 s2186

private theorem l4591 (k : Nat) : ((v k 648 2093) ≠ 0) → ((v k 648 2094) ≠ 0) → ((v k 648 2094) ≠ 1) → ((v k 108 349) = 0) → False := by
    intro a0 a1 a2 a3
    have s2848 : (v k 324 1047) ≠ 0 := (fun hw => l2848 k hw a3)
    have s2594 : (v k 216 698) ≠ 0 := (fun hw => l2594 k hw a3)
    have s3598 : (v k 648 2094) ≠ 3 := (fun hw => l3598 k hw a0 s2848 s2594)
    have s3593 : (v k 648 2094) ≠ 2 := (fun hw => l3593 k hw a0 s2848 s2594)
    exact l1219 k a1 a2 s3593 s3598

private theorem l4592 (k : Nat) : ((v k 324 1046) ≠ 0) → ((v k 648 2092) ≠ 0) → ((v k 648 2091) ≠ 0) → False := by
    intro a0 a1 a2
    have s3563 : (v k 648 2092) ≠ 1 := (fun hw => l3563 k hw a2 a0)
    have s3566 : (v k 648 2092) ≠ 2 := (fun hw => l3566 k hw a2 a0)
    have s3570 : (v k 648 2092) ≠ 3 := (fun hw => l3570 k hw a2 a0)
    exact l1205 k a1 s3563 s3566 s3570

private theorem l4595 (k : Nat) : ((v k 1296 4186) = 3) → ((v k 648 2093) ≠ 0) → False := by
    intro a0 a1
    have s4586 : (v k 648 2093) ≠ 2 := (fun hw => l4586 k hw)
    have s4048 : (v k 1296 4185) = 0 := Classical.byContradiction (fun hw => l4048 k a0 hw a1)
    have s4050 : (v k 1296 4185) = 2 := Classical.byContradiction (fun hw => l4050 k a0 hw s4586)
    exact l1480 k s4048 s4050

private theorem l4596 (k : Nat) : ((v k 144 466) ≠ 0) → ((v k 432 1398) ≠ 1) → ((v k 432 1397) ≠ 0) → ((v k 216 699) ≠ 0) → ((v k 432 1398) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s3195 : (v k 432 1398) ≠ 2 := (fun hw => l3195 k hw a2 a3 a0)
    have s3200 : (v k 432 1398) ≠ 3 := (fun hw => l3200 k hw a2 a3 a0)
    exact l988 k a4 a1 s3195 s3200

private theorem l4598 (k : Nat) (h : Excluded k) : ((v k 648 2093) ≠ 0) → ((v k 1296 4188) ≠ 2) → ((v k 1296 4185) ≠ 0) → ((v k 648 2094) ≠ 1) → ((v k 108 349) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4585 : (v k 648 2093) ≠ 3 := (fun hw => l4585 k hw)
    have s4586 : (v k 648 2093) ≠ 2 := (fun hw => l4586 k hw)
    have s4521 : (v k 1296 4188) ≠ 3 := (fun hw => l4521 k h hw)
    have s4577 : (v k 1296 4187) ≠ 3 := (fun hw => l4577 k hw)
    have s1212 : (v k 648 2093) = 1 := Classical.byContradiction (fun hw => l1212 k a0 hw s4586 s4585)
    have s4591 : (v k 648 2094) = 0 := Classical.byContradiction (fun hw => l4591 k a0 hw a3 a4)
    have s4040 : (v k 1296 4186) ≠ 1 := (fun hw => l4040 k hw s1212)
    have s4062 : (v k 1296 4188) ≠ 0 := (fun hw => l4062 k hw s4591)
    have s4056 : (v k 1296 4187) ≠ 2 := (fun hw => l4056 k hw s4040)
    have s4595 : (v k 1296 4186) ≠ 3 := (fun hw => l4595 k hw a0)
    have s4044 : (v k 1296 4186) ≠ 2 := (fun hw => l4044 k hw a2 a0)
    have s1485 : (v k 1296 4186) = 0 := Classical.byContradiction (fun hw => l1485 k hw s4040 s4044 s4595)
    have s4051 : (v k 1296 4187) ≠ 0 := (fun hw => l4051 k hw s1485)
    have s1499 : (v k 1296 4188) = 1 := Classical.byContradiction (fun hw => l1499 k s4062 hw a1 s4521)
    have s1492 : (v k 1296 4187) = 1 := Classical.byContradiction (fun hw => l1492 k s4051 hw s4056 s4577)
    exact l4064 k s1499 s1492

private theorem l4599 (k : Nat) : ((v k 72 233) ≠ 0) → ((v k 216 699) ≠ 0) → ((v k 216 699) ≠ 1) → ((v k 216 698) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2614 : (v k 216 699) ≠ 2 := (fun hw => l2614 k hw a3 a0)
    have s2618 : (v k 216 699) ≠ 3 := (fun hw => l2618 k hw a3 a0)
    exact l624 k a1 a2 s2614 s2618

private theorem l4602 (k : Nat) : ((v k 162 522) ≠ 0) → ((v k 162 523) ≠ 0) → False := by
    intro a0 a1
    have s2491 : (v k 162 523) ≠ 1 := (fun hw => l2491 k hw a0)
    have s2493 : (v k 162 523) ≠ 2 := (fun hw => l2493 k hw a0)
    have s2496 : (v k 162 523) ≠ 3 := (fun hw => l2496 k hw a0)
    exact l519 k a1 s2491 s2493 s2496

private theorem l4603 (k : Nat) : ((v k 324 1046) = 0) → False := by
    intro a0
    have s2833 : (v k 324 1045) ≠ 0 := (fun hw => l2833 k a0 hw)
    have s2834 : (v k 162 523) ≠ 0 := (fun hw => l2834 k a0 hw)
    have s4602 : (v k 162 522) = 0 := Classical.byContradiction (fun hw => l4602 k hw s2834)
    have s2806 : (v k 324 1044) ≠ 0 := (fun hw => l2806 k hw s4602)
    have s2825 : (v k 324 1045) ≠ 1 := (fun hw => l2825 k hw s2806)
    have s2827 : (v k 324 1045) ≠ 2 := (fun hw => l2827 k hw s2806)
    have s2830 : (v k 324 1045) ≠ 3 := (fun hw => l2830 k hw s2806)
    exact l764 k s2833 s2825 s2827 s2830

private theorem l4604 (k : Nat) : ((v k 648 2089) = 3) → False := by
    intro a0
    have s3528 : (v k 648 2088) = 0 := Classical.byContradiction (fun hw => l3528 k a0 hw)
    have s3530 : (v k 648 2088) = 2 := Classical.byContradiction (fun hw => l3530 k a0 hw)
    exact l1179 k s3528 s3530

private theorem l4605 (k : Nat) : ((v k 648 2089) = 2) → False := by
    intro a0
    have s3525 : (v k 648 2088) = 0 := Classical.byContradiction (fun hw => l3525 k a0 hw)
    have s3526 : (v k 648 2088) = 1 := Classical.byContradiction (fun hw => l3526 k a0 hw)
    exact l1178 k s3525 s3526

private theorem l4606 (k : Nat) : ((v k 216 697) = 3) → False := by
    intro a0
    have s2590 : (v k 216 696) = 0 := Classical.byContradiction (fun hw => l2590 k a0 hw)
    have s2592 : (v k 216 696) = 2 := Classical.byContradiction (fun hw => l2592 k a0 hw)
    exact l605 k s2590 s2592

private theorem l4609 (k : Nat) : ((v k 216 697) = 2) → False := by
    intro a0
    have s2587 : (v k 216 696) = 0 := Classical.byContradiction (fun hw => l2587 k a0 hw)
    have s2588 : (v k 216 696) = 1 := Classical.byContradiction (fun hw => l2588 k a0 hw)
    exact l604 k s2587 s2588

private theorem l4610 (k : Nat) (h : Excluded k) : ((v k 216 697) ≠ 0) → ((v k 432 1394) ≠ 0) → False := by
    intro a0 a1
    have s4606 : (v k 216 697) ≠ 3 := (fun hw => l4606 k hw)
    have s4609 : (v k 216 697) ≠ 2 := (fun hw => l4609 k hw)
    have s4605 : (v k 648 2089) ≠ 2 := (fun hw => l4605 k hw)
    have s4604 : (v k 648 2089) ≠ 3 := (fun hw => l4604 k hw)
    have s4520 : (v k 1296 4182) ≠ 3 := (fun hw => l4520 k h hw)
    have s610 : (v k 216 697) = 1 := Classical.byContradiction (fun hw => l610 k a0 hw s4609 s4606)
    have s2585 : (v k 216 696) = 0 := Classical.byContradiction (fun hw => l2585 k s610 hw)
    have s3136 : (v k 432 1394) ≠ 1 := (fun hw => l3136 k hw s610)
    have s3548 : (v k 648 2091) ≠ 1 := (fun hw => l3548 k hw s610)
    have s3106 : (v k 432 1392) ≠ 0 := (fun hw => l3106 k hw s2585)
    have s3505 : (v k 648 2088) ≠ 0 := (fun hw => l3505 k hw s2585)
    have s3125 : (v k 432 1393) ≠ 1 := (fun hw => l3125 k hw s3106)
    have s3127 : (v k 432 1393) ≠ 2 := (fun hw => l3127 k hw s3106)
    have s3130 : (v k 432 1393) ≠ 3 := (fun hw => l3130 k hw s3106)
    have s3523 : (v k 648 2089) ≠ 1 := (fun hw => l3523 k hw s3505)
    have s953 : (v k 432 1393) = 0 := Classical.byContradiction (fun hw => l953 k hw s3125 s3127 s3130)
    have s3146 : (v k 432 1394) ≠ 3 := (fun hw => l3146 k hw s3127 s4609)
    have s1184 : (v k 648 2089) = 0 := Classical.byContradiction (fun hw => l1184 k hw s3523 s4605 s4604)
    have s3968 : (v k 1296 4179) ≠ 0 := (fun hw => l3968 k hw s953)
    have s960 : (v k 432 1394) = 2 := Classical.byContradiction (fun hw => l960 k a1 s3136 hw s3146)
    have s3531 : (v k 648 2090) ≠ 0 := (fun hw => l3531 k hw s1184)
    have s3985 : (v k 1296 4180) ≠ 1 := (fun hw => l3985 k hw s3968 s3531)
    have s3988 : (v k 1296 4180) ≠ 2 := (fun hw => l3988 k hw s3968 s3531)
    have s3992 : (v k 1296 4180) ≠ 3 := (fun hw => l3992 k hw s3968 s3531)
    have s4014 : (v k 1296 4182) ≠ 2 := (fun hw => l4014 k hw s960)
    have s3556 : (v k 648 2091) ≠ 3 := (fun hw => l3556 k hw s3531 a0)
    have s3552 : (v k 648 2091) ≠ 2 := (fun hw => l3552 k hw s3531 a0)
    have s4000 : (v k 1296 4181) ≠ 2 := (fun hw => l4000 k hw s3985)
    have s4003 : (v k 1296 4181) ≠ 3 := (fun hw => l4003 k hw s3985)
    have s1450 : (v k 1296 4180) = 0 := Classical.byContradiction (fun hw => l1450 k hw s3985 s3988 s3992)
    have s1198 : (v k 648 2091) = 0 := Classical.byContradiction (fun hw => l1198 k hw s3548 s3552 s3556)
    have s3995 : (v k 1296 4181) ≠ 0 := (fun hw => l3995 k hw s1450)
    have s4006 : (v k 1296 4182) ≠ 0 := (fun hw => l4006 k hw s1198)
    have s1457 : (v k 1296 4181) = 1 := Classical.byContradiction (fun hw => l1457 k s3995 hw s4000 s4003)
    have s1464 : (v k 1296 4182) = 1 := Classical.byContradiction (fun hw => l1464 k s4006 hw s4014 s4520)
    exact l4008 k s1464 s1457

private theorem l4611 (k : Nat) (h : Excluded k) : ((v k 432 1395) = 0) → ((v k 432 1396) ≠ 1) → ((v k 432 1396) ≠ 3) → ((v k 108 349) = 0) → ((v k 648 2093) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4586 : (v k 648 2093) ≠ 2 := (fun hw => l4586 k hw)
    have s4585 : (v k 648 2093) ≠ 3 := (fun hw => l4585 k hw)
    have s1212 : (v k 648 2093) = 1 := Classical.byContradiction (fun hw => l1212 k a4 hw s4586 s4585)
    have s3586 : (v k 648 2094) ≠ 1 := (fun hw => l3586 k hw s1212)
    have s3161 : (v k 432 1396) ≠ 0 := (fun hw => l3161 k hw a0)
    have s4024 : (v k 1296 4185) ≠ 0 := (fun hw => l4024 k hw a0)
    have s974 : (v k 432 1396) = 2 := Classical.byContradiction (fun hw => l974 k s3161 a1 hw a2)
    have s4598 : (v k 1296 4188) = 2 := Classical.byContradiction (fun hw => l4598 k h a4 hw s4024 s3586 a3)
    exact l4070 k s4598 s974

private theorem l4614 (k : Nat) : ((v k 1296 4163) = 3) → False := by
    intro a0
    have s3946 : (v k 1296 4162) = 0 := Classical.byContradiction (fun hw => l3946 k a0 hw)
    have s3948 : (v k 1296 4162) = 2 := Classical.byContradiction (fun hw => l3948 k a0 hw)
    exact l1417 k s3946 s3948

private theorem l4616 (k : Nat) : ((v k 648 2117) = 2) → False := by
    intro a0
    have s3727 : (v k 648 2116) = 0 := Classical.byContradiction (fun hw => l3727 k a0 hw)
    have s3728 : (v k 648 2116) = 1 := Classical.byContradiction (fun hw => l3728 k a0 hw)
    exact l1290 k s3727 s3728

private theorem l4617 (k : Nat) : ((v k 648 2117) = 3) → False := by
    intro a0
    have s3730 : (v k 648 2116) = 0 := Classical.byContradiction (fun hw => l3730 k a0 hw)
    have s3732 : (v k 648 2116) = 2 := Classical.byContradiction (fun hw => l3732 k a0 hw)
    exact l1291 k s3730 s3732

private theorem l4618 (k : Nat) : ((v k 648 2114) = 2) → ((v k 648 2115) = 3) → False := by
    intro a0 a1
    have s1277 : (v k 648 2114) ≠ 0 := (fun hw => l1277 k hw a0)
    have s1279 : (v k 648 2114) ≠ 1 := (fun hw => l1279 k hw a0)
    have s3706 : (v k 216 705) = 0 := Classical.byContradiction (fun hw => l3706 k a1 s1277 hw)
    have s3707 : (v k 216 705) = 1 := Classical.byContradiction (fun hw => l3707 k a1 s1279 hw)
    exact l667 k s3706 s3707

private theorem l4619 (k : Nat) : ((v k 648 2114) ≠ 2) → ((v k 648 2115) = 3) → False := by
    intro a0 a1
    have s3708 : (v k 216 705) = 2 := Classical.byContradiction (fun hw => l3708 k a1 a0 hw)
    have s668 : (v k 216 705) ≠ 0 := (fun hw => l668 k hw s3708)
    have s670 : (v k 216 705) ≠ 1 := (fun hw => l670 k hw s3708)
    have s3706 : (v k 648 2114) = 0 := Classical.byContradiction (fun hw => l3706 k a1 hw s668)
    have s3707 : (v k 648 2114) = 1 := Classical.byContradiction (fun hw => l3707 k a1 hw s670)
    exact l1276 k s3706 s3707

private theorem l4620 (k : Nat) : ((v k 648 2115) = 3) → False := by
    intro a0
    have s4618 : (v k 648 2114) ≠ 2 := (fun hw => l4618 k hw a0)
    exact l4619 k s4618 a0

private theorem l4622 (k : Nat) : ((v k 648 2078) = 2) → ((v k 648 2079) = 3) → False := by
    intro a0 a1
    have s1137 : (v k 648 2078) ≠ 0 := (fun hw => l1137 k hw a0)
    have s1139 : (v k 648 2078) ≠ 1 := (fun hw => l1139 k hw a0)
    have s3458 : (v k 216 693) = 0 := Classical.byContradiction (fun hw => l3458 k a1 s1137 hw)
    have s3459 : (v k 216 693) = 1 := Classical.byContradiction (fun hw => l3459 k a1 s1139 hw)
    exact l583 k s3458 s3459

private theorem l4623 (k : Nat) : ((v k 648 2078) ≠ 2) → ((v k 648 2079) = 3) → False := by
    intro a0 a1
    have s3460 : (v k 216 693) = 2 := Classical.byContradiction (fun hw => l3460 k a1 a0 hw)
    have s584 : (v k 216 693) ≠ 0 := (fun hw => l584 k hw s3460)
    have s586 : (v k 216 693) ≠ 1 := (fun hw => l586 k hw s3460)
    have s3458 : (v k 648 2078) = 0 := Classical.byContradiction (fun hw => l3458 k a1 hw s584)
    have s3459 : (v k 648 2078) = 1 := Classical.byContradiction (fun hw => l3459 k a1 hw s586)
    exact l1136 k s3458 s3459

private theorem l4624 (k : Nat) : ((v k 648 2079) = 3) → False := by
    intro a0
    have s4622 : (v k 648 2078) ≠ 2 := (fun hw => l4622 k hw a0)
    exact l4623 k s4622 a0

private theorem l4629 (k : Nat) : ((v k 72 234) ≠ 0) → ((v k 72 235) ≠ 1) → ((v k 72 235) ≠ 0) → False := by
    intro a0 a1 a2
    have s2047 : (v k 72 235) ≠ 2 := (fun hw => l2047 k hw a0)
    have s2050 : (v k 72 235) ≠ 3 := (fun hw => l2050 k hw a0)
    exact l253 k a2 a1 s2047 s2050

private theorem l4630 (k : Nat) : ((v k 72 235) ≠ 1) → ((v k 72 235) ≠ 0) → False := by
    intro a0 a1
    have s4629 : (v k 72 234) = 0 := Classical.byContradiction (fun hw => l4629 k hw a0 a1)
    have s247 : (v k 72 234) ≠ 1 := (fun hw => l247 k s4629 hw)
    have s2048 : (v k 72 235) ≠ 2 := (fun hw => l2048 k hw s247)
    have s2051 : (v k 72 235) ≠ 3 := (fun hw => l2051 k hw s247)
    exact l253 k a1 a0 s2048 s2051

private theorem l4631 (k : Nat) : ((v k 216 705) = 0) → ((v k 108 351) ≠ 1) → ((v k 216 706) ≠ 1) → ((v k 216 706) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s667 : (v k 216 705) ≠ 1 := (fun hw => l667 k a0 hw)
    have s2688 : (v k 72 235) ≠ 0 := (fun hw => l2688 k a0 hw)
    have s4630 : (v k 72 235) = 1 := Classical.byContradiction (fun hw => l4630 k hw s2688)
    have s2045 : (v k 72 234) = 0 := Classical.byContradiction (fun hw => l2045 k s4630 hw)
    have s2026 : (v k 36 117) ≠ 0 := (fun hw => l2026 k s2045 hw)
    have s2210 : (v k 108 351) ≠ 2 := (fun hw => l2210 k hw s4590 s2026)
    have s2214 : (v k 108 351) ≠ 3 := (fun hw => l2214 k hw s4590 s2026)
    have s344 : (v k 108 351) = 0 := Classical.byContradiction (fun hw => l344 k hw a1 s2210 s2214)
    have s2217 : (v k 108 352) ≠ 0 := (fun hw => l2217 k hw s344)
    have s2233 : (v k 108 353) ≠ 1 := (fun hw => l2233 k hw s2217)
    have s2709 : (v k 216 706) ≠ 2 := (fun hw => l2709 k hw s667 s2233)
    have s2713 : (v k 216 706) ≠ 3 := (fun hw => l2713 k hw s667 s2233)
    exact l673 k a3 a2 s2709 s2713

private theorem l4632 (k : Nat) : ((v k 72 235) = 1) → ((v k 216 705) ≠ 0) → ((v k 216 704) ≠ 0) → False := by
    intro a0 a1 a2
    have s254 : (v k 72 235) ≠ 0 := (fun hw => l254 k hw a0)
    have s2690 : (v k 216 705) ≠ 1 := (fun hw => l2690 k hw a0)
    have s2694 : (v k 216 705) ≠ 2 := (fun hw => l2694 k hw a2 s254)
    have s2698 : (v k 216 705) ≠ 3 := (fun hw => l2698 k hw a2 s254)
    exact l666 k a1 s2690 s2694 s2698

private theorem l4633 (k : Nat) : ((v k 216 705) = 3) → ((v k 72 235) ≠ 1) → False := by
    intro a0 a1
    have s4630 : (v k 72 235) = 0 := Classical.byContradiction (fun hw => l4630 k a1 hw)
    have s255 : (v k 72 235) ≠ 2 := (fun hw => l255 k s4630 hw)
    have s2699 : (v k 216 704) = 1 := Classical.byContradiction (fun hw => l2699 k a0 hw a1)
    have s2700 : (v k 216 704) = 2 := Classical.byContradiction (fun hw => l2700 k a0 hw s255)
    exact l663 k s2699 s2700

private theorem l4636 (k : Nat) : ((v k 216 704) = 3) → ((v k 216 702) ≠ 0) → False := by
    intro a0 a1
    have s2667 : (v k 216 703) ≠ 2 := (fun hw => l2667 k hw a1)
    have s2665 : (v k 216 703) ≠ 1 := (fun hw => l2665 k hw a1)
    have s2685 : (v k 108 352) = 1 := Classical.byContradiction (fun hw => l2685 k a0 s2665 hw)
    have s2686 : (v k 108 352) = 2 := Classical.byContradiction (fun hw => l2686 k a0 s2667 hw)
    exact l355 k s2685 s2686

private theorem l4637 (k : Nat) : ((v k 144 470) = 2) → ((v k 72 235) ≠ 1) → ((v k 432 1412) ≠ 0) → ((v k 432 1412) ≠ 2) → ((v k 432 1413) ≠ 0) → ((v k 432 1413) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s2438 : (v k 144 471) ≠ 2 := (fun hw => l2438 k hw a0)
    have s2427 : (v k 144 469) = 1 := Classical.byContradiction (fun hw => l2427 k a0 hw a1)
    have s3320 : (v k 432 1413) ≠ 3 := (fun hw => l3320 k hw a3 s2438)
    have s2411 : (v k 144 468) = 0 := Classical.byContradiction (fun hw => l2411 k s2427 hw)
    have s1058 : (v k 432 1413) = 2 := Classical.byContradiction (fun hw => l1058 k a4 a5 hw s3320)
    have s2393 : (v k 48 156) ≠ 0 := (fun hw => l2393 k s2411 hw)
    have s3314 : (v k 144 471) = 0 := Classical.byContradiction (fun hw => l3314 k s1058 a2 hw)
    have s1895 : (v k 48 157) ≠ 1 := (fun hw => l1895 k hw s2393)
    have s1897 : (v k 48 157) ≠ 2 := (fun hw => l1897 k hw s2393)
    have s1900 : (v k 48 157) ≠ 3 := (fun hw => l1900 k hw s2393)
    have s2434 : (v k 48 157) ≠ 0 := (fun hw => l2434 k s3314 hw)
    exact l134 k s2434 s1895 s1897 s1900

private theorem l4638 (k : Nat) : ((v k 144 469) = 1) → ((v k 144 470) ≠ 2) → ((v k 144 470) ≠ 0) → ((v k 72 235) ≠ 2) → False := by
    intro a0 a1 a2 a3
    have s467 : (v k 144 469) ≠ 2 := (fun hw => l467 k a0 hw)
    have s2421 : (v k 144 470) ≠ 1 := (fun hw => l2421 k hw a0)
    have s2432 : (v k 144 470) ≠ 3 := (fun hw => l2432 k hw s467 a3)
    exact l470 k a2 s2421 a1 s2432

private theorem l4639 (k : Nat) : ((v k 144 468) = 0) → ((v k 144 469) ≠ 2) → ((v k 144 469) ≠ 1) → False := by
    intro a0 a1 a2
    have s457 : (v k 144 468) ≠ 1 := (fun hw => l457 k a0 hw)
    have s2409 : (v k 144 469) ≠ 0 := (fun hw => l2409 k hw a0)
    have s2417 : (v k 144 469) ≠ 3 := (fun hw => l2417 k hw s457)
    exact l463 k s2409 a2 a1 s2417

private theorem l4640 (k : Nat) : ((v k 432 1407) ≠ 0) → ((v k 432 1408) ≠ 0) → ((v k 432 1408) ≠ 2) → ((v k 216 704) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3245 : (v k 432 1408) ≠ 1 := (fun hw => l3245 k hw a0 a3)
    have s3252 : (v k 432 1408) ≠ 3 := (fun hw => l3252 k hw a0 a3)
    exact l1023 k a1 s3245 a2 s3252

private theorem l4641 (k : Nat) : ((v k 144 469) ≠ 2) → ((v k 144 469) ≠ 0) → ((v k 144 469) ≠ 1) → False := by
    intro a0 a1 a2
    have s4639 : (v k 144 468) ≠ 0 := (fun hw => l4639 k hw a0 a2)
    have s463 : (v k 144 469) = 3 := Classical.byContradiction (fun hw => l463 k a1 a2 a0 hw)
    exact l2416 k s463 s4639

private theorem l4642 (k : Nat) : ((v k 144 469) = 2) → False := by
    intro a0
    have s2413 : (v k 144 468) = 0 := Classical.byContradiction (fun hw => l2413 k a0 hw)
    have s2414 : (v k 144 468) = 1 := Classical.byContradiction (fun hw => l2414 k a0 hw)
    exact l457 k s2413 s2414

private theorem l4643 (k : Nat) : ((v k 144 469) = 1) → ((v k 432 1412) ≠ 0) → ((v k 432 1412) ≠ 2) → ((v k 432 1413) ≠ 0) → ((v k 432 1413) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4
    have s2411 : (v k 144 468) = 0 := Classical.byContradiction (fun hw => l2411 k a0 hw)
    have s2392 : (v k 72 234) ≠ 0 := (fun hw => l2392 k s2411 hw)
    have s2045 : (v k 72 235) ≠ 1 := (fun hw => l2045 k hw s2392)
    have s2047 : (v k 72 235) ≠ 2 := (fun hw => l2047 k hw s2392)
    have s4630 : (v k 72 235) = 0 := Classical.byContradiction (fun hw => l4630 k s2045 hw)
    have s4637 : (v k 144 470) ≠ 2 := (fun hw => l4637 k hw s2045 a1 a2 a3 a4)
    have s2420 : (v k 144 470) ≠ 0 := (fun hw => l2420 k hw s4630)
    exact l4638 k a0 s4637 s2420 s2047

private theorem l4644 (k : Nat) : ((v k 216 705) ≠ 0) → ((v k 432 1410) ≠ 1) → ((v k 432 1409) ≠ 0) → ((v k 144 470) ≠ 0) → ((v k 432 1410) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s3275 : (v k 432 1410) ≠ 2 := (fun hw => l3275 k hw a2 a0 a3)
    have s3280 : (v k 432 1410) ≠ 3 := (fun hw => l3280 k hw a2 a0 a3)
    exact l1037 k a4 a1 s3275 s3280

private theorem l4645 (k : Nat) : ((v k 216 705) = 0) → ((v k 216 706) ≠ 1) → ((v k 216 706) ≠ 0) → False := by
    intro a0 a1 a2
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s2688 : (v k 72 235) ≠ 0 := (fun hw => l2688 k a0 hw)
    have s4631 : (v k 108 351) = 1 := Classical.byContradiction (fun hw => l4631 k a0 hw a1 a2)
    have s4630 : (v k 72 235) = 1 := Classical.byContradiction (fun hw => l4630 k hw s2688)
    have s2207 : (v k 36 117) = 0 := Classical.byContradiction (fun hw => l2207 k s4631 s4590 hw)
    have s2045 : (v k 72 234) = 0 := Classical.byContradiction (fun hw => l2045 k s4630 hw)
    exact l2026 k s2045 s2207

private theorem l4647 (k : Nat) : ((v k 216 702) ≠ 0) → ((v k 216 703) ≠ 0) → False := by
    intro a0 a1
    have s2665 : (v k 216 703) ≠ 1 := (fun hw => l2665 k hw a0)
    have s2667 : (v k 216 703) ≠ 2 := (fun hw => l2667 k hw a0)
    have s2670 : (v k 216 703) ≠ 3 := (fun hw => l2670 k hw a0)
    exact l652 k a1 s2665 s2667 s2670

private theorem l4648 (k : Nat) : ((v k 36 117) ≠ 0) → ((v k 108 351) ≠ 1) → ((v k 108 351) ≠ 0) → False := by
    intro a0 a1 a2
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s2210 : (v k 108 351) ≠ 2 := (fun hw => l2210 k hw s4590 a0)
    have s2214 : (v k 108 351) ≠ 3 := (fun hw => l2214 k hw s4590 a0)
    exact l344 k a2 a1 s2210 s2214

private theorem l4649 (k : Nat) (h : Excluded k) : ((v k 48 157) ≠ 2) → ((v k 48 157) ≠ 3) → ((v k 48 157) ≠ 0) → ((v k 432 1422) ≠ 1) → ((v k 216 710) = 1) → ((v k 432 1422) ≠ 2) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s4557 : (v k 216 710) ≠ 0 := (fun hw => l4557 k h hw)
    have s3394 : (v k 432 1420) ≠ 1 := (fun hw => l3394 k hw a4)
    have s3410 : (v k 432 1421) ≠ 2 := (fun hw => l3410 k hw s3394)
    have s2751 : (v k 216 711) ≠ 1 := (fun hw => l2751 k hw a4)
    have s134 : (v k 48 157) = 1 := Classical.byContradiction (fun hw => l134 k a2 hw a0 a1)
    have s1895 : (v k 48 156) = 0 := Classical.byContradiction (fun hw => l1895 k s134 hw)
    have s1905 : (v k 48 158) ≠ 1 := (fun hw => l1905 k hw s134)
    have s1876 : (v k 24 78) ≠ 0 := (fun hw => l1876 k s1895 hw)
    have s1805 : (v k 24 79) ≠ 1 := (fun hw => l1805 k hw s1876)
    have s1807 : (v k 24 79) ≠ 2 := (fun hw => l1807 k hw s1876)
    have s1810 : (v k 24 79) ≠ 3 := (fun hw => l1810 k hw s1876)
    have s57 : (v k 24 79) = 0 := Classical.byContradiction (fun hw => l57 k hw s1805 s1807 s1810)
    have s1916 : (v k 48 158) ≠ 3 := (fun hw => l1916 k hw a0 s1807)
    have s1904 : (v k 48 158) ≠ 0 := (fun hw => l1904 k hw s57)
    have s2068 : (v k 72 237) ≠ 0 := (fun hw => l2068 k hw s57)
    have s141 : (v k 48 158) = 2 := Classical.byContradiction (fun hw => l141 k s1904 s1905 hw s1916)
    have s2756 : (v k 216 711) ≠ 2 := (fun hw => l2756 k hw s4557 s2068)
    have s2760 : (v k 216 711) ≠ 3 := (fun hw => l2760 k hw s4557 s2068)
    have s2480 : (v k 144 474) ≠ 2 := (fun hw => l2480 k hw s141)
    have s708 : (v k 216 711) = 0 := Classical.byContradiction (fun hw => l708 k hw s2751 s2756 s2760)
    have s3432 : (v k 432 1422) ≠ 3 := (fun hw => l3432 k hw s3410 s2756 s2480)
    have s3416 : (v k 432 1422) ≠ 0 := (fun hw => l3416 k hw s708)
    exact l1121 k s3416 a3 a5 s3432

private theorem l4650 (k : Nat) : ((v k 48 157) = 2) → False := by
    intro a0
    have s1897 : (v k 48 156) = 0 := Classical.byContradiction (fun hw => l1897 k a0 hw)
    have s1898 : (v k 48 156) = 1 := Classical.byContradiction (fun hw => l1898 k a0 hw)
    exact l128 k s1897 s1898

private theorem l4651 (k : Nat) : ((v k 48 157) = 3) → False := by
    intro a0
    have s1900 : (v k 48 156) = 0 := Classical.byContradiction (fun hw => l1900 k a0 hw)
    have s1902 : (v k 48 156) = 2 := Classical.byContradiction (fun hw => l1902 k a0 hw)
    exact l129 k s1900 s1902

private theorem l4653 (k : Nat) : ((v k 72 236) ≠ 0) → ((v k 144 472) ≠ 0) → ((v k 144 472) ≠ 1) → ((v k 144 471) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2454 : (v k 144 472) ≠ 2 := (fun hw => l2454 k hw a3 a0)
    have s2458 : (v k 144 472) ≠ 3 := (fun hw => l2458 k hw a3 a0)
    exact l484 k a1 a2 s2454 s2458

private theorem l4654 (k : Nat) : ((v k 432 1410) ≠ 0) → ((v k 432 1411) ≠ 0) → False := by
    intro a0 a1
    have s3285 : (v k 432 1411) ≠ 1 := (fun hw => l3285 k hw a0)
    have s3287 : (v k 432 1411) ≠ 2 := (fun hw => l3287 k hw a0)
    have s3290 : (v k 432 1411) ≠ 3 := (fun hw => l3290 k hw a0)
    exact l1044 k a1 s3285 s3287 s3290

private theorem l4655 (k : Nat) : ((v k 72 235) = 1) → ((v k 216 705) ≠ 0) → False := by
    intro a0 a1
    have s2045 : (v k 72 234) = 0 := Classical.byContradiction (fun hw => l2045 k a0 hw)
    have s4632 : (v k 216 704) = 0 := Classical.byContradiction (fun hw => l4632 k a0 a1 hw)
    have s2647 : (v k 216 702) ≠ 0 := (fun hw => l2647 k hw s2045)
    have s2673 : (v k 216 703) ≠ 0 := (fun hw => l2673 k s4632 hw)
    exact l4647 k s2647 s2673

private theorem l4657 (k : Nat) : ((v k 432 1395) ≠ 0) → ((v k 432 1400) ≠ 2) → ((v k 216 698) ≠ 0) → ((v k 216 700) = 0) → False := by
    intro a0 a1 a2 a3
    have s3214 : (v k 432 1400) ≠ 0 := (fun hw => l3214 k hw a3)
    have s2621 : (v k 216 699) ≠ 0 := (fun hw => l2621 k a3 hw)
    have s633 : (v k 216 700) ≠ 2 := (fun hw => l633 k a3 hw)
    have s3168 : (v k 432 1396) ≠ 2 := (fun hw => l3168 k hw a0 a2)
    have s3165 : (v k 432 1396) ≠ 1 := (fun hw => l3165 k hw a0 a2)
    have s3172 : (v k 432 1396) ≠ 3 := (fun hw => l3172 k hw a0 a2)
    have s3184 : (v k 432 1397) ≠ 3 := (fun hw => l3184 k hw s3168)
    have s974 : (v k 432 1396) = 0 := Classical.byContradiction (fun hw => l974 k hw s3165 s3168 s3172)
    have s3180 : (v k 432 1397) ≠ 2 := (fun hw => l3180 k hw s3165)
    have s3175 : (v k 432 1397) ≠ 0 := (fun hw => l3175 k hw s974)
    have s981 : (v k 432 1397) = 1 := Classical.byContradiction (fun hw => l981 k s3175 hw s3180 s3184)
    have s3188 : (v k 432 1398) ≠ 1 := (fun hw => l3188 k hw s981)
    have s3208 : (v k 432 1399) ≠ 2 := (fun hw => l3208 k hw s3188)
    have s3226 : (v k 432 1400) ≠ 3 := (fun hw => l3226 k hw s3208 s633)
    have s1002 : (v k 432 1400) = 1 := Classical.byContradiction (fun hw => l1002 k s3214 hw a1 s3226)
    have s3215 : (v k 432 1399) ≠ 1 := (fun hw => l3215 k s1002 hw)
    have s4573 : (v k 432 1399) = 0 := Classical.byContradiction (fun hw => l4573 k s3215 hw)
    have s3203 : (v k 432 1398) ≠ 0 := (fun hw => l3203 k s4573 hw)
    have s4582 : (v k 216 699) ≠ 1 := (fun hw => l4582 k s3175 hw s3203)
    have s4596 : (v k 144 466) = 0 := Classical.byContradiction (fun hw => l4596 k hw s3188 s3175 s2621 s3203)
    have s4599 : (v k 72 233) = 0 := Classical.byContradiction (fun hw => l4599 k hw s2621 s4582 a2)
    exact l2378 k s4596 s4599

private theorem l4658 (k : Nat) (h : Excluded k) : ((v k 432 1395) = 0) → ((v k 648 2094) = 0) → ((v k 108 349) ≠ 1) → False := by
    intro a0 a1 a2
    have s4609 : (v k 216 697) ≠ 2 := (fun hw => l4609 k hw)
    have s4587 : (v k 108 349) = 0 := Classical.byContradiction (fun hw => l4587 k a1 hw)
    have s332 : (v k 108 349) ≠ 2 := (fun hw => l332 k s4587 hw)
    have s2606 : (v k 216 698) ≠ 3 := (fun hw => l2606 k hw s4609 s332)
    have s3585 : (v k 216 698) ≠ 0 := (fun hw => l3585 k a1 hw)
    have s3583 : (v k 648 2093) ≠ 0 := (fun hw => l3583 k a1 hw)
    have s969 : (v k 432 1395) ≠ 2 := (fun hw => l969 k a0 hw)
    have s3147 : (v k 432 1394) ≠ 0 := (fun hw => l3147 k a0 hw)
    have s4610 : (v k 216 697) = 0 := Classical.byContradiction (fun hw => l4610 k h hw s3147)
    have s611 : (v k 216 697) ≠ 1 := (fun hw => l611 k s4610 hw)
    have s2601 : (v k 216 698) ≠ 2 := (fun hw => l2601 k hw s611 a2)
    have s3174 : (v k 432 1396) ≠ 3 := (fun hw => l3174 k hw s969 s2601)
    have s617 : (v k 216 698) = 1 := Classical.byContradiction (fun hw => l617 k s3585 hw s2601 s2606)
    have s4611 : (v k 432 1396) = 1 := Classical.byContradiction (fun hw => l4611 k h a0 hw s3174 s4587 s3583)
    exact l3164 k s4611 s617

private theorem l4659 (k : Nat) : ((v k 648 2099) ≠ 1) → ((v k 324 1050) ≠ 1) → ((v k 648 2100) ≠ 1) → ((v k 648 2100) ≠ 0) → ((v k 216 700) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4
    have s3674 : (v k 648 2100) ≠ 2 := (fun hw => l3674 k hw a0 a1 a4)
    have s3679 : (v k 648 2100) ≠ 3 := (fun hw => l3679 k hw a0 a1 a4)
    exact l1261 k a3 a2 s3674 s3679

private theorem l4660 (k : Nat) : ((v k 324 1048) ≠ 0) → ((v k 324 1049) ≠ 0) → False := by
    intro a0 a1
    have s2863 : (v k 324 1049) ≠ 1 := (fun hw => l2863 k hw a0)
    have s2865 : (v k 324 1049) ≠ 2 := (fun hw => l2865 k hw a0)
    have s2868 : (v k 324 1049) ≠ 3 := (fun hw => l2868 k hw a0)
    exact l792 k a1 s2863 s2865 s2868

private theorem l4661 (k : Nat) : ((v k 648 2098) = 0) → ((v k 216 699) ≠ 0) → False := by
    intro a0 a1
    have s3639 : (v k 648 2097) ≠ 0 := (fun hw => l3639 k a0 hw)
    have s3640 : (v k 324 1049) ≠ 0 := (fun hw => l3640 k a0 hw)
    have s4660 : (v k 324 1048) = 0 := Classical.byContradiction (fun hw => l4660 k hw s3640)
    have s3612 : (v k 648 2096) ≠ 0 := (fun hw => l3612 k hw s4660)
    have s3629 : (v k 648 2097) ≠ 1 := (fun hw => l3629 k hw s3612 a1)
    have s3632 : (v k 648 2097) ≠ 2 := (fun hw => l3632 k hw s3612 a1)
    have s3636 : (v k 648 2097) ≠ 3 := (fun hw => l3636 k hw s3612 a1)
    exact l1240 k s3639 s3629 s3632 s3636

private theorem l4665 (k : Nat) : ((v k 54 175) ≠ 1) → ((v k 108 350) ≠ 1) → ((v k 108 349) ≠ 1) → False := by
    intro a0 a1 a2
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s2197 : (v k 108 350) ≠ 2 := (fun hw => l2197 k hw a2 a0)
    have s2201 : (v k 108 350) ≠ 3 := (fun hw => l2201 k hw a2 a0)
    exact l337 k s4590 a1 s2197 s2201

private theorem l4666 (k : Nat) (h : Excluded k) : ((v k 648 2130) = 0) → ((v k 432 1420) ≠ 0) → ((v k 432 1420) ≠ 1) → False := by
    intro a0 a1 a2
    have s4422 : (v k 1296 4260) ≠ 0 := (fun hw => l4422 k hw a0)
    exact l4536 k h a0 s4422 a2 a1

private theorem l4667 (k : Nat) (h : Excluded k) : ((v k 324 1064) ≠ 0) → ((v k 648 2128) ≠ 0) → False := by
    intro a0 a1
    have s4559 : (v k 648 2127) ≠ 0 := (fun hw => l4559 k h hw)
    have s3849 : (v k 648 2128) ≠ 1 := (fun hw => l3849 k hw s4559 a0)
    have s3852 : (v k 648 2128) ≠ 2 := (fun hw => l3852 k hw s4559 a0)
    have s3856 : (v k 648 2128) ≠ 3 := (fun hw => l3856 k hw s4559 a0)
    exact l1366 k a1 s3849 s3852 s3856

private theorem l4668 (k : Nat) : ((v k 324 1062) ≠ 0) → ((v k 324 1063) ≠ 0) → False := by
    intro a0 a1
    have s2989 : (v k 324 1063) ≠ 1 := (fun hw => l2989 k hw a0)
    have s2991 : (v k 324 1063) ≠ 2 := (fun hw => l2991 k hw a0)
    have s2994 : (v k 324 1063) ≠ 3 := (fun hw => l2994 k hw a0)
    exact l862 k a1 s2989 s2991 s2994

private theorem l4669 (k : Nat) : ((v k 324 1060) ≠ 0) → ((v k 324 1061) ≠ 0) → False := by
    intro a0 a1
    have s2961 : (v k 324 1061) ≠ 1 := (fun hw => l2961 k hw a0)
    have s2963 : (v k 324 1061) ≠ 2 := (fun hw => l2963 k hw a0)
    have s2966 : (v k 324 1061) ≠ 3 := (fun hw => l2966 k hw a0)
    exact l848 k a1 s2961 s2963 s2966

private theorem l4670 (k : Nat) : ((v k 324 1062) = 0) → ((v k 162 531) ≠ 2) → ((v k 54 177) ≠ 0) → False := by
    intro a0 a1 a2
    have s2969 : (v k 324 1061) ≠ 0 := (fun hw => l2969 k a0 hw)
    have s2970 : (v k 162 531) ≠ 0 := (fun hw => l2970 k a0 hw)
    have s4669 : (v k 324 1060) = 0 := Classical.byContradiction (fun hw => l4669 k hw s2969)
    have s2946 : (v k 162 530) ≠ 0 := (fun hw => l2946 k s4669 hw)
    have s2513 : (v k 162 531) ≠ 1 := (fun hw => l2513 k hw s2946 a2)
    have s2520 : (v k 162 531) ≠ 3 := (fun hw => l2520 k hw s2946 a2)
    exact l554 k s2970 s2513 a1 s2520

private theorem l4671 (k : Nat) (h : Excluded k) : ((v k 144 473) ≠ 0) → ((v k 432 1419) ≠ 0) → False := by
    intro a0 a1
    have s4558 : (v k 432 1418) ≠ 0 := (fun hw => l4558 k h hw)
    have s3381 : (v k 432 1419) ≠ 1 := (fun hw => l3381 k hw s4558 a0)
    have s3384 : (v k 432 1419) ≠ 2 := (fun hw => l3384 k hw s4558 a0)
    have s3388 : (v k 432 1419) ≠ 3 := (fun hw => l3388 k hw s4558 a0)
    exact l1100 k a1 s3381 s3384 s3388

private theorem l4673 (k : Nat) : ((v k 144 471) ≠ 0) → ((v k 144 472) ≠ 0) → ((v k 72 236) ≠ 0) → False := by
    intro a0 a1 a2
    have s2451 : (v k 144 472) ≠ 1 := (fun hw => l2451 k hw a0 a2)
    exact l4653 k a2 a1 s2451 a0

private theorem l4674 (k : Nat) (h : Excluded k) : ((v k 648 2130) = 0) → ((v k 216 710) = 1) → ((v k 72 236) ≠ 0) → False := by
    intro a0 a1 a2
    have s4529 : (v k 1296 4265) ≠ 3 := (fun hw => l4529 k hw)
    have s4651 : (v k 48 157) ≠ 3 := (fun hw => l4651 k hw)
    have s4650 : (v k 48 157) ≠ 2 := (fun hw => l4650 k hw)
    have s4528 : (v k 1296 4266) ≠ 3 := (fun hw => l4528 k h hw)
    have s3874 : (v k 648 2130) ≠ 1 := (fun hw => l3874 k hw a1)
    have s3895 : (v k 648 2131) ≠ 3 := (fun hw => l3895 k hw s3874)
    have s3892 : (v k 648 2131) ≠ 2 := (fun hw => l3892 k hw s3874)
    have s3394 : (v k 432 1420) ≠ 1 := (fun hw => l3394 k hw a1)
    have s2751 : (v k 216 711) ≠ 1 := (fun hw => l2751 k hw a1)
    have s3887 : (v k 648 2131) ≠ 0 := (fun hw => l3887 k hw a0)
    have s4422 : (v k 1296 4260) ≠ 0 := (fun hw => l4422 k hw a0)
    have s4666 : (v k 432 1420) = 0 := Classical.byContradiction (fun hw => l4666 k h a0 hw s3394)
    have s1387 : (v k 648 2131) = 1 := Classical.byContradiction (fun hw => l1387 k s3887 hw s3892 s3895)
    have s4441 : (v k 1296 4261) ≠ 1 := (fun hw => l4441 k hw s4422)
    have s4443 : (v k 1296 4261) ≠ 2 := (fun hw => l4443 k hw s4422)
    have s4446 : (v k 1296 4261) ≠ 3 := (fun hw => l4446 k hw s4422)
    have s3391 : (v k 432 1419) ≠ 0 := (fun hw => l3391 k s4666 hw)
    have s3405 : (v k 432 1421) ≠ 0 := (fun hw => l3405 k hw s4666)
    have s3899 : (v k 648 2132) ≠ 1 := (fun hw => l3899 k hw s1387)
    have s1723 : (v k 1296 4261) = 0 := Classical.byContradiction (fun hw => l1723 k hw s4441 s4443 s4446)
    have s4532 : (v k 432 1421) = 1 := Classical.byContradiction (fun hw => l4532 k hw s3405)
    have s3919 : (v k 648 2133) ≠ 2 := (fun hw => l3919 k hw s3899 s2751)
    have s3923 : (v k 648 2133) ≠ 3 := (fun hw => l3923 k hw s3899 s2751)
    have s4449 : (v k 1296 4262) ≠ 0 := (fun hw => l4449 k hw s1723)
    have s3418 : (v k 432 1422) ≠ 1 := (fun hw => l3418 k hw s4532)
    have s4466 : (v k 1296 4263) ≠ 1 := (fun hw => l4466 k hw s4532)
    have s4470 : (v k 1296 4263) ≠ 2 := (fun hw => l4470 k hw s4449 s3405)
    have s4474 : (v k 1296 4263) ≠ 3 := (fun hw => l4474 k hw s4449 s3405)
    have s1737 : (v k 1296 4263) = 0 := Classical.byContradiction (fun hw => l1737 k hw s4466 s4470 s4474)
    have s4477 : (v k 1296 4264) ≠ 0 := (fun hw => l4477 k hw s1737)
    have s4493 : (v k 1296 4265) ≠ 1 := (fun hw => l4493 k hw s4477)
    have s4495 : (v k 1296 4265) ≠ 2 := (fun hw => l4495 k hw s4477)
    have s1751 : (v k 1296 4265) = 0 := Classical.byContradiction (fun hw => l1751 k hw s4493 s4495 s4529)
    have s4501 : (v k 1296 4266) ≠ 0 := (fun hw => l4501 k hw s1751)
    have s4671 : (v k 144 473) = 0 := Classical.byContradiction (fun hw => l4671 k h hw s3391)
    have s2461 : (v k 144 472) ≠ 0 := (fun hw => l2461 k s4671 hw)
    have s2471 : (v k 144 474) ≠ 0 := (fun hw => l2471 k hw s4671)
    have s4673 : (v k 144 471) = 0 := Classical.byContradiction (fun hw => l4673 k hw s2461 a2)
    have s2434 : (v k 48 157) ≠ 0 := (fun hw => l2434 k s4673 hw)
    have s4649 : (v k 432 1422) = 2 := Classical.byContradiction (fun hw => l4649 k h s4650 s4651 s2434 s3418 a1 hw)
    have s3425 : (v k 216 711) = 0 := Classical.byContradiction (fun hw => l3425 k s4649 s3405 hw s2471)
    have s4510 : (v k 1296 4266) ≠ 2 := (fun hw => l4510 k hw s4649)
    have s3912 : (v k 648 2133) ≠ 0 := (fun hw => l3912 k hw s3425)
    have s1758 : (v k 1296 4266) = 1 := Classical.byContradiction (fun hw => l1758 k s4501 hw s4510 s4528)
    have s1401 : (v k 648 2133) = 1 := Classical.byContradiction (fun hw => l1401 k s3912 hw s3919 s3923)
    exact l4505 k s1758 s1401

private theorem l4675 (k : Nat) : ((v k 324 1062) = 0) → ((v k 54 177) ≠ 0) → False := by
    intro a0 a1
    have s2969 : (v k 324 1061) ≠ 0 := (fun hw => l2969 k a0 hw)
    have s4670 : (v k 162 531) = 2 := Classical.byContradiction (fun hw => l4670 k a0 hw a1)
    have s4669 : (v k 324 1060) = 0 := Classical.byContradiction (fun hw => l4669 k hw s2969)
    have s2516 : (v k 162 530) = 0 := Classical.byContradiction (fun hw => l2516 k s4670 hw a1)
    exact l2946 k s4669 s2516

private theorem l4676 (k : Nat) (h : Excluded k) : ((v k 108 354) ≠ 0) → ((v k 72 236) ≠ 0) → ((v k 648 2129) ≠ 0) → False := by
    intro a0 a1 a2
    have s4552 : (v k 216 709) ≠ 1 := (fun hw => l4552 k h hw)
    have s4551 : (v k 216 710) ≠ 3 := (fun hw => l4551 k hw)
    have s4557 : (v k 216 710) ≠ 0 := (fun hw => l4557 k h hw)
    have s2261 : (v k 108 355) ≠ 1 := (fun hw => l2261 k hw a0)
    have s2263 : (v k 108 355) ≠ 2 := (fun hw => l2263 k hw a0)
    have s2266 : (v k 108 355) ≠ 3 := (fun hw => l2266 k hw a0)
    have s2743 : (v k 216 710) ≠ 2 := (fun hw => l2743 k hw s4552 s2261)
    have s372 : (v k 108 355) = 0 := Classical.byContradiction (fun hw => l372 k hw s2261 s2263 s2266)
    have s701 : (v k 216 710) = 1 := Classical.byContradiction (fun hw => l701 k s4557 hw s2743 s4551)
    have s3012 : (v k 324 1065) ≠ 0 := (fun hw => l3012 k hw s372)
    have s3874 : (v k 648 2130) ≠ 1 := (fun hw => l3874 k hw s701)
    have s4674 : (v k 648 2130) ≠ 0 := (fun hw => l4674 k h hw s701 a1)
    have s3879 : (v k 648 2130) ≠ 2 := (fun hw => l3879 k hw a2 s3012 s4557)
    have s3884 : (v k 648 2130) ≠ 3 := (fun hw => l3884 k hw a2 s3012 s4557)
    exact l1380 k s4674 s3874 s3879 s3884

private theorem l4678 (k : Nat) : ((v k 108 352) ≠ 0) → ((v k 108 353) ≠ 0) → False := by
    intro a0 a1
    have s2233 : (v k 108 353) ≠ 1 := (fun hw => l2233 k hw a0)
    have s2235 : (v k 108 353) ≠ 2 := (fun hw => l2235 k hw a0)
    have s2238 : (v k 108 353) ≠ 3 := (fun hw => l2238 k hw a0)
    exact l358 k a1 s2233 s2235 s2238

private theorem l4679 (k : Nat) (h : Excluded k) : ((v k 72 234) ≠ 0) → ((v k 648 2129) ≠ 0) → ((v k 216 702) ≠ 1) → ((v k 216 701) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4620 : (v k 648 2115) ≠ 3 := (fun hw => l4620 k hw)
    have s4616 : (v k 648 2117) ≠ 2 := (fun hw => l4616 k hw)
    have s4617 : (v k 648 2117) ≠ 3 := (fun hw => l4617 k hw)
    have s4565 : (v k 1296 4235) ≠ 3 := (fun hw => l4565 k hw)
    have s4524 : (v k 1296 4236) ≠ 3 := (fun hw => l4524 k h hw)
    have s4642 : (v k 144 469) ≠ 2 := (fun hw => l4642 k hw)
    have s4525 : (v k 1296 4242) ≠ 3 := (fun hw => l4525 k h hw)
    have s4562 : (v k 1296 4241) ≠ 3 := (fun hw => l4562 k hw)
    have s2671 : (v k 216 703) ≠ 3 := (fun hw => l2671 k hw a2)
    have s2668 : (v k 216 703) ≠ 2 := (fun hw => l2668 k hw a2)
    have s2045 : (v k 72 235) ≠ 1 := (fun hw => l2045 k hw a0)
    have s4630 : (v k 72 235) = 0 := Classical.byContradiction (fun hw => l4630 k s2045 hw)
    have s4633 : (v k 216 705) ≠ 3 := (fun hw => l4633 k hw s2045)
    have s2053 : (v k 72 236) ≠ 0 := (fun hw => l2053 k hw s4630)
    have s2420 : (v k 144 470) ≠ 0 := (fun hw => l2420 k hw s4630)
    have s2688 : (v k 216 705) ≠ 0 := (fun hw => l2688 k hw s4630)
    have s4676 : (v k 108 354) = 0 := Classical.byContradiction (fun hw => l4676 k h hw s2053 a1)
    have s2241 : (v k 108 353) ≠ 0 := (fun hw => l2241 k s4676 hw)
    have s2708 : (v k 216 706) ≠ 2 := (fun hw => l2708 k hw s2688 s2241)
    have s2712 : (v k 216 706) ≠ 3 := (fun hw => l2712 k hw s2688 s2241)
    have s2705 : (v k 216 706) ≠ 1 := (fun hw => l2705 k hw s2688 s2241)
    have s2724 : (v k 216 707) ≠ 3 := (fun hw => l2724 k hw s2708)
    have s673 : (v k 216 706) = 0 := Classical.byContradiction (fun hw => l673 k hw s2705 s2708 s2712)
    have s2720 : (v k 216 707) ≠ 2 := (fun hw => l2720 k hw s2705)
    have s2715 : (v k 216 707) ≠ 0 := (fun hw => l2715 k hw s673)
    have s3294 : (v k 432 1412) ≠ 0 := (fun hw => l3294 k hw s673)
    have s3735 : (v k 648 2118) ≠ 0 := (fun hw => l3735 k hw s673)
    have s680 : (v k 216 707) = 1 := Classical.byContradiction (fun hw => l680 k s2715 hw s2720 s2724)
    have s3758 : (v k 648 2119) ≠ 3 := (fun hw => l3758 k hw s3735)
    have s4568 : (v k 648 2119) = 0 := Classical.byContradiction (fun hw => l4568 k s3735 s3758 hw)
    have s3324 : (v k 432 1414) ≠ 1 := (fun hw => l3324 k hw s680)
    have s3778 : (v k 648 2121) ≠ 1 := (fun hw => l3778 k hw s680)
    have s3761 : (v k 648 2120) ≠ 0 := (fun hw => l3761 k hw s4568)
    have s3782 : (v k 648 2121) ≠ 2 := (fun hw => l3782 k hw s3761 s2715)
    have s3786 : (v k 648 2121) ≠ 3 := (fun hw => l3786 k hw s3761 s2715)
    have s1324 : (v k 648 2121) = 0 := Classical.byContradiction (fun hw => l1324 k hw s3778 s3782 s3786)
    have s4310 : (v k 1296 4242) ≠ 0 := (fun hw => l4310 k hw s1324)
    have s4678 : (v k 108 352) = 0 := Classical.byContradiction (fun hw => l4678 k hw s2241)
    have s352 : (v k 108 352) ≠ 1 := (fun hw => l352 k s4678 hw)
    have s353 : (v k 108 352) ≠ 2 := (fun hw => l353 k s4678 hw)
    have s2217 : (v k 108 351) ≠ 0 := (fun hw => l2217 k s4678 hw)
    have s2674 : (v k 216 704) ≠ 0 := (fun hw => l2674 k hw s4678)
    have s2891 : (v k 324 1056) ≠ 0 := (fun hw => l2891 k hw s4678)
    have s2236 : (v k 108 353) ≠ 2 := (fun hw => l2236 k hw s352)
    have s2239 : (v k 108 353) ≠ 3 := (fun hw => l2239 k hw s352)
    have s2686 : (v k 216 704) ≠ 3 := (fun hw => l2686 k hw s2668 s353)
    have s2655 : (v k 216 702) ≠ 2 := (fun hw => l2655 k hw a3 s2217 a0)
    have s2660 : (v k 216 702) ≠ 3 := (fun hw => l2660 k hw a3 s2217 a0)
    have s2909 : (v k 324 1057) ≠ 1 := (fun hw => l2909 k hw s2891)
    have s2911 : (v k 324 1057) ≠ 2 := (fun hw => l2911 k hw s2891)
    have s2914 : (v k 324 1057) ≠ 3 := (fun hw => l2914 k hw s2891)
    have s358 : (v k 108 353) = 1 := Classical.byContradiction (fun hw => l358 k s2241 hw s2236 s2239)
    have s645 : (v k 216 702) = 0 := Classical.byContradiction (fun hw => l645 k hw a2 s2655 s2660)
    have s820 : (v k 324 1057) = 0 := Classical.byContradiction (fun hw => l820 k hw s2909 s2911 s2914)
    have s2934 : (v k 324 1059) ≠ 1 := (fun hw => l2934 k hw s358)
    have s2663 : (v k 216 703) ≠ 0 := (fun hw => l2663 k hw s645)
    have s2917 : (v k 324 1058) ≠ 0 := (fun hw => l2917 k hw s820)
    have s3682 : (v k 648 2114) ≠ 0 := (fun hw => l3682 k hw s820)
    have s652 : (v k 216 703) = 1 := Classical.byContradiction (fun hw => l652 k s2663 hw s2668 s2671)
    have s2938 : (v k 324 1059) ≠ 2 := (fun hw => l2938 k hw s2917 s2241)
    have s3699 : (v k 648 2115) ≠ 1 := (fun hw => l3699 k hw s3682 s2688)
    have s3702 : (v k 648 2115) ≠ 2 := (fun hw => l3702 k hw s3682 s2688)
    have s2675 : (v k 216 704) ≠ 1 := (fun hw => l2675 k hw s652)
    have s3750 : (v k 648 2118) ≠ 3 := (fun hw => l3750 k hw s4616 s2938 s2708)
    have s1282 : (v k 648 2115) = 0 := Classical.byContradiction (fun hw => l1282 k hw s3699 s3702 s4620)
    have s2695 : (v k 216 705) ≠ 2 := (fun hw => l2695 k hw s2675 s2045)
    have s659 : (v k 216 704) = 2 := Classical.byContradiction (fun hw => l659 k s2674 s2675 hw s2686)
    have s3709 : (v k 648 2116) ≠ 0 := (fun hw => l3709 k hw s1282)
    have s666 : (v k 216 705) = 1 := Classical.byContradiction (fun hw => l666 k s2688 hw s2695 s4633)
    have s3247 : (v k 432 1408) ≠ 2 := (fun hw => l3247 k hw s659)
    have s3725 : (v k 648 2117) ≠ 1 := (fun hw => l3725 k hw s3709)
    have s3269 : (v k 432 1410) ≠ 1 := (fun hw => l3269 k hw s666)
    have s3744 : (v k 648 2118) ≠ 2 := (fun hw => l3744 k hw s3725 s2934 s2705)
    have s1296 : (v k 648 2117) = 0 := Classical.byContradiction (fun hw => l1296 k hw s3725 s4616 s4617)
    have s3288 : (v k 432 1411) ≠ 2 := (fun hw => l3288 k hw s3269)
    have s3291 : (v k 432 1411) ≠ 3 := (fun hw => l3291 k hw s3269)
    have s1303 : (v k 648 2118) = 1 := Classical.byContradiction (fun hw => l1303 k s3735 hw s3744 s3750)
    have s4230 : (v k 1296 4234) ≠ 0 := (fun hw => l4230 k hw s1296)
    have s3306 : (v k 432 1412) ≠ 3 := (fun hw => l3306 k hw s3288 s2708)
    have s4257 : (v k 1296 4236) ≠ 1 := (fun hw => l4257 k hw s1303)
    have s4245 : (v k 1296 4235) ≠ 1 := (fun hw => l4245 k hw s4230)
    have s4247 : (v k 1296 4235) ≠ 2 := (fun hw => l4247 k hw s4230)
    have s1604 : (v k 1296 4235) = 0 := Classical.byContradiction (fun hw => l1604 k hw s4245 s4247 s4565)
    have s4253 : (v k 1296 4236) ≠ 0 := (fun hw => l4253 k hw s1604)
    have s1611 : (v k 1296 4236) = 2 := Classical.byContradiction (fun hw => l1611 k s4253 s4257 hw s4524)
    have s4262 : (v k 432 1412) ≠ 2 := (fun hw => l4262 k s1611 hw)
    have s1051 : (v k 432 1412) = 1 := Classical.byContradiction (fun hw => l1051 k s3294 hw s4262 s3306)
    have s3295 : (v k 432 1411) ≠ 1 := (fun hw => l3295 k s1051 hw)
    have s3309 : (v k 432 1413) ≠ 1 := (fun hw => l3309 k hw s1051)
    have s1044 : (v k 432 1411) = 0 := Classical.byContradiction (fun hw => l1044 k hw s3295 s3288 s3291)
    have s3283 : (v k 432 1410) ≠ 0 := (fun hw => l3283 k s1044 hw)
    have s4644 : (v k 432 1409) = 0 := Classical.byContradiction (fun hw => l4644 k s2688 s3269 hw s2420 s3283)
    have s3255 : (v k 432 1408) ≠ 0 := (fun hw => l3255 k s4644 hw)
    have s4640 : (v k 432 1407) = 0 := Classical.byContradiction (fun hw => l4640 k hw s3255 s3247 s2674)
    have s3228 : (v k 144 469) ≠ 0 := (fun hw => l3228 k s4640 hw)
    have s4641 : (v k 144 469) = 1 := Classical.byContradiction (fun hw => l4641 k s4642 s3228 hw)
    have s4643 : (v k 432 1413) = 0 := Classical.byContradiction (fun hw => l4643 k s4641 s3294 s4262 hw s3309)
    have s1060 : (v k 432 1413) ≠ 2 := (fun hw => l1060 k s4643 hw)
    have s3321 : (v k 432 1414) ≠ 0 := (fun hw => l3321 k hw s4643)
    have s4272 : (v k 1296 4239) ≠ 0 := (fun hw => l4272 k hw s4643)
    have s3334 : (v k 432 1414) ≠ 3 := (fun hw => l3334 k hw s1060 s2720)
    have s1065 : (v k 432 1414) = 2 := Classical.byContradiction (fun hw => l1065 k s3321 s3324 hw s3334)
    have s4289 : (v k 1296 4240) ≠ 1 := (fun hw => l4289 k hw s4272 s3761)
    have s4292 : (v k 1296 4240) ≠ 2 := (fun hw => l4292 k hw s4272 s3761)
    have s4296 : (v k 1296 4240) ≠ 3 := (fun hw => l4296 k hw s4272 s3761)
    have s4318 : (v k 1296 4242) ≠ 2 := (fun hw => l4318 k hw s1065)
    have s4304 : (v k 1296 4241) ≠ 2 := (fun hw => l4304 k hw s4289)
    have s1632 : (v k 1296 4240) = 0 := Classical.byContradiction (fun hw => l1632 k hw s4289 s4292 s4296)
    have s1646 : (v k 1296 4242) = 1 := Classical.byContradiction (fun hw => l1646 k s4310 hw s4318 s4525)
    have s4299 : (v k 1296 4241) ≠ 0 := (fun hw => l4299 k hw s1632)
    have s4312 : (v k 1296 4241) ≠ 1 := (fun hw => l4312 k s1646 hw)
    exact l1639 k s4299 s4312 s4304 s4562

private theorem l4680 (k : Nat) : ((v k 72 233) ≠ 0) → ((v k 216 699) ≠ 0) → ((v k 216 698) ≠ 0) → False := by
    intro a0 a1 a2
    have s4599 : (v k 216 699) = 1 := Classical.byContradiction (fun hw => l4599 k a0 a1 hw a2)
    exact l2611 k s4599 a2 a0

private theorem l4681 (k : Nat) (h : Excluded k) : ((v k 216 700) = 0) → ((v k 648 2094) = 0) → False := by
    intro a0 a1
    have s4570 : (v k 1296 4199) ≠ 3 := (fun hw => l4570 k hw)
    have s4523 : (v k 1296 4200) ≠ 3 := (fun hw => l4523 k h hw)
    have s4587 : (v k 108 349) = 0 := Classical.byContradiction (fun hw => l4587 k a1 hw)
    have s331 : (v k 108 349) ≠ 1 := (fun hw => l331 k s4587 hw)
    have s4658 : (v k 432 1395) ≠ 0 := (fun hw => l4658 k h hw a1 s331)
    have s3585 : (v k 216 698) ≠ 0 := (fun hw => l3585 k a1 hw)
    have s632 : (v k 216 700) ≠ 1 := (fun hw => l632 k a0 hw)
    have s2621 : (v k 216 699) ≠ 0 := (fun hw => l2621 k a0 hw)
    have s2635 : (v k 216 701) ≠ 0 := (fun hw => l2635 k hw a0)
    have s3665 : (v k 648 2100) ≠ 0 := (fun hw => l3665 k hw a0)
    have s4657 : (v k 432 1400) = 2 := Classical.byContradiction (fun hw => l4657 k s4658 hw s3585 a0)
    have s2640 : (v k 216 701) ≠ 2 := (fun hw => l2640 k hw s632)
    have s2643 : (v k 216 701) ≠ 3 := (fun hw => l2643 k hw s632)
    have s3221 : (v k 432 1399) = 1 := Classical.byContradiction (fun hw => l3221 k s4657 hw s632)
    have s4206 : (v k 1296 4200) ≠ 2 := (fun hw => l4206 k hw s4657)
    have s638 : (v k 216 701) = 1 := Classical.byContradiction (fun hw => l638 k s2635 hw s2640 s2643)
    have s996 : (v k 432 1399) ≠ 0 := (fun hw => l996 k hw s3221)
    have s3205 : (v k 432 1398) = 0 := Classical.byContradiction (fun hw => l3205 k s3221 hw)
    have s4162 : (v k 1296 4197) ≠ 1 := (fun hw => l4162 k hw s3221)
    have s2648 : (v k 216 702) ≠ 1 := (fun hw => l2648 k hw s638)
    have s4119 : (v k 1296 4194) ≠ 0 := (fun hw => l4119 k hw s3205)
    have s4137 : (v k 1296 4195) ≠ 1 := (fun hw => l4137 k hw s4119)
    have s4139 : (v k 1296 4195) ≠ 2 := (fun hw => l4139 k hw s4119)
    have s4142 : (v k 1296 4195) ≠ 3 := (fun hw => l4142 k hw s4119)
    have s1541 : (v k 1296 4195) = 0 := Classical.byContradiction (fun hw => l1541 k hw s4137 s4139 s4142)
    have s4145 : (v k 1296 4196) ≠ 0 := (fun hw => l4145 k hw s1541)
    have s4166 : (v k 1296 4197) ≠ 2 := (fun hw => l4166 k hw s4145 s996)
    have s4170 : (v k 1296 4197) ≠ 3 := (fun hw => l4170 k hw s4145 s996)
    have s1555 : (v k 1296 4197) = 0 := Classical.byContradiction (fun hw => l1555 k hw s4162 s4166 s4170)
    have s4173 : (v k 1296 4198) ≠ 0 := (fun hw => l4173 k hw s1555)
    have s4189 : (v k 1296 4199) ≠ 1 := (fun hw => l4189 k hw s4173)
    have s4191 : (v k 1296 4199) ≠ 2 := (fun hw => l4191 k hw s4173)
    have s1569 : (v k 1296 4199) = 0 := Classical.byContradiction (fun hw => l1569 k hw s4189 s4191 s4570)
    have s4197 : (v k 1296 4200) ≠ 0 := (fun hw => l4197 k hw s1569)
    have s1576 : (v k 1296 4200) = 1 := Classical.byContradiction (fun hw => l1576 k s4197 hw s4206 s4523)
    have s4201 : (v k 648 2100) ≠ 1 := (fun hw => l4201 k s1576 hw)
    have s4661 : (v k 648 2098) ≠ 0 := (fun hw => l4661 k hw s2621)
    have s3655 : (v k 648 2099) ≠ 1 := (fun hw => l3655 k hw s4661)
    have s4659 : (v k 324 1050) = 1 := Classical.byContradiction (fun hw => l4659 k s3655 hw s4201 s3665 s632)
    have s2876 : (v k 108 350) ≠ 1 := (fun hw => l2876 k s4659 hw)
    have s4665 : (v k 54 175) = 1 := Classical.byContradiction (fun hw => l4665 k hw s2876 s331)
    have s1937 : (v k 54 174) = 0 := Classical.byContradiction (fun hw => l1937 k s4665 hw)
    have s1919 : (v k 18 58) ≠ 0 := (fun hw => l1919 k s1937 hw)
    have s1767 : (v k 18 59) ≠ 1 := (fun hw => l1767 k hw s1919)
    have s1769 : (v k 18 59) ≠ 2 := (fun hw => l1769 k hw s1919)
    have s1772 : (v k 18 59) ≠ 3 := (fun hw => l1772 k hw s1919)
    have s29 : (v k 18 59) = 0 := Classical.byContradiction (fun hw => l29 k hw s1767 s1769 s1772)
    have s1946 : (v k 54 177) ≠ 0 := (fun hw => l1946 k hw s29)
    have s4675 : (v k 324 1062) ≠ 0 := (fun hw => l4675 k hw s1946)
    have s4668 : (v k 324 1063) = 0 := Classical.byContradiction (fun hw => l4668 k s4675 hw)
    have s2997 : (v k 324 1064) ≠ 0 := (fun hw => l2997 k hw s4668)
    have s4667 : (v k 648 2128) = 0 := Classical.byContradiction (fun hw => l4667 k h s2997 hw)
    have s3859 : (v k 648 2129) ≠ 0 := (fun hw => l3859 k hw s4667)
    have s4679 : (v k 72 234) = 0 := Classical.byContradiction (fun hw => l4679 k h hw s3859 s2648 s2635)
    have s2025 : (v k 72 233) ≠ 0 := (fun hw => l2025 k s4679 hw)
    exact l4680 k s2025 s2621 s3585

private theorem l4683 (k : Nat) : ((v k 324 1058) ≠ 0) → ((v k 648 2116) ≠ 0) → ((v k 648 2116) ≠ 1) → ((v k 648 2115) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3716 : (v k 648 2116) ≠ 2 := (fun hw => l3716 k hw a3 a0)
    have s3720 : (v k 648 2116) ≠ 3 := (fun hw => l3720 k hw a3 a0)
    exact l1289 k a1 a2 s3716 s3720

private theorem l4684 (k : Nat) : ((v k 324 1058) = 0) → ((v k 324 1056) ≠ 1) → False := by
    intro a0 a1
    have s2915 : (v k 324 1057) ≠ 3 := (fun hw => l2915 k hw a1)
    have s2912 : (v k 324 1057) ≠ 2 := (fun hw => l2912 k hw a1)
    have s2917 : (v k 324 1057) ≠ 0 := (fun hw => l2917 k a0 hw)
    have s2918 : (v k 162 529) ≠ 0 := (fun hw => l2918 k a0 hw)
    have s820 : (v k 324 1057) = 1 := Classical.byContradiction (fun hw => l820 k s2917 hw s2912 s2915)
    have s2909 : (v k 324 1056) = 0 := Classical.byContradiction (fun hw => l2909 k s820 hw)
    have s2890 : (v k 162 528) ≠ 0 := (fun hw => l2890 k s2909 hw)
    have s2501 : (v k 162 529) ≠ 1 := (fun hw => l2501 k hw s2890)
    have s2503 : (v k 162 529) ≠ 2 := (fun hw => l2503 k hw s2890)
    have s2506 : (v k 162 529) ≠ 3 := (fun hw => l2506 k hw s2890)
    exact l540 k s2918 s2501 s2503 s2506

private theorem l4685 (k : Nat) (h : Excluded k) : ((v k 648 2117) ≠ 0) → ((v k 72 234) = 0) → False := by
    intro a0 a1
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4524 : (v k 1296 4236) ≠ 3 := (fun hw => l4524 k h hw)
    have s4565 : (v k 1296 4235) ≠ 3 := (fun hw => l4565 k hw)
    have s2043 : (v k 72 235) ≠ 0 := (fun hw => l2043 k hw a1)
    have s4630 : (v k 72 235) = 1 := Classical.byContradiction (fun hw => l4630 k hw s2043)
    have s4655 : (v k 216 705) = 0 := Classical.byContradiction (fun hw => l4655 k s4630 hw)
    have s2701 : (v k 216 706) ≠ 0 := (fun hw => l2701 k hw s4655)
    have s4645 : (v k 216 706) = 1 := Classical.byContradiction (fun hw => l4645 k s4655 hw s2701)
    have s677 : (v k 216 706) ≠ 2 := (fun hw => l677 k s4645 hw)
    have s3266 : (v k 432 1410) ≠ 0 := (fun hw => l3266 k hw s4655)
    have s3287 : (v k 432 1411) ≠ 2 := (fun hw => l3287 k hw s3266)
    have s3306 : (v k 432 1412) ≠ 3 := (fun hw => l3306 k hw s3287 s677)
    have s4654 : (v k 432 1411) = 0 := Classical.byContradiction (fun hw => l4654 k s3266 hw)
    have s3293 : (v k 432 1412) ≠ 0 := (fun hw => l3293 k hw s4654)
    have s3296 : (v k 432 1412) ≠ 1 := (fun hw => l3296 k hw s4645)
    have s1051 : (v k 432 1412) = 2 := Classical.byContradiction (fun hw => l1051 k s3293 s3296 hw s3306)
    have s4262 : (v k 1296 4236) ≠ 2 := (fun hw => l4262 k hw s1051)
    have s4216 : (v k 1296 4233) ≠ 0 := (fun hw => l4216 k hw s4654)
    have s2026 : (v k 36 117) ≠ 0 := (fun hw => l2026 k a1 hw)
    have s2207 : (v k 108 351) ≠ 1 := (fun hw => l2207 k hw s4590 s2026)
    have s4648 : (v k 108 351) = 0 := Classical.byContradiction (fun hw => l4648 k s2026 s2207 hw)
    have s2217 : (v k 108 352) ≠ 0 := (fun hw => l2217 k hw s4648)
    have s4678 : (v k 108 353) = 0 := Classical.byContradiction (fun hw => l4678 k s2217 hw)
    have s2932 : (v k 324 1059) ≠ 0 := (fun hw => l2932 k hw s4678)
    have s3738 : (v k 648 2118) ≠ 1 := (fun hw => l3738 k hw s4645)
    have s3743 : (v k 648 2118) ≠ 2 := (fun hw => l3743 k hw a0 s2932 s2701)
    have s3748 : (v k 648 2118) ≠ 3 := (fun hw => l3748 k hw a0 s2932 s2701)
    have s4236 : (v k 1296 4234) ≠ 2 := (fun hw => l4236 k hw s4216 a0)
    have s4233 : (v k 1296 4234) ≠ 1 := (fun hw => l4233 k hw s4216 a0)
    have s4240 : (v k 1296 4234) ≠ 3 := (fun hw => l4240 k hw s4216 a0)
    have s1303 : (v k 648 2118) = 0 := Classical.byContradiction (fun hw => l1303 k hw s3738 s3743 s3748)
    have s4248 : (v k 1296 4235) ≠ 2 := (fun hw => l4248 k hw s4233)
    have s1597 : (v k 1296 4234) = 0 := Classical.byContradiction (fun hw => l1597 k hw s4233 s4236 s4240)
    have s4254 : (v k 1296 4236) ≠ 0 := (fun hw => l4254 k hw s1303)
    have s4243 : (v k 1296 4235) ≠ 0 := (fun hw => l4243 k hw s1597)
    have s1611 : (v k 1296 4236) = 1 := Classical.byContradiction (fun hw => l1611 k s4254 hw s4262 s4524)
    have s1604 : (v k 1296 4235) = 1 := Classical.byContradiction (fun hw => l1604 k s4243 hw s4248 s4565)
    exact l4256 k s1611 s1604

private theorem l4686 (k : Nat) (h : Excluded k) : ((v k 324 1058) ≠ 0) → ((v k 72 234) = 0) → False := by
    intro a0 a1
    have s4685 : (v k 648 2117) = 0 := Classical.byContradiction (fun hw => l4685 k h hw a1)
    have s3723 : (v k 648 2116) ≠ 0 := (fun hw => l3723 k s4685 hw)
    have s2043 : (v k 72 235) ≠ 0 := (fun hw => l2043 k hw a1)
    have s4630 : (v k 72 235) = 1 := Classical.byContradiction (fun hw => l4630 k hw s2043)
    have s4655 : (v k 216 705) = 0 := Classical.byContradiction (fun hw => l4655 k s4630 hw)
    have s3696 : (v k 648 2115) ≠ 0 := (fun hw => l3696 k hw s4655)
    have s3713 : (v k 648 2116) ≠ 1 := (fun hw => l3713 k hw s3696 a0)
    exact l4683 k a0 s3723 s3713 s3696

private theorem l4687 (k : Nat) : ((v k 324 1058) = 0) → False := by
    intro a0
    have s2917 : (v k 324 1057) ≠ 0 := (fun hw => l2917 k a0 hw)
    have s4684 : (v k 324 1056) = 1 := Classical.byContradiction (fun hw => l4684 k a0 hw)
    have s814 : (v k 324 1056) ≠ 0 := (fun hw => l814 k hw s4684)
    have s2908 : (v k 324 1057) ≠ 1 := (fun hw => l2908 k hw s4684)
    have s2911 : (v k 324 1057) ≠ 2 := (fun hw => l2911 k hw s814)
    have s2914 : (v k 324 1057) ≠ 3 := (fun hw => l2914 k hw s814)
    exact l820 k s2917 s2908 s2911 s2914

private theorem l4688 (k : Nat) (h : Excluded k) : ((v k 72 234) = 0) → False := by
    intro a0
    have s4687 : (v k 324 1058) ≠ 0 := (fun hw => l4687 k hw)
    exact l4686 k h s4687 a0

private theorem l4689 (k : Nat) (h : Excluded k) : ((v k 72 235) = 1) → False := by
    intro a0
    have s4688 : (v k 72 234) ≠ 0 := (fun hw => l4688 k h hw)
    exact l2045 k a0 s4688

private theorem l4690 (k : Nat) (h : Excluded k) : ((v k 72 235) = 2) → False := by
    intro a0
    have s4688 : (v k 72 234) ≠ 0 := (fun hw => l4688 k h hw)
    exact l2047 k a0 s4688

private theorem l4692 (k : Nat) (h : Excluded k) : ((v k 72 235) ≠ 0) → False := by
    intro a0
    have s4689 : (v k 72 235) ≠ 1 := (fun hw => l4689 k h hw)
    exact l4630 k s4689 a0

private theorem l4693 (k : Nat) (h : Excluded k) : ((v k 216 705) = 3) → False := by
    intro a0
    have s4689 : (v k 72 235) ≠ 1 := (fun hw => l4689 k h hw)
    exact l4633 k a0 s4689

private theorem l4694 (k : Nat) (h : Excluded k) : ((v k 144 470) = 3) → False := by
    intro a0
    have s4690 : (v k 72 235) ≠ 2 := (fun hw => l4690 k h hw)
    have s4642 : (v k 144 469) ≠ 2 := (fun hw => l4642 k hw)
    exact l2432 k a0 s4642 s4690

private theorem l4695 (k : Nat) (h : Excluded k) : ((v k 72 236) = 0) → False := by
    intro a0
    have s4692 : (v k 72 235) = 0 := Classical.byContradiction (fun hw => l4692 k h hw)
    exact l2053 k a0 s4692

private theorem l4696 (k : Nat) (h : Excluded k) : ((v k 144 470) = 0) → False := by
    intro a0
    have s4692 : (v k 72 235) = 0 := Classical.byContradiction (fun hw => l4692 k h hw)
    exact l2420 k a0 s4692

private theorem l4697 (k : Nat) (h : Excluded k) : ((v k 216 705) = 0) → False := by
    intro a0
    have s4692 : (v k 72 235) = 0 := Classical.byContradiction (fun hw => l4692 k h hw)
    exact l2688 k a0 s4692

private theorem l4700 (k : Nat) (h : Excluded k) : ((v k 432 1413) = 0) → ((v k 108 353) ≠ 0) → False := by
    intro a0 a1
    have s4697 : (v k 216 705) ≠ 0 := (fun hw => l4697 k h hw)
    have s4525 : (v k 1296 4242) ≠ 3 := (fun hw => l4525 k h hw)
    have s4562 : (v k 1296 4241) ≠ 3 := (fun hw => l4562 k hw)
    have s2708 : (v k 216 706) ≠ 2 := (fun hw => l2708 k hw s4697 a1)
    have s2724 : (v k 216 707) ≠ 3 := (fun hw => l2724 k hw s2708)
    have s2705 : (v k 216 706) ≠ 1 := (fun hw => l2705 k hw s4697 a1)
    have s2720 : (v k 216 707) ≠ 2 := (fun hw => l2720 k hw s2705)
    have s2712 : (v k 216 706) ≠ 3 := (fun hw => l2712 k hw s4697 a1)
    have s673 : (v k 216 706) = 0 := Classical.byContradiction (fun hw => l673 k hw s2705 s2708 s2712)
    have s2715 : (v k 216 707) ≠ 0 := (fun hw => l2715 k hw s673)
    have s680 : (v k 216 707) = 1 := Classical.byContradiction (fun hw => l680 k s2715 hw s2720 s2724)
    have s3778 : (v k 648 2121) ≠ 1 := (fun hw => l3778 k hw s680)
    have s3735 : (v k 648 2118) ≠ 0 := (fun hw => l3735 k hw s673)
    have s3758 : (v k 648 2119) ≠ 3 := (fun hw => l3758 k hw s3735)
    have s4568 : (v k 648 2119) = 0 := Classical.byContradiction (fun hw => l4568 k s3735 s3758 hw)
    have s3761 : (v k 648 2120) ≠ 0 := (fun hw => l3761 k hw s4568)
    have s3782 : (v k 648 2121) ≠ 2 := (fun hw => l3782 k hw s3761 s2715)
    have s3786 : (v k 648 2121) ≠ 3 := (fun hw => l3786 k hw s3761 s2715)
    have s1324 : (v k 648 2121) = 0 := Classical.byContradiction (fun hw => l1324 k hw s3778 s3782 s3786)
    have s4310 : (v k 1296 4242) ≠ 0 := (fun hw => l4310 k hw s1324)
    have s3324 : (v k 432 1414) ≠ 1 := (fun hw => l3324 k hw s680)
    have s1060 : (v k 432 1413) ≠ 2 := (fun hw => l1060 k a0 hw)
    have s3321 : (v k 432 1414) ≠ 0 := (fun hw => l3321 k hw a0)
    have s4272 : (v k 1296 4239) ≠ 0 := (fun hw => l4272 k hw a0)
    have s3334 : (v k 432 1414) ≠ 3 := (fun hw => l3334 k hw s1060 s2720)
    have s1065 : (v k 432 1414) = 2 := Classical.byContradiction (fun hw => l1065 k s3321 s3324 hw s3334)
    have s4289 : (v k 1296 4240) ≠ 1 := (fun hw => l4289 k hw s4272 s3761)
    have s4292 : (v k 1296 4240) ≠ 2 := (fun hw => l4292 k hw s4272 s3761)
    have s4296 : (v k 1296 4240) ≠ 3 := (fun hw => l4296 k hw s4272 s3761)
    have s4318 : (v k 1296 4242) ≠ 2 := (fun hw => l4318 k hw s1065)
    have s4304 : (v k 1296 4241) ≠ 2 := (fun hw => l4304 k hw s4289)
    have s1632 : (v k 1296 4240) = 0 := Classical.byContradiction (fun hw => l1632 k hw s4289 s4292 s4296)
    have s1646 : (v k 1296 4242) = 1 := Classical.byContradiction (fun hw => l1646 k s4310 hw s4318 s4525)
    have s4299 : (v k 1296 4241) ≠ 0 := (fun hw => l4299 k hw s1632)
    have s4312 : (v k 1296 4241) ≠ 1 := (fun hw => l4312 k s1646 hw)
    exact l1639 k s4299 s4312 s4304 s4562

private theorem l4702 (k : Nat) (h : Excluded k) : ((v k 432 1412) = 3) → ((v k 108 353) ≠ 0) → False := by
    intro a0 a1
    have s4697 : (v k 216 705) ≠ 0 := (fun hw => l4697 k h hw)
    have s2705 : (v k 216 706) ≠ 1 := (fun hw => l2705 k hw s4697 a1)
    have s2708 : (v k 216 706) ≠ 2 := (fun hw => l2708 k hw s4697 a1)
    have s3305 : (v k 432 1411) = 1 := Classical.byContradiction (fun hw => l3305 k a0 hw s2705)
    have s3306 : (v k 432 1411) = 2 := Classical.byContradiction (fun hw => l3306 k a0 hw s2708)
    exact l1048 k s3305 s3306

private theorem l4703 (k : Nat) (h : Excluded k) : ((v k 108 353) ≠ 0) → ((v k 216 702) ≠ 0) → False := by
    intro a0 a1
    have s4687 : (v k 324 1058) ≠ 0 := (fun hw => l4687 k hw)
    have s4693 : (v k 216 705) ≠ 3 := (fun hw => l4693 k h hw)
    have s4620 : (v k 648 2115) ≠ 3 := (fun hw => l4620 k hw)
    have s4616 : (v k 648 2117) ≠ 2 := (fun hw => l4616 k hw)
    have s4617 : (v k 648 2117) ≠ 3 := (fun hw => l4617 k hw)
    have s4565 : (v k 1296 4235) ≠ 3 := (fun hw => l4565 k hw)
    have s4524 : (v k 1296 4236) ≠ 3 := (fun hw => l4524 k h hw)
    have s4689 : (v k 72 235) ≠ 1 := (fun hw => l4689 k h hw)
    have s4642 : (v k 144 469) ≠ 2 := (fun hw => l4642 k hw)
    have s4694 : (v k 144 470) ≠ 3 := (fun hw => l4694 k h hw)
    have s4696 : (v k 144 470) ≠ 0 := (fun hw => l4696 k h hw)
    have s4697 : (v k 216 705) ≠ 0 := (fun hw => l4697 k h hw)
    have s4647 : (v k 216 703) = 0 := Classical.byContradiction (fun hw => l4647 k a1 hw)
    have s2673 : (v k 216 704) ≠ 0 := (fun hw => l2673 k hw s4647)
    have s4636 : (v k 216 704) ≠ 3 := (fun hw => l4636 k hw a1)
    have s2665 : (v k 216 703) ≠ 1 := (fun hw => l2665 k hw a1)
    have s2708 : (v k 216 706) ≠ 2 := (fun hw => l2708 k hw s4697 a0)
    have s2712 : (v k 216 706) ≠ 3 := (fun hw => l2712 k hw s4697 a0)
    have s2705 : (v k 216 706) ≠ 1 := (fun hw => l2705 k hw s4697 a0)
    have s4678 : (v k 108 352) = 0 := Classical.byContradiction (fun hw => l4678 k hw a0)
    have s2935 : (v k 324 1059) ≠ 1 := (fun hw => l2935 k hw s4687 a0)
    have s2938 : (v k 324 1059) ≠ 2 := (fun hw => l2938 k hw s4687 a0)
    have s673 : (v k 216 706) = 0 := Classical.byContradiction (fun hw => l673 k hw s2705 s2708 s2712)
    have s352 : (v k 108 352) ≠ 1 := (fun hw => l352 k s4678 hw)
    have s2891 : (v k 324 1056) ≠ 0 := (fun hw => l2891 k hw s4678)
    have s3750 : (v k 648 2118) ≠ 3 := (fun hw => l3750 k hw s4616 s2938 s2708)
    have s3294 : (v k 432 1412) ≠ 0 := (fun hw => l3294 k hw s673)
    have s3735 : (v k 648 2118) ≠ 0 := (fun hw => l3735 k hw s673)
    have s2681 : (v k 216 704) ≠ 2 := (fun hw => l2681 k hw s2665 s352)
    have s2909 : (v k 324 1057) ≠ 1 := (fun hw => l2909 k hw s2891)
    have s2911 : (v k 324 1057) ≠ 2 := (fun hw => l2911 k hw s2891)
    have s2914 : (v k 324 1057) ≠ 3 := (fun hw => l2914 k hw s2891)
    have s659 : (v k 216 704) = 1 := Classical.byContradiction (fun hw => l659 k s2673 hw s2681 s4636)
    have s820 : (v k 324 1057) = 0 := Classical.byContradiction (fun hw => l820 k hw s2909 s2911 s2914)
    have s2689 : (v k 216 705) ≠ 1 := (fun hw => l2689 k hw s659)
    have s3682 : (v k 648 2114) ≠ 0 := (fun hw => l3682 k hw s820)
    have s666 : (v k 216 705) = 2 := Classical.byContradiction (fun hw => l666 k s4697 s2689 hw s4693)
    have s3699 : (v k 648 2115) ≠ 1 := (fun hw => l3699 k hw s3682 s4697)
    have s3702 : (v k 648 2115) ≠ 2 := (fun hw => l3702 k hw s3682 s4697)
    have s3273 : (v k 432 1410) ≠ 2 := (fun hw => l3273 k hw s666)
    have s1282 : (v k 648 2115) = 0 := Classical.byContradiction (fun hw => l1282 k hw s3699 s3702 s4620)
    have s3292 : (v k 432 1411) ≠ 3 := (fun hw => l3292 k hw s3273)
    have s3709 : (v k 648 2116) ≠ 0 := (fun hw => l3709 k hw s1282)
    have s3725 : (v k 648 2117) ≠ 1 := (fun hw => l3725 k hw s3709)
    have s1296 : (v k 648 2117) = 0 := Classical.byContradiction (fun hw => l1296 k hw s3725 s4616 s4617)
    have s3744 : (v k 648 2118) ≠ 2 := (fun hw => l3744 k hw s3725 s2935 s2705)
    have s4230 : (v k 1296 4234) ≠ 0 := (fun hw => l4230 k hw s1296)
    have s1303 : (v k 648 2118) = 1 := Classical.byContradiction (fun hw => l1303 k s3735 hw s3744 s3750)
    have s4245 : (v k 1296 4235) ≠ 1 := (fun hw => l4245 k hw s4230)
    have s4247 : (v k 1296 4235) ≠ 2 := (fun hw => l4247 k hw s4230)
    have s4257 : (v k 1296 4236) ≠ 1 := (fun hw => l4257 k hw s1303)
    have s1604 : (v k 1296 4235) = 0 := Classical.byContradiction (fun hw => l1604 k hw s4245 s4247 s4565)
    have s4253 : (v k 1296 4236) ≠ 0 := (fun hw => l4253 k hw s1604)
    have s1611 : (v k 1296 4236) = 2 := Classical.byContradiction (fun hw => l1611 k s4253 s4257 hw s4524)
    have s4262 : (v k 432 1412) ≠ 2 := (fun hw => l4262 k s1611 hw)
    have s4700 : (v k 432 1413) ≠ 0 := (fun hw => l4700 k h hw a0)
    have s4702 : (v k 432 1412) ≠ 3 := (fun hw => l4702 k h hw a0)
    have s1051 : (v k 432 1412) = 1 := Classical.byContradiction (fun hw => l1051 k s3294 hw s4262 s4702)
    have s3295 : (v k 432 1411) ≠ 1 := (fun hw => l3295 k s1051 hw)
    have s3309 : (v k 432 1413) ≠ 1 := (fun hw => l3309 k hw s1051)
    have s4643 : (v k 144 469) ≠ 1 := (fun hw => l4643 k hw s3294 s4262 s4700 s3309)
    have s4637 : (v k 144 470) ≠ 2 := (fun hw => l4637 k hw s4689 s3294 s4262 s4700 s3309)
    have s4641 : (v k 144 469) = 0 := Classical.byContradiction (fun hw => l4641 k s4642 hw s4643)
    have s470 : (v k 144 470) = 1 := Classical.byContradiction (fun hw => l470 k s4696 hw s4637 s4694)
    have s3228 : (v k 432 1407) ≠ 0 := (fun hw => l3228 k hw s4641)
    have s3270 : (v k 432 1410) ≠ 1 := (fun hw => l3270 k hw s470)
    have s3248 : (v k 432 1408) ≠ 2 := (fun hw => l3248 k hw s3228 s2673)
    have s4640 : (v k 432 1408) = 0 := Classical.byContradiction (fun hw => l4640 k s3228 hw s3248 s2673)
    have s3288 : (v k 432 1411) ≠ 2 := (fun hw => l3288 k hw s3270)
    have s3255 : (v k 432 1409) ≠ 0 := (fun hw => l3255 k hw s4640)
    have s1044 : (v k 432 1411) = 0 := Classical.byContradiction (fun hw => l1044 k hw s3295 s3288 s3292)
    have s4644 : (v k 432 1410) = 0 := Classical.byContradiction (fun hw => l4644 k s4697 s3270 s3255 s4696 hw)
    exact l3283 k s1044 s4644

private theorem l4705 (k : Nat) (h : Excluded k) : ((v k 24 78) ≠ 0) → ((v k 72 234) ≠ 1) → ((v k 36 117) ≠ 0) → ((v k 72 233) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4688 : (v k 72 234) ≠ 0 := (fun hw => l4688 k h hw)
    have s2035 : (v k 72 234) ≠ 2 := (fun hw => l2035 k hw a3 a2 a0)
    have s2040 : (v k 72 234) ≠ 3 := (fun hw => l2040 k hw a3 a2 a0)
    exact l246 k s4688 a1 s2035 s2040

private theorem l4706 (k : Nat) : ((v k 36 116) ≠ 0) → ((v k 36 117) ≠ 1) → ((v k 12 39) ≠ 0) → ((v k 36 117) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1844 : (v k 36 117) ≠ 2 := (fun hw => l1844 k hw a0 a2)
    have s1848 : (v k 36 117) ≠ 3 := (fun hw => l1848 k hw a0 a2)
    exact l92 k a3 a1 s1844 s1848

private theorem l4707 (k : Nat) : ((v k 18 58) ≠ 0) → ((v k 18 59) ≠ 0) → False := by
    intro a0 a1
    have s1767 : (v k 18 59) ≠ 1 := (fun hw => l1767 k hw a0)
    have s1769 : (v k 18 59) ≠ 2 := (fun hw => l1769 k hw a0)
    have s1772 : (v k 18 59) ≠ 3 := (fun hw => l1772 k hw a0)
    exact l29 k a1 s1767 s1769 s1772

private theorem l4708 (k : Nat) : ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → ((v k 36 117) ≠ 0) → False := by
    intro a0 a1 a2
    have s4706 : (v k 36 117) = 1 := Classical.byContradiction (fun hw => l4706 k a0 hw a1 a2)
    exact l1841 k s4706 a0 a1

private theorem l4709 (k : Nat) (h : Excluded k) : ((v k 24 78) ≠ 0) → ((v k 36 117) ≠ 0) → ((v k 72 233) ≠ 0) → False := by
    intro a0 a1 a2
    have s2031 : (v k 72 234) ≠ 1 := (fun hw => l2031 k hw a2 a1 a0)
    exact l4705 k h a0 s2031 a1 a2

private theorem l4710 (k : Nat) (h : Excluded k) : ((v k 36 117) ≠ 0) → ((v k 72 233) ≠ 0) → ((v k 36 116) ≠ 0) → False := by
    intro a0 a1 a2
    have s4708 : (v k 12 39) = 0 := Classical.byContradiction (fun hw => l4708 k a2 hw a0)
    have s1786 : (v k 24 78) ≠ 0 := (fun hw => l1786 k hw s4708)
    exact l4709 k h s1786 a0 a1

private theorem l4711 (k : Nat) (h : Excluded k) : ((v k 108 351) ≠ 0) → ((v k 108 353) = 0) → False := by
    intro a0 a1
    have s4695 : (v k 72 236) ≠ 0 := (fun hw => l4695 k h hw)
    have s2241 : (v k 108 354) ≠ 0 := (fun hw => l2241 k hw a1)
    have s4676 : (v k 648 2129) = 0 := Classical.byContradiction (fun hw => l4676 k h s2241 s4695 hw)
    have s3859 : (v k 648 2128) ≠ 0 := (fun hw => l3859 k s4676 hw)
    have s4667 : (v k 324 1064) = 0 := Classical.byContradiction (fun hw => l4667 k h hw s3859)
    have s2997 : (v k 324 1063) ≠ 0 := (fun hw => l2997 k s4667 hw)
    have s4668 : (v k 324 1062) = 0 := Classical.byContradiction (fun hw => l4668 k hw s2997)
    have s4675 : (v k 54 177) = 0 := Classical.byContradiction (fun hw => l4675 k s4668 hw)
    have s1945 : (v k 54 176) ≠ 0 := (fun hw => l1945 k s4675 hw)
    have s2231 : (v k 108 352) ≠ 0 := (fun hw => l2231 k a1 hw)
    have s2221 : (v k 108 352) ≠ 1 := (fun hw => l2221 k hw a0 s1945)
    have s2224 : (v k 108 352) ≠ 2 := (fun hw => l2224 k hw a0 s1945)
    have s2228 : (v k 108 352) ≠ 3 := (fun hw => l2228 k hw a0 s1945)
    exact l351 k s2231 s2221 s2224 s2228

private theorem l4712 (k : Nat) (h : Excluded k) : ((v k 648 2094) = 0) → False := by
    intro a0
    have s4695 : (v k 72 236) ≠ 0 := (fun hw => l4695 k h hw)
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4587 : (v k 108 349) = 0 := Classical.byContradiction (fun hw => l4587 k a0 hw)
    have s331 : (v k 108 349) ≠ 1 := (fun hw => l331 k s4587 hw)
    have s4681 : (v k 216 700) ≠ 0 := (fun hw => l4681 k h hw a0)
    have s2637 : (v k 216 701) ≠ 1 := (fun hw => l2637 k hw s4681)
    have s2639 : (v k 216 701) ≠ 2 := (fun hw => l2639 k hw s4681)
    have s2642 : (v k 216 701) ≠ 3 := (fun hw => l2642 k hw s4681)
    have s638 : (v k 216 701) = 0 := Classical.byContradiction (fun hw => l638 k hw s2637 s2639 s2642)
    have s2645 : (v k 216 702) ≠ 0 := (fun hw => l2645 k hw s638)
    have s4703 : (v k 108 353) = 0 := Classical.byContradiction (fun hw => l4703 k h hw s2645)
    have s2241 : (v k 108 354) ≠ 0 := (fun hw => l2241 k hw s4703)
    have s4676 : (v k 648 2129) = 0 := Classical.byContradiction (fun hw => l4676 k h s2241 s4695 hw)
    have s3859 : (v k 648 2128) ≠ 0 := (fun hw => l3859 k s4676 hw)
    have s4667 : (v k 324 1064) = 0 := Classical.byContradiction (fun hw => l4667 k h hw s3859)
    have s2997 : (v k 324 1063) ≠ 0 := (fun hw => l2997 k s4667 hw)
    have s4668 : (v k 324 1062) = 0 := Classical.byContradiction (fun hw => l4668 k hw s2997)
    have s4675 : (v k 54 177) = 0 := Classical.byContradiction (fun hw => l4675 k s4668 hw)
    have s1946 : (v k 18 59) ≠ 0 := (fun hw => l1946 k s4675 hw)
    have s4707 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l4707 k hw s1946)
    have s1824 : (v k 36 116) ≠ 0 := (fun hw => l1824 k hw s4707)
    have s1919 : (v k 54 174) ≠ 0 := (fun hw => l1919 k hw s4707)
    have s1937 : (v k 54 175) ≠ 1 := (fun hw => l1937 k hw s1919)
    have s4665 : (v k 108 350) = 1 := Classical.byContradiction (fun hw => l4665 k s1937 hw s331)
    have s4711 : (v k 108 351) = 0 := Classical.byContradiction (fun hw => l4711 k h hw s4703)
    have s2624 : (v k 216 700) ≠ 1 := (fun hw => l2624 k hw s4665)
    have s2204 : (v k 36 117) ≠ 0 := (fun hw => l2204 k s4711 hw)
    have s4710 : (v k 72 233) = 0 := Classical.byContradiction (fun hw => l4710 k h s2204 hw s1824)
    have s2608 : (v k 216 699) ≠ 0 := (fun hw => l2608 k hw s4710)
    have s2628 : (v k 216 700) ≠ 2 := (fun hw => l2628 k hw s2608 s4590)
    have s2632 : (v k 216 700) ≠ 3 := (fun hw => l2632 k hw s2608 s4590)
    exact l631 k s4681 s2624 s2628 s2632

private theorem l4716 (k : Nat) (h : Excluded k) : ((v k 648 2095) ≠ 0) → False := by
    intro a0
    have s4712 : (v k 648 2094) ≠ 0 := (fun hw => l4712 k h hw)
    exact l4583 k s4712 a0

private theorem l4717 (k : Nat) (h : Excluded k) : ((v k 648 2096) = 0) → False := by
    intro a0
    have s4716 : (v k 648 2095) = 0 := Classical.byContradiction (fun hw => l4716 k h hw)
    exact l3611 k a0 s4716

private theorem l4720 (k : Nat) (h : Excluded k) : ((v k 108 350) = 1) → ((v k 108 348) ≠ 1) → ((v k 216 699) ≠ 0) → False := by
    intro a0 a1 a2
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4570 : (v k 1296 4199) ≠ 3 := (fun hw => l4570 k hw)
    have s4609 : (v k 216 697) ≠ 2 := (fun hw => l4609 k hw)
    have s4523 : (v k 1296 4200) ≠ 3 := (fun hw => l4523 k h hw)
    have s4603 : (v k 324 1046) ≠ 0 := (fun hw => l4603 k hw)
    have s2184 : (v k 108 349) ≠ 2 := (fun hw => l2184 k hw a1)
    have s2606 : (v k 216 698) ≠ 3 := (fun hw => l2606 k hw s4609 s2184)
    have s2187 : (v k 108 349) ≠ 3 := (fun hw => l2187 k hw a1)
    have s4661 : (v k 648 2098) ≠ 0 := (fun hw => l4661 k hw a2)
    have s3660 : (v k 648 2099) ≠ 3 := (fun hw => l3660 k hw s4661)
    have s3657 : (v k 648 2099) ≠ 2 := (fun hw => l3657 k hw s4661)
    have s3655 : (v k 648 2099) ≠ 1 := (fun hw => l3655 k hw s4661)
    have s1254 : (v k 648 2099) = 0 := Classical.byContradiction (fun hw => l1254 k hw s3655 s3657 s3660)
    have s4174 : (v k 1296 4198) ≠ 0 := (fun hw => l4174 k hw s1254)
    have s4191 : (v k 1296 4199) ≠ 2 := (fun hw => l4191 k hw s4174)
    have s4189 : (v k 1296 4199) ≠ 1 := (fun hw => l4189 k hw s4174)
    have s1569 : (v k 1296 4199) = 0 := Classical.byContradiction (fun hw => l1569 k hw s4189 s4191 s4570)
    have s4197 : (v k 1296 4200) ≠ 0 := (fun hw => l4197 k hw s1569)
    have s2628 : (v k 216 700) ≠ 2 := (fun hw => l2628 k hw a2 s4590)
    have s2625 : (v k 216 700) ≠ 1 := (fun hw => l2625 k hw a2 s4590)
    have s2632 : (v k 216 700) ≠ 3 := (fun hw => l2632 k hw a2 s4590)
    have s631 : (v k 216 700) = 0 := Classical.byContradiction (fun hw => l631 k hw s2625 s2628 s2632)
    have s3665 : (v k 648 2100) ≠ 0 := (fun hw => l3665 k hw s631)
    have s2191 : (v k 108 349) ≠ 1 := (fun hw => l2191 k a0 hw)
    have s2876 : (v k 324 1050) ≠ 1 := (fun hw => l2876 k hw a0)
    have s330 : (v k 108 349) = 0 := Classical.byContradiction (fun hw => l330 k hw s2191 s2184 s2187)
    have s4659 : (v k 648 2100) = 1 := Classical.byContradiction (fun hw => l4659 k s3655 s2876 hw s3665 s2625)
    have s2594 : (v k 216 698) ≠ 0 := (fun hw => l2594 k hw s330)
    have s4201 : (v k 1296 4200) ≠ 1 := (fun hw => l4201 k hw s4659)
    have s1576 : (v k 1296 4200) = 2 := Classical.byContradiction (fun hw => l1576 k s4197 s4201 hw s4523)
    have s4206 : (v k 432 1400) ≠ 2 := (fun hw => l4206 k s1576 hw)
    have s4657 : (v k 432 1395) = 0 := Classical.byContradiction (fun hw => l4657 k hw s4206 s2594 s631)
    have s969 : (v k 432 1395) ≠ 2 := (fun hw => l969 k s4657 hw)
    have s3147 : (v k 432 1394) ≠ 0 := (fun hw => l3147 k s4657 hw)
    have s4610 : (v k 216 697) = 0 := Classical.byContradiction (fun hw => l4610 k h hw s3147)
    have s611 : (v k 216 697) ≠ 1 := (fun hw => l611 k s4610 hw)
    have s3546 : (v k 648 2091) ≠ 0 := (fun hw => l3546 k hw s4610)
    have s2601 : (v k 216 698) ≠ 2 := (fun hw => l2601 k hw s611 s2191)
    have s4592 : (v k 648 2092) = 0 := Classical.byContradiction (fun hw => l4592 k s4603 hw s3546)
    have s3174 : (v k 432 1396) ≠ 3 := (fun hw => l3174 k hw s969 s2601)
    have s617 : (v k 216 698) = 1 := Classical.byContradiction (fun hw => l617 k s2594 hw s2601 s2606)
    have s3573 : (v k 648 2093) ≠ 0 := (fun hw => l3573 k hw s4592)
    have s4611 : (v k 432 1396) = 1 := Classical.byContradiction (fun hw => l4611 k h s4657 hw s3174 s330 s3573)
    exact l3164 k s4611 s617

private theorem l4722 (k : Nat) (h : Excluded k) : ((v k 72 231) ≠ 0) → ((v k 72 232) ≠ 1) → ((v k 36 117) ≠ 0) → False := by
    intro a0 a1 a2
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4695 : (v k 72 236) ≠ 0 := (fun hw => l4695 k h hw)
    have s2207 : (v k 108 351) ≠ 1 := (fun hw => l2207 k hw s4590 a2)
    have s4648 : (v k 108 351) = 0 := Classical.byContradiction (fun hw => l4648 k a2 s2207 hw)
    have s2217 : (v k 108 352) ≠ 0 := (fun hw => l2217 k hw s4648)
    have s4678 : (v k 108 353) = 0 := Classical.byContradiction (fun hw => l4678 k s2217 hw)
    have s2241 : (v k 108 354) ≠ 0 := (fun hw => l2241 k hw s4678)
    have s4676 : (v k 648 2129) = 0 := Classical.byContradiction (fun hw => l4676 k h s2241 s4695 hw)
    have s3859 : (v k 648 2128) ≠ 0 := (fun hw => l3859 k s4676 hw)
    have s4667 : (v k 324 1064) = 0 := Classical.byContradiction (fun hw => l4667 k h hw s3859)
    have s2997 : (v k 324 1063) ≠ 0 := (fun hw => l2997 k s4667 hw)
    have s4668 : (v k 324 1062) = 0 := Classical.byContradiction (fun hw => l4668 k hw s2997)
    have s4675 : (v k 54 177) = 0 := Classical.byContradiction (fun hw => l4675 k s4668 hw)
    have s1946 : (v k 18 59) ≠ 0 := (fun hw => l1946 k s4675 hw)
    have s4707 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l4707 k hw s1946)
    have s1824 : (v k 36 116) ≠ 0 := (fun hw => l1824 k hw s4707)
    have s4710 : (v k 72 233) = 0 := Classical.byContradiction (fun hw => l4710 k h a2 hw s1824)
    have s2015 : (v k 72 232) ≠ 0 := (fun hw => l2015 k s4710 hw)
    have s2008 : (v k 72 232) ≠ 2 := (fun hw => l2008 k hw a0 s1824)
    have s2012 : (v k 72 232) ≠ 3 := (fun hw => l2012 k hw a0 s1824)
    exact l232 k s2015 a1 s2008 s2012

private theorem l4724 (k : Nat) (h : Excluded k) : ((v k 432 1400) ≠ 2) → ((v k 144 466) ≠ 2) → ((v k 432 1397) ≠ 3) → ((v k 216 698) ≠ 0) → ((v k 432 1398) ≠ 1) → ((v k 216 699) ≠ 2) → ((v k 216 699) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4717 : (v k 648 2096) ≠ 0 := (fun hw => l4717 k h hw)
    have s4522 : (v k 1296 4194) ≠ 3 := (fun hw => l4522 k h hw)
    have s4575 : (v k 1296 4193) ≠ 3 := (fun hw => l4575 k hw)
    have s2628 : (v k 216 700) ≠ 2 := (fun hw => l2628 k hw a6 s4590)
    have s3208 : (v k 432 1399) ≠ 2 := (fun hw => l3208 k hw a4)
    have s3226 : (v k 432 1400) ≠ 3 := (fun hw => l3226 k hw s3208 s2628)
    have s3636 : (v k 648 2097) ≠ 3 := (fun hw => l3636 k hw s4717 a6)
    have s3629 : (v k 648 2097) ≠ 1 := (fun hw => l3629 k hw s4717 a6)
    have s3632 : (v k 648 2097) ≠ 2 := (fun hw => l3632 k hw s4717 a6)
    have s1240 : (v k 648 2097) = 0 := Classical.byContradiction (fun hw => l1240 k hw s3629 s3632 s3636)
    have s4118 : (v k 1296 4194) ≠ 0 := (fun hw => l4118 k hw s1240)
    have s2625 : (v k 216 700) ≠ 1 := (fun hw => l2625 k hw a6 s4590)
    have s2632 : (v k 216 700) ≠ 3 := (fun hw => l2632 k hw a6 s4590)
    have s631 : (v k 216 700) = 0 := Classical.byContradiction (fun hw => l631 k hw s2625 s2628 s2632)
    have s3214 : (v k 432 1400) ≠ 0 := (fun hw => l3214 k hw s631)
    have s4657 : (v k 432 1395) = 0 := Classical.byContradiction (fun hw => l4657 k hw a0 a3 s631)
    have s1002 : (v k 432 1400) = 1 := Classical.byContradiction (fun hw => l1002 k s3214 hw a0 s3226)
    have s3161 : (v k 432 1396) ≠ 0 := (fun hw => l3161 k hw s4657)
    have s3215 : (v k 432 1399) ≠ 1 := (fun hw => l3215 k s1002 hw)
    have s3177 : (v k 432 1397) ≠ 1 := (fun hw => l3177 k hw s3161)
    have s3179 : (v k 432 1397) ≠ 2 := (fun hw => l3179 k hw s3161)
    have s4573 : (v k 432 1399) = 0 := Classical.byContradiction (fun hw => l4573 k s3215 hw)
    have s981 : (v k 432 1397) = 0 := Classical.byContradiction (fun hw => l981 k hw s3177 s3179 a2)
    have s3202 : (v k 432 1398) ≠ 3 := (fun hw => l3202 k hw s3179 a5 a1)
    have s3203 : (v k 432 1398) ≠ 0 := (fun hw => l3203 k s4573 hw)
    have s4080 : (v k 1296 4191) ≠ 0 := (fun hw => l4080 k hw s981)
    have s988 : (v k 432 1398) = 2 := Classical.byContradiction (fun hw => l988 k s3203 a4 hw s3202)
    have s4097 : (v k 1296 4192) ≠ 1 := (fun hw => l4097 k hw s4080 s4717)
    have s4100 : (v k 1296 4192) ≠ 2 := (fun hw => l4100 k hw s4080 s4717)
    have s4104 : (v k 1296 4192) ≠ 3 := (fun hw => l4104 k hw s4080 s4717)
    have s4126 : (v k 1296 4194) ≠ 2 := (fun hw => l4126 k hw s988)
    have s4112 : (v k 1296 4193) ≠ 2 := (fun hw => l4112 k hw s4097)
    have s1520 : (v k 1296 4192) = 0 := Classical.byContradiction (fun hw => l1520 k hw s4097 s4100 s4104)
    have s1534 : (v k 1296 4194) = 1 := Classical.byContradiction (fun hw => l1534 k s4118 hw s4126 s4522)
    have s4107 : (v k 1296 4193) ≠ 0 := (fun hw => l4107 k hw s1520)
    have s4120 : (v k 1296 4193) ≠ 1 := (fun hw => l4120 k s1534 hw)
    exact l1527 k s4107 s4120 s4112 s4575

private theorem l4728 (k : Nat) : ((v k 144 461) = 2) → False := by
    intro a0
    have s2315 : (v k 144 460) = 0 := Classical.byContradiction (fun hw => l2315 k a0 hw)
    have s2316 : (v k 144 460) = 1 := Classical.byContradiction (fun hw => l2316 k a0 hw)
    exact l401 k s2315 s2316

private theorem l4733 (k : Nat) : ((v k 108 343) = 3) → False := by
    intro a0
    have s2106 : (v k 108 342) = 0 := Classical.byContradiction (fun hw => l2106 k a0 hw)
    have s2108 : (v k 108 342) = 2 := Classical.byContradiction (fun hw => l2108 k a0 hw)
    exact l283 k s2106 s2108

private theorem l4734 (k : Nat) : ((v k 24 76) ≠ 0) → ((v k 24 77) ≠ 0) → ((v k 24 77) ≠ 1) → False := by
    intro a0 a1 a2
    have s1779 : (v k 24 77) ≠ 2 := (fun hw => l1779 k hw a0)
    have s1782 : (v k 24 77) ≠ 3 := (fun hw => l1782 k hw a0)
    exact l43 k a1 a2 s1779 s1782

private theorem l4735 (k : Nat) : ((v k 24 77) ≠ 0) → ((v k 24 77) ≠ 1) → False := by
    intro a0 a1
    have s4734 : (v k 24 76) = 0 := Classical.byContradiction (fun hw => l4734 k hw a0 a1)
    have s37 : (v k 24 76) ≠ 1 := (fun hw => l37 k s4734 hw)
    have s1780 : (v k 24 77) ≠ 2 := (fun hw => l1780 k hw s37)
    have s1783 : (v k 24 77) ≠ 3 := (fun hw => l1783 k hw s37)
    exact l43 k a0 a1 s1780 s1783

private theorem l4739 (k : Nat) : ((v k 36 116) = 3) → ((v k 18 58) = 0) → False := by
    intro a0 a1
    have s24 : (v k 18 58) ≠ 2 := (fun hw => l24 k a1 hw)
    have s23 : (v k 18 58) ≠ 1 := (fun hw => l23 k a1 hw)
    have s1835 : (v k 36 115) = 1 := Classical.byContradiction (fun hw => l1835 k a0 hw s23)
    have s1836 : (v k 36 115) = 2 := Classical.byContradiction (fun hw => l1836 k a0 hw s24)
    exact l82 k s1835 s1836

private theorem l4740 (k : Nat) (h : Excluded k) : ((v k 36 116) = 2) → ((v k 36 117) ≠ 0) → False := by
    intro a0 a1
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4695 : (v k 72 236) ≠ 0 := (fun hw => l4695 k h hw)
    have s4570 : (v k 1296 4199) ≠ 3 := (fun hw => l4570 k hw)
    have s4733 : (v k 108 343) ≠ 3 := (fun hw => l4733 k hw)
    have s4609 : (v k 216 697) ≠ 2 := (fun hw => l4609 k hw)
    have s4523 : (v k 1296 4200) ≠ 3 := (fun hw => l4523 k h hw)
    have s4603 : (v k 324 1046) ≠ 0 := (fun hw => l4603 k hw)
    have s2207 : (v k 108 351) ≠ 1 := (fun hw => l2207 k hw s4590 a1)
    have s4648 : (v k 108 351) = 0 := Classical.byContradiction (fun hw => l4648 k a1 s2207 hw)
    have s2217 : (v k 108 352) ≠ 0 := (fun hw => l2217 k hw s4648)
    have s4678 : (v k 108 353) = 0 := Classical.byContradiction (fun hw => l4678 k s2217 hw)
    have s2241 : (v k 108 354) ≠ 0 := (fun hw => l2241 k hw s4678)
    have s4676 : (v k 648 2129) = 0 := Classical.byContradiction (fun hw => l4676 k h s2241 s4695 hw)
    have s3859 : (v k 648 2128) ≠ 0 := (fun hw => l3859 k s4676 hw)
    have s4667 : (v k 324 1064) = 0 := Classical.byContradiction (fun hw => l4667 k h hw s3859)
    have s2997 : (v k 324 1063) ≠ 0 := (fun hw => l2997 k s4667 hw)
    have s4668 : (v k 324 1062) = 0 := Classical.byContradiction (fun hw => l4668 k hw s2997)
    have s4675 : (v k 54 177) = 0 := Classical.byContradiction (fun hw => l4675 k s4668 hw)
    have s1946 : (v k 18 59) ≠ 0 := (fun hw => l1946 k s4675 hw)
    have s4707 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l4707 k hw s1946)
    have s1824 : (v k 36 116) ≠ 0 := (fun hw => l1824 k hw s4707)
    have s4710 : (v k 72 233) = 0 := Classical.byContradiction (fun hw => l4710 k h a1 hw s1824)
    have s2608 : (v k 216 699) ≠ 0 := (fun hw => l2608 k hw s4710)
    have s4661 : (v k 648 2098) ≠ 0 := (fun hw => l4661 k hw s2608)
    have s3660 : (v k 648 2099) ≠ 3 := (fun hw => l3660 k hw s4661)
    have s3657 : (v k 648 2099) ≠ 2 := (fun hw => l3657 k hw s4661)
    have s3655 : (v k 648 2099) ≠ 1 := (fun hw => l3655 k hw s4661)
    have s1254 : (v k 648 2099) = 0 := Classical.byContradiction (fun hw => l1254 k hw s3655 s3657 s3660)
    have s4174 : (v k 1296 4198) ≠ 0 := (fun hw => l4174 k hw s1254)
    have s4191 : (v k 1296 4199) ≠ 2 := (fun hw => l4191 k hw s4174)
    have s4189 : (v k 1296 4199) ≠ 1 := (fun hw => l4189 k hw s4174)
    have s1569 : (v k 1296 4199) = 0 := Classical.byContradiction (fun hw => l1569 k hw s4189 s4191 s4570)
    have s4197 : (v k 1296 4200) ≠ 0 := (fun hw => l4197 k hw s1569)
    have s2628 : (v k 216 700) ≠ 2 := (fun hw => l2628 k hw s2608 s4590)
    have s2625 : (v k 216 700) ≠ 1 := (fun hw => l2625 k hw s2608 s4590)
    have s2632 : (v k 216 700) ≠ 3 := (fun hw => l2632 k hw s2608 s4590)
    have s631 : (v k 216 700) = 0 := Classical.byContradiction (fun hw => l631 k hw s2625 s2628 s2632)
    have s3665 : (v k 648 2100) ≠ 0 := (fun hw => l3665 k hw s631)
    have s1919 : (v k 54 174) ≠ 0 := (fun hw => l1919 k hw s4707)
    have s1937 : (v k 54 175) ≠ 1 := (fun hw => l1937 k hw s1919)
    have s23 : (v k 18 58) ≠ 1 := (fun hw => l23 k s4707 hw)
    have s1831 : (v k 36 115) = 1 := Classical.byContradiction (fun hw => l1831 k a0 hw s23)
    have s2170 : (v k 108 348) ≠ 2 := (fun hw => l2170 k hw a0)
    have s79 : (v k 36 115) ≠ 0 := (fun hw => l79 k hw s1831)
    have s1815 : (v k 36 114) = 0 := Classical.byContradiction (fun hw => l1815 k s1831 hw)
    have s2126 : (v k 108 345) ≠ 1 := (fun hw => l2126 k hw s1831)
    have s2188 : (v k 108 349) ≠ 3 := (fun hw => l2188 k hw s2170)
    have s2083 : (v k 108 342) ≠ 0 := (fun hw => l2083 k hw s1815)
    have s2101 : (v k 108 343) ≠ 1 := (fun hw => l2101 k hw s2083)
    have s2103 : (v k 108 343) ≠ 2 := (fun hw => l2103 k hw s2083)
    have s288 : (v k 108 343) = 0 := Classical.byContradiction (fun hw => l288 k hw s2101 s2103 s4733)
    have s2109 : (v k 108 344) ≠ 0 := (fun hw => l2109 k hw s288)
    have s2134 : (v k 108 345) ≠ 3 := (fun hw => l2134 k hw s2109 s79)
    have s2130 : (v k 108 345) ≠ 2 := (fun hw => l2130 k hw s2109 s79)
    have s302 : (v k 108 345) = 0 := Classical.byContradiction (fun hw => l302 k hw s2126 s2130 s2134)
    have s2137 : (v k 108 346) ≠ 0 := (fun hw => l2137 k hw s302)
    have s2153 : (v k 108 347) ≠ 1 := (fun hw => l2153 k hw s2137)
    have s2155 : (v k 108 347) ≠ 2 := (fun hw => l2155 k hw s2137)
    have s2158 : (v k 108 347) ≠ 3 := (fun hw => l2158 k hw s2137)
    have s316 : (v k 108 347) = 0 := Classical.byContradiction (fun hw => l316 k hw s2153 s2155 s2158)
    have s2161 : (v k 108 348) ≠ 0 := (fun hw => l2161 k hw s316)
    have s2181 : (v k 108 349) ≠ 1 := (fun hw => l2181 k hw s2161)
    have s2183 : (v k 108 349) ≠ 2 := (fun hw => l2183 k hw s2161)
    have s4665 : (v k 108 350) = 1 := Classical.byContradiction (fun hw => l4665 k s1937 hw s2181)
    have s330 : (v k 108 349) = 0 := Classical.byContradiction (fun hw => l330 k hw s2181 s2183 s2188)
    have s2606 : (v k 216 698) ≠ 3 := (fun hw => l2606 k hw s4609 s2183)
    have s2876 : (v k 324 1050) ≠ 1 := (fun hw => l2876 k hw s4665)
    have s2594 : (v k 216 698) ≠ 0 := (fun hw => l2594 k hw s330)
    have s4659 : (v k 648 2100) = 1 := Classical.byContradiction (fun hw => l4659 k s3655 s2876 hw s3665 s2625)
    have s4201 : (v k 1296 4200) ≠ 1 := (fun hw => l4201 k hw s4659)
    have s1576 : (v k 1296 4200) = 2 := Classical.byContradiction (fun hw => l1576 k s4197 s4201 hw s4523)
    have s4206 : (v k 432 1400) ≠ 2 := (fun hw => l4206 k s1576 hw)
    have s4657 : (v k 432 1395) = 0 := Classical.byContradiction (fun hw => l4657 k hw s4206 s2594 s631)
    have s969 : (v k 432 1395) ≠ 2 := (fun hw => l969 k s4657 hw)
    have s3147 : (v k 432 1394) ≠ 0 := (fun hw => l3147 k s4657 hw)
    have s4610 : (v k 216 697) = 0 := Classical.byContradiction (fun hw => l4610 k h hw s3147)
    have s611 : (v k 216 697) ≠ 1 := (fun hw => l611 k s4610 hw)
    have s3546 : (v k 648 2091) ≠ 0 := (fun hw => l3546 k hw s4610)
    have s2601 : (v k 216 698) ≠ 2 := (fun hw => l2601 k hw s611 s2181)
    have s4592 : (v k 648 2092) = 0 := Classical.byContradiction (fun hw => l4592 k s4603 hw s3546)
    have s3174 : (v k 432 1396) ≠ 3 := (fun hw => l3174 k hw s969 s2601)
    have s617 : (v k 216 698) = 1 := Classical.byContradiction (fun hw => l617 k s2594 hw s2601 s2606)
    have s3573 : (v k 648 2093) ≠ 0 := (fun hw => l3573 k hw s4592)
    have s4611 : (v k 432 1396) = 1 := Classical.byContradiction (fun hw => l4611 k h s4657 hw s3174 s330 s3573)
    exact l3164 k s4611 s617

private theorem l4741 (k : Nat) : ((v k 108 346) ≠ 0) → ((v k 108 347) ≠ 0) → False := by
    intro a0 a1
    have s2153 : (v k 108 347) ≠ 1 := (fun hw => l2153 k hw a0)
    have s2155 : (v k 108 347) ≠ 2 := (fun hw => l2155 k hw a0)
    have s2158 : (v k 108 347) ≠ 3 := (fun hw => l2158 k hw a0)
    exact l316 k a1 s2153 s2155 s2158

private theorem l4743 (k : Nat) (h : Excluded k) : ((v k 48 154) = 0) → ((v k 36 117) ≠ 0) → False := by
    intro a0 a1
    have s4614 : (v k 1296 4163) ≠ 3 := (fun hw => l4614 k hw)
    have s4624 : (v k 648 2079) ≠ 3 := (fun hw => l4624 k hw)
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4695 : (v k 72 236) ≠ 0 := (fun hw => l4695 k h hw)
    have s4519 : (v k 1296 4164) ≠ 3 := (fun hw => l4519 k h hw)
    have s4728 : (v k 144 461) ≠ 2 := (fun hw => l4728 k hw)
    have s2207 : (v k 108 351) ≠ 1 := (fun hw => l2207 k hw s4590 a1)
    have s4648 : (v k 108 351) = 0 := Classical.byContradiction (fun hw => l4648 k a1 s2207 hw)
    have s2217 : (v k 108 352) ≠ 0 := (fun hw => l2217 k hw s4648)
    have s4678 : (v k 108 353) = 0 := Classical.byContradiction (fun hw => l4678 k s2217 hw)
    have s2241 : (v k 108 354) ≠ 0 := (fun hw => l2241 k hw s4678)
    have s4676 : (v k 648 2129) = 0 := Classical.byContradiction (fun hw => l4676 k h s2241 s4695 hw)
    have s3859 : (v k 648 2128) ≠ 0 := (fun hw => l3859 k s4676 hw)
    have s4667 : (v k 324 1064) = 0 := Classical.byContradiction (fun hw => l4667 k h hw s3859)
    have s2997 : (v k 324 1063) ≠ 0 := (fun hw => l2997 k s4667 hw)
    have s4668 : (v k 324 1062) = 0 := Classical.byContradiction (fun hw => l4668 k hw s2997)
    have s4675 : (v k 54 177) = 0 := Classical.byContradiction (fun hw => l4675 k s4668 hw)
    have s1946 : (v k 18 59) ≠ 0 := (fun hw => l1946 k s4675 hw)
    have s4707 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l4707 k hw s1946)
    have s4739 : (v k 36 116) ≠ 3 := (fun hw => l4739 k hw s4707)
    have s1824 : (v k 36 116) ≠ 0 := (fun hw => l1824 k hw s4707)
    have s4740 : (v k 36 116) ≠ 2 := (fun hw => l4740 k h hw a1)
    have s85 : (v k 36 116) = 1 := Classical.byContradiction (fun hw => l85 k s1824 hw s4740 s4739)
    have s2004 : (v k 72 232) ≠ 1 := (fun hw => l2004 k hw s85)
    have s4722 : (v k 72 231) = 0 := Classical.byContradiction (fun hw => l4722 k h hw s2004 a1)
    have s2538 : (v k 216 693) ≠ 0 := (fun hw => l2538 k hw s4722)
    have s1919 : (v k 54 174) ≠ 0 := (fun hw => l1919 k hw s4707)
    have s1937 : (v k 54 175) ≠ 1 := (fun hw => l1937 k hw s1919)
    have s4710 : (v k 72 233) = 0 := Classical.byContradiction (fun hw => l4710 k h a1 hw s1824)
    have s2608 : (v k 216 699) ≠ 0 := (fun hw => l2608 k hw s4710)
    have s2166 : (v k 108 348) ≠ 1 := (fun hw => l2166 k hw s85)
    have s4720 : (v k 108 350) ≠ 1 := (fun hw => l4720 k h hw s2166 s2608)
    have s4665 : (v k 108 349) = 1 := Classical.byContradiction (fun hw => l4665 k s1937 s4720 hw)
    have s2181 : (v k 108 348) = 0 := Classical.byContradiction (fun hw => l2181 k s4665 hw)
    have s2161 : (v k 108 347) ≠ 0 := (fun hw => l2161 k s2181 hw)
    have s2562 : (v k 216 694) ≠ 3 := (fun hw => l2562 k hw s2538 s2161)
    have s2555 : (v k 216 694) ≠ 1 := (fun hw => l2555 k hw s2538 s2161)
    have s2558 : (v k 216 694) ≠ 2 := (fun hw => l2558 k hw s2538 s2161)
    have s589 : (v k 216 694) = 0 := Classical.byContradiction (fun hw => l589 k hw s2555 s2558 s2562)
    have s3487 : (v k 648 2082) ≠ 0 := (fun hw => l3487 k hw s589)
    have s4741 : (v k 108 346) = 0 := Classical.byContradiction (fun hw => l4741 k hw s2161)
    have s310 : (v k 108 346) ≠ 1 := (fun hw => l310 k s4741 hw)
    have s2159 : (v k 108 347) ≠ 3 := (fun hw => l2159 k hw s310)
    have s2156 : (v k 108 347) ≠ 2 := (fun hw => l2156 k hw s310)
    have s316 : (v k 108 347) = 1 := Classical.byContradiction (fun hw => l316 k s2161 hw s2156 s2159)
    have s2794 : (v k 324 1041) ≠ 1 := (fun hw => l2794 k hw s316)
    have s2765 : (v k 324 1038) ≠ 0 := (fun hw => l2765 k hw s4741)
    have s2788 : (v k 324 1039) ≠ 3 := (fun hw => l2788 k hw s2765)
    have s2783 : (v k 324 1039) ≠ 1 := (fun hw => l2783 k hw s2765)
    have s2785 : (v k 324 1039) ≠ 2 := (fun hw => l2785 k hw s2765)
    have s729 : (v k 324 1039) = 0 := Classical.byContradiction (fun hw => l729 k hw s2783 s2785 s2788)
    have s3434 : (v k 648 2078) ≠ 0 := (fun hw => l3434 k hw s729)
    have s3454 : (v k 648 2079) ≠ 2 := (fun hw => l3454 k hw s3434 s2538)
    have s3451 : (v k 648 2079) ≠ 1 := (fun hw => l3451 k hw s3434 s2538)
    have s1142 : (v k 648 2079) = 0 := Classical.byContradiction (fun hw => l1142 k hw s3451 s3454 s4624)
    have s3461 : (v k 648 2080) ≠ 0 := (fun hw => l3461 k hw s1142)
    have s3477 : (v k 648 2081) ≠ 1 := (fun hw => l3477 k hw s3461)
    have s3496 : (v k 648 2082) ≠ 2 := (fun hw => l3496 k hw s3477 s2794 s2555)
    have s3501 : (v k 648 2082) ≠ 3 := (fun hw => l3501 k hw s3477 s2794 s2555)
    have s1163 : (v k 648 2082) = 1 := Classical.byContradiction (fun hw => l1163 k s3487 hw s3496 s3501)
    have s3953 : (v k 1296 4164) ≠ 1 := (fun hw => l3953 k hw s1163)
    have s3482 : (v k 648 2081) ≠ 3 := (fun hw => l3482 k hw s3461)
    have s3479 : (v k 648 2081) ≠ 2 := (fun hw => l3479 k hw s3461)
    have s1156 : (v k 648 2081) = 0 := Classical.byContradiction (fun hw => l1156 k hw s3477 s3479 s3482)
    have s3926 : (v k 1296 4162) ≠ 0 := (fun hw => l3926 k hw s1156)
    have s3943 : (v k 1296 4163) ≠ 2 := (fun hw => l3943 k hw s3926)
    have s3941 : (v k 1296 4163) ≠ 1 := (fun hw => l3941 k hw s3926)
    have s1422 : (v k 1296 4163) = 0 := Classical.byContradiction (fun hw => l1422 k hw s3941 s3943 s4614)
    have s3949 : (v k 1296 4164) ≠ 0 := (fun hw => l3949 k hw s1422)
    have s1429 : (v k 1296 4164) = 2 := Classical.byContradiction (fun hw => l1429 k s3949 s3953 hw s4519)
    have s3958 : (v k 432 1388) ≠ 2 := (fun hw => l3958 k s1429 hw)
    have s2524 : (v k 216 692) ≠ 0 := (fun hw => l2524 k hw s4741)
    have s1988 : (v k 24 77) ≠ 0 := (fun hw => l1988 k s4722 hw)
    have s4735 : (v k 24 77) = 1 := Classical.byContradiction (fun hw => l4735 k s1988 hw)
    have s1777 : (v k 24 76) = 0 := Classical.byContradiction (fun hw => l1777 k s4735 hw)
    have s1961 : (v k 72 228) ≠ 0 := (fun hw => l1961 k hw s1777)
    have s1984 : (v k 72 229) ≠ 3 := (fun hw => l1984 k hw s1961)
    have s1979 : (v k 72 229) ≠ 1 := (fun hw => l1979 k hw s1961)
    have s1981 : (v k 72 229) ≠ 2 := (fun hw => l1981 k hw s1961)
    have s211 : (v k 72 229) = 0 := Classical.byContradiction (fun hw => l211 k hw s1979 s1981 s1984)
    have s2270 : (v k 144 458) ≠ 0 := (fun hw => l2270 k hw s211)
    have s3092 : (v k 432 1388) ≠ 0 := (fun hw => l3092 k hw s589)
    have s1854 : (v k 48 154) ≠ 1 := (fun hw => l1854 k hw s4735)
    have s2322 : (v k 144 462) ≠ 0 := (fun hw => l2322 k hw s4722)
    have s227 : (v k 72 231) ≠ 2 := (fun hw => l227 k s4722 hw)
    have s226 : (v k 72 231) ≠ 1 := (fun hw => l226 k s4722 hw)
    have s115 : (v k 48 154) ≠ 2 := (fun hw => l115 k a0 hw)
    have s1851 : (v k 48 153) ≠ 0 := (fun hw => l1851 k a0 hw)
    have s2338 : (v k 144 462) ≠ 3 := (fun hw => l2338 k hw s4728 s227 s115)
    have s2287 : (v k 144 459) ≠ 1 := (fun hw => l2287 k hw s2270 s1851)
    have s2290 : (v k 144 459) ≠ 2 := (fun hw => l2290 k hw s2270 s1851)
    have s2294 : (v k 144 459) ≠ 3 := (fun hw => l2294 k hw s2270 s1851)
    have s393 : (v k 144 459) = 0 := Classical.byContradiction (fun hw => l393 k hw s2287 s2290 s2294)
    have s2297 : (v k 144 460) ≠ 0 := (fun hw => l2297 k hw s393)
    have s2313 : (v k 144 461) ≠ 1 := (fun hw => l2313 k hw s2297)
    have s2318 : (v k 144 461) ≠ 3 := (fun hw => l2318 k hw s2297)
    have s407 : (v k 144 461) = 0 := Classical.byContradiction (fun hw => l407 k hw s2313 s4728 s2318)
    have s2332 : (v k 144 462) ≠ 2 := (fun hw => l2332 k hw s2313 s226 s1854)
    have s3026 : (v k 432 1383) ≠ 0 := (fun hw => l3026 k hw s407)
    have s414 : (v k 144 462) = 1 := Classical.byContradiction (fun hw => l414 k s2322 hw s2332 s2338)
    have s3043 : (v k 432 1384) ≠ 1 := (fun hw => l3043 k hw s3026 s2524)
    have s3046 : (v k 432 1384) ≠ 2 := (fun hw => l3046 k hw s3026 s2524)
    have s3050 : (v k 432 1384) ≠ 3 := (fun hw => l3050 k hw s3026 s2524)
    have s3068 : (v k 432 1386) ≠ 1 := (fun hw => l3068 k hw s414)
    have s904 : (v k 432 1384) = 0 := Classical.byContradiction (fun hw => l904 k hw s3043 s3046 s3050)
    have s3086 : (v k 432 1387) ≠ 2 := (fun hw => l3086 k hw s3068)
    have s3089 : (v k 432 1387) ≠ 3 := (fun hw => l3089 k hw s3068)
    have s3053 : (v k 432 1385) ≠ 0 := (fun hw => l3053 k hw s904)
    have s3104 : (v k 432 1388) ≠ 3 := (fun hw => l3104 k hw s3086 s2558)
    have s3073 : (v k 432 1386) ≠ 2 := (fun hw => l3073 k hw s3053 s2538 s2322)
    have s3078 : (v k 432 1386) ≠ 3 := (fun hw => l3078 k hw s3053 s2538 s2322)
    have s932 : (v k 432 1388) = 1 := Classical.byContradiction (fun hw => l932 k s3092 hw s3958 s3104)
    have s918 : (v k 432 1386) = 0 := Classical.byContradiction (fun hw => l918 k hw s3068 s3073 s3078)
    have s3093 : (v k 432 1387) ≠ 1 := (fun hw => l3093 k s932 hw)
    have s3081 : (v k 432 1387) ≠ 0 := (fun hw => l3081 k hw s918)
    exact l925 k s3081 s3093 s3086 s3089

private theorem l4744 (k : Nat) (h : Excluded k) : ((v k 108 351) ≠ 1) → ((v k 36 117) ≠ 0) → False := by
    intro a0 a1
    have s4609 : (v k 216 697) ≠ 2 := (fun hw => l4609 k hw)
    have s4606 : (v k 216 697) ≠ 3 := (fun hw => l4606 k hw)
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s4695 : (v k 72 236) ≠ 0 := (fun hw => l4695 k h hw)
    have s4648 : (v k 108 351) = 0 := Classical.byContradiction (fun hw => l4648 k a1 a0 hw)
    have s2217 : (v k 108 352) ≠ 0 := (fun hw => l2217 k hw s4648)
    have s4678 : (v k 108 353) = 0 := Classical.byContradiction (fun hw => l4678 k s2217 hw)
    have s2241 : (v k 108 354) ≠ 0 := (fun hw => l2241 k hw s4678)
    have s4676 : (v k 648 2129) = 0 := Classical.byContradiction (fun hw => l4676 k h s2241 s4695 hw)
    have s3859 : (v k 648 2128) ≠ 0 := (fun hw => l3859 k s4676 hw)
    have s4667 : (v k 324 1064) = 0 := Classical.byContradiction (fun hw => l4667 k h hw s3859)
    have s2997 : (v k 324 1063) ≠ 0 := (fun hw => l2997 k s4667 hw)
    have s4668 : (v k 324 1062) = 0 := Classical.byContradiction (fun hw => l4668 k hw s2997)
    have s4675 : (v k 54 177) = 0 := Classical.byContradiction (fun hw => l4675 k s4668 hw)
    have s1946 : (v k 18 59) ≠ 0 := (fun hw => l1946 k s4675 hw)
    have s4707 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l4707 k hw s1946)
    have s1824 : (v k 36 116) ≠ 0 := (fun hw => l1824 k hw s4707)
    have s1919 : (v k 54 174) ≠ 0 := (fun hw => l1919 k hw s4707)
    have s4710 : (v k 72 233) = 0 := Classical.byContradiction (fun hw => l4710 k h a1 hw s1824)
    have s1937 : (v k 54 175) ≠ 1 := (fun hw => l1937 k hw s1919)
    have s240 : (v k 72 233) ≠ 1 := (fun hw => l240 k s4710 hw)
    have s2608 : (v k 216 699) ≠ 0 := (fun hw => l2608 k hw s4710)
    have s2625 : (v k 216 700) ≠ 1 := (fun hw => l2625 k hw s2608 s4590)
    have s4739 : (v k 36 116) ≠ 3 := (fun hw => l4739 k hw s4707)
    have s4740 : (v k 36 116) ≠ 2 := (fun hw => l4740 k h hw a1)
    have s85 : (v k 36 116) = 1 := Classical.byContradiction (fun hw => l85 k s1824 hw s4740 s4739)
    have s2004 : (v k 72 232) ≠ 1 := (fun hw => l2004 k hw s85)
    have s2166 : (v k 108 348) ≠ 1 := (fun hw => l2166 k hw s85)
    have s4722 : (v k 72 231) = 0 := Classical.byContradiction (fun hw => l4722 k h hw s2004 a1)
    have s2184 : (v k 108 349) ≠ 2 := (fun hw => l2184 k hw s2166)
    have s4720 : (v k 108 350) ≠ 1 := (fun hw => l4720 k h hw s2166 s2608)
    have s1988 : (v k 24 77) ≠ 0 := (fun hw => l1988 k s4722 hw)
    have s2322 : (v k 144 462) ≠ 0 := (fun hw => l2322 k hw s4722)
    have s2606 : (v k 216 698) ≠ 3 := (fun hw => l2606 k hw s4609 s2184)
    have s4665 : (v k 108 349) = 1 := Classical.byContradiction (fun hw => l4665 k s1937 s4720 hw)
    have s4735 : (v k 24 77) = 1 := Classical.byContradiction (fun hw => l4735 k s1988 hw)
    have s2341 : (v k 144 463) ≠ 1 := (fun hw => l2341 k hw s2322)
    have s2343 : (v k 144 463) ≠ 2 := (fun hw => l2343 k hw s2322)
    have s2346 : (v k 144 463) ≠ 3 := (fun hw => l2346 k hw s2322)
    have s2181 : (v k 108 348) = 0 := Classical.byContradiction (fun hw => l2181 k s4665 hw)
    have s2596 : (v k 216 698) ≠ 1 := (fun hw => l2596 k hw s4665)
    have s1854 : (v k 48 154) ≠ 1 := (fun hw => l1854 k hw s4735)
    have s421 : (v k 144 463) = 0 := Classical.byContradiction (fun hw => l421 k hw s2341 s2343 s2346)
    have s2357 : (v k 144 464) ≠ 2 := (fun hw => l2357 k hw s2341 s2004)
    have s2361 : (v k 144 464) ≠ 3 := (fun hw => l2361 k hw s2341 s2004)
    have s2566 : (v k 216 696) ≠ 0 := (fun hw => l2566 k hw s2181)
    have s2615 : (v k 216 699) ≠ 2 := (fun hw => l2615 k hw s2596 s240)
    have s2619 : (v k 216 699) ≠ 3 := (fun hw => l2619 k hw s2596 s240)
    have s1870 : (v k 48 155) ≠ 2 := (fun hw => l1870 k hw s1854)
    have s1873 : (v k 48 155) ≠ 3 := (fun hw => l1873 k hw s1854)
    have s2349 : (v k 144 464) ≠ 0 := (fun hw => l2349 k hw s421)
    have s2585 : (v k 216 697) ≠ 1 := (fun hw => l2585 k hw s2566)
    have s624 : (v k 216 699) = 1 := Classical.byContradiction (fun hw => l624 k s2608 hw s2615 s2619)
    have s428 : (v k 144 464) = 1 := Classical.byContradiction (fun hw => l428 k s2349 hw s2357 s2361)
    have s610 : (v k 216 697) = 0 := Classical.byContradiction (fun hw => l610 k hw s2585 s4609 s4606)
    have s3189 : (v k 432 1398) ≠ 1 := (fun hw => l3189 k hw s624)
    have s2365 : (v k 144 465) ≠ 1 := (fun hw => l2365 k hw s428)
    have s2593 : (v k 216 698) ≠ 0 := (fun hw => l2593 k hw s610)
    have s3134 : (v k 432 1394) ≠ 0 := (fun hw => l3134 k hw s610)
    have s2385 : (v k 144 466) ≠ 2 := (fun hw => l2385 k hw s2365 s240)
    have s617 : (v k 216 698) = 2 := Classical.byContradiction (fun hw => l617 k s2593 s2596 hw s2606)
    have s3167 : (v k 432 1396) ≠ 2 := (fun hw => l3167 k hw s617)
    have s3184 : (v k 432 1397) ≠ 3 := (fun hw => l3184 k hw s3167)
    have s4724 : (v k 432 1400) = 2 := Classical.byContradiction (fun hw => l4724 k h hw s2385 s3184 s2593 s3189 s2615 s2608)
    have s3221 : (v k 432 1399) = 1 := Classical.byContradiction (fun hw => l3221 k s4724 hw s2625)
    have s3205 : (v k 432 1398) = 0 := Classical.byContradiction (fun hw => l3205 k s3221 hw)
    have s3185 : (v k 432 1397) ≠ 0 := (fun hw => l3185 k s3205 hw)
    have s4580 : (v k 432 1396) ≠ 1 := (fun hw => l4580 k hw s3184 s3185)
    have s3180 : (v k 432 1397) ≠ 2 := (fun hw => l3180 k hw s4580)
    have s981 : (v k 432 1397) = 1 := Classical.byContradiction (fun hw => l981 k s3185 hw s3180 s3184)
    have s3177 : (v k 432 1396) = 0 := Classical.byContradiction (fun hw => l3177 k s981 hw)
    have s3161 : (v k 432 1395) ≠ 0 := (fun hw => l3161 k s3177 hw)
    have s4743 : (v k 48 154) ≠ 0 := (fun hw => l4743 k h hw a1)
    have s1867 : (v k 48 155) ≠ 1 := (fun hw => l1867 k hw s4743)
    have s120 : (v k 48 155) = 0 := Classical.byContradiction (fun hw => l120 k hw s1867 s1870 s1873)
    have s2364 : (v k 144 465) ≠ 0 := (fun hw => l2364 k hw s120)
    have s3151 : (v k 432 1395) ≠ 1 := (fun hw => l3151 k hw s3134 s2364)
    have s3154 : (v k 432 1395) ≠ 2 := (fun hw => l3154 k hw s3134 s2364)
    have s3158 : (v k 432 1395) ≠ 3 := (fun hw => l3158 k hw s3134 s2364)
    exact l967 k s3161 s3151 s3154 s3158

private theorem l4745 (k : Nat) (h : Excluded k) : ((v k 36 117) ≠ 0) → False := by
    intro a0
    have s4590 : (v k 108 350) ≠ 0 := (fun hw => l4590 k hw)
    have s2207 : (v k 108 351) ≠ 1 := (fun hw => l2207 k hw s4590 a0)
    exact l4744 k h s2207 a0

private theorem l4751 (k : Nat) (h : Excluded k) : ((v k 108 351) = 0) → False := by
    intro a0
    have s4745 : (v k 36 117) = 0 := Classical.byContradiction (fun hw => l4745 k h hw)
    exact l2204 k a0 s4745

private theorem l4752 (k : Nat) (h : Excluded k) : ((v k 108 353) = 0) → False := by
    intro a0
    have s4751 : (v k 108 351) ≠ 0 := (fun hw => l4751 k h hw)
    exact l4711 k h s4751 a0

private theorem l4757 (k : Nat) (h : Excluded k) : ((v k 324 1059) = 1) → False := by
    intro a0
    have s4752 : (v k 108 353) ≠ 0 := (fun hw => l4752 k h hw)
    have s4687 : (v k 324 1058) ≠ 0 := (fun hw => l4687 k hw)
    exact l2935 k a0 s4687 s4752

private theorem l4758 (k : Nat) (h : Excluded k) : ((v k 324 1059) = 2) → False := by
    intro a0
    have s4752 : (v k 108 353) ≠ 0 := (fun hw => l4752 k h hw)
    have s4687 : (v k 324 1058) ≠ 0 := (fun hw => l4687 k hw)
    exact l2938 k a0 s4687 s4752

private theorem l4759 (k : Nat) (h : Excluded k) : ((v k 324 1059) = 3) → False := by
    intro a0
    have s4752 : (v k 108 353) ≠ 0 := (fun hw => l4752 k h hw)
    have s4687 : (v k 324 1058) ≠ 0 := (fun hw => l4687 k hw)
    exact l2942 k a0 s4687 s4752

private theorem l4762 (k : Nat) (h : Excluded k) : ((v k 216 702) ≠ 0) → False := by
    intro a0
    have s4752 : (v k 108 353) ≠ 0 := (fun hw => l4752 k h hw)
    exact l4703 k h s4752 a0

private theorem l4772 (k : Nat) (h : Excluded k) : ((v k 324 1059) ≠ 0) → False := by
    intro a0
    have s4758 : (v k 324 1059) ≠ 2 := (fun hw => l4758 k h hw)
    have s4757 : (v k 324 1059) ≠ 1 := (fun hw => l4757 k h hw)
    have s4759 : (v k 324 1059) ≠ 3 := (fun hw => l4759 k h hw)
    exact l834 k a0 s4757 s4758 s4759

private theorem l4774 (k : Nat) (h : Excluded k) : ((v k 216 702) = 1) → False := by
    intro a0
    have s4762 : (v k 216 702) = 0 := Classical.byContradiction (fun hw => l4762 k h hw)
    exact l646 k s4762 a0

private theorem l4777 (k : Nat) (h : Excluded k) : ((v k 216 701) = 0) → False := by
    intro a0
    have s4762 : (v k 216 702) = 0 := Classical.byContradiction (fun hw => l4762 k h hw)
    exact l2645 k s4762 a0

private theorem l4787 (k : Nat) (h : Excluded k) : ((v k 324 1060) = 0) → False := by
    intro a0
    have s4772 : (v k 324 1059) = 0 := Classical.byContradiction (fun hw => l4772 k h hw)
    exact l2945 k a0 s4772

private theorem l4790 (k : Nat) (h : Excluded k) : ((v k 648 2129) ≠ 0) → False := by
    intro a0
    have s4777 : (v k 216 701) ≠ 0 := (fun hw => l4777 k h hw)
    have s4774 : (v k 216 702) ≠ 1 := (fun hw => l4774 k h hw)
    have s4688 : (v k 72 234) ≠ 0 := (fun hw => l4688 k h hw)
    exact l4679 k h s4688 a0 s4774 s4777

private theorem l4806 (k : Nat) (h : Excluded k) : ((v k 324 1061) ≠ 0) → False := by
    intro a0
    have s4787 : (v k 324 1060) ≠ 0 := (fun hw => l4787 k h hw)
    exact l4669 k s4787 a0

private theorem l4811 (k : Nat) (h : Excluded k) : ((v k 648 2128) = 0) → False := by
    intro a0
    have s4790 : (v k 648 2129) = 0 := Classical.byContradiction (fun hw => l4790 k h hw)
    exact l3859 k s4790 a0

private theorem l4820 (k : Nat) (h : Excluded k) : ((v k 324 1062) = 0) → False := by
    intro a0
    have s4806 : (v k 324 1061) = 0 := Classical.byContradiction (fun hw => l4806 k h hw)
    exact l2969 k a0 s4806

private theorem l4821 (k : Nat) (h : Excluded k) : ((v k 324 1064) ≠ 0) → False := by
    intro a0
    have s4811 : (v k 648 2128) ≠ 0 := (fun hw => l4811 k h hw)
    exact l4667 k h a0 s4811

private theorem l4840 (k : Nat) (h : Excluded k) : ((v k 324 1063) ≠ 0) → False := by
    intro a0
    have s4820 : (v k 324 1062) ≠ 0 := (fun hw => l4820 k h hw)
    exact l4668 k s4820 a0

private theorem l4846 (k : Nat) (h : Excluded k) : False := by
    have s4821 : (v k 324 1064) = 0 := Classical.byContradiction (fun hw => l4821 k h hw)
    have s4840 : (v k 324 1063) = 0 := Classical.byContradiction (fun hw => l4840 k h hw)
    exact l2997 k s4821 s4840

end W01

/-- A certified window for indices in [4044,4164), modulo translation by 1296. -/

theorem window01 (k n : Nat) (lo : 1296*k+4044 ≤ n) (hi : n < 1296*k+4164) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W01.l4846 k
  exact ⟨avoid 4164 (by omega) (by omega),
    avoid 4182 (by omega) (by omega),
    avoid 4188 (by omega) (by omega),
    avoid 4194 (by omega) (by omega),
    avoid 4200 (by omega) (by omega),
    avoid 4236 (by omega) (by omega),
    avoid 4242 (by omega) (by omega),
    avoid 4254 (by omega) (by omega),
    avoid 4260 (by omega) (by omega),
    avoid 4266 (by omega) (by omega)⟩

end IMark

end NHLocal
