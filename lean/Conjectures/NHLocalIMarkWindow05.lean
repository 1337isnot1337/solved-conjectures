import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow05

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow05.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W05

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4590 ≠ 3 ∧ v k 1296 4620 ≠ 3 ∧ v k 1296 4632 ≠ 3 ∧ v k 1296 4668 ≠ 3 ∧ v k 1296 4674 ≠ 3 ∧ v k 1296 4692 ≠ 3 ∧ v k 1296 4710 ≠ 3 ∧ v k 1296 4722 ≠ 3

private theorem l2 (k : Nat) : ((v k 12 43) = 0) → ((v k 12 43) = 1) → False := distinct01 (v k 12 43)

private theorem l3 (k : Nat) : ((v k 12 43) = 0) → ((v k 12 43) = 2) → False := distinct02 (v k 12 43)

private theorem l5 (k : Nat) : ((v k 12 43) = 1) → ((v k 12 43) = 2) → False := distinct12 (v k 12 43)

private theorem l22 (k : Nat) : ((v k 18 65) ≠ 0) → ((v k 18 65) ≠ 1) → ((v k 18 65) ≠ 2) → ((v k 18 65) ≠ 3) → False := allVals (v k 18 65)

private theorem l23 (k : Nat) : ((v k 18 65) = 0) → ((v k 18 65) = 1) → False := distinct01 (v k 18 65)

private theorem l24 (k : Nat) : ((v k 18 65) = 0) → ((v k 18 65) = 2) → False := distinct02 (v k 18 65)

private theorem l26 (k : Nat) : ((v k 18 65) = 1) → ((v k 18 65) = 2) → False := distinct12 (v k 18 65)

private theorem l30 (k : Nat) : ((v k 24 84) = 0) → ((v k 24 84) = 1) → False := distinct01 (v k 24 84)

private theorem l36 (k : Nat) : ((v k 24 85) ≠ 0) → ((v k 24 85) ≠ 1) → ((v k 24 85) ≠ 2) → ((v k 24 85) ≠ 3) → False := allVals (v k 24 85)

private theorem l86 (k : Nat) : ((v k 36 128) = 0) → ((v k 36 128) = 1) → False := distinct01 (v k 36 128)

private theorem l87 (k : Nat) : ((v k 36 128) = 0) → ((v k 36 128) = 2) → False := distinct02 (v k 36 128)

private theorem l89 (k : Nat) : ((v k 36 128) = 1) → ((v k 36 128) = 2) → False := distinct12 (v k 36 128)

private theorem l92 (k : Nat) : ((v k 36 129) ≠ 0) → ((v k 36 129) ≠ 1) → ((v k 36 129) ≠ 2) → ((v k 36 129) ≠ 3) → False := allVals (v k 36 129)

private theorem l93 (k : Nat) : ((v k 36 129) = 0) → ((v k 36 129) = 1) → False := distinct01 (v k 36 129)

private theorem l106 (k : Nat) : ((v k 36 131) ≠ 0) → ((v k 36 131) ≠ 1) → ((v k 36 131) ≠ 2) → ((v k 36 131) ≠ 3) → False := allVals (v k 36 131)

private theorem l127 (k : Nat) : ((v k 48 169) ≠ 0) → ((v k 48 169) ≠ 1) → ((v k 48 169) ≠ 2) → ((v k 48 169) ≠ 3) → False := allVals (v k 48 169)

private theorem l134 (k : Nat) : ((v k 48 170) ≠ 0) → ((v k 48 170) ≠ 1) → ((v k 48 170) ≠ 2) → ((v k 48 170) ≠ 3) → False := allVals (v k 48 170)

private theorem l148 (k : Nat) : ((v k 48 173) ≠ 0) → ((v k 48 173) ≠ 1) → ((v k 48 173) ≠ 2) → ((v k 48 173) ≠ 3) → False := allVals (v k 48 173)

private theorem l169 (k : Nat) : ((v k 54 191) ≠ 0) → ((v k 54 191) ≠ 1) → ((v k 54 191) ≠ 2) → ((v k 54 191) ≠ 3) → False := allVals (v k 54 191)

private theorem l177 (k : Nat) : ((v k 54 192) = 0) → ((v k 54 192) = 1) → False := distinct01 (v k 54 192)

private theorem l178 (k : Nat) : ((v k 54 192) = 0) → ((v k 54 192) = 2) → False := distinct02 (v k 54 192)

private theorem l183 (k : Nat) : ((v k 54 193) ≠ 0) → ((v k 54 193) ≠ 1) → ((v k 54 193) ≠ 2) → ((v k 54 193) ≠ 3) → False := allVals (v k 54 193)

private theorem l184 (k : Nat) : ((v k 54 193) = 0) → ((v k 54 193) = 1) → False := distinct01 (v k 54 193)

private theorem l191 (k : Nat) : ((v k 54 194) = 0) → ((v k 54 194) = 1) → False := distinct01 (v k 54 194)

private theorem l192 (k : Nat) : ((v k 54 194) = 0) → ((v k 54 194) = 2) → False := distinct02 (v k 54 194)

private theorem l194 (k : Nat) : ((v k 54 194) = 1) → ((v k 54 194) = 2) → False := distinct12 (v k 54 194)

private theorem l197 (k : Nat) : ((v k 54 195) ≠ 0) → ((v k 54 195) ≠ 1) → ((v k 54 195) ≠ 2) → ((v k 54 195) ≠ 3) → False := allVals (v k 54 195)

private theorem l198 (k : Nat) : ((v k 54 195) = 0) → ((v k 54 195) = 1) → False := distinct01 (v k 54 195)

private theorem l199 (k : Nat) : ((v k 54 195) = 0) → ((v k 54 195) = 2) → False := distinct02 (v k 54 195)

private theorem l219 (k : Nat) : ((v k 72 252) = 0) → ((v k 72 252) = 1) → False := distinct01 (v k 72 252)

private theorem l225 (k : Nat) : ((v k 72 253) ≠ 0) → ((v k 72 253) ≠ 1) → ((v k 72 253) ≠ 2) → ((v k 72 253) ≠ 3) → False := allVals (v k 72 253)

private theorem l240 (k : Nat) : ((v k 72 255) = 0) → ((v k 72 255) = 1) → False := distinct01 (v k 72 255)

private theorem l241 (k : Nat) : ((v k 72 255) = 0) → ((v k 72 255) = 2) → False := distinct02 (v k 72 255)

private theorem l246 (k : Nat) : ((v k 72 256) ≠ 0) → ((v k 72 256) ≠ 1) → ((v k 72 256) ≠ 2) → ((v k 72 256) ≠ 3) → False := allVals (v k 72 256)

private theorem l247 (k : Nat) : ((v k 72 256) = 0) → ((v k 72 256) = 1) → False := distinct01 (v k 72 256)

private theorem l253 (k : Nat) : ((v k 72 257) ≠ 0) → ((v k 72 257) ≠ 1) → ((v k 72 257) ≠ 2) → ((v k 72 257) ≠ 3) → False := allVals (v k 72 257)

private theorem l260 (k : Nat) : ((v k 72 258) ≠ 0) → ((v k 72 258) ≠ 1) → ((v k 72 258) ≠ 2) → ((v k 72 258) ≠ 3) → False := allVals (v k 72 258)

private theorem l267 (k : Nat) : ((v k 72 259) ≠ 0) → ((v k 72 259) ≠ 1) → ((v k 72 259) ≠ 2) → ((v k 72 259) ≠ 3) → False := allVals (v k 72 259)

private theorem l359 (k : Nat) : ((v k 108 382) = 0) → ((v k 108 382) = 1) → False := distinct01 (v k 108 382)

private theorem l362 (k : Nat) : ((v k 108 382) = 1) → ((v k 108 382) = 2) → False := distinct12 (v k 108 382)

private theorem l365 (k : Nat) : ((v k 108 383) ≠ 0) → ((v k 108 383) ≠ 1) → ((v k 108 383) ≠ 2) → ((v k 108 383) ≠ 3) → False := allVals (v k 108 383)

private theorem l373 (k : Nat) : ((v k 108 384) = 0) → ((v k 108 384) = 1) → False := distinct01 (v k 108 384)

private theorem l379 (k : Nat) : ((v k 108 385) ≠ 0) → ((v k 108 385) ≠ 1) → ((v k 108 385) ≠ 2) → ((v k 108 385) ≠ 3) → False := allVals (v k 108 385)

private theorem l386 (k : Nat) : ((v k 108 386) ≠ 0) → ((v k 108 386) ≠ 1) → ((v k 108 386) ≠ 2) → ((v k 108 386) ≠ 3) → False := allVals (v k 108 386)

private theorem l393 (k : Nat) : ((v k 108 387) ≠ 0) → ((v k 108 387) ≠ 1) → ((v k 108 387) ≠ 2) → ((v k 108 387) ≠ 3) → False := allVals (v k 108 387)

private theorem l400 (k : Nat) : ((v k 108 388) ≠ 0) → ((v k 108 388) ≠ 1) → ((v k 108 388) ≠ 2) → ((v k 108 388) ≠ 3) → False := allVals (v k 108 388)

private theorem l407 (k : Nat) : ((v k 108 389) ≠ 0) → ((v k 108 389) ≠ 1) → ((v k 108 389) ≠ 2) → ((v k 108 389) ≠ 3) → False := allVals (v k 108 389)

private theorem l421 (k : Nat) : ((v k 108 391) ≠ 0) → ((v k 108 391) ≠ 1) → ((v k 108 391) ≠ 2) → ((v k 108 391) ≠ 3) → False := allVals (v k 108 391)

private theorem l428 (k : Nat) : ((v k 108 392) ≠ 0) → ((v k 108 392) ≠ 1) → ((v k 108 392) ≠ 2) → ((v k 108 392) ≠ 3) → False := allVals (v k 108 392)

private theorem l435 (k : Nat) : ((v k 108 393) ≠ 0) → ((v k 108 393) ≠ 1) → ((v k 108 393) ≠ 2) → ((v k 108 393) ≠ 3) → False := allVals (v k 108 393)

private theorem l456 (k : Nat) : ((v k 144 508) ≠ 0) → ((v k 144 508) ≠ 1) → ((v k 144 508) ≠ 2) → ((v k 144 508) ≠ 3) → False := allVals (v k 144 508)

private theorem l457 (k : Nat) : ((v k 144 508) = 0) → ((v k 144 508) = 1) → False := distinct01 (v k 144 508)

private theorem l463 (k : Nat) : ((v k 144 509) ≠ 0) → ((v k 144 509) ≠ 1) → ((v k 144 509) ≠ 2) → ((v k 144 509) ≠ 3) → False := allVals (v k 144 509)

private theorem l464 (k : Nat) : ((v k 144 509) = 0) → ((v k 144 509) = 1) → False := distinct01 (v k 144 509)

private theorem l470 (k : Nat) : ((v k 144 510) ≠ 0) → ((v k 144 510) ≠ 1) → ((v k 144 510) ≠ 2) → ((v k 144 510) ≠ 3) → False := allVals (v k 144 510)

private theorem l505 (k : Nat) : ((v k 144 517) ≠ 0) → ((v k 144 517) ≠ 1) → ((v k 144 517) ≠ 2) → ((v k 144 517) ≠ 3) → False := allVals (v k 144 517)

private theorem l512 (k : Nat) : ((v k 144 518) ≠ 0) → ((v k 144 518) ≠ 1) → ((v k 144 518) ≠ 2) → ((v k 144 518) ≠ 3) → False := allVals (v k 144 518)

private theorem l521 (k : Nat) : ((v k 144 519) = 0) → ((v k 144 519) = 2) → False := distinct02 (v k 144 519)

private theorem l541 (k : Nat) : ((v k 144 522) = 0) → ((v k 144 522) = 1) → False := distinct01 (v k 144 522)

private theorem l547 (k : Nat) : ((v k 144 523) ≠ 0) → ((v k 144 523) ≠ 1) → ((v k 144 523) ≠ 2) → ((v k 144 523) ≠ 3) → False := allVals (v k 144 523)

private theorem l576 (k : Nat) : ((v k 162 576) = 0) → ((v k 162 576) = 1) → False := distinct01 (v k 162 576)

private theorem l577 (k : Nat) : ((v k 162 576) = 0) → ((v k 162 576) = 2) → False := distinct02 (v k 162 576)

private theorem l582 (k : Nat) : ((v k 162 577) ≠ 0) → ((v k 162 577) ≠ 1) → ((v k 162 577) ≠ 2) → ((v k 162 577) ≠ 3) → False := allVals (v k 162 577)

private theorem l596 (k : Nat) : ((v k 162 579) ≠ 0) → ((v k 162 579) ≠ 1) → ((v k 162 579) ≠ 2) → ((v k 162 579) ≠ 3) → False := allVals (v k 162 579)

private theorem l610 (k : Nat) : ((v k 162 581) ≠ 0) → ((v k 162 581) ≠ 1) → ((v k 162 581) ≠ 2) → ((v k 162 581) ≠ 3) → False := allVals (v k 162 581)

private theorem l624 (k : Nat) : ((v k 162 583) ≠ 0) → ((v k 162 583) ≠ 1) → ((v k 162 583) ≠ 2) → ((v k 162 583) ≠ 3) → False := allVals (v k 162 583)

private theorem l635 (k : Nat) : ((v k 162 584) = 1) → ((v k 162 584) = 2) → False := distinct12 (v k 162 584)

private theorem l638 (k : Nat) : ((v k 162 585) ≠ 0) → ((v k 162 585) ≠ 1) → ((v k 162 585) ≠ 2) → ((v k 162 585) ≠ 3) → False := allVals (v k 162 585)

private theorem l647 (k : Nat) : ((v k 162 586) = 0) → ((v k 162 586) = 2) → False := distinct02 (v k 162 586)

private theorem l652 (k : Nat) : ((v k 162 587) ≠ 0) → ((v k 162 587) ≠ 1) → ((v k 162 587) ≠ 2) → ((v k 162 587) ≠ 3) → False := allVals (v k 162 587)

private theorem l687 (k : Nat) : ((v k 216 760) ≠ 0) → ((v k 216 760) ≠ 1) → ((v k 216 760) ≠ 2) → ((v k 216 760) ≠ 3) → False := allVals (v k 216 760)

private theorem l689 (k : Nat) : ((v k 216 760) = 0) → ((v k 216 760) = 2) → False := distinct02 (v k 216 760)

private theorem l694 (k : Nat) : ((v k 216 761) ≠ 0) → ((v k 216 761) ≠ 1) → ((v k 216 761) ≠ 2) → ((v k 216 761) ≠ 3) → False := allVals (v k 216 761)

private theorem l701 (k : Nat) : ((v k 216 762) ≠ 0) → ((v k 216 762) ≠ 1) → ((v k 216 762) ≠ 2) → ((v k 216 762) ≠ 3) → False := allVals (v k 216 762)

private theorem l702 (k : Nat) : ((v k 216 762) = 0) → ((v k 216 762) = 1) → False := distinct01 (v k 216 762)

private theorem l708 (k : Nat) : ((v k 216 763) ≠ 0) → ((v k 216 763) ≠ 1) → ((v k 216 763) ≠ 2) → ((v k 216 763) ≠ 3) → False := allVals (v k 216 763)

private theorem l715 (k : Nat) : ((v k 216 764) ≠ 0) → ((v k 216 764) ≠ 1) → ((v k 216 764) ≠ 2) → ((v k 216 764) ≠ 3) → False := allVals (v k 216 764)

private theorem l722 (k : Nat) : ((v k 216 765) ≠ 0) → ((v k 216 765) ≠ 1) → ((v k 216 765) ≠ 2) → ((v k 216 765) ≠ 3) → False := allVals (v k 216 765)

private theorem l730 (k : Nat) : ((v k 216 766) = 0) → ((v k 216 766) = 1) → False := distinct01 (v k 216 766)

private theorem l736 (k : Nat) : ((v k 216 767) ≠ 0) → ((v k 216 767) ≠ 1) → ((v k 216 767) ≠ 2) → ((v k 216 767) ≠ 3) → False := allVals (v k 216 767)

private theorem l750 (k : Nat) : ((v k 216 769) ≠ 0) → ((v k 216 769) ≠ 1) → ((v k 216 769) ≠ 2) → ((v k 216 769) ≠ 3) → False := allVals (v k 216 769)

private theorem l757 (k : Nat) : ((v k 216 770) ≠ 0) → ((v k 216 770) ≠ 1) → ((v k 216 770) ≠ 2) → ((v k 216 770) ≠ 3) → False := allVals (v k 216 770)

private theorem l771 (k : Nat) : ((v k 216 772) ≠ 0) → ((v k 216 772) ≠ 1) → ((v k 216 772) ≠ 2) → ((v k 216 772) ≠ 3) → False := allVals (v k 216 772)

private theorem l787 (k : Nat) : ((v k 216 774) = 0) → ((v k 216 774) = 2) → False := distinct02 (v k 216 774)

private theorem l792 (k : Nat) : ((v k 216 775) ≠ 0) → ((v k 216 775) ≠ 1) → ((v k 216 775) ≠ 2) → ((v k 216 775) ≠ 3) → False := allVals (v k 216 775)

private theorem l806 (k : Nat) : ((v k 216 777) ≠ 0) → ((v k 216 777) ≠ 1) → ((v k 216 777) ≠ 2) → ((v k 216 777) ≠ 3) → False := allVals (v k 216 777)

private theorem l810 (k : Nat) : ((v k 216 777) = 1) → ((v k 216 777) = 2) → False := distinct12 (v k 216 777)

private theorem l813 (k : Nat) : ((v k 216 778) ≠ 0) → ((v k 216 778) ≠ 1) → ((v k 216 778) ≠ 2) → ((v k 216 778) ≠ 3) → False := allVals (v k 216 778)

private theorem l814 (k : Nat) : ((v k 216 778) = 0) → ((v k 216 778) = 1) → False := distinct01 (v k 216 778)

private theorem l820 (k : Nat) : ((v k 216 779) ≠ 0) → ((v k 216 779) ≠ 1) → ((v k 216 779) ≠ 2) → ((v k 216 779) ≠ 3) → False := allVals (v k 216 779)

private theorem l824 (k : Nat) : ((v k 216 779) = 1) → ((v k 216 779) = 2) → False := distinct12 (v k 216 779)

private theorem l834 (k : Nat) : ((v k 216 781) ≠ 0) → ((v k 216 781) ≠ 1) → ((v k 216 781) ≠ 2) → ((v k 216 781) ≠ 3) → False := allVals (v k 216 781)

private theorem l841 (k : Nat) : ((v k 216 782) ≠ 0) → ((v k 216 782) ≠ 1) → ((v k 216 782) ≠ 2) → ((v k 216 782) ≠ 3) → False := allVals (v k 216 782)

private theorem l855 (k : Nat) : ((v k 216 784) ≠ 0) → ((v k 216 784) ≠ 1) → ((v k 216 784) ≠ 2) → ((v k 216 784) ≠ 3) → False := allVals (v k 216 784)

private theorem l862 (k : Nat) : ((v k 216 785) ≠ 0) → ((v k 216 785) ≠ 1) → ((v k 216 785) ≠ 2) → ((v k 216 785) ≠ 3) → False := allVals (v k 216 785)

private theorem l863 (k : Nat) : ((v k 216 785) = 0) → ((v k 216 785) = 1) → False := distinct01 (v k 216 785)

private theorem l864 (k : Nat) : ((v k 216 785) = 0) → ((v k 216 785) = 2) → False := distinct02 (v k 216 785)

private theorem l869 (k : Nat) : ((v k 216 786) ≠ 0) → ((v k 216 786) ≠ 1) → ((v k 216 786) ≠ 2) → ((v k 216 786) ≠ 3) → False := allVals (v k 216 786)

private theorem l876 (k : Nat) : ((v k 216 787) ≠ 0) → ((v k 216 787) ≠ 1) → ((v k 216 787) ≠ 2) → ((v k 216 787) ≠ 3) → False := allVals (v k 216 787)

private theorem l897 (k : Nat) : ((v k 324 1147) ≠ 0) → ((v k 324 1147) ≠ 1) → ((v k 324 1147) ≠ 2) → ((v k 324 1147) ≠ 3) → False := allVals (v k 324 1147)

private theorem l912 (k : Nat) : ((v k 324 1152) = 0) → ((v k 324 1152) = 1) → False := distinct01 (v k 324 1152)

private theorem l918 (k : Nat) : ((v k 324 1153) ≠ 0) → ((v k 324 1153) ≠ 1) → ((v k 324 1153) ≠ 2) → ((v k 324 1153) ≠ 3) → False := allVals (v k 324 1153)

private theorem l940 (k : Nat) : ((v k 324 1156) = 0) → ((v k 324 1156) = 1) → False := distinct01 (v k 324 1156)

private theorem l941 (k : Nat) : ((v k 324 1156) = 0) → ((v k 324 1156) = 2) → False := distinct02 (v k 324 1156)

private theorem l946 (k : Nat) : ((v k 324 1157) ≠ 0) → ((v k 324 1157) ≠ 1) → ((v k 324 1157) ≠ 2) → ((v k 324 1157) ≠ 3) → False := allVals (v k 324 1157)

private theorem l957 (k : Nat) : ((v k 324 1158) = 1) → ((v k 324 1158) = 2) → False := distinct12 (v k 324 1158)

private theorem l974 (k : Nat) : ((v k 324 1165) ≠ 0) → ((v k 324 1165) ≠ 1) → ((v k 324 1165) ≠ 2) → ((v k 324 1165) ≠ 3) → False := allVals (v k 324 1165)

private theorem l982 (k : Nat) : ((v k 324 1166) = 0) → ((v k 324 1166) = 1) → False := distinct01 (v k 324 1166)

private theorem l988 (k : Nat) : ((v k 324 1167) ≠ 0) → ((v k 324 1167) ≠ 1) → ((v k 324 1167) ≠ 2) → ((v k 324 1167) ≠ 3) → False := allVals (v k 324 1167)

private theorem l1010 (k : Nat) : ((v k 324 1170) = 0) → ((v k 324 1170) = 1) → False := distinct01 (v k 324 1170)

private theorem l1016 (k : Nat) : ((v k 324 1171) ≠ 0) → ((v k 324 1171) ≠ 1) → ((v k 324 1171) ≠ 2) → ((v k 324 1171) ≠ 3) → False := allVals (v k 324 1171)

private theorem l1044 (k : Nat) : ((v k 324 1175) ≠ 0) → ((v k 324 1175) ≠ 1) → ((v k 324 1175) ≠ 2) → ((v k 324 1175) ≠ 3) → False := allVals (v k 324 1175)

private theorem l1058 (k : Nat) : ((v k 324 1177) ≠ 0) → ((v k 324 1177) ≠ 1) → ((v k 324 1177) ≠ 2) → ((v k 324 1177) ≠ 3) → False := allVals (v k 324 1177)

private theorem l1072 (k : Nat) : ((v k 324 1179) ≠ 0) → ((v k 324 1179) ≠ 1) → ((v k 324 1179) ≠ 2) → ((v k 324 1179) ≠ 3) → False := allVals (v k 324 1179)

private theorem l1095 (k : Nat) : ((v k 432 1524) = 0) → ((v k 432 1524) = 2) → False := distinct02 (v k 432 1524)

private theorem l1100 (k : Nat) : ((v k 432 1525) ≠ 0) → ((v k 432 1525) ≠ 1) → ((v k 432 1525) ≠ 2) → ((v k 432 1525) ≠ 3) → False := allVals (v k 432 1525)

private theorem l1107 (k : Nat) : ((v k 432 1526) ≠ 0) → ((v k 432 1526) ≠ 1) → ((v k 432 1526) ≠ 2) → ((v k 432 1526) ≠ 3) → False := allVals (v k 432 1526)

private theorem l1109 (k : Nat) : ((v k 432 1526) = 0) → ((v k 432 1526) = 2) → False := distinct02 (v k 432 1526)

private theorem l1111 (k : Nat) : ((v k 432 1526) = 1) → ((v k 432 1526) = 2) → False := distinct12 (v k 432 1526)

private theorem l1114 (k : Nat) : ((v k 432 1527) ≠ 0) → ((v k 432 1527) ≠ 1) → ((v k 432 1527) ≠ 2) → ((v k 432 1527) ≠ 3) → False := allVals (v k 432 1527)

private theorem l1122 (k : Nat) : ((v k 432 1528) = 0) → ((v k 432 1528) = 1) → False := distinct01 (v k 432 1528)

private theorem l1128 (k : Nat) : ((v k 432 1529) ≠ 0) → ((v k 432 1529) ≠ 1) → ((v k 432 1529) ≠ 2) → ((v k 432 1529) ≠ 3) → False := allVals (v k 432 1529)

private theorem l1135 (k : Nat) : ((v k 432 1530) ≠ 0) → ((v k 432 1530) ≠ 1) → ((v k 432 1530) ≠ 2) → ((v k 432 1530) ≠ 3) → False := allVals (v k 432 1530)

private theorem l1144 (k : Nat) : ((v k 432 1539) = 0) → ((v k 432 1539) = 2) → False := distinct02 (v k 432 1539)

private theorem l1149 (k : Nat) : ((v k 432 1540) ≠ 0) → ((v k 432 1540) ≠ 1) → ((v k 432 1540) ≠ 2) → ((v k 432 1540) ≠ 3) → False := allVals (v k 432 1540)

private theorem l1163 (k : Nat) : ((v k 432 1542) ≠ 0) → ((v k 432 1542) ≠ 1) → ((v k 432 1542) ≠ 2) → ((v k 432 1542) ≠ 3) → False := allVals (v k 432 1542)

private theorem l1170 (k : Nat) : ((v k 432 1543) ≠ 0) → ((v k 432 1543) ≠ 1) → ((v k 432 1543) ≠ 2) → ((v k 432 1543) ≠ 3) → False := allVals (v k 432 1543)

private theorem l1177 (k : Nat) : ((v k 432 1544) ≠ 0) → ((v k 432 1544) ≠ 1) → ((v k 432 1544) ≠ 2) → ((v k 432 1544) ≠ 3) → False := allVals (v k 432 1544)

private theorem l1198 (k : Nat) : ((v k 432 1552) ≠ 0) → ((v k 432 1552) ≠ 1) → ((v k 432 1552) ≠ 2) → ((v k 432 1552) ≠ 3) → False := allVals (v k 432 1552)

private theorem l1212 (k : Nat) : ((v k 432 1554) ≠ 0) → ((v k 432 1554) ≠ 1) → ((v k 432 1554) ≠ 2) → ((v k 432 1554) ≠ 3) → False := allVals (v k 432 1554)

private theorem l1213 (k : Nat) : ((v k 432 1554) = 0) → ((v k 432 1554) = 1) → False := distinct01 (v k 432 1554)

private theorem l1219 (k : Nat) : ((v k 432 1555) ≠ 0) → ((v k 432 1555) ≠ 1) → ((v k 432 1555) ≠ 2) → ((v k 432 1555) ≠ 3) → False := allVals (v k 432 1555)

private theorem l1226 (k : Nat) : ((v k 432 1556) ≠ 0) → ((v k 432 1556) ≠ 1) → ((v k 432 1556) ≠ 2) → ((v k 432 1556) ≠ 3) → False := allVals (v k 432 1556)

private theorem l1230 (k : Nat) : ((v k 432 1556) = 1) → ((v k 432 1556) = 2) → False := distinct12 (v k 432 1556)

private theorem l1233 (k : Nat) : ((v k 432 1557) ≠ 0) → ((v k 432 1557) ≠ 1) → ((v k 432 1557) ≠ 2) → ((v k 432 1557) ≠ 3) → False := allVals (v k 432 1557)

private theorem l1235 (k : Nat) : ((v k 432 1557) = 0) → ((v k 432 1557) = 2) → False := distinct02 (v k 432 1557)

private theorem l1240 (k : Nat) : ((v k 432 1558) ≠ 0) → ((v k 432 1558) ≠ 1) → ((v k 432 1558) ≠ 2) → ((v k 432 1558) ≠ 3) → False := allVals (v k 432 1558)

private theorem l1247 (k : Nat) : ((v k 432 1559) ≠ 0) → ((v k 432 1559) ≠ 1) → ((v k 432 1559) ≠ 2) → ((v k 432 1559) ≠ 3) → False := allVals (v k 432 1559)

private theorem l1268 (k : Nat) : ((v k 432 1562) ≠ 0) → ((v k 432 1562) ≠ 1) → ((v k 432 1562) ≠ 2) → ((v k 432 1562) ≠ 3) → False := allVals (v k 432 1562)

private theorem l1275 (k : Nat) : ((v k 432 1563) ≠ 0) → ((v k 432 1563) ≠ 1) → ((v k 432 1563) ≠ 2) → ((v k 432 1563) ≠ 3) → False := allVals (v k 432 1563)

private theorem l1282 (k : Nat) : ((v k 432 1564) ≠ 0) → ((v k 432 1564) ≠ 1) → ((v k 432 1564) ≠ 2) → ((v k 432 1564) ≠ 3) → False := allVals (v k 432 1564)

private theorem l1297 (k : Nat) : ((v k 432 1566) = 0) → ((v k 432 1566) = 1) → False := distinct01 (v k 432 1566)

private theorem l1303 (k : Nat) : ((v k 432 1567) ≠ 0) → ((v k 432 1567) ≠ 1) → ((v k 432 1567) ≠ 2) → ((v k 432 1567) ≠ 3) → False := allVals (v k 432 1567)

private theorem l1310 (k : Nat) : ((v k 432 1568) ≠ 0) → ((v k 432 1568) ≠ 1) → ((v k 432 1568) ≠ 2) → ((v k 432 1568) ≠ 3) → False := allVals (v k 432 1568)

private theorem l1317 (k : Nat) : ((v k 432 1569) ≠ 0) → ((v k 432 1569) ≠ 1) → ((v k 432 1569) ≠ 2) → ((v k 432 1569) ≠ 3) → False := allVals (v k 432 1569)

private theorem l1321 (k : Nat) : ((v k 432 1569) = 1) → ((v k 432 1569) = 2) → False := distinct12 (v k 432 1569)

private theorem l1324 (k : Nat) : ((v k 432 1570) ≠ 0) → ((v k 432 1570) ≠ 1) → ((v k 432 1570) ≠ 2) → ((v k 432 1570) ≠ 3) → False := allVals (v k 432 1570)

private theorem l1339 (k : Nat) : ((v k 432 1572) = 0) → ((v k 432 1572) = 1) → False := distinct01 (v k 432 1572)

private theorem l1340 (k : Nat) : ((v k 432 1572) = 0) → ((v k 432 1572) = 2) → False := distinct02 (v k 432 1572)

private theorem l1345 (k : Nat) : ((v k 432 1573) ≠ 0) → ((v k 432 1573) ≠ 1) → ((v k 432 1573) ≠ 2) → ((v k 432 1573) ≠ 3) → False := allVals (v k 432 1573)

private theorem l1352 (k : Nat) : ((v k 432 1574) ≠ 0) → ((v k 432 1574) ≠ 1) → ((v k 432 1574) ≠ 2) → ((v k 432 1574) ≠ 3) → False := allVals (v k 432 1574)

private theorem l1373 (k : Nat) : ((v k 648 2295) ≠ 0) → ((v k 648 2295) ≠ 1) → ((v k 648 2295) ≠ 2) → ((v k 648 2295) ≠ 3) → False := allVals (v k 648 2295)

private theorem l1394 (k : Nat) : ((v k 648 2308) ≠ 0) → ((v k 648 2308) ≠ 1) → ((v k 648 2308) ≠ 2) → ((v k 648 2308) ≠ 3) → False := allVals (v k 648 2308)

private theorem l1408 (k : Nat) : ((v k 648 2310) ≠ 0) → ((v k 648 2310) ≠ 1) → ((v k 648 2310) ≠ 2) → ((v k 648 2310) ≠ 3) → False := allVals (v k 648 2310)

private theorem l1429 (k : Nat) : ((v k 648 2313) ≠ 0) → ((v k 648 2313) ≠ 1) → ((v k 648 2313) ≠ 2) → ((v k 648 2313) ≠ 3) → False := allVals (v k 648 2313)

private theorem l1437 (k : Nat) : ((v k 648 2314) = 0) → ((v k 648 2314) = 1) → False := distinct01 (v k 648 2314)

private theorem l1438 (k : Nat) : ((v k 648 2314) = 0) → ((v k 648 2314) = 2) → False := distinct02 (v k 648 2314)

private theorem l1443 (k : Nat) : ((v k 648 2315) ≠ 0) → ((v k 648 2315) ≠ 1) → ((v k 648 2315) ≠ 2) → ((v k 648 2315) ≠ 3) → False := allVals (v k 648 2315)

private theorem l1450 (k : Nat) : ((v k 648 2316) ≠ 0) → ((v k 648 2316) ≠ 1) → ((v k 648 2316) ≠ 2) → ((v k 648 2316) ≠ 3) → False := allVals (v k 648 2316)

private theorem l1465 (k : Nat) : ((v k 648 2330) = 0) → ((v k 648 2330) = 1) → False := distinct01 (v k 648 2330)

private theorem l1466 (k : Nat) : ((v k 648 2330) = 0) → ((v k 648 2330) = 2) → False := distinct02 (v k 648 2330)

private theorem l1471 (k : Nat) : ((v k 648 2331) ≠ 0) → ((v k 648 2331) ≠ 1) → ((v k 648 2331) ≠ 2) → ((v k 648 2331) ≠ 3) → False := allVals (v k 648 2331)

private theorem l1478 (k : Nat) : ((v k 648 2332) ≠ 0) → ((v k 648 2332) ≠ 1) → ((v k 648 2332) ≠ 2) → ((v k 648 2332) ≠ 3) → False := allVals (v k 648 2332)

private theorem l1479 (k : Nat) : ((v k 648 2332) = 0) → ((v k 648 2332) = 1) → False := distinct01 (v k 648 2332)

private theorem l1480 (k : Nat) : ((v k 648 2332) = 0) → ((v k 648 2332) = 2) → False := distinct02 (v k 648 2332)

private theorem l1485 (k : Nat) : ((v k 648 2333) ≠ 0) → ((v k 648 2333) ≠ 1) → ((v k 648 2333) ≠ 2) → ((v k 648 2333) ≠ 3) → False := allVals (v k 648 2333)

private theorem l1492 (k : Nat) : ((v k 648 2334) ≠ 0) → ((v k 648 2334) ≠ 1) → ((v k 648 2334) ≠ 2) → ((v k 648 2334) ≠ 3) → False := allVals (v k 648 2334)

private theorem l1499 (k : Nat) : ((v k 648 2335) ≠ 0) → ((v k 648 2335) ≠ 1) → ((v k 648 2335) ≠ 2) → ((v k 648 2335) ≠ 3) → False := allVals (v k 648 2335)

private theorem l1513 (k : Nat) : ((v k 648 2337) ≠ 0) → ((v k 648 2337) ≠ 1) → ((v k 648 2337) ≠ 2) → ((v k 648 2337) ≠ 3) → False := allVals (v k 648 2337)

private theorem l1534 (k : Nat) : ((v k 648 2344) ≠ 0) → ((v k 648 2344) ≠ 1) → ((v k 648 2344) ≠ 2) → ((v k 648 2344) ≠ 3) → False := allVals (v k 648 2344)

private theorem l1541 (k : Nat) : ((v k 648 2345) ≠ 0) → ((v k 648 2345) ≠ 1) → ((v k 648 2345) ≠ 2) → ((v k 648 2345) ≠ 3) → False := allVals (v k 648 2345)

private theorem l1548 (k : Nat) : ((v k 648 2346) ≠ 0) → ((v k 648 2346) ≠ 1) → ((v k 648 2346) ≠ 2) → ((v k 648 2346) ≠ 3) → False := allVals (v k 648 2346)

private theorem l1569 (k : Nat) : ((v k 648 2351) ≠ 0) → ((v k 648 2351) ≠ 1) → ((v k 648 2351) ≠ 2) → ((v k 648 2351) ≠ 3) → False := allVals (v k 648 2351)

private theorem l1578 (k : Nat) : ((v k 648 2352) = 0) → ((v k 648 2352) = 2) → False := distinct02 (v k 648 2352)

private theorem l1583 (k : Nat) : ((v k 648 2353) ≠ 0) → ((v k 648 2353) ≠ 1) → ((v k 648 2353) ≠ 2) → ((v k 648 2353) ≠ 3) → False := allVals (v k 648 2353)

private theorem l1590 (k : Nat) : ((v k 648 2354) ≠ 0) → ((v k 648 2354) ≠ 1) → ((v k 648 2354) ≠ 2) → ((v k 648 2354) ≠ 3) → False := allVals (v k 648 2354)

private theorem l1591 (k : Nat) : ((v k 648 2354) = 0) → ((v k 648 2354) = 1) → False := distinct01 (v k 648 2354)

private theorem l1597 (k : Nat) : ((v k 648 2355) ≠ 0) → ((v k 648 2355) ≠ 1) → ((v k 648 2355) ≠ 2) → ((v k 648 2355) ≠ 3) → False := allVals (v k 648 2355)

private theorem l1613 (k : Nat) : ((v k 648 2358) = 0) → ((v k 648 2358) = 2) → False := distinct02 (v k 648 2358)

private theorem l1618 (k : Nat) : ((v k 648 2359) ≠ 0) → ((v k 648 2359) ≠ 1) → ((v k 648 2359) ≠ 2) → ((v k 648 2359) ≠ 3) → False := allVals (v k 648 2359)

private theorem l1632 (k : Nat) : ((v k 648 2361) ≠ 0) → ((v k 648 2361) ≠ 1) → ((v k 648 2361) ≠ 2) → ((v k 648 2361) ≠ 3) → False := allVals (v k 648 2361)

private theorem l1653 (k : Nat) : ((v k 1296 4588) ≠ 0) → ((v k 1296 4588) ≠ 1) → ((v k 1296 4588) ≠ 2) → ((v k 1296 4588) ≠ 3) → False := allVals (v k 1296 4588)

private theorem l1655 (k : Nat) : ((v k 1296 4588) = 0) → ((v k 1296 4588) = 2) → False := distinct02 (v k 1296 4588)

private theorem l1660 (k : Nat) : ((v k 1296 4589) ≠ 0) → ((v k 1296 4589) ≠ 1) → ((v k 1296 4589) ≠ 2) → ((v k 1296 4589) ≠ 3) → False := allVals (v k 1296 4589)

private theorem l1667 (k : Nat) : ((v k 1296 4590) ≠ 0) → ((v k 1296 4590) ≠ 1) → ((v k 1296 4590) ≠ 2) → ((v k 1296 4590) ≠ 3) → False := allVals (v k 1296 4590)

private theorem l1688 (k : Nat) : ((v k 1296 4618) ≠ 0) → ((v k 1296 4618) ≠ 1) → ((v k 1296 4618) ≠ 2) → ((v k 1296 4618) ≠ 3) → False := allVals (v k 1296 4618)

private theorem l1690 (k : Nat) : ((v k 1296 4618) = 0) → ((v k 1296 4618) = 2) → False := distinct02 (v k 1296 4618)

private theorem l1695 (k : Nat) : ((v k 1296 4619) ≠ 0) → ((v k 1296 4619) ≠ 1) → ((v k 1296 4619) ≠ 2) → ((v k 1296 4619) ≠ 3) → False := allVals (v k 1296 4619)

private theorem l1702 (k : Nat) : ((v k 1296 4620) ≠ 0) → ((v k 1296 4620) ≠ 1) → ((v k 1296 4620) ≠ 2) → ((v k 1296 4620) ≠ 3) → False := allVals (v k 1296 4620)

private theorem l1718 (k : Nat) : ((v k 1296 4630) = 0) → ((v k 1296 4630) = 2) → False := distinct02 (v k 1296 4630)

private theorem l1723 (k : Nat) : ((v k 1296 4631) ≠ 0) → ((v k 1296 4631) ≠ 1) → ((v k 1296 4631) ≠ 2) → ((v k 1296 4631) ≠ 3) → False := allVals (v k 1296 4631)

private theorem l1730 (k : Nat) : ((v k 1296 4632) ≠ 0) → ((v k 1296 4632) ≠ 1) → ((v k 1296 4632) ≠ 2) → ((v k 1296 4632) ≠ 3) → False := allVals (v k 1296 4632)

private theorem l1751 (k : Nat) : ((v k 1296 4666) ≠ 0) → ((v k 1296 4666) ≠ 1) → ((v k 1296 4666) ≠ 2) → ((v k 1296 4666) ≠ 3) → False := allVals (v k 1296 4666)

private theorem l1753 (k : Nat) : ((v k 1296 4666) = 0) → ((v k 1296 4666) = 2) → False := distinct02 (v k 1296 4666)

private theorem l1758 (k : Nat) : ((v k 1296 4667) ≠ 0) → ((v k 1296 4667) ≠ 1) → ((v k 1296 4667) ≠ 2) → ((v k 1296 4667) ≠ 3) → False := allVals (v k 1296 4667)

private theorem l1765 (k : Nat) : ((v k 1296 4668) ≠ 0) → ((v k 1296 4668) ≠ 1) → ((v k 1296 4668) ≠ 2) → ((v k 1296 4668) ≠ 3) → False := allVals (v k 1296 4668)

private theorem l1786 (k : Nat) : ((v k 1296 4672) ≠ 0) → ((v k 1296 4672) ≠ 1) → ((v k 1296 4672) ≠ 2) → ((v k 1296 4672) ≠ 3) → False := allVals (v k 1296 4672)

private theorem l1788 (k : Nat) : ((v k 1296 4672) = 0) → ((v k 1296 4672) = 2) → False := distinct02 (v k 1296 4672)

private theorem l1793 (k : Nat) : ((v k 1296 4673) ≠ 0) → ((v k 1296 4673) ≠ 1) → ((v k 1296 4673) ≠ 2) → ((v k 1296 4673) ≠ 3) → False := allVals (v k 1296 4673)

private theorem l1800 (k : Nat) : ((v k 1296 4674) ≠ 0) → ((v k 1296 4674) ≠ 1) → ((v k 1296 4674) ≠ 2) → ((v k 1296 4674) ≠ 3) → False := allVals (v k 1296 4674)

private theorem l1821 (k : Nat) : ((v k 1296 4690) ≠ 0) → ((v k 1296 4690) ≠ 1) → ((v k 1296 4690) ≠ 2) → ((v k 1296 4690) ≠ 3) → False := allVals (v k 1296 4690)

private theorem l1823 (k : Nat) : ((v k 1296 4690) = 0) → ((v k 1296 4690) = 2) → False := distinct02 (v k 1296 4690)

private theorem l1828 (k : Nat) : ((v k 1296 4691) ≠ 0) → ((v k 1296 4691) ≠ 1) → ((v k 1296 4691) ≠ 2) → ((v k 1296 4691) ≠ 3) → False := allVals (v k 1296 4691)

private theorem l1835 (k : Nat) : ((v k 1296 4692) ≠ 0) → ((v k 1296 4692) ≠ 1) → ((v k 1296 4692) ≠ 2) → ((v k 1296 4692) ≠ 3) → False := allVals (v k 1296 4692)

private theorem l1856 (k : Nat) : ((v k 1296 4707) ≠ 0) → ((v k 1296 4707) ≠ 1) → ((v k 1296 4707) ≠ 2) → ((v k 1296 4707) ≠ 3) → False := allVals (v k 1296 4707)

private theorem l1859 (k : Nat) : ((v k 1296 4707) = 0) → ((v k 1296 4707) = 3) → False := distinct03 (v k 1296 4707)

private theorem l1861 (k : Nat) : ((v k 1296 4707) = 1) → ((v k 1296 4707) = 3) → False := distinct13 (v k 1296 4707)

private theorem l1863 (k : Nat) : ((v k 1296 4708) ≠ 0) → ((v k 1296 4708) ≠ 1) → ((v k 1296 4708) ≠ 2) → ((v k 1296 4708) ≠ 3) → False := allVals (v k 1296 4708)

private theorem l1865 (k : Nat) : ((v k 1296 4708) = 0) → ((v k 1296 4708) = 2) → False := distinct02 (v k 1296 4708)

private theorem l1870 (k : Nat) : ((v k 1296 4709) ≠ 0) → ((v k 1296 4709) ≠ 1) → ((v k 1296 4709) ≠ 2) → ((v k 1296 4709) ≠ 3) → False := allVals (v k 1296 4709)

private theorem l1877 (k : Nat) : ((v k 1296 4710) ≠ 0) → ((v k 1296 4710) ≠ 1) → ((v k 1296 4710) ≠ 2) → ((v k 1296 4710) ≠ 3) → False := allVals (v k 1296 4710)

private theorem l1898 (k : Nat) : ((v k 1296 4720) ≠ 0) → ((v k 1296 4720) ≠ 1) → ((v k 1296 4720) ≠ 2) → ((v k 1296 4720) ≠ 3) → False := allVals (v k 1296 4720)

private theorem l1900 (k : Nat) : ((v k 1296 4720) = 0) → ((v k 1296 4720) = 2) → False := distinct02 (v k 1296 4720)

private theorem l1905 (k : Nat) : ((v k 1296 4721) ≠ 0) → ((v k 1296 4721) ≠ 1) → ((v k 1296 4721) ≠ 2) → ((v k 1296 4721) ≠ 3) → False := allVals (v k 1296 4721)

private theorem l1912 (k : Nat) : ((v k 1296 4722) ≠ 0) → ((v k 1296 4722) ≠ 1) → ((v k 1296 4722) ≠ 2) → ((v k 1296 4722) ≠ 3) → False := allVals (v k 1296 4722)

private theorem l1921 (k : Nat) : ((v k 18 65) = 1) → ((v k 18 64) ≠ 0) → False := money10 (v k 18 64) (eqAt k 3 64)

private theorem l1923 (k : Nat) : ((v k 18 65) = 2) → ((v k 18 64) ≠ 0) → False := money20 (v k 18 64) (eqAt k 3 64)

private theorem l1926 (k : Nat) : ((v k 18 65) = 3) → ((v k 18 64) ≠ 0) → False := money30 (v k 18 64) (eqAt k 3 64)

private theorem l1931 (k : Nat) : ((v k 24 85) = 1) → ((v k 24 84) ≠ 0) → False := money10 (v k 24 84) (eqAt k 4 84)

private theorem l1933 (k : Nat) : ((v k 24 85) = 2) → ((v k 24 84) ≠ 0) → False := money20 (v k 24 84) (eqAt k 4 84)

private theorem l1934 (k : Nat) : ((v k 24 85) = 2) → ((v k 24 84) ≠ 1) → False := money21 (v k 24 84) (eqAt k 4 84)

private theorem l1936 (k : Nat) : ((v k 24 85) = 3) → ((v k 24 84) ≠ 0) → False := money30 (v k 24 84) (eqAt k 4 84)

private theorem l1937 (k : Nat) : ((v k 24 85) = 3) → ((v k 24 84) ≠ 1) → False := money31 (v k 24 84) (eqAt k 4 84)

private theorem l1940 (k : Nat) : ((v k 24 86) = 0) → ((v k 12 43) = 0) → False := m2x01 (v k 24 85) (v k 12 43) (eqAt k 4 85)

private theorem l1971 (k : Nat) : ((v k 36 129) = 1) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y10 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1974 (k : Nat) : ((v k 36 129) = 2) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y20 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1978 (k : Nat) : ((v k 36 129) = 3) → ((v k 36 128) ≠ 0) → ((v k 12 43) ≠ 0) → False := m3y30 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1979 (k : Nat) : ((v k 36 129) = 3) → ((v k 36 128) ≠ 1) → ((v k 12 43) ≠ 1) → False := m3y31 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1980 (k : Nat) : ((v k 36 129) = 3) → ((v k 36 128) ≠ 2) → ((v k 12 43) ≠ 2) → False := m3y32 (v k 36 128) (v k 12 43) (eqAt k 6 128)

private theorem l1982 (k : Nat) : ((v k 36 130) = 0) → ((v k 18 65) = 0) → False := m2x01 (v k 36 129) (v k 18 65) (eqAt k 6 129)

private theorem l1997 (k : Nat) : ((v k 36 131) = 1) → ((v k 36 130) ≠ 0) → False := money10 (v k 36 130) (eqAt k 6 130)

private theorem l1999 (k : Nat) : ((v k 36 131) = 2) → ((v k 36 130) ≠ 0) → False := money20 (v k 36 130) (eqAt k 6 130)

private theorem l2002 (k : Nat) : ((v k 36 131) = 3) → ((v k 36 130) ≠ 0) → False := money30 (v k 36 130) (eqAt k 6 130)

private theorem l2006 (k : Nat) : ((v k 48 168) = 0) → ((v k 24 84) = 0) → False := m23x01 (v k 48 167) (v k 24 84) (v k 16 56) (eqAt k 8 167)

private theorem l2025 (k : Nat) : ((v k 48 169) = 1) → ((v k 48 168) ≠ 0) → False := money10 (v k 48 168) (eqAt k 8 168)

private theorem l2027 (k : Nat) : ((v k 48 169) = 2) → ((v k 48 168) ≠ 0) → False := money20 (v k 48 168) (eqAt k 8 168)

private theorem l2030 (k : Nat) : ((v k 48 169) = 3) → ((v k 48 168) ≠ 0) → False := money30 (v k 48 168) (eqAt k 8 168)

private theorem l2033 (k : Nat) : ((v k 48 170) = 0) → ((v k 48 169) = 0) → False := m2x00 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l2036 (k : Nat) : ((v k 48 170) = 1) → ((v k 24 85) = 1) → False := m2x11 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l2046 (k : Nat) : ((v k 48 170) = 3) → ((v k 48 169) ≠ 2) → ((v k 24 85) ≠ 2) → False := m2y32 (v k 48 169) (v k 24 85) (eqAt k 8 169)

private theorem l2049 (k : Nat) : ((v k 48 173) = 1) → ((v k 48 172) ≠ 0) → False := money10 (v k 48 172) (eqAt k 8 172)

private theorem l2051 (k : Nat) : ((v k 48 173) = 2) → ((v k 48 172) ≠ 0) → False := money20 (v k 48 172) (eqAt k 8 172)

private theorem l2054 (k : Nat) : ((v k 48 173) = 3) → ((v k 48 172) ≠ 0) → False := money30 (v k 48 172) (eqAt k 8 172)

private theorem l2059 (k : Nat) : ((v k 54 191) = 1) → ((v k 54 190) ≠ 0) → False := money10 (v k 54 190) (eqAt k 9 190)

private theorem l2061 (k : Nat) : ((v k 54 191) = 2) → ((v k 54 190) ≠ 0) → False := money20 (v k 54 190) (eqAt k 9 190)

private theorem l2064 (k : Nat) : ((v k 54 191) = 3) → ((v k 54 190) ≠ 0) → False := money30 (v k 54 190) (eqAt k 9 190)

private theorem l2069 (k : Nat) : ((v k 54 192) = 0) → ((v k 18 64) = 0) → False := m23x02 (v k 54 191) (v k 27 96) (v k 18 64) (eqAt k 9 191)

private theorem l2087 (k : Nat) : ((v k 54 193) = 1) → ((v k 54 192) ≠ 0) → False := money10 (v k 54 192) (eqAt k 9 192)

private theorem l2089 (k : Nat) : ((v k 54 193) = 2) → ((v k 54 192) ≠ 0) → False := money20 (v k 54 192) (eqAt k 9 192)

private theorem l2090 (k : Nat) : ((v k 54 193) = 2) → ((v k 54 192) ≠ 1) → False := money21 (v k 54 192) (eqAt k 9 192)

private theorem l2092 (k : Nat) : ((v k 54 193) = 3) → ((v k 54 192) ≠ 0) → False := money30 (v k 54 192) (eqAt k 9 192)

private theorem l2094 (k : Nat) : ((v k 54 193) = 3) → ((v k 54 192) ≠ 2) → False := money32 (v k 54 192) (eqAt k 9 192)

private theorem l2095 (k : Nat) : ((v k 54 194) = 0) → ((v k 54 193) = 0) → False := m2x00 (v k 54 193) (v k 27 97) (eqAt k 9 193)

private theorem l2097 (k : Nat) : ((v k 54 194) = 1) → ((v k 54 193) = 1) → False := m2x10 (v k 54 193) (v k 27 97) (eqAt k 9 193)

private theorem l2109 (k : Nat) : ((v k 54 195) = 0) → ((v k 54 194) = 0) → False := m3x00 (v k 54 194) (v k 18 65) (eqAt k 9 194)

private theorem l2110 (k : Nat) : ((v k 54 195) = 0) → ((v k 18 65) = 0) → False := m3x01 (v k 54 194) (v k 18 65) (eqAt k 9 194)

private theorem l2117 (k : Nat) : ((v k 54 195) = 2) → ((v k 54 194) ≠ 1) → ((v k 18 65) ≠ 1) → False := m3y21 (v k 54 194) (v k 18 65) (eqAt k 9 194)

private theorem l2120 (k : Nat) : ((v k 54 195) = 3) → ((v k 54 194) ≠ 0) → ((v k 18 65) ≠ 0) → False := m3y30 (v k 54 194) (v k 18 65) (eqAt k 9 194)

private theorem l2121 (k : Nat) : ((v k 54 195) = 3) → ((v k 54 194) ≠ 1) → ((v k 18 65) ≠ 1) → False := m3y31 (v k 54 194) (v k 18 65) (eqAt k 9 194)

private theorem l2122 (k : Nat) : ((v k 54 195) = 3) → ((v k 54 194) ≠ 2) → ((v k 18 65) ≠ 2) → False := m3y32 (v k 54 194) (v k 18 65) (eqAt k 9 194)

private theorem l2125 (k : Nat) : ((v k 54 196) = 1) → ((v k 54 195) = 1) → False := m2x10 (v k 54 195) (v k 27 98) (eqAt k 9 195)

private theorem l2139 (k : Nat) : ((v k 72 252) = 0) → ((v k 24 84) = 0) → False := m23x02 (v k 72 251) (v k 36 126) (v k 24 84) (eqAt k 12 251)

private theorem l2157 (k : Nat) : ((v k 72 253) = 1) → ((v k 72 252) ≠ 0) → False := money10 (v k 72 252) (eqAt k 12 252)

private theorem l2159 (k : Nat) : ((v k 72 253) = 2) → ((v k 72 252) ≠ 0) → False := money20 (v k 72 252) (eqAt k 12 252)

private theorem l2160 (k : Nat) : ((v k 72 253) = 2) → ((v k 72 252) ≠ 1) → False := money21 (v k 72 252) (eqAt k 12 252)

private theorem l2162 (k : Nat) : ((v k 72 253) = 3) → ((v k 72 252) ≠ 0) → False := money30 (v k 72 252) (eqAt k 12 252)

private theorem l2165 (k : Nat) : ((v k 72 255) = 0) → ((v k 72 254) = 0) → False := m3x00 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l2166 (k : Nat) : ((v k 72 255) = 0) → ((v k 24 85) = 0) → False := m3x01 (v k 72 254) (v k 24 85) (eqAt k 12 254)

private theorem l2180 (k : Nat) : ((v k 72 256) = 0) → ((v k 36 128) = 0) → False := m2x01 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2183 (k : Nat) : ((v k 72 256) = 1) → ((v k 72 255) ≠ 0) → ((v k 36 128) ≠ 0) → False := m2y10 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2186 (k : Nat) : ((v k 72 256) = 2) → ((v k 72 255) ≠ 0) → ((v k 36 128) ≠ 0) → False := m2y20 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2190 (k : Nat) : ((v k 72 256) = 3) → ((v k 72 255) ≠ 0) → ((v k 36 128) ≠ 0) → False := m2y30 (v k 72 255) (v k 36 128) (eqAt k 12 255)

private theorem l2193 (k : Nat) : ((v k 72 257) = 0) → ((v k 72 256) = 0) → False := monex00 (v k 72 256) (eqAt k 12 256)

private theorem l2194 (k : Nat) : ((v k 72 257) = 1) → ((v k 72 256) = 1) → False := monex10 (v k 72 256) (eqAt k 12 256)

private theorem l2195 (k : Nat) : ((v k 72 257) = 1) → ((v k 72 256) ≠ 0) → False := money10 (v k 72 256) (eqAt k 12 256)

private theorem l2197 (k : Nat) : ((v k 72 257) = 2) → ((v k 72 256) ≠ 0) → False := money20 (v k 72 256) (eqAt k 12 256)

private theorem l2198 (k : Nat) : ((v k 72 257) = 2) → ((v k 72 256) ≠ 1) → False := money21 (v k 72 256) (eqAt k 12 256)

private theorem l2200 (k : Nat) : ((v k 72 257) = 3) → ((v k 72 256) ≠ 0) → False := money30 (v k 72 256) (eqAt k 12 256)

private theorem l2201 (k : Nat) : ((v k 72 257) = 3) → ((v k 72 256) ≠ 1) → False := money31 (v k 72 256) (eqAt k 12 256)

private theorem l2203 (k : Nat) : ((v k 72 258) = 0) → ((v k 72 257) = 0) → False := m23x00 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2204 (k : Nat) : ((v k 72 258) = 0) → ((v k 36 129) = 0) → False := m23x01 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2205 (k : Nat) : ((v k 72 258) = 0) → ((v k 24 86) = 0) → False := m23x02 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2206 (k : Nat) : ((v k 72 258) = 1) → ((v k 72 257) = 1) → False := m23x10 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2209 (k : Nat) : ((v k 72 258) = 1) → ((v k 72 257) ≠ 0) → ((v k 36 129) ≠ 0) → ((v k 24 86) ≠ 0) → False := m23y10 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2213 (k : Nat) : ((v k 72 258) = 2) → ((v k 72 257) ≠ 0) → ((v k 36 129) ≠ 0) → ((v k 24 86) ≠ 0) → False := m23y20 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2218 (k : Nat) : ((v k 72 258) = 3) → ((v k 72 257) ≠ 0) → ((v k 36 129) ≠ 0) → ((v k 24 86) ≠ 0) → False := m23y30 (v k 72 257) (v k 36 129) (v k 24 86) (eqAt k 12 257)

private theorem l2221 (k : Nat) : ((v k 72 259) = 0) → ((v k 72 258) = 0) → False := monex00 (v k 72 258) (eqAt k 12 258)

private theorem l2223 (k : Nat) : ((v k 72 259) = 1) → ((v k 72 258) ≠ 0) → False := money10 (v k 72 258) (eqAt k 12 258)

private theorem l2225 (k : Nat) : ((v k 72 259) = 2) → ((v k 72 258) ≠ 0) → False := money20 (v k 72 258) (eqAt k 12 258)

private theorem l2226 (k : Nat) : ((v k 72 259) = 2) → ((v k 72 258) ≠ 1) → False := money21 (v k 72 258) (eqAt k 12 258)

private theorem l2228 (k : Nat) : ((v k 72 259) = 3) → ((v k 72 258) ≠ 0) → False := money30 (v k 72 258) (eqAt k 12 258)

private theorem l2229 (k : Nat) : ((v k 72 259) = 3) → ((v k 72 258) ≠ 1) → False := money31 (v k 72 258) (eqAt k 12 258)

private theorem l2232 (k : Nat) : ((v k 72 262) = 0) → ((v k 36 131) = 0) → False := m2x01 (v k 72 261) (v k 36 131) (eqAt k 12 261)

private theorem l2246 (k : Nat) : ((v k 108 380) = 0) → ((v k 54 190) = 0) → False := m2x01 (v k 108 379) (v k 54 190) (eqAt k 18 379)

private theorem l2259 (k : Nat) : ((v k 108 382) = 0) → ((v k 108 381) = 0) → False := m2x00 (v k 108 381) (v k 54 191) (eqAt k 18 381)

private theorem l2260 (k : Nat) : ((v k 108 382) = 0) → ((v k 54 191) = 0) → False := m2x01 (v k 108 381) (v k 54 191) (eqAt k 18 381)

private theorem l2274 (k : Nat) : ((v k 108 383) = 1) → ((v k 108 382) = 1) → False := monex10 (v k 108 382) (eqAt k 18 382)

private theorem l2275 (k : Nat) : ((v k 108 383) = 1) → ((v k 108 382) ≠ 0) → False := money10 (v k 108 382) (eqAt k 18 382)

private theorem l2277 (k : Nat) : ((v k 108 383) = 2) → ((v k 108 382) ≠ 0) → False := money20 (v k 108 382) (eqAt k 18 382)

private theorem l2280 (k : Nat) : ((v k 108 383) = 3) → ((v k 108 382) ≠ 0) → False := money30 (v k 108 382) (eqAt k 18 382)

private theorem l2282 (k : Nat) : ((v k 108 383) = 3) → ((v k 108 382) ≠ 2) → False := money32 (v k 108 382) (eqAt k 18 382)

private theorem l2283 (k : Nat) : ((v k 108 384) = 0) → ((v k 108 383) = 0) → False := m23x00 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2284 (k : Nat) : ((v k 108 384) = 0) → ((v k 54 192) = 0) → False := m23x01 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2285 (k : Nat) : ((v k 108 384) = 0) → ((v k 36 128) = 0) → False := m23x02 (v k 108 383) (v k 54 192) (v k 36 128) (eqAt k 18 383)

private theorem l2301 (k : Nat) : ((v k 108 385) = 0) → ((v k 108 384) = 0) → False := monex00 (v k 108 384) (eqAt k 18 384)

private theorem l2303 (k : Nat) : ((v k 108 385) = 1) → ((v k 108 384) ≠ 0) → False := money10 (v k 108 384) (eqAt k 18 384)

private theorem l2305 (k : Nat) : ((v k 108 385) = 2) → ((v k 108 384) ≠ 0) → False := money20 (v k 108 384) (eqAt k 18 384)

private theorem l2306 (k : Nat) : ((v k 108 385) = 2) → ((v k 108 384) ≠ 1) → False := money21 (v k 108 384) (eqAt k 18 384)

private theorem l2308 (k : Nat) : ((v k 108 385) = 3) → ((v k 108 384) ≠ 0) → False := money30 (v k 108 384) (eqAt k 18 384)

private theorem l2309 (k : Nat) : ((v k 108 385) = 3) → ((v k 108 384) ≠ 1) → False := money31 (v k 108 384) (eqAt k 18 384)

private theorem l2311 (k : Nat) : ((v k 108 386) = 0) → ((v k 108 385) = 0) → False := m2x00 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2312 (k : Nat) : ((v k 108 386) = 0) → ((v k 54 193) = 0) → False := m2x01 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2313 (k : Nat) : ((v k 108 386) = 1) → ((v k 108 385) = 1) → False := m2x10 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2314 (k : Nat) : ((v k 108 386) = 1) → ((v k 54 193) = 1) → False := m2x11 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2319 (k : Nat) : ((v k 108 386) = 2) → ((v k 108 385) ≠ 1) → ((v k 54 193) ≠ 1) → False := m2y21 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2323 (k : Nat) : ((v k 108 386) = 3) → ((v k 108 385) ≠ 1) → ((v k 54 193) ≠ 1) → False := m2y31 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2324 (k : Nat) : ((v k 108 386) = 3) → ((v k 108 385) ≠ 2) → ((v k 54 193) ≠ 2) → False := m2y32 (v k 108 385) (v k 54 193) (eqAt k 18 385)

private theorem l2326 (k : Nat) : ((v k 108 387) = 0) → ((v k 36 129) = 0) → False := m3x01 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2329 (k : Nat) : ((v k 108 387) = 1) → ((v k 108 386) ≠ 0) → ((v k 36 129) ≠ 0) → False := m3y10 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2330 (k : Nat) : ((v k 108 387) = 2) → ((v k 108 386) = 2) → False := m3x20 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2332 (k : Nat) : ((v k 108 387) = 2) → ((v k 108 386) ≠ 0) → ((v k 36 129) ≠ 0) → False := m3y20 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2333 (k : Nat) : ((v k 108 387) = 2) → ((v k 108 386) ≠ 1) → ((v k 36 129) ≠ 1) → False := m3y21 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2336 (k : Nat) : ((v k 108 387) = 3) → ((v k 108 386) ≠ 0) → ((v k 36 129) ≠ 0) → False := m3y30 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2337 (k : Nat) : ((v k 108 387) = 3) → ((v k 108 386) ≠ 1) → ((v k 36 129) ≠ 1) → False := m3y31 (v k 108 386) (v k 36 129) (eqAt k 18 386)

private theorem l2339 (k : Nat) : ((v k 108 388) = 0) → ((v k 108 387) = 0) → False := m2x00 (v k 108 387) (v k 54 194) (eqAt k 18 387)

private theorem l2340 (k : Nat) : ((v k 108 388) = 0) → ((v k 54 194) = 0) → False := m2x01 (v k 108 387) (v k 54 194) (eqAt k 18 387)

private theorem l2341 (k : Nat) : ((v k 108 388) = 1) → ((v k 108 387) = 1) → False := m2x10 (v k 108 387) (v k 54 194) (eqAt k 18 387)

private theorem l2343 (k : Nat) : ((v k 108 388) = 1) → ((v k 108 387) ≠ 0) → ((v k 54 194) ≠ 0) → False := m2y10 (v k 108 387) (v k 54 194) (eqAt k 18 387)

private theorem l2346 (k : Nat) : ((v k 108 388) = 2) → ((v k 108 387) ≠ 0) → ((v k 54 194) ≠ 0) → False := m2y20 (v k 108 387) (v k 54 194) (eqAt k 18 387)

private theorem l2350 (k : Nat) : ((v k 108 388) = 3) → ((v k 108 387) ≠ 0) → ((v k 54 194) ≠ 0) → False := m2y30 (v k 108 387) (v k 54 194) (eqAt k 18 387)

private theorem l2353 (k : Nat) : ((v k 108 389) = 0) → ((v k 108 388) = 0) → False := monex00 (v k 108 388) (eqAt k 18 388)

private theorem l2355 (k : Nat) : ((v k 108 389) = 1) → ((v k 108 388) ≠ 0) → False := money10 (v k 108 388) (eqAt k 18 388)

private theorem l2357 (k : Nat) : ((v k 108 389) = 2) → ((v k 108 388) ≠ 0) → False := money20 (v k 108 388) (eqAt k 18 388)

private theorem l2360 (k : Nat) : ((v k 108 389) = 3) → ((v k 108 388) ≠ 0) → False := money30 (v k 108 388) (eqAt k 18 388)

private theorem l2363 (k : Nat) : ((v k 108 390) = 0) → ((v k 108 389) = 0) → False := m23x00 (v k 108 389) (v k 54 195) (v k 36 130) (eqAt k 18 389)

private theorem l2383 (k : Nat) : ((v k 108 391) = 1) → ((v k 108 390) ≠ 0) → False := money10 (v k 108 390) (eqAt k 18 390)

private theorem l2385 (k : Nat) : ((v k 108 391) = 2) → ((v k 108 390) ≠ 0) → False := money20 (v k 108 390) (eqAt k 18 390)

private theorem l2388 (k : Nat) : ((v k 108 391) = 3) → ((v k 108 390) ≠ 0) → False := money30 (v k 108 390) (eqAt k 18 390)

private theorem l2391 (k : Nat) : ((v k 108 392) = 0) → ((v k 108 391) = 0) → False := m2x00 (v k 108 391) (v k 54 196) (eqAt k 18 391)

private theorem l2399 (k : Nat) : ((v k 108 392) = 2) → ((v k 108 391) ≠ 1) → ((v k 54 196) ≠ 1) → False := m2y21 (v k 108 391) (v k 54 196) (eqAt k 18 391)

private theorem l2403 (k : Nat) : ((v k 108 392) = 3) → ((v k 108 391) ≠ 1) → ((v k 54 196) ≠ 1) → False := m2y31 (v k 108 391) (v k 54 196) (eqAt k 18 391)

private theorem l2406 (k : Nat) : ((v k 108 393) = 0) → ((v k 36 131) = 0) → False := m3x01 (v k 108 392) (v k 36 131) (eqAt k 18 392)

private theorem l2407 (k : Nat) : ((v k 108 393) = 1) → ((v k 108 392) = 1) → False := m3x10 (v k 108 392) (v k 36 131) (eqAt k 18 392)

private theorem l2418 (k : Nat) : ((v k 108 393) = 3) → ((v k 108 392) ≠ 2) → ((v k 36 131) ≠ 2) → False := m3y32 (v k 108 392) (v k 36 131) (eqAt k 18 392)

private theorem l2420 (k : Nat) : ((v k 144 507) = 0) → ((v k 48 169) = 0) → False := m3x01 (v k 144 506) (v k 48 169) (eqAt k 24 506)

private theorem l2437 (k : Nat) : ((v k 144 508) = 1) → ((v k 144 507) ≠ 0) → ((v k 72 254) ≠ 0) → False := m2y10 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l2440 (k : Nat) : ((v k 144 508) = 2) → ((v k 144 507) ≠ 0) → ((v k 72 254) ≠ 0) → False := m2y20 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l2444 (k : Nat) : ((v k 144 508) = 3) → ((v k 144 507) ≠ 0) → ((v k 72 254) ≠ 0) → False := m2y30 (v k 144 507) (v k 72 254) (eqAt k 24 507)

private theorem l2447 (k : Nat) : ((v k 144 509) = 0) → ((v k 144 508) = 0) → False := monex00 (v k 144 508) (eqAt k 24 508)

private theorem l2451 (k : Nat) : ((v k 144 509) = 2) → ((v k 144 508) ≠ 0) → False := money20 (v k 144 508) (eqAt k 24 508)

private theorem l2452 (k : Nat) : ((v k 144 509) = 2) → ((v k 144 508) ≠ 1) → False := money21 (v k 144 508) (eqAt k 24 508)

private theorem l2455 (k : Nat) : ((v k 144 509) = 3) → ((v k 144 508) ≠ 1) → False := money31 (v k 144 508) (eqAt k 24 508)

private theorem l2458 (k : Nat) : ((v k 144 510) = 0) → ((v k 72 255) = 0) → False := m23x01 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l2460 (k : Nat) : ((v k 144 510) = 1) → ((v k 144 509) = 1) → False := m23x10 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l2466 (k : Nat) : ((v k 144 510) = 2) → ((v k 48 170) = 2) → False := m23x22 (v k 144 509) (v k 72 255) (v k 48 170) (eqAt k 24 509)

private theorem l2476 (k : Nat) : ((v k 144 514) = 0) → ((v k 72 257) = 0) → False := m2x01 (v k 144 513) (v k 72 257) (eqAt k 24 513)

private theorem l2491 (k : Nat) : ((v k 144 516) = 0) → ((v k 48 172) = 0) → False := m23x02 (v k 144 515) (v k 72 258) (v k 48 172) (eqAt k 24 515)

private theorem l2509 (k : Nat) : ((v k 144 517) = 1) → ((v k 144 516) ≠ 0) → False := money10 (v k 144 516) (eqAt k 24 516)

private theorem l2511 (k : Nat) : ((v k 144 517) = 2) → ((v k 144 516) ≠ 0) → False := money20 (v k 144 516) (eqAt k 24 516)

private theorem l2514 (k : Nat) : ((v k 144 517) = 3) → ((v k 144 516) ≠ 0) → False := money30 (v k 144 516) (eqAt k 24 516)

private theorem l2518 (k : Nat) : ((v k 144 518) = 0) → ((v k 72 259) = 0) → False := m2x01 (v k 144 517) (v k 72 259) (eqAt k 24 517)

private theorem l2525 (k : Nat) : ((v k 144 518) = 2) → ((v k 144 517) ≠ 1) → ((v k 72 259) ≠ 1) → False := m2y21 (v k 144 517) (v k 72 259) (eqAt k 24 517)

private theorem l2529 (k : Nat) : ((v k 144 518) = 3) → ((v k 144 517) ≠ 1) → ((v k 72 259) ≠ 1) → False := m2y31 (v k 144 517) (v k 72 259) (eqAt k 24 517)

private theorem l2532 (k : Nat) : ((v k 144 519) = 0) → ((v k 48 173) = 0) → False := m3x01 (v k 144 518) (v k 48 173) (eqAt k 24 518)

private theorem l2545 (k : Nat) : ((v k 144 522) = 0) → ((v k 144 521) = 0) → False := m23x00 (v k 144 521) (v k 72 261) (v k 48 174) (eqAt k 24 521)

private theorem l2565 (k : Nat) : ((v k 144 523) = 1) → ((v k 144 522) ≠ 0) → False := money10 (v k 144 522) (eqAt k 24 522)

private theorem l2567 (k : Nat) : ((v k 144 523) = 2) → ((v k 144 522) ≠ 0) → False := money20 (v k 144 522) (eqAt k 24 522)

private theorem l2568 (k : Nat) : ((v k 144 523) = 2) → ((v k 144 522) ≠ 1) → False := money21 (v k 144 522) (eqAt k 24 522)

private theorem l2570 (k : Nat) : ((v k 144 523) = 3) → ((v k 144 522) ≠ 0) → False := money30 (v k 144 522) (eqAt k 24 522)

private theorem l2571 (k : Nat) : ((v k 144 523) = 3) → ((v k 144 522) ≠ 1) → False := money31 (v k 144 522) (eqAt k 24 522)

private theorem l2575 (k : Nat) : ((v k 162 576) = 0) → ((v k 54 192) = 0) → False := m23x02 (v k 162 575) (v k 81 288) (v k 54 192) (eqAt k 27 575)

private theorem l2593 (k : Nat) : ((v k 162 577) = 1) → ((v k 162 576) ≠ 0) → False := money10 (v k 162 576) (eqAt k 27 576)

private theorem l2595 (k : Nat) : ((v k 162 577) = 2) → ((v k 162 576) ≠ 0) → False := money20 (v k 162 576) (eqAt k 27 576)

private theorem l2596 (k : Nat) : ((v k 162 577) = 2) → ((v k 162 576) ≠ 1) → False := money21 (v k 162 576) (eqAt k 27 576)

private theorem l2598 (k : Nat) : ((v k 162 577) = 3) → ((v k 162 576) ≠ 0) → False := money30 (v k 162 576) (eqAt k 27 576)

private theorem l2600 (k : Nat) : ((v k 162 577) = 3) → ((v k 162 576) ≠ 2) → False := money32 (v k 162 576) (eqAt k 27 576)

private theorem l2601 (k : Nat) : ((v k 162 578) = 0) → ((v k 162 577) = 0) → False := m2x00 (v k 162 577) (v k 81 289) (eqAt k 27 577)

private theorem l2618 (k : Nat) : ((v k 162 579) = 1) → ((v k 54 193) = 1) → False := m3x11 (v k 162 578) (v k 54 193) (eqAt k 27 578)

private theorem l2622 (k : Nat) : ((v k 162 579) = 2) → ((v k 162 578) ≠ 0) → ((v k 54 193) ≠ 0) → False := m3y20 (v k 162 578) (v k 54 193) (eqAt k 27 578)

private theorem l2626 (k : Nat) : ((v k 162 579) = 3) → ((v k 162 578) ≠ 0) → ((v k 54 193) ≠ 0) → False := m3y30 (v k 162 578) (v k 54 193) (eqAt k 27 578)

private theorem l2629 (k : Nat) : ((v k 162 580) = 0) → ((v k 162 579) = 0) → False := m2x00 (v k 162 579) (v k 81 290) (eqAt k 27 579)

private theorem l2645 (k : Nat) : ((v k 162 581) = 1) → ((v k 162 580) ≠ 0) → False := money10 (v k 162 580) (eqAt k 27 580)

private theorem l2647 (k : Nat) : ((v k 162 581) = 2) → ((v k 162 580) ≠ 0) → False := money20 (v k 162 580) (eqAt k 27 580)

private theorem l2650 (k : Nat) : ((v k 162 581) = 3) → ((v k 162 580) ≠ 0) → False := money30 (v k 162 580) (eqAt k 27 580)

private theorem l2653 (k : Nat) : ((v k 162 582) = 0) → ((v k 162 581) = 0) → False := m23x00 (v k 162 581) (v k 81 291) (v k 54 194) (eqAt k 27 581)

private theorem l2655 (k : Nat) : ((v k 162 582) = 0) → ((v k 54 194) = 0) → False := m23x02 (v k 162 581) (v k 81 291) (v k 54 194) (eqAt k 27 581)

private theorem l2673 (k : Nat) : ((v k 162 583) = 1) → ((v k 162 582) ≠ 0) → False := money10 (v k 162 582) (eqAt k 27 582)

private theorem l2675 (k : Nat) : ((v k 162 583) = 2) → ((v k 162 582) ≠ 0) → False := money20 (v k 162 582) (eqAt k 27 582)

private theorem l2678 (k : Nat) : ((v k 162 583) = 3) → ((v k 162 582) ≠ 0) → False := money30 (v k 162 582) (eqAt k 27 582)

private theorem l2681 (k : Nat) : ((v k 162 584) = 0) → ((v k 162 583) = 0) → False := m2x00 (v k 162 583) (v k 81 292) (eqAt k 27 583)

private theorem l2699 (k : Nat) : ((v k 162 585) = 1) → ((v k 162 584) ≠ 0) → ((v k 54 195) ≠ 0) → False := m3y10 (v k 162 584) (v k 54 195) (eqAt k 27 584)

private theorem l2702 (k : Nat) : ((v k 162 585) = 2) → ((v k 162 584) ≠ 0) → ((v k 54 195) ≠ 0) → False := m3y20 (v k 162 584) (v k 54 195) (eqAt k 27 584)

private theorem l2706 (k : Nat) : ((v k 162 585) = 3) → ((v k 162 584) ≠ 0) → ((v k 54 195) ≠ 0) → False := m3y30 (v k 162 584) (v k 54 195) (eqAt k 27 584)

private theorem l2707 (k : Nat) : ((v k 162 585) = 3) → ((v k 162 584) ≠ 1) → ((v k 54 195) ≠ 1) → False := m3y31 (v k 162 584) (v k 54 195) (eqAt k 27 584)

private theorem l2708 (k : Nat) : ((v k 162 585) = 3) → ((v k 162 584) ≠ 2) → ((v k 54 195) ≠ 2) → False := m3y32 (v k 162 584) (v k 54 195) (eqAt k 27 584)

private theorem l2709 (k : Nat) : ((v k 162 586) = 0) → ((v k 162 585) = 0) → False := m2x00 (v k 162 585) (v k 81 293) (eqAt k 27 585)

private theorem l2725 (k : Nat) : ((v k 162 587) = 1) → ((v k 162 586) ≠ 0) → False := money10 (v k 162 586) (eqAt k 27 586)

private theorem l2726 (k : Nat) : ((v k 162 587) = 2) → ((v k 162 586) = 2) → False := monex20 (v k 162 586) (eqAt k 27 586)

private theorem l2727 (k : Nat) : ((v k 162 587) = 2) → ((v k 162 586) ≠ 0) → False := money20 (v k 162 586) (eqAt k 27 586)

private theorem l2730 (k : Nat) : ((v k 162 587) = 3) → ((v k 162 586) ≠ 0) → False := money30 (v k 162 586) (eqAt k 27 586)

private theorem l2732 (k : Nat) : ((v k 162 587) = 3) → ((v k 162 586) ≠ 2) → False := money32 (v k 162 586) (eqAt k 27 586)

private theorem l2734 (k : Nat) : ((v k 216 759) = 0) → ((v k 72 253) = 0) → False := m3x01 (v k 216 758) (v k 72 253) (eqAt k 36 758)

private theorem l2751 (k : Nat) : ((v k 216 760) = 1) → ((v k 216 759) ≠ 0) → ((v k 108 380) ≠ 0) → False := m2y10 (v k 216 759) (v k 108 380) (eqAt k 36 759)

private theorem l2754 (k : Nat) : ((v k 216 760) = 2) → ((v k 216 759) ≠ 0) → ((v k 108 380) ≠ 0) → False := m2y20 (v k 216 759) (v k 108 380) (eqAt k 36 759)

private theorem l2758 (k : Nat) : ((v k 216 760) = 3) → ((v k 216 759) ≠ 0) → ((v k 108 380) ≠ 0) → False := m2y30 (v k 216 759) (v k 108 380) (eqAt k 36 759)

private theorem l2761 (k : Nat) : ((v k 216 761) = 0) → ((v k 216 760) = 0) → False := monex00 (v k 216 760) (eqAt k 36 760)

private theorem l2763 (k : Nat) : ((v k 216 761) = 1) → ((v k 216 760) ≠ 0) → False := money10 (v k 216 760) (eqAt k 36 760)

private theorem l2764 (k : Nat) : ((v k 216 761) = 2) → ((v k 216 760) = 2) → False := monex20 (v k 216 760) (eqAt k 36 760)

private theorem l2768 (k : Nat) : ((v k 216 761) = 3) → ((v k 216 760) ≠ 0) → False := money30 (v k 216 760) (eqAt k 36 760)

private theorem l2771 (k : Nat) : ((v k 216 762) = 0) → ((v k 216 761) = 0) → False := m23x00 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l2777 (k : Nat) : ((v k 216 762) = 1) → ((v k 216 761) ≠ 0) → ((v k 108 381) ≠ 0) → ((v k 72 254) ≠ 0) → False := m23y10 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l2781 (k : Nat) : ((v k 216 762) = 2) → ((v k 216 761) ≠ 0) → ((v k 108 381) ≠ 0) → ((v k 72 254) ≠ 0) → False := m23y20 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l2786 (k : Nat) : ((v k 216 762) = 3) → ((v k 216 761) ≠ 0) → ((v k 108 381) ≠ 0) → ((v k 72 254) ≠ 0) → False := m23y30 (v k 216 761) (v k 108 381) (v k 72 254) (eqAt k 36 761)

private theorem l2789 (k : Nat) : ((v k 216 763) = 0) → ((v k 216 762) = 0) → False := monex00 (v k 216 762) (eqAt k 36 762)

private theorem l2791 (k : Nat) : ((v k 216 763) = 1) → ((v k 216 762) ≠ 0) → False := money10 (v k 216 762) (eqAt k 36 762)

private theorem l2793 (k : Nat) : ((v k 216 763) = 2) → ((v k 216 762) ≠ 0) → False := money20 (v k 216 762) (eqAt k 36 762)

private theorem l2794 (k : Nat) : ((v k 216 763) = 2) → ((v k 216 762) ≠ 1) → False := money21 (v k 216 762) (eqAt k 36 762)

private theorem l2797 (k : Nat) : ((v k 216 763) = 3) → ((v k 216 762) ≠ 1) → False := money31 (v k 216 762) (eqAt k 36 762)

private theorem l2800 (k : Nat) : ((v k 216 764) = 0) → ((v k 108 382) = 0) → False := m2x01 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l2801 (k : Nat) : ((v k 216 764) = 1) → ((v k 216 763) = 1) → False := m2x10 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l2805 (k : Nat) : ((v k 216 764) = 2) → ((v k 108 382) = 2) → False := m2x21 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l2807 (k : Nat) : ((v k 216 764) = 2) → ((v k 216 763) ≠ 1) → ((v k 108 382) ≠ 1) → False := m2y21 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l2808 (k : Nat) : ((v k 216 764) = 3) → ((v k 216 763) = 3) → False := m2x30 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l2811 (k : Nat) : ((v k 216 764) = 3) → ((v k 216 763) ≠ 1) → ((v k 108 382) ≠ 1) → False := m2y31 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l2812 (k : Nat) : ((v k 216 764) = 3) → ((v k 216 763) ≠ 2) → ((v k 108 382) ≠ 2) → False := m2y32 (v k 216 763) (v k 108 382) (eqAt k 36 763)

private theorem l2814 (k : Nat) : ((v k 216 765) = 0) → ((v k 72 255) = 0) → False := m3x01 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2815 (k : Nat) : ((v k 216 765) = 1) → ((v k 216 764) = 1) → False := m3x10 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2817 (k : Nat) : ((v k 216 765) = 1) → ((v k 216 764) ≠ 0) → ((v k 72 255) ≠ 0) → False := m3y10 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2820 (k : Nat) : ((v k 216 765) = 2) → ((v k 216 764) ≠ 0) → ((v k 72 255) ≠ 0) → False := m3y20 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2821 (k : Nat) : ((v k 216 765) = 2) → ((v k 216 764) ≠ 1) → ((v k 72 255) ≠ 1) → False := m3y21 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2824 (k : Nat) : ((v k 216 765) = 3) → ((v k 216 764) ≠ 0) → ((v k 72 255) ≠ 0) → False := m3y30 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2825 (k : Nat) : ((v k 216 765) = 3) → ((v k 216 764) ≠ 1) → ((v k 72 255) ≠ 1) → False := m3y31 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2826 (k : Nat) : ((v k 216 765) = 3) → ((v k 216 764) ≠ 2) → ((v k 72 255) ≠ 2) → False := m3y32 (v k 216 764) (v k 72 255) (eqAt k 36 764)

private theorem l2827 (k : Nat) : ((v k 216 766) = 0) → ((v k 216 765) = 0) → False := m2x00 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l2828 (k : Nat) : ((v k 216 766) = 0) → ((v k 108 383) = 0) → False := m2x01 (v k 216 765) (v k 108 383) (eqAt k 36 765)

private theorem l2843 (k : Nat) : ((v k 216 767) = 1) → ((v k 216 766) ≠ 0) → False := money10 (v k 216 766) (eqAt k 36 766)

private theorem l2845 (k : Nat) : ((v k 216 767) = 2) → ((v k 216 766) ≠ 0) → False := money20 (v k 216 766) (eqAt k 36 766)

private theorem l2846 (k : Nat) : ((v k 216 767) = 2) → ((v k 216 766) ≠ 1) → False := money21 (v k 216 766) (eqAt k 36 766)

private theorem l2848 (k : Nat) : ((v k 216 767) = 3) → ((v k 216 766) ≠ 0) → False := money30 (v k 216 766) (eqAt k 36 766)

private theorem l2851 (k : Nat) : ((v k 216 768) = 0) → ((v k 216 767) = 0) → False := m23x00 (v k 216 767) (v k 108 384) (v k 72 256) (eqAt k 36 767)

private theorem l2871 (k : Nat) : ((v k 216 769) = 1) → ((v k 216 768) ≠ 0) → False := money10 (v k 216 768) (eqAt k 36 768)

private theorem l2873 (k : Nat) : ((v k 216 769) = 2) → ((v k 216 768) ≠ 0) → False := money20 (v k 216 768) (eqAt k 36 768)

private theorem l2876 (k : Nat) : ((v k 216 769) = 3) → ((v k 216 768) ≠ 0) → False := money30 (v k 216 768) (eqAt k 36 768)

private theorem l2880 (k : Nat) : ((v k 216 770) = 0) → ((v k 108 385) = 0) → False := m2x01 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2887 (k : Nat) : ((v k 216 770) = 2) → ((v k 216 769) ≠ 1) → ((v k 108 385) ≠ 1) → False := m2y21 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2891 (k : Nat) : ((v k 216 770) = 3) → ((v k 216 769) ≠ 1) → ((v k 108 385) ≠ 1) → False := m2y31 (v k 216 769) (v k 108 385) (eqAt k 36 769)

private theorem l2894 (k : Nat) : ((v k 216 771) = 0) → ((v k 72 257) = 0) → False := m3x01 (v k 216 770) (v k 72 257) (eqAt k 36 770)

private theorem l2911 (k : Nat) : ((v k 216 772) = 1) → ((v k 216 771) ≠ 0) → ((v k 108 386) ≠ 0) → False := m2y10 (v k 216 771) (v k 108 386) (eqAt k 36 771)

private theorem l2914 (k : Nat) : ((v k 216 772) = 2) → ((v k 216 771) ≠ 0) → ((v k 108 386) ≠ 0) → False := m2y20 (v k 216 771) (v k 108 386) (eqAt k 36 771)

private theorem l2918 (k : Nat) : ((v k 216 772) = 3) → ((v k 216 771) ≠ 0) → ((v k 108 386) ≠ 0) → False := m2y30 (v k 216 771) (v k 108 386) (eqAt k 36 771)

private theorem l2922 (k : Nat) : ((v k 216 774) = 0) → ((v k 108 387) = 0) → False := m23x01 (v k 216 773) (v k 108 387) (v k 72 258) (eqAt k 36 773)

private theorem l2941 (k : Nat) : ((v k 216 775) = 1) → ((v k 216 774) ≠ 0) → False := money10 (v k 216 774) (eqAt k 36 774)

private theorem l2943 (k : Nat) : ((v k 216 775) = 2) → ((v k 216 774) ≠ 0) → False := money20 (v k 216 774) (eqAt k 36 774)

private theorem l2946 (k : Nat) : ((v k 216 775) = 3) → ((v k 216 774) ≠ 0) → False := money30 (v k 216 774) (eqAt k 36 774)

private theorem l2948 (k : Nat) : ((v k 216 775) = 3) → ((v k 216 774) ≠ 2) → False := money32 (v k 216 774) (eqAt k 36 774)

private theorem l2949 (k : Nat) : ((v k 216 776) = 0) → ((v k 216 775) = 0) → False := m2x00 (v k 216 775) (v k 108 388) (eqAt k 36 775)

private theorem l2950 (k : Nat) : ((v k 216 776) = 0) → ((v k 108 388) = 0) → False := m2x01 (v k 216 775) (v k 108 388) (eqAt k 36 775)

private theorem l2964 (k : Nat) : ((v k 216 777) = 0) → ((v k 72 259) = 0) → False := m3x01 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2966 (k : Nat) : ((v k 216 777) = 1) → ((v k 72 259) = 1) → False := m3x11 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2967 (k : Nat) : ((v k 216 777) = 1) → ((v k 216 776) ≠ 0) → ((v k 72 259) ≠ 0) → False := m3y10 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2970 (k : Nat) : ((v k 216 777) = 2) → ((v k 216 776) ≠ 0) → ((v k 72 259) ≠ 0) → False := m3y20 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2974 (k : Nat) : ((v k 216 777) = 3) → ((v k 216 776) ≠ 0) → ((v k 72 259) ≠ 0) → False := m3y30 (v k 216 776) (v k 72 259) (eqAt k 36 776)

private theorem l2978 (k : Nat) : ((v k 216 778) = 0) → ((v k 108 389) = 0) → False := m2x01 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2981 (k : Nat) : ((v k 216 778) = 1) → ((v k 216 777) ≠ 0) → ((v k 108 389) ≠ 0) → False := m2y10 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2984 (k : Nat) : ((v k 216 778) = 2) → ((v k 216 777) ≠ 0) → ((v k 108 389) ≠ 0) → False := m2y20 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2985 (k : Nat) : ((v k 216 778) = 2) → ((v k 216 777) ≠ 1) → ((v k 108 389) ≠ 1) → False := m2y21 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2988 (k : Nat) : ((v k 216 778) = 3) → ((v k 216 777) ≠ 0) → ((v k 108 389) ≠ 0) → False := m2y30 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2989 (k : Nat) : ((v k 216 778) = 3) → ((v k 216 777) ≠ 1) → ((v k 108 389) ≠ 1) → False := m2y31 (v k 216 777) (v k 108 389) (eqAt k 36 777)

private theorem l2991 (k : Nat) : ((v k 216 779) = 0) → ((v k 216 778) = 0) → False := monex00 (v k 216 778) (eqAt k 36 778)

private theorem l2993 (k : Nat) : ((v k 216 779) = 1) → ((v k 216 778) ≠ 0) → False := money10 (v k 216 778) (eqAt k 36 778)

private theorem l2995 (k : Nat) : ((v k 216 779) = 2) → ((v k 216 778) ≠ 0) → False := money20 (v k 216 778) (eqAt k 36 778)

private theorem l2996 (k : Nat) : ((v k 216 779) = 2) → ((v k 216 778) ≠ 1) → False := money21 (v k 216 778) (eqAt k 36 778)

private theorem l2998 (k : Nat) : ((v k 216 779) = 3) → ((v k 216 778) ≠ 0) → False := money30 (v k 216 778) (eqAt k 36 778)

private theorem l2999 (k : Nat) : ((v k 216 779) = 3) → ((v k 216 778) ≠ 1) → False := money31 (v k 216 778) (eqAt k 36 778)

private theorem l3001 (k : Nat) : ((v k 216 780) = 0) → ((v k 216 779) = 0) → False := m23x00 (v k 216 779) (v k 108 390) (v k 72 260) (eqAt k 36 779)

private theorem l3021 (k : Nat) : ((v k 216 781) = 1) → ((v k 216 780) ≠ 0) → False := money10 (v k 216 780) (eqAt k 36 780)

private theorem l3023 (k : Nat) : ((v k 216 781) = 2) → ((v k 216 780) ≠ 0) → False := money20 (v k 216 780) (eqAt k 36 780)

private theorem l3026 (k : Nat) : ((v k 216 781) = 3) → ((v k 216 780) ≠ 0) → False := money30 (v k 216 780) (eqAt k 36 780)

private theorem l3030 (k : Nat) : ((v k 216 782) = 0) → ((v k 108 391) = 0) → False := m2x01 (v k 216 781) (v k 108 391) (eqAt k 36 781)

private theorem l3037 (k : Nat) : ((v k 216 782) = 2) → ((v k 216 781) ≠ 1) → ((v k 108 391) ≠ 1) → False := m2y21 (v k 216 781) (v k 108 391) (eqAt k 36 781)

private theorem l3041 (k : Nat) : ((v k 216 782) = 3) → ((v k 216 781) ≠ 1) → ((v k 108 391) ≠ 1) → False := m2y31 (v k 216 781) (v k 108 391) (eqAt k 36 781)

private theorem l3046 (k : Nat) : ((v k 216 784) = 1) → ((v k 108 392) = 1) → False := m2x11 (v k 216 783) (v k 108 392) (eqAt k 36 783)

private theorem l3050 (k : Nat) : ((v k 216 784) = 2) → ((v k 216 783) ≠ 0) → ((v k 108 392) ≠ 0) → False := m2y20 (v k 216 783) (v k 108 392) (eqAt k 36 783)

private theorem l3054 (k : Nat) : ((v k 216 784) = 3) → ((v k 216 783) ≠ 0) → ((v k 108 392) ≠ 0) → False := m2y30 (v k 216 783) (v k 108 392) (eqAt k 36 783)

private theorem l3057 (k : Nat) : ((v k 216 785) = 0) → ((v k 216 784) = 0) → False := monex00 (v k 216 784) (eqAt k 36 784)

private theorem l3062 (k : Nat) : ((v k 216 785) = 2) → ((v k 216 784) ≠ 1) → False := money21 (v k 216 784) (eqAt k 36 784)

private theorem l3065 (k : Nat) : ((v k 216 785) = 3) → ((v k 216 784) ≠ 1) → False := money31 (v k 216 784) (eqAt k 36 784)

private theorem l3070 (k : Nat) : ((v k 216 786) = 1) → ((v k 216 785) = 1) → False := m23x10 (v k 216 785) (v k 108 393) (v k 72 262) (eqAt k 36 785)

private theorem l3075 (k : Nat) : ((v k 216 786) = 2) → ((v k 108 393) = 2) → False := m23x21 (v k 216 785) (v k 108 393) (v k 72 262) (eqAt k 36 785)

private theorem l3082 (k : Nat) : ((v k 216 786) = 3) → ((v k 216 785) ≠ 0) → ((v k 108 393) ≠ 0) → ((v k 72 262) ≠ 0) → False := m23y30 (v k 216 785) (v k 108 393) (v k 72 262) (eqAt k 36 785)

private theorem l3085 (k : Nat) : ((v k 216 787) = 0) → ((v k 216 786) = 0) → False := monex00 (v k 216 786) (eqAt k 36 786)

private theorem l3090 (k : Nat) : ((v k 216 787) = 2) → ((v k 216 786) ≠ 1) → False := money21 (v k 216 786) (eqAt k 36 786)

private theorem l3094 (k : Nat) : ((v k 216 787) = 3) → ((v k 216 786) ≠ 2) → False := money32 (v k 216 786) (eqAt k 36 786)

private theorem l3097 (k : Nat) : ((v k 324 1146) = 0) → ((v k 108 382) = 0) → False := m23x02 (v k 324 1145) (v k 162 573) (v k 108 382) (eqAt k 54 1145)

private theorem l3115 (k : Nat) : ((v k 324 1147) = 1) → ((v k 324 1146) ≠ 0) → False := money10 (v k 324 1146) (eqAt k 54 1146)

private theorem l3117 (k : Nat) : ((v k 324 1147) = 2) → ((v k 324 1146) ≠ 0) → False := money20 (v k 324 1146) (eqAt k 54 1146)

private theorem l3120 (k : Nat) : ((v k 324 1147) = 3) → ((v k 324 1146) ≠ 0) → False := money30 (v k 324 1146) (eqAt k 54 1146)

private theorem l3124 (k : Nat) : ((v k 324 1152) = 0) → ((v k 162 576) = 0) → False := m23x01 (v k 324 1151) (v k 162 576) (v k 108 384) (eqAt k 54 1151)

private theorem l3143 (k : Nat) : ((v k 324 1153) = 1) → ((v k 324 1152) ≠ 0) → False := money10 (v k 324 1152) (eqAt k 54 1152)

private theorem l3145 (k : Nat) : ((v k 324 1153) = 2) → ((v k 324 1152) ≠ 0) → False := money20 (v k 324 1152) (eqAt k 54 1152)

private theorem l3146 (k : Nat) : ((v k 324 1153) = 2) → ((v k 324 1152) ≠ 1) → False := money21 (v k 324 1152) (eqAt k 54 1152)

private theorem l3148 (k : Nat) : ((v k 324 1153) = 3) → ((v k 324 1152) ≠ 0) → False := money30 (v k 324 1152) (eqAt k 54 1152)

private theorem l3151 (k : Nat) : ((v k 324 1154) = 0) → ((v k 324 1153) = 0) → False := m2x00 (v k 324 1153) (v k 162 577) (eqAt k 54 1153)

private theorem l3152 (k : Nat) : ((v k 324 1154) = 0) → ((v k 162 577) = 0) → False := m2x01 (v k 324 1153) (v k 162 577) (eqAt k 54 1153)

private theorem l3166 (k : Nat) : ((v k 324 1155) = 0) → ((v k 108 385) = 0) → False := m3x01 (v k 324 1154) (v k 108 385) (eqAt k 54 1154)

private theorem l3181 (k : Nat) : ((v k 324 1157) = 1) → ((v k 324 1156) ≠ 0) → False := money10 (v k 324 1156) (eqAt k 54 1156)

private theorem l3183 (k : Nat) : ((v k 324 1157) = 2) → ((v k 324 1156) ≠ 0) → False := money20 (v k 324 1156) (eqAt k 54 1156)

private theorem l3184 (k : Nat) : ((v k 324 1157) = 2) → ((v k 324 1156) ≠ 1) → False := money21 (v k 324 1156) (eqAt k 54 1156)

private theorem l3186 (k : Nat) : ((v k 324 1157) = 3) → ((v k 324 1156) ≠ 0) → False := money30 (v k 324 1156) (eqAt k 54 1156)

private theorem l3188 (k : Nat) : ((v k 324 1157) = 3) → ((v k 324 1156) ≠ 2) → False := money32 (v k 324 1156) (eqAt k 54 1156)

private theorem l3194 (k : Nat) : ((v k 324 1158) = 1) → ((v k 108 386) = 1) → False := m23x12 (v k 324 1157) (v k 162 579) (v k 108 386) (eqAt k 54 1157)

private theorem l3208 (k : Nat) : ((v k 324 1164) = 0) → ((v k 162 582) = 0) → False := m23x01 (v k 324 1163) (v k 162 582) (v k 108 388) (eqAt k 54 1163)

private theorem l3209 (k : Nat) : ((v k 324 1164) = 0) → ((v k 108 388) = 0) → False := m23x02 (v k 324 1163) (v k 162 582) (v k 108 388) (eqAt k 54 1163)

private theorem l3227 (k : Nat) : ((v k 324 1165) = 1) → ((v k 324 1164) ≠ 0) → False := money10 (v k 324 1164) (eqAt k 54 1164)

private theorem l3229 (k : Nat) : ((v k 324 1165) = 2) → ((v k 324 1164) ≠ 0) → False := money20 (v k 324 1164) (eqAt k 54 1164)

private theorem l3232 (k : Nat) : ((v k 324 1165) = 3) → ((v k 324 1164) ≠ 0) → False := money30 (v k 324 1164) (eqAt k 54 1164)

private theorem l3235 (k : Nat) : ((v k 324 1166) = 0) → ((v k 324 1165) = 0) → False := m2x00 (v k 324 1165) (v k 162 583) (eqAt k 54 1165)

private theorem l3236 (k : Nat) : ((v k 324 1166) = 0) → ((v k 162 583) = 0) → False := m2x01 (v k 324 1165) (v k 162 583) (eqAt k 54 1165)

private theorem l3250 (k : Nat) : ((v k 324 1167) = 0) → ((v k 108 389) = 0) → False := m3x01 (v k 324 1166) (v k 108 389) (eqAt k 54 1166)

private theorem l3253 (k : Nat) : ((v k 324 1167) = 1) → ((v k 324 1166) ≠ 0) → ((v k 108 389) ≠ 0) → False := m3y10 (v k 324 1166) (v k 108 389) (eqAt k 54 1166)

private theorem l3257 (k : Nat) : ((v k 324 1167) = 2) → ((v k 324 1166) ≠ 1) → ((v k 108 389) ≠ 1) → False := m3y21 (v k 324 1166) (v k 108 389) (eqAt k 54 1166)

private theorem l3261 (k : Nat) : ((v k 324 1167) = 3) → ((v k 324 1166) ≠ 1) → ((v k 108 389) ≠ 1) → False := m3y31 (v k 324 1166) (v k 108 389) (eqAt k 54 1166)

private theorem l3264 (k : Nat) : ((v k 324 1170) = 0) → ((v k 162 585) = 0) → False := m23x01 (v k 324 1169) (v k 162 585) (v k 108 390) (eqAt k 54 1169)

private theorem l3283 (k : Nat) : ((v k 324 1171) = 1) → ((v k 324 1170) ≠ 0) → False := money10 (v k 324 1170) (eqAt k 54 1170)

private theorem l3285 (k : Nat) : ((v k 324 1171) = 2) → ((v k 324 1170) ≠ 0) → False := money20 (v k 324 1170) (eqAt k 54 1170)

private theorem l3286 (k : Nat) : ((v k 324 1171) = 2) → ((v k 324 1170) ≠ 1) → False := money21 (v k 324 1170) (eqAt k 54 1170)

private theorem l3288 (k : Nat) : ((v k 324 1171) = 3) → ((v k 324 1170) ≠ 0) → False := money30 (v k 324 1170) (eqAt k 54 1170)

private theorem l3291 (k : Nat) : ((v k 324 1172) = 0) → ((v k 324 1171) = 0) → False := m2x00 (v k 324 1171) (v k 162 586) (eqAt k 54 1171)

private theorem l3306 (k : Nat) : ((v k 324 1173) = 0) → ((v k 108 391) = 0) → False := m3x01 (v k 324 1172) (v k 108 391) (eqAt k 54 1172)

private theorem l3320 (k : Nat) : ((v k 324 1174) = 0) → ((v k 162 587) = 0) → False := m2x01 (v k 324 1173) (v k 162 587) (eqAt k 54 1173)

private theorem l3335 (k : Nat) : ((v k 324 1175) = 1) → ((v k 324 1174) ≠ 0) → False := money10 (v k 324 1174) (eqAt k 54 1174)

private theorem l3337 (k : Nat) : ((v k 324 1175) = 2) → ((v k 324 1174) ≠ 0) → False := money20 (v k 324 1174) (eqAt k 54 1174)

private theorem l3340 (k : Nat) : ((v k 324 1175) = 3) → ((v k 324 1174) ≠ 0) → False := money30 (v k 324 1174) (eqAt k 54 1174)

private theorem l3343 (k : Nat) : ((v k 324 1176) = 0) → ((v k 324 1175) = 0) → False := m23x00 (v k 324 1175) (v k 162 588) (v k 108 392) (eqAt k 54 1175)

private theorem l3363 (k : Nat) : ((v k 324 1177) = 1) → ((v k 324 1176) ≠ 0) → False := money10 (v k 324 1176) (eqAt k 54 1176)

private theorem l3365 (k : Nat) : ((v k 324 1177) = 2) → ((v k 324 1176) ≠ 0) → False := money20 (v k 324 1176) (eqAt k 54 1176)

private theorem l3368 (k : Nat) : ((v k 324 1177) = 3) → ((v k 324 1176) ≠ 0) → False := money30 (v k 324 1176) (eqAt k 54 1176)

private theorem l3371 (k : Nat) : ((v k 324 1178) = 0) → ((v k 324 1177) = 0) → False := m2x00 (v k 324 1177) (v k 162 589) (eqAt k 54 1177)

private theorem l3389 (k : Nat) : ((v k 324 1179) = 1) → ((v k 324 1178) ≠ 0) → ((v k 108 393) ≠ 0) → False := m3y10 (v k 324 1178) (v k 108 393) (eqAt k 54 1178)

private theorem l3392 (k : Nat) : ((v k 324 1179) = 2) → ((v k 324 1178) ≠ 0) → ((v k 108 393) ≠ 0) → False := m3y20 (v k 324 1178) (v k 108 393) (eqAt k 54 1178)

private theorem l3396 (k : Nat) : ((v k 324 1179) = 3) → ((v k 324 1178) ≠ 0) → ((v k 108 393) ≠ 0) → False := m3y30 (v k 324 1178) (v k 108 393) (eqAt k 54 1178)

private theorem l3400 (k : Nat) : ((v k 432 1524) = 0) → ((v k 216 762) = 0) → False := m23x01 (v k 432 1523) (v k 216 762) (v k 144 508) (eqAt k 72 1523)

private theorem l3419 (k : Nat) : ((v k 432 1525) = 1) → ((v k 432 1524) ≠ 0) → False := money10 (v k 432 1524) (eqAt k 72 1524)

private theorem l3421 (k : Nat) : ((v k 432 1525) = 2) → ((v k 432 1524) ≠ 0) → False := money20 (v k 432 1524) (eqAt k 72 1524)

private theorem l3424 (k : Nat) : ((v k 432 1525) = 3) → ((v k 432 1524) ≠ 0) → False := money30 (v k 432 1524) (eqAt k 72 1524)

private theorem l3426 (k : Nat) : ((v k 432 1525) = 3) → ((v k 432 1524) ≠ 2) → False := money32 (v k 432 1524) (eqAt k 72 1524)

private theorem l3427 (k : Nat) : ((v k 432 1526) = 0) → ((v k 432 1525) = 0) → False := m2x00 (v k 432 1525) (v k 216 763) (eqAt k 72 1525)

private theorem l3430 (k : Nat) : ((v k 432 1526) = 1) → ((v k 216 763) = 1) → False := m2x11 (v k 432 1525) (v k 216 763) (eqAt k 72 1525)

private theorem l3440 (k : Nat) : ((v k 432 1526) = 3) → ((v k 432 1525) ≠ 2) → ((v k 216 763) ≠ 2) → False := m2y32 (v k 432 1525) (v k 216 763) (eqAt k 72 1525)

private theorem l3445 (k : Nat) : ((v k 432 1527) = 1) → ((v k 432 1526) ≠ 0) → ((v k 144 509) ≠ 0) → False := m3y10 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l3446 (k : Nat) : ((v k 432 1527) = 2) → ((v k 432 1526) = 2) → False := m3x20 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l3452 (k : Nat) : ((v k 432 1527) = 3) → ((v k 432 1526) ≠ 0) → ((v k 144 509) ≠ 0) → False := m3y30 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l3453 (k : Nat) : ((v k 432 1527) = 3) → ((v k 432 1526) ≠ 1) → ((v k 144 509) ≠ 1) → False := m3y31 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l3454 (k : Nat) : ((v k 432 1527) = 3) → ((v k 432 1526) ≠ 2) → ((v k 144 509) ≠ 2) → False := m3y32 (v k 432 1526) (v k 144 509) (eqAt k 72 1526)

private theorem l3455 (k : Nat) : ((v k 432 1528) = 0) → ((v k 432 1527) = 0) → False := m2x00 (v k 432 1527) (v k 216 764) (eqAt k 72 1527)

private theorem l3471 (k : Nat) : ((v k 432 1529) = 1) → ((v k 432 1528) ≠ 0) → False := money10 (v k 432 1528) (eqAt k 72 1528)

private theorem l3473 (k : Nat) : ((v k 432 1529) = 2) → ((v k 432 1528) ≠ 0) → False := money20 (v k 432 1528) (eqAt k 72 1528)

private theorem l3474 (k : Nat) : ((v k 432 1529) = 2) → ((v k 432 1528) ≠ 1) → False := money21 (v k 432 1528) (eqAt k 72 1528)

private theorem l3476 (k : Nat) : ((v k 432 1529) = 3) → ((v k 432 1528) ≠ 0) → False := money30 (v k 432 1528) (eqAt k 72 1528)

private theorem l3477 (k : Nat) : ((v k 432 1529) = 3) → ((v k 432 1528) ≠ 1) → False := money31 (v k 432 1528) (eqAt k 72 1528)

private theorem l3479 (k : Nat) : ((v k 432 1530) = 0) → ((v k 432 1529) = 0) → False := m23x00 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l3483 (k : Nat) : ((v k 432 1530) = 1) → ((v k 216 765) = 1) → False := m23x11 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l3493 (k : Nat) : ((v k 432 1530) = 3) → ((v k 144 510) = 3) → False := m23x32 (v k 432 1529) (v k 216 765) (v k 144 510) (eqAt k 72 1529)

private theorem l3500 (k : Nat) : ((v k 432 1540) = 1) → ((v k 216 770) = 1) → False := m2x11 (v k 432 1539) (v k 216 770) (eqAt k 72 1539)

private theorem l3504 (k : Nat) : ((v k 432 1540) = 2) → ((v k 432 1539) ≠ 0) → ((v k 216 770) ≠ 0) → False := m2y20 (v k 432 1539) (v k 216 770) (eqAt k 72 1539)

private theorem l3508 (k : Nat) : ((v k 432 1540) = 3) → ((v k 432 1539) ≠ 0) → ((v k 216 770) ≠ 0) → False := m2y30 (v k 432 1539) (v k 216 770) (eqAt k 72 1539)

private theorem l3510 (k : Nat) : ((v k 432 1540) = 3) → ((v k 432 1539) ≠ 2) → ((v k 216 770) ≠ 2) → False := m2y32 (v k 432 1539) (v k 216 770) (eqAt k 72 1539)

private theorem l3511 (k : Nat) : ((v k 432 1541) = 0) → ((v k 432 1540) = 0) → False := monex00 (v k 432 1540) (eqAt k 72 1540)

private theorem l3527 (k : Nat) : ((v k 432 1542) = 1) → ((v k 432 1541) ≠ 0) → ((v k 216 771) ≠ 0) → ((v k 144 514) ≠ 0) → False := m23y10 (v k 432 1541) (v k 216 771) (v k 144 514) (eqAt k 72 1541)

private theorem l3531 (k : Nat) : ((v k 432 1542) = 2) → ((v k 432 1541) ≠ 0) → ((v k 216 771) ≠ 0) → ((v k 144 514) ≠ 0) → False := m23y20 (v k 432 1541) (v k 216 771) (v k 144 514) (eqAt k 72 1541)

private theorem l3536 (k : Nat) : ((v k 432 1542) = 3) → ((v k 432 1541) ≠ 0) → ((v k 216 771) ≠ 0) → ((v k 144 514) ≠ 0) → False := m23y30 (v k 432 1541) (v k 216 771) (v k 144 514) (eqAt k 72 1541)

private theorem l3539 (k : Nat) : ((v k 432 1543) = 0) → ((v k 432 1542) = 0) → False := monex00 (v k 432 1542) (eqAt k 72 1542)

private theorem l3544 (k : Nat) : ((v k 432 1543) = 2) → ((v k 432 1542) ≠ 1) → False := money21 (v k 432 1542) (eqAt k 72 1542)

private theorem l3548 (k : Nat) : ((v k 432 1543) = 3) → ((v k 432 1542) ≠ 2) → False := money32 (v k 432 1542) (eqAt k 72 1542)

private theorem l3550 (k : Nat) : ((v k 432 1544) = 0) → ((v k 216 772) = 0) → False := m2x01 (v k 432 1543) (v k 216 772) (eqAt k 72 1543)

private theorem l3551 (k : Nat) : ((v k 432 1544) = 1) → ((v k 432 1543) = 1) → False := m2x10 (v k 432 1543) (v k 216 772) (eqAt k 72 1543)

private theorem l3562 (k : Nat) : ((v k 432 1544) = 3) → ((v k 432 1543) ≠ 2) → ((v k 216 772) ≠ 2) → False := m2y32 (v k 432 1543) (v k 216 772) (eqAt k 72 1543)

private theorem l3564 (k : Nat) : ((v k 432 1551) = 0) → ((v k 144 517) = 0) → False := m3x01 (v k 432 1550) (v k 144 517) (eqAt k 72 1550)

private theorem l3581 (k : Nat) : ((v k 432 1552) = 1) → ((v k 432 1551) ≠ 0) → ((v k 216 776) ≠ 0) → False := m2y10 (v k 432 1551) (v k 216 776) (eqAt k 72 1551)

private theorem l3584 (k : Nat) : ((v k 432 1552) = 2) → ((v k 432 1551) ≠ 0) → ((v k 216 776) ≠ 0) → False := m2y20 (v k 432 1551) (v k 216 776) (eqAt k 72 1551)

private theorem l3588 (k : Nat) : ((v k 432 1552) = 3) → ((v k 432 1551) ≠ 0) → ((v k 216 776) ≠ 0) → False := m2y30 (v k 432 1551) (v k 216 776) (eqAt k 72 1551)

private theorem l3591 (k : Nat) : ((v k 432 1553) = 0) → ((v k 432 1552) = 0) → False := monex00 (v k 432 1552) (eqAt k 72 1552)

private theorem l3602 (k : Nat) : ((v k 432 1554) = 0) → ((v k 216 777) = 0) → False := m23x01 (v k 432 1553) (v k 216 777) (v k 144 518) (eqAt k 72 1553)

private theorem l3606 (k : Nat) : ((v k 432 1554) = 1) → ((v k 144 518) = 1) → False := m23x12 (v k 432 1553) (v k 216 777) (v k 144 518) (eqAt k 72 1553)

private theorem l3611 (k : Nat) : ((v k 432 1554) = 2) → ((v k 432 1553) ≠ 0) → ((v k 216 777) ≠ 0) → ((v k 144 518) ≠ 0) → False := m23y20 (v k 432 1553) (v k 216 777) (v k 144 518) (eqAt k 72 1553)

private theorem l3616 (k : Nat) : ((v k 432 1554) = 3) → ((v k 432 1553) ≠ 0) → ((v k 216 777) ≠ 0) → ((v k 144 518) ≠ 0) → False := m23y30 (v k 432 1553) (v k 216 777) (v k 144 518) (eqAt k 72 1553)

private theorem l3619 (k : Nat) : ((v k 432 1555) = 0) → ((v k 432 1554) = 0) → False := monex00 (v k 432 1554) (eqAt k 72 1554)

private theorem l3621 (k : Nat) : ((v k 432 1555) = 1) → ((v k 432 1554) ≠ 0) → False := money10 (v k 432 1554) (eqAt k 72 1554)

private theorem l3623 (k : Nat) : ((v k 432 1555) = 2) → ((v k 432 1554) ≠ 0) → False := money20 (v k 432 1554) (eqAt k 72 1554)

private theorem l3624 (k : Nat) : ((v k 432 1555) = 2) → ((v k 432 1554) ≠ 1) → False := money21 (v k 432 1554) (eqAt k 72 1554)

private theorem l3626 (k : Nat) : ((v k 432 1555) = 3) → ((v k 432 1554) ≠ 0) → False := money30 (v k 432 1554) (eqAt k 72 1554)

private theorem l3627 (k : Nat) : ((v k 432 1555) = 3) → ((v k 432 1554) ≠ 1) → False := money31 (v k 432 1554) (eqAt k 72 1554)

private theorem l3629 (k : Nat) : ((v k 432 1556) = 0) → ((v k 432 1555) = 0) → False := m2x00 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3630 (k : Nat) : ((v k 432 1556) = 0) → ((v k 216 778) = 0) → False := m2x01 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3631 (k : Nat) : ((v k 432 1556) = 1) → ((v k 432 1555) = 1) → False := m2x10 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3632 (k : Nat) : ((v k 432 1556) = 1) → ((v k 216 778) = 1) → False := m2x11 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3642 (k : Nat) : ((v k 432 1556) = 3) → ((v k 432 1555) ≠ 2) → ((v k 216 778) ≠ 2) → False := m2y32 (v k 432 1555) (v k 216 778) (eqAt k 72 1555)

private theorem l3645 (k : Nat) : ((v k 432 1557) = 1) → ((v k 432 1556) = 1) → False := m3x10 (v k 432 1556) (v k 144 519) (eqAt k 72 1556)

private theorem l3650 (k : Nat) : ((v k 432 1557) = 2) → ((v k 432 1556) ≠ 0) → ((v k 144 519) ≠ 0) → False := m3y20 (v k 432 1556) (v k 144 519) (eqAt k 72 1556)

private theorem l3654 (k : Nat) : ((v k 432 1557) = 3) → ((v k 432 1556) ≠ 0) → ((v k 144 519) ≠ 0) → False := m3y30 (v k 432 1556) (v k 144 519) (eqAt k 72 1556)

private theorem l3656 (k : Nat) : ((v k 432 1557) = 3) → ((v k 432 1556) ≠ 2) → ((v k 144 519) ≠ 2) → False := m3y32 (v k 432 1556) (v k 144 519) (eqAt k 72 1556)

private theorem l3657 (k : Nat) : ((v k 432 1558) = 0) → ((v k 432 1557) = 0) → False := m2x00 (v k 432 1557) (v k 216 779) (eqAt k 72 1557)

private theorem l3658 (k : Nat) : ((v k 432 1558) = 0) → ((v k 216 779) = 0) → False := m2x01 (v k 432 1557) (v k 216 779) (eqAt k 72 1557)

private theorem l3660 (k : Nat) : ((v k 432 1558) = 1) → ((v k 216 779) = 1) → False := m2x11 (v k 432 1557) (v k 216 779) (eqAt k 72 1557)

private theorem l3670 (k : Nat) : ((v k 432 1558) = 3) → ((v k 432 1557) ≠ 2) → ((v k 216 779) ≠ 2) → False := m2y32 (v k 432 1557) (v k 216 779) (eqAt k 72 1557)

private theorem l3673 (k : Nat) : ((v k 432 1559) = 1) → ((v k 432 1558) ≠ 0) → False := money10 (v k 432 1558) (eqAt k 72 1558)

private theorem l3675 (k : Nat) : ((v k 432 1559) = 2) → ((v k 432 1558) ≠ 0) → False := money20 (v k 432 1558) (eqAt k 72 1558)

private theorem l3678 (k : Nat) : ((v k 432 1559) = 3) → ((v k 432 1558) ≠ 0) → False := money30 (v k 432 1558) (eqAt k 72 1558)

private theorem l3681 (k : Nat) : ((v k 432 1560) = 0) → ((v k 432 1559) = 0) → False := m23x00 (v k 432 1559) (v k 216 780) (v k 144 520) (eqAt k 72 1559)

private theorem l3701 (k : Nat) : ((v k 432 1561) = 1) → ((v k 432 1560) ≠ 0) → False := money10 (v k 432 1560) (eqAt k 72 1560)

private theorem l3710 (k : Nat) : ((v k 432 1562) = 0) → ((v k 216 781) = 0) → False := m2x01 (v k 432 1561) (v k 216 781) (eqAt k 72 1561)

private theorem l3717 (k : Nat) : ((v k 432 1562) = 2) → ((v k 432 1561) ≠ 1) → ((v k 216 781) ≠ 1) → False := m2y21 (v k 432 1561) (v k 216 781) (eqAt k 72 1561)

private theorem l3721 (k : Nat) : ((v k 432 1562) = 3) → ((v k 432 1561) ≠ 1) → ((v k 216 781) ≠ 1) → False := m2y31 (v k 432 1561) (v k 216 781) (eqAt k 72 1561)

private theorem l3725 (k : Nat) : ((v k 432 1563) = 1) → ((v k 432 1562) = 1) → False := m3x10 (v k 432 1562) (v k 144 521) (eqAt k 72 1562)

private theorem l3730 (k : Nat) : ((v k 432 1563) = 2) → ((v k 432 1562) ≠ 0) → ((v k 144 521) ≠ 0) → False := m3y20 (v k 432 1562) (v k 144 521) (eqAt k 72 1562)

private theorem l3734 (k : Nat) : ((v k 432 1563) = 3) → ((v k 432 1562) ≠ 0) → ((v k 144 521) ≠ 0) → False := m3y30 (v k 432 1562) (v k 144 521) (eqAt k 72 1562)

private theorem l3737 (k : Nat) : ((v k 432 1564) = 0) → ((v k 432 1563) = 0) → False := m2x00 (v k 432 1563) (v k 216 782) (eqAt k 72 1563)

private theorem l3740 (k : Nat) : ((v k 432 1564) = 1) → ((v k 216 782) = 1) → False := m2x11 (v k 432 1563) (v k 216 782) (eqAt k 72 1563)

private theorem l3750 (k : Nat) : ((v k 432 1564) = 3) → ((v k 432 1563) ≠ 2) → ((v k 216 782) ≠ 2) → False := m2y32 (v k 432 1563) (v k 216 782) (eqAt k 72 1563)

private theorem l3752 (k : Nat) : ((v k 432 1566) = 0) → ((v k 216 783) = 0) → False := m23x01 (v k 432 1565) (v k 216 783) (v k 144 522) (eqAt k 72 1565)

private theorem l3771 (k : Nat) : ((v k 432 1567) = 1) → ((v k 432 1566) ≠ 0) → False := money10 (v k 432 1566) (eqAt k 72 1566)

private theorem l3773 (k : Nat) : ((v k 432 1567) = 2) → ((v k 432 1566) ≠ 0) → False := money20 (v k 432 1566) (eqAt k 72 1566)

private theorem l3774 (k : Nat) : ((v k 432 1567) = 2) → ((v k 432 1566) ≠ 1) → False := money21 (v k 432 1566) (eqAt k 72 1566)

private theorem l3776 (k : Nat) : ((v k 432 1567) = 3) → ((v k 432 1566) ≠ 0) → False := money30 (v k 432 1566) (eqAt k 72 1566)

private theorem l3777 (k : Nat) : ((v k 432 1567) = 3) → ((v k 432 1566) ≠ 1) → False := money31 (v k 432 1566) (eqAt k 72 1566)

private theorem l3779 (k : Nat) : ((v k 432 1568) = 0) → ((v k 432 1567) = 0) → False := m2x00 (v k 432 1567) (v k 216 784) (eqAt k 72 1567)

private theorem l3787 (k : Nat) : ((v k 432 1568) = 2) → ((v k 432 1567) ≠ 1) → ((v k 216 784) ≠ 1) → False := m2y21 (v k 432 1567) (v k 216 784) (eqAt k 72 1567)

private theorem l3791 (k : Nat) : ((v k 432 1568) = 3) → ((v k 432 1567) ≠ 1) → ((v k 216 784) ≠ 1) → False := m2y31 (v k 432 1567) (v k 216 784) (eqAt k 72 1567)

private theorem l3794 (k : Nat) : ((v k 432 1569) = 0) → ((v k 144 523) = 0) → False := m3x01 (v k 432 1568) (v k 144 523) (eqAt k 72 1568)

private theorem l3795 (k : Nat) : ((v k 432 1569) = 1) → ((v k 432 1568) = 1) → False := m3x10 (v k 432 1568) (v k 144 523) (eqAt k 72 1568)

private theorem l3806 (k : Nat) : ((v k 432 1569) = 3) → ((v k 432 1568) ≠ 2) → ((v k 144 523) ≠ 2) → False := m3y32 (v k 432 1568) (v k 144 523) (eqAt k 72 1568)

private theorem l3808 (k : Nat) : ((v k 432 1570) = 0) → ((v k 216 785) = 0) → False := m2x01 (v k 432 1569) (v k 216 785) (eqAt k 72 1569)

private theorem l3811 (k : Nat) : ((v k 432 1570) = 1) → ((v k 432 1569) ≠ 0) → ((v k 216 785) ≠ 0) → False := m2y10 (v k 432 1569) (v k 216 785) (eqAt k 72 1569)

private theorem l3812 (k : Nat) : ((v k 432 1570) = 2) → ((v k 432 1569) = 2) → False := m2x20 (v k 432 1569) (v k 216 785) (eqAt k 72 1569)

private theorem l3819 (k : Nat) : ((v k 432 1570) = 3) → ((v k 432 1569) ≠ 1) → ((v k 216 785) ≠ 1) → False := m2y31 (v k 432 1569) (v k 216 785) (eqAt k 72 1569)

private theorem l3822 (k : Nat) : ((v k 432 1572) = 0) → ((v k 216 786) = 0) → False := m23x01 (v k 432 1571) (v k 216 786) (v k 144 524) (eqAt k 72 1571)

private theorem l3841 (k : Nat) : ((v k 432 1573) = 1) → ((v k 432 1572) ≠ 0) → False := money10 (v k 432 1572) (eqAt k 72 1572)

private theorem l3843 (k : Nat) : ((v k 432 1573) = 2) → ((v k 432 1572) ≠ 0) → False := money20 (v k 432 1572) (eqAt k 72 1572)

private theorem l3844 (k : Nat) : ((v k 432 1573) = 2) → ((v k 432 1572) ≠ 1) → False := money21 (v k 432 1572) (eqAt k 72 1572)

private theorem l3846 (k : Nat) : ((v k 432 1573) = 3) → ((v k 432 1572) ≠ 0) → False := money30 (v k 432 1572) (eqAt k 72 1572)

private theorem l3848 (k : Nat) : ((v k 432 1573) = 3) → ((v k 432 1572) ≠ 2) → False := money32 (v k 432 1572) (eqAt k 72 1572)

private theorem l3849 (k : Nat) : ((v k 432 1574) = 0) → ((v k 432 1573) = 0) → False := m2x00 (v k 432 1573) (v k 216 787) (eqAt k 72 1573)

private theorem l3852 (k : Nat) : ((v k 432 1574) = 1) → ((v k 216 787) = 1) → False := m2x11 (v k 432 1573) (v k 216 787) (eqAt k 72 1573)

private theorem l3862 (k : Nat) : ((v k 432 1574) = 3) → ((v k 432 1573) ≠ 2) → ((v k 216 787) ≠ 2) → False := m2y32 (v k 432 1573) (v k 216 787) (eqAt k 72 1573)

private theorem l3864 (k : Nat) : ((v k 648 2294) = 0) → ((v k 324 1147) = 0) → False := m2x01 (v k 648 2293) (v k 324 1147) (eqAt k 108 2293)

private theorem l3881 (k : Nat) : ((v k 648 2295) = 1) → ((v k 648 2294) ≠ 0) → ((v k 216 765) ≠ 0) → False := m3y10 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l3884 (k : Nat) : ((v k 648 2295) = 2) → ((v k 648 2294) ≠ 0) → ((v k 216 765) ≠ 0) → False := m3y20 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l3888 (k : Nat) : ((v k 648 2295) = 3) → ((v k 648 2294) ≠ 0) → ((v k 216 765) ≠ 0) → False := m3y30 (v k 648 2294) (v k 216 765) (eqAt k 108 2294)

private theorem l3892 (k : Nat) : ((v k 648 2307) = 0) → ((v k 216 769) = 0) → False := m3x01 (v k 648 2306) (v k 216 769) (eqAt k 108 2306)

private theorem l3909 (k : Nat) : ((v k 648 2308) = 1) → ((v k 648 2307) ≠ 0) → ((v k 324 1154) ≠ 0) → False := m2y10 (v k 648 2307) (v k 324 1154) (eqAt k 108 2307)

private theorem l3912 (k : Nat) : ((v k 648 2308) = 2) → ((v k 648 2307) ≠ 0) → ((v k 324 1154) ≠ 0) → False := m2y20 (v k 648 2307) (v k 324 1154) (eqAt k 108 2307)

private theorem l3916 (k : Nat) : ((v k 648 2308) = 3) → ((v k 648 2307) ≠ 0) → ((v k 324 1154) ≠ 0) → False := m2y30 (v k 648 2307) (v k 324 1154) (eqAt k 108 2307)

private theorem l3919 (k : Nat) : ((v k 648 2309) = 0) → ((v k 648 2308) = 0) → False := monex00 (v k 648 2308) (eqAt k 108 2308)

private theorem l3929 (k : Nat) : ((v k 648 2310) = 0) → ((v k 648 2309) = 0) → False := m23x00 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3934 (k : Nat) : ((v k 648 2310) = 1) → ((v k 216 770) = 1) → False := m23x12 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3939 (k : Nat) : ((v k 648 2310) = 2) → ((v k 648 2309) ≠ 0) → ((v k 324 1155) ≠ 0) → ((v k 216 770) ≠ 0) → False := m23y20 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3944 (k : Nat) : ((v k 648 2310) = 3) → ((v k 648 2309) ≠ 0) → ((v k 324 1155) ≠ 0) → ((v k 216 770) ≠ 0) → False := m23y30 (v k 648 2309) (v k 324 1155) (v k 216 770) (eqAt k 108 2309)

private theorem l3948 (k : Nat) : ((v k 648 2312) = 0) → ((v k 324 1156) = 0) → False := m2x01 (v k 648 2311) (v k 324 1156) (eqAt k 108 2311)

private theorem l3965 (k : Nat) : ((v k 648 2313) = 1) → ((v k 648 2312) ≠ 0) → ((v k 216 771) ≠ 0) → False := m3y10 (v k 648 2312) (v k 216 771) (eqAt k 108 2312)

private theorem l3968 (k : Nat) : ((v k 648 2313) = 2) → ((v k 648 2312) ≠ 0) → ((v k 216 771) ≠ 0) → False := m3y20 (v k 648 2312) (v k 216 771) (eqAt k 108 2312)

private theorem l3972 (k : Nat) : ((v k 648 2313) = 3) → ((v k 648 2312) ≠ 0) → ((v k 216 771) ≠ 0) → False := m3y30 (v k 648 2312) (v k 216 771) (eqAt k 108 2312)

private theorem l3975 (k : Nat) : ((v k 648 2314) = 0) → ((v k 648 2313) = 0) → False := m2x00 (v k 648 2313) (v k 324 1157) (eqAt k 108 2313)

private theorem l3976 (k : Nat) : ((v k 648 2314) = 0) → ((v k 324 1157) = 0) → False := m2x01 (v k 648 2313) (v k 324 1157) (eqAt k 108 2313)

private theorem l3991 (k : Nat) : ((v k 648 2315) = 1) → ((v k 648 2314) ≠ 0) → False := money10 (v k 648 2314) (eqAt k 108 2314)

private theorem l3993 (k : Nat) : ((v k 648 2315) = 2) → ((v k 648 2314) ≠ 0) → False := money20 (v k 648 2314) (eqAt k 108 2314)

private theorem l3994 (k : Nat) : ((v k 648 2315) = 2) → ((v k 648 2314) ≠ 1) → False := money21 (v k 648 2314) (eqAt k 108 2314)

private theorem l3996 (k : Nat) : ((v k 648 2315) = 3) → ((v k 648 2314) ≠ 0) → False := money30 (v k 648 2314) (eqAt k 108 2314)

private theorem l3998 (k : Nat) : ((v k 648 2315) = 3) → ((v k 648 2314) ≠ 2) → False := money32 (v k 648 2314) (eqAt k 108 2314)

private theorem l4001 (k : Nat) : ((v k 648 2316) = 0) → ((v k 216 772) = 0) → False := m23x02 (v k 648 2315) (v k 324 1158) (v k 216 772) (eqAt k 108 2315)

private theorem l4010 (k : Nat) : ((v k 648 2316) = 2) → ((v k 648 2315) ≠ 1) → ((v k 324 1158) ≠ 1) → ((v k 216 772) ≠ 1) → False := m23y21 (v k 648 2315) (v k 324 1158) (v k 216 772) (eqAt k 108 2315)

private theorem l4015 (k : Nat) : ((v k 648 2316) = 3) → ((v k 648 2315) ≠ 1) → ((v k 324 1158) ≠ 1) → ((v k 216 772) ≠ 1) → False := m23y31 (v k 648 2315) (v k 324 1158) (v k 216 772) (eqAt k 108 2315)

private theorem l4016 (k : Nat) : ((v k 648 2316) = 3) → ((v k 648 2315) ≠ 2) → ((v k 324 1158) ≠ 2) → ((v k 216 772) ≠ 2) → False := m23y32 (v k 648 2315) (v k 324 1158) (v k 216 772) (eqAt k 108 2315)

private theorem l4018 (k : Nat) : ((v k 648 2330) = 0) → ((v k 324 1165) = 0) → False := m2x01 (v k 648 2329) (v k 324 1165) (eqAt k 108 2329)

private theorem l4032 (k : Nat) : ((v k 648 2331) = 0) → ((v k 216 777) = 0) → False := m3x01 (v k 648 2330) (v k 216 777) (eqAt k 108 2330)

private theorem l4035 (k : Nat) : ((v k 648 2331) = 1) → ((v k 648 2330) ≠ 0) → ((v k 216 777) ≠ 0) → False := m3y10 (v k 648 2330) (v k 216 777) (eqAt k 108 2330)

private theorem l4038 (k : Nat) : ((v k 648 2331) = 2) → ((v k 648 2330) ≠ 0) → ((v k 216 777) ≠ 0) → False := m3y20 (v k 648 2330) (v k 216 777) (eqAt k 108 2330)

private theorem l4042 (k : Nat) : ((v k 648 2331) = 3) → ((v k 648 2330) ≠ 0) → ((v k 216 777) ≠ 0) → False := m3y30 (v k 648 2330) (v k 216 777) (eqAt k 108 2330)

private theorem l4043 (k : Nat) : ((v k 648 2331) = 3) → ((v k 648 2330) ≠ 1) → ((v k 216 777) ≠ 1) → False := m3y31 (v k 648 2330) (v k 216 777) (eqAt k 108 2330)

private theorem l4044 (k : Nat) : ((v k 648 2331) = 3) → ((v k 648 2330) ≠ 2) → ((v k 216 777) ≠ 2) → False := m3y32 (v k 648 2330) (v k 216 777) (eqAt k 108 2330)

private theorem l4045 (k : Nat) : ((v k 648 2332) = 0) → ((v k 648 2331) = 0) → False := m2x00 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l4048 (k : Nat) : ((v k 648 2332) = 1) → ((v k 324 1166) = 1) → False := m2x11 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l4049 (k : Nat) : ((v k 648 2332) = 1) → ((v k 648 2331) ≠ 0) → ((v k 324 1166) ≠ 0) → False := m2y10 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l4052 (k : Nat) : ((v k 648 2332) = 2) → ((v k 648 2331) ≠ 0) → ((v k 324 1166) ≠ 0) → False := m2y20 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l4056 (k : Nat) : ((v k 648 2332) = 3) → ((v k 648 2331) ≠ 0) → ((v k 324 1166) ≠ 0) → False := m2y30 (v k 648 2331) (v k 324 1166) (eqAt k 108 2331)

private theorem l4059 (k : Nat) : ((v k 648 2333) = 0) → ((v k 648 2332) = 0) → False := monex00 (v k 648 2332) (eqAt k 108 2332)

private theorem l4061 (k : Nat) : ((v k 648 2333) = 1) → ((v k 648 2332) ≠ 0) → False := money10 (v k 648 2332) (eqAt k 108 2332)

private theorem l4063 (k : Nat) : ((v k 648 2333) = 2) → ((v k 648 2332) ≠ 0) → False := money20 (v k 648 2332) (eqAt k 108 2332)

private theorem l4064 (k : Nat) : ((v k 648 2333) = 2) → ((v k 648 2332) ≠ 1) → False := money21 (v k 648 2332) (eqAt k 108 2332)

private theorem l4066 (k : Nat) : ((v k 648 2333) = 3) → ((v k 648 2332) ≠ 0) → False := money30 (v k 648 2332) (eqAt k 108 2332)

private theorem l4068 (k : Nat) : ((v k 648 2333) = 3) → ((v k 648 2332) ≠ 2) → False := money32 (v k 648 2332) (eqAt k 108 2332)

private theorem l4069 (k : Nat) : ((v k 648 2334) = 0) → ((v k 648 2333) = 0) → False := m23x00 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4073 (k : Nat) : ((v k 648 2334) = 1) → ((v k 324 1167) = 1) → False := m23x11 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4074 (k : Nat) : ((v k 648 2334) = 1) → ((v k 216 778) = 1) → False := m23x12 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4079 (k : Nat) : ((v k 648 2334) = 2) → ((v k 648 2333) ≠ 0) → ((v k 324 1167) ≠ 0) → ((v k 216 778) ≠ 0) → False := m23y20 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4080 (k : Nat) : ((v k 648 2334) = 2) → ((v k 648 2333) ≠ 1) → ((v k 324 1167) ≠ 1) → ((v k 216 778) ≠ 1) → False := m23y21 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4084 (k : Nat) : ((v k 648 2334) = 3) → ((v k 648 2333) ≠ 0) → ((v k 324 1167) ≠ 0) → ((v k 216 778) ≠ 0) → False := m23y30 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4085 (k : Nat) : ((v k 648 2334) = 3) → ((v k 648 2333) ≠ 1) → ((v k 324 1167) ≠ 1) → ((v k 216 778) ≠ 1) → False := m23y31 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4086 (k : Nat) : ((v k 648 2334) = 3) → ((v k 648 2333) ≠ 2) → ((v k 324 1167) ≠ 2) → ((v k 216 778) ≠ 2) → False := m23y32 (v k 648 2333) (v k 324 1167) (v k 216 778) (eqAt k 108 2333)

private theorem l4089 (k : Nat) : ((v k 648 2335) = 1) → ((v k 648 2334) ≠ 0) → False := money10 (v k 648 2334) (eqAt k 108 2334)

private theorem l4091 (k : Nat) : ((v k 648 2335) = 2) → ((v k 648 2334) ≠ 0) → False := money20 (v k 648 2334) (eqAt k 108 2334)

private theorem l4094 (k : Nat) : ((v k 648 2335) = 3) → ((v k 648 2334) ≠ 0) → False := money30 (v k 648 2334) (eqAt k 108 2334)

private theorem l4097 (k : Nat) : ((v k 648 2336) = 0) → ((v k 648 2335) = 0) → False := m2x00 (v k 648 2335) (v k 324 1168) (eqAt k 108 2335)

private theorem l4115 (k : Nat) : ((v k 648 2337) = 1) → ((v k 648 2336) ≠ 0) → ((v k 216 779) ≠ 0) → False := m3y10 (v k 648 2336) (v k 216 779) (eqAt k 108 2336)

private theorem l4118 (k : Nat) : ((v k 648 2337) = 2) → ((v k 648 2336) ≠ 0) → ((v k 216 779) ≠ 0) → False := m3y20 (v k 648 2336) (v k 216 779) (eqAt k 108 2336)

private theorem l4122 (k : Nat) : ((v k 648 2337) = 3) → ((v k 648 2336) ≠ 0) → ((v k 216 779) ≠ 0) → False := m3y30 (v k 648 2336) (v k 216 779) (eqAt k 108 2336)

private theorem l4126 (k : Nat) : ((v k 648 2343) = 0) → ((v k 216 781) = 0) → False := m3x01 (v k 648 2342) (v k 216 781) (eqAt k 108 2342)

private theorem l4143 (k : Nat) : ((v k 648 2344) = 1) → ((v k 648 2343) ≠ 0) → ((v k 324 1172) ≠ 0) → False := m2y10 (v k 648 2343) (v k 324 1172) (eqAt k 108 2343)

private theorem l4146 (k : Nat) : ((v k 648 2344) = 2) → ((v k 648 2343) ≠ 0) → ((v k 324 1172) ≠ 0) → False := m2y20 (v k 648 2343) (v k 324 1172) (eqAt k 108 2343)

private theorem l4150 (k : Nat) : ((v k 648 2344) = 3) → ((v k 648 2343) ≠ 0) → ((v k 324 1172) ≠ 0) → False := m2y30 (v k 648 2343) (v k 324 1172) (eqAt k 108 2343)

private theorem l4153 (k : Nat) : ((v k 648 2345) = 0) → ((v k 648 2344) = 0) → False := monex00 (v k 648 2344) (eqAt k 108 2344)

private theorem l4158 (k : Nat) : ((v k 648 2345) = 2) → ((v k 648 2344) ≠ 1) → False := money21 (v k 648 2344) (eqAt k 108 2344)

private theorem l4161 (k : Nat) : ((v k 648 2345) = 3) → ((v k 648 2344) ≠ 1) → False := money31 (v k 648 2344) (eqAt k 108 2344)

private theorem l4168 (k : Nat) : ((v k 648 2346) = 1) → ((v k 216 782) = 1) → False := m23x12 (v k 648 2345) (v k 324 1173) (v k 216 782) (eqAt k 108 2345)

private theorem l4173 (k : Nat) : ((v k 648 2346) = 2) → ((v k 648 2345) ≠ 0) → ((v k 324 1173) ≠ 0) → ((v k 216 782) ≠ 0) → False := m23y20 (v k 648 2345) (v k 324 1173) (v k 216 782) (eqAt k 108 2345)

private theorem l4178 (k : Nat) : ((v k 648 2346) = 3) → ((v k 648 2345) ≠ 0) → ((v k 324 1173) ≠ 0) → ((v k 216 782) ≠ 0) → False := m23y30 (v k 648 2345) (v k 324 1173) (v k 216 782) (eqAt k 108 2345)

private theorem l4182 (k : Nat) : ((v k 648 2350) = 0) → ((v k 324 1175) = 0) → False := m2x01 (v k 648 2349) (v k 324 1175) (eqAt k 108 2349)

private theorem l4197 (k : Nat) : ((v k 648 2351) = 1) → ((v k 648 2350) ≠ 0) → False := money10 (v k 648 2350) (eqAt k 108 2350)

private theorem l4199 (k : Nat) : ((v k 648 2351) = 2) → ((v k 648 2350) ≠ 0) → False := money20 (v k 648 2350) (eqAt k 108 2350)

private theorem l4202 (k : Nat) : ((v k 648 2351) = 3) → ((v k 648 2350) ≠ 0) → False := money30 (v k 648 2350) (eqAt k 108 2350)

private theorem l4205 (k : Nat) : ((v k 648 2352) = 0) → ((v k 648 2351) = 0) → False := m23x00 (v k 648 2351) (v k 324 1176) (v k 216 784) (eqAt k 108 2351)

private theorem l4206 (k : Nat) : ((v k 648 2352) = 0) → ((v k 324 1176) = 0) → False := m23x01 (v k 648 2351) (v k 324 1176) (v k 216 784) (eqAt k 108 2351)

private theorem l4225 (k : Nat) : ((v k 648 2353) = 1) → ((v k 648 2352) ≠ 0) → False := money10 (v k 648 2352) (eqAt k 108 2352)

private theorem l4227 (k : Nat) : ((v k 648 2353) = 2) → ((v k 648 2352) ≠ 0) → False := money20 (v k 648 2352) (eqAt k 108 2352)

private theorem l4230 (k : Nat) : ((v k 648 2353) = 3) → ((v k 648 2352) ≠ 0) → False := money30 (v k 648 2352) (eqAt k 108 2352)

private theorem l4232 (k : Nat) : ((v k 648 2353) = 3) → ((v k 648 2352) ≠ 2) → False := money32 (v k 648 2352) (eqAt k 108 2352)

private theorem l4233 (k : Nat) : ((v k 648 2354) = 0) → ((v k 648 2353) = 0) → False := m2x00 (v k 648 2353) (v k 324 1177) (eqAt k 108 2353)

private theorem l4234 (k : Nat) : ((v k 648 2354) = 0) → ((v k 324 1177) = 0) → False := m2x01 (v k 648 2353) (v k 324 1177) (eqAt k 108 2353)

private theorem l4241 (k : Nat) : ((v k 648 2354) = 2) → ((v k 648 2353) ≠ 1) → ((v k 324 1177) ≠ 1) → False := m2y21 (v k 648 2353) (v k 324 1177) (eqAt k 108 2353)

private theorem l4245 (k : Nat) : ((v k 648 2354) = 3) → ((v k 648 2353) ≠ 1) → ((v k 324 1177) ≠ 1) → False := m2y31 (v k 648 2353) (v k 324 1177) (eqAt k 108 2353)

private theorem l4248 (k : Nat) : ((v k 648 2355) = 0) → ((v k 216 785) = 0) → False := m3x01 (v k 648 2354) (v k 216 785) (eqAt k 108 2354)

private theorem l4249 (k : Nat) : ((v k 648 2355) = 1) → ((v k 648 2354) = 1) → False := m3x10 (v k 648 2354) (v k 216 785) (eqAt k 108 2354)

private theorem l4260 (k : Nat) : ((v k 648 2355) = 3) → ((v k 648 2354) ≠ 2) → ((v k 216 785) ≠ 2) → False := m3y32 (v k 648 2354) (v k 216 785) (eqAt k 108 2354)

private theorem l4262 (k : Nat) : ((v k 648 2358) = 0) → ((v k 324 1179) = 0) → False := m23x01 (v k 648 2357) (v k 324 1179) (v k 216 786) (eqAt k 108 2357)

private theorem l4281 (k : Nat) : ((v k 648 2359) = 1) → ((v k 648 2358) ≠ 0) → False := money10 (v k 648 2358) (eqAt k 108 2358)

private theorem l4283 (k : Nat) : ((v k 648 2359) = 2) → ((v k 648 2358) ≠ 0) → False := money20 (v k 648 2358) (eqAt k 108 2358)

private theorem l4286 (k : Nat) : ((v k 648 2359) = 3) → ((v k 648 2358) ≠ 0) → False := money30 (v k 648 2358) (eqAt k 108 2358)

private theorem l4288 (k : Nat) : ((v k 648 2359) = 3) → ((v k 648 2358) ≠ 2) → False := money32 (v k 648 2358) (eqAt k 108 2358)

private theorem l4289 (k : Nat) : ((v k 648 2360) = 0) → ((v k 648 2359) = 0) → False := m2x00 (v k 648 2359) (v k 324 1180) (eqAt k 108 2359)

private theorem l4307 (k : Nat) : ((v k 648 2361) = 1) → ((v k 648 2360) ≠ 0) → ((v k 216 787) ≠ 0) → False := m3y10 (v k 648 2360) (v k 216 787) (eqAt k 108 2360)

private theorem l4310 (k : Nat) : ((v k 648 2361) = 2) → ((v k 648 2360) ≠ 0) → ((v k 216 787) ≠ 0) → False := m3y20 (v k 648 2360) (v k 216 787) (eqAt k 108 2360)

private theorem l4314 (k : Nat) : ((v k 648 2361) = 3) → ((v k 648 2360) ≠ 0) → ((v k 216 787) ≠ 0) → False := m3y30 (v k 648 2360) (v k 216 787) (eqAt k 108 2360)

private theorem l4318 (k : Nat) : ((v k 1296 4587) = 0) → ((v k 432 1529) = 0) → False := m3x01 (v k 1296 4586) (v k 432 1529) (eqAt k 216 4586)

private theorem l4335 (k : Nat) : ((v k 1296 4588) = 1) → ((v k 1296 4587) ≠ 0) → ((v k 648 2294) ≠ 0) → False := m2y10 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l4338 (k : Nat) : ((v k 1296 4588) = 2) → ((v k 1296 4587) ≠ 0) → ((v k 648 2294) ≠ 0) → False := m2y20 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l4342 (k : Nat) : ((v k 1296 4588) = 3) → ((v k 1296 4587) ≠ 0) → ((v k 648 2294) ≠ 0) → False := m2y30 (v k 1296 4587) (v k 648 2294) (eqAt k 216 4587)

private theorem l4345 (k : Nat) : ((v k 1296 4589) = 0) → ((v k 1296 4588) = 0) → False := monex00 (v k 1296 4588) (eqAt k 216 4588)

private theorem l4350 (k : Nat) : ((v k 1296 4589) = 2) → ((v k 1296 4588) ≠ 1) → False := money21 (v k 1296 4588) (eqAt k 216 4588)

private theorem l4352 (k : Nat) : ((v k 1296 4589) = 3) → ((v k 1296 4588) ≠ 0) → False := money30 (v k 1296 4588) (eqAt k 216 4588)

private theorem l4354 (k : Nat) : ((v k 1296 4589) = 3) → ((v k 1296 4588) ≠ 2) → False := money32 (v k 1296 4588) (eqAt k 216 4588)

private theorem l4356 (k : Nat) : ((v k 1296 4590) = 0) → ((v k 648 2295) = 0) → False := m23x01 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l4358 (k : Nat) : ((v k 1296 4590) = 1) → ((v k 1296 4589) = 1) → False := m23x10 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l4364 (k : Nat) : ((v k 1296 4590) = 2) → ((v k 432 1530) = 2) → False := m23x22 (v k 1296 4589) (v k 648 2295) (v k 432 1530) (eqAt k 216 4589)

private theorem l4374 (k : Nat) : ((v k 1296 4617) = 0) → ((v k 432 1539) = 0) → False := m3x01 (v k 1296 4616) (v k 432 1539) (eqAt k 216 4616)

private theorem l4391 (k : Nat) : ((v k 1296 4618) = 1) → ((v k 1296 4617) ≠ 0) → ((v k 648 2309) ≠ 0) → False := m2y10 (v k 1296 4617) (v k 648 2309) (eqAt k 216 4617)

private theorem l4394 (k : Nat) : ((v k 1296 4618) = 2) → ((v k 1296 4617) ≠ 0) → ((v k 648 2309) ≠ 0) → False := m2y20 (v k 1296 4617) (v k 648 2309) (eqAt k 216 4617)

private theorem l4398 (k : Nat) : ((v k 1296 4618) = 3) → ((v k 1296 4617) ≠ 0) → ((v k 648 2309) ≠ 0) → False := m2y30 (v k 1296 4617) (v k 648 2309) (eqAt k 216 4617)

private theorem l4401 (k : Nat) : ((v k 1296 4619) = 0) → ((v k 1296 4618) = 0) → False := monex00 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4406 (k : Nat) : ((v k 1296 4619) = 2) → ((v k 1296 4618) ≠ 1) → False := money21 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4408 (k : Nat) : ((v k 1296 4619) = 3) → ((v k 1296 4618) ≠ 0) → False := money30 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4410 (k : Nat) : ((v k 1296 4619) = 3) → ((v k 1296 4618) ≠ 2) → False := money32 (v k 1296 4618) (eqAt k 216 4618)

private theorem l4412 (k : Nat) : ((v k 1296 4620) = 0) → ((v k 648 2310) = 0) → False := m23x01 (v k 1296 4619) (v k 648 2310) (v k 432 1540) (eqAt k 216 4619)

private theorem l4414 (k : Nat) : ((v k 1296 4620) = 1) → ((v k 1296 4619) = 1) → False := m23x10 (v k 1296 4619) (v k 648 2310) (v k 432 1540) (eqAt k 216 4619)

private theorem l4420 (k : Nat) : ((v k 1296 4620) = 2) → ((v k 432 1540) = 2) → False := m23x22 (v k 1296 4619) (v k 648 2310) (v k 432 1540) (eqAt k 216 4619)

private theorem l4430 (k : Nat) : ((v k 1296 4630) = 0) → ((v k 648 2315) = 0) → False := m2x01 (v k 1296 4629) (v k 648 2315) (eqAt k 216 4629)

private theorem l4445 (k : Nat) : ((v k 1296 4631) = 1) → ((v k 1296 4630) ≠ 0) → False := money10 (v k 1296 4630) (eqAt k 216 4630)

private theorem l4447 (k : Nat) : ((v k 1296 4631) = 2) → ((v k 1296 4630) ≠ 0) → False := money20 (v k 1296 4630) (eqAt k 216 4630)

private theorem l4450 (k : Nat) : ((v k 1296 4631) = 3) → ((v k 1296 4630) ≠ 0) → False := money30 (v k 1296 4630) (eqAt k 216 4630)

private theorem l4452 (k : Nat) : ((v k 1296 4631) = 3) → ((v k 1296 4630) ≠ 2) → False := money32 (v k 1296 4630) (eqAt k 216 4630)

private theorem l4453 (k : Nat) : ((v k 1296 4632) = 0) → ((v k 1296 4631) = 0) → False := m23x00 (v k 1296 4631) (v k 648 2316) (v k 432 1544) (eqAt k 216 4631)

private theorem l4457 (k : Nat) : ((v k 1296 4632) = 1) → ((v k 648 2316) = 1) → False := m23x11 (v k 1296 4631) (v k 648 2316) (v k 432 1544) (eqAt k 216 4631)

private theorem l4462 (k : Nat) : ((v k 1296 4632) = 2) → ((v k 432 1544) = 2) → False := m23x22 (v k 1296 4631) (v k 648 2316) (v k 432 1544) (eqAt k 216 4631)

private theorem l4472 (k : Nat) : ((v k 1296 4665) = 0) → ((v k 432 1555) = 0) → False := m3x01 (v k 1296 4664) (v k 432 1555) (eqAt k 216 4664)

private theorem l4486 (k : Nat) : ((v k 1296 4666) = 0) → ((v k 648 2333) = 0) → False := m2x01 (v k 1296 4665) (v k 648 2333) (eqAt k 216 4665)

private theorem l4489 (k : Nat) : ((v k 1296 4666) = 1) → ((v k 1296 4665) ≠ 0) → ((v k 648 2333) ≠ 0) → False := m2y10 (v k 1296 4665) (v k 648 2333) (eqAt k 216 4665)

private theorem l4492 (k : Nat) : ((v k 1296 4666) = 2) → ((v k 1296 4665) ≠ 0) → ((v k 648 2333) ≠ 0) → False := m2y20 (v k 1296 4665) (v k 648 2333) (eqAt k 216 4665)

private theorem l4496 (k : Nat) : ((v k 1296 4666) = 3) → ((v k 1296 4665) ≠ 0) → ((v k 648 2333) ≠ 0) → False := m2y30 (v k 1296 4665) (v k 648 2333) (eqAt k 216 4665)

private theorem l4499 (k : Nat) : ((v k 1296 4667) = 0) → ((v k 1296 4666) = 0) → False := monex00 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4501 (k : Nat) : ((v k 1296 4667) = 1) → ((v k 1296 4666) ≠ 0) → False := money10 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4503 (k : Nat) : ((v k 1296 4667) = 2) → ((v k 1296 4666) ≠ 0) → False := money20 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4504 (k : Nat) : ((v k 1296 4667) = 2) → ((v k 1296 4666) ≠ 1) → False := money21 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4506 (k : Nat) : ((v k 1296 4667) = 3) → ((v k 1296 4666) ≠ 0) → False := money30 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4508 (k : Nat) : ((v k 1296 4667) = 3) → ((v k 1296 4666) ≠ 2) → False := money32 (v k 1296 4666) (eqAt k 216 4666)

private theorem l4509 (k : Nat) : ((v k 1296 4668) = 0) → ((v k 1296 4667) = 0) → False := m23x00 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4510 (k : Nat) : ((v k 1296 4668) = 0) → ((v k 648 2334) = 0) → False := m23x01 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4512 (k : Nat) : ((v k 1296 4668) = 1) → ((v k 1296 4667) = 1) → False := m23x10 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4513 (k : Nat) : ((v k 1296 4668) = 1) → ((v k 648 2334) = 1) → False := m23x11 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4518 (k : Nat) : ((v k 1296 4668) = 2) → ((v k 432 1556) = 2) → False := m23x22 (v k 1296 4667) (v k 648 2334) (v k 432 1556) (eqAt k 216 4667)

private theorem l4528 (k : Nat) : ((v k 1296 4671) = 0) → ((v k 432 1557) = 0) → False := m3x01 (v k 1296 4670) (v k 432 1557) (eqAt k 216 4670)

private theorem l4545 (k : Nat) : ((v k 1296 4672) = 1) → ((v k 1296 4671) ≠ 0) → ((v k 648 2336) ≠ 0) → False := m2y10 (v k 1296 4671) (v k 648 2336) (eqAt k 216 4671)

private theorem l4548 (k : Nat) : ((v k 1296 4672) = 2) → ((v k 1296 4671) ≠ 0) → ((v k 648 2336) ≠ 0) → False := m2y20 (v k 1296 4671) (v k 648 2336) (eqAt k 216 4671)

private theorem l4552 (k : Nat) : ((v k 1296 4672) = 3) → ((v k 1296 4671) ≠ 0) → ((v k 648 2336) ≠ 0) → False := m2y30 (v k 1296 4671) (v k 648 2336) (eqAt k 216 4671)

private theorem l4555 (k : Nat) : ((v k 1296 4673) = 0) → ((v k 1296 4672) = 0) → False := monex00 (v k 1296 4672) (eqAt k 216 4672)

private theorem l4560 (k : Nat) : ((v k 1296 4673) = 2) → ((v k 1296 4672) ≠ 1) → False := money21 (v k 1296 4672) (eqAt k 216 4672)

private theorem l4562 (k : Nat) : ((v k 1296 4673) = 3) → ((v k 1296 4672) ≠ 0) → False := money30 (v k 1296 4672) (eqAt k 216 4672)

private theorem l4564 (k : Nat) : ((v k 1296 4673) = 3) → ((v k 1296 4672) ≠ 2) → False := money32 (v k 1296 4672) (eqAt k 216 4672)

private theorem l4566 (k : Nat) : ((v k 1296 4674) = 0) → ((v k 648 2337) = 0) → False := m23x01 (v k 1296 4673) (v k 648 2337) (v k 432 1558) (eqAt k 216 4673)

private theorem l4568 (k : Nat) : ((v k 1296 4674) = 1) → ((v k 1296 4673) = 1) → False := m23x10 (v k 1296 4673) (v k 648 2337) (v k 432 1558) (eqAt k 216 4673)

private theorem l4574 (k : Nat) : ((v k 1296 4674) = 2) → ((v k 432 1558) = 2) → False := m23x22 (v k 1296 4673) (v k 648 2337) (v k 432 1558) (eqAt k 216 4673)

private theorem l4584 (k : Nat) : ((v k 1296 4689) = 0) → ((v k 432 1563) = 0) → False := m3x01 (v k 1296 4688) (v k 432 1563) (eqAt k 216 4688)

private theorem l4600 (k : Nat) : ((v k 1296 4690) = 1) → ((v k 648 2345) = 1) → False := m2x11 (v k 1296 4689) (v k 648 2345) (eqAt k 216 4689)

private theorem l4604 (k : Nat) : ((v k 1296 4690) = 2) → ((v k 1296 4689) ≠ 0) → ((v k 648 2345) ≠ 0) → False := m2y20 (v k 1296 4689) (v k 648 2345) (eqAt k 216 4689)

private theorem l4608 (k : Nat) : ((v k 1296 4690) = 3) → ((v k 1296 4689) ≠ 0) → ((v k 648 2345) ≠ 0) → False := m2y30 (v k 1296 4689) (v k 648 2345) (eqAt k 216 4689)

private theorem l4611 (k : Nat) : ((v k 1296 4691) = 0) → ((v k 1296 4690) = 0) → False := monex00 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4616 (k : Nat) : ((v k 1296 4691) = 2) → ((v k 1296 4690) ≠ 1) → False := money21 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4618 (k : Nat) : ((v k 1296 4691) = 3) → ((v k 1296 4690) ≠ 0) → False := money30 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4620 (k : Nat) : ((v k 1296 4691) = 3) → ((v k 1296 4690) ≠ 2) → False := money32 (v k 1296 4690) (eqAt k 216 4690)

private theorem l4622 (k : Nat) : ((v k 1296 4692) = 0) → ((v k 648 2346) = 0) → False := m23x01 (v k 1296 4691) (v k 648 2346) (v k 432 1564) (eqAt k 216 4691)

private theorem l4624 (k : Nat) : ((v k 1296 4692) = 1) → ((v k 1296 4691) = 1) → False := m23x10 (v k 1296 4691) (v k 648 2346) (v k 432 1564) (eqAt k 216 4691)

private theorem l4630 (k : Nat) : ((v k 1296 4692) = 2) → ((v k 432 1564) = 2) → False := m23x22 (v k 1296 4691) (v k 648 2346) (v k 432 1564) (eqAt k 216 4691)

private theorem l4640 (k : Nat) : ((v k 1296 4706) = 0) → ((v k 648 2353) = 0) → False := m2x01 (v k 1296 4705) (v k 648 2353) (eqAt k 216 4705)

private theorem l4654 (k : Nat) : ((v k 1296 4707) = 0) → ((v k 432 1569) = 0) → False := m3x01 (v k 1296 4706) (v k 432 1569) (eqAt k 216 4706)

private theorem l4657 (k : Nat) : ((v k 1296 4707) = 1) → ((v k 1296 4706) ≠ 0) → ((v k 432 1569) ≠ 0) → False := m3y10 (v k 1296 4706) (v k 432 1569) (eqAt k 216 4706)

private theorem l4660 (k : Nat) : ((v k 1296 4707) = 2) → ((v k 1296 4706) ≠ 0) → ((v k 432 1569) ≠ 0) → False := m3y20 (v k 1296 4706) (v k 432 1569) (eqAt k 216 4706)

private theorem l4664 (k : Nat) : ((v k 1296 4707) = 3) → ((v k 1296 4706) ≠ 0) → ((v k 432 1569) ≠ 0) → False := m3y30 (v k 1296 4706) (v k 432 1569) (eqAt k 216 4706)

private theorem l4667 (k : Nat) : ((v k 1296 4708) = 0) → ((v k 1296 4707) = 0) → False := m2x00 (v k 1296 4707) (v k 648 2354) (eqAt k 216 4707)

private theorem l4670 (k : Nat) : ((v k 1296 4708) = 1) → ((v k 648 2354) = 1) → False := m2x11 (v k 1296 4707) (v k 648 2354) (eqAt k 216 4707)

private theorem l4672 (k : Nat) : ((v k 1296 4708) = 2) → ((v k 1296 4707) = 2) → False := m2x20 (v k 1296 4707) (v k 648 2354) (eqAt k 216 4707)

private theorem l4673 (k : Nat) : ((v k 1296 4708) = 2) → ((v k 648 2354) = 2) → False := m2x21 (v k 1296 4707) (v k 648 2354) (eqAt k 216 4707)

private theorem l4674 (k : Nat) : ((v k 1296 4708) = 2) → ((v k 1296 4707) ≠ 0) → ((v k 648 2354) ≠ 0) → False := m2y20 (v k 1296 4707) (v k 648 2354) (eqAt k 216 4707)

private theorem l4675 (k : Nat) : ((v k 1296 4708) = 2) → ((v k 1296 4707) ≠ 1) → ((v k 648 2354) ≠ 1) → False := m2y21 (v k 1296 4707) (v k 648 2354) (eqAt k 216 4707)

private theorem l4680 (k : Nat) : ((v k 1296 4708) = 3) → ((v k 1296 4707) ≠ 2) → ((v k 648 2354) ≠ 2) → False := m2y32 (v k 1296 4707) (v k 648 2354) (eqAt k 216 4707)

private theorem l4683 (k : Nat) : ((v k 1296 4709) = 1) → ((v k 1296 4708) ≠ 0) → False := money10 (v k 1296 4708) (eqAt k 216 4708)

private theorem l4686 (k : Nat) : ((v k 1296 4709) = 2) → ((v k 1296 4708) ≠ 1) → False := money21 (v k 1296 4708) (eqAt k 216 4708)

private theorem l4688 (k : Nat) : ((v k 1296 4709) = 3) → ((v k 1296 4708) ≠ 0) → False := money30 (v k 1296 4708) (eqAt k 216 4708)

private theorem l4690 (k : Nat) : ((v k 1296 4709) = 3) → ((v k 1296 4708) ≠ 2) → False := money32 (v k 1296 4708) (eqAt k 216 4708)

private theorem l4691 (k : Nat) : ((v k 1296 4710) = 0) → ((v k 1296 4709) = 0) → False := m23x00 (v k 1296 4709) (v k 648 2355) (v k 432 1570) (eqAt k 216 4709)

private theorem l4696 (k : Nat) : ((v k 1296 4710) = 1) → ((v k 432 1570) = 1) → False := m23x12 (v k 1296 4709) (v k 648 2355) (v k 432 1570) (eqAt k 216 4709)

private theorem l4699 (k : Nat) : ((v k 1296 4710) = 2) → ((v k 648 2355) = 2) → False := m23x21 (v k 1296 4709) (v k 648 2355) (v k 432 1570) (eqAt k 216 4709)

private theorem l4702 (k : Nat) : ((v k 1296 4710) = 2) → ((v k 1296 4709) ≠ 1) → ((v k 648 2355) ≠ 1) → ((v k 432 1570) ≠ 1) → False := m23y21 (v k 1296 4709) (v k 648 2355) (v k 432 1570) (eqAt k 216 4709)

private theorem l4710 (k : Nat) : ((v k 1296 4719) = 0) → ((v k 432 1573) = 0) → False := m3x01 (v k 1296 4718) (v k 432 1573) (eqAt k 216 4718)

private theorem l4727 (k : Nat) : ((v k 1296 4720) = 1) → ((v k 1296 4719) ≠ 0) → ((v k 648 2360) ≠ 0) → False := m2y10 (v k 1296 4719) (v k 648 2360) (eqAt k 216 4719)

private theorem l4730 (k : Nat) : ((v k 1296 4720) = 2) → ((v k 1296 4719) ≠ 0) → ((v k 648 2360) ≠ 0) → False := m2y20 (v k 1296 4719) (v k 648 2360) (eqAt k 216 4719)

private theorem l4734 (k : Nat) : ((v k 1296 4720) = 3) → ((v k 1296 4719) ≠ 0) → ((v k 648 2360) ≠ 0) → False := m2y30 (v k 1296 4719) (v k 648 2360) (eqAt k 216 4719)

private theorem l4737 (k : Nat) : ((v k 1296 4721) = 0) → ((v k 1296 4720) = 0) → False := monex00 (v k 1296 4720) (eqAt k 216 4720)

private theorem l4742 (k : Nat) : ((v k 1296 4721) = 2) → ((v k 1296 4720) ≠ 1) → False := money21 (v k 1296 4720) (eqAt k 216 4720)

private theorem l4744 (k : Nat) : ((v k 1296 4721) = 3) → ((v k 1296 4720) ≠ 0) → False := money30 (v k 1296 4720) (eqAt k 216 4720)

private theorem l4746 (k : Nat) : ((v k 1296 4721) = 3) → ((v k 1296 4720) ≠ 2) → False := money32 (v k 1296 4720) (eqAt k 216 4720)

private theorem l4748 (k : Nat) : ((v k 1296 4722) = 0) → ((v k 648 2361) = 0) → False := m23x01 (v k 1296 4721) (v k 648 2361) (v k 432 1574) (eqAt k 216 4721)

private theorem l4750 (k : Nat) : ((v k 1296 4722) = 1) → ((v k 1296 4721) = 1) → False := m23x10 (v k 1296 4721) (v k 648 2361) (v k 432 1574) (eqAt k 216 4721)

private theorem l4756 (k : Nat) : ((v k 1296 4722) = 2) → ((v k 432 1574) = 2) → False := m23x22 (v k 1296 4721) (v k 648 2361) (v k 432 1574) (eqAt k 216 4721)

private theorem l4765 (k : Nat) (h : Excluded k) : ((v k 1296 4590) = 3) → False := h.1

private theorem l4766 (k : Nat) (h : Excluded k) : ((v k 1296 4620) = 3) → False := h.2.1

private theorem l4767 (k : Nat) (h : Excluded k) : ((v k 1296 4632) = 3) → False := h.2.2.1

private theorem l4768 (k : Nat) (h : Excluded k) : ((v k 1296 4668) = 3) → False := h.2.2.2.1

private theorem l4769 (k : Nat) (h : Excluded k) : ((v k 1296 4674) = 3) → False := h.2.2.2.2.1

private theorem l4770 (k : Nat) (h : Excluded k) : ((v k 1296 4692) = 3) → False := h.2.2.2.2.2.1

private theorem l4771 (k : Nat) (h : Excluded k) : ((v k 1296 4710) = 3) → False := h.2.2.2.2.2.2.1

private theorem l4772 (k : Nat) (h : Excluded k) : ((v k 1296 4722) = 3) → False := h.2.2.2.2.2.2.2

private theorem l4773 (k : Nat) : ((v k 1296 4721) = 3) → False := by
    intro a0
    have s4744 : (v k 1296 4720) = 0 := Classical.byContradiction (fun hw => l4744 k a0 hw)
    have s4746 : (v k 1296 4720) = 2 := Classical.byContradiction (fun hw => l4746 k a0 hw)
    exact l1900 k s4744 s4746

private theorem l4776 (k : Nat) : ((v k 1296 4709) = 3) → False := by
    intro a0
    have s4688 : (v k 1296 4708) = 0 := Classical.byContradiction (fun hw => l4688 k a0 hw)
    have s4690 : (v k 1296 4708) = 2 := Classical.byContradiction (fun hw => l4690 k a0 hw)
    exact l1865 k s4688 s4690

private theorem l4777 (k : Nat) : ((v k 1296 4707) = 3) → ((v k 1296 4708) = 2) → False := by
    intro a0 a1
    have s1859 : (v k 1296 4707) ≠ 0 := (fun hw => l1859 k hw a0)
    have s1861 : (v k 1296 4707) ≠ 1 := (fun hw => l1861 k hw a0)
    have s4674 : (v k 648 2354) = 0 := Classical.byContradiction (fun hw => l4674 k a1 s1859 hw)
    have s4675 : (v k 648 2354) = 1 := Classical.byContradiction (fun hw => l4675 k a1 s1861 hw)
    exact l1591 k s4674 s4675

private theorem l4778 (k : Nat) : ((v k 1296 4707) ≠ 1) → ((v k 1296 4708) = 2) → ((v k 1296 4709) ≠ 1) → ((v k 1296 4710) = 2) → False := by
    intro a0 a1 a2 a3
    have s4777 : (v k 1296 4707) ≠ 3 := (fun hw => l4777 k hw a1)
    have s4673 : (v k 648 2354) ≠ 2 := (fun hw => l4673 k a1 hw)
    have s4672 : (v k 1296 4707) ≠ 2 := (fun hw => l4672 k a1 hw)
    have s4699 : (v k 648 2355) ≠ 2 := (fun hw => l4699 k a3 hw)
    have s1856 : (v k 1296 4707) = 0 := Classical.byContradiction (fun hw => l1856 k hw a0 s4672 s4777)
    have s4675 : (v k 648 2354) = 1 := Classical.byContradiction (fun hw => l4675 k a1 a0 hw)
    have s4654 : (v k 432 1569) ≠ 0 := (fun hw => l4654 k s1856 hw)
    have s4249 : (v k 648 2355) ≠ 1 := (fun hw => l4249 k hw s4675)
    have s4702 : (v k 432 1570) = 1 := Classical.byContradiction (fun hw => l4702 k a3 a2 s4249 hw)
    have s3811 : (v k 216 785) = 0 := Classical.byContradiction (fun hw => l3811 k s4702 s4654 hw)
    have s864 : (v k 216 785) ≠ 2 := (fun hw => l864 k s3811 hw)
    have s4248 : (v k 648 2355) ≠ 0 := (fun hw => l4248 k hw s3811)
    have s4260 : (v k 648 2355) ≠ 3 := (fun hw => l4260 k hw s4673 s864)
    exact l1597 k s4248 s4249 s4699 s4260

private theorem l4779 (k : Nat) : ((v k 1296 4691) = 3) → False := by
    intro a0
    have s4618 : (v k 1296 4690) = 0 := Classical.byContradiction (fun hw => l4618 k a0 hw)
    have s4620 : (v k 1296 4690) = 2 := Classical.byContradiction (fun hw => l4620 k a0 hw)
    exact l1823 k s4618 s4620

private theorem l4782 (k : Nat) : ((v k 1296 4673) = 3) → False := by
    intro a0
    have s4562 : (v k 1296 4672) = 0 := Classical.byContradiction (fun hw => l4562 k a0 hw)
    have s4564 : (v k 1296 4672) = 2 := Classical.byContradiction (fun hw => l4564 k a0 hw)
    exact l1788 k s4562 s4564

private theorem l4786 (k : Nat) : ((v k 1296 4667) = 3) → False := by
    intro a0
    have s4506 : (v k 1296 4666) = 0 := Classical.byContradiction (fun hw => l4506 k a0 hw)
    have s4508 : (v k 1296 4666) = 2 := Classical.byContradiction (fun hw => l4508 k a0 hw)
    exact l1753 k s4506 s4508

private theorem l4790 (k : Nat) : ((v k 216 778) ≠ 0) → ((v k 216 779) ≠ 1) → ((v k 216 779) ≠ 0) → False := by
    intro a0 a1 a2
    have s2995 : (v k 216 779) ≠ 2 := (fun hw => l2995 k hw a0)
    have s2998 : (v k 216 779) ≠ 3 := (fun hw => l2998 k hw a0)
    exact l820 k a2 a1 s2995 s2998

private theorem l4793 (k : Nat) : ((v k 216 779) ≠ 1) → ((v k 216 779) ≠ 0) → False := by
    intro a0 a1
    have s4790 : (v k 216 778) = 0 := Classical.byContradiction (fun hw => l4790 k hw a0 a1)
    have s814 : (v k 216 778) ≠ 1 := (fun hw => l814 k s4790 hw)
    have s2996 : (v k 216 779) ≠ 2 := (fun hw => l2996 k hw s814)
    have s2999 : (v k 216 779) ≠ 3 := (fun hw => l2999 k hw s814)
    exact l820 k a1 a0 s2996 s2999

private theorem l4794 (k : Nat) : ((v k 432 1557) = 0) → ((v k 432 1558) ≠ 2) → ((v k 216 779) = 1) → False := by
    intro a0 a1 a2
    have s3660 : (v k 432 1558) ≠ 1 := (fun hw => l3660 k hw a2)
    have s824 : (v k 216 779) ≠ 2 := (fun hw => l824 k a2 hw)
    have s1235 : (v k 432 1557) ≠ 2 := (fun hw => l1235 k a0 hw)
    have s3657 : (v k 432 1558) ≠ 0 := (fun hw => l3657 k hw a0)
    have s3670 : (v k 432 1558) ≠ 3 := (fun hw => l3670 k hw s1235 s824)
    exact l1240 k s3657 s3660 a1 s3670

private theorem l4797 (k : Nat) : ((v k 648 2333) = 3) → False := by
    intro a0
    have s4066 : (v k 648 2332) = 0 := Classical.byContradiction (fun hw => l4066 k a0 hw)
    have s4068 : (v k 648 2332) = 2 := Classical.byContradiction (fun hw => l4068 k a0 hw)
    exact l1480 k s4066 s4068

private theorem l4798 (k : Nat) : ((v k 648 2333) = 2) → False := by
    intro a0
    have s4063 : (v k 648 2332) = 0 := Classical.byContradiction (fun hw => l4063 k a0 hw)
    have s4064 : (v k 648 2332) = 1 := Classical.byContradiction (fun hw => l4064 k a0 hw)
    exact l1479 k s4063 s4064

private theorem l4799 (k : Nat) : ((v k 432 1556) = 1) → ((v k 432 1557) ≠ 2) → ((v k 432 1557) ≠ 0) → ((v k 432 1556) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1230 : (v k 432 1556) ≠ 2 := (fun hw => l1230 k a0 hw)
    have s3645 : (v k 432 1557) ≠ 1 := (fun hw => l3645 k hw a0)
    have s1233 : (v k 432 1557) = 3 := Classical.byContradiction (fun hw => l1233 k a2 s3645 a1 hw)
    have s3654 : (v k 144 519) = 0 := Classical.byContradiction (fun hw => l3654 k s1233 a3 hw)
    have s3656 : (v k 144 519) = 2 := Classical.byContradiction (fun hw => l3656 k s1233 s1230 hw)
    exact l521 k s3654 s3656

private theorem l4803 (k : Nat) : ((v k 432 1555) = 2) → False := by
    intro a0
    have s3623 : (v k 432 1554) = 0 := Classical.byContradiction (fun hw => l3623 k a0 hw)
    have s3624 : (v k 432 1554) = 1 := Classical.byContradiction (fun hw => l3624 k a0 hw)
    exact l1213 k s3623 s3624

private theorem l4805 (k : Nat) : ((v k 1296 4631) = 3) → False := by
    intro a0
    have s4450 : (v k 1296 4630) = 0 := Classical.byContradiction (fun hw => l4450 k a0 hw)
    have s4452 : (v k 1296 4630) = 2 := Classical.byContradiction (fun hw => l4452 k a0 hw)
    exact l1718 k s4450 s4452

private theorem l4807 (k : Nat) : ((v k 1296 4619) = 3) → False := by
    intro a0
    have s4408 : (v k 1296 4618) = 0 := Classical.byContradiction (fun hw => l4408 k a0 hw)
    have s4410 : (v k 1296 4618) = 2 := Classical.byContradiction (fun hw => l4410 k a0 hw)
    exact l1690 k s4408 s4410

private theorem l4810 (k : Nat) : ((v k 1296 4589) = 3) → False := by
    intro a0
    have s4352 : (v k 1296 4588) = 0 := Classical.byContradiction (fun hw => l4352 k a0 hw)
    have s4354 : (v k 1296 4588) = 2 := Classical.byContradiction (fun hw => l4354 k a0 hw)
    exact l1655 k s4352 s4354

private theorem l4812 (k : Nat) : ((v k 648 2359) = 3) → False := by
    intro a0
    have s4286 : (v k 648 2358) = 0 := Classical.byContradiction (fun hw => l4286 k a0 hw)
    have s4288 : (v k 648 2358) = 2 := Classical.byContradiction (fun hw => l4288 k a0 hw)
    exact l1613 k s4286 s4288

private theorem l4813 (k : Nat) : ((v k 648 2353) = 3) → False := by
    intro a0
    have s4230 : (v k 648 2352) = 0 := Classical.byContradiction (fun hw => l4230 k a0 hw)
    have s4232 : (v k 648 2352) = 2 := Classical.byContradiction (fun hw => l4232 k a0 hw)
    exact l1578 k s4230 s4232

private theorem l4814 (k : Nat) : ((v k 324 1176) ≠ 0) → ((v k 324 1177) ≠ 0) → False := by
    intro a0 a1
    have s3363 : (v k 324 1177) ≠ 1 := (fun hw => l3363 k hw a0)
    have s3365 : (v k 324 1177) ≠ 2 := (fun hw => l3365 k hw a0)
    have s3368 : (v k 324 1177) ≠ 3 := (fun hw => l3368 k hw a0)
    exact l1058 k a1 s3363 s3365 s3368

private theorem l4815 (k : Nat) : ((v k 648 2354) = 0) → False := by
    intro a0
    have s4813 : (v k 648 2353) ≠ 3 := (fun hw => l4813 k hw)
    have s4233 : (v k 648 2353) ≠ 0 := (fun hw => l4233 k a0 hw)
    have s4234 : (v k 324 1177) ≠ 0 := (fun hw => l4234 k a0 hw)
    have s4814 : (v k 324 1176) = 0 := Classical.byContradiction (fun hw => l4814 k hw s4234)
    have s4206 : (v k 648 2352) ≠ 0 := (fun hw => l4206 k hw s4814)
    have s4225 : (v k 648 2353) ≠ 1 := (fun hw => l4225 k hw s4206)
    have s4227 : (v k 648 2353) ≠ 2 := (fun hw => l4227 k hw s4206)
    exact l1583 k s4233 s4225 s4227 s4813

private theorem l4817 (k : Nat) : ((v k 648 2331) = 3) → ((v k 216 777) ≠ 0) → False := by
    intro a0 a1
    have s4042 : (v k 648 2330) = 0 := Classical.byContradiction (fun hw => l4042 k a0 hw a1)
    have s1465 : (v k 648 2330) ≠ 1 := (fun hw => l1465 k s4042 hw)
    have s1466 : (v k 648 2330) ≠ 2 := (fun hw => l1466 k s4042 hw)
    have s4043 : (v k 216 777) = 1 := Classical.byContradiction (fun hw => l4043 k a0 s1465 hw)
    have s4044 : (v k 216 777) = 2 := Classical.byContradiction (fun hw => l4044 k a0 s1466 hw)
    exact l810 k s4043 s4044

private theorem l4818 (k : Nat) : ((v k 324 1164) ≠ 0) → ((v k 324 1165) ≠ 0) → False := by
    intro a0 a1
    have s3227 : (v k 324 1165) ≠ 1 := (fun hw => l3227 k hw a0)
    have s3229 : (v k 324 1165) ≠ 2 := (fun hw => l3229 k hw a0)
    have s3232 : (v k 324 1165) ≠ 3 := (fun hw => l3232 k hw a0)
    exact l974 k a1 s3227 s3229 s3232

private theorem l4819 (k : Nat) : ((v k 108 388) ≠ 0) → ((v k 108 389) ≠ 0) → False := by
    intro a0 a1
    have s2355 : (v k 108 389) ≠ 1 := (fun hw => l2355 k hw a0)
    have s2357 : (v k 108 389) ≠ 2 := (fun hw => l2357 k hw a0)
    have s2360 : (v k 108 389) ≠ 3 := (fun hw => l2360 k hw a0)
    exact l407 k a1 s2355 s2357 s2360

private theorem l4823 (k : Nat) : ((v k 648 2316) = 3) → ((v k 648 2315) ≠ 1) → ((v k 648 2315) ≠ 2) → ((v k 216 772) ≠ 2) → ((v k 216 772) ≠ 1) → False := by
    intro a0 a1 a2 a3 a4
    have s4015 : (v k 324 1158) = 1 := Classical.byContradiction (fun hw => l4015 k a0 a1 hw a4)
    have s4016 : (v k 324 1158) = 2 := Classical.byContradiction (fun hw => l4016 k a0 a2 hw a3)
    exact l957 k s4015 s4016

private theorem l4825 (k : Nat) : ((v k 432 1528) ≠ 0) → ((v k 432 1529) ≠ 1) → ((v k 432 1529) ≠ 0) → False := by
    intro a0 a1 a2
    have s3473 : (v k 432 1529) ≠ 2 := (fun hw => l3473 k hw a0)
    have s3476 : (v k 432 1529) ≠ 3 := (fun hw => l3476 k hw a0)
    exact l1128 k a2 a1 s3473 s3476

private theorem l4826 (k : Nat) : ((v k 432 1529) ≠ 1) → ((v k 432 1529) ≠ 0) → False := by
    intro a0 a1
    have s4825 : (v k 432 1528) = 0 := Classical.byContradiction (fun hw => l4825 k hw a0 a1)
    have s1122 : (v k 432 1528) ≠ 1 := (fun hw => l1122 k s4825 hw)
    have s3474 : (v k 432 1529) ≠ 2 := (fun hw => l3474 k hw s1122)
    have s3477 : (v k 432 1529) ≠ 3 := (fun hw => l3477 k hw s1122)
    exact l1128 k a1 a0 s3474 s3477

private theorem l4827 (k : Nat) : ((v k 432 1573) = 2) → False := by
    intro a0
    have s3843 : (v k 432 1572) = 0 := Classical.byContradiction (fun hw => l3843 k a0 hw)
    have s3844 : (v k 432 1572) = 1 := Classical.byContradiction (fun hw => l3844 k a0 hw)
    exact l1339 k s3843 s3844

private theorem l4828 (k : Nat) : ((v k 432 1573) = 3) → False := by
    intro a0
    have s3846 : (v k 432 1572) = 0 := Classical.byContradiction (fun hw => l3846 k a0 hw)
    have s3848 : (v k 432 1572) = 2 := Classical.byContradiction (fun hw => l3848 k a0 hw)
    exact l1340 k s3846 s3848

private theorem l4833 (k : Nat) : ((v k 432 1526) = 2) → ((v k 432 1527) = 3) → False := by
    intro a0 a1
    have s1109 : (v k 432 1526) ≠ 0 := (fun hw => l1109 k hw a0)
    have s1111 : (v k 432 1526) ≠ 1 := (fun hw => l1111 k hw a0)
    have s3452 : (v k 144 509) = 0 := Classical.byContradiction (fun hw => l3452 k a1 s1109 hw)
    have s3453 : (v k 144 509) = 1 := Classical.byContradiction (fun hw => l3453 k a1 s1111 hw)
    exact l464 k s3452 s3453

private theorem l4834 (k : Nat) : ((v k 144 509) = 2) → False := by
    intro a0
    have s2451 : (v k 144 508) = 0 := Classical.byContradiction (fun hw => l2451 k a0 hw)
    have s2452 : (v k 144 508) = 1 := Classical.byContradiction (fun hw => l2452 k a0 hw)
    exact l457 k s2451 s2452

private theorem l4835 (k : Nat) : ((v k 432 1527) = 3) → False := by
    intro a0
    have s4834 : (v k 144 509) ≠ 2 := (fun hw => l4834 k hw)
    have s4833 : (v k 432 1526) ≠ 2 := (fun hw => l4833 k hw a0)
    exact l3454 k a0 s4833 s4834

private theorem l4836 (k : Nat) : ((v k 432 1525) = 3) → False := by
    intro a0
    have s3424 : (v k 432 1524) = 0 := Classical.byContradiction (fun hw => l3424 k a0 hw)
    have s3426 : (v k 432 1524) = 2 := Classical.byContradiction (fun hw => l3426 k a0 hw)
    exact l1095 k s3424 s3426

private theorem l4837 (k : Nat) : ((v k 216 762) = 0) → ((v k 216 763) ≠ 3) → ((v k 216 763) ≠ 1) → False := by
    intro a0 a1 a2
    have s702 : (v k 216 762) ≠ 1 := (fun hw => l702 k a0 hw)
    have s2789 : (v k 216 763) ≠ 0 := (fun hw => l2789 k hw a0)
    have s2794 : (v k 216 763) ≠ 2 := (fun hw => l2794 k hw s702)
    exact l708 k s2789 a2 s2794 a1

private theorem l4839 (k : Nat) : ((v k 324 1171) = 2) → False := by
    intro a0
    have s3285 : (v k 324 1170) = 0 := Classical.byContradiction (fun hw => l3285 k a0 hw)
    have s3286 : (v k 324 1170) = 1 := Classical.byContradiction (fun hw => l3286 k a0 hw)
    exact l1010 k s3285 s3286

private theorem l4840 (k : Nat) : ((v k 162 586) = 2) → ((v k 162 587) ≠ 0) → False := by
    intro a0 a1
    have s647 : (v k 162 586) ≠ 0 := (fun hw => l647 k hw a0)
    have s2726 : (v k 162 587) ≠ 2 := (fun hw => l2726 k hw a0)
    have s2725 : (v k 162 587) ≠ 1 := (fun hw => l2725 k hw s647)
    have s2730 : (v k 162 587) ≠ 3 := (fun hw => l2730 k hw s647)
    exact l652 k a1 s2725 s2726 s2730

private theorem l4841 (k : Nat) : ((v k 324 1153) = 2) → False := by
    intro a0
    have s3145 : (v k 324 1152) = 0 := Classical.byContradiction (fun hw => l3145 k a0 hw)
    have s3146 : (v k 324 1152) = 1 := Classical.byContradiction (fun hw => l3146 k a0 hw)
    exact l912 k s3145 s3146

private theorem l4842 (k : Nat) : ((v k 162 577) = 2) → False := by
    intro a0
    have s2595 : (v k 162 576) = 0 := Classical.byContradiction (fun hw => l2595 k a0 hw)
    have s2596 : (v k 162 576) = 1 := Classical.byContradiction (fun hw => l2596 k a0 hw)
    exact l576 k s2595 s2596

private theorem l4844 (k : Nat) : ((v k 216 775) = 3) → False := by
    intro a0
    have s2946 : (v k 216 774) = 0 := Classical.byContradiction (fun hw => l2946 k a0 hw)
    have s2948 : (v k 216 774) = 2 := Classical.byContradiction (fun hw => l2948 k a0 hw)
    exact l787 k s2946 s2948

private theorem l4845 (k : Nat) : ((v k 216 767) = 2) → False := by
    intro a0
    have s2845 : (v k 216 766) = 0 := Classical.byContradiction (fun hw => l2845 k a0 hw)
    have s2846 : (v k 216 766) = 1 := Classical.byContradiction (fun hw => l2846 k a0 hw)
    exact l730 k s2845 s2846

private theorem l4846 (k : Nat) : ((v k 216 764) = 2) → ((v k 108 383) ≠ 0) → ((v k 216 763) ≠ 1) → False := by
    intro a0 a1 a2
    have s2805 : (v k 108 382) ≠ 2 := (fun hw => l2805 k a0 hw)
    have s2807 : (v k 108 382) = 1 := Classical.byContradiction (fun hw => l2807 k a0 a2 hw)
    have s2282 : (v k 108 383) ≠ 3 := (fun hw => l2282 k hw s2805)
    have s359 : (v k 108 382) ≠ 0 := (fun hw => l359 k hw s2807)
    have s2274 : (v k 108 383) ≠ 1 := (fun hw => l2274 k hw s2807)
    have s2277 : (v k 108 383) ≠ 2 := (fun hw => l2277 k hw s359)
    exact l365 k a1 s2274 s2277 s2282

private theorem l4847 (k : Nat) : ((v k 216 764) = 3) → ((v k 216 763) ≠ 2) → ((v k 216 763) ≠ 1) → False := by
    intro a0 a1 a2
    have s2811 : (v k 108 382) = 1 := Classical.byContradiction (fun hw => l2811 k a0 a2 hw)
    have s2812 : (v k 108 382) = 2 := Classical.byContradiction (fun hw => l2812 k a0 a1 hw)
    exact l362 k s2811 s2812

private theorem l4848 (k : Nat) : ((v k 216 764) ≠ 2) → ((v k 216 764) ≠ 3) → ((v k 216 765) ≠ 0) → ((v k 216 765) ≠ 2) → ((v k 216 764) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s715 : (v k 216 764) = 1 := Classical.byContradiction (fun hw => l715 k a4 hw a0 a1)
    have s2815 : (v k 216 765) ≠ 1 := (fun hw => l2815 k hw s715)
    have s722 : (v k 216 765) = 3 := Classical.byContradiction (fun hw => l722 k a2 s2815 a3 hw)
    have s2824 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l2824 k s722 a4 hw)
    have s2826 : (v k 72 255) = 2 := Classical.byContradiction (fun hw => l2826 k s722 a0 hw)
    exact l241 k s2824 s2826

private theorem l4849 (k : Nat) : ((v k 216 766) ≠ 0) → ((v k 216 767) ≠ 0) → False := by
    intro a0 a1
    have s4845 : (v k 216 767) ≠ 2 := (fun hw => l4845 k hw)
    have s2843 : (v k 216 767) ≠ 1 := (fun hw => l2843 k hw a0)
    have s2848 : (v k 216 767) ≠ 3 := (fun hw => l2848 k hw a0)
    exact l736 k a1 s2843 s4845 s2848

private theorem l4850 (k : Nat) : ((v k 216 763) ≠ 1) → ((v k 108 383) ≠ 0) → ((v k 216 765) ≠ 0) → ((v k 216 765) ≠ 2) → ((v k 216 764) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4846 : (v k 216 764) ≠ 2 := (fun hw => l4846 k hw a1 a0)
    have s4848 : (v k 216 764) = 3 := Classical.byContradiction (fun hw => l4848 k s4846 hw a2 a3 a4)
    have s2808 : (v k 216 763) ≠ 3 := (fun hw => l2808 k s4848 hw)
    have s4847 : (v k 216 763) = 2 := Classical.byContradiction (fun hw => l4847 k s4848 hw a0)
    have s4837 : (v k 216 762) ≠ 0 := (fun hw => l4837 k hw s2808 a0)
    exact l2793 k s4847 s4837

private theorem l4853 (k : Nat) : ((v k 72 253) = 2) → False := by
    intro a0
    have s2159 : (v k 72 252) = 0 := Classical.byContradiction (fun hw => l2159 k a0 hw)
    have s2160 : (v k 72 252) = 1 := Classical.byContradiction (fun hw => l2160 k a0 hw)
    exact l219 k s2159 s2160

private theorem l4855 (k : Nat) : ((v k 162 585) = 3) → ((v k 162 584) ≠ 0) → False := by
    intro a0 a1
    have s2706 : (v k 54 195) = 0 := Classical.byContradiction (fun hw => l2706 k a0 a1 hw)
    have s198 : (v k 54 195) ≠ 1 := (fun hw => l198 k s2706 hw)
    have s199 : (v k 54 195) ≠ 2 := (fun hw => l199 k s2706 hw)
    have s2707 : (v k 162 584) = 1 := Classical.byContradiction (fun hw => l2707 k a0 hw s198)
    have s2708 : (v k 162 584) = 2 := Classical.byContradiction (fun hw => l2708 k a0 hw s199)
    exact l635 k s2707 s2708

private theorem l4859 (k : Nat) : ((v k 48 172) ≠ 0) → ((v k 48 173) ≠ 0) → False := by
    intro a0 a1
    have s2049 : (v k 48 173) ≠ 1 := (fun hw => l2049 k hw a0)
    have s2051 : (v k 48 173) ≠ 2 := (fun hw => l2051 k hw a0)
    have s2054 : (v k 48 173) ≠ 3 := (fun hw => l2054 k hw a0)
    exact l148 k a1 s2049 s2051 s2054

private theorem l4860 (k : Nat) : ((v k 144 516) ≠ 0) → ((v k 432 1552) ≠ 3) → ((v k 432 1554) ≠ 0) → ((v k 432 1552) ≠ 1) → ((v k 432 1554) ≠ 2) → ((v k 216 776) ≠ 0) → ((v k 72 258) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s2228 : (v k 72 259) ≠ 3 := (fun hw => l2228 k hw a6)
    have s2225 : (v k 72 259) ≠ 2 := (fun hw => l2225 k hw a6)
    have s2223 : (v k 72 259) ≠ 1 := (fun hw => l2223 k hw a6)
    have s267 : (v k 72 259) = 0 := Classical.byContradiction (fun hw => l267 k hw s2223 s2225 s2228)
    have s2964 : (v k 216 777) ≠ 0 := (fun hw => l2964 k hw s267)
    have s2518 : (v k 144 518) ≠ 0 := (fun hw => l2518 k hw s267)
    have s2509 : (v k 144 517) ≠ 1 := (fun hw => l2509 k hw a0)
    have s2511 : (v k 144 517) ≠ 2 := (fun hw => l2511 k hw a0)
    have s2514 : (v k 144 517) ≠ 3 := (fun hw => l2514 k hw a0)
    have s505 : (v k 144 517) = 0 := Classical.byContradiction (fun hw => l505 k hw s2509 s2511 s2514)
    have s2525 : (v k 144 518) ≠ 2 := (fun hw => l2525 k hw s2509 s2223)
    have s2529 : (v k 144 518) ≠ 3 := (fun hw => l2529 k hw s2509 s2223)
    have s3564 : (v k 432 1551) ≠ 0 := (fun hw => l3564 k hw s505)
    have s512 : (v k 144 518) = 1 := Classical.byContradiction (fun hw => l512 k s2518 hw s2525 s2529)
    have s3584 : (v k 432 1552) ≠ 2 := (fun hw => l3584 k hw s3564 a5)
    have s3606 : (v k 432 1554) ≠ 1 := (fun hw => l3606 k hw s512)
    have s1198 : (v k 432 1552) = 0 := Classical.byContradiction (fun hw => l1198 k hw a3 s3584 a1)
    have s1212 : (v k 432 1554) = 3 := Classical.byContradiction (fun hw => l1212 k a2 s3606 a4 hw)
    have s3591 : (v k 432 1553) ≠ 0 := (fun hw => l3591 k hw s1198)
    exact l3616 k s1212 s3591 s2964 s2518

private theorem l4861 (k : Nat) (h : Excluded k) : ((v k 432 1557) = 0) → ((v k 216 779) ≠ 0) → ((v k 648 2336) ≠ 0) → False := by
    intro a0 a1 a2
    have s4769 : (v k 1296 4674) ≠ 3 := (fun hw => l4769 k h hw)
    have s4782 : (v k 1296 4673) ≠ 3 := (fun hw => l4782 k hw)
    have s4115 : (v k 648 2337) ≠ 1 := (fun hw => l4115 k hw a2 a1)
    have s4118 : (v k 648 2337) ≠ 2 := (fun hw => l4118 k hw a2 a1)
    have s4122 : (v k 648 2337) ≠ 3 := (fun hw => l4122 k hw a2 a1)
    have s1513 : (v k 648 2337) = 0 := Classical.byContradiction (fun hw => l1513 k hw s4115 s4118 s4122)
    have s4566 : (v k 1296 4674) ≠ 0 := (fun hw => l4566 k hw s1513)
    have s4793 : (v k 216 779) = 1 := Classical.byContradiction (fun hw => l4793 k hw a1)
    have s4528 : (v k 1296 4671) ≠ 0 := (fun hw => l4528 k hw a0)
    have s4794 : (v k 432 1558) = 2 := Classical.byContradiction (fun hw => l4794 k a0 hw s4793)
    have s4545 : (v k 1296 4672) ≠ 1 := (fun hw => l4545 k hw s4528 a2)
    have s4548 : (v k 1296 4672) ≠ 2 := (fun hw => l4548 k hw s4528 a2)
    have s4552 : (v k 1296 4672) ≠ 3 := (fun hw => l4552 k hw s4528 a2)
    have s4574 : (v k 1296 4674) ≠ 2 := (fun hw => l4574 k hw s4794)
    have s4560 : (v k 1296 4673) ≠ 2 := (fun hw => l4560 k hw s4545)
    have s1786 : (v k 1296 4672) = 0 := Classical.byContradiction (fun hw => l1786 k hw s4545 s4548 s4552)
    have s1800 : (v k 1296 4674) = 1 := Classical.byContradiction (fun hw => l1800 k s4566 hw s4574 s4769)
    have s4555 : (v k 1296 4673) ≠ 0 := (fun hw => l4555 k hw s1786)
    have s4568 : (v k 1296 4673) ≠ 1 := (fun hw => l4568 k s1800 hw)
    exact l1793 k s4555 s4568 s4560 s4782

private theorem l4862 (k : Nat) (h : Excluded k) : ((v k 108 388) = 0) → ((v k 324 1165) = 0) → ((v k 72 258) ≠ 0) → False := by
    intro a0 a1 a2
    have s4798 : (v k 648 2333) ≠ 2 := (fun hw => l4798 k hw)
    have s4797 : (v k 648 2333) ≠ 3 := (fun hw => l4797 k hw)
    have s4786 : (v k 1296 4667) ≠ 3 := (fun hw => l4786 k hw)
    have s4768 : (v k 1296 4668) ≠ 3 := (fun hw => l4768 k h hw)
    have s4803 : (v k 432 1555) ≠ 2 := (fun hw => l4803 k hw)
    have s2228 : (v k 72 259) ≠ 3 := (fun hw => l2228 k hw a2)
    have s2225 : (v k 72 259) ≠ 2 := (fun hw => l2225 k hw a2)
    have s2223 : (v k 72 259) ≠ 1 := (fun hw => l2223 k hw a2)
    have s267 : (v k 72 259) = 0 := Classical.byContradiction (fun hw => l267 k hw s2223 s2225 s2228)
    have s2964 : (v k 216 777) ≠ 0 := (fun hw => l2964 k hw s267)
    have s4817 : (v k 648 2331) ≠ 3 := (fun hw => l4817 k hw s2964)
    have s4018 : (v k 648 2330) ≠ 0 := (fun hw => l4018 k hw a1)
    have s4035 : (v k 648 2331) ≠ 1 := (fun hw => l4035 k hw s4018 s2964)
    have s4038 : (v k 648 2331) ≠ 2 := (fun hw => l4038 k hw s4018 s2964)
    have s1471 : (v k 648 2331) = 0 := Classical.byContradiction (fun hw => l1471 k hw s4035 s4038 s4817)
    have s4045 : (v k 648 2332) ≠ 0 := (fun hw => l4045 k hw s1471)
    have s4061 : (v k 648 2333) ≠ 1 := (fun hw => l4061 k hw s4045)
    have s1485 : (v k 648 2333) = 0 := Classical.byContradiction (fun hw => l1485 k hw s4061 s4798 s4797)
    have s4486 : (v k 1296 4666) ≠ 0 := (fun hw => l4486 k hw s1485)
    have s4503 : (v k 1296 4667) ≠ 2 := (fun hw => l4503 k hw s4486)
    have s4501 : (v k 1296 4667) ≠ 1 := (fun hw => l4501 k hw s4486)
    have s1758 : (v k 1296 4667) = 0 := Classical.byContradiction (fun hw => l1758 k hw s4501 s4503 s4786)
    have s4509 : (v k 1296 4668) ≠ 0 := (fun hw => l4509 k hw s1758)
    have s4069 : (v k 648 2334) ≠ 0 := (fun hw => l4069 k hw s1485)
    have s4094 : (v k 648 2335) ≠ 3 := (fun hw => l4094 k hw s4069)
    have s4089 : (v k 648 2335) ≠ 1 := (fun hw => l4089 k hw s4069)
    have s4091 : (v k 648 2335) ≠ 2 := (fun hw => l4091 k hw s4069)
    have s1499 : (v k 648 2335) = 0 := Classical.byContradiction (fun hw => l1499 k hw s4089 s4091 s4094)
    have s4097 : (v k 648 2336) ≠ 0 := (fun hw => l4097 k hw s1499)
    have s3235 : (v k 324 1166) ≠ 0 := (fun hw => l3235 k hw a1)
    have s2518 : (v k 144 518) ≠ 0 := (fun hw => l2518 k hw s267)
    have s2353 : (v k 108 389) ≠ 0 := (fun hw => l2353 k hw a0)
    have s2950 : (v k 216 776) ≠ 0 := (fun hw => l2950 k hw a0)
    have s2981 : (v k 216 778) ≠ 1 := (fun hw => l2981 k hw s2964 s2353)
    have s2984 : (v k 216 778) ≠ 2 := (fun hw => l2984 k hw s2964 s2353)
    have s2988 : (v k 216 778) ≠ 3 := (fun hw => l2988 k hw s2964 s2353)
    have s3253 : (v k 324 1167) ≠ 1 := (fun hw => l3253 k hw s3235 s2353)
    have s813 : (v k 216 778) = 0 := Classical.byContradiction (fun hw => l813 k hw s2981 s2984 s2988)
    have s3642 : (v k 432 1556) ≠ 3 := (fun hw => l3642 k hw s4803 s2984)
    have s4080 : (v k 648 2334) ≠ 2 := (fun hw => l4080 k hw s4061 s3253 s2981)
    have s4085 : (v k 648 2334) ≠ 3 := (fun hw => l4085 k hw s4061 s3253 s2981)
    have s2991 : (v k 216 779) ≠ 0 := (fun hw => l2991 k hw s813)
    have s3630 : (v k 432 1556) ≠ 0 := (fun hw => l3630 k hw s813)
    have s1492 : (v k 648 2334) = 1 := Classical.byContradiction (fun hw => l1492 k s4069 hw s4080 s4085)
    have s4513 : (v k 1296 4668) ≠ 1 := (fun hw => l4513 k hw s1492)
    have s1765 : (v k 1296 4668) = 2 := Classical.byContradiction (fun hw => l1765 k s4509 s4513 hw s4768)
    have s4518 : (v k 432 1556) ≠ 2 := (fun hw => l4518 k s1765 hw)
    have s1226 : (v k 432 1556) = 1 := Classical.byContradiction (fun hw => l1226 k s3630 hw s4518 s3642)
    have s3631 : (v k 432 1555) ≠ 1 := (fun hw => l3631 k s1226 hw)
    have s4861 : (v k 432 1557) ≠ 0 := (fun hw => l4861 k h hw s2991 s4097)
    have s4799 : (v k 432 1557) = 2 := Classical.byContradiction (fun hw => l4799 k s1226 hw s4861 s3630)
    have s3650 : (v k 144 519) = 0 := Classical.byContradiction (fun hw => l3650 k s4799 s3630 hw)
    have s2532 : (v k 48 173) ≠ 0 := (fun hw => l2532 k s3650 hw)
    have s4859 : (v k 48 172) = 0 := Classical.byContradiction (fun hw => l4859 k hw s2532)
    have s2491 : (v k 144 516) ≠ 0 := (fun hw => l2491 k hw s4859)
    have s2509 : (v k 144 517) ≠ 1 := (fun hw => l2509 k hw s2491)
    have s2511 : (v k 144 517) ≠ 2 := (fun hw => l2511 k hw s2491)
    have s2514 : (v k 144 517) ≠ 3 := (fun hw => l2514 k hw s2491)
    have s2525 : (v k 144 518) ≠ 2 := (fun hw => l2525 k hw s2509 s2223)
    have s2529 : (v k 144 518) ≠ 3 := (fun hw => l2529 k hw s2509 s2223)
    have s505 : (v k 144 517) = 0 := Classical.byContradiction (fun hw => l505 k hw s2509 s2511 s2514)
    have s512 : (v k 144 518) = 1 := Classical.byContradiction (fun hw => l512 k s2518 hw s2525 s2529)
    have s3564 : (v k 432 1551) ≠ 0 := (fun hw => l3564 k hw s505)
    have s3606 : (v k 432 1554) ≠ 1 := (fun hw => l3606 k hw s512)
    have s3581 : (v k 432 1552) ≠ 1 := (fun hw => l3581 k hw s3564 s2950)
    have s3584 : (v k 432 1552) ≠ 2 := (fun hw => l3584 k hw s3564 s2950)
    have s3588 : (v k 432 1552) ≠ 3 := (fun hw => l3588 k hw s3564 s2950)
    have s3627 : (v k 432 1555) ≠ 3 := (fun hw => l3627 k hw s3606)
    have s1198 : (v k 432 1552) = 0 := Classical.byContradiction (fun hw => l1198 k hw s3581 s3584 s3588)
    have s1219 : (v k 432 1555) = 0 := Classical.byContradiction (fun hw => l1219 k hw s3631 s4803 s3627)
    have s3591 : (v k 432 1553) ≠ 0 := (fun hw => l3591 k hw s1198)
    have s3619 : (v k 432 1554) ≠ 0 := (fun hw => l3619 k s1219 hw)
    have s3611 : (v k 432 1554) ≠ 2 := (fun hw => l3611 k hw s3591 s2964 s2518)
    exact l4860 k s2491 s3588 s3619 s3581 s3611 s2950 a2

private theorem l4865 (k : Nat) : ((v k 54 195) = 3) → ((v k 54 194) = 0) → False := by
    intro a0 a1
    have s192 : (v k 54 194) ≠ 2 := (fun hw => l192 k a1 hw)
    have s191 : (v k 54 194) ≠ 1 := (fun hw => l191 k a1 hw)
    have s2121 : (v k 18 65) = 1 := Classical.byContradiction (fun hw => l2121 k a0 s191 hw)
    have s2122 : (v k 18 65) = 2 := Classical.byContradiction (fun hw => l2122 k a0 s192 hw)
    exact l26 k s2121 s2122

private theorem l4866 (k : Nat) : ((v k 648 2358) ≠ 0) → ((v k 648 2359) ≠ 0) → False := by
    intro a0 a1
    have s4812 : (v k 648 2359) ≠ 3 := (fun hw => l4812 k hw)
    have s4281 : (v k 648 2359) ≠ 1 := (fun hw => l4281 k hw a0)
    have s4283 : (v k 648 2359) ≠ 2 := (fun hw => l4283 k hw a0)
    exact l1618 k a1 s4281 s4283 s4812

private theorem l4867 (k : Nat) : ((v k 324 1178) ≠ 0) → ((v k 108 393) ≠ 0) → ((v k 324 1179) ≠ 0) → False := by
    intro a0 a1 a2
    have s3389 : (v k 324 1179) ≠ 1 := (fun hw => l3389 k hw a0 a1)
    have s3392 : (v k 324 1179) ≠ 2 := (fun hw => l3392 k hw a0 a1)
    have s3396 : (v k 324 1179) ≠ 3 := (fun hw => l3396 k hw a0 a1)
    exact l1072 k a2 s3389 s3392 s3396

private theorem l4869 (k : Nat) : ((v k 216 774) ≠ 0) → ((v k 216 775) ≠ 0) → False := by
    intro a0 a1
    have s4844 : (v k 216 775) ≠ 3 := (fun hw => l4844 k hw)
    have s2941 : (v k 216 775) ≠ 1 := (fun hw => l2941 k hw a0)
    have s2943 : (v k 216 775) ≠ 2 := (fun hw => l2943 k hw a0)
    exact l792 k a1 s2941 s2943 s4844

private theorem l4872 (k : Nat) : ((v k 54 193) = 2) → False := by
    intro a0
    have s2089 : (v k 54 192) = 0 := Classical.byContradiction (fun hw => l2089 k a0 hw)
    have s2090 : (v k 54 192) = 1 := Classical.byContradiction (fun hw => l2090 k a0 hw)
    exact l177 k s2089 s2090

private theorem l4873 (k : Nat) : ((v k 54 193) = 3) → False := by
    intro a0
    have s2092 : (v k 54 192) = 0 := Classical.byContradiction (fun hw => l2092 k a0 hw)
    have s2094 : (v k 54 192) = 2 := Classical.byContradiction (fun hw => l2094 k a0 hw)
    exact l178 k s2092 s2094

private theorem l4874 (k : Nat) : ((v k 324 1174) ≠ 0) → ((v k 324 1175) ≠ 0) → False := by
    intro a0 a1
    have s3335 : (v k 324 1175) ≠ 1 := (fun hw => l3335 k hw a0)
    have s3337 : (v k 324 1175) ≠ 2 := (fun hw => l3337 k hw a0)
    have s3340 : (v k 324 1175) ≠ 3 := (fun hw => l3340 k hw a0)
    exact l1044 k a1 s3335 s3337 s3340

private theorem l4875 (k : Nat) : ((v k 162 586) ≠ 0) → ((v k 162 587) ≠ 0) → False := by
    intro a0 a1
    have s4840 : (v k 162 586) ≠ 2 := (fun hw => l4840 k hw a1)
    have s2732 : (v k 162 587) ≠ 3 := (fun hw => l2732 k hw s4840)
    have s2725 : (v k 162 587) ≠ 1 := (fun hw => l2725 k hw a0)
    have s2727 : (v k 162 587) ≠ 2 := (fun hw => l2727 k hw a0)
    exact l652 k a1 s2725 s2727 s2732

private theorem l4876 (k : Nat) : ((v k 162 584) ≠ 0) → ((v k 162 585) ≠ 3) → ((v k 54 195) ≠ 0) → ((v k 162 585) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2699 : (v k 162 585) ≠ 1 := (fun hw => l2699 k hw a0 a2)
    have s2702 : (v k 162 585) ≠ 2 := (fun hw => l2702 k hw a0 a2)
    exact l638 k a3 s2699 s2702 a1

private theorem l4877 (k : Nat) : ((v k 54 195) = 3) → ((v k 54 194) ≠ 0) → False := by
    intro a0 a1
    have s2120 : (v k 18 65) = 0 := Classical.byContradiction (fun hw => l2120 k a0 a1 hw)
    have s23 : (v k 18 65) ≠ 1 := (fun hw => l23 k s2120 hw)
    have s24 : (v k 18 65) ≠ 2 := (fun hw => l24 k s2120 hw)
    have s2121 : (v k 54 194) = 1 := Classical.byContradiction (fun hw => l2121 k a0 hw s23)
    have s2122 : (v k 54 194) = 2 := Classical.byContradiction (fun hw => l2122 k a0 hw s24)
    exact l194 k s2121 s2122

private theorem l4882 (k : Nat) : ((v k 12 43) = 2) → ((v k 36 129) = 3) → False := by
    intro a0 a1
    have s3 : (v k 12 43) ≠ 0 := (fun hw => l3 k hw a0)
    have s5 : (v k 12 43) ≠ 1 := (fun hw => l5 k hw a0)
    have s1978 : (v k 36 128) = 0 := Classical.byContradiction (fun hw => l1978 k a1 hw s3)
    have s1979 : (v k 36 128) = 1 := Classical.byContradiction (fun hw => l1979 k a1 hw s5)
    exact l86 k s1978 s1979

private theorem l4884 (k : Nat) : ((v k 12 43) ≠ 2) → ((v k 36 129) = 3) → False := by
    intro a0 a1
    have s1980 : (v k 36 128) = 2 := Classical.byContradiction (fun hw => l1980 k a1 hw a0)
    have s87 : (v k 36 128) ≠ 0 := (fun hw => l87 k hw s1980)
    have s89 : (v k 36 128) ≠ 1 := (fun hw => l89 k hw s1980)
    have s1978 : (v k 12 43) = 0 := Classical.byContradiction (fun hw => l1978 k a1 s87 hw)
    have s1979 : (v k 12 43) = 1 := Classical.byContradiction (fun hw => l1979 k a1 s89 hw)
    exact l2 k s1978 s1979

private theorem l4885 (k : Nat) : ((v k 36 129) = 3) → False := by
    intro a0
    have s4882 : (v k 12 43) ≠ 2 := (fun hw => l4882 k hw a0)
    exact l4884 k s4882 a0

private theorem l4886 (k : Nat) (h : Excluded k) : ((v k 108 388) = 0) → ((v k 72 258) ≠ 0) → False := by
    intro a0 a1
    have s3209 : (v k 324 1164) ≠ 0 := (fun hw => l3209 k hw a0)
    have s4862 : (v k 324 1165) ≠ 0 := (fun hw => l4862 k h a0 hw a1)
    exact l4818 k s3209 s4862

private theorem l4887 (k : Nat) : ((v k 108 388) = 1) → ((v k 108 387) ≠ 0) → ((v k 36 129) ≠ 1) → False := by
    intro a0 a1 a2
    have s4872 : (v k 54 193) ≠ 2 := (fun hw => l4872 k hw)
    have s4873 : (v k 54 193) ≠ 3 := (fun hw => l4873 k hw)
    have s2341 : (v k 108 387) ≠ 1 := (fun hw => l2341 k a0 hw)
    have s2343 : (v k 54 194) = 0 := Classical.byContradiction (fun hw => l2343 k a0 a1 hw)
    have s2095 : (v k 54 193) ≠ 0 := (fun hw => l2095 k s2343 hw)
    have s183 : (v k 54 193) = 1 := Classical.byContradiction (fun hw => l183 k s2095 hw s4872 s4873)
    have s2314 : (v k 108 386) ≠ 1 := (fun hw => l2314 k hw s183)
    have s2333 : (v k 108 387) ≠ 2 := (fun hw => l2333 k hw s2314 a2)
    have s2337 : (v k 108 387) ≠ 3 := (fun hw => l2337 k hw s2314 a2)
    exact l393 k a1 s2341 s2333 s2337

private theorem l4889 (k : Nat) : ((v k 216 785) ≠ 1) → ((v k 432 1569) = 2) → ((v k 432 1570) ≠ 1) → ((v k 216 784) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s3812 : (v k 432 1570) ≠ 2 := (fun hw => l3812 k hw a1)
    have s1321 : (v k 432 1569) ≠ 1 := (fun hw => l1321 k hw a1)
    have s3065 : (v k 216 785) ≠ 3 := (fun hw => l3065 k hw a3)
    have s3062 : (v k 216 785) ≠ 2 := (fun hw => l3062 k hw a3)
    have s862 : (v k 216 785) = 0 := Classical.byContradiction (fun hw => l862 k hw a0 s3062 s3065)
    have s3819 : (v k 432 1570) ≠ 3 := (fun hw => l3819 k hw s1321 a0)
    have s3808 : (v k 432 1570) ≠ 0 := (fun hw => l3808 k hw s862)
    exact l1324 k s3808 a2 s3812 s3819

private theorem l4890 (k : Nat) (h : Excluded k) : ((v k 216 785) = 1) → ((v k 648 2360) ≠ 0) → ((v k 216 786) ≠ 2) → ((v k 36 131) = 0) → False := by
    intro a0 a1 a2 a3
    have s4828 : (v k 432 1573) ≠ 3 := (fun hw => l4828 k hw)
    have s4827 : (v k 432 1573) ≠ 2 := (fun hw => l4827 k hw)
    have s4772 : (v k 1296 4722) ≠ 3 := (fun hw => l4772 k h hw)
    have s4773 : (v k 1296 4721) ≠ 3 := (fun hw => l4773 k hw)
    have s3094 : (v k 216 787) ≠ 3 := (fun hw => l3094 k hw a2)
    have s2406 : (v k 108 393) ≠ 0 := (fun hw => l2406 k hw a3)
    have s2232 : (v k 72 262) ≠ 0 := (fun hw => l2232 k hw a3)
    have s863 : (v k 216 785) ≠ 0 := (fun hw => l863 k hw a0)
    have s3070 : (v k 216 786) ≠ 1 := (fun hw => l3070 k hw a0)
    have s3082 : (v k 216 786) ≠ 3 := (fun hw => l3082 k hw s863 s2406 s2232)
    have s3090 : (v k 216 787) ≠ 2 := (fun hw => l3090 k hw s3070)
    have s869 : (v k 216 786) = 0 := Classical.byContradiction (fun hw => l869 k hw s3070 a2 s3082)
    have s3862 : (v k 432 1574) ≠ 3 := (fun hw => l3862 k hw s4827 s3090)
    have s3085 : (v k 216 787) ≠ 0 := (fun hw => l3085 k hw s869)
    have s3822 : (v k 432 1572) ≠ 0 := (fun hw => l3822 k hw s869)
    have s876 : (v k 216 787) = 1 := Classical.byContradiction (fun hw => l876 k s3085 hw s3090 s3094)
    have s4307 : (v k 648 2361) ≠ 1 := (fun hw => l4307 k hw a1 s3085)
    have s4310 : (v k 648 2361) ≠ 2 := (fun hw => l4310 k hw a1 s3085)
    have s4314 : (v k 648 2361) ≠ 3 := (fun hw => l4314 k hw a1 s3085)
    have s3841 : (v k 432 1573) ≠ 1 := (fun hw => l3841 k hw s3822)
    have s3852 : (v k 432 1574) ≠ 1 := (fun hw => l3852 k hw s876)
    have s1632 : (v k 648 2361) = 0 := Classical.byContradiction (fun hw => l1632 k hw s4307 s4310 s4314)
    have s1345 : (v k 432 1573) = 0 := Classical.byContradiction (fun hw => l1345 k hw s3841 s4827 s4828)
    have s4748 : (v k 1296 4722) ≠ 0 := (fun hw => l4748 k hw s1632)
    have s3849 : (v k 432 1574) ≠ 0 := (fun hw => l3849 k hw s1345)
    have s4710 : (v k 1296 4719) ≠ 0 := (fun hw => l4710 k hw s1345)
    have s1352 : (v k 432 1574) = 2 := Classical.byContradiction (fun hw => l1352 k s3849 s3852 hw s3862)
    have s4727 : (v k 1296 4720) ≠ 1 := (fun hw => l4727 k hw s4710 a1)
    have s4730 : (v k 1296 4720) ≠ 2 := (fun hw => l4730 k hw s4710 a1)
    have s4734 : (v k 1296 4720) ≠ 3 := (fun hw => l4734 k hw s4710 a1)
    have s4756 : (v k 1296 4722) ≠ 2 := (fun hw => l4756 k hw s1352)
    have s4742 : (v k 1296 4721) ≠ 2 := (fun hw => l4742 k hw s4727)
    have s1898 : (v k 1296 4720) = 0 := Classical.byContradiction (fun hw => l1898 k hw s4727 s4730 s4734)
    have s1912 : (v k 1296 4722) = 1 := Classical.byContradiction (fun hw => l1912 k s4748 hw s4756 s4772)
    have s4737 : (v k 1296 4721) ≠ 0 := (fun hw => l4737 k hw s1898)
    have s4750 : (v k 1296 4721) ≠ 1 := (fun hw => l4750 k s1912 hw)
    exact l1905 k s4737 s4750 s4742 s4773

private theorem l4891 (k : Nat) : ((v k 432 1566) ≠ 0) → ((v k 432 1567) ≠ 0) → ((v k 432 1567) ≠ 1) → False := by
    intro a0 a1 a2
    have s3773 : (v k 432 1567) ≠ 2 := (fun hw => l3773 k hw a0)
    have s3776 : (v k 432 1567) ≠ 3 := (fun hw => l3776 k hw a0)
    exact l1303 k a1 a2 s3773 s3776

private theorem l4892 (k : Nat) : ((v k 432 1567) ≠ 0) → ((v k 432 1567) ≠ 1) → False := by
    intro a0 a1
    have s4891 : (v k 432 1566) = 0 := Classical.byContradiction (fun hw => l4891 k hw a0 a1)
    have s1297 : (v k 432 1566) ≠ 1 := (fun hw => l1297 k s4891 hw)
    have s3774 : (v k 432 1567) ≠ 2 := (fun hw => l3774 k hw s1297)
    have s3777 : (v k 432 1567) ≠ 3 := (fun hw => l3777 k hw s1297)
    exact l1303 k a0 a1 s3774 s3777

private theorem l4893 (k : Nat) : ((v k 432 1569) ≠ 0) → ((v k 1296 4707) ≠ 0) → ((v k 1296 4706) ≠ 0) → False := by
    intro a0 a1 a2
    have s4657 : (v k 1296 4707) ≠ 1 := (fun hw => l4657 k hw a2 a0)
    have s4664 : (v k 1296 4707) ≠ 3 := (fun hw => l4664 k hw a2 a0)
    have s4660 : (v k 1296 4707) ≠ 2 := (fun hw => l4660 k hw a2 a0)
    exact l1856 k a1 s4657 s4660 s4664

private theorem l4894 (k : Nat) : ((v k 144 522) ≠ 0) → ((v k 144 523) ≠ 1) → ((v k 144 523) ≠ 0) → False := by
    intro a0 a1 a2
    have s2567 : (v k 144 523) ≠ 2 := (fun hw => l2567 k hw a0)
    have s2570 : (v k 144 523) ≠ 3 := (fun hw => l2570 k hw a0)
    exact l547 k a2 a1 s2567 s2570

private theorem l4895 (k : Nat) : ((v k 144 523) ≠ 1) → ((v k 144 523) ≠ 0) → False := by
    intro a0 a1
    have s4894 : (v k 144 522) = 0 := Classical.byContradiction (fun hw => l4894 k hw a0 a1)
    have s541 : (v k 144 522) ≠ 1 := (fun hw => l541 k s4894 hw)
    have s2568 : (v k 144 523) ≠ 2 := (fun hw => l2568 k hw s541)
    have s2571 : (v k 144 523) ≠ 3 := (fun hw => l2571 k hw s541)
    exact l547 k a1 a0 s2568 s2571

private theorem l4896 (k : Nat) (h : Excluded k) : ((v k 144 521) ≠ 0) → ((v k 324 1172) ≠ 0) → ((v k 108 389) = 0) → False := by
    intro a0 a1 a2
    have s4770 : (v k 1296 4692) ≠ 3 := (fun hw => l4770 k h hw)
    have s4779 : (v k 1296 4691) ≠ 3 := (fun hw => l4779 k hw)
    have s2978 : (v k 216 778) ≠ 0 := (fun hw => l2978 k hw a2)
    have s2993 : (v k 216 779) ≠ 1 := (fun hw => l2993 k hw s2978)
    have s4793 : (v k 216 779) = 0 := Classical.byContradiction (fun hw => l4793 k s2993 hw)
    have s3001 : (v k 216 780) ≠ 0 := (fun hw => l3001 k hw s4793)
    have s3026 : (v k 216 781) ≠ 3 := (fun hw => l3026 k hw s3001)
    have s3023 : (v k 216 781) ≠ 2 := (fun hw => l3023 k hw s3001)
    have s3021 : (v k 216 781) ≠ 1 := (fun hw => l3021 k hw s3001)
    have s834 : (v k 216 781) = 0 := Classical.byContradiction (fun hw => l834 k hw s3021 s3023 s3026)
    have s4126 : (v k 648 2343) ≠ 0 := (fun hw => l4126 k hw s834)
    have s4143 : (v k 648 2344) ≠ 1 := (fun hw => l4143 k hw s4126 a1)
    have s4158 : (v k 648 2345) ≠ 2 := (fun hw => l4158 k hw s4143)
    have s4161 : (v k 648 2345) ≠ 3 := (fun hw => l4161 k hw s4143)
    have s4150 : (v k 648 2344) ≠ 3 := (fun hw => l4150 k hw s4126 a1)
    have s4146 : (v k 648 2344) ≠ 2 := (fun hw => l4146 k hw s4126 a1)
    have s1534 : (v k 648 2344) = 0 := Classical.byContradiction (fun hw => l1534 k hw s4143 s4146 s4150)
    have s4153 : (v k 648 2345) ≠ 0 := (fun hw => l4153 k hw s1534)
    have s1541 : (v k 648 2345) = 1 := Classical.byContradiction (fun hw => l1541 k s4153 hw s4158 s4161)
    have s4600 : (v k 1296 4690) ≠ 1 := (fun hw => l4600 k hw s1541)
    have s4616 : (v k 1296 4691) ≠ 2 := (fun hw => l4616 k hw s4600)
    have s2363 : (v k 108 390) ≠ 0 := (fun hw => l2363 k hw a2)
    have s2383 : (v k 108 391) ≠ 1 := (fun hw => l2383 k hw s2363)
    have s3041 : (v k 216 782) ≠ 3 := (fun hw => l3041 k hw s3021 s2383)
    have s2385 : (v k 108 391) ≠ 2 := (fun hw => l2385 k hw s2363)
    have s2388 : (v k 108 391) ≠ 3 := (fun hw => l2388 k hw s2363)
    have s421 : (v k 108 391) = 0 := Classical.byContradiction (fun hw => l421 k hw s2383 s2385 s2388)
    have s3030 : (v k 216 782) ≠ 0 := (fun hw => l3030 k hw s421)
    have s3037 : (v k 216 782) ≠ 2 := (fun hw => l3037 k hw s3021 s2383)
    have s841 : (v k 216 782) = 1 := Classical.byContradiction (fun hw => l841 k s3030 hw s3037 s3041)
    have s4168 : (v k 648 2346) ≠ 1 := (fun hw => l4168 k hw s841)
    have s3306 : (v k 324 1173) ≠ 0 := (fun hw => l3306 k hw s421)
    have s4173 : (v k 648 2346) ≠ 2 := (fun hw => l4173 k hw s4153 s3306 s3030)
    have s4178 : (v k 648 2346) ≠ 3 := (fun hw => l4178 k hw s4153 s3306 s3030)
    have s1548 : (v k 648 2346) = 0 := Classical.byContradiction (fun hw => l1548 k hw s4168 s4173 s4178)
    have s4622 : (v k 1296 4692) ≠ 0 := (fun hw => l4622 k hw s1548)
    have s3658 : (v k 432 1558) ≠ 0 := (fun hw => l3658 k hw s4793)
    have s3678 : (v k 432 1559) ≠ 3 := (fun hw => l3678 k hw s3658)
    have s3675 : (v k 432 1559) ≠ 2 := (fun hw => l3675 k hw s3658)
    have s3673 : (v k 432 1559) ≠ 1 := (fun hw => l3673 k hw s3658)
    have s1247 : (v k 432 1559) = 0 := Classical.byContradiction (fun hw => l1247 k hw s3673 s3675 s3678)
    have s3681 : (v k 432 1560) ≠ 0 := (fun hw => l3681 k hw s1247)
    have s3701 : (v k 432 1561) ≠ 1 := (fun hw => l3701 k hw s3681)
    have s3721 : (v k 432 1562) ≠ 3 := (fun hw => l3721 k hw s3701 s3021)
    have s3710 : (v k 432 1562) ≠ 0 := (fun hw => l3710 k hw s834)
    have s3717 : (v k 432 1562) ≠ 2 := (fun hw => l3717 k hw s3701 s3021)
    have s1268 : (v k 432 1562) = 1 := Classical.byContradiction (fun hw => l1268 k s3710 hw s3717 s3721)
    have s3725 : (v k 432 1563) ≠ 1 := (fun hw => l3725 k hw s1268)
    have s3740 : (v k 432 1564) ≠ 1 := (fun hw => l3740 k hw s841)
    have s3730 : (v k 432 1563) ≠ 2 := (fun hw => l3730 k hw s3710 a0)
    have s3734 : (v k 432 1563) ≠ 3 := (fun hw => l3734 k hw s3710 a0)
    have s3750 : (v k 432 1564) ≠ 3 := (fun hw => l3750 k hw s3730 s3037)
    have s1275 : (v k 432 1563) = 0 := Classical.byContradiction (fun hw => l1275 k hw s3725 s3730 s3734)
    have s3737 : (v k 432 1564) ≠ 0 := (fun hw => l3737 k hw s1275)
    have s4584 : (v k 1296 4689) ≠ 0 := (fun hw => l4584 k hw s1275)
    have s1282 : (v k 432 1564) = 2 := Classical.byContradiction (fun hw => l1282 k s3737 s3740 hw s3750)
    have s4604 : (v k 1296 4690) ≠ 2 := (fun hw => l4604 k hw s4584 s4153)
    have s4608 : (v k 1296 4690) ≠ 3 := (fun hw => l4608 k hw s4584 s4153)
    have s4630 : (v k 1296 4692) ≠ 2 := (fun hw => l4630 k hw s1282)
    have s1821 : (v k 1296 4690) = 0 := Classical.byContradiction (fun hw => l1821 k hw s4600 s4604 s4608)
    have s1835 : (v k 1296 4692) = 1 := Classical.byContradiction (fun hw => l1835 k s4622 hw s4630 s4770)
    have s4611 : (v k 1296 4691) ≠ 0 := (fun hw => l4611 k hw s1821)
    have s4624 : (v k 1296 4691) ≠ 1 := (fun hw => l4624 k s1835 hw)
    exact l1828 k s4611 s4624 s4616 s4779

private theorem l4902 (k : Nat) : ((v k 216 784) ≠ 1) → ((v k 432 1569) ≠ 2) → ((v k 432 1567) ≠ 1) → ((v k 144 522) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s4892 : (v k 432 1567) = 0 := Classical.byContradiction (fun hw => l4892 k hw a2)
    have s3779 : (v k 432 1568) ≠ 0 := (fun hw => l3779 k hw s4892)
    have s2565 : (v k 144 523) ≠ 1 := (fun hw => l2565 k hw a3)
    have s4895 : (v k 144 523) = 0 := Classical.byContradiction (fun hw => l4895 k s2565 hw)
    have s3794 : (v k 432 1569) ≠ 0 := (fun hw => l3794 k hw s4895)
    have s2567 : (v k 144 523) ≠ 2 := (fun hw => l2567 k hw a3)
    have s3787 : (v k 432 1568) ≠ 2 := (fun hw => l3787 k hw a2 a0)
    have s3791 : (v k 432 1568) ≠ 3 := (fun hw => l3791 k hw a2 a0)
    have s3806 : (v k 432 1569) ≠ 3 := (fun hw => l3806 k hw s3787 s2567)
    have s1310 : (v k 432 1568) = 1 := Classical.byContradiction (fun hw => l1310 k s3779 hw s3787 s3791)
    have s1317 : (v k 432 1569) = 1 := Classical.byContradiction (fun hw => l1317 k s3794 hw a1 s3806)
    exact l3795 k s1317 s1310

private theorem l4903 (k : Nat) : ((v k 324 1170) ≠ 0) → ((v k 324 1171) ≠ 0) → False := by
    intro a0 a1
    have s4839 : (v k 324 1171) ≠ 2 := (fun hw => l4839 k hw)
    have s3283 : (v k 324 1171) ≠ 1 := (fun hw => l3283 k hw a0)
    have s3288 : (v k 324 1171) ≠ 3 := (fun hw => l3288 k hw a0)
    exact l1016 k a1 s3283 s4839 s3288

private theorem l4904 (k : Nat) : ((v k 36 129) = 0) → ((v k 54 194) ≠ 0) → ((v k 108 388) ≠ 0) → False := by
    intro a0 a1 a2
    have s93 : (v k 36 129) ≠ 1 := (fun hw => l93 k a0 hw)
    have s2326 : (v k 108 387) ≠ 0 := (fun hw => l2326 k hw a0)
    have s4887 : (v k 108 388) ≠ 1 := (fun hw => l4887 k hw s2326 s93)
    have s2350 : (v k 108 388) ≠ 3 := (fun hw => l2350 k hw s2326 a1)
    have s2346 : (v k 108 388) ≠ 2 := (fun hw => l2346 k hw s2326 a1)
    exact l400 k a2 s4887 s2346 s2350

private theorem l4906 (k : Nat) : ((v k 162 584) ≠ 0) → ((v k 162 585) ≠ 0) → ((v k 54 195) ≠ 0) → False := by
    intro a0 a1 a2
    have s4855 : (v k 162 585) ≠ 3 := (fun hw => l4855 k hw a0)
    exact l4876 k a0 s4855 a2 a1

private theorem l4908 (k : Nat) : ((v k 216 783) ≠ 0) → ((v k 216 784) ≠ 0) → ((v k 216 784) ≠ 1) → ((v k 108 392) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3050 : (v k 216 784) ≠ 2 := (fun hw => l3050 k hw a0 a3)
    have s3054 : (v k 216 784) ≠ 3 := (fun hw => l3054 k hw a0 a3)
    exact l855 k a1 a2 s3050 s3054

private theorem l4909 (k : Nat) : ((v k 162 582) ≠ 0) → ((v k 162 583) ≠ 0) → False := by
    intro a0 a1
    have s2673 : (v k 162 583) ≠ 1 := (fun hw => l2673 k hw a0)
    have s2675 : (v k 162 583) ≠ 2 := (fun hw => l2675 k hw a0)
    have s2678 : (v k 162 583) ≠ 3 := (fun hw => l2678 k hw a0)
    exact l624 k a1 s2673 s2675 s2678

private theorem l4910 (k : Nat) : ((v k 162 580) ≠ 0) → ((v k 162 581) ≠ 0) → False := by
    intro a0 a1
    have s2645 : (v k 162 581) ≠ 1 := (fun hw => l2645 k hw a0)
    have s2647 : (v k 162 581) ≠ 2 := (fun hw => l2647 k hw a0)
    have s2650 : (v k 162 581) ≠ 3 := (fun hw => l2650 k hw a0)
    exact l610 k a1 s2645 s2647 s2650

private theorem l4911 (k : Nat) : ((v k 54 193) ≠ 0) → ((v k 162 579) ≠ 0) → False := by
    intro a0 a1
    have s4872 : (v k 54 193) ≠ 2 := (fun hw => l4872 k hw)
    have s4873 : (v k 54 193) ≠ 3 := (fun hw => l4873 k hw)
    have s4842 : (v k 162 577) ≠ 2 := (fun hw => l4842 k hw)
    have s183 : (v k 54 193) = 1 := Classical.byContradiction (fun hw => l183 k a0 hw s4872 s4873)
    have s2087 : (v k 54 192) = 0 := Classical.byContradiction (fun hw => l2087 k s183 hw)
    have s2618 : (v k 162 579) ≠ 1 := (fun hw => l2618 k hw s183)
    have s2575 : (v k 162 576) ≠ 0 := (fun hw => l2575 k hw s2087)
    have s2593 : (v k 162 577) ≠ 1 := (fun hw => l2593 k hw s2575)
    have s2598 : (v k 162 577) ≠ 3 := (fun hw => l2598 k hw s2575)
    have s582 : (v k 162 577) = 0 := Classical.byContradiction (fun hw => l582 k hw s2593 s4842 s2598)
    have s2601 : (v k 162 578) ≠ 0 := (fun hw => l2601 k hw s582)
    have s2622 : (v k 162 579) ≠ 2 := (fun hw => l2622 k hw s2601 a0)
    have s2626 : (v k 162 579) ≠ 3 := (fun hw => l2626 k hw s2601 a0)
    exact l596 k a1 s2618 s2622 s2626

private theorem l4917 (k : Nat) : ((v k 54 190) ≠ 0) → ((v k 54 191) ≠ 2) → ((v k 54 191) ≠ 0) → False := by
    intro a0 a1 a2
    have s2059 : (v k 54 191) ≠ 1 := (fun hw => l2059 k hw a0)
    have s2064 : (v k 54 191) ≠ 3 := (fun hw => l2064 k hw a0)
    exact l169 k a2 s2059 a1 s2064

private theorem l4920 (k : Nat) : ((v k 48 168) ≠ 0) → ((v k 48 169) ≠ 0) → False := by
    intro a0 a1
    have s2025 : (v k 48 169) ≠ 1 := (fun hw => l2025 k hw a0)
    have s2027 : (v k 48 169) ≠ 2 := (fun hw => l2027 k hw a0)
    have s2030 : (v k 48 169) ≠ 3 := (fun hw => l2030 k hw a0)
    exact l127 k a1 s2025 s2027 s2030

private theorem l4921 (k : Nat) : ((v k 24 84) ≠ 0) → ((v k 24 85) ≠ 0) → False := by
    intro a0 a1
    have s1931 : (v k 24 85) ≠ 1 := (fun hw => l1931 k hw a0)
    have s1933 : (v k 24 85) ≠ 2 := (fun hw => l1933 k hw a0)
    have s1936 : (v k 24 85) ≠ 3 := (fun hw => l1936 k hw a0)
    exact l36 k a1 s1931 s1933 s1936

private theorem l4922 (k : Nat) (h : Excluded k) : ((v k 216 761) ≠ 0) → ((v k 72 255) = 0) → ((v k 216 765) ≠ 0) → ((v k 108 382) = 0) → False := by
    intro a0 a1 a2 a3
    have s4834 : (v k 144 509) ≠ 2 := (fun hw => l4834 k hw)
    have s4836 : (v k 432 1525) ≠ 3 := (fun hw => l4836 k hw)
    have s4835 : (v k 432 1527) ≠ 3 := (fun hw => l4835 k hw)
    have s4765 : (v k 1296 4590) ≠ 3 := (fun hw => l4765 k h hw)
    have s4810 : (v k 1296 4589) ≠ 3 := (fun hw => l4810 k hw)
    have s2458 : (v k 144 510) ≠ 0 := (fun hw => l2458 k hw a1)
    have s2166 : (v k 24 85) ≠ 0 := (fun hw => l2166 k a1 hw)
    have s4921 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l4921 k hw s2166)
    have s30 : (v k 24 84) ≠ 1 := (fun hw => l30 k s4921 hw)
    have s1934 : (v k 24 85) ≠ 2 := (fun hw => l1934 k hw s30)
    have s2006 : (v k 48 168) ≠ 0 := (fun hw => l2006 k hw s4921)
    have s2027 : (v k 48 169) ≠ 2 := (fun hw => l2027 k hw s2006)
    have s2046 : (v k 48 170) ≠ 3 := (fun hw => l2046 k hw s2027 s1934)
    have s1937 : (v k 24 85) ≠ 3 := (fun hw => l1937 k hw s30)
    have s36 : (v k 24 85) = 1 := Classical.byContradiction (fun hw => l36 k s2166 hw s1934 s1937)
    have s2036 : (v k 48 170) ≠ 1 := (fun hw => l2036 k hw s36)
    have s4920 : (v k 48 169) = 0 := Classical.byContradiction (fun hw => l4920 k s2006 hw)
    have s2033 : (v k 48 170) ≠ 0 := (fun hw => l2033 k hw s4920)
    have s134 : (v k 48 170) = 2 := Classical.byContradiction (fun hw => l134 k s2033 s2036 hw s2046)
    have s2466 : (v k 144 510) ≠ 2 := (fun hw => l2466 k hw s134)
    have s2165 : (v k 72 254) ≠ 0 := (fun hw => l2165 k a1 hw)
    have s2420 : (v k 144 507) ≠ 0 := (fun hw => l2420 k hw s4920)
    have s2437 : (v k 144 508) ≠ 1 := (fun hw => l2437 k hw s2420 s2165)
    have s2455 : (v k 144 509) ≠ 3 := (fun hw => l2455 k hw s2437)
    have s2444 : (v k 144 508) ≠ 3 := (fun hw => l2444 k hw s2420 s2165)
    have s2440 : (v k 144 508) ≠ 2 := (fun hw => l2440 k hw s2420 s2165)
    have s456 : (v k 144 508) = 0 := Classical.byContradiction (fun hw => l456 k hw s2437 s2440 s2444)
    have s2447 : (v k 144 509) ≠ 0 := (fun hw => l2447 k hw s456)
    have s463 : (v k 144 509) = 1 := Classical.byContradiction (fun hw => l463 k s2447 hw s4834 s2455)
    have s2460 : (v k 144 510) ≠ 1 := (fun hw => l2460 k hw s463)
    have s470 : (v k 144 510) = 3 := Classical.byContradiction (fun hw => l470 k s2458 s2460 s2466 hw)
    have s3493 : (v k 432 1530) ≠ 3 := (fun hw => l3493 k hw s470)
    have s240 : (v k 72 255) ≠ 1 := (fun hw => l240 k a1 hw)
    have s3097 : (v k 324 1146) ≠ 0 := (fun hw => l3097 k hw a3)
    have s3120 : (v k 324 1147) ≠ 3 := (fun hw => l3120 k hw s3097)
    have s3115 : (v k 324 1147) ≠ 1 := (fun hw => l3115 k hw s3097)
    have s3117 : (v k 324 1147) ≠ 2 := (fun hw => l3117 k hw s3097)
    have s897 : (v k 324 1147) = 0 := Classical.byContradiction (fun hw => l897 k hw s3115 s3117 s3120)
    have s3864 : (v k 648 2294) ≠ 0 := (fun hw => l3864 k hw s897)
    have s3881 : (v k 648 2295) ≠ 1 := (fun hw => l3881 k hw s3864 a2)
    have s3888 : (v k 648 2295) ≠ 3 := (fun hw => l3888 k hw s3864 a2)
    have s3884 : (v k 648 2295) ≠ 2 := (fun hw => l3884 k hw s3864 a2)
    have s1373 : (v k 648 2295) = 0 := Classical.byContradiction (fun hw => l1373 k hw s3881 s3884 s3888)
    have s4356 : (v k 1296 4590) ≠ 0 := (fun hw => l4356 k hw s1373)
    have s2259 : (v k 108 381) ≠ 0 := (fun hw => l2259 k a3 hw)
    have s2786 : (v k 216 762) ≠ 3 := (fun hw => l2786 k hw a0 s2259 s2165)
    have s2777 : (v k 216 762) ≠ 1 := (fun hw => l2777 k hw a0 s2259 s2165)
    have s2781 : (v k 216 762) ≠ 2 := (fun hw => l2781 k hw a0 s2259 s2165)
    have s2794 : (v k 216 763) ≠ 2 := (fun hw => l2794 k hw s2777)
    have s2797 : (v k 216 763) ≠ 3 := (fun hw => l2797 k hw s2777)
    have s701 : (v k 216 762) = 0 := Classical.byContradiction (fun hw => l701 k hw s2777 s2781 s2786)
    have s3400 : (v k 432 1524) ≠ 0 := (fun hw => l3400 k hw s701)
    have s4837 : (v k 216 763) = 1 := Classical.byContradiction (fun hw => l4837 k s701 s2797 hw)
    have s3419 : (v k 432 1525) ≠ 1 := (fun hw => l3419 k hw s3400)
    have s3421 : (v k 432 1525) ≠ 2 := (fun hw => l3421 k hw s3400)
    have s2801 : (v k 216 764) ≠ 1 := (fun hw => l2801 k hw s4837)
    have s3430 : (v k 432 1526) ≠ 1 := (fun hw => l3430 k hw s4837)
    have s3440 : (v k 432 1526) ≠ 3 := (fun hw => l3440 k hw s3421 s2794)
    have s1100 : (v k 432 1525) = 0 := Classical.byContradiction (fun hw => l1100 k hw s3419 s3421 s4836)
    have s2821 : (v k 216 765) ≠ 2 := (fun hw => l2821 k hw s2801 s240)
    have s2825 : (v k 216 765) ≠ 3 := (fun hw => l2825 k hw s2801 s240)
    have s3427 : (v k 432 1526) ≠ 0 := (fun hw => l3427 k hw s1100)
    have s722 : (v k 216 765) = 1 := Classical.byContradiction (fun hw => l722 k a2 hw s2821 s2825)
    have s1107 : (v k 432 1526) = 2 := Classical.byContradiction (fun hw => l1107 k s3427 s3430 hw s3440)
    have s3483 : (v k 432 1530) ≠ 1 := (fun hw => l3483 k hw s722)
    have s3446 : (v k 432 1527) ≠ 2 := (fun hw => l3446 k hw s1107)
    have s3445 : (v k 432 1527) ≠ 1 := (fun hw => l3445 k hw s3427 s2447)
    have s1114 : (v k 432 1527) = 0 := Classical.byContradiction (fun hw => l1114 k hw s3445 s3446 s4835)
    have s3455 : (v k 432 1528) ≠ 0 := (fun hw => l3455 k hw s1114)
    have s3471 : (v k 432 1529) ≠ 1 := (fun hw => l3471 k hw s3455)
    have s4826 : (v k 432 1529) = 0 := Classical.byContradiction (fun hw => l4826 k s3471 hw)
    have s3479 : (v k 432 1530) ≠ 0 := (fun hw => l3479 k hw s4826)
    have s4318 : (v k 1296 4587) ≠ 0 := (fun hw => l4318 k hw s4826)
    have s1135 : (v k 432 1530) = 2 := Classical.byContradiction (fun hw => l1135 k s3479 s3483 hw s3493)
    have s4335 : (v k 1296 4588) ≠ 1 := (fun hw => l4335 k hw s4318 s3864)
    have s4338 : (v k 1296 4588) ≠ 2 := (fun hw => l4338 k hw s4318 s3864)
    have s4342 : (v k 1296 4588) ≠ 3 := (fun hw => l4342 k hw s4318 s3864)
    have s4364 : (v k 1296 4590) ≠ 2 := (fun hw => l4364 k hw s1135)
    have s4350 : (v k 1296 4589) ≠ 2 := (fun hw => l4350 k hw s4335)
    have s1653 : (v k 1296 4588) = 0 := Classical.byContradiction (fun hw => l1653 k hw s4335 s4338 s4342)
    have s1667 : (v k 1296 4590) = 1 := Classical.byContradiction (fun hw => l1667 k s4356 hw s4364 s4765)
    have s4345 : (v k 1296 4589) ≠ 0 := (fun hw => l4345 k hw s1653)
    have s4358 : (v k 1296 4589) ≠ 1 := (fun hw => l4358 k s1667 hw)
    exact l1660 k s4345 s4358 s4350 s4810

private theorem l4923 (k : Nat) (h : Excluded k) : ((v k 72 255) = 0) → ((v k 216 765) ≠ 0) → ((v k 216 760) ≠ 2) → ((v k 108 382) = 0) → ((v k 108 380) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4853 : (v k 72 253) ≠ 2 := (fun hw => l4853 k hw)
    have s2166 : (v k 24 85) ≠ 0 := (fun hw => l2166 k a0 hw)
    have s4921 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l4921 k hw s2166)
    have s4922 : (v k 216 761) = 0 := Classical.byContradiction (fun hw => l4922 k h hw a0 a1 a3)
    have s2139 : (v k 72 252) ≠ 0 := (fun hw => l2139 k hw s4921)
    have s2761 : (v k 216 760) ≠ 0 := (fun hw => l2761 k s4922 hw)
    have s2162 : (v k 72 253) ≠ 3 := (fun hw => l2162 k hw s2139)
    have s2157 : (v k 72 253) ≠ 1 := (fun hw => l2157 k hw s2139)
    have s225 : (v k 72 253) = 0 := Classical.byContradiction (fun hw => l225 k hw s2157 s4853 s2162)
    have s2734 : (v k 216 759) ≠ 0 := (fun hw => l2734 k hw s225)
    have s2751 : (v k 216 760) ≠ 1 := (fun hw => l2751 k hw s2734 a4)
    have s2758 : (v k 216 760) ≠ 3 := (fun hw => l2758 k hw s2734 a4)
    exact l687 k s2761 s2751 a2 s2758

private theorem l4924 (k : Nat) (h : Excluded k) : ((v k 216 765) ≠ 0) → ((v k 216 760) ≠ 2) → ((v k 108 382) = 0) → ((v k 108 380) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2800 : (v k 216 764) ≠ 0 := (fun hw => l2800 k hw a2)
    have s4923 : (v k 72 255) ≠ 0 := (fun hw => l4923 k h hw a0 a1 a2 a3)
    have s2817 : (v k 216 765) ≠ 1 := (fun hw => l2817 k hw s2800 s4923)
    have s2820 : (v k 216 765) ≠ 2 := (fun hw => l2820 k hw s2800 s4923)
    have s2824 : (v k 216 765) ≠ 3 := (fun hw => l2824 k hw s2800 s4923)
    exact l722 k a0 s2817 s2820 s2824

private theorem l4926 (k : Nat) : ((v k 72 252) ≠ 0) → ((v k 72 253) ≠ 0) → False := by
    intro a0 a1
    have s4853 : (v k 72 253) ≠ 2 := (fun hw => l4853 k hw)
    have s2157 : (v k 72 253) ≠ 1 := (fun hw => l2157 k hw a0)
    have s2162 : (v k 72 253) ≠ 3 := (fun hw => l2162 k hw a0)
    exact l225 k a1 s2157 s4853 s2162

private theorem l4928 (k : Nat) : ((v k 432 1541) ≠ 0) → ((v k 432 1544) ≠ 2) → ((v k 432 1542) ≠ 2) → ((v k 432 1544) ≠ 0) → ((v k 216 772) ≠ 2) → ((v k 216 771) ≠ 0) → ((v k 144 514) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s3548 : (v k 432 1543) ≠ 3 := (fun hw => l3548 k hw a2)
    have s3527 : (v k 432 1542) ≠ 1 := (fun hw => l3527 k hw a0 a5 a6)
    have s3536 : (v k 432 1542) ≠ 3 := (fun hw => l3536 k hw a0 a5 a6)
    have s3544 : (v k 432 1543) ≠ 2 := (fun hw => l3544 k hw s3527)
    have s1163 : (v k 432 1542) = 0 := Classical.byContradiction (fun hw => l1163 k hw s3527 a2 s3536)
    have s3562 : (v k 432 1544) ≠ 3 := (fun hw => l3562 k hw s3544 a4)
    have s3539 : (v k 432 1543) ≠ 0 := (fun hw => l3539 k hw s1163)
    have s1177 : (v k 432 1544) = 1 := Classical.byContradiction (fun hw => l1177 k a3 hw a1 s3562)
    have s1170 : (v k 432 1543) = 1 := Classical.byContradiction (fun hw => l1170 k s3539 hw s3544 s3548)
    exact l3551 k s1177 s1170

private theorem l4929 (k : Nat) : ((v k 432 1539) ≠ 0) → ((v k 432 1540) ≠ 0) → ((v k 432 1540) ≠ 1) → ((v k 216 770) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s3504 : (v k 432 1540) ≠ 2 := (fun hw => l3504 k hw a0 a3)
    have s3508 : (v k 432 1540) ≠ 3 := (fun hw => l3508 k hw a0 a3)
    exact l1149 k a1 a2 s3504 s3508

private theorem l4930 (k : Nat) (h : Excluded k) : ((v k 432 1540) ≠ 0) → ((v k 1296 4620) ≠ 0) → ((v k 432 1540) ≠ 1) → ((v k 216 770) ≠ 2) → ((v k 1296 4618) ≠ 1) → ((v k 648 2309) ≠ 0) → ((v k 216 770) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6
    have s4766 : (v k 1296 4620) ≠ 3 := (fun hw => l4766 k h hw)
    have s4807 : (v k 1296 4619) ≠ 3 := (fun hw => l4807 k hw)
    have s4406 : (v k 1296 4619) ≠ 2 := (fun hw => l4406 k hw a4)
    have s4929 : (v k 432 1539) = 0 := Classical.byContradiction (fun hw => l4929 k hw a0 a2 a6)
    have s1144 : (v k 432 1539) ≠ 2 := (fun hw => l1144 k s4929 hw)
    have s4374 : (v k 1296 4617) ≠ 0 := (fun hw => l4374 k hw s4929)
    have s3510 : (v k 432 1540) ≠ 3 := (fun hw => l3510 k hw s1144 a3)
    have s4394 : (v k 1296 4618) ≠ 2 := (fun hw => l4394 k hw s4374 a5)
    have s4398 : (v k 1296 4618) ≠ 3 := (fun hw => l4398 k hw s4374 a5)
    have s1149 : (v k 432 1540) = 2 := Classical.byContradiction (fun hw => l1149 k a0 a2 hw s3510)
    have s1688 : (v k 1296 4618) = 0 := Classical.byContradiction (fun hw => l1688 k hw a4 s4394 s4398)
    have s4420 : (v k 1296 4620) ≠ 2 := (fun hw => l4420 k hw s1149)
    have s4401 : (v k 1296 4619) ≠ 0 := (fun hw => l4401 k hw s1688)
    have s1702 : (v k 1296 4620) = 1 := Classical.byContradiction (fun hw => l1702 k a1 hw s4420 s4766)
    have s1695 : (v k 1296 4619) = 1 := Classical.byContradiction (fun hw => l1695 k s4401 hw s4406 s4807)
    exact l4414 k s1702 s1695

private theorem l4932 (k : Nat) : ((v k 1296 4630) ≠ 0) → ((v k 1296 4631) ≠ 0) → False := by
    intro a0 a1
    have s4805 : (v k 1296 4631) ≠ 3 := (fun hw => l4805 k hw)
    have s4445 : (v k 1296 4631) ≠ 1 := (fun hw => l4445 k hw a0)
    have s4447 : (v k 1296 4631) ≠ 2 := (fun hw => l4447 k hw a0)
    exact l1723 k a1 s4445 s4447 s4805

private theorem l4933 (k : Nat) : ((v k 648 2315) = 3) → False := by
    intro a0
    have s3996 : (v k 648 2314) = 0 := Classical.byContradiction (fun hw => l3996 k a0 hw)
    have s3998 : (v k 648 2314) = 2 := Classical.byContradiction (fun hw => l3998 k a0 hw)
    exact l1438 k s3996 s3998

private theorem l4934 (k : Nat) : ((v k 648 2315) = 2) → False := by
    intro a0
    have s3993 : (v k 648 2314) = 0 := Classical.byContradiction (fun hw => l3993 k a0 hw)
    have s3994 : (v k 648 2314) = 1 := Classical.byContradiction (fun hw => l3994 k a0 hw)
    exact l1437 k s3993 s3994

private theorem l4935 (k : Nat) : ((v k 324 1157) = 2) → False := by
    intro a0
    have s3183 : (v k 324 1156) = 0 := Classical.byContradiction (fun hw => l3183 k a0 hw)
    have s3184 : (v k 324 1156) = 1 := Classical.byContradiction (fun hw => l3184 k a0 hw)
    exact l940 k s3183 s3184

private theorem l4936 (k : Nat) : ((v k 324 1157) = 3) → False := by
    intro a0
    have s3186 : (v k 324 1156) = 0 := Classical.byContradiction (fun hw => l3186 k a0 hw)
    have s3188 : (v k 324 1156) = 2 := Classical.byContradiction (fun hw => l3188 k a0 hw)
    exact l941 k s3186 s3188

private theorem l4937 (k : Nat) : ((v k 216 771) ≠ 0) → ((v k 648 2314) = 0) → False := by
    intro a0 a1
    have s4936 : (v k 324 1157) ≠ 3 := (fun hw => l4936 k hw)
    have s4935 : (v k 324 1157) ≠ 2 := (fun hw => l4935 k hw)
    have s3976 : (v k 324 1157) ≠ 0 := (fun hw => l3976 k a1 hw)
    have s946 : (v k 324 1157) = 1 := Classical.byContradiction (fun hw => l946 k s3976 hw s4935 s4936)
    have s3181 : (v k 324 1156) = 0 := Classical.byContradiction (fun hw => l3181 k s946 hw)
    have s3948 : (v k 648 2312) ≠ 0 := (fun hw => l3948 k hw s3181)
    have s3975 : (v k 648 2313) ≠ 0 := (fun hw => l3975 k a1 hw)
    have s3965 : (v k 648 2313) ≠ 1 := (fun hw => l3965 k hw s3948 a0)
    have s3968 : (v k 648 2313) ≠ 2 := (fun hw => l3968 k hw s3948 a0)
    have s3972 : (v k 648 2313) ≠ 3 := (fun hw => l3972 k hw s3948 a0)
    exact l1429 k s3975 s3965 s3968 s3972

private theorem l4938 (k : Nat) : ((v k 108 385) ≠ 1) → ((v k 54 193) ≠ 1) → ((v k 108 386) ≠ 1) → ((v k 108 386) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2323 : (v k 108 386) ≠ 3 := (fun hw => l2323 k hw a0 a1)
    have s2319 : (v k 108 386) ≠ 2 := (fun hw => l2319 k hw a0 a1)
    exact l386 k a3 a2 s2319 s2323

private theorem l4940 (k : Nat) : ((v k 72 256) = 1) → ((v k 72 257) ≠ 0) → False := by
    intro a0 a1
    have s247 : (v k 72 256) ≠ 0 := (fun hw => l247 k hw a0)
    have s2194 : (v k 72 257) ≠ 1 := (fun hw => l2194 k hw a0)
    have s2197 : (v k 72 257) ≠ 2 := (fun hw => l2197 k hw s247)
    have s2200 : (v k 72 257) ≠ 3 := (fun hw => l2200 k hw s247)
    exact l253 k a1 s2194 s2197 s2200

private theorem l4941 (k : Nat) (h : Excluded k) : ((v k 108 388) ≠ 0) → ((v k 648 2332) ≠ 2) → ((v k 324 1167) ≠ 2) → ((v k 324 1166) ≠ 0) → ((v k 324 1166) ≠ 1) → ((v k 24 86) ≠ 0) → ((v k 54 194) ≠ 0) → ((v k 108 387) ≠ 2) → ((v k 108 386) ≠ 0) → ((v k 72 257) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5 a6 a7 a8 a9
    have s4798 : (v k 648 2333) ≠ 2 := (fun hw => l4798 k hw)
    have s4803 : (v k 432 1555) ≠ 2 := (fun hw => l4803 k hw)
    have s4786 : (v k 1296 4667) ≠ 3 := (fun hw => l4786 k hw)
    have s4768 : (v k 1296 4668) ≠ 3 := (fun hw => l4768 k h hw)
    have s4940 : (v k 72 256) ≠ 1 := (fun hw => l4940 k hw a9)
    have s2201 : (v k 72 257) ≠ 3 := (fun hw => l2201 k hw s4940)
    have s2198 : (v k 72 257) ≠ 2 := (fun hw => l2198 k hw s4940)
    have s253 : (v k 72 257) = 1 := Classical.byContradiction (fun hw => l253 k a9 hw s2198 s2201)
    have s2206 : (v k 72 258) ≠ 1 := (fun hw => l2206 k hw s253)
    have s2229 : (v k 72 259) ≠ 3 := (fun hw => l2229 k hw s2206)
    have s2226 : (v k 72 259) ≠ 2 := (fun hw => l2226 k hw s2206)
    have s2355 : (v k 108 389) ≠ 1 := (fun hw => l2355 k hw a0)
    have s4819 : (v k 108 389) = 0 := Classical.byContradiction (fun hw => l4819 k a0 hw)
    have s4904 : (v k 36 129) ≠ 0 := (fun hw => l4904 k hw a6 a0)
    have s3261 : (v k 324 1167) ≠ 3 := (fun hw => l3261 k hw a4 s2355)
    have s2978 : (v k 216 778) ≠ 0 := (fun hw => l2978 k hw s4819)
    have s3250 : (v k 324 1167) ≠ 0 := (fun hw => l3250 k hw s4819)
    have s2329 : (v k 108 387) ≠ 1 := (fun hw => l2329 k hw a8 s4904)
    have s2336 : (v k 108 387) ≠ 3 := (fun hw => l2336 k hw a8 s4904)
    have s2213 : (v k 72 258) ≠ 2 := (fun hw => l2213 k hw a9 s4904 a5)
    have s2218 : (v k 72 258) ≠ 3 := (fun hw => l2218 k hw a9 s4904 a5)
    have s988 : (v k 324 1167) = 1 := Classical.byContradiction (fun hw => l988 k s3250 hw a2 s3261)
    have s393 : (v k 108 387) = 0 := Classical.byContradiction (fun hw => l393 k hw s2329 a7 s2336)
    have s260 : (v k 72 258) = 0 := Classical.byContradiction (fun hw => l260 k hw s2206 s2213 s2218)
    have s4073 : (v k 648 2334) ≠ 1 := (fun hw => l4073 k hw s988)
    have s2922 : (v k 216 774) ≠ 0 := (fun hw => l2922 k hw s393)
    have s2221 : (v k 72 259) ≠ 0 := (fun hw => l2221 k hw s260)
    have s4869 : (v k 216 775) = 0 := Classical.byContradiction (fun hw => l4869 k s2922 hw)
    have s267 : (v k 72 259) = 1 := Classical.byContradiction (fun hw => l267 k s2221 hw s2226 s2229)
    have s2949 : (v k 216 776) ≠ 0 := (fun hw => l2949 k hw s4869)
    have s2966 : (v k 216 777) ≠ 1 := (fun hw => l2966 k hw s267)
    have s2970 : (v k 216 777) ≠ 2 := (fun hw => l2970 k hw s2949 s2221)
    have s2974 : (v k 216 777) ≠ 3 := (fun hw => l2974 k hw s2949 s2221)
    have s2985 : (v k 216 778) ≠ 2 := (fun hw => l2985 k hw s2966 s2355)
    have s2989 : (v k 216 778) ≠ 3 := (fun hw => l2989 k hw s2966 s2355)
    have s806 : (v k 216 777) = 0 := Classical.byContradiction (fun hw => l806 k hw s2966 s2970 s2974)
    have s3642 : (v k 432 1556) ≠ 3 := (fun hw => l3642 k hw s4803 s2985)
    have s4086 : (v k 648 2334) ≠ 3 := (fun hw => l4086 k hw s4798 a2 s2985)
    have s813 : (v k 216 778) = 1 := Classical.byContradiction (fun hw => l813 k s2978 hw s2985 s2989)
    have s3602 : (v k 432 1554) ≠ 0 := (fun hw => l3602 k hw s806)
    have s4032 : (v k 648 2331) ≠ 0 := (fun hw => l4032 k hw s806)
    have s3632 : (v k 432 1556) ≠ 1 := (fun hw => l3632 k hw s813)
    have s3621 : (v k 432 1555) ≠ 1 := (fun hw => l3621 k hw s3602)
    have s3626 : (v k 432 1555) ≠ 3 := (fun hw => l3626 k hw s3602)
    have s4049 : (v k 648 2332) ≠ 1 := (fun hw => l4049 k hw s4032 a3)
    have s4056 : (v k 648 2332) ≠ 3 := (fun hw => l4056 k hw s4032 a3)
    have s1219 : (v k 432 1555) = 0 := Classical.byContradiction (fun hw => l1219 k hw s3621 s4803 s3626)
    have s1478 : (v k 648 2332) = 0 := Classical.byContradiction (fun hw => l1478 k hw s4049 a1 s4056)
    have s3629 : (v k 432 1556) ≠ 0 := (fun hw => l3629 k hw s1219)
    have s4472 : (v k 1296 4665) ≠ 0 := (fun hw => l4472 k hw s1219)
    have s4059 : (v k 648 2333) ≠ 0 := (fun hw => l4059 k hw s1478)
    have s1226 : (v k 432 1556) = 2 := Classical.byContradiction (fun hw => l1226 k s3629 s3632 hw s3642)
    have s4492 : (v k 1296 4666) ≠ 2 := (fun hw => l4492 k hw s4472 s4059)
    have s4489 : (v k 1296 4666) ≠ 1 := (fun hw => l4489 k hw s4472 s4059)
    have s4496 : (v k 1296 4666) ≠ 3 := (fun hw => l4496 k hw s4472 s4059)
    have s4079 : (v k 648 2334) ≠ 2 := (fun hw => l4079 k hw s4059 s3250 s2978)
    have s4518 : (v k 1296 4668) ≠ 2 := (fun hw => l4518 k hw s1226)
    have s4504 : (v k 1296 4667) ≠ 2 := (fun hw => l4504 k hw s4489)
    have s1751 : (v k 1296 4666) = 0 := Classical.byContradiction (fun hw => l1751 k hw s4489 s4492 s4496)
    have s1492 : (v k 648 2334) = 0 := Classical.byContradiction (fun hw => l1492 k hw s4073 s4079 s4086)
    have s4499 : (v k 1296 4667) ≠ 0 := (fun hw => l4499 k hw s1751)
    have s4510 : (v k 1296 4668) ≠ 0 := (fun hw => l4510 k hw s1492)
    have s1758 : (v k 1296 4667) = 1 := Classical.byContradiction (fun hw => l1758 k s4499 hw s4504 s4786)
    have s1765 : (v k 1296 4668) = 1 := Classical.byContradiction (fun hw => l1765 k s4510 hw s4518 s4768)
    exact l4512 k s1765 s1758

private theorem l4942 (k : Nat) (h : Excluded k) : ((v k 108 388) = 0) → ((v k 108 387) ≠ 2) → ((v k 108 386) ≠ 0) → False := by
    intro a0 a1 a2
    have s2339 : (v k 108 387) ≠ 0 := (fun hw => l2339 k a0 hw)
    have s4886 : (v k 72 258) = 0 := Classical.byContradiction (fun hw => l4886 k h a0 hw)
    have s2204 : (v k 36 129) ≠ 0 := (fun hw => l2204 k s4886 hw)
    have s2329 : (v k 108 387) ≠ 1 := (fun hw => l2329 k hw a2 s2204)
    have s2336 : (v k 108 387) ≠ 3 := (fun hw => l2336 k hw a2 s2204)
    exact l393 k s2339 s2329 a1 s2336

private theorem l4943 (k : Nat) (h : Excluded k) : ((v k 648 2333) ≠ 0) → ((v k 1296 4668) ≠ 2) → ((v k 1296 4665) ≠ 0) → ((v k 648 2334) ≠ 1) → ((v k 108 389) = 0) → False := by
    intro a0 a1 a2 a3 a4
    have s4786 : (v k 1296 4667) ≠ 3 := (fun hw => l4786 k hw)
    have s4768 : (v k 1296 4668) ≠ 3 := (fun hw => l4768 k h hw)
    have s3250 : (v k 324 1167) ≠ 0 := (fun hw => l3250 k hw a4)
    have s2978 : (v k 216 778) ≠ 0 := (fun hw => l2978 k hw a4)
    have s4492 : (v k 1296 4666) ≠ 2 := (fun hw => l4492 k hw a2 a0)
    have s4489 : (v k 1296 4666) ≠ 1 := (fun hw => l4489 k hw a2 a0)
    have s4496 : (v k 1296 4666) ≠ 3 := (fun hw => l4496 k hw a2 a0)
    have s4084 : (v k 648 2334) ≠ 3 := (fun hw => l4084 k hw a0 s3250 s2978)
    have s4079 : (v k 648 2334) ≠ 2 := (fun hw => l4079 k hw a0 s3250 s2978)
    have s4504 : (v k 1296 4667) ≠ 2 := (fun hw => l4504 k hw s4489)
    have s1751 : (v k 1296 4666) = 0 := Classical.byContradiction (fun hw => l1751 k hw s4489 s4492 s4496)
    have s1492 : (v k 648 2334) = 0 := Classical.byContradiction (fun hw => l1492 k hw a3 s4079 s4084)
    have s4499 : (v k 1296 4667) ≠ 0 := (fun hw => l4499 k hw s1751)
    have s4510 : (v k 1296 4668) ≠ 0 := (fun hw => l4510 k hw s1492)
    have s1758 : (v k 1296 4667) = 1 := Classical.byContradiction (fun hw => l1758 k s4499 hw s4504 s4786)
    have s1765 : (v k 1296 4668) = 1 := Classical.byContradiction (fun hw => l1765 k s4510 hw a1 s4768)
    exact l4512 k s1765 s1758

private theorem l4944 (k : Nat) : ((v k 324 1166) = 1) → ((v k 648 2332) ≠ 0) → ((v k 648 2331) ≠ 0) → False := by
    intro a0 a1 a2
    have s982 : (v k 324 1166) ≠ 0 := (fun hw => l982 k hw a0)
    have s4048 : (v k 648 2332) ≠ 1 := (fun hw => l4048 k hw a0)
    have s4052 : (v k 648 2332) ≠ 2 := (fun hw => l4052 k hw a2 s982)
    have s4056 : (v k 648 2332) ≠ 3 := (fun hw => l4056 k hw a2 s982)
    exact l1478 k a1 s4048 s4052 s4056

private theorem l4945 (k : Nat) (h : Excluded k) : ((v k 324 1166) ≠ 0) → ((v k 72 258) = 0) → ((v k 54 194) ≠ 0) → ((v k 108 387) ≠ 2) → ((v k 108 386) ≠ 0) → ((v k 72 257) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s4803 : (v k 432 1555) ≠ 2 := (fun hw => l4803 k hw)
    have s4942 : (v k 108 388) ≠ 0 := (fun hw => l4942 k h hw a3 a4)
    have s2355 : (v k 108 389) ≠ 1 := (fun hw => l2355 k hw s4942)
    have s4904 : (v k 36 129) ≠ 0 := (fun hw => l4904 k hw a2 s4942)
    have s2329 : (v k 108 387) ≠ 1 := (fun hw => l2329 k hw a4 s4904)
    have s2336 : (v k 108 387) ≠ 3 := (fun hw => l2336 k hw a4 s4904)
    have s393 : (v k 108 387) = 0 := Classical.byContradiction (fun hw => l393 k hw s2329 a3 s2336)
    have s2922 : (v k 216 774) ≠ 0 := (fun hw => l2922 k hw s393)
    have s4869 : (v k 216 775) = 0 := Classical.byContradiction (fun hw => l4869 k s2922 hw)
    have s2949 : (v k 216 776) ≠ 0 := (fun hw => l2949 k hw s4869)
    have s2221 : (v k 72 259) ≠ 0 := (fun hw => l2221 k hw a1)
    have s2974 : (v k 216 777) ≠ 3 := (fun hw => l2974 k hw s2949 s2221)
    have s2967 : (v k 216 777) ≠ 1 := (fun hw => l2967 k hw s2949 s2221)
    have s2970 : (v k 216 777) ≠ 2 := (fun hw => l2970 k hw s2949 s2221)
    have s806 : (v k 216 777) = 0 := Classical.byContradiction (fun hw => l806 k hw s2967 s2970 s2974)
    have s4032 : (v k 648 2331) ≠ 0 := (fun hw => l4032 k hw s806)
    have s4819 : (v k 108 389) = 0 := Classical.byContradiction (fun hw => l4819 k s4942 hw)
    have s2985 : (v k 216 778) ≠ 2 := (fun hw => l2985 k hw s2967 s2355)
    have s2978 : (v k 216 778) ≠ 0 := (fun hw => l2978 k hw s4819)
    have s2989 : (v k 216 778) ≠ 3 := (fun hw => l2989 k hw s2967 s2355)
    have s813 : (v k 216 778) = 1 := Classical.byContradiction (fun hw => l813 k s2978 hw s2985 s2989)
    have s4074 : (v k 648 2334) ≠ 1 := (fun hw => l4074 k hw s813)
    have s3602 : (v k 432 1554) ≠ 0 := (fun hw => l3602 k hw s806)
    have s3626 : (v k 432 1555) ≠ 3 := (fun hw => l3626 k hw s3602)
    have s3621 : (v k 432 1555) ≠ 1 := (fun hw => l3621 k hw s3602)
    have s1219 : (v k 432 1555) = 0 := Classical.byContradiction (fun hw => l1219 k hw s3621 s4803 s3626)
    have s4472 : (v k 1296 4665) ≠ 0 := (fun hw => l4472 k hw s1219)
    have s3632 : (v k 432 1556) ≠ 1 := (fun hw => l3632 k hw s813)
    have s3642 : (v k 432 1556) ≠ 3 := (fun hw => l3642 k hw s4803 s2985)
    have s3629 : (v k 432 1556) ≠ 0 := (fun hw => l3629 k hw s1219)
    have s1226 : (v k 432 1556) = 2 := Classical.byContradiction (fun hw => l1226 k s3629 s3632 hw s3642)
    have s4518 : (v k 1296 4668) ≠ 2 := (fun hw => l4518 k hw s1226)
    have s4943 : (v k 648 2333) = 0 := Classical.byContradiction (fun hw => l4943 k h hw s4518 s4472 s4074 s4819)
    have s4059 : (v k 648 2332) ≠ 0 := (fun hw => l4059 k s4943 hw)
    have s4944 : (v k 324 1166) ≠ 1 := (fun hw => l4944 k hw s4059 s4032)
    have s3257 : (v k 324 1167) ≠ 2 := (fun hw => l3257 k hw s4944 s2355)
    have s2205 : (v k 24 86) ≠ 0 := (fun hw => l2205 k a1 hw)
    have s4052 : (v k 648 2332) ≠ 2 := (fun hw => l4052 k hw s4032 a0)
    exact l4941 k h s4942 s4052 s3257 a0 s4944 s2205 a2 a3 a4 a5

private theorem l4946 (k : Nat) : ((v k 324 1166) = 0) → False := by
    intro a0
    have s3235 : (v k 324 1165) ≠ 0 := (fun hw => l3235 k a0 hw)
    have s3236 : (v k 162 583) ≠ 0 := (fun hw => l3236 k a0 hw)
    have s4818 : (v k 324 1164) = 0 := Classical.byContradiction (fun hw => l4818 k hw s3235)
    have s4909 : (v k 162 582) = 0 := Classical.byContradiction (fun hw => l4909 k hw s3236)
    exact l3208 k s4818 s4909

private theorem l4948 (k : Nat) (h : Excluded k) : ((v k 54 194) = 0) → ((v k 108 389) = 0) → False := by
    intro a0 a1
    have s4872 : (v k 54 193) ≠ 2 := (fun hw => l4872 k hw)
    have s4873 : (v k 54 193) ≠ 3 := (fun hw => l4873 k hw)
    have s4813 : (v k 648 2353) ≠ 3 := (fun hw => l4813 k hw)
    have s4815 : (v k 648 2354) ≠ 0 := (fun hw => l4815 k hw)
    have s4776 : (v k 1296 4709) ≠ 3 := (fun hw => l4776 k hw)
    have s4771 : (v k 1296 4710) ≠ 3 := (fun hw => l4771 k h hw)
    have s2363 : (v k 108 390) ≠ 0 := (fun hw => l2363 k hw a1)
    have s2385 : (v k 108 391) ≠ 2 := (fun hw => l2385 k hw s2363)
    have s2388 : (v k 108 391) ≠ 3 := (fun hw => l2388 k hw s2363)
    have s2383 : (v k 108 391) ≠ 1 := (fun hw => l2383 k hw s2363)
    have s421 : (v k 108 391) = 0 := Classical.byContradiction (fun hw => l421 k hw s2383 s2385 s2388)
    have s2391 : (v k 108 392) ≠ 0 := (fun hw => l2391 k hw s421)
    have s191 : (v k 54 194) ≠ 1 := (fun hw => l191 k a0 hw)
    have s2095 : (v k 54 193) ≠ 0 := (fun hw => l2095 k a0 hw)
    have s2109 : (v k 54 195) ≠ 0 := (fun hw => l2109 k hw a0)
    have s2655 : (v k 162 582) ≠ 0 := (fun hw => l2655 k hw a0)
    have s4865 : (v k 54 195) ≠ 3 := (fun hw => l4865 k hw a0)
    have s183 : (v k 54 193) = 1 := Classical.byContradiction (fun hw => l183 k s2095 hw s4872 s4873)
    have s4909 : (v k 162 583) = 0 := Classical.byContradiction (fun hw => l4909 k s2655 hw)
    have s2087 : (v k 54 192) = 0 := Classical.byContradiction (fun hw => l2087 k s183 hw)
    have s2681 : (v k 162 584) ≠ 0 := (fun hw => l2681 k hw s4909)
    have s2069 : (v k 18 64) ≠ 0 := (fun hw => l2069 k s2087 hw)
    have s4906 : (v k 162 585) = 0 := Classical.byContradiction (fun hw => l4906 k s2681 hw s2109)
    have s1921 : (v k 18 65) ≠ 1 := (fun hw => l1921 k hw s2069)
    have s1923 : (v k 18 65) ≠ 2 := (fun hw => l1923 k hw s2069)
    have s1926 : (v k 18 65) ≠ 3 := (fun hw => l1926 k hw s2069)
    have s2709 : (v k 162 586) ≠ 0 := (fun hw => l2709 k hw s4906)
    have s3264 : (v k 324 1170) ≠ 0 := (fun hw => l3264 k hw s4906)
    have s22 : (v k 18 65) = 0 := Classical.byContradiction (fun hw => l22 k hw s1921 s1923 s1926)
    have s2117 : (v k 54 195) ≠ 2 := (fun hw => l2117 k hw s191 s1921)
    have s4875 : (v k 162 587) = 0 := Classical.byContradiction (fun hw => l4875 k s2709 hw)
    have s4903 : (v k 324 1171) = 0 := Classical.byContradiction (fun hw => l4903 k s3264 hw)
    have s1982 : (v k 36 130) ≠ 0 := (fun hw => l1982 k hw s22)
    have s197 : (v k 54 195) = 1 := Classical.byContradiction (fun hw => l197 k s2109 hw s2117 s4865)
    have s3320 : (v k 324 1174) ≠ 0 := (fun hw => l3320 k hw s4875)
    have s3291 : (v k 324 1172) ≠ 0 := (fun hw => l3291 k hw s4903)
    have s1997 : (v k 36 131) ≠ 1 := (fun hw => l1997 k hw s1982)
    have s1999 : (v k 36 131) ≠ 2 := (fun hw => l1999 k hw s1982)
    have s2002 : (v k 36 131) ≠ 3 := (fun hw => l2002 k hw s1982)
    have s2125 : (v k 54 196) ≠ 1 := (fun hw => l2125 k hw s197)
    have s4874 : (v k 324 1175) = 0 := Classical.byContradiction (fun hw => l4874 k s3320 hw)
    have s4896 : (v k 144 521) = 0 := Classical.byContradiction (fun hw => l4896 k h hw s3291 a1)
    have s106 : (v k 36 131) = 0 := Classical.byContradiction (fun hw => l106 k hw s1997 s1999 s2002)
    have s2399 : (v k 108 392) ≠ 2 := (fun hw => l2399 k hw s2383 s2125)
    have s2403 : (v k 108 392) ≠ 3 := (fun hw => l2403 k hw s2383 s2125)
    have s3343 : (v k 324 1176) ≠ 0 := (fun hw => l3343 k hw s4874)
    have s4182 : (v k 648 2350) ≠ 0 := (fun hw => l4182 k hw s4874)
    have s2545 : (v k 144 522) ≠ 0 := (fun hw => l2545 k hw s4896)
    have s2406 : (v k 108 393) ≠ 0 := (fun hw => l2406 k hw s106)
    have s2418 : (v k 108 393) ≠ 3 := (fun hw => l2418 k hw s2399 s1999)
    have s428 : (v k 108 392) = 1 := Classical.byContradiction (fun hw => l428 k s2391 hw s2399 s2403)
    have s3363 : (v k 324 1177) ≠ 1 := (fun hw => l3363 k hw s3343)
    have s4814 : (v k 324 1177) = 0 := Classical.byContradiction (fun hw => l4814 k s3343 hw)
    have s4197 : (v k 648 2351) ≠ 1 := (fun hw => l4197 k hw s4182)
    have s4199 : (v k 648 2351) ≠ 2 := (fun hw => l4199 k hw s4182)
    have s4202 : (v k 648 2351) ≠ 3 := (fun hw => l4202 k hw s4182)
    have s2565 : (v k 144 523) ≠ 1 := (fun hw => l2565 k hw s2545)
    have s2407 : (v k 108 393) ≠ 1 := (fun hw => l2407 k hw s428)
    have s3046 : (v k 216 784) ≠ 1 := (fun hw => l3046 k hw s428)
    have s3371 : (v k 324 1178) ≠ 0 := (fun hw => l3371 k hw s4814)
    have s1569 : (v k 648 2351) = 0 := Classical.byContradiction (fun hw => l1569 k hw s4197 s4199 s4202)
    have s4895 : (v k 144 523) = 0 := Classical.byContradiction (fun hw => l4895 k s2565 hw)
    have s435 : (v k 108 393) = 2 := Classical.byContradiction (fun hw => l435 k s2406 s2407 hw s2418)
    have s3062 : (v k 216 785) ≠ 2 := (fun hw => l3062 k hw s3046)
    have s3065 : (v k 216 785) ≠ 3 := (fun hw => l3065 k hw s3046)
    have s4867 : (v k 324 1179) = 0 := Classical.byContradiction (fun hw => l4867 k s3371 s2406 hw)
    have s4205 : (v k 648 2352) ≠ 0 := (fun hw => l4205 k hw s1569)
    have s3794 : (v k 432 1569) ≠ 0 := (fun hw => l3794 k hw s4895)
    have s3075 : (v k 216 786) ≠ 2 := (fun hw => l3075 k hw s435)
    have s4262 : (v k 648 2358) ≠ 0 := (fun hw => l4262 k hw s4867)
    have s4225 : (v k 648 2353) ≠ 1 := (fun hw => l4225 k hw s4205)
    have s4227 : (v k 648 2353) ≠ 2 := (fun hw => l4227 k hw s4205)
    have s4866 : (v k 648 2359) = 0 := Classical.byContradiction (fun hw => l4866 k s4262 hw)
    have s4241 : (v k 648 2354) ≠ 2 := (fun hw => l4241 k hw s4225 s3363)
    have s4245 : (v k 648 2354) ≠ 3 := (fun hw => l4245 k hw s4225 s3363)
    have s1583 : (v k 648 2353) = 0 := Classical.byContradiction (fun hw => l1583 k hw s4225 s4227 s4813)
    have s4289 : (v k 648 2360) ≠ 0 := (fun hw => l4289 k hw s4866)
    have s1590 : (v k 648 2354) = 1 := Classical.byContradiction (fun hw => l1590 k s4815 hw s4241 s4245)
    have s4640 : (v k 1296 4706) ≠ 0 := (fun hw => l4640 k hw s1583)
    have s4890 : (v k 216 785) ≠ 1 := (fun hw => l4890 k h hw s4289 s3075 s106)
    have s4670 : (v k 1296 4708) ≠ 1 := (fun hw => l4670 k hw s1590)
    have s4657 : (v k 1296 4707) ≠ 1 := (fun hw => l4657 k hw s4640 s3794)
    have s4660 : (v k 1296 4707) ≠ 2 := (fun hw => l4660 k hw s4640 s3794)
    have s4893 : (v k 1296 4707) = 0 := Classical.byContradiction (fun hw => l4893 k s3794 hw s4640)
    have s862 : (v k 216 785) = 0 := Classical.byContradiction (fun hw => l862 k hw s4890 s3062 s3065)
    have s4686 : (v k 1296 4709) ≠ 2 := (fun hw => l4686 k hw s4670)
    have s4680 : (v k 1296 4708) ≠ 3 := (fun hw => l4680 k hw s4660 s4241)
    have s4667 : (v k 1296 4708) ≠ 0 := (fun hw => l4667 k hw s4893)
    have s3057 : (v k 216 784) ≠ 0 := (fun hw => l3057 k s862 hw)
    have s4683 : (v k 1296 4709) ≠ 1 := (fun hw => l4683 k hw s4667)
    have s1863 : (v k 1296 4708) = 2 := Classical.byContradiction (fun hw => l1863 k s4667 s4670 hw s4680)
    have s4908 : (v k 216 783) = 0 := Classical.byContradiction (fun hw => l4908 k hw s3057 s3046 s2391)
    have s1870 : (v k 1296 4709) = 0 := Classical.byContradiction (fun hw => l1870 k hw s4683 s4686 s4776)
    have s4778 : (v k 1296 4710) ≠ 2 := (fun hw => l4778 k s4657 s1863 s4683 hw)
    have s3752 : (v k 432 1566) ≠ 0 := (fun hw => l3752 k hw s4908)
    have s4691 : (v k 1296 4710) ≠ 0 := (fun hw => l4691 k hw s1870)
    have s3771 : (v k 432 1567) ≠ 1 := (fun hw => l3771 k hw s3752)
    have s1877 : (v k 1296 4710) = 1 := Classical.byContradiction (fun hw => l1877 k s4691 hw s4778 s4771)
    have s4902 : (v k 432 1569) = 2 := Classical.byContradiction (fun hw => l4902 k s3046 hw s3771 s2545)
    have s4696 : (v k 432 1570) ≠ 1 := (fun hw => l4696 k s1877 hw)
    exact l4889 k s4890 s4902 s4696 s3046

private theorem l4950 (k : Nat) (h : Excluded k) : ((v k 54 193) ≠ 0) → ((v k 54 194) ≠ 1) → ((v k 108 389) = 0) → False := by
    intro a0 a1 a2
    have s4872 : (v k 54 193) ≠ 2 := (fun hw => l4872 k hw)
    have s4873 : (v k 54 193) ≠ 3 := (fun hw => l4873 k hw)
    have s4813 : (v k 648 2353) ≠ 3 := (fun hw => l4813 k hw)
    have s4815 : (v k 648 2354) ≠ 0 := (fun hw => l4815 k hw)
    have s4776 : (v k 1296 4709) ≠ 3 := (fun hw => l4776 k hw)
    have s4771 : (v k 1296 4710) ≠ 3 := (fun hw => l4771 k h hw)
    have s2363 : (v k 108 390) ≠ 0 := (fun hw => l2363 k hw a2)
    have s2385 : (v k 108 391) ≠ 2 := (fun hw => l2385 k hw s2363)
    have s2388 : (v k 108 391) ≠ 3 := (fun hw => l2388 k hw s2363)
    have s2383 : (v k 108 391) ≠ 1 := (fun hw => l2383 k hw s2363)
    have s421 : (v k 108 391) = 0 := Classical.byContradiction (fun hw => l421 k hw s2383 s2385 s2388)
    have s2391 : (v k 108 392) ≠ 0 := (fun hw => l2391 k hw s421)
    have s4948 : (v k 54 194) ≠ 0 := (fun hw => l4948 k h hw a2)
    have s4877 : (v k 54 195) ≠ 3 := (fun hw => l4877 k hw s4948)
    have s183 : (v k 54 193) = 1 := Classical.byContradiction (fun hw => l183 k a0 hw s4872 s4873)
    have s4911 : (v k 162 579) = 0 := Classical.byContradiction (fun hw => l4911 k a0 hw)
    have s2087 : (v k 54 192) = 0 := Classical.byContradiction (fun hw => l2087 k s183 hw)
    have s2629 : (v k 162 580) ≠ 0 := (fun hw => l2629 k hw s4911)
    have s2069 : (v k 18 64) ≠ 0 := (fun hw => l2069 k s2087 hw)
    have s4910 : (v k 162 581) = 0 := Classical.byContradiction (fun hw => l4910 k s2629 hw)
    have s1921 : (v k 18 65) ≠ 1 := (fun hw => l1921 k hw s2069)
    have s1923 : (v k 18 65) ≠ 2 := (fun hw => l1923 k hw s2069)
    have s1926 : (v k 18 65) ≠ 3 := (fun hw => l1926 k hw s2069)
    have s2653 : (v k 162 582) ≠ 0 := (fun hw => l2653 k hw s4910)
    have s22 : (v k 18 65) = 0 := Classical.byContradiction (fun hw => l22 k hw s1921 s1923 s1926)
    have s2117 : (v k 54 195) ≠ 2 := (fun hw => l2117 k hw a1 s1921)
    have s4909 : (v k 162 583) = 0 := Classical.byContradiction (fun hw => l4909 k s2653 hw)
    have s1982 : (v k 36 130) ≠ 0 := (fun hw => l1982 k hw s22)
    have s2110 : (v k 54 195) ≠ 0 := (fun hw => l2110 k hw s22)
    have s197 : (v k 54 195) = 1 := Classical.byContradiction (fun hw => l197 k s2110 hw s2117 s4877)
    have s2681 : (v k 162 584) ≠ 0 := (fun hw => l2681 k hw s4909)
    have s1997 : (v k 36 131) ≠ 1 := (fun hw => l1997 k hw s1982)
    have s1999 : (v k 36 131) ≠ 2 := (fun hw => l1999 k hw s1982)
    have s2002 : (v k 36 131) ≠ 3 := (fun hw => l2002 k hw s1982)
    have s2125 : (v k 54 196) ≠ 1 := (fun hw => l2125 k hw s197)
    have s4906 : (v k 162 585) = 0 := Classical.byContradiction (fun hw => l4906 k s2681 hw s2110)
    have s106 : (v k 36 131) = 0 := Classical.byContradiction (fun hw => l106 k hw s1997 s1999 s2002)
    have s2399 : (v k 108 392) ≠ 2 := (fun hw => l2399 k hw s2383 s2125)
    have s2403 : (v k 108 392) ≠ 3 := (fun hw => l2403 k hw s2383 s2125)
    have s2709 : (v k 162 586) ≠ 0 := (fun hw => l2709 k hw s4906)
    have s3264 : (v k 324 1170) ≠ 0 := (fun hw => l3264 k hw s4906)
    have s2406 : (v k 108 393) ≠ 0 := (fun hw => l2406 k hw s106)
    have s2418 : (v k 108 393) ≠ 3 := (fun hw => l2418 k hw s2399 s1999)
    have s428 : (v k 108 392) = 1 := Classical.byContradiction (fun hw => l428 k s2391 hw s2399 s2403)
    have s4875 : (v k 162 587) = 0 := Classical.byContradiction (fun hw => l4875 k s2709 hw)
    have s4903 : (v k 324 1171) = 0 := Classical.byContradiction (fun hw => l4903 k s3264 hw)
    have s2407 : (v k 108 393) ≠ 1 := (fun hw => l2407 k hw s428)
    have s3046 : (v k 216 784) ≠ 1 := (fun hw => l3046 k hw s428)
    have s3320 : (v k 324 1174) ≠ 0 := (fun hw => l3320 k hw s4875)
    have s3291 : (v k 324 1172) ≠ 0 := (fun hw => l3291 k hw s4903)
    have s435 : (v k 108 393) = 2 := Classical.byContradiction (fun hw => l435 k s2406 s2407 hw s2418)
    have s3062 : (v k 216 785) ≠ 2 := (fun hw => l3062 k hw s3046)
    have s3065 : (v k 216 785) ≠ 3 := (fun hw => l3065 k hw s3046)
    have s4874 : (v k 324 1175) = 0 := Classical.byContradiction (fun hw => l4874 k s3320 hw)
    have s4896 : (v k 144 521) = 0 := Classical.byContradiction (fun hw => l4896 k h hw s3291 a2)
    have s3075 : (v k 216 786) ≠ 2 := (fun hw => l3075 k hw s435)
    have s3343 : (v k 324 1176) ≠ 0 := (fun hw => l3343 k hw s4874)
    have s4182 : (v k 648 2350) ≠ 0 := (fun hw => l4182 k hw s4874)
    have s2545 : (v k 144 522) ≠ 0 := (fun hw => l2545 k hw s4896)
    have s3363 : (v k 324 1177) ≠ 1 := (fun hw => l3363 k hw s3343)
    have s4814 : (v k 324 1177) = 0 := Classical.byContradiction (fun hw => l4814 k s3343 hw)
    have s4197 : (v k 648 2351) ≠ 1 := (fun hw => l4197 k hw s4182)
    have s4199 : (v k 648 2351) ≠ 2 := (fun hw => l4199 k hw s4182)
    have s4202 : (v k 648 2351) ≠ 3 := (fun hw => l4202 k hw s4182)
    have s2565 : (v k 144 523) ≠ 1 := (fun hw => l2565 k hw s2545)
    have s3371 : (v k 324 1178) ≠ 0 := (fun hw => l3371 k hw s4814)
    have s1569 : (v k 648 2351) = 0 := Classical.byContradiction (fun hw => l1569 k hw s4197 s4199 s4202)
    have s4895 : (v k 144 523) = 0 := Classical.byContradiction (fun hw => l4895 k s2565 hw)
    have s4867 : (v k 324 1179) = 0 := Classical.byContradiction (fun hw => l4867 k s3371 s2406 hw)
    have s4205 : (v k 648 2352) ≠ 0 := (fun hw => l4205 k hw s1569)
    have s3794 : (v k 432 1569) ≠ 0 := (fun hw => l3794 k hw s4895)
    have s4262 : (v k 648 2358) ≠ 0 := (fun hw => l4262 k hw s4867)
    have s4225 : (v k 648 2353) ≠ 1 := (fun hw => l4225 k hw s4205)
    have s4227 : (v k 648 2353) ≠ 2 := (fun hw => l4227 k hw s4205)
    have s4866 : (v k 648 2359) = 0 := Classical.byContradiction (fun hw => l4866 k s4262 hw)
    have s4241 : (v k 648 2354) ≠ 2 := (fun hw => l4241 k hw s4225 s3363)
    have s4245 : (v k 648 2354) ≠ 3 := (fun hw => l4245 k hw s4225 s3363)
    have s1583 : (v k 648 2353) = 0 := Classical.byContradiction (fun hw => l1583 k hw s4225 s4227 s4813)
    have s4289 : (v k 648 2360) ≠ 0 := (fun hw => l4289 k hw s4866)
    have s1590 : (v k 648 2354) = 1 := Classical.byContradiction (fun hw => l1590 k s4815 hw s4241 s4245)
    have s4640 : (v k 1296 4706) ≠ 0 := (fun hw => l4640 k hw s1583)
    have s4890 : (v k 216 785) ≠ 1 := (fun hw => l4890 k h hw s4289 s3075 s106)
    have s4670 : (v k 1296 4708) ≠ 1 := (fun hw => l4670 k hw s1590)
    have s4657 : (v k 1296 4707) ≠ 1 := (fun hw => l4657 k hw s4640 s3794)
    have s4660 : (v k 1296 4707) ≠ 2 := (fun hw => l4660 k hw s4640 s3794)
    have s4893 : (v k 1296 4707) = 0 := Classical.byContradiction (fun hw => l4893 k s3794 hw s4640)
    have s862 : (v k 216 785) = 0 := Classical.byContradiction (fun hw => l862 k hw s4890 s3062 s3065)
    have s4686 : (v k 1296 4709) ≠ 2 := (fun hw => l4686 k hw s4670)
    have s4680 : (v k 1296 4708) ≠ 3 := (fun hw => l4680 k hw s4660 s4241)
    have s4667 : (v k 1296 4708) ≠ 0 := (fun hw => l4667 k hw s4893)
    have s3057 : (v k 216 784) ≠ 0 := (fun hw => l3057 k s862 hw)
    have s4683 : (v k 1296 4709) ≠ 1 := (fun hw => l4683 k hw s4667)
    have s1863 : (v k 1296 4708) = 2 := Classical.byContradiction (fun hw => l1863 k s4667 s4670 hw s4680)
    have s4908 : (v k 216 783) = 0 := Classical.byContradiction (fun hw => l4908 k hw s3057 s3046 s2391)
    have s1870 : (v k 1296 4709) = 0 := Classical.byContradiction (fun hw => l1870 k hw s4683 s4686 s4776)
    have s4778 : (v k 1296 4710) ≠ 2 := (fun hw => l4778 k s4657 s1863 s4683 hw)
    have s3752 : (v k 432 1566) ≠ 0 := (fun hw => l3752 k hw s4908)
    have s4691 : (v k 1296 4710) ≠ 0 := (fun hw => l4691 k hw s1870)
    have s3771 : (v k 432 1567) ≠ 1 := (fun hw => l3771 k hw s3752)
    have s1877 : (v k 1296 4710) = 1 := Classical.byContradiction (fun hw => l1877 k s4691 hw s4778 s4771)
    have s4902 : (v k 432 1569) = 2 := Classical.byContradiction (fun hw => l4902 k s3046 hw s3771 s2545)
    have s4696 : (v k 432 1570) ≠ 1 := (fun hw => l4696 k s1877 hw)
    exact l4889 k s4890 s4902 s4696 s3046

private theorem l4953 (k : Nat) : ((v k 12 43) ≠ 0) → ((v k 36 128) ≠ 0) → ((v k 36 129) ≠ 0) → False := by
    intro a0 a1 a2
    have s4885 : (v k 36 129) ≠ 3 := (fun hw => l4885 k hw)
    have s1971 : (v k 36 129) ≠ 1 := (fun hw => l1971 k hw a1 a0)
    have s1974 : (v k 36 129) ≠ 2 := (fun hw => l1974 k hw a1 a0)
    exact l92 k a2 s1971 s1974 s4885

private theorem l4954 (k : Nat) : ((v k 72 255) ≠ 0) → ((v k 72 256) ≠ 1) → ((v k 36 128) ≠ 0) → ((v k 72 256) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s2186 : (v k 72 256) ≠ 2 := (fun hw => l2186 k hw a0 a2)
    have s2190 : (v k 72 256) ≠ 3 := (fun hw => l2190 k hw a0 a2)
    exact l246 k a3 a1 s2186 s2190

private theorem l4955 (k : Nat) : ((v k 108 382) ≠ 0) → ((v k 108 383) ≠ 0) → False := by
    intro a0 a1
    have s2275 : (v k 108 383) ≠ 1 := (fun hw => l2275 k hw a0)
    have s2277 : (v k 108 383) ≠ 2 := (fun hw => l2277 k hw a0)
    have s2280 : (v k 108 383) ≠ 3 := (fun hw => l2280 k hw a0)
    exact l365 k a1 s2275 s2277 s2280

private theorem l4956 (k : Nat) (h : Excluded k) : ((v k 72 257) ≠ 0) → ((v k 108 384) = 0) → False := by
    intro a0 a1
    have s4873 : (v k 54 193) ≠ 3 := (fun hw => l4873 k hw)
    have s4872 : (v k 54 193) ≠ 2 := (fun hw => l4872 k hw)
    have s4946 : (v k 324 1166) ≠ 0 := (fun hw => l4946 k hw)
    have s2285 : (v k 36 128) ≠ 0 := (fun hw => l2285 k a1 hw)
    have s2284 : (v k 54 192) ≠ 0 := (fun hw => l2284 k a1 hw)
    have s2087 : (v k 54 193) ≠ 1 := (fun hw => l2087 k hw s2284)
    have s183 : (v k 54 193) = 0 := Classical.byContradiction (fun hw => l183 k hw s2087 s4872 s4873)
    have s2095 : (v k 54 194) ≠ 0 := (fun hw => l2095 k hw s183)
    have s2312 : (v k 108 386) ≠ 0 := (fun hw => l2312 k hw s183)
    have s373 : (v k 108 384) ≠ 1 := (fun hw => l373 k a1 hw)
    have s2306 : (v k 108 385) ≠ 2 := (fun hw => l2306 k hw s373)
    have s2301 : (v k 108 385) ≠ 0 := (fun hw => l2301 k hw a1)
    have s2309 : (v k 108 385) ≠ 3 := (fun hw => l2309 k hw s373)
    have s379 : (v k 108 385) = 1 := Classical.byContradiction (fun hw => l379 k s2301 hw s2306 s2309)
    have s2313 : (v k 108 386) ≠ 1 := (fun hw => l2313 k hw s379)
    have s2324 : (v k 108 386) ≠ 3 := (fun hw => l2324 k hw s2306 s4872)
    have s386 : (v k 108 386) = 2 := Classical.byContradiction (fun hw => l386 k s2312 s2313 hw s2324)
    have s2330 : (v k 108 387) ≠ 2 := (fun hw => l2330 k hw s386)
    have s4942 : (v k 108 388) ≠ 0 := (fun hw => l4942 k h hw s2330 s2312)
    have s4904 : (v k 36 129) ≠ 0 := (fun hw => l4904 k hw s2095 s4942)
    have s4953 : (v k 12 43) = 0 := Classical.byContradiction (fun hw => l4953 k hw s2285 s4904)
    have s1940 : (v k 24 86) ≠ 0 := (fun hw => l1940 k hw s4953)
    have s2209 : (v k 72 258) ≠ 1 := (fun hw => l2209 k hw a0 s4904 s1940)
    have s4945 : (v k 72 258) ≠ 0 := (fun hw => l4945 k h s4946 hw s2095 s2330 s2312 a0)
    have s2213 : (v k 72 258) ≠ 2 := (fun hw => l2213 k hw a0 s4904 s1940)
    have s2218 : (v k 72 258) ≠ 3 := (fun hw => l2218 k hw a0 s4904 s1940)
    exact l260 k s4945 s2209 s2213 s2218

private theorem l4957 (k : Nat) : ((v k 54 190) ≠ 0) → ((v k 54 191) ≠ 0) → False := by
    intro a0 a1
    have s2061 : (v k 54 191) ≠ 2 := (fun hw => l2061 k hw a0)
    exact l4917 k a0 s2061 a1

private theorem l4958 (k : Nat) (h : Excluded k) : ((v k 72 255) ≠ 0) → ((v k 108 384) = 0) → False := by
    intro a0 a1
    have s4956 : (v k 72 257) = 0 := Classical.byContradiction (fun hw => l4956 k h hw a1)
    have s2193 : (v k 72 256) ≠ 0 := (fun hw => l2193 k s4956 hw)
    have s2285 : (v k 36 128) ≠ 0 := (fun hw => l2285 k a1 hw)
    have s2183 : (v k 72 256) ≠ 1 := (fun hw => l2183 k hw a0 s2285)
    exact l4954 k a0 s2183 s2285 s2193

private theorem l4959 (k : Nat) (h : Excluded k) : ((v k 108 384) = 0) → False := by
    intro a0
    have s2283 : (v k 108 383) ≠ 0 := (fun hw => l2283 k a0 hw)
    have s4955 : (v k 108 382) = 0 := Classical.byContradiction (fun hw => l4955 k hw s2283)
    have s2260 : (v k 54 191) ≠ 0 := (fun hw => l2260 k s4955 hw)
    have s4957 : (v k 54 190) = 0 := Classical.byContradiction (fun hw => l4957 k hw s2260)
    have s2246 : (v k 108 380) ≠ 0 := (fun hw => l2246 k hw s4957)
    have s4958 : (v k 72 255) = 0 := Classical.byContradiction (fun hw => l4958 k h hw a0)
    have s2166 : (v k 24 85) ≠ 0 := (fun hw => l2166 k s4958 hw)
    have s2814 : (v k 216 765) ≠ 0 := (fun hw => l2814 k hw s4958)
    have s4921 : (v k 24 84) = 0 := Classical.byContradiction (fun hw => l4921 k hw s2166)
    have s4924 : (v k 216 760) = 2 := Classical.byContradiction (fun hw => l4924 k h s2814 hw s4955 s2246)
    have s2139 : (v k 72 252) ≠ 0 := (fun hw => l2139 k hw s4921)
    have s2754 : (v k 216 759) = 0 := Classical.byContradiction (fun hw => l2754 k s4924 hw s2246)
    have s4926 : (v k 72 253) = 0 := Classical.byContradiction (fun hw => l4926 k s2139 hw)
    exact l2734 k s2754 s4926

private theorem l4960 (k : Nat) (h : Excluded k) : ((v k 108 385) = 1) → False := by
    intro a0
    have s4959 : (v k 108 384) ≠ 0 := (fun hw => l4959 k h hw)
    exact l2303 k a0 s4959

private theorem l4961 (k : Nat) (h : Excluded k) : ((v k 108 385) = 2) → False := by
    intro a0
    have s4959 : (v k 108 384) ≠ 0 := (fun hw => l4959 k h hw)
    exact l2305 k a0 s4959

private theorem l4962 (k : Nat) (h : Excluded k) : ((v k 108 385) = 3) → False := by
    intro a0
    have s4959 : (v k 108 384) ≠ 0 := (fun hw => l4959 k h hw)
    exact l2308 k a0 s4959

private theorem l4965 (k : Nat) (h : Excluded k) : ((v k 108 385) ≠ 0) → False := by
    intro a0
    have s4962 : (v k 108 385) ≠ 3 := (fun hw => l4962 k h hw)
    have s4960 : (v k 108 385) ≠ 1 := (fun hw => l4960 k h hw)
    have s4961 : (v k 108 385) ≠ 2 := (fun hw => l4961 k h hw)
    exact l379 k a0 s4960 s4961 s4962

private theorem l4966 (k : Nat) (h : Excluded k) : ((v k 108 386) = 0) → False := by
    intro a0
    have s4965 : (v k 108 385) = 0 := Classical.byContradiction (fun hw => l4965 k h hw)
    exact l2311 k a0 s4965

private theorem l4967 (k : Nat) (h : Excluded k) : ((v k 216 770) = 0) → False := by
    intro a0
    have s4965 : (v k 108 385) = 0 := Classical.byContradiction (fun hw => l4965 k h hw)
    exact l2880 k a0 s4965

private theorem l4968 (k : Nat) (h : Excluded k) : ((v k 324 1155) = 0) → False := by
    intro a0
    have s4965 : (v k 108 385) = 0 := Classical.byContradiction (fun hw => l4965 k h hw)
    exact l3166 k a0 s4965

private theorem l4970 (k : Nat) (h : Excluded k) : ((v k 648 2310) = 0) → ((v k 432 1540) ≠ 0) → ((v k 216 769) ≠ 1) → False := by
    intro a0 a1 a2
    have s4960 : (v k 108 385) ≠ 1 := (fun hw => l4960 k h hw)
    have s4967 : (v k 216 770) ≠ 0 := (fun hw => l4967 k h hw)
    have s2887 : (v k 216 770) ≠ 2 := (fun hw => l2887 k hw a2 s4960)
    have s2891 : (v k 216 770) ≠ 3 := (fun hw => l2891 k hw a2 s4960)
    have s757 : (v k 216 770) = 1 := Classical.byContradiction (fun hw => l757 k s4967 hw s2887 s2891)
    have s3500 : (v k 432 1540) ≠ 1 := (fun hw => l3500 k hw s757)
    have s4929 : (v k 432 1539) = 0 := Classical.byContradiction (fun hw => l4929 k hw a1 s3500 s4967)
    have s4374 : (v k 1296 4617) ≠ 0 := (fun hw => l4374 k hw s4929)
    have s3929 : (v k 648 2309) ≠ 0 := (fun hw => l3929 k a0 hw)
    have s4412 : (v k 1296 4620) ≠ 0 := (fun hw => l4412 k hw a0)
    have s4391 : (v k 1296 4618) ≠ 1 := (fun hw => l4391 k hw s4374 s3929)
    exact l4930 k h a1 s4412 s3500 s2887 s4391 s3929 s4967

private theorem l4971 (k : Nat) (h : Excluded k) : ((v k 648 2309) ≠ 0) → ((v k 648 2310) ≠ 0) → ((v k 648 2310) ≠ 1) → False := by
    intro a0 a1 a2
    have s4967 : (v k 216 770) ≠ 0 := (fun hw => l4967 k h hw)
    have s4968 : (v k 324 1155) ≠ 0 := (fun hw => l4968 k h hw)
    have s3939 : (v k 648 2310) ≠ 2 := (fun hw => l3939 k hw a0 s4968 s4967)
    have s3944 : (v k 648 2310) ≠ 3 := (fun hw => l3944 k hw a0 s4968 s4967)
    exact l1408 k a1 a2 s3939 s3944

private theorem l4976 (k : Nat) : ((v k 324 1154) ≠ 0) → ((v k 648 2307) ≠ 0) → ((v k 648 2308) ≠ 0) → False := by
    intro a0 a1 a2
    have s3909 : (v k 648 2308) ≠ 1 := (fun hw => l3909 k hw a1 a0)
    have s3912 : (v k 648 2308) ≠ 2 := (fun hw => l3912 k hw a1 a0)
    have s3916 : (v k 648 2308) ≠ 3 := (fun hw => l3916 k hw a1 a0)
    exact l1394 k a2 s3909 s3912 s3916

private theorem l4977 (k : Nat) : ((v k 162 577) = 3) → False := by
    intro a0
    have s2598 : (v k 162 576) = 0 := Classical.byContradiction (fun hw => l2598 k a0 hw)
    have s2600 : (v k 162 576) = 2 := Classical.byContradiction (fun hw => l2600 k a0 hw)
    exact l577 k s2598 s2600

private theorem l4978 (k : Nat) : ((v k 324 1154) = 0) → False := by
    intro a0
    have s4977 : (v k 162 577) ≠ 3 := (fun hw => l4977 k hw)
    have s4842 : (v k 162 577) ≠ 2 := (fun hw => l4842 k hw)
    have s4841 : (v k 324 1153) ≠ 2 := (fun hw => l4841 k hw)
    have s3151 : (v k 324 1153) ≠ 0 := (fun hw => l3151 k a0 hw)
    have s3152 : (v k 162 577) ≠ 0 := (fun hw => l3152 k a0 hw)
    have s582 : (v k 162 577) = 1 := Classical.byContradiction (fun hw => l582 k s3152 hw s4842 s4977)
    have s2593 : (v k 162 576) = 0 := Classical.byContradiction (fun hw => l2593 k s582 hw)
    have s3124 : (v k 324 1152) ≠ 0 := (fun hw => l3124 k hw s2593)
    have s3143 : (v k 324 1153) ≠ 1 := (fun hw => l3143 k hw s3124)
    have s3148 : (v k 324 1153) ≠ 3 := (fun hw => l3148 k hw s3124)
    exact l918 k s3151 s3143 s4841 s3148

private theorem l4979 (k : Nat) : ((v k 216 768) ≠ 0) → ((v k 216 769) ≠ 0) → False := by
    intro a0 a1
    have s2871 : (v k 216 769) ≠ 1 := (fun hw => l2871 k hw a0)
    have s2873 : (v k 216 769) ≠ 2 := (fun hw => l2873 k hw a0)
    have s2876 : (v k 216 769) ≠ 3 := (fun hw => l2876 k hw a0)
    exact l750 k a1 s2871 s2873 s2876

private theorem l4980 (k : Nat) (h : Excluded k) : ((v k 108 380) ≠ 0) → ((v k 216 765) ≠ 0) → ((v k 108 383) ≠ 0) → False := by
    intro a0 a1 a2
    have s4955 : (v k 108 382) = 0 := Classical.byContradiction (fun hw => l4955 k hw a2)
    have s2800 : (v k 216 764) ≠ 0 := (fun hw => l2800 k hw s4955)
    have s4924 : (v k 216 760) = 2 := Classical.byContradiction (fun hw => l4924 k h a1 hw s4955 a0)
    have s689 : (v k 216 760) ≠ 0 := (fun hw => l689 k hw s4924)
    have s2754 : (v k 216 759) = 0 := Classical.byContradiction (fun hw => l2754 k s4924 hw a0)
    have s2764 : (v k 216 761) ≠ 2 := (fun hw => l2764 k hw s4924)
    have s2763 : (v k 216 761) ≠ 1 := (fun hw => l2763 k hw s689)
    have s2768 : (v k 216 761) ≠ 3 := (fun hw => l2768 k hw s689)
    have s2734 : (v k 72 253) ≠ 0 := (fun hw => l2734 k s2754 hw)
    have s694 : (v k 216 761) = 0 := Classical.byContradiction (fun hw => l694 k hw s2763 s2764 s2768)
    have s4926 : (v k 72 252) = 0 := Classical.byContradiction (fun hw => l4926 k hw s2734)
    have s2771 : (v k 216 762) ≠ 0 := (fun hw => l2771 k hw s694)
    have s2139 : (v k 24 84) ≠ 0 := (fun hw => l2139 k s4926 hw)
    have s2791 : (v k 216 763) ≠ 1 := (fun hw => l2791 k hw s2771)
    have s4921 : (v k 24 85) = 0 := Classical.byContradiction (fun hw => l4921 k s2139 hw)
    have s4850 : (v k 216 765) = 2 := Classical.byContradiction (fun hw => l4850 k s2791 a2 a1 hw s2800)
    have s2166 : (v k 72 255) ≠ 0 := (fun hw => l2166 k hw s4921)
    exact l2820 k s4850 s2800 s2166

private theorem l4981 (k : Nat) (h : Excluded k) : ((v k 216 766) = 0) → False := by
    intro a0
    have s2828 : (v k 108 383) ≠ 0 := (fun hw => l2828 k a0 hw)
    have s4955 : (v k 108 382) = 0 := Classical.byContradiction (fun hw => l4955 k hw s2828)
    have s2260 : (v k 54 191) ≠ 0 := (fun hw => l2260 k s4955 hw)
    have s4957 : (v k 54 190) = 0 := Classical.byContradiction (fun hw => l4957 k hw s2260)
    have s2246 : (v k 108 380) ≠ 0 := (fun hw => l2246 k hw s4957)
    have s2827 : (v k 216 765) ≠ 0 := (fun hw => l2827 k a0 hw)
    exact l4980 k h s2246 s2827 s2828

private theorem l4984 (k : Nat) (h : Excluded k) : ((v k 216 767) ≠ 0) → False := by
    intro a0
    have s4981 : (v k 216 766) ≠ 0 := (fun hw => l4981 k h hw)
    exact l4849 k s4981 a0

private theorem l4985 (k : Nat) (h : Excluded k) : ((v k 216 768) = 0) → False := by
    intro a0
    have s4984 : (v k 216 767) = 0 := Classical.byContradiction (fun hw => l4984 k h hw)
    exact l2851 k a0 s4984

private theorem l4986 (k : Nat) (h : Excluded k) : ((v k 216 769) = 1) → False := by
    intro a0
    have s4985 : (v k 216 768) ≠ 0 := (fun hw => l4985 k h hw)
    exact l2871 k a0 s4985

private theorem l4989 (k : Nat) (h : Excluded k) : ((v k 216 769) ≠ 0) → False := by
    intro a0
    have s4985 : (v k 216 768) ≠ 0 := (fun hw => l4985 k h hw)
    exact l4979 k s4985 a0

private theorem l4990 (k : Nat) (h : Excluded k) : ((v k 216 770) = 2) → False := by
    intro a0
    have s4986 : (v k 216 769) ≠ 1 := (fun hw => l4986 k h hw)
    have s4960 : (v k 108 385) ≠ 1 := (fun hw => l4960 k h hw)
    exact l2887 k a0 s4986 s4960

private theorem l4991 (k : Nat) (h : Excluded k) : ((v k 216 770) = 3) → False := by
    intro a0
    have s4986 : (v k 216 769) ≠ 1 := (fun hw => l4986 k h hw)
    have s4960 : (v k 108 385) ≠ 1 := (fun hw => l4960 k h hw)
    exact l2891 k a0 s4986 s4960

private theorem l4992 (k : Nat) (h : Excluded k) : ((v k 648 2307) = 0) → False := by
    intro a0
    have s4989 : (v k 216 769) = 0 := Classical.byContradiction (fun hw => l4989 k h hw)
    exact l3892 k a0 s4989

private theorem l4993 (k : Nat) (h : Excluded k) : ((v k 216 770) ≠ 1) → False := by
    intro a0
    have s4990 : (v k 216 770) ≠ 2 := (fun hw => l4990 k h hw)
    have s4967 : (v k 216 770) ≠ 0 := (fun hw => l4967 k h hw)
    have s4991 : (v k 216 770) ≠ 3 := (fun hw => l4991 k h hw)
    exact l757 k s4967 a0 s4990 s4991

private theorem l4994 (k : Nat) (h : Excluded k) : ((v k 648 2308) ≠ 0) → False := by
    intro a0
    have s4992 : (v k 648 2307) ≠ 0 := (fun hw => l4992 k h hw)
    have s4978 : (v k 324 1154) ≠ 0 := (fun hw => l4978 k hw)
    exact l4976 k s4978 s4992 a0

private theorem l5000 (k : Nat) (h : Excluded k) : ((v k 648 2310) = 1) → False := by
    intro a0
    have s4993 : (v k 216 770) = 1 := Classical.byContradiction (fun hw => l4993 k h hw)
    exact l3934 k a0 s4993

private theorem l5001 (k : Nat) (h : Excluded k) : ((v k 648 2309) = 0) → False := by
    intro a0
    have s4994 : (v k 648 2308) = 0 := Classical.byContradiction (fun hw => l4994 k h hw)
    exact l3919 k a0 s4994

private theorem l5008 (k : Nat) (h : Excluded k) : ((v k 648 2310) ≠ 0) → False := by
    intro a0
    have s5001 : (v k 648 2309) ≠ 0 := (fun hw => l5001 k h hw)
    have s5000 : (v k 648 2310) ≠ 1 := (fun hw => l5000 k h hw)
    exact l4971 k h s5001 a0 s5000

private theorem l5011 (k : Nat) (h : Excluded k) : ((v k 432 1540) ≠ 0) → False := by
    intro a0
    have s5008 : (v k 648 2310) = 0 := Classical.byContradiction (fun hw => l5008 k h hw)
    have s4986 : (v k 216 769) ≠ 1 := (fun hw => l4986 k h hw)
    exact l4970 k h s5008 a0 s4986

private theorem l5016 (k : Nat) (h : Excluded k) : ((v k 432 1541) = 0) → False := by
    intro a0
    have s5011 : (v k 432 1540) = 0 := Classical.byContradiction (fun hw => l5011 k h hw)
    exact l3511 k a0 s5011

private theorem l5024 (k : Nat) (h : Excluded k) : ((v k 72 257) = 0) → False := by
    intro a0
    have s4933 : (v k 648 2315) ≠ 3 := (fun hw => l4933 k hw)
    have s4934 : (v k 648 2315) ≠ 2 := (fun hw => l4934 k hw)
    have s5016 : (v k 432 1541) ≠ 0 := (fun hw => l5016 k h hw)
    have s4767 : (v k 1296 4632) ≠ 3 := (fun hw => l4767 k h hw)
    have s4966 : (v k 108 386) ≠ 0 := (fun hw => l4966 k h hw)
    have s4960 : (v k 108 385) ≠ 1 := (fun hw => l4960 k h hw)
    have s2203 : (v k 72 258) ≠ 0 := (fun hw => l2203 k hw a0)
    have s2476 : (v k 144 514) ≠ 0 := (fun hw => l2476 k hw a0)
    have s2894 : (v k 216 771) ≠ 0 := (fun hw => l2894 k hw a0)
    have s4886 : (v k 108 388) ≠ 0 := (fun hw => l4886 k h hw s2203)
    have s2911 : (v k 216 772) ≠ 1 := (fun hw => l2911 k hw s2894 s4966)
    have s2914 : (v k 216 772) ≠ 2 := (fun hw => l2914 k hw s2894 s4966)
    have s2918 : (v k 216 772) ≠ 3 := (fun hw => l2918 k hw s2894 s4966)
    have s4937 : (v k 648 2314) ≠ 0 := (fun hw => l4937 k s2894 hw)
    have s3531 : (v k 432 1542) ≠ 2 := (fun hw => l3531 k hw s5016 s2894 s2476)
    have s4819 : (v k 108 389) = 0 := Classical.byContradiction (fun hw => l4819 k s4886 hw)
    have s771 : (v k 216 772) = 0 := Classical.byContradiction (fun hw => l771 k hw s2911 s2914 s2918)
    have s3991 : (v k 648 2315) ≠ 1 := (fun hw => l3991 k hw s4937)
    have s3550 : (v k 432 1544) ≠ 0 := (fun hw => l3550 k hw s771)
    have s4001 : (v k 648 2316) ≠ 0 := (fun hw => l4001 k hw s771)
    have s1443 : (v k 648 2315) = 0 := Classical.byContradiction (fun hw => l1443 k hw s3991 s4934 s4933)
    have s4823 : (v k 648 2316) ≠ 3 := (fun hw => l4823 k hw s3991 s4934 s2914 s2911)
    have s4928 : (v k 432 1544) = 2 := Classical.byContradiction (fun hw => l4928 k s5016 hw s3531 s3550 s2914 s2894 s2476)
    have s4430 : (v k 1296 4630) ≠ 0 := (fun hw => l4430 k hw s1443)
    have s4462 : (v k 1296 4632) ≠ 2 := (fun hw => l4462 k hw s4928)
    have s4932 : (v k 1296 4631) = 0 := Classical.byContradiction (fun hw => l4932 k s4430 hw)
    have s4453 : (v k 1296 4632) ≠ 0 := (fun hw => l4453 k hw s4932)
    have s1730 : (v k 1296 4632) = 1 := Classical.byContradiction (fun hw => l1730 k s4453 hw s4462 s4767)
    have s4457 : (v k 648 2316) ≠ 1 := (fun hw => l4457 k s1730 hw)
    have s1450 : (v k 648 2316) = 2 := Classical.byContradiction (fun hw => l1450 k s4001 s4457 hw s4823)
    have s4010 : (v k 324 1158) = 1 := Classical.byContradiction (fun hw => l4010 k s1450 s3991 hw s2911)
    have s3194 : (v k 108 386) ≠ 1 := (fun hw => l3194 k s4010 hw)
    have s4938 : (v k 54 193) = 1 := Classical.byContradiction (fun hw => l4938 k s4960 hw s3194 s4966)
    have s184 : (v k 54 193) ≠ 0 := (fun hw => l184 k hw s4938)
    have s2097 : (v k 54 194) ≠ 1 := (fun hw => l2097 k hw s4938)
    exact l4950 k h s184 s2097 s4819

private theorem l5025 (k : Nat) (h : Excluded k) : ((v k 72 256) = 1) → False := by
    intro a0
    have s5024 : (v k 72 257) ≠ 0 := (fun hw => l5024 k h hw)
    exact l4940 k a0 s5024

private theorem l5028 (k : Nat) (h : Excluded k) : ((v k 72 257) = 2) → False := by
    intro a0
    have s5025 : (v k 72 256) ≠ 1 := (fun hw => l5025 k h hw)
    exact l2198 k a0 s5025

private theorem l5029 (k : Nat) (h : Excluded k) : ((v k 72 257) = 3) → False := by
    intro a0
    have s5025 : (v k 72 256) ≠ 1 := (fun hw => l5025 k h hw)
    exact l2201 k a0 s5025

private theorem l5031 (k : Nat) (h : Excluded k) : ((v k 72 257) ≠ 1) → False := by
    intro a0
    have s5028 : (v k 72 257) ≠ 2 := (fun hw => l5028 k h hw)
    have s5024 : (v k 72 257) ≠ 0 := (fun hw => l5024 k h hw)
    have s5029 : (v k 72 257) ≠ 3 := (fun hw => l5029 k h hw)
    exact l253 k s5024 a0 s5028 s5029

private theorem l5035 (k : Nat) (h : Excluded k) : ((v k 72 256) ≠ 0) → False := by
    intro a0
    have s5031 : (v k 72 257) = 1 := Classical.byContradiction (fun hw => l5031 k h hw)
    exact l2195 k s5031 a0

private theorem l5036 (k : Nat) (h : Excluded k) : ((v k 72 258) = 1) → False := by
    intro a0
    have s5031 : (v k 72 257) = 1 := Classical.byContradiction (fun hw => l5031 k h hw)
    exact l2206 k a0 s5031

private theorem l5042 (k : Nat) (h : Excluded k) : ((v k 36 128) = 0) → False := by
    intro a0
    have s5035 : (v k 72 256) = 0 := Classical.byContradiction (fun hw => l5035 k h hw)
    exact l2180 k s5035 a0

private theorem l5049 (k : Nat) (h : Excluded k) : ((v k 36 129) ≠ 0) → ((v k 24 86) ≠ 0) → ((v k 54 194) ≠ 0) → False := by
    intro a0 a1 a2
    have s4966 : (v k 108 386) ≠ 0 := (fun hw => l4966 k h hw)
    have s5024 : (v k 72 257) ≠ 0 := (fun hw => l5024 k h hw)
    have s4946 : (v k 324 1166) ≠ 0 := (fun hw => l4946 k hw)
    have s5036 : (v k 72 258) ≠ 1 := (fun hw => l5036 k h hw)
    have s2332 : (v k 108 387) ≠ 2 := (fun hw => l2332 k hw s4966 a0)
    have s2213 : (v k 72 258) ≠ 2 := (fun hw => l2213 k hw s5024 a0 a1)
    have s2218 : (v k 72 258) ≠ 3 := (fun hw => l2218 k hw s5024 a0 a1)
    have s4945 : (v k 72 258) ≠ 0 := (fun hw => l4945 k h s4946 hw a2 s2332 s4966 s5024)
    exact l260 k s4945 s5036 s2213 s2218

private theorem l5050 (k : Nat) (h : Excluded k) : ((v k 36 129) = 0) → ((v k 54 194) ≠ 0) → False := by
    intro a0 a1
    have s2204 : (v k 72 258) ≠ 0 := (fun hw => l2204 k hw a0)
    have s4904 : (v k 108 388) = 0 := Classical.byContradiction (fun hw => l4904 k a0 a1 hw)
    exact l4886 k h s4904 s2204

private theorem l5051 (k : Nat) (h : Excluded k) : ((v k 54 194) ≠ 0) → False := by
    intro a0
    have s5042 : (v k 36 128) ≠ 0 := (fun hw => l5042 k h hw)
    have s5050 : (v k 36 129) ≠ 0 := (fun hw => l5050 k h hw a0)
    have s4953 : (v k 12 43) = 0 := Classical.byContradiction (fun hw => l4953 k hw s5042 s5050)
    have s5049 : (v k 24 86) = 0 := Classical.byContradiction (fun hw => l5049 k h s5050 hw a0)
    exact l1940 k s5049 s4953

private theorem l5058 (k : Nat) (h : Excluded k) : ((v k 108 388) = 0) → False := by
    intro a0
    have s5051 : (v k 54 194) = 0 := Classical.byContradiction (fun hw => l5051 k h hw)
    exact l2340 k a0 s5051

private theorem l5061 (k : Nat) (h : Excluded k) : ((v k 108 389) = 0) → False := by
    intro a0
    have s5051 : (v k 54 194) = 0 := Classical.byContradiction (fun hw => l5051 k h hw)
    exact l4948 k h s5051 a0

private theorem l5068 (k : Nat) (h : Excluded k) : False := by
    have s5058 : (v k 108 388) ≠ 0 := (fun hw => l5058 k h hw)
    have s5061 : (v k 108 389) ≠ 0 := (fun hw => l5061 k h hw)
    exact l4819 k s5058 s5061

end W05

/-- A certified window for indices in [4506,4590), modulo translation by 1296. -/

theorem window05 (k n : Nat) (lo : 1296*k+4506 ≤ n) (hi : n < 1296*k+4590) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W05.l5068 k
  exact ⟨avoid 4590 (by omega) (by omega),
    avoid 4620 (by omega) (by omega),
    avoid 4632 (by omega) (by omega),
    avoid 4668 (by omega) (by omega),
    avoid 4674 (by omega) (by omega),
    avoid 4692 (by omega) (by omega),
    avoid 4710 (by omega) (by omega),
    avoid 4722 (by omega) (by omega)⟩

end IMark

end NHLocal
