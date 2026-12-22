import Conjectures.NHLocalIMarkRules

/-!
# Sharp gap for Grundy value three in i-Mark: IMarkWindow03

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of IMarkWindow03.lean to Lean 4.35.
-/

namespace NHLocal

namespace IMark
namespace W03

set_option maxHeartbeats 2500000

private abbrev v (k s j : Nat) := value (s*k+j)

private abbrev Excluded (k : Nat) := v k 1296 4362 ≠ 3 ∧ v k 1296 4524 ≠ 3 ∧ v k 1296 4542 ≠ 3

private theorem l19 (k : Nat) : ((v k 12 39) = 1) → ((v k 12 39) = 2) → False := distinct12 (v k 12 39)

private theorem l29 (k : Nat) : ((v k 12 41) ≠ 0) → ((v k 12 41) ≠ 1) → ((v k 12 41) ≠ 2) → ((v k 12 41) ≠ 3) → False := allVals (v k 12 41)

private theorem l43 (k : Nat) : ((v k 18 59) ≠ 0) → ((v k 18 59) ≠ 1) → ((v k 18 59) ≠ 2) → ((v k 18 59) ≠ 3) → False := allVals (v k 18 59)

private theorem l92 (k : Nat) : ((v k 24 83) ≠ 0) → ((v k 24 83) ≠ 1) → ((v k 24 83) ≠ 2) → ((v k 24 83) ≠ 3) → False := allVals (v k 24 83)

private theorem l128 (k : Nat) : ((v k 36 116) = 0) → ((v k 36 116) = 1) → False := distinct01 (v k 36 116)

private theorem l129 (k : Nat) : ((v k 36 116) = 0) → ((v k 36 116) = 2) → False := distinct02 (v k 36 116)

private theorem l134 (k : Nat) : ((v k 36 117) ≠ 0) → ((v k 36 117) ≠ 1) → ((v k 36 117) ≠ 2) → ((v k 36 117) ≠ 3) → False := allVals (v k 36 117)

private theorem l142 (k : Nat) : ((v k 36 118) = 0) → ((v k 36 118) = 1) → False := distinct01 (v k 36 118)

private theorem l143 (k : Nat) : ((v k 36 118) = 0) → ((v k 36 118) = 2) → False := distinct02 (v k 36 118)

private theorem l148 (k : Nat) : ((v k 36 119) ≠ 0) → ((v k 36 119) ≠ 1) → ((v k 36 119) ≠ 2) → ((v k 36 119) ≠ 3) → False := allVals (v k 36 119)

private theorem l156 (k : Nat) : ((v k 36 120) = 0) → ((v k 36 120) = 1) → False := distinct01 (v k 36 120)

private theorem l157 (k : Nat) : ((v k 36 120) = 0) → ((v k 36 120) = 2) → False := distinct02 (v k 36 120)

private theorem l162 (k : Nat) : ((v k 36 121) ≠ 0) → ((v k 36 121) ≠ 1) → ((v k 36 121) ≠ 2) → ((v k 36 121) ≠ 3) → False := allVals (v k 36 121)

private theorem l183 (k : Nat) : ((v k 36 124) ≠ 0) → ((v k 36 124) ≠ 1) → ((v k 36 124) ≠ 2) → ((v k 36 124) ≠ 3) → False := allVals (v k 36 124)

private theorem l184 (k : Nat) : ((v k 36 124) = 0) → ((v k 36 124) = 1) → False := distinct01 (v k 36 124)

private theorem l190 (k : Nat) : ((v k 36 125) ≠ 0) → ((v k 36 125) ≠ 1) → ((v k 36 125) ≠ 2) → ((v k 36 125) ≠ 3) → False := allVals (v k 36 125)

private theorem l191 (k : Nat) : ((v k 36 125) = 0) → ((v k 36 125) = 1) → False := distinct01 (v k 36 125)

private theorem l192 (k : Nat) : ((v k 36 125) = 0) → ((v k 36 125) = 2) → False := distinct02 (v k 36 125)

private theorem l211 (k : Nat) : ((v k 54 181) ≠ 0) → ((v k 54 181) ≠ 1) → ((v k 54 181) ≠ 2) → ((v k 54 181) ≠ 3) → False := allVals (v k 54 181)

private theorem l226 (k : Nat) : ((v k 54 186) = 0) → ((v k 54 186) = 1) → False := distinct01 (v k 54 186)

private theorem l227 (k : Nat) : ((v k 54 186) = 0) → ((v k 54 186) = 2) → False := distinct02 (v k 54 186)

private theorem l232 (k : Nat) : ((v k 54 187) ≠ 0) → ((v k 54 187) ≠ 1) → ((v k 54 187) ≠ 2) → ((v k 54 187) ≠ 3) → False := allVals (v k 54 187)

private theorem l246 (k : Nat) : ((v k 54 189) ≠ 0) → ((v k 54 189) ≠ 1) → ((v k 54 189) ≠ 2) → ((v k 54 189) ≠ 3) → False := allVals (v k 54 189)

private theorem l262 (k : Nat) : ((v k 72 238) = 0) → ((v k 72 238) = 2) → False := distinct02 (v k 72 238)

private theorem l267 (k : Nat) : ((v k 72 239) ≠ 0) → ((v k 72 239) ≠ 1) → ((v k 72 239) ≠ 2) → ((v k 72 239) ≠ 3) → False := allVals (v k 72 239)

private theorem l281 (k : Nat) : ((v k 72 241) ≠ 0) → ((v k 72 241) ≠ 1) → ((v k 72 241) ≠ 2) → ((v k 72 241) ≠ 3) → False := allVals (v k 72 241)

private theorem l288 (k : Nat) : ((v k 72 242) ≠ 0) → ((v k 72 242) ≠ 1) → ((v k 72 242) ≠ 2) → ((v k 72 242) ≠ 3) → False := allVals (v k 72 242)

private theorem l289 (k : Nat) : ((v k 72 242) = 0) → ((v k 72 242) = 1) → False := distinct01 (v k 72 242)

private theorem l292 (k : Nat) : ((v k 72 242) = 1) → ((v k 72 242) = 2) → False := distinct12 (v k 72 242)

private theorem l309 (k : Nat) : ((v k 72 250) ≠ 0) → ((v k 72 250) ≠ 1) → ((v k 72 250) ≠ 2) → ((v k 72 250) ≠ 3) → False := allVals (v k 72 250)

private theorem l316 (k : Nat) : ((v k 72 251) ≠ 0) → ((v k 72 251) ≠ 1) → ((v k 72 251) ≠ 2) → ((v k 72 251) ≠ 3) → False := allVals (v k 72 251)

private theorem l339 (k : Nat) : ((v k 108 360) = 0) → ((v k 108 360) = 2) → False := distinct02 (v k 108 360)

private theorem l344 (k : Nat) : ((v k 108 361) ≠ 0) → ((v k 108 361) ≠ 1) → ((v k 108 361) ≠ 2) → ((v k 108 361) ≠ 3) → False := allVals (v k 108 361)

private theorem l352 (k : Nat) : ((v k 108 362) = 0) → ((v k 108 362) = 1) → False := distinct01 (v k 108 362)

private theorem l358 (k : Nat) : ((v k 108 363) ≠ 0) → ((v k 108 363) ≠ 1) → ((v k 108 363) ≠ 2) → ((v k 108 363) ≠ 3) → False := allVals (v k 108 363)

private theorem l373 (k : Nat) : ((v k 108 372) = 0) → ((v k 108 372) = 1) → False := distinct01 (v k 108 372)

private theorem l379 (k : Nat) : ((v k 108 373) ≠ 0) → ((v k 108 373) ≠ 1) → ((v k 108 373) ≠ 2) → ((v k 108 373) ≠ 3) → False := allVals (v k 108 373)

private theorem l390 (k : Nat) : ((v k 108 374) = 1) → ((v k 108 374) = 2) → False := distinct12 (v k 108 374)

private theorem l393 (k : Nat) : ((v k 108 375) ≠ 0) → ((v k 108 375) ≠ 1) → ((v k 108 375) ≠ 2) → ((v k 108 375) ≠ 3) → False := allVals (v k 108 375)

private theorem l400 (k : Nat) : ((v k 108 376) ≠ 0) → ((v k 108 376) ≠ 1) → ((v k 108 376) ≠ 2) → ((v k 108 376) ≠ 3) → False := allVals (v k 108 376)

private theorem l407 (k : Nat) : ((v k 108 377) ≠ 0) → ((v k 108 377) ≠ 1) → ((v k 108 377) ≠ 2) → ((v k 108 377) ≠ 3) → False := allVals (v k 108 377)

private theorem l443 (k : Nat) : ((v k 162 564) = 0) → ((v k 162 564) = 1) → False := distinct01 (v k 162 564)

private theorem l449 (k : Nat) : ((v k 162 565) ≠ 0) → ((v k 162 565) ≠ 1) → ((v k 162 565) ≠ 2) → ((v k 162 565) ≠ 3) → False := allVals (v k 162 565)

private theorem l470 (k : Nat) : ((v k 216 724) ≠ 0) → ((v k 216 724) ≠ 1) → ((v k 216 724) ≠ 2) → ((v k 216 724) ≠ 3) → False := allVals (v k 216 724)

private theorem l472 (k : Nat) : ((v k 216 724) = 0) → ((v k 216 724) = 2) → False := distinct02 (v k 216 724)

private theorem l477 (k : Nat) : ((v k 216 725) ≠ 0) → ((v k 216 725) ≠ 1) → ((v k 216 725) ≠ 2) → ((v k 216 725) ≠ 3) → False := allVals (v k 216 725)

private theorem l479 (k : Nat) : ((v k 216 725) = 0) → ((v k 216 725) = 2) → False := distinct02 (v k 216 725)

private theorem l484 (k : Nat) : ((v k 216 726) ≠ 0) → ((v k 216 726) ≠ 1) → ((v k 216 726) ≠ 2) → ((v k 216 726) ≠ 3) → False := allVals (v k 216 726)

private theorem l491 (k : Nat) : ((v k 216 727) ≠ 0) → ((v k 216 727) ≠ 1) → ((v k 216 727) ≠ 2) → ((v k 216 727) ≠ 3) → False := allVals (v k 216 727)

private theorem l512 (k : Nat) : ((v k 216 751) ≠ 0) → ((v k 216 751) ≠ 1) → ((v k 216 751) ≠ 2) → ((v k 216 751) ≠ 3) → False := allVals (v k 216 751)

private theorem l526 (k : Nat) : ((v k 216 753) ≠ 0) → ((v k 216 753) ≠ 1) → ((v k 216 753) ≠ 2) → ((v k 216 753) ≠ 3) → False := allVals (v k 216 753)

private theorem l533 (k : Nat) : ((v k 216 754) ≠ 0) → ((v k 216 754) ≠ 1) → ((v k 216 754) ≠ 2) → ((v k 216 754) ≠ 3) → False := allVals (v k 216 754)

private theorem l547 (k : Nat) : ((v k 216 756) ≠ 0) → ((v k 216 756) ≠ 1) → ((v k 216 756) ≠ 2) → ((v k 216 756) ≠ 3) → False := allVals (v k 216 756)

private theorem l548 (k : Nat) : ((v k 216 756) = 0) → ((v k 216 756) = 1) → False := distinct01 (v k 216 756)

private theorem l549 (k : Nat) : ((v k 216 756) = 0) → ((v k 216 756) = 2) → False := distinct02 (v k 216 756)

private theorem l554 (k : Nat) : ((v k 216 757) ≠ 0) → ((v k 216 757) ≠ 1) → ((v k 216 757) ≠ 2) → ((v k 216 757) ≠ 3) → False := allVals (v k 216 757)

private theorem l583 (k : Nat) : ((v k 324 1128) = 0) → ((v k 324 1128) = 1) → False := distinct01 (v k 324 1128)

private theorem l584 (k : Nat) : ((v k 324 1128) = 0) → ((v k 324 1128) = 2) → False := distinct02 (v k 324 1128)

private theorem l589 (k : Nat) : ((v k 324 1129) ≠ 0) → ((v k 324 1129) ≠ 1) → ((v k 324 1129) ≠ 2) → ((v k 324 1129) ≠ 3) → False := allVals (v k 324 1129)

private theorem l617 (k : Nat) : ((v k 324 1135) ≠ 0) → ((v k 324 1135) ≠ 1) → ((v k 324 1135) ≠ 2) → ((v k 324 1135) ≠ 3) → False := allVals (v k 324 1135)

private theorem l632 (k : Nat) : ((v k 432 1452) = 0) → ((v k 432 1452) = 1) → False := distinct01 (v k 432 1452)

private theorem l633 (k : Nat) : ((v k 432 1452) = 0) → ((v k 432 1452) = 2) → False := distinct02 (v k 432 1452)

private theorem l638 (k : Nat) : ((v k 432 1453) ≠ 0) → ((v k 432 1453) ≠ 1) → ((v k 432 1453) ≠ 2) → ((v k 432 1453) ≠ 3) → False := allVals (v k 432 1453)

private theorem l645 (k : Nat) : ((v k 432 1454) ≠ 0) → ((v k 432 1454) ≠ 1) → ((v k 432 1454) ≠ 2) → ((v k 432 1454) ≠ 3) → False := allVals (v k 432 1454)

private theorem l666 (k : Nat) : ((v k 432 1507) ≠ 0) → ((v k 432 1507) ≠ 1) → ((v k 432 1507) ≠ 2) → ((v k 432 1507) ≠ 3) → False := allVals (v k 432 1507)

private theorem l673 (k : Nat) : ((v k 432 1508) ≠ 0) → ((v k 432 1508) ≠ 1) → ((v k 432 1508) ≠ 2) → ((v k 432 1508) ≠ 3) → False := allVals (v k 432 1508)

private theorem l688 (k : Nat) : ((v k 432 1512) = 0) → ((v k 432 1512) = 1) → False := distinct01 (v k 432 1512)

private theorem l689 (k : Nat) : ((v k 432 1512) = 0) → ((v k 432 1512) = 2) → False := distinct02 (v k 432 1512)

private theorem l694 (k : Nat) : ((v k 432 1513) ≠ 0) → ((v k 432 1513) ≠ 1) → ((v k 432 1513) ≠ 2) → ((v k 432 1513) ≠ 3) → False := allVals (v k 432 1513)

private theorem l701 (k : Nat) : ((v k 432 1514) ≠ 0) → ((v k 432 1514) ≠ 1) → ((v k 432 1514) ≠ 2) → ((v k 432 1514) ≠ 3) → False := allVals (v k 432 1514)

private theorem l717 (k : Nat) : ((v k 648 2178) = 0) → ((v k 648 2178) = 2) → False := distinct02 (v k 648 2178)

private theorem l722 (k : Nat) : ((v k 648 2179) ≠ 0) → ((v k 648 2179) ≠ 1) → ((v k 648 2179) ≠ 2) → ((v k 648 2179) ≠ 3) → False := allVals (v k 648 2179)

private theorem l736 (k : Nat) : ((v k 648 2181) ≠ 0) → ((v k 648 2181) ≠ 1) → ((v k 648 2181) ≠ 2) → ((v k 648 2181) ≠ 3) → False := allVals (v k 648 2181)

private theorem l757 (k : Nat) : ((v k 648 2260) ≠ 0) → ((v k 648 2260) ≠ 1) → ((v k 648 2260) ≠ 2) → ((v k 648 2260) ≠ 3) → False := allVals (v k 648 2260)

private theorem l771 (k : Nat) : ((v k 648 2262) ≠ 0) → ((v k 648 2262) ≠ 1) → ((v k 648 2262) ≠ 2) → ((v k 648 2262) ≠ 3) → False := allVals (v k 648 2262)

private theorem l787 (k : Nat) : ((v k 648 2268) = 0) → ((v k 648 2268) = 2) → False := distinct02 (v k 648 2268)

private theorem l792 (k : Nat) : ((v k 648 2269) ≠ 0) → ((v k 648 2269) ≠ 1) → ((v k 648 2269) ≠ 2) → ((v k 648 2269) ≠ 3) → False := allVals (v k 648 2269)

private theorem l806 (k : Nat) : ((v k 648 2271) ≠ 0) → ((v k 648 2271) ≠ 1) → ((v k 648 2271) ≠ 2) → ((v k 648 2271) ≠ 3) → False := allVals (v k 648 2271)

private theorem l827 (k : Nat) : ((v k 1296 4360) ≠ 0) → ((v k 1296 4360) ≠ 1) → ((v k 1296 4360) ≠ 2) → ((v k 1296 4360) ≠ 3) → False := allVals (v k 1296 4360)

private theorem l829 (k : Nat) : ((v k 1296 4360) = 0) → ((v k 1296 4360) = 2) → False := distinct02 (v k 1296 4360)

private theorem l834 (k : Nat) : ((v k 1296 4361) ≠ 0) → ((v k 1296 4361) ≠ 1) → ((v k 1296 4361) ≠ 2) → ((v k 1296 4361) ≠ 3) → False := allVals (v k 1296 4361)

private theorem l841 (k : Nat) : ((v k 1296 4362) ≠ 0) → ((v k 1296 4362) ≠ 1) → ((v k 1296 4362) ≠ 2) → ((v k 1296 4362) ≠ 3) → False := allVals (v k 1296 4362)

private theorem l862 (k : Nat) : ((v k 1296 4522) ≠ 0) → ((v k 1296 4522) ≠ 1) → ((v k 1296 4522) ≠ 2) → ((v k 1296 4522) ≠ 3) → False := allVals (v k 1296 4522)

private theorem l864 (k : Nat) : ((v k 1296 4522) = 0) → ((v k 1296 4522) = 2) → False := distinct02 (v k 1296 4522)

private theorem l869 (k : Nat) : ((v k 1296 4523) ≠ 0) → ((v k 1296 4523) ≠ 1) → ((v k 1296 4523) ≠ 2) → ((v k 1296 4523) ≠ 3) → False := allVals (v k 1296 4523)

private theorem l876 (k : Nat) : ((v k 1296 4524) ≠ 0) → ((v k 1296 4524) ≠ 1) → ((v k 1296 4524) ≠ 2) → ((v k 1296 4524) ≠ 3) → False := allVals (v k 1296 4524)

private theorem l897 (k : Nat) : ((v k 1296 4540) ≠ 0) → ((v k 1296 4540) ≠ 1) → ((v k 1296 4540) ≠ 2) → ((v k 1296 4540) ≠ 3) → False := allVals (v k 1296 4540)

private theorem l899 (k : Nat) : ((v k 1296 4540) = 0) → ((v k 1296 4540) = 2) → False := distinct02 (v k 1296 4540)

private theorem l904 (k : Nat) : ((v k 1296 4541) ≠ 0) → ((v k 1296 4541) ≠ 1) → ((v k 1296 4541) ≠ 2) → ((v k 1296 4541) ≠ 3) → False := allVals (v k 1296 4541)

private theorem l905 (k : Nat) : ((v k 1296 4541) = 0) → ((v k 1296 4541) = 1) → False := distinct01 (v k 1296 4541)

private theorem l911 (k : Nat) : ((v k 1296 4542) ≠ 0) → ((v k 1296 4542) ≠ 1) → ((v k 1296 4542) ≠ 2) → ((v k 1296 4542) ≠ 3) → False := allVals (v k 1296 4542)

private theorem l918 (k : Nat) : ((v k 12 40) = 0) → ((v k 12 39) = 0) → False := m2x00 (v k 12 39) (v k 6 20) (eqAt k 2 39)

private theorem l934 (k : Nat) : ((v k 12 41) = 1) → ((v k 12 40) ≠ 0) → False := money10 (v k 12 40) (eqAt k 2 40)

private theorem l936 (k : Nat) : ((v k 12 41) = 2) → ((v k 12 40) ≠ 0) → False := money20 (v k 12 40) (eqAt k 2 40)

private theorem l939 (k : Nat) : ((v k 12 41) = 3) → ((v k 12 40) ≠ 0) → False := money30 (v k 12 40) (eqAt k 2 40)

private theorem l944 (k : Nat) : ((v k 18 59) = 1) → ((v k 18 58) ≠ 0) → False := money10 (v k 18 58) (eqAt k 3 58)

private theorem l946 (k : Nat) : ((v k 18 59) = 2) → ((v k 18 58) ≠ 0) → False := money20 (v k 18 58) (eqAt k 3 58)

private theorem l949 (k : Nat) : ((v k 18 59) = 3) → ((v k 18 58) ≠ 0) → False := money30 (v k 18 58) (eqAt k 3 58)

private theorem l952 (k : Nat) : ((v k 18 63) = 0) → ((v k 18 62) = 0) → False := m3x00 (v k 18 62) (v k 6 21) (eqAt k 3 62)

private theorem l967 (k : Nat) : ((v k 24 82) = 0) → ((v k 12 41) = 0) → False := m2x01 (v k 24 81) (v k 12 41) (eqAt k 4 81)

private theorem l982 (k : Nat) : ((v k 24 83) = 1) → ((v k 24 82) ≠ 0) → False := money10 (v k 24 82) (eqAt k 4 82)

private theorem l984 (k : Nat) : ((v k 24 83) = 2) → ((v k 24 82) ≠ 0) → False := money20 (v k 24 82) (eqAt k 4 82)

private theorem l987 (k : Nat) : ((v k 24 83) = 3) → ((v k 24 82) ≠ 0) → False := money30 (v k 24 82) (eqAt k 4 82)

private theorem l991 (k : Nat) : ((v k 36 116) = 0) → ((v k 18 58) = 0) → False := m2x01 (v k 36 115) (v k 18 58) (eqAt k 6 115)

private theorem l1008 (k : Nat) : ((v k 36 117) = 1) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y10 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1011 (k : Nat) : ((v k 36 117) = 2) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y20 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1015 (k : Nat) : ((v k 36 117) = 3) → ((v k 36 116) ≠ 0) → ((v k 12 39) ≠ 0) → False := m3y30 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1016 (k : Nat) : ((v k 36 117) = 3) → ((v k 36 116) ≠ 1) → ((v k 12 39) ≠ 1) → False := m3y31 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1017 (k : Nat) : ((v k 36 117) = 3) → ((v k 36 116) ≠ 2) → ((v k 12 39) ≠ 2) → False := m3y32 (v k 36 116) (v k 12 39) (eqAt k 6 116)

private theorem l1018 (k : Nat) : ((v k 36 118) = 0) → ((v k 36 117) = 0) → False := m2x00 (v k 36 117) (v k 18 59) (eqAt k 6 117)

private theorem l1019 (k : Nat) : ((v k 36 118) = 0) → ((v k 18 59) = 0) → False := m2x01 (v k 36 117) (v k 18 59) (eqAt k 6 117)

private theorem l1034 (k : Nat) : ((v k 36 119) = 1) → ((v k 36 118) ≠ 0) → False := money10 (v k 36 118) (eqAt k 6 118)

private theorem l1036 (k : Nat) : ((v k 36 119) = 2) → ((v k 36 118) ≠ 0) → False := money20 (v k 36 118) (eqAt k 6 118)

private theorem l1037 (k : Nat) : ((v k 36 119) = 2) → ((v k 36 118) ≠ 1) → False := money21 (v k 36 118) (eqAt k 6 118)

private theorem l1039 (k : Nat) : ((v k 36 119) = 3) → ((v k 36 118) ≠ 0) → False := money30 (v k 36 118) (eqAt k 6 118)

private theorem l1041 (k : Nat) : ((v k 36 119) = 3) → ((v k 36 118) ≠ 2) → False := money32 (v k 36 118) (eqAt k 6 118)

private theorem l1042 (k : Nat) : ((v k 36 120) = 0) → ((v k 36 119) = 0) → False := m23x00 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1044 (k : Nat) : ((v k 36 120) = 0) → ((v k 12 40) = 0) → False := m23x02 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1045 (k : Nat) : ((v k 36 120) = 1) → ((v k 36 119) = 1) → False := m23x10 (v k 36 119) (v k 18 60) (v k 12 40) (eqAt k 6 119)

private theorem l1062 (k : Nat) : ((v k 36 121) = 1) → ((v k 36 120) ≠ 0) → False := money10 (v k 36 120) (eqAt k 6 120)

private theorem l1064 (k : Nat) : ((v k 36 121) = 2) → ((v k 36 120) ≠ 0) → False := money20 (v k 36 120) (eqAt k 6 120)

private theorem l1065 (k : Nat) : ((v k 36 121) = 2) → ((v k 36 120) ≠ 1) → False := money21 (v k 36 120) (eqAt k 6 120)

private theorem l1067 (k : Nat) : ((v k 36 121) = 3) → ((v k 36 120) ≠ 0) → False := money30 (v k 36 120) (eqAt k 6 120)

private theorem l1068 (k : Nat) : ((v k 36 121) = 3) → ((v k 36 120) ≠ 1) → False := money31 (v k 36 120) (eqAt k 6 120)

private theorem l1069 (k : Nat) : ((v k 36 121) = 3) → ((v k 36 120) ≠ 2) → False := money32 (v k 36 120) (eqAt k 6 120)

private theorem l1071 (k : Nat) : ((v k 36 123) = 0) → ((v k 12 41) = 0) → False := m3x01 (v k 36 122) (v k 12 41) (eqAt k 6 122)

private theorem l1088 (k : Nat) : ((v k 36 124) = 1) → ((v k 36 123) ≠ 0) → ((v k 18 62) ≠ 0) → False := m2y10 (v k 36 123) (v k 18 62) (eqAt k 6 123)

private theorem l1091 (k : Nat) : ((v k 36 124) = 2) → ((v k 36 123) ≠ 0) → ((v k 18 62) ≠ 0) → False := m2y20 (v k 36 123) (v k 18 62) (eqAt k 6 123)

private theorem l1095 (k : Nat) : ((v k 36 124) = 3) → ((v k 36 123) ≠ 0) → ((v k 18 62) ≠ 0) → False := m2y30 (v k 36 123) (v k 18 62) (eqAt k 6 123)

private theorem l1098 (k : Nat) : ((v k 36 125) = 0) → ((v k 36 124) = 0) → False := monex00 (v k 36 124) (eqAt k 6 124)

private theorem l1100 (k : Nat) : ((v k 36 125) = 1) → ((v k 36 124) ≠ 0) → False := money10 (v k 36 124) (eqAt k 6 124)

private theorem l1102 (k : Nat) : ((v k 36 125) = 2) → ((v k 36 124) ≠ 0) → False := money20 (v k 36 124) (eqAt k 6 124)

private theorem l1103 (k : Nat) : ((v k 36 125) = 2) → ((v k 36 124) ≠ 1) → False := money21 (v k 36 124) (eqAt k 6 124)

private theorem l1105 (k : Nat) : ((v k 36 125) = 3) → ((v k 36 124) ≠ 0) → False := money30 (v k 36 124) (eqAt k 6 124)

private theorem l1106 (k : Nat) : ((v k 36 125) = 3) → ((v k 36 124) ≠ 1) → False := money31 (v k 36 124) (eqAt k 6 124)

private theorem l1110 (k : Nat) : ((v k 54 181) = 1) → ((v k 54 180) ≠ 0) → False := money10 (v k 54 180) (eqAt k 9 180)

private theorem l1112 (k : Nat) : ((v k 54 181) = 2) → ((v k 54 180) ≠ 0) → False := money20 (v k 54 180) (eqAt k 9 180)

private theorem l1115 (k : Nat) : ((v k 54 181) = 3) → ((v k 54 180) ≠ 0) → False := money30 (v k 54 180) (eqAt k 9 180)

private theorem l1120 (k : Nat) : ((v k 54 186) = 0) → ((v k 18 62) = 0) → False := m23x02 (v k 54 185) (v k 27 93) (v k 18 62) (eqAt k 9 185)

private theorem l1138 (k : Nat) : ((v k 54 187) = 1) → ((v k 54 186) ≠ 0) → False := money10 (v k 54 186) (eqAt k 9 186)

private theorem l1140 (k : Nat) : ((v k 54 187) = 2) → ((v k 54 186) ≠ 0) → False := money20 (v k 54 186) (eqAt k 9 186)

private theorem l1141 (k : Nat) : ((v k 54 187) = 2) → ((v k 54 186) ≠ 1) → False := money21 (v k 54 186) (eqAt k 9 186)

private theorem l1143 (k : Nat) : ((v k 54 187) = 3) → ((v k 54 186) ≠ 0) → False := money30 (v k 54 186) (eqAt k 9 186)

private theorem l1145 (k : Nat) : ((v k 54 187) = 3) → ((v k 54 186) ≠ 2) → False := money32 (v k 54 186) (eqAt k 9 186)

private theorem l1146 (k : Nat) : ((v k 54 188) = 0) → ((v k 54 187) = 0) → False := m2x00 (v k 54 187) (v k 27 94) (eqAt k 9 187)

private theorem l1164 (k : Nat) : ((v k 54 189) = 1) → ((v k 54 188) ≠ 0) → ((v k 18 63) ≠ 0) → False := m3y10 (v k 54 188) (v k 18 63) (eqAt k 9 188)

private theorem l1167 (k : Nat) : ((v k 54 189) = 2) → ((v k 54 188) ≠ 0) → ((v k 18 63) ≠ 0) → False := m3y20 (v k 54 188) (v k 18 63) (eqAt k 9 188)

private theorem l1171 (k : Nat) : ((v k 54 189) = 3) → ((v k 54 188) ≠ 0) → ((v k 18 63) ≠ 0) → False := m3y30 (v k 54 188) (v k 18 63) (eqAt k 9 188)

private theorem l1175 (k : Nat) : ((v k 72 238) = 0) → ((v k 36 119) = 0) → False := m2x01 (v k 72 237) (v k 36 119) (eqAt k 12 237)

private theorem l1190 (k : Nat) : ((v k 72 239) = 1) → ((v k 72 238) ≠ 0) → False := money10 (v k 72 238) (eqAt k 12 238)

private theorem l1192 (k : Nat) : ((v k 72 239) = 2) → ((v k 72 238) ≠ 0) → False := money20 (v k 72 238) (eqAt k 12 238)

private theorem l1195 (k : Nat) : ((v k 72 239) = 3) → ((v k 72 238) ≠ 0) → False := money30 (v k 72 238) (eqAt k 12 238)

private theorem l1197 (k : Nat) : ((v k 72 239) = 3) → ((v k 72 238) ≠ 2) → False := money32 (v k 72 238) (eqAt k 12 238)

private theorem l1198 (k : Nat) : ((v k 72 240) = 0) → ((v k 72 239) = 0) → False := m23x00 (v k 72 239) (v k 36 120) (v k 24 80) (eqAt k 12 239)

private theorem l1199 (k : Nat) : ((v k 72 240) = 0) → ((v k 36 120) = 0) → False := m23x01 (v k 72 239) (v k 36 120) (v k 24 80) (eqAt k 12 239)

private theorem l1218 (k : Nat) : ((v k 72 241) = 1) → ((v k 72 240) ≠ 0) → False := money10 (v k 72 240) (eqAt k 12 240)

private theorem l1220 (k : Nat) : ((v k 72 241) = 2) → ((v k 72 240) ≠ 0) → False := money20 (v k 72 240) (eqAt k 12 240)

private theorem l1223 (k : Nat) : ((v k 72 241) = 3) → ((v k 72 240) ≠ 0) → False := money30 (v k 72 240) (eqAt k 12 240)

private theorem l1226 (k : Nat) : ((v k 72 242) = 0) → ((v k 72 241) = 0) → False := m2x00 (v k 72 241) (v k 36 121) (eqAt k 12 241)

private theorem l1227 (k : Nat) : ((v k 72 242) = 0) → ((v k 36 121) = 0) → False := m2x01 (v k 72 241) (v k 36 121) (eqAt k 12 241)

private theorem l1234 (k : Nat) : ((v k 72 242) = 2) → ((v k 72 241) ≠ 1) → ((v k 36 121) ≠ 1) → False := m2y21 (v k 72 241) (v k 36 121) (eqAt k 12 241)

private theorem l1238 (k : Nat) : ((v k 72 242) = 3) → ((v k 72 241) ≠ 1) → ((v k 36 121) ≠ 1) → False := m2y31 (v k 72 241) (v k 36 121) (eqAt k 12 241)

private theorem l1239 (k : Nat) : ((v k 72 242) = 3) → ((v k 72 241) ≠ 2) → ((v k 36 121) ≠ 2) → False := m2y32 (v k 72 241) (v k 36 121) (eqAt k 12 241)

private theorem l1241 (k : Nat) : ((v k 72 249) = 0) → ((v k 24 83) = 0) → False := m3x01 (v k 72 248) (v k 24 83) (eqAt k 12 248)

private theorem l1255 (k : Nat) : ((v k 72 250) = 0) → ((v k 36 125) = 0) → False := m2x01 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1257 (k : Nat) : ((v k 72 250) = 1) → ((v k 36 125) = 1) → False := m2x11 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1258 (k : Nat) : ((v k 72 250) = 1) → ((v k 72 249) ≠ 0) → ((v k 36 125) ≠ 0) → False := m2y10 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1261 (k : Nat) : ((v k 72 250) = 2) → ((v k 72 249) ≠ 0) → ((v k 36 125) ≠ 0) → False := m2y20 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1265 (k : Nat) : ((v k 72 250) = 3) → ((v k 72 249) ≠ 0) → ((v k 36 125) ≠ 0) → False := m2y30 (v k 72 249) (v k 36 125) (eqAt k 12 249)

private theorem l1268 (k : Nat) : ((v k 72 251) = 0) → ((v k 72 250) = 0) → False := monex00 (v k 72 250) (eqAt k 12 250)

private theorem l1270 (k : Nat) : ((v k 72 251) = 1) → ((v k 72 250) ≠ 0) → False := money10 (v k 72 250) (eqAt k 12 250)

private theorem l1272 (k : Nat) : ((v k 72 251) = 2) → ((v k 72 250) ≠ 0) → False := money20 (v k 72 250) (eqAt k 12 250)

private theorem l1273 (k : Nat) : ((v k 72 251) = 2) → ((v k 72 250) ≠ 1) → False := money21 (v k 72 250) (eqAt k 12 250)

private theorem l1275 (k : Nat) : ((v k 72 251) = 3) → ((v k 72 250) ≠ 0) → False := money30 (v k 72 250) (eqAt k 12 250)

private theorem l1276 (k : Nat) : ((v k 72 251) = 3) → ((v k 72 250) ≠ 1) → False := money31 (v k 72 250) (eqAt k 12 250)

private theorem l1278 (k : Nat) : ((v k 72 252) = 0) → ((v k 72 251) = 0) → False := m23x00 (v k 72 251) (v k 36 126) (v k 24 84) (eqAt k 12 251)

private theorem l1297 (k : Nat) : ((v k 108 360) = 0) → ((v k 54 180) = 0) → False := m23x01 (v k 108 359) (v k 54 180) (v k 36 120) (eqAt k 18 359)

private theorem l1298 (k : Nat) : ((v k 108 360) = 0) → ((v k 36 120) = 0) → False := m23x02 (v k 108 359) (v k 54 180) (v k 36 120) (eqAt k 18 359)

private theorem l1316 (k : Nat) : ((v k 108 361) = 1) → ((v k 108 360) ≠ 0) → False := money10 (v k 108 360) (eqAt k 18 360)

private theorem l1318 (k : Nat) : ((v k 108 361) = 2) → ((v k 108 360) ≠ 0) → False := money20 (v k 108 360) (eqAt k 18 360)

private theorem l1321 (k : Nat) : ((v k 108 361) = 3) → ((v k 108 360) ≠ 0) → False := money30 (v k 108 360) (eqAt k 18 360)

private theorem l1323 (k : Nat) : ((v k 108 361) = 3) → ((v k 108 360) ≠ 2) → False := money32 (v k 108 360) (eqAt k 18 360)

private theorem l1324 (k : Nat) : ((v k 108 362) = 0) → ((v k 108 361) = 0) → False := m2x00 (v k 108 361) (v k 54 181) (eqAt k 18 361)

private theorem l1325 (k : Nat) : ((v k 108 362) = 0) → ((v k 54 181) = 0) → False := m2x01 (v k 108 361) (v k 54 181) (eqAt k 18 361)

private theorem l1339 (k : Nat) : ((v k 108 363) = 0) → ((v k 36 121) = 0) → False := m3x01 (v k 108 362) (v k 36 121) (eqAt k 18 362)

private theorem l1346 (k : Nat) : ((v k 108 363) = 2) → ((v k 108 362) ≠ 1) → ((v k 36 121) ≠ 1) → False := m3y21 (v k 108 362) (v k 36 121) (eqAt k 18 362)

private theorem l1350 (k : Nat) : ((v k 108 363) = 3) → ((v k 108 362) ≠ 1) → ((v k 36 121) ≠ 1) → False := m3y31 (v k 108 362) (v k 36 121) (eqAt k 18 362)

private theorem l1354 (k : Nat) : ((v k 108 372) = 0) → ((v k 36 124) = 0) → False := m23x02 (v k 108 371) (v k 54 186) (v k 36 124) (eqAt k 18 371)

private theorem l1372 (k : Nat) : ((v k 108 373) = 1) → ((v k 108 372) ≠ 0) → False := money10 (v k 108 372) (eqAt k 18 372)

private theorem l1374 (k : Nat) : ((v k 108 373) = 2) → ((v k 108 372) ≠ 0) → False := money20 (v k 108 372) (eqAt k 18 372)

private theorem l1375 (k : Nat) : ((v k 108 373) = 2) → ((v k 108 372) ≠ 1) → False := money21 (v k 108 372) (eqAt k 18 372)

private theorem l1377 (k : Nat) : ((v k 108 373) = 3) → ((v k 108 372) ≠ 0) → False := money30 (v k 108 372) (eqAt k 18 372)

private theorem l1380 (k : Nat) : ((v k 108 374) = 0) → ((v k 108 373) = 0) → False := m2x00 (v k 108 373) (v k 54 187) (eqAt k 18 373)

private theorem l1383 (k : Nat) : ((v k 108 374) = 1) → ((v k 54 187) = 1) → False := m2x11 (v k 108 373) (v k 54 187) (eqAt k 18 373)

private theorem l1395 (k : Nat) : ((v k 108 375) = 0) → ((v k 36 125) = 0) → False := m3x01 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1397 (k : Nat) : ((v k 108 375) = 1) → ((v k 36 125) = 1) → False := m3x11 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1401 (k : Nat) : ((v k 108 375) = 2) → ((v k 108 374) ≠ 0) → ((v k 36 125) ≠ 0) → False := m3y20 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1402 (k : Nat) : ((v k 108 375) = 2) → ((v k 108 374) ≠ 1) → ((v k 36 125) ≠ 1) → False := m3y21 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1405 (k : Nat) : ((v k 108 375) = 3) → ((v k 108 374) ≠ 0) → ((v k 36 125) ≠ 0) → False := m3y30 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1406 (k : Nat) : ((v k 108 375) = 3) → ((v k 108 374) ≠ 1) → ((v k 36 125) ≠ 1) → False := m3y31 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1407 (k : Nat) : ((v k 108 375) = 3) → ((v k 108 374) ≠ 2) → ((v k 36 125) ≠ 2) → False := m3y32 (v k 108 374) (v k 36 125) (eqAt k 18 374)

private theorem l1408 (k : Nat) : ((v k 108 376) = 0) → ((v k 108 375) = 0) → False := m2x00 (v k 108 375) (v k 54 188) (eqAt k 18 375)

private theorem l1410 (k : Nat) : ((v k 108 376) = 1) → ((v k 108 375) = 1) → False := m2x10 (v k 108 375) (v k 54 188) (eqAt k 18 375)

private theorem l1412 (k : Nat) : ((v k 108 376) = 1) → ((v k 108 375) ≠ 0) → ((v k 54 188) ≠ 0) → False := m2y10 (v k 108 375) (v k 54 188) (eqAt k 18 375)

private theorem l1415 (k : Nat) : ((v k 108 376) = 2) → ((v k 108 375) ≠ 0) → ((v k 54 188) ≠ 0) → False := m2y20 (v k 108 375) (v k 54 188) (eqAt k 18 375)

private theorem l1419 (k : Nat) : ((v k 108 376) = 3) → ((v k 108 375) ≠ 0) → ((v k 54 188) ≠ 0) → False := m2y30 (v k 108 375) (v k 54 188) (eqAt k 18 375)

private theorem l1422 (k : Nat) : ((v k 108 377) = 0) → ((v k 108 376) = 0) → False := monex00 (v k 108 376) (eqAt k 18 376)

private theorem l1424 (k : Nat) : ((v k 108 377) = 1) → ((v k 108 376) ≠ 0) → False := money10 (v k 108 376) (eqAt k 18 376)

private theorem l1426 (k : Nat) : ((v k 108 377) = 2) → ((v k 108 376) ≠ 0) → False := money20 (v k 108 376) (eqAt k 18 376)

private theorem l1429 (k : Nat) : ((v k 108 377) = 3) → ((v k 108 376) ≠ 0) → False := money30 (v k 108 376) (eqAt k 18 376)

private theorem l1433 (k : Nat) : ((v k 108 378) = 0) → ((v k 54 189) = 0) → False := m23x01 (v k 108 377) (v k 54 189) (v k 36 126) (eqAt k 18 377)

private theorem l1452 (k : Nat) : ((v k 162 565) = 1) → ((v k 162 564) ≠ 0) → False := money10 (v k 162 564) (eqAt k 27 564)

private theorem l1454 (k : Nat) : ((v k 162 565) = 2) → ((v k 162 564) ≠ 0) → False := money20 (v k 162 564) (eqAt k 27 564)

private theorem l1455 (k : Nat) : ((v k 162 565) = 2) → ((v k 162 564) ≠ 1) → False := money21 (v k 162 564) (eqAt k 27 564)

private theorem l1457 (k : Nat) : ((v k 162 565) = 3) → ((v k 162 564) ≠ 0) → False := money30 (v k 162 564) (eqAt k 27 564)

private theorem l1461 (k : Nat) : ((v k 216 723) = 0) → ((v k 72 241) = 0) → False := m3x01 (v k 216 722) (v k 72 241) (eqAt k 36 722)

private theorem l1478 (k : Nat) : ((v k 216 724) = 1) → ((v k 216 723) ≠ 0) → ((v k 108 362) ≠ 0) → False := m2y10 (v k 216 723) (v k 108 362) (eqAt k 36 723)

private theorem l1481 (k : Nat) : ((v k 216 724) = 2) → ((v k 216 723) ≠ 0) → ((v k 108 362) ≠ 0) → False := m2y20 (v k 216 723) (v k 108 362) (eqAt k 36 723)

private theorem l1485 (k : Nat) : ((v k 216 724) = 3) → ((v k 216 723) ≠ 0) → ((v k 108 362) ≠ 0) → False := m2y30 (v k 216 723) (v k 108 362) (eqAt k 36 723)

private theorem l1488 (k : Nat) : ((v k 216 725) = 0) → ((v k 216 724) = 0) → False := monex00 (v k 216 724) (eqAt k 36 724)

private theorem l1493 (k : Nat) : ((v k 216 725) = 2) → ((v k 216 724) ≠ 1) → False := money21 (v k 216 724) (eqAt k 36 724)

private theorem l1495 (k : Nat) : ((v k 216 725) = 3) → ((v k 216 724) ≠ 0) → False := money30 (v k 216 724) (eqAt k 36 724)

private theorem l1497 (k : Nat) : ((v k 216 725) = 3) → ((v k 216 724) ≠ 2) → False := money32 (v k 216 724) (eqAt k 36 724)

private theorem l1501 (k : Nat) : ((v k 216 726) = 1) → ((v k 216 725) = 1) → False := m23x10 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1502 (k : Nat) : ((v k 216 726) = 1) → ((v k 108 363) = 1) → False := m23x11 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1503 (k : Nat) : ((v k 216 726) = 1) → ((v k 72 242) = 1) → False := m23x12 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1504 (k : Nat) : ((v k 216 726) = 1) → ((v k 216 725) ≠ 0) → ((v k 108 363) ≠ 0) → ((v k 72 242) ≠ 0) → False := m23y10 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1508 (k : Nat) : ((v k 216 726) = 2) → ((v k 216 725) ≠ 0) → ((v k 108 363) ≠ 0) → ((v k 72 242) ≠ 0) → False := m23y20 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1513 (k : Nat) : ((v k 216 726) = 3) → ((v k 216 725) ≠ 0) → ((v k 108 363) ≠ 0) → ((v k 72 242) ≠ 0) → False := m23y30 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1515 (k : Nat) : ((v k 216 726) = 3) → ((v k 216 725) ≠ 2) → ((v k 108 363) ≠ 2) → ((v k 72 242) ≠ 2) → False := m23y32 (v k 216 725) (v k 108 363) (v k 72 242) (eqAt k 36 725)

private theorem l1516 (k : Nat) : ((v k 216 727) = 0) → ((v k 216 726) = 0) → False := monex00 (v k 216 726) (eqAt k 36 726)

private theorem l1521 (k : Nat) : ((v k 216 727) = 2) → ((v k 216 726) ≠ 1) → False := money21 (v k 216 726) (eqAt k 36 726)

private theorem l1524 (k : Nat) : ((v k 216 727) = 3) → ((v k 216 726) ≠ 1) → False := money31 (v k 216 726) (eqAt k 36 726)

private theorem l1528 (k : Nat) : ((v k 216 750) = 0) → ((v k 72 250) = 0) → False := m23x02 (v k 216 749) (v k 108 375) (v k 72 250) (eqAt k 36 749)

private theorem l1546 (k : Nat) : ((v k 216 751) = 1) → ((v k 216 750) ≠ 0) → False := money10 (v k 216 750) (eqAt k 36 750)

private theorem l1548 (k : Nat) : ((v k 216 751) = 2) → ((v k 216 750) ≠ 0) → False := money20 (v k 216 750) (eqAt k 36 750)

private theorem l1551 (k : Nat) : ((v k 216 751) = 3) → ((v k 216 750) ≠ 0) → False := money30 (v k 216 750) (eqAt k 36 750)

private theorem l1554 (k : Nat) : ((v k 216 752) = 0) → ((v k 216 751) = 0) → False := m2x00 (v k 216 751) (v k 108 376) (eqAt k 36 751)

private theorem l1569 (k : Nat) : ((v k 216 753) = 0) → ((v k 72 251) = 0) → False := m3x01 (v k 216 752) (v k 72 251) (eqAt k 36 752)

private theorem l1571 (k : Nat) : ((v k 216 753) = 1) → ((v k 72 251) = 1) → False := m3x11 (v k 216 752) (v k 72 251) (eqAt k 36 752)

private theorem l1575 (k : Nat) : ((v k 216 753) = 2) → ((v k 216 752) ≠ 0) → ((v k 72 251) ≠ 0) → False := m3y20 (v k 216 752) (v k 72 251) (eqAt k 36 752)

private theorem l1579 (k : Nat) : ((v k 216 753) = 3) → ((v k 216 752) ≠ 0) → ((v k 72 251) ≠ 0) → False := m3y30 (v k 216 752) (v k 72 251) (eqAt k 36 752)

private theorem l1582 (k : Nat) : ((v k 216 754) = 0) → ((v k 216 753) = 0) → False := m2x00 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1586 (k : Nat) : ((v k 216 754) = 1) → ((v k 216 753) ≠ 0) → ((v k 108 377) ≠ 0) → False := m2y10 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1589 (k : Nat) : ((v k 216 754) = 2) → ((v k 216 753) ≠ 0) → ((v k 108 377) ≠ 0) → False := m2y20 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1590 (k : Nat) : ((v k 216 754) = 2) → ((v k 216 753) ≠ 1) → ((v k 108 377) ≠ 1) → False := m2y21 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1593 (k : Nat) : ((v k 216 754) = 3) → ((v k 216 753) ≠ 0) → ((v k 108 377) ≠ 0) → False := m2y30 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1594 (k : Nat) : ((v k 216 754) = 3) → ((v k 216 753) ≠ 1) → ((v k 108 377) ≠ 1) → False := m2y31 (v k 216 753) (v k 108 377) (eqAt k 36 753)

private theorem l1596 (k : Nat) : ((v k 216 755) = 0) → ((v k 216 754) = 0) → False := monex00 (v k 216 754) (eqAt k 36 754)

private theorem l1612 (k : Nat) : ((v k 216 756) = 1) → ((v k 216 755) ≠ 0) → ((v k 108 378) ≠ 0) → ((v k 72 252) ≠ 0) → False := m23y10 (v k 216 755) (v k 108 378) (v k 72 252) (eqAt k 36 755)

private theorem l1616 (k : Nat) : ((v k 216 756) = 2) → ((v k 216 755) ≠ 0) → ((v k 108 378) ≠ 0) → ((v k 72 252) ≠ 0) → False := m23y20 (v k 216 755) (v k 108 378) (v k 72 252) (eqAt k 36 755)

private theorem l1621 (k : Nat) : ((v k 216 756) = 3) → ((v k 216 755) ≠ 0) → ((v k 108 378) ≠ 0) → ((v k 72 252) ≠ 0) → False := m23y30 (v k 216 755) (v k 108 378) (v k 72 252) (eqAt k 36 755)

private theorem l1624 (k : Nat) : ((v k 216 757) = 0) → ((v k 216 756) = 0) → False := monex00 (v k 216 756) (eqAt k 36 756)

private theorem l1626 (k : Nat) : ((v k 216 757) = 1) → ((v k 216 756) ≠ 0) → False := money10 (v k 216 756) (eqAt k 36 756)

private theorem l1628 (k : Nat) : ((v k 216 757) = 2) → ((v k 216 756) ≠ 0) → False := money20 (v k 216 756) (eqAt k 36 756)

private theorem l1629 (k : Nat) : ((v k 216 757) = 2) → ((v k 216 756) ≠ 1) → False := money21 (v k 216 756) (eqAt k 36 756)

private theorem l1631 (k : Nat) : ((v k 216 757) = 3) → ((v k 216 756) ≠ 0) → False := money30 (v k 216 756) (eqAt k 36 756)

private theorem l1633 (k : Nat) : ((v k 216 757) = 3) → ((v k 216 756) ≠ 2) → False := money32 (v k 216 756) (eqAt k 36 756)

private theorem l1635 (k : Nat) : ((v k 324 1128) = 0) → ((v k 162 564) = 0) → False := m23x01 (v k 324 1127) (v k 162 564) (v k 108 376) (eqAt k 54 1127)

private theorem l1654 (k : Nat) : ((v k 324 1129) = 1) → ((v k 324 1128) ≠ 0) → False := money10 (v k 324 1128) (eqAt k 54 1128)

private theorem l1656 (k : Nat) : ((v k 324 1129) = 2) → ((v k 324 1128) ≠ 0) → False := money20 (v k 324 1128) (eqAt k 54 1128)

private theorem l1657 (k : Nat) : ((v k 324 1129) = 2) → ((v k 324 1128) ≠ 1) → False := money21 (v k 324 1128) (eqAt k 54 1128)

private theorem l1659 (k : Nat) : ((v k 324 1129) = 3) → ((v k 324 1128) ≠ 0) → False := money30 (v k 324 1128) (eqAt k 54 1128)

private theorem l1661 (k : Nat) : ((v k 324 1129) = 3) → ((v k 324 1128) ≠ 2) → False := money32 (v k 324 1128) (eqAt k 54 1128)

private theorem l1662 (k : Nat) : ((v k 324 1130) = 0) → ((v k 324 1129) = 0) → False := m2x00 (v k 324 1129) (v k 162 565) (eqAt k 54 1129)

private theorem l1663 (k : Nat) : ((v k 324 1130) = 0) → ((v k 162 565) = 0) → False := m2x01 (v k 324 1129) (v k 162 565) (eqAt k 54 1129)

private theorem l1677 (k : Nat) : ((v k 324 1131) = 0) → ((v k 108 377) = 0) → False := m3x01 (v k 324 1130) (v k 108 377) (eqAt k 54 1130)

private theorem l1692 (k : Nat) : ((v k 324 1135) = 1) → ((v k 324 1134) ≠ 0) → False := money10 (v k 324 1134) (eqAt k 54 1134)

private theorem l1694 (k : Nat) : ((v k 324 1135) = 2) → ((v k 324 1134) ≠ 0) → False := money20 (v k 324 1134) (eqAt k 54 1134)

private theorem l1697 (k : Nat) : ((v k 324 1135) = 3) → ((v k 324 1134) ≠ 0) → False := money30 (v k 324 1134) (eqAt k 54 1134)

private theorem l1701 (k : Nat) : ((v k 432 1452) = 0) → ((v k 216 726) = 0) → False := m23x01 (v k 432 1451) (v k 216 726) (v k 144 484) (eqAt k 72 1451)

private theorem l1720 (k : Nat) : ((v k 432 1453) = 1) → ((v k 432 1452) ≠ 0) → False := money10 (v k 432 1452) (eqAt k 72 1452)

private theorem l1722 (k : Nat) : ((v k 432 1453) = 2) → ((v k 432 1452) ≠ 0) → False := money20 (v k 432 1452) (eqAt k 72 1452)

private theorem l1723 (k : Nat) : ((v k 432 1453) = 2) → ((v k 432 1452) ≠ 1) → False := money21 (v k 432 1452) (eqAt k 72 1452)

private theorem l1725 (k : Nat) : ((v k 432 1453) = 3) → ((v k 432 1452) ≠ 0) → False := money30 (v k 432 1452) (eqAt k 72 1452)

private theorem l1727 (k : Nat) : ((v k 432 1453) = 3) → ((v k 432 1452) ≠ 2) → False := money32 (v k 432 1452) (eqAt k 72 1452)

private theorem l1728 (k : Nat) : ((v k 432 1454) = 0) → ((v k 432 1453) = 0) → False := m2x00 (v k 432 1453) (v k 216 727) (eqAt k 72 1453)

private theorem l1731 (k : Nat) : ((v k 432 1454) = 1) → ((v k 216 727) = 1) → False := m2x11 (v k 432 1453) (v k 216 727) (eqAt k 72 1453)

private theorem l1741 (k : Nat) : ((v k 432 1454) = 3) → ((v k 432 1453) ≠ 2) → ((v k 216 727) ≠ 2) → False := m2y32 (v k 432 1453) (v k 216 727) (eqAt k 72 1453)

private theorem l1743 (k : Nat) : ((v k 432 1506) = 0) → ((v k 216 753) = 0) → False := m23x01 (v k 432 1505) (v k 216 753) (v k 144 502) (eqAt k 72 1505)

private theorem l1762 (k : Nat) : ((v k 432 1507) = 1) → ((v k 432 1506) ≠ 0) → False := money10 (v k 432 1506) (eqAt k 72 1506)

private theorem l1764 (k : Nat) : ((v k 432 1507) = 2) → ((v k 432 1506) ≠ 0) → False := money20 (v k 432 1506) (eqAt k 72 1506)

private theorem l1767 (k : Nat) : ((v k 432 1507) = 3) → ((v k 432 1506) ≠ 0) → False := money30 (v k 432 1506) (eqAt k 72 1506)

private theorem l1770 (k : Nat) : ((v k 432 1508) = 0) → ((v k 432 1507) = 0) → False := m2x00 (v k 432 1507) (v k 216 754) (eqAt k 72 1507)

private theorem l1773 (k : Nat) : ((v k 432 1508) = 1) → ((v k 216 754) = 1) → False := m2x11 (v k 432 1507) (v k 216 754) (eqAt k 72 1507)

private theorem l1783 (k : Nat) : ((v k 432 1508) = 3) → ((v k 432 1507) ≠ 2) → ((v k 216 754) ≠ 2) → False := m2y32 (v k 432 1507) (v k 216 754) (eqAt k 72 1507)

private theorem l1785 (k : Nat) : ((v k 432 1512) = 0) → ((v k 216 756) = 0) → False := m23x01 (v k 432 1511) (v k 216 756) (v k 144 504) (eqAt k 72 1511)

private theorem l1804 (k : Nat) : ((v k 432 1513) = 1) → ((v k 432 1512) ≠ 0) → False := money10 (v k 432 1512) (eqAt k 72 1512)

private theorem l1806 (k : Nat) : ((v k 432 1513) = 2) → ((v k 432 1512) ≠ 0) → False := money20 (v k 432 1512) (eqAt k 72 1512)

private theorem l1807 (k : Nat) : ((v k 432 1513) = 2) → ((v k 432 1512) ≠ 1) → False := money21 (v k 432 1512) (eqAt k 72 1512)

private theorem l1809 (k : Nat) : ((v k 432 1513) = 3) → ((v k 432 1512) ≠ 0) → False := money30 (v k 432 1512) (eqAt k 72 1512)

private theorem l1811 (k : Nat) : ((v k 432 1513) = 3) → ((v k 432 1512) ≠ 2) → False := money32 (v k 432 1512) (eqAt k 72 1512)

private theorem l1812 (k : Nat) : ((v k 432 1514) = 0) → ((v k 432 1513) = 0) → False := m2x00 (v k 432 1513) (v k 216 757) (eqAt k 72 1513)

private theorem l1813 (k : Nat) : ((v k 432 1514) = 0) → ((v k 216 757) = 0) → False := m2x01 (v k 432 1513) (v k 216 757) (eqAt k 72 1513)

private theorem l1814 (k : Nat) : ((v k 432 1514) = 1) → ((v k 432 1513) = 1) → False := m2x10 (v k 432 1513) (v k 216 757) (eqAt k 72 1513)

private theorem l1815 (k : Nat) : ((v k 432 1514) = 1) → ((v k 216 757) = 1) → False := m2x11 (v k 432 1513) (v k 216 757) (eqAt k 72 1513)

private theorem l1825 (k : Nat) : ((v k 432 1514) = 3) → ((v k 432 1513) ≠ 2) → ((v k 216 757) ≠ 2) → False := m2y32 (v k 432 1513) (v k 216 757) (eqAt k 72 1513)

private theorem l1828 (k : Nat) : ((v k 648 2178) = 0) → ((v k 216 726) = 0) → False := m23x02 (v k 648 2177) (v k 324 1089) (v k 216 726) (eqAt k 108 2177)

private theorem l1846 (k : Nat) : ((v k 648 2179) = 1) → ((v k 648 2178) ≠ 0) → False := money10 (v k 648 2178) (eqAt k 108 2178)

private theorem l1848 (k : Nat) : ((v k 648 2179) = 2) → ((v k 648 2178) ≠ 0) → False := money20 (v k 648 2178) (eqAt k 108 2178)

private theorem l1851 (k : Nat) : ((v k 648 2179) = 3) → ((v k 648 2178) ≠ 0) → False := money30 (v k 648 2178) (eqAt k 108 2178)

private theorem l1853 (k : Nat) : ((v k 648 2179) = 3) → ((v k 648 2178) ≠ 2) → False := money32 (v k 648 2178) (eqAt k 108 2178)

private theorem l1854 (k : Nat) : ((v k 648 2180) = 0) → ((v k 648 2179) = 0) → False := m2x00 (v k 648 2179) (v k 324 1090) (eqAt k 108 2179)

private theorem l1871 (k : Nat) : ((v k 648 2181) = 1) → ((v k 216 727) = 1) → False := m3x11 (v k 648 2180) (v k 216 727) (eqAt k 108 2180)

private theorem l1875 (k : Nat) : ((v k 648 2181) = 2) → ((v k 648 2180) ≠ 0) → ((v k 216 727) ≠ 0) → False := m3y20 (v k 648 2180) (v k 216 727) (eqAt k 108 2180)

private theorem l1879 (k : Nat) : ((v k 648 2181) = 3) → ((v k 648 2180) ≠ 0) → ((v k 216 727) ≠ 0) → False := m3y30 (v k 648 2180) (v k 216 727) (eqAt k 108 2180)

private theorem l1883 (k : Nat) : ((v k 648 2259) = 0) → ((v k 216 753) = 0) → False := m3x01 (v k 648 2258) (v k 216 753) (eqAt k 108 2258)

private theorem l1900 (k : Nat) : ((v k 648 2260) = 1) → ((v k 648 2259) ≠ 0) → ((v k 324 1130) ≠ 0) → False := m2y10 (v k 648 2259) (v k 324 1130) (eqAt k 108 2259)

private theorem l1903 (k : Nat) : ((v k 648 2260) = 2) → ((v k 648 2259) ≠ 0) → ((v k 324 1130) ≠ 0) → False := m2y20 (v k 648 2259) (v k 324 1130) (eqAt k 108 2259)

private theorem l1907 (k : Nat) : ((v k 648 2260) = 3) → ((v k 648 2259) ≠ 0) → ((v k 324 1130) ≠ 0) → False := m2y30 (v k 648 2259) (v k 324 1130) (eqAt k 108 2259)

private theorem l1910 (k : Nat) : ((v k 648 2261) = 0) → ((v k 648 2260) = 0) → False := monex00 (v k 648 2260) (eqAt k 108 2260)

private theorem l1926 (k : Nat) : ((v k 648 2262) = 1) → ((v k 648 2261) ≠ 0) → ((v k 324 1131) ≠ 0) → ((v k 216 754) ≠ 0) → False := m23y10 (v k 648 2261) (v k 324 1131) (v k 216 754) (eqAt k 108 2261)

private theorem l1930 (k : Nat) : ((v k 648 2262) = 2) → ((v k 648 2261) ≠ 0) → ((v k 324 1131) ≠ 0) → ((v k 216 754) ≠ 0) → False := m23y20 (v k 648 2261) (v k 324 1131) (v k 216 754) (eqAt k 108 2261)

private theorem l1935 (k : Nat) : ((v k 648 2262) = 3) → ((v k 648 2261) ≠ 0) → ((v k 324 1131) ≠ 0) → ((v k 216 754) ≠ 0) → False := m23y30 (v k 648 2261) (v k 324 1131) (v k 216 754) (eqAt k 108 2261)

private theorem l1939 (k : Nat) : ((v k 648 2268) = 0) → ((v k 324 1134) = 0) → False := m23x01 (v k 648 2267) (v k 324 1134) (v k 216 756) (eqAt k 108 2267)

private theorem l1958 (k : Nat) : ((v k 648 2269) = 1) → ((v k 648 2268) ≠ 0) → False := money10 (v k 648 2268) (eqAt k 108 2268)

private theorem l1960 (k : Nat) : ((v k 648 2269) = 2) → ((v k 648 2268) ≠ 0) → False := money20 (v k 648 2268) (eqAt k 108 2268)

private theorem l1963 (k : Nat) : ((v k 648 2269) = 3) → ((v k 648 2268) ≠ 0) → False := money30 (v k 648 2268) (eqAt k 108 2268)

private theorem l1965 (k : Nat) : ((v k 648 2269) = 3) → ((v k 648 2268) ≠ 2) → False := money32 (v k 648 2268) (eqAt k 108 2268)

private theorem l1966 (k : Nat) : ((v k 648 2270) = 0) → ((v k 648 2269) = 0) → False := m2x00 (v k 648 2269) (v k 324 1135) (eqAt k 108 2269)

private theorem l1967 (k : Nat) : ((v k 648 2270) = 0) → ((v k 324 1135) = 0) → False := m2x01 (v k 648 2269) (v k 324 1135) (eqAt k 108 2269)

private theorem l1981 (k : Nat) : ((v k 648 2271) = 0) → ((v k 216 757) = 0) → False := m3x01 (v k 648 2270) (v k 216 757) (eqAt k 108 2270)

private theorem l1984 (k : Nat) : ((v k 648 2271) = 1) → ((v k 648 2270) ≠ 0) → ((v k 216 757) ≠ 0) → False := m3y10 (v k 648 2270) (v k 216 757) (eqAt k 108 2270)

private theorem l1987 (k : Nat) : ((v k 648 2271) = 2) → ((v k 648 2270) ≠ 0) → ((v k 216 757) ≠ 0) → False := m3y20 (v k 648 2270) (v k 216 757) (eqAt k 108 2270)

private theorem l1991 (k : Nat) : ((v k 648 2271) = 3) → ((v k 648 2270) ≠ 0) → ((v k 216 757) ≠ 0) → False := m3y30 (v k 648 2270) (v k 216 757) (eqAt k 108 2270)

private theorem l1995 (k : Nat) : ((v k 1296 4359) = 0) → ((v k 432 1453) = 0) → False := m3x01 (v k 1296 4358) (v k 432 1453) (eqAt k 216 4358)

private theorem l2012 (k : Nat) : ((v k 1296 4360) = 1) → ((v k 1296 4359) ≠ 0) → ((v k 648 2180) ≠ 0) → False := m2y10 (v k 1296 4359) (v k 648 2180) (eqAt k 216 4359)

private theorem l2015 (k : Nat) : ((v k 1296 4360) = 2) → ((v k 1296 4359) ≠ 0) → ((v k 648 2180) ≠ 0) → False := m2y20 (v k 1296 4359) (v k 648 2180) (eqAt k 216 4359)

private theorem l2019 (k : Nat) : ((v k 1296 4360) = 3) → ((v k 1296 4359) ≠ 0) → ((v k 648 2180) ≠ 0) → False := m2y30 (v k 1296 4359) (v k 648 2180) (eqAt k 216 4359)

private theorem l2022 (k : Nat) : ((v k 1296 4361) = 0) → ((v k 1296 4360) = 0) → False := monex00 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2027 (k : Nat) : ((v k 1296 4361) = 2) → ((v k 1296 4360) ≠ 1) → False := money21 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2029 (k : Nat) : ((v k 1296 4361) = 3) → ((v k 1296 4360) ≠ 0) → False := money30 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2031 (k : Nat) : ((v k 1296 4361) = 3) → ((v k 1296 4360) ≠ 2) → False := money32 (v k 1296 4360) (eqAt k 216 4360)

private theorem l2033 (k : Nat) : ((v k 1296 4362) = 0) → ((v k 648 2181) = 0) → False := m23x01 (v k 1296 4361) (v k 648 2181) (v k 432 1454) (eqAt k 216 4361)

private theorem l2035 (k : Nat) : ((v k 1296 4362) = 1) → ((v k 1296 4361) = 1) → False := m23x10 (v k 1296 4361) (v k 648 2181) (v k 432 1454) (eqAt k 216 4361)

private theorem l2041 (k : Nat) : ((v k 1296 4362) = 2) → ((v k 432 1454) = 2) → False := m23x22 (v k 1296 4361) (v k 648 2181) (v k 432 1454) (eqAt k 216 4361)

private theorem l2051 (k : Nat) : ((v k 1296 4521) = 0) → ((v k 432 1507) = 0) → False := m3x01 (v k 1296 4520) (v k 432 1507) (eqAt k 216 4520)

private theorem l2068 (k : Nat) : ((v k 1296 4522) = 1) → ((v k 1296 4521) ≠ 0) → ((v k 648 2261) ≠ 0) → False := m2y10 (v k 1296 4521) (v k 648 2261) (eqAt k 216 4521)

private theorem l2071 (k : Nat) : ((v k 1296 4522) = 2) → ((v k 1296 4521) ≠ 0) → ((v k 648 2261) ≠ 0) → False := m2y20 (v k 1296 4521) (v k 648 2261) (eqAt k 216 4521)

private theorem l2075 (k : Nat) : ((v k 1296 4522) = 3) → ((v k 1296 4521) ≠ 0) → ((v k 648 2261) ≠ 0) → False := m2y30 (v k 1296 4521) (v k 648 2261) (eqAt k 216 4521)

private theorem l2078 (k : Nat) : ((v k 1296 4523) = 0) → ((v k 1296 4522) = 0) → False := monex00 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2083 (k : Nat) : ((v k 1296 4523) = 2) → ((v k 1296 4522) ≠ 1) → False := money21 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2085 (k : Nat) : ((v k 1296 4523) = 3) → ((v k 1296 4522) ≠ 0) → False := money30 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2087 (k : Nat) : ((v k 1296 4523) = 3) → ((v k 1296 4522) ≠ 2) → False := money32 (v k 1296 4522) (eqAt k 216 4522)

private theorem l2089 (k : Nat) : ((v k 1296 4524) = 0) → ((v k 648 2262) = 0) → False := m23x01 (v k 1296 4523) (v k 648 2262) (v k 432 1508) (eqAt k 216 4523)

private theorem l2091 (k : Nat) : ((v k 1296 4524) = 1) → ((v k 1296 4523) = 1) → False := m23x10 (v k 1296 4523) (v k 648 2262) (v k 432 1508) (eqAt k 216 4523)

private theorem l2097 (k : Nat) : ((v k 1296 4524) = 2) → ((v k 432 1508) = 2) → False := m23x22 (v k 1296 4523) (v k 648 2262) (v k 432 1508) (eqAt k 216 4523)

private theorem l2107 (k : Nat) : ((v k 1296 4539) = 0) → ((v k 432 1513) = 0) → False := m3x01 (v k 1296 4538) (v k 432 1513) (eqAt k 216 4538)

private theorem l2124 (k : Nat) : ((v k 1296 4540) = 1) → ((v k 1296 4539) ≠ 0) → ((v k 648 2270) ≠ 0) → False := m2y10 (v k 1296 4539) (v k 648 2270) (eqAt k 216 4539)

private theorem l2127 (k : Nat) : ((v k 1296 4540) = 2) → ((v k 1296 4539) ≠ 0) → ((v k 648 2270) ≠ 0) → False := m2y20 (v k 1296 4539) (v k 648 2270) (eqAt k 216 4539)

private theorem l2131 (k : Nat) : ((v k 1296 4540) = 3) → ((v k 1296 4539) ≠ 0) → ((v k 648 2270) ≠ 0) → False := m2y30 (v k 1296 4539) (v k 648 2270) (eqAt k 216 4539)

private theorem l2134 (k : Nat) : ((v k 1296 4541) = 0) → ((v k 1296 4540) = 0) → False := monex00 (v k 1296 4540) (eqAt k 216 4540)

private theorem l2139 (k : Nat) : ((v k 1296 4541) = 2) → ((v k 1296 4540) ≠ 1) → False := money21 (v k 1296 4540) (eqAt k 216 4540)

private theorem l2141 (k : Nat) : ((v k 1296 4541) = 3) → ((v k 1296 4540) ≠ 0) → False := money30 (v k 1296 4540) (eqAt k 216 4540)

private theorem l2143 (k : Nat) : ((v k 1296 4541) = 3) → ((v k 1296 4540) ≠ 2) → False := money32 (v k 1296 4540) (eqAt k 216 4540)

private theorem l2145 (k : Nat) : ((v k 1296 4542) = 0) → ((v k 648 2271) = 0) → False := m23x01 (v k 1296 4541) (v k 648 2271) (v k 432 1514) (eqAt k 216 4541)

private theorem l2147 (k : Nat) : ((v k 1296 4542) = 1) → ((v k 1296 4541) = 1) → False := m23x10 (v k 1296 4541) (v k 648 2271) (v k 432 1514) (eqAt k 216 4541)

private theorem l2151 (k : Nat) : ((v k 1296 4542) = 2) → ((v k 1296 4541) = 2) → False := m23x20 (v k 1296 4541) (v k 648 2271) (v k 432 1514) (eqAt k 216 4541)

private theorem l2153 (k : Nat) : ((v k 1296 4542) = 2) → ((v k 432 1514) = 2) → False := m23x22 (v k 1296 4541) (v k 648 2271) (v k 432 1514) (eqAt k 216 4541)

private theorem l2154 (k : Nat) : ((v k 1296 4542) = 2) → ((v k 1296 4541) ≠ 0) → ((v k 648 2271) ≠ 0) → ((v k 432 1514) ≠ 0) → False := m23y20 (v k 1296 4541) (v k 648 2271) (v k 432 1514) (eqAt k 216 4541)

private theorem l2155 (k : Nat) : ((v k 1296 4542) = 2) → ((v k 1296 4541) ≠ 1) → ((v k 648 2271) ≠ 1) → ((v k 432 1514) ≠ 1) → False := m23y21 (v k 1296 4541) (v k 648 2271) (v k 432 1514) (eqAt k 216 4541)

private theorem l2162 (k : Nat) (h : Excluded k) : ((v k 1296 4362) = 3) → False := h.1

private theorem l2163 (k : Nat) (h : Excluded k) : ((v k 1296 4524) = 3) → False := h.2.1

private theorem l2164 (k : Nat) (h : Excluded k) : ((v k 1296 4542) = 3) → False := h.2.2

private theorem l2165 (k : Nat) : ((v k 1296 4541) = 3) → False := by
    intro a0
    have s2141 : (v k 1296 4540) = 0 := Classical.byContradiction (fun hw => l2141 k a0 hw)
    have s2143 : (v k 1296 4540) = 2 := Classical.byContradiction (fun hw => l2143 k a0 hw)
    exact l899 k s2141 s2143

private theorem l2168 (k : Nat) : ((v k 1296 4523) = 3) → False := by
    intro a0
    have s2085 : (v k 1296 4522) = 0 := Classical.byContradiction (fun hw => l2085 k a0 hw)
    have s2087 : (v k 1296 4522) = 2 := Classical.byContradiction (fun hw => l2087 k a0 hw)
    exact l864 k s2085 s2087

private theorem l2171 (k : Nat) : ((v k 1296 4361) = 3) → False := by
    intro a0
    have s2029 : (v k 1296 4360) = 0 := Classical.byContradiction (fun hw => l2029 k a0 hw)
    have s2031 : (v k 1296 4360) = 2 := Classical.byContradiction (fun hw => l2031 k a0 hw)
    exact l829 k s2029 s2031

private theorem l2174 (k : Nat) : ((v k 648 2269) = 3) → False := by
    intro a0
    have s1963 : (v k 648 2268) = 0 := Classical.byContradiction (fun hw => l1963 k a0 hw)
    have s1965 : (v k 648 2268) = 2 := Classical.byContradiction (fun hw => l1965 k a0 hw)
    exact l787 k s1963 s1965

private theorem l2175 (k : Nat) : ((v k 324 1134) ≠ 0) → ((v k 324 1135) ≠ 0) → False := by
    intro a0 a1
    have s1692 : (v k 324 1135) ≠ 1 := (fun hw => l1692 k hw a0)
    have s1694 : (v k 324 1135) ≠ 2 := (fun hw => l1694 k hw a0)
    have s1697 : (v k 324 1135) ≠ 3 := (fun hw => l1697 k hw a0)
    exact l617 k a1 s1692 s1694 s1697

private theorem l2176 (k : Nat) : ((v k 648 2270) = 0) → False := by
    intro a0
    have s2174 : (v k 648 2269) ≠ 3 := (fun hw => l2174 k hw)
    have s1966 : (v k 648 2269) ≠ 0 := (fun hw => l1966 k a0 hw)
    have s1967 : (v k 324 1135) ≠ 0 := (fun hw => l1967 k a0 hw)
    have s2175 : (v k 324 1134) = 0 := Classical.byContradiction (fun hw => l2175 k hw s1967)
    have s1939 : (v k 648 2268) ≠ 0 := (fun hw => l1939 k hw s2175)
    have s1958 : (v k 648 2269) ≠ 1 := (fun hw => l1958 k hw s1939)
    have s1960 : (v k 648 2269) ≠ 2 := (fun hw => l1960 k hw s1939)
    exact l792 k s1966 s1958 s1960 s2174

private theorem l2177 (k : Nat) : ((v k 648 2179) = 3) → False := by
    intro a0
    have s1851 : (v k 648 2178) = 0 := Classical.byContradiction (fun hw => l1851 k a0 hw)
    have s1853 : (v k 648 2178) = 2 := Classical.byContradiction (fun hw => l1853 k a0 hw)
    exact l717 k s1851 s1853

private theorem l2178 (k : Nat) : ((v k 432 1513) = 2) → False := by
    intro a0
    have s1806 : (v k 432 1512) = 0 := Classical.byContradiction (fun hw => l1806 k a0 hw)
    have s1807 : (v k 432 1512) = 1 := Classical.byContradiction (fun hw => l1807 k a0 hw)
    exact l688 k s1806 s1807

private theorem l2179 (k : Nat) : ((v k 432 1513) = 3) → False := by
    intro a0
    have s1809 : (v k 432 1512) = 0 := Classical.byContradiction (fun hw => l1809 k a0 hw)
    have s1811 : (v k 432 1512) = 2 := Classical.byContradiction (fun hw => l1811 k a0 hw)
    exact l689 k s1809 s1811

private theorem l2180 (k : Nat) : ((v k 432 1513) = 1) → ((v k 1296 4541) ≠ 1) → ((v k 1296 4542) = 2) → False := by
    intro a0 a1 a2
    have s2176 : (v k 648 2270) ≠ 0 := (fun hw => l2176 k hw)
    have s2178 : (v k 432 1513) ≠ 2 := (fun hw => l2178 k hw)
    have s2153 : (v k 432 1514) ≠ 2 := (fun hw => l2153 k a2 hw)
    have s1804 : (v k 432 1512) = 0 := Classical.byContradiction (fun hw => l1804 k a0 hw)
    have s1814 : (v k 432 1514) ≠ 1 := (fun hw => l1814 k hw a0)
    have s1785 : (v k 216 756) ≠ 0 := (fun hw => l1785 k s1804 hw)
    have s2155 : (v k 648 2271) = 1 := Classical.byContradiction (fun hw => l2155 k a2 a1 hw s1814)
    have s1628 : (v k 216 757) ≠ 2 := (fun hw => l1628 k hw s1785)
    have s1984 : (v k 216 757) = 0 := Classical.byContradiction (fun hw => l1984 k s2155 s2176 hw)
    have s1825 : (v k 432 1514) ≠ 3 := (fun hw => l1825 k hw s2178 s1628)
    have s1813 : (v k 432 1514) ≠ 0 := (fun hw => l1813 k hw s1984)
    exact l701 k s1813 s1814 s2153 s1825

private theorem l2181 (k : Nat) : ((v k 1296 4541) ≠ 1) → ((v k 1296 4542) = 2) → False := by
    intro a0 a1
    have s2165 : (v k 1296 4541) ≠ 3 := (fun hw => l2165 k hw)
    have s2178 : (v k 432 1513) ≠ 2 := (fun hw => l2178 k hw)
    have s2179 : (v k 432 1513) ≠ 3 := (fun hw => l2179 k hw)
    have s2176 : (v k 648 2270) ≠ 0 := (fun hw => l2176 k hw)
    have s2151 : (v k 1296 4541) ≠ 2 := (fun hw => l2151 k a1 hw)
    have s904 : (v k 1296 4541) = 0 := Classical.byContradiction (fun hw => l904 k hw a0 s2151 s2165)
    have s2134 : (v k 1296 4540) ≠ 0 := (fun hw => l2134 k s904 hw)
    have s2180 : (v k 432 1513) ≠ 1 := (fun hw => l2180 k hw a0 a1)
    have s694 : (v k 432 1513) = 0 := Classical.byContradiction (fun hw => l694 k hw s2180 s2178 s2179)
    have s2107 : (v k 1296 4539) ≠ 0 := (fun hw => l2107 k hw s694)
    have s2124 : (v k 1296 4540) ≠ 1 := (fun hw => l2124 k hw s2107 s2176)
    have s2127 : (v k 1296 4540) ≠ 2 := (fun hw => l2127 k hw s2107 s2176)
    have s897 : (v k 1296 4540) = 3 := Classical.byContradiction (fun hw => l897 k s2134 s2124 s2127 hw)
    exact l2131 k s897 s2107 s2176

private theorem l2183 (k : Nat) : ((v k 216 757) = 2) → False := by
    intro a0
    have s1628 : (v k 216 756) = 0 := Classical.byContradiction (fun hw => l1628 k a0 hw)
    have s1629 : (v k 216 756) = 1 := Classical.byContradiction (fun hw => l1629 k a0 hw)
    exact l548 k s1628 s1629

private theorem l2184 (k : Nat) : ((v k 216 757) = 3) → False := by
    intro a0
    have s1631 : (v k 216 756) = 0 := Classical.byContradiction (fun hw => l1631 k a0 hw)
    have s1633 : (v k 216 756) = 2 := Classical.byContradiction (fun hw => l1633 k a0 hw)
    exact l549 k s1631 s1633

private theorem l2185 (k : Nat) : ((v k 432 1514) = 3) → False := by
    intro a0
    have s2183 : (v k 216 757) ≠ 2 := (fun hw => l2183 k hw)
    have s2178 : (v k 432 1513) ≠ 2 := (fun hw => l2178 k hw)
    exact l1825 k a0 s2178 s2183

private theorem l2186 (k : Nat) : ((v k 432 1514) ≠ 0) → ((v k 1296 4542) = 2) → False := by
    intro a0 a1
    have s2185 : (v k 432 1514) ≠ 3 := (fun hw => l2185 k hw)
    have s2183 : (v k 216 757) ≠ 2 := (fun hw => l2183 k hw)
    have s2184 : (v k 216 757) ≠ 3 := (fun hw => l2184 k hw)
    have s2181 : (v k 1296 4541) = 1 := Classical.byContradiction (fun hw => l2181 k hw a1)
    have s905 : (v k 1296 4541) ≠ 0 := (fun hw => l905 k hw s2181)
    have s2153 : (v k 432 1514) ≠ 2 := (fun hw => l2153 k a1 hw)
    have s2154 : (v k 648 2271) = 0 := Classical.byContradiction (fun hw => l2154 k a1 s905 hw a0)
    have s701 : (v k 432 1514) = 1 := Classical.byContradiction (fun hw => l701 k a0 hw s2153 s2185)
    have s1981 : (v k 216 757) ≠ 0 := (fun hw => l1981 k s2154 hw)
    have s1815 : (v k 216 757) ≠ 1 := (fun hw => l1815 k s701 hw)
    exact l554 k s1981 s1815 s2183 s2184

private theorem l2187 (k : Nat) : ((v k 432 1514) = 0) → False := by
    intro a0
    have s2178 : (v k 432 1513) ≠ 2 := (fun hw => l2178 k hw)
    have s2179 : (v k 432 1513) ≠ 3 := (fun hw => l2179 k hw)
    have s2183 : (v k 216 757) ≠ 2 := (fun hw => l2183 k hw)
    have s2184 : (v k 216 757) ≠ 3 := (fun hw => l2184 k hw)
    have s1812 : (v k 432 1513) ≠ 0 := (fun hw => l1812 k a0 hw)
    have s1813 : (v k 216 757) ≠ 0 := (fun hw => l1813 k a0 hw)
    have s694 : (v k 432 1513) = 1 := Classical.byContradiction (fun hw => l694 k s1812 hw s2178 s2179)
    have s554 : (v k 216 757) = 1 := Classical.byContradiction (fun hw => l554 k s1813 hw s2183 s2184)
    have s1804 : (v k 432 1512) = 0 := Classical.byContradiction (fun hw => l1804 k s694 hw)
    have s1626 : (v k 216 756) = 0 := Classical.byContradiction (fun hw => l1626 k s554 hw)
    exact l1785 k s1804 s1626

private theorem l2188 (k : Nat) : ((v k 1296 4542) = 2) → False := by
    intro a0
    have s2187 : (v k 432 1514) ≠ 0 := (fun hw => l2187 k hw)
    exact l2186 k s2187 a0

private theorem l2190 (k : Nat) : ((v k 432 1453) = 2) → False := by
    intro a0
    have s1722 : (v k 432 1452) = 0 := Classical.byContradiction (fun hw => l1722 k a0 hw)
    have s1723 : (v k 432 1452) = 1 := Classical.byContradiction (fun hw => l1723 k a0 hw)
    exact l632 k s1722 s1723

private theorem l2191 (k : Nat) : ((v k 432 1453) = 3) → False := by
    intro a0
    have s1725 : (v k 432 1452) = 0 := Classical.byContradiction (fun hw => l1725 k a0 hw)
    have s1727 : (v k 432 1452) = 2 := Classical.byContradiction (fun hw => l1727 k a0 hw)
    exact l633 k s1725 s1727

private theorem l2192 (k : Nat) : ((v k 324 1129) = 2) → False := by
    intro a0
    have s1656 : (v k 324 1128) = 0 := Classical.byContradiction (fun hw => l1656 k a0 hw)
    have s1657 : (v k 324 1128) = 1 := Classical.byContradiction (fun hw => l1657 k a0 hw)
    exact l583 k s1656 s1657

private theorem l2193 (k : Nat) : ((v k 162 565) = 2) → False := by
    intro a0
    have s1454 : (v k 162 564) = 0 := Classical.byContradiction (fun hw => l1454 k a0 hw)
    have s1455 : (v k 162 564) = 1 := Classical.byContradiction (fun hw => l1455 k a0 hw)
    exact l443 k s1454 s1455

private theorem l2196 (k : Nat) : ((v k 216 725) = 3) → False := by
    intro a0
    have s1495 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l1495 k a0 hw)
    have s1497 : (v k 216 724) = 2 := Classical.byContradiction (fun hw => l1497 k a0 hw)
    exact l472 k s1495 s1497

private theorem l2198 (k : Nat) : ((v k 108 373) = 2) → False := by
    intro a0
    have s1374 : (v k 108 372) = 0 := Classical.byContradiction (fun hw => l1374 k a0 hw)
    have s1375 : (v k 108 372) = 1 := Classical.byContradiction (fun hw => l1375 k a0 hw)
    exact l373 k s1374 s1375

private theorem l2199 (k : Nat) : ((v k 54 187) = 2) → False := by
    intro a0
    have s1140 : (v k 54 186) = 0 := Classical.byContradiction (fun hw => l1140 k a0 hw)
    have s1141 : (v k 54 186) = 1 := Classical.byContradiction (fun hw => l1141 k a0 hw)
    exact l226 k s1140 s1141

private theorem l2201 (k : Nat) : ((v k 36 124) ≠ 1) → ((v k 36 125) ≠ 1) → ((v k 36 125) ≠ 0) → False := by
    intro a0 a1 a2
    have s1103 : (v k 36 125) ≠ 2 := (fun hw => l1103 k hw a0)
    have s1106 : (v k 36 125) ≠ 3 := (fun hw => l1106 k hw a0)
    exact l190 k a2 a1 s1103 s1106

private theorem l2202 (k : Nat) : ((v k 36 125) ≠ 1) → ((v k 36 125) ≠ 0) → False := by
    intro a0 a1
    have s2201 : (v k 36 124) = 1 := Classical.byContradiction (fun hw => l2201 k hw a0 a1)
    have s184 : (v k 36 124) ≠ 0 := (fun hw => l184 k hw s2201)
    have s1102 : (v k 36 125) ≠ 2 := (fun hw => l1102 k hw s184)
    have s1105 : (v k 36 125) ≠ 3 := (fun hw => l1105 k hw s184)
    exact l190 k a1 a0 s1102 s1105

private theorem l2204 (k : Nat) : ((v k 54 187) = 3) → False := by
    intro a0
    have s1143 : (v k 54 186) = 0 := Classical.byContradiction (fun hw => l1143 k a0 hw)
    have s1145 : (v k 54 186) = 2 := Classical.byContradiction (fun hw => l1145 k a0 hw)
    exact l227 k s1143 s1145

private theorem l2205 (k : Nat) : ((v k 36 125) ≠ 1) → ((v k 108 375) ≠ 3) → ((v k 108 376) = 1) → False := by
    intro a0 a1 a2
    have s2204 : (v k 54 187) ≠ 3 := (fun hw => l2204 k hw)
    have s2199 : (v k 54 187) ≠ 2 := (fun hw => l2199 k hw)
    have s1410 : (v k 108 375) ≠ 1 := (fun hw => l1410 k a2 hw)
    have s2202 : (v k 36 125) = 0 := Classical.byContradiction (fun hw => l2202 k a0 hw)
    have s1395 : (v k 108 375) ≠ 0 := (fun hw => l1395 k hw s2202)
    have s1412 : (v k 54 188) = 0 := Classical.byContradiction (fun hw => l1412 k a2 s1395 hw)
    have s393 : (v k 108 375) = 2 := Classical.byContradiction (fun hw => l393 k s1395 s1410 hw a1)
    have s1146 : (v k 54 187) ≠ 0 := (fun hw => l1146 k s1412 hw)
    have s1402 : (v k 108 374) = 1 := Classical.byContradiction (fun hw => l1402 k s393 hw a0)
    have s232 : (v k 54 187) = 1 := Classical.byContradiction (fun hw => l232 k s1146 hw s2199 s2204)
    exact l1383 k s1402 s232

private theorem l2207 (k : Nat) : ((v k 36 121) = 2) → False := by
    intro a0
    have s1064 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l1064 k a0 hw)
    have s1065 : (v k 36 120) = 1 := Classical.byContradiction (fun hw => l1065 k a0 hw)
    exact l156 k s1064 s1065

private theorem l2208 (k : Nat) : ((v k 108 361) = 3) → False := by
    intro a0
    have s1321 : (v k 108 360) = 0 := Classical.byContradiction (fun hw => l1321 k a0 hw)
    have s1323 : (v k 108 360) = 2 := Classical.byContradiction (fun hw => l1323 k a0 hw)
    exact l339 k s1321 s1323

private theorem l2209 (k : Nat) : ((v k 72 240) ≠ 0) → ((v k 72 241) ≠ 0) → False := by
    intro a0 a1
    have s1218 : (v k 72 241) ≠ 1 := (fun hw => l1218 k hw a0)
    have s1220 : (v k 72 241) ≠ 2 := (fun hw => l1220 k hw a0)
    have s1223 : (v k 72 241) ≠ 3 := (fun hw => l1223 k hw a0)
    exact l281 k a1 s1218 s1220 s1223

private theorem l2211 (k : Nat) : ((v k 72 239) = 3) → False := by
    intro a0
    have s1195 : (v k 72 238) = 0 := Classical.byContradiction (fun hw => l1195 k a0 hw)
    have s1197 : (v k 72 238) = 2 := Classical.byContradiction (fun hw => l1197 k a0 hw)
    exact l262 k s1195 s1197

private theorem l2213 (k : Nat) : ((v k 24 82) ≠ 0) → ((v k 24 83) ≠ 0) → False := by
    intro a0 a1
    have s982 : (v k 24 83) ≠ 1 := (fun hw => l982 k hw a0)
    have s984 : (v k 24 83) ≠ 2 := (fun hw => l984 k hw a0)
    have s987 : (v k 24 83) ≠ 3 := (fun hw => l987 k hw a0)
    exact l92 k a1 s982 s984 s987

private theorem l2214 (k : Nat) : ((v k 36 119) = 3) → False := by
    intro a0
    have s1039 : (v k 36 118) = 0 := Classical.byContradiction (fun hw => l1039 k a0 hw)
    have s1041 : (v k 36 118) = 2 := Classical.byContradiction (fun hw => l1041 k a0 hw)
    exact l143 k s1039 s1041

private theorem l2215 (k : Nat) : ((v k 36 119) = 2) → False := by
    intro a0
    have s1036 : (v k 36 118) = 0 := Classical.byContradiction (fun hw => l1036 k a0 hw)
    have s1037 : (v k 36 118) = 1 := Classical.byContradiction (fun hw => l1037 k a0 hw)
    exact l142 k s1036 s1037

private theorem l2216 (k : Nat) : ((v k 72 238) ≠ 0) → ((v k 72 239) ≠ 0) → False := by
    intro a0 a1
    have s2211 : (v k 72 239) ≠ 3 := (fun hw => l2211 k hw)
    have s1190 : (v k 72 239) ≠ 1 := (fun hw => l1190 k hw a0)
    have s1192 : (v k 72 239) ≠ 2 := (fun hw => l1192 k hw a0)
    exact l267 k a1 s1190 s1192 s2211

private theorem l2217 (k : Nat) : ((v k 36 117) = 3) → ((v k 12 39) ≠ 0) → False := by
    intro a0 a1
    have s1015 : (v k 36 116) = 0 := Classical.byContradiction (fun hw => l1015 k a0 hw a1)
    have s128 : (v k 36 116) ≠ 1 := (fun hw => l128 k s1015 hw)
    have s129 : (v k 36 116) ≠ 2 := (fun hw => l129 k s1015 hw)
    have s1016 : (v k 12 39) = 1 := Classical.byContradiction (fun hw => l1016 k a0 s128 hw)
    have s1017 : (v k 12 39) = 2 := Classical.byContradiction (fun hw => l1017 k a0 s129 hw)
    exact l19 k s1016 s1017

private theorem l2218 (k : Nat) : ((v k 18 58) ≠ 0) → ((v k 18 59) ≠ 0) → False := by
    intro a0 a1
    have s944 : (v k 18 59) ≠ 1 := (fun hw => l944 k hw a0)
    have s946 : (v k 18 59) ≠ 2 := (fun hw => l946 k hw a0)
    have s949 : (v k 18 59) ≠ 3 := (fun hw => l949 k hw a0)
    exact l43 k a1 s944 s946 s949

private theorem l2219 (k : Nat) : ((v k 12 39) ≠ 0) → ((v k 36 118) = 0) → False := by
    intro a0 a1
    have s1019 : (v k 18 59) ≠ 0 := (fun hw => l1019 k a1 hw)
    have s2218 : (v k 18 58) = 0 := Classical.byContradiction (fun hw => l2218 k hw s1019)
    have s991 : (v k 36 116) ≠ 0 := (fun hw => l991 k hw s2218)
    have s1018 : (v k 36 117) ≠ 0 := (fun hw => l1018 k a1 hw)
    have s2217 : (v k 36 117) ≠ 3 := (fun hw => l2217 k hw a0)
    have s1008 : (v k 36 117) ≠ 1 := (fun hw => l1008 k hw s991 a0)
    have s1011 : (v k 36 117) ≠ 2 := (fun hw => l1011 k hw s991 a0)
    exact l134 k s1018 s1008 s1011 s2217

private theorem l2220 (k : Nat) : ((v k 12 40) ≠ 0) → ((v k 12 41) ≠ 0) → False := by
    intro a0 a1
    have s934 : (v k 12 41) ≠ 1 := (fun hw => l934 k hw a0)
    have s939 : (v k 12 41) ≠ 3 := (fun hw => l939 k hw a0)
    have s29 : (v k 12 41) = 2 := Classical.byContradiction (fun hw => l29 k a1 s934 hw s939)
    exact l936 k s29 a0

private theorem l2221 (k : Nat) : ((v k 12 40) = 0) → ((v k 72 242) ≠ 1) → False := by
    intro a0 a1
    have s2207 : (v k 36 121) ≠ 2 := (fun hw => l2207 k hw)
    have s2214 : (v k 36 119) ≠ 3 := (fun hw => l2214 k hw)
    have s2215 : (v k 36 119) ≠ 2 := (fun hw => l2215 k hw)
    have s918 : (v k 12 39) ≠ 0 := (fun hw => l918 k a0 hw)
    have s1044 : (v k 36 120) ≠ 0 := (fun hw => l1044 k hw a0)
    have s2219 : (v k 36 118) ≠ 0 := (fun hw => l2219 k s918 hw)
    have s1062 : (v k 36 121) ≠ 1 := (fun hw => l1062 k hw s1044)
    have s1067 : (v k 36 121) ≠ 3 := (fun hw => l1067 k hw s1044)
    have s1034 : (v k 36 119) ≠ 1 := (fun hw => l1034 k hw s2219)
    have s162 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l162 k hw s1062 s2207 s1067)
    have s148 : (v k 36 119) = 0 := Classical.byContradiction (fun hw => l148 k hw s1034 s2215 s2214)
    have s1227 : (v k 72 242) ≠ 0 := (fun hw => l1227 k hw s162)
    have s1175 : (v k 72 238) ≠ 0 := (fun hw => l1175 k hw s148)
    have s2216 : (v k 72 239) = 0 := Classical.byContradiction (fun hw => l2216 k s1175 hw)
    have s1198 : (v k 72 240) ≠ 0 := (fun hw => l1198 k hw s2216)
    have s1218 : (v k 72 241) ≠ 1 := (fun hw => l1218 k hw s1198)
    have s1234 : (v k 72 242) ≠ 2 := (fun hw => l1234 k hw s1218 s1062)
    have s1238 : (v k 72 242) ≠ 3 := (fun hw => l1238 k hw s1218 s1062)
    exact l288 k s1227 a1 s1234 s1238

private theorem l2222 (k : Nat) : ((v k 36 119) = 0) → ((v k 72 242) ≠ 1) → False := by
    intro a0 a1
    have s2207 : (v k 36 121) ≠ 2 := (fun hw => l2207 k hw)
    have s1042 : (v k 36 120) ≠ 0 := (fun hw => l1042 k hw a0)
    have s1175 : (v k 72 238) ≠ 0 := (fun hw => l1175 k hw a0)
    have s1062 : (v k 36 121) ≠ 1 := (fun hw => l1062 k hw s1042)
    have s1067 : (v k 36 121) ≠ 3 := (fun hw => l1067 k hw s1042)
    have s2216 : (v k 72 239) = 0 := Classical.byContradiction (fun hw => l2216 k s1175 hw)
    have s162 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l162 k hw s1062 s2207 s1067)
    have s1198 : (v k 72 240) ≠ 0 := (fun hw => l1198 k hw s2216)
    have s1227 : (v k 72 242) ≠ 0 := (fun hw => l1227 k hw s162)
    have s1218 : (v k 72 241) ≠ 1 := (fun hw => l1218 k hw s1198)
    have s1234 : (v k 72 242) ≠ 2 := (fun hw => l1234 k hw s1218 s1062)
    have s1238 : (v k 72 242) ≠ 3 := (fun hw => l1238 k hw s1218 s1062)
    exact l288 k s1227 a1 s1234 s1238

private theorem l2223 (k : Nat) : ((v k 72 240) ≠ 0) → ((v k 216 726) = 1) → False := by
    intro a0 a1
    have s2207 : (v k 36 121) ≠ 2 := (fun hw => l2207 k hw)
    have s2208 : (v k 108 361) ≠ 3 := (fun hw => l2208 k hw)
    have s2196 : (v k 216 725) ≠ 3 := (fun hw => l2196 k hw)
    have s1503 : (v k 72 242) ≠ 1 := (fun hw => l1503 k a1 hw)
    have s1501 : (v k 216 725) ≠ 1 := (fun hw => l1501 k a1 hw)
    have s1218 : (v k 72 241) ≠ 1 := (fun hw => l1218 k hw a0)
    have s1220 : (v k 72 241) ≠ 2 := (fun hw => l1220 k hw a0)
    have s2209 : (v k 72 241) = 0 := Classical.byContradiction (fun hw => l2209 k a0 hw)
    have s1239 : (v k 72 242) ≠ 3 := (fun hw => l1239 k hw s1220 s2207)
    have s1226 : (v k 72 242) ≠ 0 := (fun hw => l1226 k hw s2209)
    have s1461 : (v k 216 723) ≠ 0 := (fun hw => l1461 k hw s2209)
    have s288 : (v k 72 242) = 2 := Classical.byContradiction (fun hw => l288 k s1226 s1503 hw s1239)
    have s1234 : (v k 36 121) = 1 := Classical.byContradiction (fun hw => l1234 k s288 s1218 hw)
    have s1062 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l1062 k s1234 hw)
    have s1298 : (v k 108 360) ≠ 0 := (fun hw => l1298 k hw s1062)
    have s1316 : (v k 108 361) ≠ 1 := (fun hw => l1316 k hw s1298)
    have s1318 : (v k 108 361) ≠ 2 := (fun hw => l1318 k hw s1298)
    have s344 : (v k 108 361) = 0 := Classical.byContradiction (fun hw => l344 k hw s1316 s1318 s2208)
    have s1324 : (v k 108 362) ≠ 0 := (fun hw => l1324 k hw s344)
    have s1478 : (v k 216 724) ≠ 1 := (fun hw => l1478 k hw s1461 s1324)
    have s1481 : (v k 216 724) ≠ 2 := (fun hw => l1481 k hw s1461 s1324)
    have s1485 : (v k 216 724) ≠ 3 := (fun hw => l1485 k hw s1461 s1324)
    have s1493 : (v k 216 725) ≠ 2 := (fun hw => l1493 k hw s1478)
    have s470 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l470 k hw s1478 s1481 s1485)
    have s477 : (v k 216 725) = 0 := Classical.byContradiction (fun hw => l477 k hw s1501 s1493 s2196)
    exact l1488 k s477 s470

private theorem l2224 (k : Nat) : ((v k 108 362) ≠ 0) → ((v k 216 724) ≠ 2) → ((v k 216 723) ≠ 0) → ((v k 216 724) ≠ 0) → False := by
    intro a0 a1 a2 a3
    have s1478 : (v k 216 724) ≠ 1 := (fun hw => l1478 k hw a2 a0)
    have s1485 : (v k 216 724) ≠ 3 := (fun hw => l1485 k hw a2 a0)
    exact l470 k a3 s1478 a1 s1485

private theorem l2225 (k : Nat) : ((v k 108 362) ≠ 1) → ((v k 216 726) = 1) → False := by
    intro a0 a1
    have s2207 : (v k 36 121) ≠ 2 := (fun hw => l2207 k hw)
    have s2215 : (v k 36 119) ≠ 2 := (fun hw => l2215 k hw)
    have s2214 : (v k 36 119) ≠ 3 := (fun hw => l2214 k hw)
    have s1503 : (v k 72 242) ≠ 1 := (fun hw => l1503 k a1 hw)
    have s2222 : (v k 36 119) ≠ 0 := (fun hw => l2222 k hw s1503)
    have s148 : (v k 36 119) = 1 := Classical.byContradiction (fun hw => l148 k s2222 hw s2215 s2214)
    have s1045 : (v k 36 120) ≠ 1 := (fun hw => l1045 k hw s148)
    have s1068 : (v k 36 121) ≠ 3 := (fun hw => l1068 k hw s1045)
    have s2223 : (v k 72 240) = 0 := Classical.byContradiction (fun hw => l2223 k hw a1)
    have s1199 : (v k 36 120) ≠ 0 := (fun hw => l1199 k s2223 hw)
    have s1062 : (v k 36 121) ≠ 1 := (fun hw => l1062 k hw s1199)
    have s162 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l162 k hw s1062 s2207 s1068)
    have s1339 : (v k 108 363) ≠ 0 := (fun hw => l1339 k hw s162)
    have s1502 : (v k 108 363) ≠ 1 := (fun hw => l1502 k a1 hw)
    have s1346 : (v k 108 363) ≠ 2 := (fun hw => l1346 k hw a0 s1062)
    have s1350 : (v k 108 363) ≠ 3 := (fun hw => l1350 k hw a0 s1062)
    exact l358 k s1339 s1502 s1346 s1350

private theorem l2226 (k : Nat) : ((v k 216 723) ≠ 0) → ((v k 216 726) = 1) → False := by
    intro a0 a1
    have s2207 : (v k 36 121) ≠ 2 := (fun hw => l2207 k hw)
    have s2215 : (v k 36 119) ≠ 2 := (fun hw => l2215 k hw)
    have s2214 : (v k 36 119) ≠ 3 := (fun hw => l2214 k hw)
    have s2225 : (v k 108 362) = 1 := Classical.byContradiction (fun hw => l2225 k hw a1)
    have s352 : (v k 108 362) ≠ 0 := (fun hw => l352 k hw s2225)
    have s1503 : (v k 72 242) ≠ 1 := (fun hw => l1503 k a1 hw)
    have s2222 : (v k 36 119) ≠ 0 := (fun hw => l2222 k hw s1503)
    have s148 : (v k 36 119) = 1 := Classical.byContradiction (fun hw => l148 k s2222 hw s2215 s2214)
    have s1045 : (v k 36 120) ≠ 1 := (fun hw => l1045 k hw s148)
    have s1068 : (v k 36 121) ≠ 3 := (fun hw => l1068 k hw s1045)
    have s2223 : (v k 72 240) = 0 := Classical.byContradiction (fun hw => l2223 k hw a1)
    have s1199 : (v k 36 120) ≠ 0 := (fun hw => l1199 k s2223 hw)
    have s1062 : (v k 36 121) ≠ 1 := (fun hw => l1062 k hw s1199)
    have s162 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l162 k hw s1062 s2207 s1068)
    have s1227 : (v k 72 242) ≠ 0 := (fun hw => l1227 k hw s162)
    have s1339 : (v k 108 363) ≠ 0 := (fun hw => l1339 k hw s162)
    have s1504 : (v k 216 725) = 0 := Classical.byContradiction (fun hw => l1504 k a1 hw s1339 s1227)
    have s1488 : (v k 216 724) ≠ 0 := (fun hw => l1488 k s1504 hw)
    have s1481 : (v k 216 724) ≠ 2 := (fun hw => l1481 k hw a0 s352)
    exact l2224 k s352 s1481 a0 s1488

private theorem l2228 (k : Nat) : ((v k 36 125) = 1) → ((v k 72 249) ≠ 0) → ((v k 72 250) ≠ 0) → False := by
    intro a0 a1 a2
    have s191 : (v k 36 125) ≠ 0 := (fun hw => l191 k hw a0)
    have s1257 : (v k 72 250) ≠ 1 := (fun hw => l1257 k hw a0)
    have s1265 : (v k 72 250) ≠ 3 := (fun hw => l1265 k hw a1 s191)
    have s1261 : (v k 72 250) ≠ 2 := (fun hw => l1261 k hw a1 s191)
    exact l309 k a2 s1257 s1261 s1265

private theorem l2229 (k : Nat) : ((v k 36 125) ≠ 1) → ((v k 108 376) = 1) → False := by
    intro a0 a1
    have s2202 : (v k 36 125) = 0 := Classical.byContradiction (fun hw => l2202 k a0 hw)
    have s2205 : (v k 108 375) = 3 := Classical.byContradiction (fun hw => l2205 k a0 hw a1)
    have s192 : (v k 36 125) ≠ 2 := (fun hw => l192 k s2202 hw)
    have s1406 : (v k 108 374) = 1 := Classical.byContradiction (fun hw => l1406 k s2205 hw a0)
    have s1407 : (v k 108 374) = 2 := Classical.byContradiction (fun hw => l1407 k s2205 hw s192)
    exact l390 k s1406 s1407

private theorem l2230 (k : Nat) : ((v k 216 726) = 3) → ((v k 12 40) = 0) → False := by
    intro a0 a1
    have s2207 : (v k 36 121) ≠ 2 := (fun hw => l2207 k hw)
    have s2215 : (v k 36 119) ≠ 2 := (fun hw => l2215 k hw)
    have s2214 : (v k 36 119) ≠ 3 := (fun hw => l2214 k hw)
    have s918 : (v k 12 39) ≠ 0 := (fun hw => l918 k a1 hw)
    have s2219 : (v k 36 118) ≠ 0 := (fun hw => l2219 k s918 hw)
    have s1034 : (v k 36 119) ≠ 1 := (fun hw => l1034 k hw s2219)
    have s148 : (v k 36 119) = 0 := Classical.byContradiction (fun hw => l148 k hw s1034 s2215 s2214)
    have s1175 : (v k 72 238) ≠ 0 := (fun hw => l1175 k hw s148)
    have s2216 : (v k 72 239) = 0 := Classical.byContradiction (fun hw => l2216 k s1175 hw)
    have s1198 : (v k 72 240) ≠ 0 := (fun hw => l1198 k hw s2216)
    have s2209 : (v k 72 241) = 0 := Classical.byContradiction (fun hw => l2209 k s1198 hw)
    have s1461 : (v k 216 723) ≠ 0 := (fun hw => l1461 k hw s2209)
    have s1044 : (v k 36 120) ≠ 0 := (fun hw => l1044 k hw a1)
    have s1067 : (v k 36 121) ≠ 3 := (fun hw => l1067 k hw s1044)
    have s1062 : (v k 36 121) ≠ 1 := (fun hw => l1062 k hw s1044)
    have s162 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l162 k hw s1062 s2207 s1067)
    have s1339 : (v k 108 363) ≠ 0 := (fun hw => l1339 k hw s162)
    have s2221 : (v k 72 242) = 1 := Classical.byContradiction (fun hw => l2221 k a1 hw)
    have s292 : (v k 72 242) ≠ 2 := (fun hw => l292 k s2221 hw)
    have s289 : (v k 72 242) ≠ 0 := (fun hw => l289 k hw s2221)
    have s1513 : (v k 216 725) = 0 := Classical.byContradiction (fun hw => l1513 k a0 hw s1339 s289)
    have s479 : (v k 216 725) ≠ 2 := (fun hw => l479 k s1513 hw)
    have s1488 : (v k 216 724) ≠ 0 := (fun hw => l1488 k s1513 hw)
    have s1515 : (v k 108 363) = 2 := Classical.byContradiction (fun hw => l1515 k a0 s479 hw s292)
    have s1346 : (v k 108 362) = 1 := Classical.byContradiction (fun hw => l1346 k s1515 hw s1062)
    have s352 : (v k 108 362) ≠ 0 := (fun hw => l352 k hw s1346)
    have s1481 : (v k 216 724) ≠ 2 := (fun hw => l1481 k hw s1461 s352)
    exact l2224 k s352 s1481 s1461 s1488

private theorem l2231 (k : Nat) : ((v k 108 362) ≠ 0) → ((v k 216 724) ≠ 0) → ((v k 216 723) ≠ 0) → False := by
    intro a0 a1 a2
    have s1481 : (v k 216 724) ≠ 2 := (fun hw => l1481 k hw a2 a0)
    exact l2224 k a0 s1481 a2 a1

private theorem l2232 (k : Nat) : ((v k 54 180) ≠ 0) → ((v k 54 181) ≠ 0) → False := by
    intro a0 a1
    have s1110 : (v k 54 181) ≠ 1 := (fun hw => l1110 k hw a0)
    have s1112 : (v k 54 181) ≠ 2 := (fun hw => l1112 k hw a0)
    have s1115 : (v k 54 181) ≠ 3 := (fun hw => l1115 k hw a0)
    exact l211 k a1 s1110 s1112 s1115

private theorem l2233 (k : Nat) : ((v k 108 362) = 0) → False := by
    intro a0
    have s2208 : (v k 108 361) ≠ 3 := (fun hw => l2208 k hw)
    have s1324 : (v k 108 361) ≠ 0 := (fun hw => l1324 k a0 hw)
    have s1325 : (v k 54 181) ≠ 0 := (fun hw => l1325 k a0 hw)
    have s2232 : (v k 54 180) = 0 := Classical.byContradiction (fun hw => l2232 k hw s1325)
    have s1297 : (v k 108 360) ≠ 0 := (fun hw => l1297 k hw s2232)
    have s1316 : (v k 108 361) ≠ 1 := (fun hw => l1316 k hw s1297)
    have s1318 : (v k 108 361) ≠ 2 := (fun hw => l1318 k hw s1297)
    exact l344 k s1324 s1316 s1318 s2208

private theorem l2234 (k : Nat) : ((v k 36 121) = 3) → False := by
    intro a0
    have s1067 : (v k 36 120) = 0 := Classical.byContradiction (fun hw => l1067 k a0 hw)
    have s1069 : (v k 36 120) = 2 := Classical.byContradiction (fun hw => l1069 k a0 hw)
    exact l157 k s1067 s1069

private theorem l2237 (k : Nat) : ((v k 324 1130) ≠ 0) → ((v k 648 2260) ≠ 0) → ((v k 648 2259) ≠ 0) → False := by
    intro a0 a1 a2
    have s1900 : (v k 648 2260) ≠ 1 := (fun hw => l1900 k hw a2 a0)
    have s1903 : (v k 648 2260) ≠ 2 := (fun hw => l1903 k hw a2 a0)
    have s1907 : (v k 648 2260) ≠ 3 := (fun hw => l1907 k hw a2 a0)
    exact l757 k a1 s1900 s1903 s1907

private theorem l2238 (k : Nat) : ((v k 324 1130) = 0) → ((v k 324 1129) ≠ 3) → False := by
    intro a0 a1
    have s2192 : (v k 324 1129) ≠ 2 := (fun hw => l2192 k hw)
    have s2193 : (v k 162 565) ≠ 2 := (fun hw => l2193 k hw)
    have s1662 : (v k 324 1129) ≠ 0 := (fun hw => l1662 k a0 hw)
    have s1663 : (v k 162 565) ≠ 0 := (fun hw => l1663 k a0 hw)
    have s589 : (v k 324 1129) = 1 := Classical.byContradiction (fun hw => l589 k s1662 hw s2192 a1)
    have s1654 : (v k 324 1128) = 0 := Classical.byContradiction (fun hw => l1654 k s589 hw)
    have s1635 : (v k 162 564) ≠ 0 := (fun hw => l1635 k s1654 hw)
    have s1452 : (v k 162 565) ≠ 1 := (fun hw => l1452 k hw s1635)
    have s1457 : (v k 162 565) ≠ 3 := (fun hw => l1457 k hw s1635)
    exact l449 k s1663 s1452 s2193 s1457

private theorem l2239 (k : Nat) (h : Excluded k) : ((v k 648 2261) ≠ 0) → ((v k 1296 4524) ≠ 2) → ((v k 648 2262) ≠ 1) → ((v k 1296 4521) ≠ 0) → ((v k 324 1131) ≠ 0) → ((v k 216 754) ≠ 0) → False := by
    intro a0 a1 a2 a3 a4 a5
    have s2163 : (v k 1296 4524) ≠ 3 := (fun hw => l2163 k h hw)
    have s2168 : (v k 1296 4523) ≠ 3 := (fun hw => l2168 k hw)
    have s2071 : (v k 1296 4522) ≠ 2 := (fun hw => l2071 k hw a3 a0)
    have s1930 : (v k 648 2262) ≠ 2 := (fun hw => l1930 k hw a0 a4 a5)
    have s1935 : (v k 648 2262) ≠ 3 := (fun hw => l1935 k hw a0 a4 a5)
    have s2068 : (v k 1296 4522) ≠ 1 := (fun hw => l2068 k hw a3 a0)
    have s2075 : (v k 1296 4522) ≠ 3 := (fun hw => l2075 k hw a3 a0)
    have s771 : (v k 648 2262) = 0 := Classical.byContradiction (fun hw => l771 k hw a2 s1930 s1935)
    have s862 : (v k 1296 4522) = 0 := Classical.byContradiction (fun hw => l862 k hw s2068 s2071 s2075)
    have s2083 : (v k 1296 4523) ≠ 2 := (fun hw => l2083 k hw s2068)
    have s2089 : (v k 1296 4524) ≠ 0 := (fun hw => l2089 k hw s771)
    have s2078 : (v k 1296 4523) ≠ 0 := (fun hw => l2078 k hw s862)
    have s876 : (v k 1296 4524) = 1 := Classical.byContradiction (fun hw => l876 k s2089 hw a1 s2163)
    have s869 : (v k 1296 4523) = 1 := Classical.byContradiction (fun hw => l869 k s2078 hw s2083 s2168)
    exact l2091 k s876 s869

private theorem l2240 (k : Nat) : ((v k 324 1129) = 3) → False := by
    intro a0
    have s1659 : (v k 324 1128) = 0 := Classical.byContradiction (fun hw => l1659 k a0 hw)
    have s1661 : (v k 324 1128) = 2 := Classical.byContradiction (fun hw => l1661 k a0 hw)
    exact l584 k s1659 s1661

private theorem l2241 (k : Nat) : ((v k 324 1130) = 0) → False := by
    intro a0
    have s2240 : (v k 324 1129) ≠ 3 := (fun hw => l2240 k hw)
    exact l2238 k a0 s2240

private theorem l2245 (k : Nat) : ((v k 54 188) ≠ 0) → ((v k 108 375) ≠ 0) → ((v k 108 376) ≠ 0) → ((v k 108 376) ≠ 1) → False := by
    intro a0 a1 a2 a3
    have s1415 : (v k 108 376) ≠ 2 := (fun hw => l1415 k hw a1 a0)
    have s1419 : (v k 108 376) ≠ 3 := (fun hw => l1419 k hw a1 a0)
    exact l400 k a2 a3 s1415 s1419

private theorem l2246 (k : Nat) : ((v k 36 123) ≠ 0) → ((v k 18 62) ≠ 0) → ((v k 36 124) ≠ 0) → False := by
    intro a0 a1 a2
    have s1088 : (v k 36 124) ≠ 1 := (fun hw => l1088 k hw a0 a1)
    have s1091 : (v k 36 124) ≠ 2 := (fun hw => l1091 k hw a0 a1)
    have s1095 : (v k 36 124) ≠ 3 := (fun hw => l1095 k hw a0 a1)
    exact l183 k a2 s1088 s1091 s1095

private theorem l2247 (k : Nat) (h : Excluded k) : ((v k 216 726) = 0) → ((v k 216 726) ≠ 1) → False := by
    intro a0 a1
    have s2190 : (v k 432 1453) ≠ 2 := (fun hw => l2190 k hw)
    have s2191 : (v k 432 1453) ≠ 3 := (fun hw => l2191 k hw)
    have s2177 : (v k 648 2179) ≠ 3 := (fun hw => l2177 k hw)
    have s2171 : (v k 1296 4361) ≠ 3 := (fun hw => l2171 k hw)
    have s2162 : (v k 1296 4362) ≠ 3 := (fun hw => l2162 k h hw)
    have s1521 : (v k 216 727) ≠ 2 := (fun hw => l1521 k hw a1)
    have s1741 : (v k 432 1454) ≠ 3 := (fun hw => l1741 k hw s2190 s1521)
    have s1524 : (v k 216 727) ≠ 3 := (fun hw => l1524 k hw a1)
    have s1516 : (v k 216 727) ≠ 0 := (fun hw => l1516 k hw a0)
    have s1701 : (v k 432 1452) ≠ 0 := (fun hw => l1701 k hw a0)
    have s1828 : (v k 648 2178) ≠ 0 := (fun hw => l1828 k hw a0)
    have s491 : (v k 216 727) = 1 := Classical.byContradiction (fun hw => l491 k s1516 hw s1521 s1524)
    have s1720 : (v k 432 1453) ≠ 1 := (fun hw => l1720 k hw s1701)
    have s1846 : (v k 648 2179) ≠ 1 := (fun hw => l1846 k hw s1828)
    have s1848 : (v k 648 2179) ≠ 2 := (fun hw => l1848 k hw s1828)
    have s1731 : (v k 432 1454) ≠ 1 := (fun hw => l1731 k hw s491)
    have s1871 : (v k 648 2181) ≠ 1 := (fun hw => l1871 k hw s491)
    have s638 : (v k 432 1453) = 0 := Classical.byContradiction (fun hw => l638 k hw s1720 s2190 s2191)
    have s722 : (v k 648 2179) = 0 := Classical.byContradiction (fun hw => l722 k hw s1846 s1848 s2177)
    have s1728 : (v k 432 1454) ≠ 0 := (fun hw => l1728 k hw s638)
    have s1995 : (v k 1296 4359) ≠ 0 := (fun hw => l1995 k hw s638)
    have s1854 : (v k 648 2180) ≠ 0 := (fun hw => l1854 k hw s722)
    have s645 : (v k 432 1454) = 2 := Classical.byContradiction (fun hw => l645 k s1728 s1731 hw s1741)
    have s2012 : (v k 1296 4360) ≠ 1 := (fun hw => l2012 k hw s1995 s1854)
    have s2019 : (v k 1296 4360) ≠ 3 := (fun hw => l2019 k hw s1995 s1854)
    have s1875 : (v k 648 2181) ≠ 2 := (fun hw => l1875 k hw s1854 s1516)
    have s2015 : (v k 1296 4360) ≠ 2 := (fun hw => l2015 k hw s1995 s1854)
    have s1879 : (v k 648 2181) ≠ 3 := (fun hw => l1879 k hw s1854 s1516)
    have s2041 : (v k 1296 4362) ≠ 2 := (fun hw => l2041 k hw s645)
    have s2027 : (v k 1296 4361) ≠ 2 := (fun hw => l2027 k hw s2012)
    have s827 : (v k 1296 4360) = 0 := Classical.byContradiction (fun hw => l827 k hw s2012 s2015 s2019)
    have s736 : (v k 648 2181) = 0 := Classical.byContradiction (fun hw => l736 k hw s1871 s1875 s1879)
    have s2022 : (v k 1296 4361) ≠ 0 := (fun hw => l2022 k hw s827)
    have s2033 : (v k 1296 4362) ≠ 0 := (fun hw => l2033 k hw s736)
    have s834 : (v k 1296 4361) = 1 := Classical.byContradiction (fun hw => l834 k s2022 hw s2027 s2171)
    have s841 : (v k 1296 4362) = 1 := Classical.byContradiction (fun hw => l841 k s2033 hw s2041 s2162)
    exact l2035 k s841 s834

private theorem l2248 (k : Nat) (h : Excluded k) : ((v k 216 723) ≠ 0) → ((v k 12 40) = 0) → False := by
    intro a0 a1
    have s2207 : (v k 36 121) ≠ 2 := (fun hw => l2207 k hw)
    have s2234 : (v k 36 121) ≠ 3 := (fun hw => l2234 k hw)
    have s2233 : (v k 108 362) ≠ 0 := (fun hw => l2233 k hw)
    have s2221 : (v k 72 242) = 1 := Classical.byContradiction (fun hw => l2221 k a1 hw)
    have s289 : (v k 72 242) ≠ 0 := (fun hw => l289 k hw s2221)
    have s1044 : (v k 36 120) ≠ 0 := (fun hw => l1044 k hw a1)
    have s1062 : (v k 36 121) ≠ 1 := (fun hw => l1062 k hw s1044)
    have s162 : (v k 36 121) = 0 := Classical.byContradiction (fun hw => l162 k hw s1062 s2207 s2234)
    have s1339 : (v k 108 363) ≠ 0 := (fun hw => l1339 k hw s162)
    have s2230 : (v k 216 726) ≠ 3 := (fun hw => l2230 k hw a1)
    have s2226 : (v k 216 726) ≠ 1 := (fun hw => l2226 k a0 hw)
    have s2231 : (v k 216 724) = 0 := Classical.byContradiction (fun hw => l2231 k s2233 hw a0)
    have s1488 : (v k 216 725) ≠ 0 := (fun hw => l1488 k hw s2231)
    have s2247 : (v k 216 726) ≠ 0 := (fun hw => l2247 k h hw s2226)
    have s1508 : (v k 216 726) ≠ 2 := (fun hw => l1508 k hw s1488 s1339 s289)
    exact l484 k s2247 s2226 s1508 s2230

private theorem l2249 (k : Nat) (h : Excluded k) : ((v k 12 40) = 0) → False := by
    intro a0
    have s2214 : (v k 36 119) ≠ 3 := (fun hw => l2214 k hw)
    have s2215 : (v k 36 119) ≠ 2 := (fun hw => l2215 k hw)
    have s918 : (v k 12 39) ≠ 0 := (fun hw => l918 k a0 hw)
    have s2219 : (v k 36 118) ≠ 0 := (fun hw => l2219 k s918 hw)
    have s1034 : (v k 36 119) ≠ 1 := (fun hw => l1034 k hw s2219)
    have s148 : (v k 36 119) = 0 := Classical.byContradiction (fun hw => l148 k hw s1034 s2215 s2214)
    have s1175 : (v k 72 238) ≠ 0 := (fun hw => l1175 k hw s148)
    have s2216 : (v k 72 239) = 0 := Classical.byContradiction (fun hw => l2216 k s1175 hw)
    have s1198 : (v k 72 240) ≠ 0 := (fun hw => l1198 k hw s2216)
    have s2248 : (v k 216 723) = 0 := Classical.byContradiction (fun hw => l2248 k h hw a0)
    have s2209 : (v k 72 241) = 0 := Classical.byContradiction (fun hw => l2209 k s1198 hw)
    exact l1461 k s2248 s2209

private theorem l2253 (k : Nat) (h : Excluded k) : ((v k 12 41) ≠ 0) → False := by
    intro a0
    have s2249 : (v k 12 40) ≠ 0 := (fun hw => l2249 k h hw)
    exact l2220 k s2249 a0

private theorem l2255 (k : Nat) (h : Excluded k) : ((v k 24 82) = 0) → False := by
    intro a0
    have s2253 : (v k 12 41) = 0 := Classical.byContradiction (fun hw => l2253 k h hw)
    exact l967 k a0 s2253

private theorem l2256 (k : Nat) (h : Excluded k) : ((v k 36 123) = 0) → False := by
    intro a0
    have s2253 : (v k 12 41) = 0 := Classical.byContradiction (fun hw => l2253 k h hw)
    exact l1071 k a0 s2253

private theorem l2260 (k : Nat) (h : Excluded k) : ((v k 24 83) ≠ 0) → False := by
    intro a0
    have s2255 : (v k 24 82) ≠ 0 := (fun hw => l2255 k h hw)
    exact l2213 k s2255 a0

private theorem l2261 (k : Nat) (h : Excluded k) : ((v k 72 249) = 0) → False := by
    intro a0
    have s2260 : (v k 24 83) = 0 := Classical.byContradiction (fun hw => l2260 k h hw)
    exact l1241 k a0 s2260

private theorem l2262 (k : Nat) (h : Excluded k) : ((v k 216 756) = 0) → False := by
    intro a0
    have s2178 : (v k 432 1513) ≠ 2 := (fun hw => l2178 k hw)
    have s2179 : (v k 432 1513) ≠ 3 := (fun hw => l2179 k hw)
    have s2164 : (v k 1296 4542) ≠ 3 := (fun hw => l2164 k h hw)
    have s2188 : (v k 1296 4542) ≠ 2 := (fun hw => l2188 k hw)
    have s2176 : (v k 648 2270) ≠ 0 := (fun hw => l2176 k hw)
    have s2165 : (v k 1296 4541) ≠ 3 := (fun hw => l2165 k hw)
    have s1624 : (v k 216 757) ≠ 0 := (fun hw => l1624 k hw a0)
    have s1785 : (v k 432 1512) ≠ 0 := (fun hw => l1785 k hw a0)
    have s1984 : (v k 648 2271) ≠ 1 := (fun hw => l1984 k hw s2176 s1624)
    have s1987 : (v k 648 2271) ≠ 2 := (fun hw => l1987 k hw s2176 s1624)
    have s1991 : (v k 648 2271) ≠ 3 := (fun hw => l1991 k hw s2176 s1624)
    have s1804 : (v k 432 1513) ≠ 1 := (fun hw => l1804 k hw s1785)
    have s806 : (v k 648 2271) = 0 := Classical.byContradiction (fun hw => l806 k hw s1984 s1987 s1991)
    have s694 : (v k 432 1513) = 0 := Classical.byContradiction (fun hw => l694 k hw s1804 s2178 s2179)
    have s2145 : (v k 1296 4542) ≠ 0 := (fun hw => l2145 k hw s806)
    have s2107 : (v k 1296 4539) ≠ 0 := (fun hw => l2107 k hw s694)
    have s911 : (v k 1296 4542) = 1 := Classical.byContradiction (fun hw => l911 k s2145 hw s2188 s2164)
    have s2124 : (v k 1296 4540) ≠ 1 := (fun hw => l2124 k hw s2107 s2176)
    have s2127 : (v k 1296 4540) ≠ 2 := (fun hw => l2127 k hw s2107 s2176)
    have s2131 : (v k 1296 4540) ≠ 3 := (fun hw => l2131 k hw s2107 s2176)
    have s2147 : (v k 1296 4541) ≠ 1 := (fun hw => l2147 k s911 hw)
    have s2139 : (v k 1296 4541) ≠ 2 := (fun hw => l2139 k hw s2124)
    have s897 : (v k 1296 4540) = 0 := Classical.byContradiction (fun hw => l897 k hw s2124 s2127 s2131)
    have s904 : (v k 1296 4541) = 0 := Classical.byContradiction (fun hw => l904 k hw s2147 s2139 s2165)
    exact l2134 k s904 s897

private theorem l2266 (k : Nat) (h : Excluded k) : ((v k 216 755) ≠ 0) → ((v k 72 252) ≠ 0) → ((v k 108 378) ≠ 0) → False := by
    intro a0 a1 a2
    have s2262 : (v k 216 756) ≠ 0 := (fun hw => l2262 k h hw)
    have s1612 : (v k 216 756) ≠ 1 := (fun hw => l1612 k hw a0 a2 a1)
    have s1616 : (v k 216 756) ≠ 2 := (fun hw => l1616 k hw a0 a2 a1)
    have s1621 : (v k 216 756) ≠ 3 := (fun hw => l1621 k hw a0 a2 a1)
    exact l547 k s2262 s1612 s1616 s1621

private theorem l2267 (k : Nat) (h : Excluded k) : ((v k 36 125) = 0) → False := by
    intro a0
    have s2256 : (v k 36 123) ≠ 0 := (fun hw => l2256 k h hw)
    have s2204 : (v k 54 187) ≠ 3 := (fun hw => l2204 k hw)
    have s2199 : (v k 54 187) ≠ 2 := (fun hw => l2199 k hw)
    have s191 : (v k 36 125) ≠ 1 := (fun hw => l191 k a0 hw)
    have s1098 : (v k 36 124) ≠ 0 := (fun hw => l1098 k a0 hw)
    have s1255 : (v k 72 250) ≠ 0 := (fun hw => l1255 k hw a0)
    have s1395 : (v k 108 375) ≠ 0 := (fun hw => l1395 k hw a0)
    have s2229 : (v k 108 376) ≠ 1 := (fun hw => l2229 k s191 hw)
    have s2246 : (v k 18 62) = 0 := Classical.byContradiction (fun hw => l2246 k s2256 hw s1098)
    have s1270 : (v k 72 251) ≠ 1 := (fun hw => l1270 k hw s1255)
    have s1272 : (v k 72 251) ≠ 2 := (fun hw => l1272 k hw s1255)
    have s1275 : (v k 72 251) ≠ 3 := (fun hw => l1275 k hw s1255)
    have s952 : (v k 18 63) ≠ 0 := (fun hw => l952 k hw s2246)
    have s1120 : (v k 54 186) ≠ 0 := (fun hw => l1120 k hw s2246)
    have s316 : (v k 72 251) = 0 := Classical.byContradiction (fun hw => l316 k hw s1270 s1272 s1275)
    have s1138 : (v k 54 187) ≠ 1 := (fun hw => l1138 k hw s1120)
    have s1278 : (v k 72 252) ≠ 0 := (fun hw => l1278 k hw s316)
    have s1569 : (v k 216 753) ≠ 0 := (fun hw => l1569 k hw s316)
    have s232 : (v k 54 187) = 0 := Classical.byContradiction (fun hw => l232 k hw s1138 s2199 s2204)
    have s1146 : (v k 54 188) ≠ 0 := (fun hw => l1146 k hw s232)
    have s2245 : (v k 108 376) = 0 := Classical.byContradiction (fun hw => l2245 k s1146 s1395 hw s2229)
    have s1164 : (v k 54 189) ≠ 1 := (fun hw => l1164 k hw s1146 s952)
    have s1167 : (v k 54 189) ≠ 2 := (fun hw => l1167 k hw s1146 s952)
    have s1171 : (v k 54 189) ≠ 3 := (fun hw => l1171 k hw s1146 s952)
    have s1422 : (v k 108 377) ≠ 0 := (fun hw => l1422 k hw s2245)
    have s246 : (v k 54 189) = 0 := Classical.byContradiction (fun hw => l246 k hw s1164 s1167 s1171)
    have s1586 : (v k 216 754) ≠ 1 := (fun hw => l1586 k hw s1569 s1422)
    have s1589 : (v k 216 754) ≠ 2 := (fun hw => l1589 k hw s1569 s1422)
    have s1593 : (v k 216 754) ≠ 3 := (fun hw => l1593 k hw s1569 s1422)
    have s1433 : (v k 108 378) ≠ 0 := (fun hw => l1433 k hw s246)
    have s533 : (v k 216 754) = 0 := Classical.byContradiction (fun hw => l533 k hw s1586 s1589 s1593)
    have s1596 : (v k 216 755) ≠ 0 := (fun hw => l1596 k hw s533)
    exact l2266 k h s1596 s1278 s1433

private theorem l2268 (k : Nat) (h : Excluded k) : ((v k 72 250) = 1) → False := by
    intro a0
    have s2267 : (v k 36 125) ≠ 0 := (fun hw => l2267 k h hw)
    have s2261 : (v k 72 249) ≠ 0 := (fun hw => l2261 k h hw)
    exact l1258 k a0 s2261 s2267

private theorem l2270 (k : Nat) (h : Excluded k) : ((v k 36 125) ≠ 1) → False := by
    intro a0
    have s2267 : (v k 36 125) ≠ 0 := (fun hw => l2267 k h hw)
    exact l2202 k a0 s2267

private theorem l2272 (k : Nat) (h : Excluded k) : ((v k 72 251) = 2) → False := by
    intro a0
    have s2268 : (v k 72 250) ≠ 1 := (fun hw => l2268 k h hw)
    exact l1273 k a0 s2268

private theorem l2273 (k : Nat) (h : Excluded k) : ((v k 72 251) = 3) → False := by
    intro a0
    have s2268 : (v k 72 250) ≠ 1 := (fun hw => l2268 k h hw)
    exact l1276 k a0 s2268

private theorem l2277 (k : Nat) (h : Excluded k) : ((v k 36 124) ≠ 0) → False := by
    intro a0
    have s2270 : (v k 36 125) = 1 := Classical.byContradiction (fun hw => l2270 k h hw)
    exact l1100 k s2270 a0

private theorem l2278 (k : Nat) (h : Excluded k) : ((v k 108 375) = 1) → False := by
    intro a0
    have s2270 : (v k 36 125) = 1 := Classical.byContradiction (fun hw => l2270 k h hw)
    exact l1397 k a0 s2270

private theorem l2279 (k : Nat) (h : Excluded k) : ((v k 72 250) ≠ 0) → False := by
    intro a0
    have s2270 : (v k 36 125) = 1 := Classical.byContradiction (fun hw => l2270 k h hw)
    have s2261 : (v k 72 249) ≠ 0 := (fun hw => l2261 k h hw)
    exact l2228 k s2270 s2261 a0

private theorem l2283 (k : Nat) (h : Excluded k) : ((v k 108 372) = 0) → False := by
    intro a0
    have s2277 : (v k 36 124) = 0 := Classical.byContradiction (fun hw => l2277 k h hw)
    exact l1354 k a0 s2277

private theorem l2284 (k : Nat) (h : Excluded k) : ((v k 72 251) = 0) → False := by
    intro a0
    have s2279 : (v k 72 250) = 0 := Classical.byContradiction (fun hw => l2279 k h hw)
    exact l1268 k a0 s2279

private theorem l2285 (k : Nat) (h : Excluded k) : ((v k 216 750) = 0) → False := by
    intro a0
    have s2279 : (v k 72 250) = 0 := Classical.byContradiction (fun hw => l2279 k h hw)
    exact l1528 k a0 s2279

private theorem l2286 (k : Nat) (h : Excluded k) : ((v k 108 373) = 1) → False := by
    intro a0
    have s2283 : (v k 108 372) ≠ 0 := (fun hw => l2283 k h hw)
    exact l1372 k a0 s2283

private theorem l2287 (k : Nat) (h : Excluded k) : ((v k 108 373) = 3) → False := by
    intro a0
    have s2283 : (v k 108 372) ≠ 0 := (fun hw => l2283 k h hw)
    exact l1377 k a0 s2283

private theorem l2288 (k : Nat) (h : Excluded k) : ((v k 72 251) ≠ 1) → False := by
    intro a0
    have s2284 : (v k 72 251) ≠ 0 := (fun hw => l2284 k h hw)
    have s2272 : (v k 72 251) ≠ 2 := (fun hw => l2272 k h hw)
    have s2273 : (v k 72 251) ≠ 3 := (fun hw => l2273 k h hw)
    exact l316 k s2284 a0 s2272 s2273

private theorem l2289 (k : Nat) (h : Excluded k) : ((v k 216 751) = 1) → False := by
    intro a0
    have s2285 : (v k 216 750) ≠ 0 := (fun hw => l2285 k h hw)
    exact l1546 k a0 s2285

private theorem l2290 (k : Nat) (h : Excluded k) : ((v k 216 751) = 2) → False := by
    intro a0
    have s2285 : (v k 216 750) ≠ 0 := (fun hw => l2285 k h hw)
    exact l1548 k a0 s2285

private theorem l2291 (k : Nat) (h : Excluded k) : ((v k 216 751) = 3) → False := by
    intro a0
    have s2285 : (v k 216 750) ≠ 0 := (fun hw => l2285 k h hw)
    exact l1551 k a0 s2285

private theorem l2292 (k : Nat) (h : Excluded k) : ((v k 108 373) ≠ 0) → False := by
    intro a0
    have s2287 : (v k 108 373) ≠ 3 := (fun hw => l2287 k h hw)
    have s2198 : (v k 108 373) ≠ 2 := (fun hw => l2198 k hw)
    have s2286 : (v k 108 373) ≠ 1 := (fun hw => l2286 k h hw)
    exact l379 k a0 s2286 s2198 s2287

private theorem l2294 (k : Nat) (h : Excluded k) : ((v k 216 753) = 1) → False := by
    intro a0
    have s2288 : (v k 72 251) = 1 := Classical.byContradiction (fun hw => l2288 k h hw)
    exact l1571 k a0 s2288

private theorem l2295 (k : Nat) (h : Excluded k) : ((v k 216 751) ≠ 0) → False := by
    intro a0
    have s2289 : (v k 216 751) ≠ 1 := (fun hw => l2289 k h hw)
    have s2290 : (v k 216 751) ≠ 2 := (fun hw => l2290 k h hw)
    have s2291 : (v k 216 751) ≠ 3 := (fun hw => l2291 k h hw)
    exact l512 k a0 s2289 s2290 s2291

private theorem l2296 (k : Nat) (h : Excluded k) : ((v k 108 374) = 0) → False := by
    intro a0
    have s2292 : (v k 108 373) = 0 := Classical.byContradiction (fun hw => l2292 k h hw)
    exact l1380 k a0 s2292

private theorem l2297 (k : Nat) (h : Excluded k) : ((v k 216 752) = 0) → False := by
    intro a0
    have s2295 : (v k 216 751) = 0 := Classical.byContradiction (fun hw => l2295 k h hw)
    exact l1554 k a0 s2295

private theorem l2298 (k : Nat) (h : Excluded k) : ((v k 108 375) = 2) → False := by
    intro a0
    have s2296 : (v k 108 374) ≠ 0 := (fun hw => l2296 k h hw)
    have s2267 : (v k 36 125) ≠ 0 := (fun hw => l2267 k h hw)
    exact l1401 k a0 s2296 s2267

private theorem l2299 (k : Nat) (h : Excluded k) : ((v k 108 375) = 3) → False := by
    intro a0
    have s2296 : (v k 108 374) ≠ 0 := (fun hw => l2296 k h hw)
    have s2267 : (v k 36 125) ≠ 0 := (fun hw => l2267 k h hw)
    exact l1405 k a0 s2296 s2267

private theorem l2300 (k : Nat) (h : Excluded k) : ((v k 216 753) = 2) → False := by
    intro a0
    have s2297 : (v k 216 752) ≠ 0 := (fun hw => l2297 k h hw)
    have s2284 : (v k 72 251) ≠ 0 := (fun hw => l2284 k h hw)
    exact l1575 k a0 s2297 s2284

private theorem l2301 (k : Nat) (h : Excluded k) : ((v k 216 753) = 3) → False := by
    intro a0
    have s2297 : (v k 216 752) ≠ 0 := (fun hw => l2297 k h hw)
    have s2284 : (v k 72 251) ≠ 0 := (fun hw => l2284 k h hw)
    exact l1579 k a0 s2297 s2284

private theorem l2302 (k : Nat) (h : Excluded k) : ((v k 108 375) ≠ 0) → False := by
    intro a0
    have s2299 : (v k 108 375) ≠ 3 := (fun hw => l2299 k h hw)
    have s2278 : (v k 108 375) ≠ 1 := (fun hw => l2278 k h hw)
    have s2298 : (v k 108 375) ≠ 2 := (fun hw => l2298 k h hw)
    exact l393 k a0 s2278 s2298 s2299

private theorem l2303 (k : Nat) (h : Excluded k) : ((v k 216 753) ≠ 0) → False := by
    intro a0
    have s2301 : (v k 216 753) ≠ 3 := (fun hw => l2301 k h hw)
    have s2300 : (v k 216 753) ≠ 2 := (fun hw => l2300 k h hw)
    have s2294 : (v k 216 753) ≠ 1 := (fun hw => l2294 k h hw)
    exact l526 k a0 s2294 s2300 s2301

private theorem l2304 (k : Nat) (h : Excluded k) : ((v k 108 376) = 0) → False := by
    intro a0
    have s2302 : (v k 108 375) = 0 := Classical.byContradiction (fun hw => l2302 k h hw)
    exact l1408 k a0 s2302

private theorem l2305 (k : Nat) (h : Excluded k) : ((v k 216 754) = 0) → False := by
    intro a0
    have s2303 : (v k 216 753) = 0 := Classical.byContradiction (fun hw => l2303 k h hw)
    exact l1582 k a0 s2303

private theorem l2306 (k : Nat) (h : Excluded k) : ((v k 432 1506) = 0) → False := by
    intro a0
    have s2303 : (v k 216 753) = 0 := Classical.byContradiction (fun hw => l2303 k h hw)
    exact l1743 k a0 s2303

private theorem l2307 (k : Nat) (h : Excluded k) : ((v k 648 2259) = 0) → False := by
    intro a0
    have s2303 : (v k 216 753) = 0 := Classical.byContradiction (fun hw => l2303 k h hw)
    exact l1883 k a0 s2303

private theorem l2308 (k : Nat) (h : Excluded k) : ((v k 108 377) = 1) → False := by
    intro a0
    have s2304 : (v k 108 376) ≠ 0 := (fun hw => l2304 k h hw)
    exact l1424 k a0 s2304

private theorem l2309 (k : Nat) (h : Excluded k) : ((v k 108 377) = 2) → False := by
    intro a0
    have s2304 : (v k 108 376) ≠ 0 := (fun hw => l2304 k h hw)
    exact l1426 k a0 s2304

private theorem l2310 (k : Nat) (h : Excluded k) : ((v k 108 377) = 3) → False := by
    intro a0
    have s2304 : (v k 108 376) ≠ 0 := (fun hw => l2304 k h hw)
    exact l1429 k a0 s2304

private theorem l2315 (k : Nat) (h : Excluded k) : ((v k 432 1507) = 1) → False := by
    intro a0
    have s2306 : (v k 432 1506) ≠ 0 := (fun hw => l2306 k h hw)
    exact l1762 k a0 s2306

private theorem l2316 (k : Nat) (h : Excluded k) : ((v k 432 1507) = 2) → False := by
    intro a0
    have s2306 : (v k 432 1506) ≠ 0 := (fun hw => l2306 k h hw)
    exact l1764 k a0 s2306

private theorem l2317 (k : Nat) (h : Excluded k) : ((v k 432 1507) = 3) → False := by
    intro a0
    have s2306 : (v k 432 1506) ≠ 0 := (fun hw => l2306 k h hw)
    exact l1767 k a0 s2306

private theorem l2321 (k : Nat) (h : Excluded k) : ((v k 648 2260) ≠ 0) → False := by
    intro a0
    have s2307 : (v k 648 2259) ≠ 0 := (fun hw => l2307 k h hw)
    have s2241 : (v k 324 1130) ≠ 0 := (fun hw => l2241 k hw)
    exact l2237 k s2241 a0 s2307

private theorem l2322 (k : Nat) (h : Excluded k) : ((v k 108 377) ≠ 0) → False := by
    intro a0
    have s2308 : (v k 108 377) ≠ 1 := (fun hw => l2308 k h hw)
    have s2310 : (v k 108 377) ≠ 3 := (fun hw => l2310 k h hw)
    have s2309 : (v k 108 377) ≠ 2 := (fun hw => l2309 k h hw)
    exact l407 k a0 s2308 s2309 s2310

private theorem l2323 (k : Nat) (h : Excluded k) : ((v k 216 754) = 2) → False := by
    intro a0
    have s2308 : (v k 108 377) ≠ 1 := (fun hw => l2308 k h hw)
    have s2294 : (v k 216 753) ≠ 1 := (fun hw => l2294 k h hw)
    exact l1590 k a0 s2294 s2308

private theorem l2324 (k : Nat) (h : Excluded k) : ((v k 216 754) = 3) → False := by
    intro a0
    have s2308 : (v k 108 377) ≠ 1 := (fun hw => l2308 k h hw)
    have s2294 : (v k 216 753) ≠ 1 := (fun hw => l2294 k h hw)
    exact l1594 k a0 s2294 s2308

private theorem l2326 (k : Nat) (h : Excluded k) : ((v k 432 1508) = 3) → False := by
    intro a0
    have s2316 : (v k 432 1507) ≠ 2 := (fun hw => l2316 k h hw)
    have s2323 : (v k 216 754) ≠ 2 := (fun hw => l2323 k h hw)
    exact l1783 k a0 s2316 s2323

private theorem l2327 (k : Nat) (h : Excluded k) : ((v k 432 1507) ≠ 0) → False := by
    intro a0
    have s2316 : (v k 432 1507) ≠ 2 := (fun hw => l2316 k h hw)
    have s2317 : (v k 432 1507) ≠ 3 := (fun hw => l2317 k h hw)
    have s2315 : (v k 432 1507) ≠ 1 := (fun hw => l2315 k h hw)
    exact l666 k a0 s2315 s2316 s2317

private theorem l2330 (k : Nat) (h : Excluded k) : ((v k 648 2261) = 0) → False := by
    intro a0
    have s2321 : (v k 648 2260) = 0 := Classical.byContradiction (fun hw => l2321 k h hw)
    exact l1910 k a0 s2321

private theorem l2332 (k : Nat) (h : Excluded k) : ((v k 324 1131) = 0) → False := by
    intro a0
    have s2322 : (v k 108 377) = 0 := Classical.byContradiction (fun hw => l2322 k h hw)
    exact l1677 k a0 s2322

private theorem l2333 (k : Nat) (h : Excluded k) : ((v k 216 754) ≠ 1) → False := by
    intro a0
    have s2324 : (v k 216 754) ≠ 3 := (fun hw => l2324 k h hw)
    have s2305 : (v k 216 754) ≠ 0 := (fun hw => l2305 k h hw)
    have s2323 : (v k 216 754) ≠ 2 := (fun hw => l2323 k h hw)
    exact l533 k s2305 a0 s2323 s2324

private theorem l2334 (k : Nat) (h : Excluded k) : ((v k 432 1508) = 0) → False := by
    intro a0
    have s2327 : (v k 432 1507) = 0 := Classical.byContradiction (fun hw => l2327 k h hw)
    exact l1770 k a0 s2327

private theorem l2335 (k : Nat) (h : Excluded k) : ((v k 1296 4521) = 0) → False := by
    intro a0
    have s2327 : (v k 432 1507) = 0 := Classical.byContradiction (fun hw => l2327 k h hw)
    exact l2051 k a0 s2327

private theorem l2342 (k : Nat) (h : Excluded k) : ((v k 648 2262) = 1) → False := by
    intro a0
    have s2330 : (v k 648 2261) ≠ 0 := (fun hw => l2330 k h hw)
    have s2332 : (v k 324 1131) ≠ 0 := (fun hw => l2332 k h hw)
    have s2305 : (v k 216 754) ≠ 0 := (fun hw => l2305 k h hw)
    exact l1926 k a0 s2330 s2332 s2305

private theorem l2343 (k : Nat) (h : Excluded k) : ((v k 432 1508) = 1) → False := by
    intro a0
    have s2333 : (v k 216 754) = 1 := Classical.byContradiction (fun hw => l2333 k h hw)
    exact l1773 k a0 s2333

private theorem l2347 (k : Nat) (h : Excluded k) : ((v k 1296 4524) ≠ 2) → False := by
    intro a0
    have s2342 : (v k 648 2262) ≠ 1 := (fun hw => l2342 k h hw)
    have s2330 : (v k 648 2261) ≠ 0 := (fun hw => l2330 k h hw)
    have s2335 : (v k 1296 4521) ≠ 0 := (fun hw => l2335 k h hw)
    have s2332 : (v k 324 1131) ≠ 0 := (fun hw => l2332 k h hw)
    have s2305 : (v k 216 754) ≠ 0 := (fun hw => l2305 k h hw)
    exact l2239 k h s2330 a0 s2342 s2335 s2332 s2305

private theorem l2348 (k : Nat) (h : Excluded k) : ((v k 432 1508) ≠ 2) → False := by
    intro a0
    have s2343 : (v k 432 1508) ≠ 1 := (fun hw => l2343 k h hw)
    have s2334 : (v k 432 1508) ≠ 0 := (fun hw => l2334 k h hw)
    have s2326 : (v k 432 1508) ≠ 3 := (fun hw => l2326 k h hw)
    exact l673 k s2334 s2343 a0 s2326

private theorem l2352 (k : Nat) (h : Excluded k) : False := by
    have s2347 : (v k 1296 4524) = 2 := Classical.byContradiction (fun hw => l2347 k h hw)
    have s2348 : (v k 432 1508) = 2 := Classical.byContradiction (fun hw => l2348 k h hw)
    exact l2097 k s2347 s2348

end W03

/-- A certified window for indices in [4344,4362), modulo translation by 1296. -/

theorem window03 (k n : Nat) (lo : 1296*k+4344 ≤ n) (hi : n < 1296*k+4362) :
    ∃ m : Nat, n < m ∧ m ≤ n+240 ∧ value m = 3 := by
  apply Classical.byContradiction
  intro h
  have avoid (j : Nat) (h₁ : n < 1296*k+j) (h₂ : 1296*k+j ≤ n+240) : value (1296*k+j) ≠ 3 :=
    fun e => h ⟨_,h₁,h₂,e⟩
  apply W03.l2352 k
  exact ⟨avoid 4362 (by omega) (by omega),
    avoid 4524 (by omega) (by omega),
    avoid 4542 (by omega) (by omega)⟩

end IMark

end NHLocal
