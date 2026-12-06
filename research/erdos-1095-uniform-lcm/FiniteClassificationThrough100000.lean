import FiniteClassificationThrough10247
import TailCertificateSoundness
import TailRows201To216
import TailRows217To232
import TailRows233To248
import TailRows249To264
import TailRows265To280
import TailRows281To296
import TailRows297To312
import TailRows313To328
import TailRows329To344
import TailRows345To360
import TailRows361To376
import TailRows377To392
import TailRows393To408
import TailRows409To424
import TailRows425To440
import TailRows441To448

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 0

namespace ErdosSelfridgeInterval.Tail

private def WitnessRange (start stop : Nat) : Prop :=
  ∀ k : Nat, start ≤ k → k < stop → ∃ n, IsWitness k n

private theorem WitnessRange.join {start mid stop : Nat}
    (left : WitnessRange start mid) (right : WitnessRange mid stop) : WitnessRange start stop := by
  intro k hlo hhi
  by_cases hmid : k < mid
  · exact left k hlo hmid
  · exact right k (Nat.le_of_not_gt hmid) hhi

private theorem rowsCover {start stop : Nat} {data : List CheckedRow}
    (h : checkRows tailBases stop start data = true) (hstop : stop ≤ 100001) :
    WitnessRange start stop :=
  fun _ hlo hhi => tailWitnesses h hstop hlo hhi

private theorem range201To216 : WitnessRange 10248 12680 := by
  have covered10824 : WitnessRange 10248 10824 := rowsCover rows201To204_check (by decide)
  have covered11421 : WitnessRange 10248 11421 := WitnessRange.join covered10824 (rowsCover rows205To208_check (by decide))
  have covered12040 : WitnessRange 10248 12040 := WitnessRange.join covered11421 (rowsCover rows209To212_check (by decide))
  have covered12680 : WitnessRange 10248 12680 := WitnessRange.join covered12040 (rowsCover rows213To216_check (by decide))
  exact covered12680

private theorem range217To232 : WitnessRange 12680 15469 := by
  have covered13343 : WitnessRange 12680 13343 := rowsCover rows217To220_check (by decide)
  have covered14029 : WitnessRange 12680 14029 := WitnessRange.join covered13343 (rowsCover rows221To224_check (by decide))
  have covered14737 : WitnessRange 12680 14737 := WitnessRange.join covered14029 (rowsCover rows225To228_check (by decide))
  have covered15469 : WitnessRange 12680 15469 := WitnessRange.join covered14737 (rowsCover rows229To232_check (by decide))
  exact covered15469

private theorem range233To248 : WitnessRange 15469 18640 := by
  have covered16225 : WitnessRange 15469 16225 := rowsCover rows233To236_check (by decide)
  have covered17005 : WitnessRange 15469 17005 := WitnessRange.join covered16225 (rowsCover rows237To240_check (by decide))
  have covered17810 : WitnessRange 15469 17810 := WitnessRange.join covered17005 (rowsCover rows241To244_check (by decide))
  have covered18640 : WitnessRange 15469 18640 := WitnessRange.join covered17810 (rowsCover rows245To248_check (by decide))
  exact covered18640

private theorem range249To264 : WitnessRange 18640 22217 := by
  have covered19495 : WitnessRange 18640 19495 := rowsCover rows249To252_check (by decide)
  have covered20376 : WitnessRange 18640 20376 := WitnessRange.join covered19495 (rowsCover rows253To256_check (by decide))
  have covered21283 : WitnessRange 18640 21283 := WitnessRange.join covered20376 (rowsCover rows257To260_check (by decide))
  have covered22217 : WitnessRange 18640 22217 := WitnessRange.join covered21283 (rowsCover rows261To264_check (by decide))
  exact covered22217

private theorem range265To280 : WitnessRange 22217 26225 := by
  have covered23178 : WitnessRange 22217 23178 := rowsCover rows265To268_check (by decide)
  have covered24166 : WitnessRange 22217 24166 := WitnessRange.join covered23178 (rowsCover rows269To272_check (by decide))
  have covered25181 : WitnessRange 22217 25181 := WitnessRange.join covered24166 (rowsCover rows273To276_check (by decide))
  have covered26225 : WitnessRange 22217 26225 := WitnessRange.join covered25181 (rowsCover rows277To280_check (by decide))
  exact covered26225

private theorem range281To296 : WitnessRange 26225 30687 := by
  have covered27297 : WitnessRange 26225 27297 := rowsCover rows281To284_check (by decide)
  have covered28397 : WitnessRange 26225 28397 := WitnessRange.join covered27297 (rowsCover rows285To288_check (by decide))
  have covered29527 : WitnessRange 26225 29527 := WitnessRange.join covered28397 (rowsCover rows289To292_check (by decide))
  have covered30687 : WitnessRange 26225 30687 := WitnessRange.join covered29527 (rowsCover rows293To296_check (by decide))
  exact covered30687

private theorem range297To312 : WitnessRange 30687 35628 := by
  have covered31876 : WitnessRange 30687 31876 := rowsCover rows297To300_check (by decide)
  have covered33096 : WitnessRange 30687 33096 := WitnessRange.join covered31876 (rowsCover rows301To304_check (by decide))
  have covered34348 : WitnessRange 30687 34348 := WitnessRange.join covered33096 (rowsCover rows305To308_check (by decide))
  have covered35628 : WitnessRange 30687 35628 := WitnessRange.join covered34348 (rowsCover rows309To312_check (by decide))
  exact covered35628

private theorem range313To328 : WitnessRange 35628 41069 := by
  have covered36940 : WitnessRange 35628 36940 := rowsCover rows313To316_check (by decide)
  have covered38284 : WitnessRange 35628 38284 := WitnessRange.join covered36940 (rowsCover rows317To320_check (by decide))
  have covered39660 : WitnessRange 35628 39660 := WitnessRange.join covered38284 (rowsCover rows321To324_check (by decide))
  have covered41069 : WitnessRange 35628 41069 := WitnessRange.join covered39660 (rowsCover rows325To328_check (by decide))
  exact covered41069

private theorem range329To344 : WitnessRange 41069 47043 := by
  have covered42513 : WitnessRange 41069 42513 := rowsCover rows329To332_check (by decide)
  have covered43989 : WitnessRange 41069 43989 := WitnessRange.join covered42513 (rowsCover rows333To336_check (by decide))
  have covered45499 : WitnessRange 41069 45499 := WitnessRange.join covered43989 (rowsCover rows337To340_check (by decide))
  have covered47043 : WitnessRange 41069 47043 := WitnessRange.join covered45499 (rowsCover rows341To344_check (by decide))
  exact covered47043

private theorem range345To360 : WitnessRange 47043 53570 := by
  have covered48622 : WitnessRange 47043 48622 := rowsCover rows345To348_check (by decide)
  have covered50236 : WitnessRange 47043 50236 := WitnessRange.join covered48622 (rowsCover rows349To352_check (by decide))
  have covered51885 : WitnessRange 47043 51885 := WitnessRange.join covered50236 (rowsCover rows353To356_check (by decide))
  have covered53570 : WitnessRange 47043 53570 := WitnessRange.join covered51885 (rowsCover rows357To360_check (by decide))
  exact covered53570

private theorem range361To376 : WitnessRange 53570 60673 := by
  have covered55291 : WitnessRange 53570 55291 := rowsCover rows361To364_check (by decide)
  have covered57048 : WitnessRange 53570 57048 := WitnessRange.join covered55291 (rowsCover rows365To368_check (by decide))
  have covered58842 : WitnessRange 53570 58842 := WitnessRange.join covered57048 (rowsCover rows369To372_check (by decide))
  have covered60673 : WitnessRange 53570 60673 := WitnessRange.join covered58842 (rowsCover rows373To376_check (by decide))
  exact covered60673

private theorem range377To392 : WitnessRange 60673 68379 := by
  have covered62542 : WitnessRange 60673 62542 := rowsCover rows377To380_check (by decide)
  have covered64449 : WitnessRange 60673 64449 := WitnessRange.join covered62542 (rowsCover rows381To384_check (by decide))
  have covered66395 : WitnessRange 60673 66395 := WitnessRange.join covered64449 (rowsCover rows385To388_check (by decide))
  have covered68379 : WitnessRange 60673 68379 := WitnessRange.join covered66395 (rowsCover rows389To392_check (by decide))
  exact covered68379

private theorem range393To408 : WitnessRange 68379 76711 := by
  have covered70403 : WitnessRange 68379 70403 := rowsCover rows393To396_check (by decide)
  have covered72465 : WitnessRange 68379 72465 := WitnessRange.join covered70403 (rowsCover rows397To400_check (by decide))
  have covered74567 : WitnessRange 68379 74567 := WitnessRange.join covered72465 (rowsCover rows401To404_check (by decide))
  have covered76711 : WitnessRange 68379 76711 := WitnessRange.join covered74567 (rowsCover rows405To408_check (by decide))
  exact covered76711

private theorem range409To424 : WitnessRange 76711 85693 := by
  have covered78895 : WitnessRange 76711 78895 := rowsCover rows409To412_check (by decide)
  have covered81119 : WitnessRange 76711 81119 := WitnessRange.join covered78895 (rowsCover rows413To416_check (by decide))
  have covered83385 : WitnessRange 76711 83385 := WitnessRange.join covered81119 (rowsCover rows417To420_check (by decide))
  have covered85693 : WitnessRange 76711 85693 := WitnessRange.join covered83385 (rowsCover rows421To424_check (by decide))
  exact covered85693

private theorem range425To440 : WitnessRange 85693 95352 := by
  have covered88044 : WitnessRange 85693 88044 := rowsCover rows425To428_check (by decide)
  have covered90437 : WitnessRange 85693 90437 := WitnessRange.join covered88044 (rowsCover rows429To432_check (by decide))
  have covered92873 : WitnessRange 85693 92873 := WitnessRange.join covered90437 (rowsCover rows433To436_check (by decide))
  have covered95352 : WitnessRange 85693 95352 := WitnessRange.join covered92873 (rowsCover rows437To440_check (by decide))
  exact covered95352

private theorem range441To448 : WitnessRange 95352 100001 := by
  have covered97875 : WitnessRange 95352 97875 := rowsCover rows441To444_check (by decide)
  have covered100001 : WitnessRange 95352 100001 := WitnessRange.join covered97875 (rowsCover rows445To448_check (by decide))
  exact covered100001

private theorem remainingWitnessRanges : WitnessRange 10248 100001 := by
  have covered12680 : WitnessRange 10248 12680 := range201To216
  have covered15469 : WitnessRange 10248 15469 := WitnessRange.join covered12680 range217To232
  have covered18640 : WitnessRange 10248 18640 := WitnessRange.join covered15469 range233To248
  have covered22217 : WitnessRange 10248 22217 := WitnessRange.join covered18640 range249To264
  have covered26225 : WitnessRange 10248 26225 := WitnessRange.join covered22217 range265To280
  have covered30687 : WitnessRange 10248 30687 := WitnessRange.join covered26225 range281To296
  have covered35628 : WitnessRange 10248 35628 := WitnessRange.join covered30687 range297To312
  have covered41069 : WitnessRange 10248 41069 := WitnessRange.join covered35628 range313To328
  have covered47043 : WitnessRange 10248 47043 := WitnessRange.join covered41069 range329To344
  have covered53570 : WitnessRange 10248 53570 := WitnessRange.join covered47043 range345To360
  have covered60673 : WitnessRange 10248 60673 := WitnessRange.join covered53570 range361To376
  have covered68379 : WitnessRange 10248 68379 := WitnessRange.join covered60673 range377To392
  have covered76711 : WitnessRange 10248 76711 := WitnessRange.join covered68379 range393To408
  have covered85693 : WitnessRange 10248 85693 := WitnessRange.join covered76711 range409To424
  have covered95352 : WitnessRange 10248 95352 := WitnessRange.join covered85693 range425To440
  have covered100001 : WitnessRange 10248 100001 := WitnessRange.join covered95352 range441To448
  exact covered100001

/-- The exceptions to the strict bound through 100000 are exactly 2, 3 and 6. -/
theorem witness_through_100000_iff {k : Nat} (hlo : 2 ≤ k) (hhi : k ≤ 100000) :
    (∃ n, IsWitness k n) ↔ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 6 := by
  by_cases hk : k ≤ 10247
  · exact Compact.witness_through_10247_iff hlo hk
  constructor
  · intro _
    omega
  · intro _
    exact remainingWitnessRanges k (by omega) (by omega)

end ErdosSelfridgeInterval.Tail
