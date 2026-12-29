import WildProjectionHome
import WildProjectionDefs
import Mathlib.Tactic.FinCases

/-!
# Checking the two regular-colour formulas

The first family checks every oriented internal matching and both
values of the opposite-edge indicator against all 45 layouts.
The second family varies the exposed label, the three possible pairs
of indicators and the home of the regular colour outside the first team.
-/

namespace WildFour.Factorization
open Finset ThreeProfile
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private abbrev CheckCross (e : Fin 6) (t : Fin 3) (swap : Bool) : Prop :=
  ∀ l : Fin 45, fastPrice (chargeLayout l) (chargeNonhomeWords e t swap) = chargeNonhomeCost t

private theorem cross000 : CheckCross 0 0 false := by decide +kernel
private theorem cross001 : CheckCross 0 0 true := by decide +kernel
private theorem cross010 : CheckCross 0 1 false := by decide +kernel
private theorem cross011 : CheckCross 0 1 true := by decide +kernel
private theorem cross020 : CheckCross 0 2 false := by decide +kernel
private theorem cross021 : CheckCross 0 2 true := by decide +kernel
private theorem cross100 : CheckCross 1 0 false := by decide +kernel
private theorem cross101 : CheckCross 1 0 true := by decide +kernel
private theorem cross110 : CheckCross 1 1 false := by decide +kernel
private theorem cross111 : CheckCross 1 1 true := by decide +kernel
private theorem cross120 : CheckCross 1 2 false := by decide +kernel
private theorem cross121 : CheckCross 1 2 true := by decide +kernel
private theorem cross200 : CheckCross 2 0 false := by decide +kernel
private theorem cross201 : CheckCross 2 0 true := by decide +kernel
private theorem cross210 : CheckCross 2 1 false := by decide +kernel
private theorem cross211 : CheckCross 2 1 true := by decide +kernel
private theorem cross220 : CheckCross 2 2 false := by decide +kernel
private theorem cross221 : CheckCross 2 2 true := by decide +kernel
private theorem cross300 : CheckCross 3 0 false := by decide +kernel
private theorem cross301 : CheckCross 3 0 true := by decide +kernel
private theorem cross310 : CheckCross 3 1 false := by decide +kernel
private theorem cross311 : CheckCross 3 1 true := by decide +kernel
private theorem cross320 : CheckCross 3 2 false := by decide +kernel
private theorem cross321 : CheckCross 3 2 true := by decide +kernel
private theorem cross400 : CheckCross 4 0 false := by decide +kernel
private theorem cross401 : CheckCross 4 0 true := by decide +kernel
private theorem cross410 : CheckCross 4 1 false := by decide +kernel
private theorem cross411 : CheckCross 4 1 true := by decide +kernel
private theorem cross420 : CheckCross 4 2 false := by decide +kernel
private theorem cross421 : CheckCross 4 2 true := by decide +kernel
private theorem cross500 : CheckCross 5 0 false := by decide +kernel
private theorem cross501 : CheckCross 5 0 true := by decide +kernel
private theorem cross510 : CheckCross 5 1 false := by decide +kernel
private theorem cross511 : CheckCross 5 1 true := by decide +kernel
private theorem cross520 : CheckCross 5 2 false := by decide +kernel
private theorem cross521 : CheckCross 5 2 true := by decide +kernel

theorem chargeNonhome_fast_check (l : Fin 45) (e : Fin 6) (t : Fin 3) (swap : Bool) :
    fastPrice (chargeLayout l) (chargeNonhomeWords e t swap) = chargeNonhomeCost t := by
  fin_cases e <;> fin_cases t <;> cases swap
  · exact cross000 l
  · exact cross001 l
  · exact cross010 l
  · exact cross011 l
  · exact cross020 l
  · exact cross021 l
  · exact cross100 l
  · exact cross101 l
  · exact cross110 l
  · exact cross111 l
  · exact cross120 l
  · exact cross121 l
  · exact cross200 l
  · exact cross201 l
  · exact cross210 l
  · exact cross211 l
  · exact cross220 l
  · exact cross221 l
  · exact cross300 l
  · exact cross301 l
  · exact cross310 l
  · exact cross311 l
  · exact cross320 l
  · exact cross321 l
  · exact cross400 l
  · exact cross401 l
  · exact cross410 l
  · exact cross411 l
  · exact cross420 l
  · exact cross421 l
  · exact cross500 l
  · exact cross501 l
  · exact cross510 l
  · exact cross511 l
  · exact cross520 l
  · exact cross521 l

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile

theorem chargeHome_cost (l j : Fin 45) (o : Bool) (v : Fin 2) (flip : Bool) :
    fastPrice (chargeLayout l)
      (if flip then (chargeHomeWordsAt j o v).map projectionFlip else chargeHomeWordsAt j o v) =
      chargeHomeFormulaAt (chargeLayout l) j o v := by
  have hflip : (chargeHomeWordsAt j o v).map projectionFlip = chargeHomeWordsAt j o v := by
    revert j o v
    decide +kernel
  simp only [hflip, ite_self]
  rw [fastPrice_eq _ (by revert j o v; decide +kernel) (by revert j o v; decide +kernel),
    ← chargeHome_reduced]
  exact chargeHome_reduced_check l j o v

theorem chargeNonhome_cost (l : Fin 45) (e : Fin 6) (t : Fin 3) (swap flip : Bool) :
    fastPrice (chargeLayout l)
      (if flip then (chargeNonhomeWords e t swap).map projectionFlip else chargeNonhomeWords e t swap) =
      chargeNonhomeCost t := by
  have hflip : (if flip then (chargeNonhomeWords e t swap).map projectionFlip
      else chargeNonhomeWords e t swap) = chargeNonhomeWords e t (Bool.xor swap flip) := by
    revert e t swap flip
    decide +kernel
  rw [hflip]
  exact chargeNonhome_fast_check l e t (Bool.xor swap flip)

end WildFour.Factorization
