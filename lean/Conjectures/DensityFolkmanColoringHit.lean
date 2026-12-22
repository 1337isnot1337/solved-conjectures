import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanRouting
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanColoringGraph
import Conjectures.DensityFolkmanColoringBuild
import Conjectures.DensityFolkmanColoringSize
import Conjectures.DensityFolkmanColoringMatch

/-!
# Deletion Resistance `h(FGraph S) > S.H` (`coloring.md` §4)

Constructs, for any set `Pins` of at most `S.H` deleted vertices, a pin-avoiding
independent set of exact cardinality `S.N` in `S.FGraph`:
1. `PinAvoidCtx`: bundles matched active senders, vertex-disjoint butterfly routes
   (from `valiant_brebner_routing_lemma`), binary-tree output cuts, and free
   coordinates for unrequested objects.
2. Explicit active vertex builders (`mkSndAct`, `mkRlyInAct`, `mkRlyOutAct`) and
   full 6-part independent set `pinAvoidSet`.
3. Modular verification of dependency consistency (`vDeps_mem`), pin avoidance
   (`disjoint_pins`), local & cross-gadget independence (`indep`), and exact
   cardinality (`card_eq_N`), yielding `ColoringSetup.hasHittingAtLeast_FGraph`.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

namespace ColoringSetup

/-! ## 1. Pin projections, pin-avoidance context & existence from `Pins.card ≤ S.H` -/

private def pinObj (S : ColoringSetup) : S.FVertex → Option (Fin S.N)
  | .basic u _    => some (S.basicObj u)
  | .sndOrd s j _ => some (S.sndUnitObj s j)
  | .rlyOrd r j _ => some (S.rlyUnitObj r j)
  | _             => none

private def pinPos (S : ColoringSetup) : S.FVertex → Option (Fin (2 * S.t + 1) × Addr S.t)
  | .rlyOrd r _ _                 => some (r.1.1, r.1.2.1)
  | .rlyInAct r _ _ _ _ _ _ _ _ _ => some (r.1.1, r.1.2.1)
  | .rlyOutAct r _ _ _ _ _ _ _    => some (r.1.1, r.1.2.1)
  | _                             => none

private def pinSnd (S : ColoringSetup) : S.FVertex → Option S.Snd
  | .sndOrd s _ _           => some s
  | .sndAct s _ _ _ _ _ _ _ => some s
  | _                       => none

private structure PinAvoidCtx (S : ColoringSetup) (Pins : Finset S.FVertex) where
  Req : Finset (Fin S.N)
  BadPos : Finset (Fin (2 * S.t + 1) × Addr S.t)
  ExclIn : Finset (Addr S.t)
  ExclOut : Finset (Addr S.t)
  BadSnd : Finset S.Snd
  sndOf : Fin S.N → S.Snd
  outOf : Fin S.N → Addr S.t
  routeAddr : Addr S.t × Addr S.t → Fin (2 * S.t + 1) → Addr S.t
  routeCopy : Addr S.t × Addr S.t → Fin (2 * S.t + 1) → Fin S.R_net
  cutVal : Addr S.t → Fin S.t → ℕ
  coordOf : Fin S.N → Fin S.b
  hReq_le : Req.card ≤ S.H
  hReq_basic : ∀ u c, FVertex.basic u c ∈ Pins → S.basicObj u ∈ Req
  hReq_sndOrd : ∀ s j c, FVertex.sndOrd s j c ∈ Pins → S.sndUnitObj s j ∈ Req
  hReq_rlyOrd : ∀ r j c, FVertex.rlyOrd r j c ∈ Pins → S.rlyUnitObj r j ∈ Req
  hBadPos_rlyOrd : ∀ r j c, FVertex.rlyOrd r j c ∈ Pins → (r.1.1, r.1.2.1) ∈ BadPos
  hBadPos_rlyInAct : ∀ r hlt sl l c₁ c₂ cD h1 h2 h3,
    FVertex.rlyInAct r hlt sl l c₁ c₂ cD h1 h2 h3 ∈ Pins → (r.1.1, r.1.2.1) ∈ BadPos
  hBadPos_rlyOutAct : ∀ r heq sl l c₁ c₂ h1 h2,
    FVertex.rlyOutAct r heq sl l c₁ c₂ h1 h2 ∈ Pins → (r.1.1, r.1.2.1) ∈ BadPos
  hReq_mem_pos : ∀ r j, S.rlyUnitObj r j ∈ Req → (r.1.1, r.1.2.1) ∈ BadPos
  hsnd_good : ∀ y ∈ Req, sndOf y ∉ BadSnd
  hsnd_adj : ∀ y ∈ Req,
    (S.stages (sndOf y).1).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ (sndOf y).2.1
  hsnd_inj : Set.InjOn sndOf (Req : Set (Fin S.N))
  hsnd_no_pin : ∀ snd, snd ∉ BadSnd →
    (∀ j c, FVertex.sndOrd snd j c ∉ Pins) ∧
    (∀ sl l c₁ c₂ cD h1 h2, FVertex.sndAct snd sl l c₁ c₂ cD h1 h2 ∉ Pins) ∧
    (∀ j, S.sndUnitObj snd j ∉ Req) ∧
    S.privIn snd ∉ ExclIn
  hout_inj : Set.InjOn outOf (Req : Set (Fin S.N))
  hrt_ends : ∀ y ∈ Req,
    routeAddr (S.privIn (sndOf y), outOf y) ⟨0, by omega⟩ = S.privIn (sndOf y) ∧
    routeAddr (S.privIn (sndOf y), outOf y) ⟨2 * S.t, by omega⟩ = outOf y
  hrt_step : ∀ y ∈ Req, ∀ k (hk : k < 2 * S.t),
    IsButterflyStep k (routeAddr (S.privIn (sndOf y), outOf y) ⟨k, by omega⟩)
      (routeAddr (S.privIn (sndOf y), outOf y) ⟨k + 1, by omega⟩)
  hrt_good : ∀ y ∈ Req, ∀ k : Fin (2 * S.t + 1),
    (k, routeAddr (S.privIn (sndOf y), outOf y) k) ∉ BadPos
  hrt_cp0 : ∀ y ∈ Req,
    (routeCopy (S.privIn (sndOf y), outOf y) ⟨0, by omega⟩).1 = 0 ∧
    (routeCopy (S.privIn (sndOf y), outOf y) ⟨2 * S.t, by omega⟩).1 = 0
  hrt_disj : ∀ y₁ ∈ Req, ∀ y₂ ∈ Req, y₁ ≠ y₂ → ∀ k : Fin (2 * S.t + 1),
    (routeAddr (S.privIn (sndOf y₁), outOf y₁) k,
     routeCopy (S.privIn (sndOf y₁), outOf y₁) k) ≠
    (routeAddr (S.privIn (sndOf y₂), outOf y₂) k,
     routeCopy (S.privIn (sndOf y₂), outOf y₂) k)
  hcuts_agree : ∀ y₁ ∈ Req, ∀ y₂ ∈ Req, ∀ d : Fin S.t,
    (∀ i : Fin S.t, i < d → outOf y₁ i = outOf y₂ i) →
    cutVal (outOf y₁) d = cutVal (outOf y₂) d
  hcuts_le : ∀ y ∈ Req, ∀ d : Fin S.t, outOf y d = false → y.1 + 1 ≤ cutVal (outOf y) d
  hcuts_lt : ∀ y ∈ Req, ∀ d : Fin S.t, outOf y d = true → cutVal (outOf y) d < y.1 + 1
  hcuts_bound : ∀ y ∈ Req, ∀ d : Fin S.t, cutVal (outOf y) d < 2 ^ S.L
  hcoord_no_mark : ∀ y ∉ Req, ∀ x ∈ Req,
    (S.stages (sndOf x).1).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ (sndOf x).2.1 →
    (binPoly S.p S.L (x.1 + 1)).eval (((coordOf y).1 + 1 : ℕ) : ZMod S.p) ≠
      (binPoly S.p S.L (y.1 + 1)).eval (((coordOf y).1 + 1 : ℕ) : ZMod S.p)
  hcoord_no_test : ∀ y ∉ Req, ∀ (snd : S.Snd) (j : Fin S.b) (u : Fin (S.bS - 1)),
    y = S.sndUnitObj snd u →
    (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1 = u.1 ∨
    (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1 = u.1 + 1 →
    coordOf y ≠ j

namespace PinAvoidCtx

variable {S : ColoringSetup} {Pins : Finset S.FVertex}

private lemma mem_req_snd_pin (S : ColoringSetup) (Pins : Finset S.FVertex)
    (snd : S.Snd) (j : Fin (S.bS - 1))
    (hmem : S.sndUnitObj snd j ∈ Pins.biUnion (fun v => (S.pinObj v).toFinset)) :
    snd ∈ Pins.biUnion (fun v => (S.pinSnd v).toFinset) := by
  rcases Finset.mem_biUnion.mp hmem with ⟨v, hvP, hvobj⟩
  cases v <;> simp [pinObj] at hvobj
  · rename_i u _
    have := congrArg Fin.val hvobj; dsimp only [basicObj, sndUnitObj] at this; omega
  · rename_i s' j' c'
    have hEq : s' = snd := by
      have hv : (S.sndUnitObj s' j').1 = (S.sndUnitObj snd j).1 := congrArg Fin.val hvobj.symm
      simp only [sndUnitObj] at hv
      have hbS : 0 < S.bS - 1 := by dsimp only [ColoringParams.bS]; omega
      have hq1 : ((S.sndNum s').1 * (S.bS - 1) + j'.1) / (S.bS - 1) = (S.sndNum s').1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hbS, Nat.div_eq_of_lt j'.2, add_zero]
      have hq2 : ((S.sndNum snd).1 * (S.bS - 1) + j.1) / (S.bS - 1) = (S.sndNum snd).1 := by
        rw [Nat.mul_comm, Nat.mul_add_div hbS, Nat.div_eq_of_lt j.2, add_zero]
      have heq' : (S.sndNum s').1 * (S.bS - 1) + j'.1 = (S.sndNum snd).1 * (S.bS - 1) + j.1 := by
        omega
      exact S.sndNum.injective (Fin.ext (by rw [← hq1, ← hq2, heq']))
    subst hEq
    exact Finset.mem_biUnion.mpr ⟨.sndOrd s' j' c', hvP, Option.mem_toFinset.mpr rfl⟩
  · rename_i r' j' _
    have hv := congrArg Fin.val hvobj
    dsimp only [rlyUnitObj, sndUnitObj] at hv
    have h1 : (S.sndNum snd).1 + 1 ≤ Fintype.card S.Snd := (S.sndNum snd).2
    have h2 : j.1 + 1 ≤ S.bS - 1 := j.2
    nlinarith

private lemma mem_req_rly_pos (S : ColoringSetup) (Pins : Finset S.FVertex)
    (r : S.Rly) (j : Fin (S.rlySlots r))
    (hmem : S.rlyUnitObj r j ∈ Pins.biUnion (fun v => (S.pinObj v).toFinset)) :
    (r.1.1, r.1.2.1) ∈ Pins.biUnion (fun v => (S.pinPos v).toFinset) := by
  rcases Finset.mem_biUnion.mp hmem with ⟨v, hvP, hvobj⟩
  cases v <;> simp [pinObj] at hvobj
  · rename_i u _
    have := congrArg Fin.val hvobj; dsimp only [basicObj, rlyUnitObj] at this; omega
  · rename_i s' j' _
    have hv := congrArg Fin.val hvobj; dsimp only [sndUnitObj, rlyUnitObj] at hv
    have h1 : (S.sndNum s').1 + 1 ≤ Fintype.card S.Snd := (S.sndNum s').2
    have h2 : j'.1 + 1 ≤ S.bS - 1 := j'.2
    nlinarith
  · rename_i r' j' c'
    have hv := congrArg Fin.val hvobj; simp only [rlyUnitObj] at hv
    have hnr : S.rlyUnitNum ⟨r', j'⟩ = S.rlyUnitNum ⟨r, j⟩ := Fin.ext (by omega)
    have hreq : r' = r := congrArg Sigma.fst (S.rlyUnitNum.injective hnr)
    subst hreq
    exact Finset.mem_biUnion.mpr ⟨.rlyOrd r' j' c', hvP, Option.mem_toFinset.mpr rfl⟩

private lemma exists_of_card_le (S : ColoringSetup) (Pins : Finset S.FVertex)
    (hPins_le : Pins.card ≤ S.H) : Nonempty (PinAvoidCtx S Pins) := by
  classical
  let Req : Finset (Fin S.N) := Pins.biUnion (fun v => (S.pinObj v).toFinset)
  have hReq_le : Req.card ≤ S.H := by
    calc Req.card ≤ ∑ v ∈ Pins, ((S.pinObj v).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Pins, 1 := Finset.sum_le_sum fun v _ => by cases S.pinObj v <;> simp
      _ = Pins.card := by simp
      _ ≤ S.H := hPins_le
  let BadPos : Finset (Fin (2 * S.t + 1) × Addr S.t) :=
    Pins.biUnion (fun v => (S.pinPos v).toFinset)
  have hBadPos_le : BadPos.card ≤ S.H := by
    calc BadPos.card ≤ ∑ v ∈ Pins, ((S.pinPos v).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ Pins, 1 := Finset.sum_le_sum fun v _ => by cases S.pinPos v <;> simp
      _ = Pins.card := by simp
      _ ≤ S.H := hPins_le
  obtain ⟨ExclIn, ExclOut, hExclIn_le, hExclOut_le, hRoute⟩ :=
    valiant_brebner_routing_lemma (Q := S.L) (t := S.t) (H := S.H)
      S.hL S.ht1 S.htL BadPos hBadPos_le
  let PinnedSnd : Finset S.Snd := Pins.biUnion (fun v => (S.pinSnd v).toFinset)
  let ExclSnd : Finset S.Snd := Finset.univ.filter (fun s => S.privIn s ∈ ExclIn)
  let BadSnd : Finset S.Snd := PinnedSnd ∪ ExclSnd
  have hBadSnd_le : BadSnd.card ≤ 5 * S.H := by
    have hP : PinnedSnd.card ≤ S.H := by
      calc PinnedSnd.card ≤ ∑ v ∈ Pins, ((S.pinSnd v).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ Pins, 1 := Finset.sum_le_sum fun v _ => by cases S.pinSnd v <;> simp
        _ = Pins.card := by simp
        _ ≤ S.H := hPins_le
    have hE : ExclSnd.card ≤ 4 * S.H := by
      have hle : ExclSnd.card ≤ ExclIn.card :=
        Finset.card_le_card_of_injOn S.privIn (fun s hs => (Finset.mem_filter.mp hs).2)
          (fun _ _ _ _ h => S.privIn_inj h)
      exact le_trans hle hExclIn_le
    exact le_trans (Finset.card_union_le _ _) (by omega)
  obtain ⟨sndOf, hsnd_good, hsnd_adj, hsnd_bucket_inj⟩ :=
    S.stage_matching_all Req hReq_le BadSnd hBadSnd_le
  have hsnd_inj : Set.InjOn sndOf (Req : Set (Fin S.N)) := fun x hx y hy heq =>
    hsnd_bucket_inj hx hy (by dsimp only; rw [heq])
  have hsnd_no_pin : ∀ snd, snd ∉ BadSnd →
      (∀ j c, FVertex.sndOrd snd j c ∉ Pins) ∧
      (∀ sl l c₁ c₂ cD h1 h2, FVertex.sndAct snd sl l c₁ c₂ cD h1 h2 ∉ Pins) ∧
      (∀ j, S.sndUnitObj snd j ∉ Req) ∧
      S.privIn snd ∉ ExclIn := by
    intro snd hsnd
    have hnotP : snd ∉ PinnedSnd := fun h => hsnd (Finset.mem_union_left _ h)
    have hnotE : snd ∉ ExclSnd := fun h => hsnd (Finset.mem_union_right _ h)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j c hmem
      exact hnotP (Finset.mem_biUnion.mpr ⟨.sndOrd snd j c, hmem, Option.mem_toFinset.mpr rfl⟩)
    · intro sl l c₁ c₂ cD h1 h2 hmem
      exact hnotP (Finset.mem_biUnion.mpr
        ⟨.sndAct snd sl l c₁ c₂ cD h1 h2, hmem, Option.mem_toFinset.mpr rfl⟩)
    · intro j hmem; exact hnotP (mem_req_snd_pin S Pins snd j hmem)
    · intro hmem; exact hnotE (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
  have hOut_avail : Req.card ≤ ExclOutᶜ.card := by
    have hcomp : ExclOut.card + ExclOutᶜ.card = 2 ^ S.t := by
      rw [Finset.card_add_card_compl, card_addr]
    have h100 := S.h100H_le
    omega
  obtain ⟨outOf, hout_mem, hout_inj, hout_mono⟩ := exists_sorted_outputs Req ExclOutᶜ hOut_avail
  let matchPairs : Finset (Addr S.t × Addr S.t) :=
    Req.image (fun y => (S.privIn (sndOf y), outOf y))
  have hmP_allow : ∀ p ∈ matchPairs, p.1 ∉ ExclIn ∧ p.2 ∉ ExclOut := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, rfl⟩
    exact ⟨(hsnd_no_pin (sndOf y) (hsnd_good y hy)).2.2.2, Finset.mem_compl.mp (hout_mem y hy)⟩
  have hmP_injL : Set.InjOn Prod.fst (matchPairs : Set (Addr S.t × Addr S.t)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_image.mp hp₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨y₂, hy₂, rfl⟩
    have hy_eq : y₁ = y₂ := hsnd_inj hy₁ hy₂ (S.privIn_inj heq)
    subst hy_eq; rfl
  have hmP_injR : Set.InjOn Prod.snd (matchPairs : Set (Addr S.t × Addr S.t)) := by
    intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_image.mp hp₁ with ⟨y₁, hy₁, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨y₂, hy₂, rfl⟩
    have hy_eq : y₁ = y₂ := hout_inj hy₁ hy₂ heq
    subst hy_eq; rfl
  obtain ⟨routeAddr, routeCopy, hrt_ends, hrt_step, hrt_good, hrt_cp0, hrt_disj⟩ :=
    hRoute matchPairs hmP_allow hmP_injL hmP_injR
  let OccOut : Finset (Addr S.t) := Req.image outOf
  have hreqOf : ∀ a ∈ OccOut, ∃ y ∈ Req, outOf y = a := fun a ha => Finset.mem_image.mp ha
  let msgOfOut : Addr S.t → ℕ := fun a =>
    if ha : a ∈ OccOut then (hreqOf a ha).choose.1 + 1 else 0
  have hmsgOfOut_eq : ∀ y ∈ Req, msgOfOut (outOf y) = y.1 + 1 := by
    intro y hy
    have ha : outOf y ∈ OccOut := Finset.mem_image_of_mem _ hy
    simp only [msgOfOut, ha, ↓reduceDIte]
    have hy' := hout_inj (hreqOf (outOf y) ha).choose_spec.1 hy (hreqOf (outOf y) ha).choose_spec.2
    rw [hy']
  obtain ⟨cutVal, hcuts_ok, hcuts_range⟩ :=
    exists_addrTreeCuts_of_strictMono OccOut msgOfOut
      (fun a ha => by
        rcases Finset.mem_image.mp ha with ⟨y, hy, rfl⟩
        rw [hmsgOfOut_eq y hy]; omega)
      (fun a ha b hb hlt => by
        rcases Finset.mem_image.mp ha with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨y₂, hy₂, rfl⟩
        rw [hmsgOfOut_eq y₁ hy₁, hmsgOfOut_eq y₂ hy₂]
        have := hout_mono y₁ hy₁ y₂ hy₂ hlt; omega)
  have hb_pos : 0 < S.b := by have := S.hb_eq; omega
  let coordOf : Fin S.N → Fin S.b := fun y =>
    if hy : y ∉ Req then (S.exists_free_coord Req sndOf hsnd_bucket_inj y hy).choose
    else ⟨0, hb_pos⟩
  exact ⟨{
    Req := Req
    BadPos := BadPos
    ExclIn := ExclIn
    ExclOut := ExclOut
    BadSnd := BadSnd
    sndOf := sndOf
    outOf := outOf
    routeAddr := routeAddr
    routeCopy := routeCopy
    cutVal := cutVal
    coordOf := coordOf
    hReq_le := hReq_le
    hReq_basic := fun u c h => Finset.mem_biUnion.mpr ⟨.basic u c, h, Option.mem_toFinset.mpr rfl⟩
    hReq_sndOrd := fun s j c h => Finset.mem_biUnion.mpr ⟨.sndOrd s j c, h, Option.mem_toFinset.mpr rfl⟩
    hReq_rlyOrd := fun r j c h => Finset.mem_biUnion.mpr ⟨.rlyOrd r j c, h, Option.mem_toFinset.mpr rfl⟩
    hBadPos_rlyOrd := fun r j c h =>
      Finset.mem_biUnion.mpr ⟨.rlyOrd r j c, h, Option.mem_toFinset.mpr rfl⟩
    hBadPos_rlyInAct := fun r hlt sl l c₁ c₂ cD h1 h2 h3 h =>
      Finset.mem_biUnion.mpr ⟨.rlyInAct r hlt sl l c₁ c₂ cD h1 h2 h3, h, Option.mem_toFinset.mpr rfl⟩
    hBadPos_rlyOutAct := fun r heq sl l c₁ c₂ h1 h2 h =>
      Finset.mem_biUnion.mpr ⟨.rlyOutAct r heq sl l c₁ c₂ h1 h2, h, Option.mem_toFinset.mpr rfl⟩
    hReq_mem_pos := fun r j h => mem_req_rly_pos S Pins r j h
    hsnd_good := hsnd_good
    hsnd_adj := hsnd_adj
    hsnd_inj := hsnd_inj
    hsnd_no_pin := hsnd_no_pin
    hout_inj := hout_inj
    hrt_ends := fun y hy => hrt_ends _ (Finset.mem_image_of_mem _ hy)
    hrt_step := fun y hy => hrt_step _ (Finset.mem_image_of_mem _ hy)
    hrt_good := fun y hy => hrt_good _ (Finset.mem_image_of_mem _ hy)
    hrt_cp0 := fun y hy => hrt_cp0 _ (Finset.mem_image_of_mem _ hy)
    hrt_disj := fun y₁ hy₁ y₂ hy₂ hne k => by
      have hne_p : (S.privIn (sndOf y₁), outOf y₁) ≠ (S.privIn (sndOf y₂), outOf y₂) := fun hp =>
        hne (hsnd_inj hy₁ hy₂ (S.privIn_inj (congrArg Prod.fst hp)))
      exact hrt_disj _ (Finset.mem_image_of_mem _ hy₁) _ (Finset.mem_image_of_mem _ hy₂) hne_p k
    hcuts_agree := fun y₁ hy₁ y₂ hy₂ d hpref =>
      hcuts_ok.1 _ (Finset.mem_image_of_mem _ hy₁) _ (Finset.mem_image_of_mem _ hy₂) d hpref
    hcuts_le := fun y hy d hd => by
      rw [← hmsgOfOut_eq y hy]
      exact hcuts_ok.2.1 _ (Finset.mem_image_of_mem _ hy) d hd
    hcuts_lt := fun y hy d hd => by
      rw [← hmsgOfOut_eq y hy]
      exact hcuts_ok.2.2 _ (Finset.mem_image_of_mem _ hy) d hd
    hcuts_bound := fun y hy d => by
      rcases hcuts_range _ (Finset.mem_image_of_mem _ hy) d with h0 | ⟨b, hb, heq⟩
      · rw [h0]; positivity
      · rw [heq]
        rcases Finset.mem_image.mp hb with ⟨y', hy', rfl⟩
        rw [hmsgOfOut_eq y' hy']; have := y'.2; have := S.h2N; omega
    hcoord_no_mark := fun y hy x hx hadj => by
      simp only [coordOf, hy]
      exact (S.exists_free_coord Req sndOf hsnd_bucket_inj y hy).choose_spec.1 x hx hadj
    hcoord_no_test := fun y hy snd j u hy_eq hor => by
      simp only [coordOf, hy]
      exact (S.exists_free_coord Req sndOf hsnd_bucket_inj y hy).choose_spec.2 snd j u hy_eq hor
  }⟩

/-! ## 2. Route relays and active vertex builders -/

private def pairOf (C : PinAvoidCtx S Pins) (y : Fin S.N) : Addr S.t × Addr S.t :=
  (S.privIn (C.sndOf y), C.outOf y)

private def routeRelay (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (k : Fin (2 * S.t + 1)) : S.Rly :=
  ⟨(k, C.routeAddr (C.pairOf y) k, C.routeCopy (C.pairOf y) k), by
    intro hk
    rcases hk with h0 | h2t
    · have hk_eq : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hk_eq]; exact (C.hrt_cp0 y hy).1
    · have hk_eq : k = ⟨2 * S.t, by omega⟩ := Fin.ext h2t
      rw [hk_eq]; exact (C.hrt_cp0 y hy).2⟩

private def routeFlip (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (k : Fin (2 * S.t + 1)) (hlt : k.1 < 2 * S.t) : Bool :=
  let bitPos : Fin S.t := ⟨k.1 % S.t, Nat.mod_lt _ S.ht1⟩
  xor ((C.routeRelay y hy k).1.2.1 bitPos) (C.routeAddr (C.pairOf y) ⟨k.1 + 1, by omega⟩ bitPos)

private def routeNextCp (C : PinAvoidCtx S Pins) (y : Fin S.N)
    (k : Fin (2 * S.t + 1)) (hlt : k.1 < 2 * S.t) : Fin S.R_net :=
  C.routeCopy (C.pairOf y) ⟨k.1 + 1, by omega⟩

private lemma routeRelay_inj (C : PinAvoidCtx S Pins)
    {y₁ y₂ : Fin S.N} (hy₁ : y₁ ∈ C.Req) (hy₂ : y₂ ∈ C.Req) {k₁ k₂ : Fin (2 * S.t + 1)}
    (h : C.routeRelay y₁ hy₁ k₁ = C.routeRelay y₂ hy₂ k₂) : y₁ = y₂ ∧ k₁ = k₂ := by
  have hk : k₁ = k₂ := congrArg (fun r : S.Rly => r.1.1) h
  subst hk
  refine ⟨?_, rfl⟩
  by_contra hne
  exact C.hrt_disj y₁ hy₁ y₂ hy₂ hne k₁ (congrArg (fun r : S.Rly => r.1.2) h)

private lemma inputRelay_eq_routeRelay0 (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req) :
    S.inputRelay (S.privIn (C.sndOf y)) = C.routeRelay y hy ⟨0, by omega⟩ := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact (C.hrt_ends y hy).1.symm
  · apply Fin.ext; exact (C.hrt_cp0 y hy).1.symm

private lemma nextRelay_routeRelay (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (k : Fin (2 * S.t + 1)) (hlt : k.1 < 2 * S.t) :
    S.nextRelay (C.routeRelay y hy k) hlt (C.routeFlip y hy k hlt) (C.routeNextCp y k hlt) =
      C.routeRelay y hy ⟨k.1 + 1, by omega⟩ := by
  apply Subtype.ext
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · ext i
    by_cases hi : i.1 = k.1 % S.t
    · have hi_eq : i = ⟨k.1 % S.t, Nat.mod_lt _ S.ht1⟩ := Fin.ext hi
      subst hi_eq
      simp only [nextRelay, ColoringParams.stepAddr, routeRelay, routeFlip, ↓reduceIte]
      cases C.routeAddr (C.pairOf y) k ⟨k.1 % S.t, Nat.mod_lt _ S.ht1⟩ <;>
        cases C.routeAddr (C.pairOf y) ⟨k.1 + 1, by omega⟩ ⟨k.1 % S.t, Nat.mod_lt _ S.ht1⟩ <;> rfl
    · have hst := C.hrt_step y hy k.1 hlt i hi
      simpa [nextRelay, ColoringParams.stepAddr, hi, routeRelay, pairOf] using hst.symm
  · apply Fin.ext
    simp only [nextRelay, routeNextCp]
    split_ifs with h2t
    · have hcp0 := (C.hrt_cp0 y hy).2
      have hk_eq : (⟨k.1 + 1, by omega⟩ : Fin (2 * S.t + 1)) = ⟨2 * S.t, by omega⟩ := Fin.ext h2t
      simpa [routeRelay, pairOf, hk_eq] using hcp0.symm
    · rfl

private lemma routeRelay_no_pin (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (k : Fin (2 * S.t + 1)) :
    (∀ j c, FVertex.rlyOrd (C.routeRelay y hy k) j c ∉ Pins) ∧
    (∀ hlt sl l c₁ c₂ cD h1 h2 h3,
      FVertex.rlyInAct (C.routeRelay y hy k) hlt sl l c₁ c₂ cD h1 h2 h3 ∉ Pins) ∧
    (∀ heq sl l c₁ c₂ h1 h2,
      FVertex.rlyOutAct (C.routeRelay y hy k) heq sl l c₁ c₂ h1 h2 ∉ Pins) ∧
    (∀ j, S.rlyUnitObj (C.routeRelay y hy k) j ∉ C.Req) := by
  have hnotBad : (k, C.routeAddr (C.pairOf y) k) ∉ C.BadPos := C.hrt_good y hy k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j c hmem; exact hnotBad (C.hBadPos_rlyOrd _ j c hmem)
  · intro hlt sl l c₁ c₂ cD h1 h2 h3 hmem
    exact hnotBad (C.hBadPos_rlyInAct _ hlt sl l c₁ c₂ cD h1 h2 h3 hmem)
  · intro heq sl l c₁ c₂ h1 h2 hmem
    exact hnotBad (C.hBadPos_rlyOutAct _ heq sl l c₁ c₂ h1 h2 hmem)
  · intro j hmem; exact hnotBad (C.hReq_mem_pos _ j hmem)

private lemma req_not_in_selfRange (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req) :
    y.1 + 1 < S.selfLo (C.sndOf y) ∨ S.selfHi (C.sndOf y) < y.1 + 1 := by
  by_contra hmid; push Not at hmid
  have hbS : 2 ≤ S.bS := by dsimp only [ColoringParams.bS]; omega
  let j : Fin (S.bS - 1) := ⟨y.1 + 1 - S.selfLo (C.sndOf y), by
    dsimp only [selfLo, selfHi] at hmid ⊢; omega⟩
  have hy_eq : y = S.sndUnitObj (C.sndOf y) j := by
    apply Fin.ext
    change y.1 = S.numBasic + (S.sndNum (C.sndOf y)).1 * (S.bS - 1) + (y.1 + 1 - S.selfLo (C.sndOf y))
    dsimp only [selfLo, selfHi] at hmid ⊢
    omega
  exact (C.hsnd_no_pin (C.sndOf y) (C.hsnd_good y hy)).2.2.1 j (hy_eq ▸ hy)

private def mkSndAct (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (sl : SndSlot S.L S.D S.b) : S.FVertex :=
  let snd := C.sndOf y
  let x := y.1 + 1
  let m := natBits S.L x
  let st := S.stages snd.1
  let circ := st.circuit snd.2.1
  have hb_pos : 0 < S.b := by have := S.hb_eq; omega
  have hx_lt : x < 2 ^ S.L := by have := y.2; have := S.h2N; omega
  have hx_pos : 0 < x := by omega
  have hN_lt : S.N < 2 ^ S.L := by have := S.h2N; omega
  let lbl : SndLbl S.L S.p := match sl with
    | .port => .unit
    | .msgBit k => .bit (m k)
    | .checkPos =>
        let hk := (bitsVal_pos_iff S.L m).mp (by rw [bitsVal_natBits hx_lt]; exact hx_pos)
        .pos hk.choose
    | .checkLeN =>
        if hEq : x = S.N then .optPos none
        else
          have hltN : bitsVal S.L m < bitsVal S.L (natBits S.L S.N) := by
            rw [bitsVal_natBits hx_lt, bitsVal_natBits hN_lt]; have := y.2; omega
          .optPos (some ((bitsVal_lt_iff_msb S.L m (natBits S.L S.N)).mp hltN).choose)
    | .checkNotSelf =>
        if hlo : x < S.selfLo snd then
          have hlo_lt : S.selfLo snd < 2 ^ S.L := by
            have hbS : 2 ≤ S.bS := by dsimp only [ColoringParams.bS]; omega
            have h1 := (S.sndUnitObj snd ⟨0, by omega⟩).2
            have := S.h2N; dsimp only [sndUnitObj, selfLo] at h1 ⊢; omega
          have hlt : bitsVal S.L m < bitsVal S.L (natBits S.L (S.selfLo snd)) := by
            rw [bitsVal_natBits hx_lt, bitsVal_natBits hlo_lt]; exact hlo
          .dirPos false ((bitsVal_lt_iff_msb S.L m (natBits S.L (S.selfLo snd))).mp hlt).choose
        else
          have hhi : S.selfHi snd < x := (C.req_not_in_selfRange y hy).resolve_left hlo
          have hhi_lt : S.selfHi snd < 2 ^ S.L := by omega
          have hgt : bitsVal S.L (natBits S.L (S.selfHi snd)) < bitsVal S.L m := by
            rw [bitsVal_natBits hx_lt, bitsVal_natBits hhi_lt]; exact hhi
          .dirPos true ((bitsVal_lt_iff_msb S.L (natBits S.L (S.selfHi snd)) m).mp hgt).choose
    | .circWire g =>
        if hg : g.1 < st.numGates then .bit (circ.evalWire m (S.L + g.1) (by omega))
        else .bit false
    | .circGate g =>
        if hg : g.1 < st.numGates then
          .gatePair (circ.evalWire m (circ.inL ⟨g.1, hg⟩).1 (by have := (circ.inL ⟨g.1, hg⟩).2; omega))
                    (circ.evalWire m (circ.inR ⟨g.1, hg⟩).1 (by have := (circ.inR ⟨g.1, hg⟩).2; omega))
        else .gatePair false false
    | .polySum j k =>
        .fieldVal (∑ i ∈ (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < k.1),
          if m i then ((j.1 + 1 : ℕ) : ZMod S.p) ^ i.1 else 0)
    | .polyStep j k =>
        .stepPair (∑ i ∈ (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < k.1),
          if m i then ((j.1 + 1 : ℕ) : ZMod S.p) ^ i.1 else 0) (m k)
  let c₁ : Fin S.b := if h1 : 0 < sl.idx.1 then
    C.coordOf (S.sndUnitObj snd ⟨sl.idx.1 - 1, by
      have := sl.idx.2; dsimp only [ColoringParams.bS] at *; omega⟩)
    else ⟨0, hb_pos⟩
  let c₂ : Fin S.b := if h2 : sl.idx.1 < S.bS - 1 then
    C.coordOf (S.sndUnitObj snd ⟨sl.idx.1, h2⟩)
    else ⟨0, hb_pos⟩
  let cDest : Fin S.b := if sl = .port then
    C.coordOf (S.rlyUnit0 (S.inputRelay (S.privIn snd)))
    else ⟨0, hb_pos⟩
  have hlbl : S.validSndLbl snd sl lbl := by
    cases sl with
    | circWire g =>
      dsimp only [lbl]
      split_ifs with hg
      · intro hlast
        have heval : circ.eval st.gates_pos m = true :=
          (st.circuit_spec snd.2.1 ⟨x, hx_lt⟩).mpr (C.hsnd_adj y hy)
        have heq_w : S.L + g.1 = S.L + st.numGates - 1 := by dsimp only [st] at *; omega
        simpa only [BoolCircuit.eval, heq_w] using heval
      · intro hlast; dsimp only [st] at *; omega
    | polySum j k =>
      simp only [lbl, validSndLbl]
      intro hk0; simp [hk0]
    | checkLeN => dsimp only [lbl]; by_cases hEq : x = S.N <;> simp [hEq, validSndLbl]
    | checkNotSelf => dsimp only [lbl]; by_cases hlo : x < S.selfLo snd <;> simp [hlo, validSndLbl]
    | circGate g => dsimp only [lbl]; by_cases hg : g.1 < st.numGates <;> simp [hg, validSndLbl]
    | _ => trivial
  have hcoords : S.validSndCoords sl c₁ c₂ cDest := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; simp [c₁, h0]
    · intro hlast; simp [c₂, hlast]
    · intro hnp; simp [cDest, hnp]
    · intro j k hsl hkL
      subst hsl
      have hk_eq : k = Fin.last S.L := Fin.ext hkL
      subst hk_eq
      constructor
      · dsimp only [c₁]
        split_ifs with h1
        · apply C.hcoord_no_test _ ((C.hsnd_no_pin snd (C.hsnd_good y hy)).2.2.1 _) snd j _ rfl
          right; dsimp only; omega
        · exfalso; simp [SndSlot.idx] at h1
      · dsimp only [c₂]
        split_ifs with h2
        · apply C.hcoord_no_test _ ((C.hsnd_no_pin snd (C.hsnd_good y hy)).2.2.1 _) snd j _ rfl
          left; rfl
        · exfalso
          have hlt : (SndSlot.polySum (L := S.L) (D := S.D) j (Fin.last S.L)).idx.1 < S.bS - 1 := by
            have hj1 : j.1 * (2 * S.L + 1) + (2 * S.L + 1) ≤ S.b * (2 * S.L + 1) := by
              rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ j.2
            have hL := S.hL
            simp only [SndSlot.idx, Fin.val_last, ColoringParams.bS]
            omega
          exact h2 hlt
  .sndAct snd sl lbl c₁ c₂ cDest hlbl hcoords

private def mkRlyInAct (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (k : Fin (2 * S.t + 1)) (hlt : k.1 < 2 * S.t) (sl : RlyInSlot S.L) : S.FVertex :=
  let r := C.routeRelay y hy k
  let m := natBits S.L (y.1 + 1)
  let flip := C.routeFlip y hy k hlt
  let nextCp := C.routeNextCp y k hlt
  have hb_pos : 0 < S.b := by have := S.hb_eq; omega
  let lbl : RlyLbl S.L S.R_net := match sl with
    | .port => .port flip nextCp
    | .msgBit i => .bit (m i)
    | .fwd i => .fwd flip nextCp (m i)
  have hlbl : S.validRlyInLbl r sl lbl := by
    cases sl with
    | port =>
      intro h2t
      have hcp0 := (C.hrt_cp0 y hy).2
      have hk_eq : (⟨k.1 + 1, by omega⟩ : Fin (2 * S.t + 1)) = ⟨2 * S.t, by omega⟩ := Fin.ext h2t
      simpa [lbl, nextCp, routeNextCp, pairOf, hk_eq] using hcp0
    | msgBit _ => trivial
    | fwd _ =>
      intro h2t
      have hcp0 := (C.hrt_cp0 y hy).2
      have hk_eq : (⟨k.1 + 1, by omega⟩ : Fin (2 * S.t + 1)) = ⟨2 * S.t, by omega⟩ := Fin.ext h2t
      simpa [lbl, nextCp, routeNextCp, pairOf, hk_eq] using hcp0
  have hslots : S.rlySlots r = S.bRin := by
    dsimp only [ColoringParams.rlySlots, r, routeRelay]
    have : k.1 ≠ 2 * S.t := by omega
    simp [this]
  let c₁ : Fin S.b := C.coordOf (S.rlyUnitObj r ⟨sl.idx.1, by rw [hslots]; exact sl.idx.2⟩)
  let c₂ : Fin S.b := if h2 : sl.idx.1 + 1 < S.bRin then
    C.coordOf (S.rlyUnitObj r ⟨sl.idx.1 + 1, by rw [hslots]; exact h2⟩)
    else ⟨0, hb_pos⟩
  let cDest : Fin S.b := if sl = .port then
    C.coordOf (S.rlyUnit0 (S.nextRelay r hlt flip nextCp))
    else ⟨0, hb_pos⟩
  .rlyInAct r hlt sl lbl c₁ c₂ cDest hlbl
    (fun h => by
      have hn : ¬ sl.idx.1 + 1 < S.bRin := by omega
      simp only [c₂, hn, ↓reduceDIte])
    (fun h => by simp [cDest, h])

private def mkRlyOutAct (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (sl : RlyOutSlot S.t S.L) : S.FVertex :=
  let k2t : Fin (2 * S.t + 1) := ⟨2 * S.t, by omega⟩
  let r := C.routeRelay y hy k2t
  let a := C.outOf y
  have ha_eq : r.1.2.1 = a := (C.hrt_ends y hy).2
  have hb_pos : 0 < S.b := by have := S.hb_eq; omega
  let x := y.1 + 1
  let m := natBits S.L x
  have hx_lt : x < 2 ^ S.L := by have := y.2; have := S.h2N; omega
  let cbits (d : Fin S.t) : Fin S.L → Bool := natBits S.L (C.cutVal a d)
  let lbl : RlyLbl S.L S.R_net := match sl with
    | .msgBit i => .bit (m i)
    | .cutBit d i => .bit (cbits d i)
    | .piv d =>
        if had : a d = true then
          have hlt : bitsVal S.L (cbits d) < bitsVal S.L m := by
            rw [bitsVal_natBits (C.hcuts_bound y hy d), bitsVal_natBits hx_lt]
            exact C.hcuts_lt y hy d had
          .optPos (some ((bitsVal_lt_iff_msb S.L (cbits d) m).mp hlt).choose)
        else
          have hle : x ≤ C.cutVal a d := C.hcuts_le y hy d (Bool.eq_false_iff.mpr had)
          if hEq : x = C.cutVal a d then .optPos none
          else
            have hlt : bitsVal S.L m < bitsVal S.L (cbits d) := by
              rw [bitsVal_natBits (C.hcuts_bound y hy d), bitsVal_natBits hx_lt]
              dsimp only [x, a] at hle hEq ⊢; omega
            .optPos (some ((bitsVal_lt_iff_msb S.L m (cbits d)).mp hlt).choose)
    | .cmpPair d i => .bitPair (m i) (cbits d i)
  have hlbl : S.validRlyOutLbl r sl lbl := by
    cases sl with
    | piv d =>
      dsimp only [lbl]
      by_cases had : a d = true
      · simp [had, validRlyOutLbl]
      · by_cases hEq : x = C.cutVal a d
        · simp [had, hEq, validRlyOutLbl, ha_eq]
        · simp [had, hEq, validRlyOutLbl]
    | _ => simp [lbl, validRlyOutLbl]
  have hslots : S.rlySlots r = S.bRout := by simp [ColoringParams.rlySlots, r, routeRelay, k2t]
  let c₁ : Fin S.b := C.coordOf (S.rlyUnitObj r ⟨sl.idx.1, by rw [hslots]; exact sl.idx.2⟩)
  let c₂ : Fin S.b := if h2 : sl.idx.1 + 1 < S.bRout then
    C.coordOf (S.rlyUnitObj r ⟨sl.idx.1 + 1, by rw [hslots]; exact h2⟩)
    else ⟨0, hb_pos⟩
  .rlyOutAct r rfl sl lbl c₁ c₂ hlbl
    (fun h => by
      have hn : ¬ sl.idx.1 + 1 < S.bRout := by omega
      simp only [c₂, hn, ↓reduceDIte])

/-! ## 3. The 6-component pin-avoiding vertex set `pinAvoidSet` -/

open Classical in
private def actSnd (C : PinAvoidCtx S Pins) : Finset S.Snd := C.Req.image C.sndOf

open Classical in
private def actRly (C : PinAvoidCtx S Pins) : Finset S.Rly :=
  (C.Req.attach ×ˢ (Finset.univ : Finset (Fin (2 * S.t + 1)))).image
    (fun p => C.routeRelay p.1.1 p.1.2 p.2)

open Classical in
private def IBasic (C : PinAvoidCtx S Pins) : Finset S.FVertex :=
  ((Finset.univ : Finset (Fin S.numBasic)).filter (fun u => S.basicObj u ∉ C.Req)).image
    (fun u => .basic u (C.coordOf (S.basicObj u)))

open Classical in
private def ISndOrd (C : PinAvoidCtx S Pins) : Finset S.FVertex :=
  ((Finset.univ : Finset (S.Snd × Fin (S.bS - 1))).filter
    (fun p => p.1 ∉ C.actSnd ∧ S.sndUnitObj p.1 p.2 ∉ C.Req)).image
    (fun p => .sndOrd p.1 p.2 (C.coordOf (S.sndUnitObj p.1 p.2)))

open Classical in
private def IRlyOrd (C : PinAvoidCtx S Pins) : Finset S.FVertex :=
  ((Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
    (fun p => p.1 ∉ C.actRly ∧ S.rlyUnitObj p.1 p.2 ∉ C.Req)).image
    (fun p => .rlyOrd p.1 p.2 (C.coordOf (S.rlyUnitObj p.1 p.2)))

open Classical in
private def ISndAct (C : PinAvoidCtx S Pins) : Finset S.FVertex :=
  (C.Req.attach ×ˢ (Finset.univ : Finset (SndSlot S.L S.D S.b))).image
    (fun p => C.mkSndAct p.1.1 p.1.2 p.2)

open Classical in
private def IRlyInAct (C : PinAvoidCtx S Pins) : Finset S.FVertex :=
  (C.Req.attach ×ˢ (Finset.univ : Finset (Fin (2 * S.t))) ×ˢ
    (Finset.univ : Finset (RlyInSlot S.L))).image
    (fun p => C.mkRlyInAct p.1.1 p.1.2 p.2.1.castSucc p.2.1.2 p.2.2)

open Classical in
private def IRlyOutAct (C : PinAvoidCtx S Pins) : Finset S.FVertex :=
  (C.Req.attach ×ˢ (Finset.univ : Finset (RlyOutSlot S.t S.L))).image
    (fun p => C.mkRlyOutAct p.1.1 p.1.2 p.2)

open Classical in
private def pinAvoidSet (C : PinAvoidCtx S Pins) : Finset S.FVertex :=
  C.IBasic ∪ C.ISndOrd ∪ C.IRlyOrd ∪ C.ISndAct ∪ C.IRlyInAct ∪ C.IRlyOutAct

/-! ## 4. Dependency agreement & pin disjointness -/

private lemma vDeps_mem (C : PinAvoidCtx S Pins) :
    ∀ w ∈ C.pinAvoidSet, ∀ z c, (z, c) ∈ S.vDeps w → z ∉ C.Req ∧ c = C.coordOf z := by
  intro w hw z c hdep
  simp only [pinAvoidSet, Finset.mem_union] at hw
  rcases hw with (((((h | h) | h) | h) | h) | h)
  · rcases Finset.mem_image.mp h with ⟨u, hu, rfl⟩
    simp only [vDeps, List.mem_singleton, Prod.mk.injEq] at hdep
    rcases hdep with ⟨rfl, rfl⟩
    exact ⟨(Finset.mem_filter.mp hu).2, rfl⟩
  · rcases Finset.mem_image.mp h with ⟨⟨snd, j⟩, hp, rfl⟩
    simp only [vDeps, List.mem_singleton, Prod.mk.injEq] at hdep
    rcases hdep with ⟨rfl, rfl⟩
    exact ⟨(Finset.mem_filter.mp hp).2.2, rfl⟩
  · rcases Finset.mem_image.mp h with ⟨⟨r, j⟩, hp, rfl⟩
    simp only [vDeps, List.mem_singleton, Prod.mk.injEq] at hdep
    rcases hdep with ⟨rfl, rfl⟩
    exact ⟨(Finset.mem_filter.mp hp).2.2, rfl⟩
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, sl⟩, _, rfl⟩
    simp only [mkSndAct, vDeps, List.mem_append] at hdep
    rcases hdep with (h1 | h2) | h3
    · split_ifs at h1 with hpos
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨(C.hsnd_no_pin _ (C.hsnd_good y hy)).2.2.1 _, rfl⟩
      · simp at h1
    · split_ifs at h2 with hlt
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨(C.hsnd_no_pin _ (C.hsnd_good y hy)).2.2.1 _, rfl⟩
      · simp at h2
    · split_ifs at h3 with hport
      · simp only [List.mem_singleton, Prod.mk.injEq] at h3
        rcases h3 with ⟨rfl, rfl⟩
        rw [C.inputRelay_eq_routeRelay0 y hy]
        exact ⟨(C.routeRelay_no_pin y hy ⟨0, by omega⟩).2.2.2 _, rfl⟩
      · simp at h3
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, k, sl⟩, _, rfl⟩
    simp only [mkRlyInAct, vDeps, List.mem_append] at hdep
    rcases hdep with (h1 | h2) | h3
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ⟨(C.routeRelay_no_pin y hy k.castSucc).2.2.2 _, rfl⟩
    · split_ifs at h2 with hlt2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨(C.routeRelay_no_pin y hy k.castSucc).2.2.2 _, rfl⟩
      · simp at h2
    · cases sl <;> simp at h3
      rcases h3 with ⟨rfl, rfl⟩
      rw [C.nextRelay_routeRelay y hy k.castSucc k.2]
      exact ⟨(C.routeRelay_no_pin y hy ⟨k.1 + 1, by omega⟩).2.2.2 _, rfl⟩
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, sl⟩, _, rfl⟩
    simp only [mkRlyOutAct, vDeps, List.mem_append] at hdep
    rcases hdep with h1 | h2
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, rfl⟩
      exact ⟨(C.routeRelay_no_pin y hy ⟨2 * S.t, by omega⟩).2.2.2 _, rfl⟩
    · split_ifs at h2 with hlt2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨(C.routeRelay_no_pin y hy ⟨2 * S.t, by omega⟩).2.2.2 _, rfl⟩
      · simp at h2

private lemma disjoint_pins (C : PinAvoidCtx S Pins) : Disjoint C.pinAvoidSet Pins := by
  rw [Finset.disjoint_left]; intro w hw hwP
  simp only [pinAvoidSet, Finset.mem_union] at hw
  rcases hw with (((((h | h) | h) | h) | h) | h)
  · rcases Finset.mem_image.mp h with ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp hu).2 (C.hReq_basic u _ hwP)
  · rcases Finset.mem_image.mp h with ⟨⟨snd, j⟩, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2.2 (C.hReq_sndOrd snd j _ hwP)
  · rcases Finset.mem_image.mp h with ⟨⟨r, j⟩, hp, rfl⟩
    exact (Finset.mem_filter.mp hp).2.2 (C.hReq_rlyOrd r j _ hwP)
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, sl⟩, _, rfl⟩
    exact (C.hsnd_no_pin (C.sndOf y) (C.hsnd_good y hy)).2.1 _ _ _ _ _ _ _ hwP
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, k, sl⟩, _, rfl⟩
    exact (C.routeRelay_no_pin y hy k.castSucc).2.1 _ _ _ _ _ _ _ _ _ hwP
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, sl⟩, _, rfl⟩
    exact (C.routeRelay_no_pin y hy ⟨2 * S.t, by omega⟩).2.2.1 _ _ _ _ _ _ _ hwP

/-! ## 5. Independence of `pinAvoidSet` -/

private lemma no_mark_edge (C : PinAvoidCtx S Pins)
    {v : S.FVertex} (hv : v ∈ C.pinAvoidSet)
    (y : Fin S.N) (hy : y ∈ C.Req) (sl : SndSlot S.L S.D S.b)
    (j : Fin S.b) (val : ZMod S.p) (hsl : sl = .polySum j (Fin.last S.L))
    (hval : (match C.mkSndAct y hy sl with | .sndAct _ _ lbl _ _ _ _ _ => lbl | _ => .unit) =
      .fieldVal val)
    (z : Fin S.N)
    (hadj : (S.stages (C.sndOf y).1).adj ⟨z.1 + 1, by have := z.2; have := S.h2N; omega⟩
      (C.sndOf y).2.1)
    (heval : (binPoly S.p S.L (z.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) = val) :
    (z, j) ∉ S.vDeps v := by
  intro hdep
  obtain ⟨hz_notReq, hj_eq⟩ := C.vDeps_mem v hv z j hdep
  subst hsl
  have hval_eq : val = (binPoly S.p S.L (y.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) := by
    simp only [mkSndAct, SndLbl.fieldVal.injEq] at hval
    rw [← hval, binPoly, Polynomial.eval_finsetSum]
    have hfilt : (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < (Fin.last S.L).1) =
        Finset.univ := by ext i; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun i _ => by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      split_ifs <;> simp
  rw [hval_eq, hj_eq] at heval
  exact C.hcoord_no_mark z hz_notReq y hy hadj heval.symm

private lemma no_sndLocalConflict (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (sl sl₂ : SndSlot S.L S.D S.b) :
    ¬ S.sndLocalConflict (C.sndOf y) sl
        (match C.mkSndAct y hy sl with | .sndAct _ _ l _ _ _ _ _ => l | _ => .unit)
        sl₂
        (match C.mkSndAct y hy sl₂ with | .sndAct _ _ l _ _ _ _ _ => l | _ => .unit) := by
  intro hconf
  cases sl with
  | port => simp only [sndLocalConflict] at hconf
  | msgBit _ => simp only [sndLocalConflict] at hconf
  | circWire _ => simp only [sndLocalConflict] at hconf
  | polySum _ _ => simp only [sndLocalConflict] at hconf
  | checkPos =>
    cases sl₂ with
    | msgBit k =>
      simp only [mkSndAct, sndLocalConflict] at hconf
      rcases hconf with ⟨rfl, hne_b⟩
      have hx_lt : y.1 + 1 < 2 ^ S.L := by have := y.2; have := S.h2N; omega
      exact hne_b ((bitsVal_pos_iff S.L (natBits S.L (y.1 + 1))).mp
        (by rw [bitsVal_natBits hx_lt]; omega)).choose_spec
    | _ => simp only [mkSndAct, sndLocalConflict] at hconf
  | checkLeN =>
    cases sl₂ with
    | msgBit k =>
      simp only [mkSndAct] at hconf
      split_ifs at hconf with hEq
      · simp only [sndLocalConflict] at hconf
        exact hconf (by rw [hEq])
      · simp only [sndLocalConflict] at hconf
        have hx_lt : y.1 + 1 < 2 ^ S.L := by have := y.2; have := S.h2N; omega
        have hN_lt : S.N < 2 ^ S.L := by have := S.h2N; omega
        have hltN : bitsVal S.L (natBits S.L (y.1 + 1)) < bitsVal S.L (natBits S.L S.N) := by
          rw [bitsVal_natBits hx_lt, bitsVal_natBits hN_lt]; have := y.2; omega
        have hsp := ((bitsVal_lt_iff_msb S.L _ _).mp hltN).choose_spec
        rcases hconf with ⟨hk, hne_b⟩ | ⟨rfl, hnot⟩
        · exact hne_b (hsp.1 k hk)
        · exact hnot hsp.2
    | _ =>
      simp only [mkSndAct] at hconf
      split_ifs at hconf <;> simp only [sndLocalConflict] at hconf
  | checkNotSelf =>
    cases sl₂ with
    | msgBit k =>
      simp only [mkSndAct] at hconf
      split_ifs at hconf with hlo
      · simp only [sndLocalConflict] at hconf
        have hx_lt : y.1 + 1 < 2 ^ S.L := by have := y.2; have := S.h2N; omega
        have hlo_lt : S.selfLo (C.sndOf y) < 2 ^ S.L := by
          have hbS : 2 ≤ S.bS := by dsimp only [ColoringParams.bS]; omega
          have h1 := (S.sndUnitObj (C.sndOf y) ⟨0, by omega⟩).2
          have := S.h2N; dsimp only [sndUnitObj, selfLo] at h1 ⊢; omega
        have hlt : bitsVal S.L (natBits S.L (y.1 + 1)) <
            bitsVal S.L (natBits S.L (S.selfLo (C.sndOf y))) := by
          rw [bitsVal_natBits hx_lt, bitsVal_natBits hlo_lt]; exact hlo
        have hsp := ((bitsVal_lt_iff_msb S.L _ _).mp hlt).choose_spec
        rcases hconf with ⟨hk, hne_b⟩ | ⟨rfl, hnot⟩
        · exact hne_b (hsp.1 k hk)
        · exact hnot hsp.2
      · simp only [sndLocalConflict] at hconf
        have hx_lt : y.1 + 1 < 2 ^ S.L := by have := y.2; have := S.h2N; omega
        have hhi : S.selfHi (C.sndOf y) < y.1 + 1 := (C.req_not_in_selfRange y hy).resolve_left hlo
        have hhi_lt : S.selfHi (C.sndOf y) < 2 ^ S.L := by omega
        have hgt : bitsVal S.L (natBits S.L (S.selfHi (C.sndOf y))) <
            bitsVal S.L (natBits S.L (y.1 + 1)) := by
          rw [bitsVal_natBits hx_lt, bitsVal_natBits hhi_lt]; exact hhi
        have hsp := ((bitsVal_lt_iff_msb S.L _ _).mp hgt).choose_spec
        rcases hconf with ⟨hk, hne_b⟩ | ⟨rfl, hnot⟩
        · exact hne_b (hsp.1 k hk).symm
        · exact hnot hsp.2
    | _ =>
      simp only [mkSndAct] at hconf
      split_ifs at hconf <;> simp only [sndLocalConflict] at hconf
  | circGate g =>
    cases sl₂ with
    | msgBit k =>
      simp only [mkSndAct] at hconf
      split_ifs at hconf with hg
      · simp only [sndLocalConflict] at hconf
        rcases hconf with ⟨_, ⟨hL_eq, hne_b⟩ | ⟨hR_eq, hne_b⟩⟩
        · apply hne_b; rw [BoolCircuit.evalWire]; simp [hL_eq]
        · apply hne_b; rw [BoolCircuit.evalWire]; simp [hR_eq]
      · simp only [sndLocalConflict] at hconf
        rcases hconf with ⟨hg', _⟩; exact hg hg'
    | circWire g' =>
      simp only [mkSndAct] at hconf
      split_ifs at hconf with hg hg'
      · simp only [sndLocalConflict] at hconf
        let circ := (S.stages (C.sndOf y).1).circuit (C.sndOf y).2.1
        have heval_congr : ∀ {w₁ w₂ : ℕ} (h₁ : w₁ < S.L + (S.stages (C.sndOf y).1).numGates)
            (h₂ : w₂ < S.L + (S.stages (C.sndOf y).1).numGates),
            w₁ = w₂ → circ.evalWire (natBits S.L (y.1 + 1)) w₁ h₁ =
              circ.evalWire (natBits S.L (y.1 + 1)) w₂ h₂ := by
          rintro w _ h₁ h₂ rfl; rfl
        rcases hconf with ⟨_, ⟨hL_eq, hne_b⟩ | ⟨hR_eq, hne_b⟩ | ⟨hg_eq, hne_b⟩⟩
        · exact hne_b (heval_congr _ _ hL_eq.symm)
        · exact hne_b (heval_congr _ _ hR_eq.symm)
        · subst hg_eq
          apply hne_b
          rw [BoolCircuit.evalWire]
          have hnot : ¬ (S.L + g'.1 < S.L) := by omega
          simp only [hnot, ↓reduceDIte]
          have hg_sub : (⟨S.L + g'.1 - S.L, by omega⟩ : Fin (S.stages (C.sndOf y).1).numGates) =
              ⟨g'.1, hg⟩ := Fin.ext (Nat.add_sub_cancel_left S.L g'.1)
          have hcong : ∀ g₁ g₂ : Fin (S.stages (C.sndOf y).1).numGates, g₁ = g₂ →
              circ.table g₁
                (circ.evalWire (natBits S.L (y.1 + 1)) (circ.inL g₁).1 (by have := (circ.inL g₁).2; omega))
                (circ.evalWire (natBits S.L (y.1 + 1)) (circ.inR g₁).1 (by have := (circ.inR g₁).2; omega)) =
              circ.table g₂
                (circ.evalWire (natBits S.L (y.1 + 1)) (circ.inL g₂).1 (by have := (circ.inL g₂).2; omega))
                (circ.evalWire (natBits S.L (y.1 + 1)) (circ.inR g₂).1 (by have := (circ.inR g₂).2; omega)) := by
            rintro g₁ _ rfl; rfl
          exact hcong _ _ hg_sub
      · simp only [sndLocalConflict] at hconf
        rcases hconf with ⟨_, ⟨hL_eq, _⟩ | ⟨hR_eq, _⟩ | ⟨rfl, _⟩⟩
        · have := ((S.stages (C.sndOf y).1).circuit (C.sndOf y).2.1).inL ⟨g.1, hg⟩ |>.2; omega
        · have := ((S.stages (C.sndOf y).1).circuit (C.sndOf y).2.1).inR ⟨g.1, hg⟩ |>.2; omega
        · exact hg' hg
      · simp only [sndLocalConflict] at hconf
        rcases hconf with ⟨hg'', _⟩; exact hg hg''
      · simp only [sndLocalConflict] at hconf
        rcases hconf with ⟨hg'', _⟩; exact hg hg''
    | _ =>
      simp only [mkSndAct] at hconf
      split_ifs at hconf <;> simp only [sndLocalConflict] at hconf
  | polyStep j k =>
    cases sl₂ with
    | msgBit k' =>
      simp only [mkSndAct, sndLocalConflict] at hconf
      rcases hconf with ⟨rfl, hne⟩; exact hne rfl
    | polySum j' k' =>
      simp only [mkSndAct, sndLocalConflict] at hconf
      rcases hconf with ⟨rfl, ⟨hk, hne_v⟩ | ⟨hk, hne_v⟩⟩
      · apply hne_v; congr 1; ext i; simp [hk]
      · apply hne_v
        have hfilt : (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < k'.1) =
            insert k ((Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < k.1)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hk]
          constructor
          · intro hi
            by_cases he : i.1 = k.1
            · left; exact Fin.ext he
            · right; omega
          · rintro (rfl | hi) <;> omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    | _ => simp only [mkSndAct, sndLocalConflict] at hconf

private lemma no_rlyOutLocalConflict (C : PinAvoidCtx S Pins) (y : Fin S.N) (hy : y ∈ C.Req)
    (sl sl₂ : RlyOutSlot S.t S.L) :
    ¬ S.rlyOutLocalConflict (C.routeRelay y hy ⟨2 * S.t, by omega⟩) sl
        (match C.mkRlyOutAct y hy sl with | .rlyOutAct _ _ _ l _ _ _ _ => l | _ => .bit false)
        sl₂
        (match C.mkRlyOutAct y hy sl₂ with | .rlyOutAct _ _ _ l _ _ _ _ => l | _ => .bit false) := by
  intro hconf
  cases sl with
  | msgBit _ => simp only [rlyOutLocalConflict] at hconf
  | cutBit _ _ => simp only [rlyOutLocalConflict] at hconf
  | piv _ => simp only [rlyOutLocalConflict] at hconf
  | cmpPair d k =>
    cases sl₂ with
    | msgBit k' =>
      simp only [mkRlyOutAct, rlyOutLocalConflict] at hconf
      rcases hconf with ⟨rfl, hne⟩; exact hne rfl
    | cutBit d' k' =>
      simp only [mkRlyOutAct, rlyOutLocalConflict] at hconf
      rcases hconf with ⟨rfl, rfl, hne⟩; exact hne rfl
    | piv d' =>
      simp only [mkRlyOutAct] at hconf
      have ha_eq : (C.routeRelay y hy ⟨2 * S.t, by omega⟩).1.2.1 = C.outOf y := (C.hrt_ends y hy).2
      have hx_lt : y.1 + 1 < 2 ^ S.L := by have := y.2; have := S.h2N; omega
      by_cases had : C.outOf y d' = true
      · simp only [had, ↓reduceDIte, rlyOutLocalConflict] at hconf
        rcases hconf with ⟨rfl, hcmp⟩
        simp only [ha_eq, had, ↓reduceIte] at hcmp
        have hlt : bitsVal S.L (natBits S.L (C.cutVal (C.outOf y) d)) <
            bitsVal S.L (natBits S.L (y.1 + 1)) := by
          rw [bitsVal_natBits (C.hcuts_bound y hy d), bitsVal_natBits hx_lt]
          exact C.hcuts_lt y hy d had
        have hsp := ((bitsVal_lt_iff_msb S.L _ _).mp hlt).choose_spec
        rcases hcmp with ⟨hk, hne_b⟩ | ⟨rfl, hnot⟩
        · exact hne_b (hsp.1 k hk).symm
        · exact hnot ⟨hsp.2.2, hsp.2.1⟩
      · simp only [had] at hconf
        by_cases hEq : y.1 + 1 = C.cutVal (C.outOf y) d'
        · simp only [hEq, ↓reduceDIte, rlyOutLocalConflict] at hconf
          rcases hconf with ⟨rfl, hcmp⟩
          exact hcmp rfl
        · simp only [hEq, ↓reduceDIte, rlyOutLocalConflict] at hconf
          rcases hconf with ⟨rfl, hcmp⟩
          simp only [ha_eq, had] at hcmp
          have hle : y.1 + 1 ≤ C.cutVal (C.outOf y) d :=
            C.hcuts_le y hy d (Bool.eq_false_iff.mpr had)
          have hlt : bitsVal S.L (natBits S.L (y.1 + 1)) <
              bitsVal S.L (natBits S.L (C.cutVal (C.outOf y) d)) := by
            rw [bitsVal_natBits (C.hcuts_bound y hy d), bitsVal_natBits hx_lt]; omega
          have hsp := ((bitsVal_lt_iff_msb S.L _ _).mp hlt).choose_spec
          rcases hcmp with ⟨hk, hne_b⟩ | ⟨rfl, hnot⟩
          · exact hne_b (hsp.1 k hk)
          · exact hnot hsp.2
    | cmpPair _ _ => simp only [mkRlyOutAct, rlyOutLocalConflict] at hconf

private lemma no_rawEdge_sndAct (C : PinAvoidCtx S Pins)
    (y : Fin S.N) (hy : y ∈ C.Req) (sl : SndSlot S.L S.D S.b)
    {v : S.FVertex} (hv : v ∈ C.pinAvoidSet) (hne : C.mkSndAct y hy sl ≠ v) :
    ¬ S.rawEdge (C.mkSndAct y hy sl) v := by
  intro hraw
  have hv_mem := hv
  simp only [pinAvoidSet, Finset.mem_union] at hv_mem
  rcases hv_mem with (((((h | h) | h) | h) | h) | h)
  · rcases Finset.mem_image.mp h with ⟨u₂, _, rfl⟩
    rcases hraw with ⟨j, val, hsl, hval, z, hadj, heval, hdep⟩ | hfalse
    · exact C.no_mark_edge hv y hy sl j val hsl hval z hadj heval hdep
    · cases sl <;> simp at hfalse
  · rcases Finset.mem_image.mp h with ⟨⟨s₂, j₂⟩, _, rfl⟩
    rcases hraw with ⟨j, val, hsl, hval, z, hadj, heval, hdep⟩ | hfalse
    · exact C.no_mark_edge hv y hy sl j val hsl hval z hadj heval hdep
    · cases sl <;> simp at hfalse
  · rcases Finset.mem_image.mp h with ⟨⟨r₂, j₂⟩, hp₂, rfl⟩
    rcases hraw with ⟨j, val, hsl, hval, z, hadj, heval, hdep⟩ | htrig
    · exact C.no_mark_edge hv y hy sl j val hsl hval z hadj heval hdep
    · cases sl with
      | port =>
        dsimp only at htrig
        have hr_eq : r₂ = C.routeRelay y hy ⟨0, by omega⟩ :=
          htrig.1.trans (C.inputRelay_eq_routeRelay0 y hy)
        exact (Finset.mem_filter.mp hp₂).2.1 (by
          dsimp only
          rw [hr_eq]
          exact Finset.mem_image.mpr
            ⟨(⟨y, hy⟩, ⟨0, by omega⟩),
              Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩)
      | _ => simp at htrig
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y₂, hy₂⟩, sl₂⟩, _, rfl⟩
    rcases hraw with ⟨hs_eq, hsame | hconf⟩ | ⟨j, val, hsl, hval, z, hadj, heval, hdep⟩
    · have hy_eq : y = y₂ := C.hsnd_inj hy hy₂ hs_eq
      subst hy_eq; subst hsame; exact hne rfl
    · have hy_eq : y = y₂ := C.hsnd_inj hy hy₂ hs_eq
      subst hy_eq
      exact C.no_sndLocalConflict y hy sl sl₂ hconf
    · exact C.no_mark_edge hv y hy sl j val hsl hval z hadj heval hdep
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y₂, hy₂⟩, k, sl₂⟩, _, rfl⟩
    rcases hraw with ⟨j, val, hsl, hval, z, hadj, heval, hdep⟩ | hfwd
    · exact C.no_mark_edge hv y hy sl j val hsl hval z hadj heval hdep
    · cases sl with
      | msgBit k' =>
        cases sl₂ with
        | msgBit k'' =>
          dsimp only [mkRlyInAct] at hfwd
          rcases hfwd with ⟨hr_eq, rfl, hne_b⟩
          have hr_eq' : C.routeRelay y₂ hy₂ k.castSucc = C.routeRelay y hy ⟨0, by omega⟩ :=
            hr_eq.trans (C.inputRelay_eq_routeRelay0 y hy)
          have hy_eq : y₂ = y := (C.routeRelay_inj hy₂ hy hr_eq').1
          subst hy_eq; exact hne_b rfl
        | _ => dsimp only [mkRlyInAct] at hfwd
      | _ => dsimp only [mkRlyInAct] at hfwd
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y₂, hy₂⟩, sl₂⟩, _, rfl⟩
    rcases hraw with ⟨j, val, hsl, hval, z, hadj, heval, hdep⟩ | hfalse
    · exact C.no_mark_edge hv y hy sl j val hsl hval z hadj heval hdep
    · dsimp only [mkRlyOutAct] at hfalse
      cases sl <;> exact False.elim hfalse

private lemma no_rawEdge_rlyInAct (C : PinAvoidCtx S Pins)
    (y : Fin S.N) (hy : y ∈ C.Req) (k : Fin (2 * S.t))
    (sl : RlyInSlot S.L) {v : S.FVertex} (hv : v ∈ C.pinAvoidSet)
    (hne : C.mkRlyInAct y hy k.castSucc k.2 sl ≠ v) :
    ¬ S.rawEdge (C.mkRlyInAct y hy k.castSucc k.2 sl) v := by
  intro hraw
  simp only [pinAvoidSet, Finset.mem_union] at hv
  rcases hv with (((((h | h) | h) | h) | h) | h)
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyInAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyInAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨⟨r₂, j₂⟩, hp₂, rfl⟩
    cases sl with
    | port =>
      dsimp only [rawEdge, mkRlyInAct] at hraw
      rw [C.nextRelay_routeRelay y hy k.castSucc k.2] at hraw
      exact (Finset.mem_filter.mp hp₂).2.1 (by
        dsimp only
        rw [hraw.1]
        exact Finset.mem_image.mpr
          ⟨(⟨y, hy⟩, ⟨k.1 + 1, by omega⟩),
            Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩)
    | _ => simp [rawEdge, mkRlyInAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyInAct, mkSndAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y₂, hy₂⟩, k₂, sl₂⟩, _, rfl⟩
    rcases hraw with ⟨hr_eq, hsame | hconf⟩ | hnet
    · obtain ⟨rfl, hk_eq⟩ := C.routeRelay_inj hy hy₂ hr_eq
      dsimp only at hk_eq
      have : k = k₂ := Fin.castSucc_injective _ hk_eq
      subst this; subst hsame; exact hne rfl
    · obtain ⟨rfl, hk_eq⟩ := C.routeRelay_inj hy hy₂ hr_eq
      dsimp only at hk_eq
      have : k = k₂ := Fin.castSucc_injective _ hk_eq
      subst this
      cases sl <;> cases sl₂ <;> simp [rlyInLocalConflict] at hconf
      rcases hconf with ⟨rfl, hne_b⟩; exact hne_b rfl
    · cases sl <;> cases sl₂ <;> dsimp only [mkRlyInAct] at hnet
      · rcases hnet with ⟨hrne, hk_eq, hnext_eq2⟩
        dsimp only [routeRelay] at hk_eq
        have hk' : k = k₂ := Fin.castSucc_injective _ hk_eq
        subst hk'
        rw [C.nextRelay_routeRelay y hy k.castSucc k.2,
          C.nextRelay_routeRelay y₂ hy₂ k.castSucc k.2] at hnext_eq2
        have hy_eq : y = y₂ := (C.routeRelay_inj hy hy₂ hnext_eq2).1
        subst hy_eq; exact hrne rfl
      · rcases hnet with ⟨hr_eq, rfl, hne_b⟩
        rw [C.nextRelay_routeRelay y hy k.castSucc k.2] at hr_eq
        have hy_eq : y₂ = y := (C.routeRelay_inj hy₂ hy hr_eq).1
        subst hy_eq; exact hne_b rfl
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y₂, hy₂⟩, sl₂⟩, _, rfl⟩
    cases sl with
    | fwd k' =>
      cases sl₂ with
      | msgBit k'' =>
        dsimp only [rawEdge, mkRlyInAct, mkRlyOutAct] at hraw
        rcases hraw with ⟨hr_eq, rfl, hne_b⟩
        rw [C.nextRelay_routeRelay y hy k.castSucc k.2] at hr_eq
        have hy_eq : y₂ = y := (C.routeRelay_inj hy₂ hy hr_eq).1
        subst hy_eq; exact hne_b rfl
      | _ => dsimp only [rawEdge, mkRlyInAct, mkRlyOutAct] at hraw
    | _ => dsimp only [rawEdge, mkRlyInAct, mkRlyOutAct] at hraw

private lemma no_rawEdge_rlyOutAct (C : PinAvoidCtx S Pins)
    (y : Fin S.N) (hy : y ∈ C.Req) (sl : RlyOutSlot S.t S.L)
    {v : S.FVertex} (hv : v ∈ C.pinAvoidSet) (hne : C.mkRlyOutAct y hy sl ≠ v) :
    ¬ S.rawEdge (C.mkRlyOutAct y hy sl) v := by
  intro hraw
  simp only [pinAvoidSet, Finset.mem_union] at hv
  rcases hv with (((((h | h) | h) | h) | h) | h)
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyOutAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyOutAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyOutAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyOutAct, mkSndAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyOutAct, mkRlyInAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y₂, hy₂⟩, sl₂⟩, _, rfl⟩
    rcases hraw with ⟨hr_eq, hsame | hconf⟩ | hcut
    · have hy_eq : y = y₂ := (C.routeRelay_inj hy hy₂ hr_eq).1
      subst hy_eq; subst hsame; exact hne rfl
    · have hy_eq : y = y₂ := (C.routeRelay_inj hy hy₂ hr_eq).1
      subst hy_eq
      exact C.no_rlyOutLocalConflict y hy sl sl₂ hconf
    · cases sl with
      | cutBit d k =>
        cases sl₂ with
        | cutBit d' k' =>
          dsimp only [mkRlyOutAct] at hcut
          rcases hcut with ⟨rfl, rfl, hne_b, hpref⟩
          have ha1 : (C.routeRelay y hy ⟨2 * S.t, by omega⟩).1.2.1 = C.outOf y := (C.hrt_ends y hy).2
          have ha2 : (C.routeRelay y₂ hy₂ ⟨2 * S.t, by omega⟩).1.2.1 = C.outOf y₂ := (C.hrt_ends y₂ hy₂).2
          rw [ha1, ha2] at hpref
          have hceq := C.hcuts_agree y hy y₂ hy₂ d hpref
          exact hne_b (by rw [hceq])
        | _ => dsimp only [mkRlyOutAct] at hcut
      | _ => dsimp only [mkRlyOutAct] at hcut

private lemma no_rawEdge (C : PinAvoidCtx S Pins) {u v : S.FVertex}
    (hu : u ∈ C.pinAvoidSet) (hv : v ∈ C.pinAvoidSet) (hne : u ≠ v) :
    ¬ S.rawEdge u v := by
  intro hraw
  have hu_mem := hu
  simp only [pinAvoidSet, Finset.mem_union] at hu_mem
  rcases hu_mem with (((((h | h) | h) | h) | h) | h)
  · rcases Finset.mem_image.mp h with ⟨u₁, _, rfl⟩
    simp only [pinAvoidSet, Finset.mem_union] at hv
    rcases hv with (((((hv | hv) | hv) | hv) | hv) | hv)
    · rcases Finset.mem_image.mp hv with ⟨u₂, _, rfl⟩
      have : u₁ = u₂ := hraw; subst this; exact hne rfl
    all_goals
      rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩
      simp [rawEdge, mkSndAct, mkRlyInAct, mkRlyOutAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨⟨s₁, j₁⟩, hp₁, rfl⟩
    simp only [pinAvoidSet, Finset.mem_union] at hv
    rcases hv with (((((hv | hv) | hv) | hv) | hv) | hv)
    · rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; simp [rawEdge] at hraw
    · rcases Finset.mem_image.mp hv with ⟨⟨s₂, j₂⟩, _, rfl⟩
      rcases hraw with ⟨rfl, rfl⟩; exact hne rfl
    · rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; simp [rawEdge] at hraw
    · rcases Finset.mem_image.mp hv with ⟨⟨⟨y, hy⟩, _⟩, _, rfl⟩
      have hs_eq : s₁ = C.sndOf y := hraw
      exact (Finset.mem_filter.mp hp₁).2.1 (by rw [hs_eq]; exact Finset.mem_image_of_mem _ hy)
    · rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyInAct] at hraw
    · rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; simp [rawEdge, mkRlyOutAct] at hraw
  · rcases Finset.mem_image.mp h with ⟨⟨r₁, j₁⟩, hp₁, rfl⟩
    simp only [pinAvoidSet, Finset.mem_union] at hv
    rcases hv with (((((hv | hv) | hv) | hv) | hv) | hv)
    · rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; simp [rawEdge] at hraw
    · rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; simp [rawEdge] at hraw
    · rcases Finset.mem_image.mp hv with ⟨⟨r₂, j₂⟩, _, rfl⟩
      rcases hraw with ⟨rfl, hj⟩; cases Fin.ext hj; exact hne rfl
    · rcases Finset.mem_image.mp hv with ⟨_, _, rfl⟩; simp [rawEdge, mkSndAct] at hraw
    · rcases Finset.mem_image.mp hv with ⟨⟨⟨y, hy⟩, k, _⟩, _, rfl⟩
      have hr_eq : r₁ = C.routeRelay y hy k.castSucc := hraw
      exact (Finset.mem_filter.mp hp₁).2.1 (by
        dsimp only
        rw [hr_eq]
        exact Finset.mem_image.mpr
          ⟨(⟨y, hy⟩, k.castSucc),
            Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩)
    · rcases Finset.mem_image.mp hv with ⟨⟨⟨y, hy⟩, _⟩, _, rfl⟩
      have hr_eq : r₁ = C.routeRelay y hy ⟨2 * S.t, by omega⟩ := hraw
      exact (Finset.mem_filter.mp hp₁).2.1 (by
        dsimp only
        rw [hr_eq]
        exact Finset.mem_image.mpr
          ⟨(⟨y, hy⟩, ⟨2 * S.t, by omega⟩),
            Finset.mem_product.mpr ⟨Finset.mem_attach _ _, Finset.mem_univ _⟩, rfl⟩)
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, sl⟩, _, rfl⟩
    exact C.no_rawEdge_sndAct y hy sl hv hne hraw
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, k, sl⟩, _, rfl⟩
    exact C.no_rawEdge_rlyInAct y hy k sl hv hne hraw
  · rcases Finset.mem_image.mp h with ⟨⟨⟨y, hy⟩, sl⟩, _, rfl⟩
    exact C.no_rawEdge_rlyOutAct y hy sl hv hne hraw

private lemma indep (C : PinAvoidCtx S Pins) :
    S.FGraph.IsIndepSet (C.pinAvoidSet : Set S.FVertex) := by
  intro u hu v hv hne hadj
  rcases hadj with ⟨_, h | h⟩
  · exact C.no_rawEdge hu hv hne h
  · exact C.no_rawEdge hv hu hne.symm h

/-! ## 6. Exact cardinality `C.pinAvoidSet.card = S.N` -/

open Classical in
private lemma card_pinAvoidSet_split (C : PinAvoidCtx S Pins) :
    C.pinAvoidSet.card = C.IBasic.card + C.ISndOrd.card + C.IRlyOrd.card +
      C.ISndAct.card + C.IRlyInAct.card + C.IRlyOutAct.card := by
  let tag : S.FVertex → ℕ
    | .basic _ _ => 0
    | .sndOrd _ _ _ => 1
    | .rlyOrd _ _ _ => 2
    | .sndAct _ _ _ _ _ _ _ _ => 3
    | .rlyInAct _ _ _ _ _ _ _ _ _ _ => 4
    | .rlyOutAct _ _ _ _ _ _ _ _ => 5
  have ht0 : ∀ w ∈ C.IBasic, tag w = 0 := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; rfl
  have ht1 : ∀ w ∈ C.ISndOrd, tag w = 1 := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; rfl
  have ht2 : ∀ w ∈ C.IRlyOrd, tag w = 2 := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; rfl
  have ht3 : ∀ w ∈ C.ISndAct, tag w = 3 := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; rfl
  have ht4 : ∀ w ∈ C.IRlyInAct, tag w = 4 := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; rfl
  have ht5 : ∀ w ∈ C.IRlyOutAct, tag w = 5 := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨_, _, rfl⟩; rfl
  have hd1 : Disjoint C.IBasic C.ISndOrd := Finset.disjoint_left.mpr fun w h1 h2 => by
    have := ht0 w h1; have := ht1 w h2; omega
  have hd2 : Disjoint (C.IBasic ∪ C.ISndOrd) C.IRlyOrd := Finset.disjoint_left.mpr fun w h1 h2 => by
    have h := ht2 w h2
    rcases Finset.mem_union.mp h1 with h1 | h1
    · have := ht0 w h1; omega
    · have := ht1 w h1; omega
  have hd3 : Disjoint (C.IBasic ∪ C.ISndOrd ∪ C.IRlyOrd) C.ISndAct :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      have h := ht3 w h2
      simp only [Finset.mem_union] at h1
      rcases h1 with ((h1 | h1) | h1)
      · have := ht0 w h1; omega
      · have := ht1 w h1; omega
      · have := ht2 w h1; omega
  have hd4 : Disjoint (C.IBasic ∪ C.ISndOrd ∪ C.IRlyOrd ∪ C.ISndAct) C.IRlyInAct :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      have h := ht4 w h2
      simp only [Finset.mem_union] at h1
      rcases h1 with (((h1 | h1) | h1) | h1)
      · have := ht0 w h1; omega
      · have := ht1 w h1; omega
      · have := ht2 w h1; omega
      · have := ht3 w h1; omega
  have hd5 : Disjoint (C.IBasic ∪ C.ISndOrd ∪ C.IRlyOrd ∪ C.ISndAct ∪ C.IRlyInAct) C.IRlyOutAct :=
    Finset.disjoint_left.mpr fun w h1 h2 => by
      have h := ht5 w h2
      simp only [Finset.mem_union] at h1
      rcases h1 with ((((h1 | h1) | h1) | h1) | h1)
      · have := ht0 w h1; omega
      · have := ht1 w h1; omega
      · have := ht2 w h1; omega
      · have := ht3 w h1; omega
      · have := ht4 w h1; omega
  unfold pinAvoidSet
  rw [Finset.card_union_of_disjoint hd5, Finset.card_union_of_disjoint hd4,
    Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1]

open Classical in
private lemma card_actRly_units (C : PinAvoidCtx S Pins) :
    ((Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
      (fun p => p.1 ∈ C.actRly ∧ S.rlyUnitObj p.1 p.2 ∉ C.Req)).card =
      C.Req.card * (2 * S.t) * S.bRin + C.Req.card * S.bRout := by
  have hcard_eq : ((Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
      (fun p => p.1 ∈ C.actRly ∧ S.rlyUnitObj p.1 p.2 ∉ C.Req)).card =
      ∑ r ∈ C.actRly, S.rlySlots r := by
    have h1 : (Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
        (fun p => p.1 ∈ C.actRly ∧ S.rlyUnitObj p.1 p.2 ∉ C.Req) =
        (Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
          (fun p => p.1 ∈ C.actRly) := by
      ext ⟨r, j⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => h.1, fun hr => ⟨hr, ?_⟩⟩
      rcases Finset.mem_image.mp hr with ⟨⟨⟨y, hy⟩, k⟩, _, rfl⟩
      exact (C.routeRelay_no_pin y hy k).2.2.2 j
    rw [h1]
    have hfib := Finset.card_eq_sum_card_fiberwise (f := Sigma.fst)
      (s := (Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
        (fun p => p.1 ∈ C.actRly))
      (t := C.actRly) (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [hfib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Fintype.card_fin (S.rlySlots r), ← Finset.card_univ]
    refine Finset.card_bij
      (fun p hp => ⟨p.2.1, by
        have := p.2.2; have hfst : p.1 = r := (Finset.mem_filter.mp hp).2; rwa [← hfst]⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ⟨r₁, j₁⟩ h₁ ⟨r₂, j₂⟩ h₂ heq
      have hr₁ : r₁ = r := (Finset.mem_filter.mp h₁).2
      have hr₂ : r₂ = r := (Finset.mem_filter.mp h₂).2
      subst hr₁ hr₂; exact Sigma.ext rfl (heq_of_eq (Fin.ext (congrArg Fin.val heq)))
    · intro j _
      exact ⟨⟨r, j⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩, Fin.ext rfl⟩
  rw [hcard_eq]
  have hinj_ar : Set.InjOn (fun p : {y // y ∈ C.Req} × Fin (2 * S.t + 1) =>
      C.routeRelay p.1.1 p.1.2 p.2)
      (Finset.univ : Finset ({y // y ∈ C.Req} × Fin (2 * S.t + 1))) := by
    intro p₁ _ p₂ _ heq
    obtain ⟨hy, hk⟩ := C.routeRelay_inj p₁.1.2 p₂.1.2 heq
    exact Prod.ext (Subtype.ext hy) hk
  have hAR_eq : C.actRly = (Finset.univ : Finset ({y // y ∈ C.Req} × Fin (2 * S.t + 1))).image
      (fun p => C.routeRelay p.1.1 p.1.2 p.2) := by
    ext r; simp [actRly]
  rw [hAR_eq, Finset.sum_image (fun a ha b hb h => hinj_ar ha hb h), Fintype.sum_prod_type]
  have heach_y : ∀ y : {y // y ∈ C.Req},
      ∑ k : Fin (2 * S.t + 1), S.rlySlots (C.routeRelay y.1 y.2 k) =
        (2 * S.t) * S.bRin + S.bRout := by
    intro y
    rw [Fin.sum_univ_castSucc]
    have hlast : S.rlySlots (C.routeRelay y.1 y.2 (Fin.last (2 * S.t))) = S.bRout := by
      simp [ColoringParams.rlySlots, routeRelay]
    have hinit : ∀ k : Fin (2 * S.t),
        S.rlySlots (C.routeRelay y.1 y.2 k.castSucc) = S.bRin := by
      intro k; dsimp only [ColoringParams.rlySlots, routeRelay]
      have : k.1 ≠ 2 * S.t := by have := k.2; omega
      simp [this]
    simp [hlast, hinit]
  simp [heach_y, mul_add, mul_assoc]

open Classical in
private lemma card_unreq_total (C : PinAvoidCtx S Pins) :
    ((Finset.univ : Finset (Fin S.numBasic)).filter (fun u => S.basicObj u ∉ C.Req)).card +
    ((Finset.univ : Finset (S.Snd × Fin (S.bS - 1))).filter
      (fun p => S.sndUnitObj p.1 p.2 ∉ C.Req)).card +
    ((Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
      (fun p => S.rlyUnitObj p.1 p.2 ∉ C.Req)).card =
    S.N - C.Req.card := by
  let eqv := Equiv.ofBijective S.objMap S.objMap_bijective
  have hcompl : (Finset.univ.filter (fun y : Fin S.N => y ∉ C.Req)).card = S.N - C.Req.card := by
    have h1 : (Finset.univ.filter (fun y : Fin S.N => y ∉ C.Req)) = C.Reqᶜ := by ext y; simp
    rw [h1, Finset.card_compl, Fintype.card_fin]
  rw [← hcompl]
  let T := Fin S.numBasic ⊕ (S.Snd × Fin (S.bS - 1)) ⊕ (Σ r : S.Rly, Fin (S.rlySlots r))
  have hbij_card : (Finset.univ.filter (fun y : Fin S.N => y ∉ C.Req)).card =
      ((Finset.univ : Finset T).filter (fun x => eqv x ∉ C.Req)).card := by
    refine Finset.card_bij (fun y _ => eqv.symm y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hy ⊢
      exact hy
    · intro y₁ _ y₂ _ h; exact eqv.symm.injective h
    · intro x hx
      refine ⟨eqv x, ?_, eqv.symm_apply_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
  conv_rhs => rw [hbij_card, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [← Finset.card_filter, eqv, Equiv.ofBijective_apply, objMap, add_assoc]

open Classical in
private lemma card_eq_N (C : PinAvoidCtx S Pins) : C.pinAvoidSet.card = S.N := by
  rw [C.card_pinAvoidSet_split]
  have hc_basic : C.IBasic.card =
      ((Finset.univ : Finset (Fin S.numBasic)).filter (fun u => S.basicObj u ∉ C.Req)).card :=
    Finset.card_image_of_injective _ (fun a b h => by cases h; rfl)
  have hc_sndOrd : C.ISndOrd.card =
      ((Finset.univ : Finset (S.Snd × Fin (S.bS - 1))).filter
        (fun p => p.1 ∉ C.actSnd ∧ S.sndUnitObj p.1 p.2 ∉ C.Req)).card :=
    Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl)
  have hc_rlyOrd : C.IRlyOrd.card =
      ((Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
        (fun p => p.1 ∉ C.actRly ∧ S.rlyUnitObj p.1 p.2 ∉ C.Req)).card :=
    Finset.card_image_of_injective _ (fun ⟨_, _⟩ ⟨_, _⟩ h => by cases h; rfl)
  have hc_sndAct : C.ISndAct.card = C.Req.card * S.bS := by
    have hinj : Function.Injective (fun p : {y // y ∈ C.Req} × SndSlot S.L S.D S.b =>
        C.mkSndAct p.1.1 p.1.2 p.2) := by
      intro p₁ p₂ heq
      dsimp only [mkSndAct] at heq
      injection heq with hs hsl
      exact Prod.ext (Subtype.ext (C.hsnd_inj p₁.1.2 p₂.1.2 hs)) hsl
    rw [ISndAct, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_attach,
      Finset.card_univ, Fintype.card_congr (sndSlotEquiv S.L S.D S.b), Fintype.card_fin]
    rfl
  have hc_rlyIn : C.IRlyInAct.card = C.Req.card * (2 * S.t) * S.bRin := by
    have hinj : Function.Injective (fun p : {y // y ∈ C.Req} × Fin (2 * S.t) × RlyInSlot S.L =>
        C.mkRlyInAct p.1.1 p.1.2 p.2.1.castSucc p.2.1.2 p.2.2) := by
      intro p₁ p₂ heq
      dsimp only [mkRlyInAct] at heq
      injection heq with hr hsl
      obtain ⟨hy_eq, hk_eq⟩ := C.routeRelay_inj p₁.1.2 p₂.1.2 hr
      exact Prod.ext (Subtype.ext hy_eq) (Prod.ext (Fin.castSucc_injective _ hk_eq) hsl)
    rw [IRlyInAct, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_product,
      Finset.card_attach, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_congr (rlyInSlotEquiv S.L), Fintype.card_fin, ← mul_assoc]
    rfl
  have hc_rlyOut : C.IRlyOutAct.card = C.Req.card * S.bRout := by
    have hinj : Function.Injective (fun p : {y // y ∈ C.Req} × RlyOutSlot S.t S.L =>
        C.mkRlyOutAct p.1.1 p.1.2 p.2) := by
      intro p₁ p₂ heq
      dsimp only [mkRlyOutAct] at heq
      injection heq with hr hsl
      exact Prod.ext (Subtype.ext (C.routeRelay_inj p₁.1.2 p₂.1.2 hr).1) hsl
    rw [IRlyOutAct, Finset.card_image_of_injective _ hinj, Finset.card_product, Finset.card_attach,
      Finset.card_univ, Fintype.card_congr (rlyOutSlotEquiv S.t S.L), Fintype.card_fin]
    rfl
  have hActSnd_units : ((Finset.univ : Finset (S.Snd × Fin (S.bS - 1))).filter
      (fun p => p.1 ∈ C.actSnd ∧ S.sndUnitObj p.1 p.2 ∉ C.Req)).card = C.Req.card * (S.bS - 1) := by
    have heq : (Finset.univ : Finset (S.Snd × Fin (S.bS - 1))).filter
        (fun p => p.1 ∈ C.actSnd ∧ S.sndUnitObj p.1 p.2 ∉ C.Req) =
        C.actSnd ×ˢ (Finset.univ : Finset (Fin (S.bS - 1))) := by
      ext ⟨s, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
      refine ⟨fun h => h.1, fun hs => ⟨hs, ?_⟩⟩
      rcases Finset.mem_image.mp hs with ⟨y, hy, rfl⟩
      exact (C.hsnd_no_pin (C.sndOf y) (C.hsnd_good y hy)).2.2.1 j
    rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin,
      actSnd, Finset.card_image_of_injOn C.hsnd_inj]
  have hActRly_units := C.card_actRly_units
  have hunreq_total := C.card_unreq_total
  have hsplit_snd : ((Finset.univ : Finset (S.Snd × Fin (S.bS - 1))).filter
        (fun p => S.sndUnitObj p.1 p.2 ∉ C.Req)).card =
      C.ISndOrd.card + C.Req.card * (S.bS - 1) := by
    rw [hc_sndOrd, ← hActSnd_units, ← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : p.1 ∈ C.actSnd <;> simp [hp]
    · rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hsplit_rly : ((Finset.univ : Finset (Σ r : S.Rly, Fin (S.rlySlots r))).filter
        (fun p => S.rlyUnitObj p.1 p.2 ∉ C.Req)).card =
      C.IRlyOrd.card + (C.Req.card * (2 * S.t) * S.bRin + C.Req.card * S.bRout) := by
    rw [hc_rlyOrd, ← hActRly_units, ← Finset.card_union_of_disjoint]
    · congr 1; ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : p.1 ∈ C.actRly <;> simp [hp]
    · rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hReq_le_N : C.Req.card ≤ S.N := le_trans C.hReq_le S.hH_le
  have hbS_ge1 : 1 ≤ S.bS := by dsimp only [ColoringParams.bS]; omega
  have hmul : C.Req.card * S.bS = C.Req.card * (S.bS - 1) + C.Req.card := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hbS_ge1]
  rw [hc_basic, hc_sndAct, hc_rlyIn, hc_rlyOut]
  omega

end PinAvoidCtx

/-! ## 7. Main Deletion-Resistance Theorem (`coloring.md` §4) -/

/-- Main deletion-resistance theorem (`coloring.md` §4):
After deleting ANY set `Pins` of at most `S.H` vertices, `FGraph S` still contains
an independent set of size `S.N` disjoint from `Pins`. -/
theorem hasHittingAtLeast_FGraph (S : ColoringSetup) :
    HasHittingAtLeast S.FGraph S.N (S.H + 1) := by
  intro Pins hHit
  by_contra hlt
  push Not at hlt
  obtain ⟨C⟩ := PinAvoidCtx.exists_of_card_le S Pins (by omega)
  obtain ⟨v, hv⟩ := hHit C.pinAvoidSet C.indep C.card_eq_N
  rcases Finset.mem_inter.mp hv with ⟨hvI, hvP⟩
  exact Finset.disjoint_left.mp C.disjoint_pins hvI hvP

end ColoringSetup

end

end DensityFolkman
