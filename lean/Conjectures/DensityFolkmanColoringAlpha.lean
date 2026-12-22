import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanAccounting
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanColoringGraph
import Conjectures.DensityFolkmanColoringBuild
import Conjectures.DensityFolkmanColoringSize
import Conjectures.DensityFolkmanColoringAlphaCert

/-!
# Exact Independence Number `α(FGraph S) = S.N` (`coloring.md` §4 & `routing.md` §§3–5)

Second half of the independence-number proof:
1. Terminal partition bound `|Sfull I| ≤ |Unavail I| + |TrigNonfull I|`
   (`Sfull_card_le`) via `full_senders_terminal_partition` and `fullOut_rmsg_inj`.
2. Local group accounting via `DensityFolkmanAccounting` (`basic_group_bound`,
   `snd_group_bound`, `rly_group_bound`) summed via `objMap_bijective`
   (`card_indep_FGraph_le`).
3. Exact independence number `hasIndepNum_FGraph : HasIndepNum S.FGraph S.N`.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

namespace ColoringSetup

variable (S : ColoringSetup)

private lemma Sfull_card_le {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) :
    (S.Sfull I).card ≤ (S.Unavail I).card + (S.TrigNonfull I).card := by
  classical
  let targetOf : S.Snd → Fin S.N := fun snd =>
    if h : snd ∈ S.Sfull I then (S.full_snd_cert hI h).choose else ⟨0, by have := S.hN; omega⟩
  let rmsgBits : S.Rly → Fin S.L → Bool := fun r k =>
    if h : S.isRlyFull I r = true then (S.rly_bit_ex hI r h k).choose else false
  let rmsg : S.Rly → ℕ := fun r => bitsVal S.L (rmsgBits r)
  let rnext : S.Rly → S.Rly := fun r =>
    if h : S.isRlyFull I r = true ∧ r.1.1.1 < 2 * S.t then
      let p := (S.rly_port_ex hI r h.1 h.2).choose
      S.nextRelay r h.2 p.1 p.2
    else r
  obtain ⟨term, hterm_inj, hterm_spec⟩ :=
    full_senders_terminal_partition (L := 2 * S.t) (S_full := S.Sfull I)
      (dest := fun snd => S.inputRelay (S.privIn snd))
      (smsg := fun snd => (targetOf snd).1 + 1)
      (col := fun r => r.1.1.1)
      (isFull := S.isRlyFull I)
      (next := rnext)
      (rmsg := rmsg)
      (trig := S.rlyTrig I)
      (fun _ _ => rfl)
      (fun snd hsnd => by
        obtain ⟨v, hv, hport⟩ := (S.full_snd_cert hI hsnd).choose_spec.2.2
        have hvI := (Finset.mem_filter.mp hv).1; have hvS := (Finset.mem_filter.mp hv).2
        cases v <;> simp at hvS hport
        rename_i sl _ _ _ _ _ _
        cases sl <;> simp at hport
        subst hvS
        exact ⟨_, hvI, rfl⟩)
      (fun s₁ _ s₂ _ heq => S.privIn_inj (congrArg (fun r : S.Rly => r.1.2.1) heq))
      (fun snd hsnd hfull0 => by
        have hbits : rmsgBits (S.inputRelay (S.privIn snd)) = natBits S.L ((targetOf snd).1 + 1) := by
          ext k
          simp only [rmsgBits, hfull0, ↓reduceDIte]
          obtain ⟨c₁, c₂, cD, hlbl, hc₂, hcD, hr_mem⟩ :=
            (S.rly_bit_ex hI (S.inputRelay (S.privIn snd)) hfull0 k).choose_spec.1
              (by dsimp only [inputRelay]; have := S.ht1; omega)
          obtain ⟨v, hv, hvbit⟩ := (S.full_snd_cert hI hsnd).choose_spec.2.1 k
          have hvI := (Finset.mem_filter.mp hv).1; have hvS := (Finset.mem_filter.mp hv).2
          cases v <;> simp at hvS hvbit
          rename_i s' sl lbl _ _ _ _ _
          cases sl <;> cases lbl <;> simp at hvbit
          rcases hvbit with ⟨rfl, rfl⟩; rcases hvS with rfl
          have htarget_eq : (S.full_snd_cert hI hsnd).choose = targetOf s' := by
            simp [targetOf, hsnd]
          rw [htarget_eq] at hvI
          by_contra hne
          exact hI hvI hr_mem (by intro h; cases h) ⟨(by intro h; cases h),
            Or.inl (Or.inr ⟨rfl, rfl, Ne.symm hne⟩)⟩
        dsimp only [rmsg]; rw [hbits]
        exact bitsVal_natBits (by have := (targetOf snd).2; have := S.h2N; omega))
      (fun r hfull hlt => by simp [rnext, hfull, hlt, nextRelay])
      (fun r hfull hlt hfull' => by
        have hbits : rmsgBits (rnext r) = rmsgBits r := by
          ext k
          simp only [rmsgBits, hfull, hfull', ↓reduceDIte]
          let p₀ := (S.rly_port_ex hI r hfull hlt).choose
          have hp₀_in := (S.rly_port_ex hI r hfull hlt).choose_spec
          have hrnext_eq : rnext r = S.nextRelay r hlt p₀.1 p₀.2 := by
            simp [rnext, hfull, hlt, p₀]
          obtain ⟨flbl, fc₁, fc₂, fcD, fhlbl, fhc₂, fhcD, hfwd⟩ :=
            (S.rly_slots_full hI r hfull).1 hlt (.fwd k)
          cases flbl <;> simp [validRlyInLbl] at fhlbl
          rename_i ff fcp fb
          obtain ⟨_, _, _, _, _, _, hport_mem⟩ := hp₀_in
          have hfc_eq : (ff, fcp) = p₀ := by
            by_contra hne
            exact hI hfwd hport_mem (by intro h; cases h)
              ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr hne⟩)⟩
          obtain ⟨_, _, _, _, _, _, hmsg_mem⟩ := (S.rly_bit_ex hI r hfull k).choose_spec.1 hlt
          have hfb_eq : fb = (S.rly_bit_ex hI r hfull k).choose := by
            by_contra hne
            exact hI hfwd hmsg_mem (by intro h; cases h)
              ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, hne⟩⟩)⟩
          have hrnext_eq2 : rnext r = S.nextRelay r hlt ff fcp := by
            rw [hrnext_eq, ← hfc_eq]
          have hrne : r ≠ rnext r := fun heq => by
            have := congrArg (fun q : S.Rly => q.1.1.1) heq
            simp [rnext, hfull, hlt, nextRelay] at this
          by_cases hlt' : (rnext r).1.1.1 < 2 * S.t
          · obtain ⟨dc₁, dc₂, dcD, dhlbl, dhc₂, dhcD, hdest_mem⟩ :=
              (S.rly_bit_ex hI (rnext r) hfull' k).choose_spec.1 hlt'
            have hne_v :
                FVertex.rlyInAct r hlt (.fwd k) (.fwd ff fcp fb) fc₁ fc₂ fcD fhlbl fhc₂ fhcD ≠
                FVertex.rlyInAct (rnext r) hlt' (.msgBit k)
                  (.bit (S.rly_bit_ex hI (rnext r) hfull' k).choose)
                  dc₁ dc₂ dcD dhlbl dhc₂ dhcD := fun h => by injection h with h1; exact hrne h1
            by_contra hne
            exact hI hfwd hdest_mem hne_v
              ⟨hne_v, Or.inl (Or.inr ⟨hrnext_eq2, rfl, by rw [hfb_eq]; exact Ne.symm hne⟩)⟩
          · have heq' : (rnext r).1.1.1 = 2 * S.t := by have := (rnext r).1.1.2; omega
            obtain ⟨_, _, _, _, hdest_mem⟩ := (S.rly_bit_ex hI (rnext r) hfull' k).choose_spec.2 heq'
            by_contra hne
            exact hI hfwd hdest_mem (by intro h; cases h)
              ⟨(by intro h; cases h), Or.inl ⟨hrnext_eq2, rfl, by rw [hfb_eq]; exact Ne.symm hne⟩⟩
        dsimp only [rmsg]; rw [hbits])
      (fun r hfull hlt => by
        obtain ⟨c₁, c₂, cD, hlbl, hc₂, hcD, hmem⟩ := (S.rly_port_ex hI r hfull hlt).choose_spec
        refine ⟨_, hmem, ?_⟩
        simp [isPortTo, rnext, hfull, hlt])
      (fun r₁ r₂ hfull₁ hfull₂ hlt₁ hlt₂ heq => by
        by_contra hne
        have hcol_eq : r₁.1.1 = r₂.1.1 := by
          have h1 := congrArg (fun r : S.Rly => r.1.1.1) heq
          simp only [rnext, hfull₁, hfull₂, hlt₁, hlt₂, and_self, ↓reduceDIte, nextRelay] at h1
          exact Fin.ext (by omega)
        obtain ⟨_, _, _, _, _, _, hp₁⟩ := (S.rly_port_ex hI r₁ hfull₁ hlt₁).choose_spec
        obtain ⟨_, _, _, _, _, _, hp₂⟩ := (S.rly_port_ex hI r₂ hfull₂ hlt₂).choose_spec
        simp only [rnext, hfull₁, hfull₂, hlt₁, hlt₂, and_self, ↓reduceDIte] at heq
        exact hI hp₁ hp₂ (by intro h; cases h; exact hne rfl)
          ⟨(by intro h; cases h; exact hne rfl), Or.inl (Or.inr ⟨hne, hcol_eq, heq⟩)⟩)
  let FullOut : Finset S.Rly :=
    Finset.univ.filter (fun r => r.1.1.1 = 2 * S.t ∧ S.isRlyFull I r = true)
  have hFullOut_inj : Set.InjOn rmsg (FullOut : Set S.Rly) := S.fullOut_rmsg_inj hI
  let S_succ := (S.Sfull I).filter (fun snd => S.isRlyFull I (term snd) = true)
  let S_fail := (S.Sfull I).filter (fun snd => S.isRlyFull I (term snd) = false)
  have hS_split : (S.Sfull I).card = S_succ.card + S_fail.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S.Sfull I)
      (p := fun snd => S.isRlyFull I (term snd) = true)
    simpa [S_succ, S_fail, Bool.not_eq_true] using h.symm
  have hS_succ_le : S_succ.card ≤ (S.Unavail I).card := by
    refine Finset.card_le_card_of_injOn targetOf (fun snd hsnd => ?_) (fun s₁ hs₁ s₂ hs₂ heq => ?_)
    · have hf := (Finset.mem_filter.mp hsnd).1
      simpa [targetOf, hf] using (S.full_snd_cert hI hf).choose_spec.1
    · have hf₁ := (Finset.mem_filter.mp hs₁).1
      have hf₂ := (Finset.mem_filter.mp hs₂).1
      have htr₁ := (Finset.mem_filter.mp hs₁).2
      have htr₂ := (Finset.mem_filter.mp hs₂).2
      have hsp₁ := (hterm_spec s₁ hf₁).2.resolve_right (by simp [htr₁])
      have hsp₂ := (hterm_spec s₂ hf₂).2.resolve_right (by simp [htr₂])
      have hfo₁ : term s₁ ∈ FullOut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp₁.1, hsp₁.2.1⟩
      have hfo₂ : term s₂ ∈ FullOut := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsp₂.1, hsp₂.2.1⟩
      have hmsg_eq : rmsg (term s₁) = rmsg (term s₂) := by
        rw [hsp₁.2.2, hsp₂.2.2, heq]
      exact hterm_inj hf₁ hf₂ (hFullOut_inj hfo₁ hfo₂ hmsg_eq)
  have hS_fail_le : S_fail.card ≤ (S.TrigNonfull I).card := by
    refine Finset.card_le_card_of_injOn term (fun snd hsnd => ?_)
      (fun s₁ hs₁ s₂ hs₂ heq =>
        hterm_inj (Finset.mem_filter.mp hs₁).1 (Finset.mem_filter.mp hs₂).1 heq)
    have hf := (Finset.mem_filter.mp hsnd).1
    have hfl := (Finset.mem_filter.mp hsnd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hterm_spec snd hf).1, hfl⟩
  omega

private lemma basic_group_bound {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) (u : Fin S.numBasic) :
    (S.Ibasic I u).card + (if S.basicObj u ∈ S.Unavail I then 1 else 0) ≤ 1 := by
  classical
  by_cases hu : S.basicObj u ∈ S.Unavail I
  · simp only [hu, ↓reduceIte]
    have hemp : S.Ibasic I u = ∅ := by
      ext v; simp only [Ibasic, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hvI hv; cases v <;> simp at hv
      rename_i u' c; subst hv
      exact (Finset.mem_filter.mp hu).2 _ hvI c (by simp [vDeps])
    simp [hemp]
  · simp only [hu, ↓reduceIte, add_zero]
    by_contra hgt; push Not at hgt
    obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Finset.one_lt_card.mp hgt
    have h1 := (Finset.mem_filter.mp hv₁).2; have h2 := (Finset.mem_filter.mp hv₂).2
    cases v₁ <;> cases v₂ <;> simp at h1 h2; subst h1 h2
    exact hI (Finset.mem_filter.mp hv₁).1 (Finset.mem_filter.mp hv₂).1 hne ⟨hne, Or.inl rfl⟩

private lemma snd_group_bound {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) (snd : S.Snd) :
    (S.IsndOrd I snd).card + (S.IsndAct I snd).card +
      (Finset.univ.filter (fun j : Fin (S.bS - 1) => S.sndUnitObj snd j ∈ S.Unavail I)).card ≤
      (S.bS - 1) + (if snd ∈ S.Sfull I then 1 else 0) := by
  classical
  let Usnd : Finset (Fin (S.bS - 1)) :=
    Finset.univ.filter (fun j => S.sndUnitObj snd j ∈ S.Unavail I)
  change (S.IsndOrd I snd).card + (S.IsndAct I snd).card + Usnd.card ≤ _
  by_cases hact : (S.IsndAct I snd).Nonempty
  · have hord0 : (S.IsndOrd I snd).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨w, hw⟩ := hact
      have hvI := (Finset.mem_filter.mp hv).1; have hvS := (Finset.mem_filter.mp hv).2
      have hwI := (Finset.mem_filter.mp hw).1; have hwS := (Finset.mem_filter.mp hw).2
      cases v <;> cases w <;> simp at hvS hwS; subst hvS hwS
      exact hI hvI hwI (by intro h; cases h) ⟨(by intro h; cases h), Or.inl rfl⟩
    rw [hord0, zero_add, S.card_IsndAct_eq hI snd]
    have hbS_eq : (S.bS - 1) + 1 = S.bS := by dsimp only [ColoringParams.bS]; omega
    let A : Finset (Fin ((S.bS - 1) + 1)) :=
      (S.sndSlotSet I snd).image (fun sl => ⟨sl.idx.1, by rw [hbS_eq]; exact sl.idx.2⟩)
    have hA_card : A.card = (S.sndSlotSet I snd).card :=
      Finset.card_image_of_injective _ (fun a b h =>
        SndSlot.idx_injective (Fin.ext (congrArg (Fin.val (n := (S.bS - 1) + 1)) h)))
    have hdisj : Disjoint A (senderHitSlots Usnd) := by
      rw [Finset.disjoint_left]
      intro slot hA hHit
      rcases Finset.mem_image.mp hA with ⟨sl, hsl, rfl⟩
      rcases (Finset.mem_filter.mp hsl).2 with ⟨v, hv, hvsl⟩
      have hvI := (Finset.mem_filter.mp hv).1; have hvS := (Finset.mem_filter.mp hv).2
      cases v <;> simp at hvS hvsl
      rename_i s' sl' lbl' c₁' c₂' cD' hl' hc'
      rcases hvS with rfl; rcases hvsl with rfl
      rcases Finset.mem_union.mp hHit with hL | hR
      · rcases Finset.mem_image.mp hL with ⟨j, hj, hjeq⟩
        have hj_un := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
        have hval := congrArg Fin.val hjeq
        dsimp only [Fin.val_castSucc] at hval
        have hlt : sl'.idx.1 < S.bS - 1 := by have := j.2; omega
        have hj_eq : (⟨sl'.idx.1, hlt⟩ : Fin (S.bS - 1)) = j := Fin.ext hval.symm
        exact hj_un _ hvI c₂' (by
          simp only [vDeps, hlt, ↓reduceDIte, hj_eq, List.mem_append, List.mem_singleton]
          exact Or.inl (Or.inr trivial))
      · rcases Finset.mem_image.mp hR with ⟨j, hj, hjeq⟩
        have hj_un := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
        have hval := congrArg Fin.val hjeq
        dsimp only [Fin.val_succ] at hval
        have hpos : 0 < sl'.idx.1 := by omega
        have hj_eq : (⟨sl'.idx.1 - 1, by
            have := sl'.idx.2; dsimp only [ColoringParams.bS] at *; omega⟩ :
            Fin (S.bS - 1)) = j := Fin.ext (by dsimp only; omega)
        exact hj_un _ hvI c₁' (by
          simp only [vDeps, hpos, ↓reduceDIte, hj_eq, List.mem_append, List.mem_singleton]
          exact Or.inl (Or.inl trivial))
    have hbound := sender_active_card_le Usnd A hdisj
    rw [hA_card] at hbound
    by_cases hfull : snd ∈ S.Sfull I
    · simp only [hfull, ↓reduceIte]
      by_cases hU : Usnd.Nonempty
      · simp only [hU, ↓reduceIte] at hbound; omega
      · simp only [hU, ↓reduceIte] at hbound; omega
    · simp only [hfull, ↓reduceIte, add_zero]
      have hlt : (S.sndSlotSet I snd).card < S.bS := by
        have hle : (S.sndSlotSet I snd).card ≤ S.bS := by
          have := Finset.card_le_univ (S.sndSlotSet I snd)
          rwa [Fintype.card_congr (sndSlotEquiv S.L S.D S.b), Fintype.card_fin] at this
        have hne : (S.sndSlotSet I snd).card ≠ S.bS := fun heq =>
          hfull (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        omega
      by_cases hU : Usnd.Nonempty
      · simp only [hU, ↓reduceIte] at hbound; omega
      · have hU0 : Usnd.card = 0 :=
          Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hU)
        omega
  · have hact0 : (S.IsndAct I snd).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hact)
    rw [hact0, add_zero]
    let slotOf : S.FVertex → Fin (S.bS - 1)
      | .sndOrd _ j _ => j
      | _ => ⟨0, by dsimp only [ColoringParams.bS]; omega⟩
    have hinj : Set.InjOn slotOf (S.IsndOrd I snd : Set S.FVertex) := by
      intro u hu v hv heq
      by_contra hne
      have huI := (Finset.mem_filter.mp hu).1; have hvI := (Finset.mem_filter.mp hv).1
      have huS := (Finset.mem_filter.mp hu).2; have hvS := (Finset.mem_filter.mp hv).2
      cases u <;> cases v <;> simp at huS hvS; subst huS hvS
      exact hI huI hvI hne ⟨hne, Or.inl ⟨rfl, heq⟩⟩
    have hdisj : Disjoint ((S.IsndOrd I snd).image slotOf) Usnd := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨v, hv, rfl⟩
      have hvI := (Finset.mem_filter.mp hv).1; have hvS := (Finset.mem_filter.mp hv).2
      cases v <;> simp at hvS
      rename_i s' j' c'; rcases hvS with rfl
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).2).2 _ hvI c' (by simp [vDeps, slotOf])
    have hle : ((S.IsndOrd I snd).image slotOf ∪ Usnd).card ≤ S.bS - 1 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ ((S.IsndOrd I snd).image slotOf ∪ Usnd)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj] at hle
    omega

private lemma rly_group_bound {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) (r : S.Rly) :
    (S.IrlyOrd I r).card + (S.IrlyAct I r).card +
      (Finset.univ.filter (fun j : Fin (S.rlySlots r) => S.rlyUnitObj r j ∈ S.Unavail I)).card +
      (if r ∈ S.TrigNonfull I then 1 else 0) ≤ S.rlySlots r := by
  classical
  let Urly : Finset (Fin (S.rlySlots r)) :=
    Finset.univ.filter (fun j => S.rlyUnitObj r j ∈ S.Unavail I)
  change (S.IrlyOrd I r).card + (S.IrlyAct I r).card + Urly.card + _ ≤ _
  have hbr_pos : 0 < S.rlySlots r := by
    dsimp only [ColoringParams.rlySlots, ColoringParams.bRin, ColoringParams.bRout]
    split_ifs <;> have := S.hL <;> omega
  have htrig_not0 : S.rlyTrig I r → (⟨0, hbr_pos⟩ : Fin (S.rlySlots r)) ∉ Urly := by
    rintro ⟨v, hvI, hvport⟩ hmem0
    have hun0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hmem0).2).2
    cases v <;> simp [isPortTo] at hvport
    · rename_i s' sl lbl c₁ c₂ cDest hlbl hco
      cases sl <;> simp at hvport
      subst hvport
      exact hun0 _ hvI cDest (by simp [vDeps, rlyUnit0])
    · rename_i r' hlt sl lbl c₁ c₂ cDest hlbl hc₂ hcD
      cases sl <;> cases lbl <;> simp at hvport
      subst hvport
      exact hun0 _ hvI cDest (by simp [vDeps, rlyUnit0])
  by_cases hact : (S.IrlyAct I r).Nonempty
  · have hord0 : (S.IrlyOrd I r).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv
      obtain ⟨w, hw⟩ := hact
      have hvI := (Finset.mem_filter.mp hv).1; have hvR := (Finset.mem_filter.mp hv).2
      have hwI := (Finset.mem_filter.mp hw).1; have hwR := (Finset.mem_filter.mp hw).2
      cases v <;> cases w <;> simp at hvR hwR <;> subst hvR hwR
      · exact hI hvI hwI (by intro h; cases h) ⟨(by intro h; cases h), Or.inl rfl⟩
      · exact hI hvI hwI (by intro h; cases h) ⟨(by intro h; cases h), Or.inl rfl⟩
    rw [hord0, zero_add]
    let slotIdxOf : S.FVertex → Fin (S.rlySlots r) := fun v =>
      match v with
      | .rlyInAct _ _ sl _ _ _ _ _ _ _ =>
          if h : sl.idx.1 < S.rlySlots r then ⟨sl.idx.1, h⟩ else ⟨0, hbr_pos⟩
      | .rlyOutAct _ _ sl _ _ _ _ _ =>
          if h : sl.idx.1 < S.rlySlots r then ⟨sl.idx.1, h⟩ else ⟨0, hbr_pos⟩
      | _ => ⟨0, hbr_pos⟩
    have hinj : Set.InjOn slotIdxOf (S.IrlyAct I r : Set S.FVertex) := by
      intro u hu v hv heq
      by_contra hne
      have huI := (Finset.mem_filter.mp hu).1; have hvI := (Finset.mem_filter.mp hv).1
      have huR := (Finset.mem_filter.mp hu).2; have hvR := (Finset.mem_filter.mp hv).2
      cases u <;> cases v <;> simp at huR hvR
      · rename_i r₁ hlt₁ sl₁ l₁ c₁ c₂ cD₁ hl₁ hc₂₁ hcD₁ r₂ hlt₂ sl₂ l₂ d₁ d₂ dD₂ hl₂ hc₂₂ hcD₂
        rcases huR with rfl; rcases hvR with rfl
        have hslots : S.rlySlots r₂ = S.bRin := by
          dsimp only [ColoringParams.rlySlots]
          split_ifs with h
          · omega
          · rfl
        have h1 : sl₁.idx.1 < S.rlySlots r₂ := by rw [hslots]; exact sl₁.idx.2
        have h2 : sl₂.idx.1 < S.rlySlots r₂ := by rw [hslots]; exact sl₂.idx.2
        have hval := congrArg Fin.val heq
        simp only [slotIdxOf, h1, h2, ↓reduceDIte] at hval
        exact hI huI hvI hne ⟨hne, Or.inl (Or.inl ⟨rfl, Or.inl (RlyInSlot.idx_bijective.1 (Fin.ext hval))⟩)⟩
      · rcases huR with rfl; rcases hvR with rfl; omega
      · rcases huR with rfl; rcases hvR with rfl; omega
      · rename_i r₁ heq₁ sl₁ l₁ c₁ c₂ hl₁ hc₂₁ r₂ heq₂ sl₂ l₂ d₁ d₂ hl₂ hc₂₂
        rcases huR with rfl; rcases hvR with rfl
        have hslots : S.rlySlots r₂ = S.bRout := by
          dsimp only [ColoringParams.rlySlots]; simp [heq₂]
        have h1 : sl₁.idx.1 < S.rlySlots r₂ := by rw [hslots]; exact sl₁.idx.2
        have h2 : sl₂.idx.1 < S.rlySlots r₂ := by rw [hslots]; exact sl₂.idx.2
        have hval := congrArg Fin.val heq
        simp only [slotIdxOf, h1, h2, ↓reduceDIte] at hval
        exact hI huI hvI hne ⟨hne, Or.inl (Or.inl ⟨rfl, Or.inl (RlyOutSlot.idx_bijective.1 (Fin.ext hval))⟩)⟩
    let A := (S.IrlyAct I r).image slotIdxOf
    have hA_card : A.card = (S.IrlyAct I r).card := Finset.card_image_of_injOn hinj
    have hdisj : Disjoint A (relayHitSlots Urly) := by
      rw [Finset.disjoint_left]; intro idx hA hHit
      rcases Finset.mem_image.mp hA with ⟨v, hv, rfl⟩
      have hvI := (Finset.mem_filter.mp hv).1; have hvR := (Finset.mem_filter.mp hv).2
      rcases Finset.mem_union.mp hHit with hSelf | hPred
      · have hun := (Finset.mem_filter.mp (Finset.mem_filter.mp hSelf).2).2
        cases v <;> simp at hvR
        · rename_i r' hlt sl l c₁ c₂ cD hl hc₂ hcD
          rcases hvR with rfl
          have hslots : S.rlySlots r' = S.bRin := by
            dsimp only [ColoringParams.rlySlots]
            split_ifs with h
            · omega
            · rfl
          have hlt' : sl.idx.1 < S.rlySlots r' := by rw [hslots]; exact sl.idx.2
          simp only [slotIdxOf, hlt', ↓reduceDIte] at hun
          exact hun _ hvI c₁ (by simp [vDeps])
        · rename_i r' heq' sl l c₁ c₂ hl hc₂
          rcases hvR with rfl
          have hslots : S.rlySlots r' = S.bRout := by
            dsimp only [ColoringParams.rlySlots]; simp [heq']
          have hlt' : sl.idx.1 < S.rlySlots r' := by rw [hslots]; exact sl.idx.2
          simp only [slotIdxOf, hlt', ↓reduceDIte] at hun
          exact hun _ hvI c₁ (by simp [vDeps])
      · rcases Finset.mem_image.mp hPred with ⟨j, hj, hjeq⟩
        rcases Finset.mem_filter.mp hj with ⟨hjU, hjpos⟩
        have hun := (Finset.mem_filter.mp (Finset.mem_filter.mp hjU).2).2
        cases v <;> simp at hvR
        · rename_i r' hlt sl l c₁ c₂ cD hl hc₂ hcD
          rcases hvR with rfl
          have hslots : S.rlySlots r' = S.bRin := by
            dsimp only [ColoringParams.rlySlots]
            split_ifs with h
            · omega
            · rfl
          have hlt' : sl.idx.1 < S.rlySlots r' := by rw [hslots]; exact sl.idx.2
          have hidx_eq : j.1 - 1 = sl.idx.1 := by
            have := congrArg Fin.val hjeq
            simp only [slotIdxOf, hlt', ↓reduceDIte] at this; exact this
          have hj_lt : j.1 < S.bRin := Nat.lt_of_lt_of_eq j.2 hslots
          have hsucc_lt : sl.idx.1 + 1 < S.bRin := by omega
          have hj_eq : (⟨sl.idx.1 + 1, by rw [hslots]; exact hsucc_lt⟩ : Fin (S.rlySlots r')) = j :=
            Fin.ext (by dsimp only; omega)
          exact hun _ hvI c₂ (by
            simp only [vDeps, hsucc_lt, ↓reduceDIte, hj_eq, List.mem_append, List.mem_singleton]
            exact Or.inl (Or.inr trivial))
        · rename_i r' heq' sl l c₁ c₂ hl hc₂
          rcases hvR with rfl
          have hslots : S.rlySlots r' = S.bRout := by
            dsimp only [ColoringParams.rlySlots]; simp [heq']
          have hlt' : sl.idx.1 < S.rlySlots r' := by rw [hslots]; exact sl.idx.2
          have hidx_eq : j.1 - 1 = sl.idx.1 := by
            have := congrArg Fin.val hjeq
            simp only [slotIdxOf, hlt', ↓reduceDIte] at this; exact this
          have hj_lt : j.1 < S.bRout := Nat.lt_of_lt_of_eq j.2 hslots
          have hsucc_lt : sl.idx.1 + 1 < S.bRout := by omega
          have hj_eq : (⟨sl.idx.1 + 1, by rw [hslots]; exact hsucc_lt⟩ : Fin (S.rlySlots r')) = j :=
            Fin.ext (by dsimp only; omega)
          exact hun _ hvI c₂ (by
            simp only [vDeps, hsucc_lt, ↓reduceDIte, hj_eq, List.mem_append, List.mem_singleton]
            exact Or.inr trivial)
    by_cases htnf : r ∈ S.TrigNonfull I
    · simp only [htnf, ↓reduceIte]
      rcases (Finset.mem_filter.mp htnf).2 with ⟨htr, hnf⟩
      have hnonfull : A.card < S.rlySlots r := by
        have hle : A.card ≤ S.rlySlots r := by
          simpa [Fintype.card_fin] using Finset.card_le_univ A
        have hne : (S.IrlyAct I r).card ≠ S.rlySlots r := of_decide_eq_false hnf
        omega
      have hb := relay_triggered_nonfull_active_le hbr_pos Urly A hdisj (htrig_not0 htr) hnonfull
      omega
    · simp only [htnf, ↓reduceIte, add_zero]
      have hb := relay_active_card_le Urly A hdisj
      omega
  · have hact0 : (S.IrlyAct I r).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hact)
    rw [hact0, add_zero]
    let slotOf : S.FVertex → Fin (S.rlySlots r)
      | .rlyOrd _ j _ => if h : j.1 < S.rlySlots r then ⟨j.1, h⟩ else ⟨0, hbr_pos⟩
      | _ => ⟨0, hbr_pos⟩
    have hinj : Set.InjOn slotOf (S.IrlyOrd I r : Set S.FVertex) := by
      intro u hu v hv heq
      by_contra hne
      have huI := (Finset.mem_filter.mp hu).1; have hvI := (Finset.mem_filter.mp hv).1
      have huR := (Finset.mem_filter.mp hu).2; have hvR := (Finset.mem_filter.mp hv).2
      cases u <;> cases v <;> simp at huR hvR
      rename_i r₁ j₁ c₁ r₂ j₂ c₂
      rcases huR with rfl; rcases hvR with rfl
      have hv' := congrArg Fin.val heq
      simp only [slotOf, j₁.2, j₂.2, ↓reduceDIte] at hv'
      exact hI huI hvI hne ⟨hne, Or.inl ⟨rfl, hv'⟩⟩
    let O := (S.IrlyOrd I r).image slotOf
    have hO_card : O.card = (S.IrlyOrd I r).card := Finset.card_image_of_injOn hinj
    have hdisjU : Disjoint O Urly := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨v, hv, rfl⟩
      have hvI := (Finset.mem_filter.mp hv).1; have hvR := (Finset.mem_filter.mp hv).2
      cases v <;> simp at hvR
      rename_i r' j₁ c₁; rcases hvR with rfl
      have hj_eq : slotOf (.rlyOrd r' j₁ c₁) = j₁ := by simp [slotOf, j₁.2]
      rw [hj_eq] at hj2
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hj2).2).2 _ hvI c₁ (by simp [vDeps])
    by_cases htnf : r ∈ S.TrigNonfull I
    · simp only [htnf, ↓reduceIte]
      have htr := (Finset.mem_filter.mp htnf).2.1
      have hnot0_O : (⟨0, hbr_pos⟩ : Fin (S.rlySlots r)) ∉ O := by
        intro h0
        rcases Finset.mem_image.mp h0 with ⟨v, hv, hv0⟩
        have hvI := (Finset.mem_filter.mp hv).1; have hvR := (Finset.mem_filter.mp hv).2
        cases v <;> simp at hvR
        rename_i r' j₁ c₁; rcases hvR with rfl
        have hj0 : j₁.1 = 0 := by
          have := congrArg Fin.val hv0; simp only [slotOf, j₁.2, ↓reduceDIte] at this; exact this
        rcases htr with ⟨p, hpI, hpPort⟩
        cases p <;> simp [isPortTo] at hpPort
        · rename_i sl _ _ _ _ _ _
          cases sl <;> simp at hpPort; subst hpPort
          exact hI hpI hvI (by intro h; cases h) ⟨(by intro h; cases h), Or.inl (Or.inr ⟨rfl, hj0⟩)⟩
        · rename_i sl lbl _ _ _ _ _ _
          cases sl <;> cases lbl <;> simp at hpPort; subst hpPort
          exact hI hpI hvI (by intro h; cases h) ⟨(by intro h; cases h), Or.inl ⟨rfl, hj0⟩⟩
      have hdisj_ins : Disjoint O (insert ⟨0, hbr_pos⟩ Urly) :=
        Finset.disjoint_insert_right.mpr ⟨hnot0_O, hdisjU⟩
      have hb := relay_triggered_ordinary_le hbr_pos Urly O (htrig_not0 htr) hdisj_ins
      omega
    · simp only [htnf, ↓reduceIte, add_zero]
      have hle : (O ∪ Urly).card ≤ S.rlySlots r := by
        simpa [Fintype.card_fin] using Finset.card_le_univ (O ∪ Urly)
      rw [Finset.card_union_of_disjoint hdisjU, hO_card] at hle
      exact hle

/-- Upper bound `α(FGraph S) ≤ S.N` (`coloring.md` §4 & `routing.md` §§3–5). -/
theorem card_indep_FGraph_le (I : Finset S.FVertex)
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) : I.card ≤ S.N := by
  classical
  have hI_sum := S.card_indep_partition I
  have hS_full_le := S.Sfull_card_le hI
  let Usnd : S.Snd → Finset (Fin (S.bS - 1)) := fun snd =>
    Finset.univ.filter (fun j => S.sndUnitObj snd j ∈ S.Unavail I)
  let Urly : ∀ r : S.Rly, Finset (Fin (S.rlySlots r)) := fun r =>
    Finset.univ.filter (fun j => S.rlyUnitObj r j ∈ S.Unavail I)
  have hUnavail_sum : (S.Unavail I).card =
      (∑ u : Fin S.numBasic, if S.basicObj u ∈ S.Unavail I then 1 else 0) +
      (∑ snd : S.Snd, (Usnd snd).card) +
      (∑ r : S.Rly, (Urly r).card) := by
    let eqv := Equiv.ofBijective S.objMap S.objMap_bijective
    have hsum_all : (S.Unavail I).card =
        ∑ x : Fin S.numBasic ⊕ (S.Snd × Fin (S.bS - 1)) ⊕ (Σ r : S.Rly, Fin (S.rlySlots r)),
          if eqv x ∈ S.Unavail I then 1 else 0 := by
      have h1 : (S.Unavail I).card = ∑ y : Fin S.N, if y ∈ S.Unavail I then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1; ext y; simp
      rw [h1]
      exact (Fintype.sum_equiv eqv _ _ fun _ => rfl).symm
    rw [hsum_all, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    rw [Fintype.sum_sigma (ι := S.Rly) (α := fun r => Fin (S.rlySlots r))]
    have hUs : ∀ snd : S.Snd,
        (∑ j : Fin (S.bS - 1), if S.sndUnitObj snd j ∈ S.Unavail I then 1 else 0) = (Usnd snd).card := by
      intro snd; simp [Usnd]
    have hUr : ∀ r : S.Rly,
        (∑ j : Fin (S.rlySlots r), if S.rlyUnitObj r j ∈ S.Unavail I then 1 else 0) = (Urly r).card := by
      intro r; simp [Urly]
    simp only [eqv, Equiv.ofBijective_apply, objMap, hUs, hUr, add_assoc]
  have hsum_basic : (∑ u : Fin S.numBasic, (S.Ibasic I u).card) +
      (∑ u : Fin S.numBasic, if S.basicObj u ∈ S.Unavail I then 1 else 0) ≤ S.numBasic := by
    rw [← Finset.sum_add_distrib]
    calc ∑ u : Fin S.numBasic, ((S.Ibasic I u).card + if S.basicObj u ∈ S.Unavail I then 1 else 0)
        ≤ ∑ _u : Fin S.numBasic, 1 := Finset.sum_le_sum fun u _ => S.basic_group_bound hI u
      _ = S.numBasic := by simp
  have hsum_snd : (∑ snd : S.Snd, ((S.IsndOrd I snd).card + (S.IsndAct I snd).card)) +
      (∑ snd : S.Snd, (Usnd snd).card) ≤
      Fintype.card S.Snd * (S.bS - 1) + (S.Sfull I).card := by
    rw [← Finset.sum_add_distrib]
    calc ∑ snd : S.Snd, ((S.IsndOrd I snd).card + (S.IsndAct I snd).card + (Usnd snd).card)
        ≤ ∑ snd : S.Snd, ((S.bS - 1) + if snd ∈ S.Sfull I then 1 else 0) :=
          Finset.sum_le_sum fun snd _ => S.snd_group_bound hI snd
      _ = Fintype.card S.Snd * (S.bS - 1) + (S.Sfull I).card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            Nat.cast_id, ← Finset.card_filter]
          have hfilt : (Finset.univ.filter (fun snd => snd ∈ S.Sfull I)) = S.Sfull I := by
            ext snd; simp
          rw [hfilt]
  have hsum_rly : (∑ r : S.Rly, ((S.IrlyOrd I r).card + (S.IrlyAct I r).card)) +
      (∑ r : S.Rly, (Urly r).card) + (S.TrigNonfull I).card ≤
      ∑ r : S.Rly, S.rlySlots r := by
    have htnf_sum : (S.TrigNonfull I).card = ∑ r : S.Rly, if r ∈ S.TrigNonfull I then 1 else 0 := by
      simp
    rw [htnf_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun r _ => S.rly_group_bound hI r
  have htot : S.numBasic + (Fintype.card S.Snd * (S.bS - 1) + ∑ r : S.Rly, S.rlySlots r) = S.N :=
    Nat.sub_add_cancel (le_of_lt S.hU_lt)
  omega

/-- Exact independence number `α(FGraph S) = S.N` (`coloring.md` §4). -/
theorem hasIndepNum_FGraph : HasIndepNum S.FGraph S.N :=
  ⟨S.exists_base_indep_card_N, S.card_indep_FGraph_le⟩

end ColoringSetup

end

end DensityFolkman
