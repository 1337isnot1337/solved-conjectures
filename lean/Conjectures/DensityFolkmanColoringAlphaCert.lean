import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanColoringGraph
import Conjectures.DensityFolkmanColoringBuild
import Conjectures.DensityFolkmanColoringSize

/-!
# Full-Sender Certification & Output Cut Injectivity (`coloring.md` §4)

First half of the independence-number upper bound `α(FGraph S) ≤ S.N`:
1. Group-level vertex filters (`Ibasic`, `IsndOrd`, `IsndAct`, `IrlyOrd`,
   `IrlyAct`, `Unavail`, `Sfull`, `TrigNonfull`) and exact group partition
   (`card_indep_partition`).
2. Active-slot injectivity (`card_IsndAct_eq`) and full sender certification
   (`full_snd_cert`): every full sender certifies an unavailable object `y ∈ Unavail I`.
3. Full relay slot extraction (`rly_slots_full`, `rly_bit_ex`, `rly_port_ex`) and
   output binary-tree cut injectivity (`fullOut_rmsg_inj`).
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

namespace ColoringSetup

variable (S : ColoringSetup)

/-- Predicate that vertex `v` is a port vertex pointing to relay `r`. -/
def isPortTo (r : S.Rly) : S.FVertex → Prop
  | .sndAct snd .port _ _ _ _ _ _ => r = S.inputRelay (S.privIn snd)
  | .rlyInAct r₀ hlt .port (.port f c) _ _ _ _ _ _ => r = S.nextRelay r₀ hlt f c
  | _ => False

/-! ## 1. Group-level vertex filters and partition of `I` -/

open Classical in
def Ibasic (I : Finset S.FVertex) (u : Fin S.numBasic) : Finset S.FVertex :=
  I.filter (fun v => match v with | .basic u' _ => u' = u | _ => False)

open Classical in
def IsndOrd (I : Finset S.FVertex) (snd : S.Snd) : Finset S.FVertex :=
  I.filter (fun v => match v with | .sndOrd s' _ _ => s' = snd | _ => False)

open Classical in
def IsndAct (I : Finset S.FVertex) (snd : S.Snd) : Finset S.FVertex :=
  I.filter (fun v => match v with | .sndAct s' _ _ _ _ _ _ _ => s' = snd | _ => False)

open Classical in
def IrlyOrd (I : Finset S.FVertex) (r : S.Rly) : Finset S.FVertex :=
  I.filter (fun v => match v with | .rlyOrd r' _ _ => r' = r | _ => False)

open Classical in
def IrlyAct (I : Finset S.FVertex) (r : S.Rly) : Finset S.FVertex :=
  I.filter (fun v => match v with
    | .rlyInAct r' _ _ _ _ _ _ _ _ _ => r' = r
    | .rlyOutAct r' _ _ _ _ _ _ _ => r' = r
    | _ => False)

open Classical in
def Unavail (I : Finset S.FVertex) : Finset (Fin S.N) :=
  Finset.univ.filter (fun y => ∀ w ∈ I, ∀ j : Fin S.b, (y, j) ∉ S.vDeps w)

open Classical in
def sndSlotSet (I : Finset S.FVertex) (snd : S.Snd) : Finset (SndSlot S.L S.D S.b) :=
  Finset.univ.filter (fun sl => ∃ v ∈ S.IsndAct I snd, match v with
    | .sndAct _ sl' _ _ _ _ _ _ => sl' = sl
    | _ => False)

open Classical in
def Sfull (I : Finset S.FVertex) : Finset S.Snd :=
  Finset.univ.filter (fun snd => (S.sndSlotSet I snd).card = S.bS)

open Classical in
def isRlyFull (I : Finset S.FVertex) (r : S.Rly) : Bool :=
  decide ((S.IrlyAct I r).card = S.rlySlots r)

def rlyTrig (I : Finset S.FVertex) (r : S.Rly) : Prop :=
  ∃ v ∈ I, S.isPortTo r v

open Classical in
def TrigNonfull (I : Finset S.FVertex) : Finset S.Rly :=
  Finset.univ.filter (fun r => S.rlyTrig I r ∧ S.isRlyFull I r = false)

private def vertexGroupTag :
    S.FVertex → Fin S.numBasic ⊕ (S.Snd × Bool) ⊕ (S.Rly × Bool)
  | .basic u _                   => Sum.inl u
  | .sndOrd snd _ _              => Sum.inr (Sum.inl (snd, false))
  | .sndAct snd _ _ _ _ _ _ _    => Sum.inr (Sum.inl (snd, true))
  | .rlyOrd r _ _                => Sum.inr (Sum.inr (r, false))
  | .rlyInAct r _ _ _ _ _ _ _ _ _ => Sum.inr (Sum.inr (r, true))
  | .rlyOutAct r _ _ _ _ _ _ _   => Sum.inr (Sum.inr (r, true))

open Classical in
private lemma filter_tag_basic (I : Finset S.FVertex) (u : Fin S.numBasic) :
    I.filter (fun v => S.vertexGroupTag v = Sum.inl u) = S.Ibasic I u := by
  ext v; simp only [Finset.mem_filter, Ibasic]
  cases v <;> simp [vertexGroupTag]

open Classical in
private lemma filter_tag_sndOrd (I : Finset S.FVertex) (snd : S.Snd) :
    I.filter (fun v => S.vertexGroupTag v = Sum.inr (Sum.inl (snd, false))) = S.IsndOrd I snd := by
  ext v; simp only [Finset.mem_filter, IsndOrd]
  cases v <;> simp [vertexGroupTag]

open Classical in
private lemma filter_tag_sndAct (I : Finset S.FVertex) (snd : S.Snd) :
    I.filter (fun v => S.vertexGroupTag v = Sum.inr (Sum.inl (snd, true))) = S.IsndAct I snd := by
  ext v; simp only [Finset.mem_filter, IsndAct]
  cases v <;> simp [vertexGroupTag]

open Classical in
private lemma filter_tag_rlyOrd (I : Finset S.FVertex) (r : S.Rly) :
    I.filter (fun v => S.vertexGroupTag v = Sum.inr (Sum.inr (r, false))) = S.IrlyOrd I r := by
  ext v; simp only [Finset.mem_filter, IrlyOrd]
  cases v <;> simp [vertexGroupTag]

open Classical in
private lemma filter_tag_rlyAct (I : Finset S.FVertex) (r : S.Rly) :
    I.filter (fun v => S.vertexGroupTag v = Sum.inr (Sum.inr (r, true))) = S.IrlyAct I r := by
  ext v; simp only [Finset.mem_filter, IrlyAct]
  cases v <;> simp [vertexGroupTag]

lemma card_indep_partition (I : Finset S.FVertex) :
    I.card =
      (∑ u : Fin S.numBasic, (S.Ibasic I u).card) +
      (∑ snd : S.Snd, ((S.IsndOrd I snd).card + (S.IsndAct I snd).card)) +
      (∑ r : S.Rly, ((S.IrlyOrd I r).card + (S.IrlyAct I r).card)) := by
  classical
  have hfib := Finset.card_eq_sum_card_fiberwise (f := S.vertexGroupTag) (s := I)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
  rw [hfib, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have h1 : ∀ u : Fin S.numBasic,
      (I.filter (fun v => S.vertexGroupTag v = Sum.inl u)).card = (S.Ibasic I u).card :=
    fun u => congrArg Finset.card (S.filter_tag_basic I u)
  have h2 : ∀ snd : S.Snd,
      (∑ b : Bool, (I.filter (fun v => S.vertexGroupTag v = Sum.inr (Sum.inl (snd, b)))).card) =
        (S.IsndOrd I snd).card + (S.IsndAct I snd).card := fun snd => by
    rw [Fintype.sum_bool, add_comm, S.filter_tag_sndOrd, S.filter_tag_sndAct]
  have h3 : ∀ r : S.Rly,
      (∑ b : Bool, (I.filter (fun v => S.vertexGroupTag v = Sum.inr (Sum.inr (r, b)))).card) =
        (S.IrlyOrd I r).card + (S.IrlyAct I r).card := fun r => by
    rw [Fintype.sum_bool, add_comm, S.filter_tag_rlyOrd, S.filter_tag_rlyAct]
  simp only [h1, h2, h3, add_assoc]

lemma card_IsndAct_eq {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) (snd : S.Snd) :
    (S.IsndAct I snd).card = (S.sndSlotSet I snd).card := by
  classical
  let slotOf : S.FVertex → SndSlot S.L S.D S.b
    | .sndAct _ sl _ _ _ _ _ _ => sl
    | _ => .port
  have hinj : Set.InjOn slotOf (S.IsndAct I snd : Set S.FVertex) := by
    intro u hu v hv heq
    by_contra hne
    have huI : u ∈ I := (Finset.mem_filter.mp hu).1
    have hvI : v ∈ I := (Finset.mem_filter.mp hv).1
    have huS := (Finset.mem_filter.mp hu).2
    have hvS := (Finset.mem_filter.mp hv).2
    cases u <;> cases v <;> simp at huS hvS
    subst huS hvS
    dsimp only [slotOf] at heq
    exact hI huI hvI hne ⟨hne, Or.inl (Or.inl ⟨rfl, Or.inl heq⟩)⟩
  have himg : (S.IsndAct I snd).image slotOf = S.sndSlotSet I snd := by
    ext sl
    simp only [Finset.mem_image, sndSlotSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hvS := (Finset.mem_filter.mp hv).2
      cases v <;> simp at hvS
      exact ⟨_, hv, rfl⟩
    · rintro ⟨v, hv, hsl⟩
      cases v <;> simp at hsl
      exact ⟨_, hv, hsl⟩
  rw [← himg, Finset.card_image_of_injOn hinj]

/-! ## 2. Full sender certification (`coloring.md` §4) -/

lemma full_snd_cert {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) {snd : S.Snd}
    (hsnd : snd ∈ S.Sfull I) :
    ∃ (y : Fin S.N), y ∈ S.Unavail I ∧
      (∀ k : Fin S.L, ∃ v ∈ S.IsndAct I snd, match v with
        | .sndAct _ (.msgBit k') (.bit b) _ _ _ _ _ => k' = k ∧ b = natBits S.L (y.1 + 1) k
        | _ => False) ∧
      (∃ v ∈ S.IsndAct I snd, match v with
        | .sndAct _ .port _ _ _ _ _ _ => True
        | _ => False) := by
  classical
  have hall_sl : ∀ sl : SndSlot S.L S.D S.b, sl ∈ S.sndSlotSet I snd := by
    have hcard : (S.sndSlotSet I snd).card = Fintype.card (SndSlot S.L S.D S.b) := by
      rw [(Finset.mem_filter.mp hsnd).2, Fintype.card_congr (sndSlotEquiv S.L S.D S.b),
        Fintype.card_fin]; rfl
    have heq : S.sndSlotSet I snd = Finset.univ := Finset.eq_univ_of_card _ hcard
    intro sl; rw [heq]; exact Finset.mem_univ sl
  have hget : ∀ sl : SndSlot S.L S.D S.b,
      ∃ (lbl : SndLbl S.L S.p) (c₁ c₂ cD : Fin S.b)
        (hlbl : S.validSndLbl snd sl lbl) (hco : S.validSndCoords sl c₁ c₂ cD),
        FVertex.sndAct snd sl lbl c₁ c₂ cD hlbl hco ∈ I := by
    intro sl
    rcases (Finset.mem_filter.mp (hall_sl sl)).2 with ⟨v, hv, hsl⟩
    have hvI : v ∈ I := (Finset.mem_filter.mp hv).1
    have hvS := (Finset.mem_filter.mp hv).2
    cases v <;> simp at hvS hsl
    subst hvS hsl
    exact ⟨_, _, _, _, _, _, hvI⟩
  have hm_ex : ∀ k : Fin S.L, ∃ b : Bool,
      ∃ c₁ c₂ cD hlbl hco, FVertex.sndAct snd (.msgBit k) (.bit b) c₁ c₂ cD hlbl hco ∈ I := by
    intro k
    obtain ⟨lbl, c₁, c₂, cD, hlbl, hco, hmem⟩ := hget (.msgBit k)
    cases lbl <;> simp [validSndLbl] at hlbl
    exact ⟨_, c₁, c₂, cD, hlbl, hco, hmem⟩
  let m : Fin S.L → Bool := fun k => (hm_ex k).choose
  have hm_in : ∀ k : Fin S.L, ∃ c₁ c₂ cD hlbl hco,
      FVertex.sndAct snd (.msgBit k) (.bit (m k)) c₁ c₂ cD hlbl hco ∈ I :=
    fun k => (hm_ex k).choose_spec
  let x : ℕ := bitsVal S.L m
  have hx_lt : x < 2 ^ S.L := bitsVal_lt_pow S.L m
  have hnatBits_m : natBits S.L x = m := bitsVal_inj S.L (bitsVal_natBits hx_lt)
  have hno_conf : ∀ {sl₁ sl₂ lbl₁ lbl₂ c₁ c₂ cD h₁ hc₁ d₁ d₂ dD h₂ hc₂},
      FVertex.sndAct snd sl₁ lbl₁ c₁ c₂ cD h₁ hc₁ ∈ I →
      FVertex.sndAct snd sl₂ lbl₂ d₁ d₂ dD h₂ hc₂ ∈ I →
      ¬ S.sndLocalConflict snd sl₁ lbl₁ sl₂ lbl₂ := by
    intro sl₁ sl₂ lbl₁ lbl₂ c₁ c₂ cD h₁ hc₁ d₁ d₂ dD h₂ hc₂ hv₁ hv₂ hconf
    have hne : FVertex.sndAct snd sl₁ lbl₁ c₁ c₂ cD h₁ hc₁ ≠
        FVertex.sndAct snd sl₂ lbl₂ d₁ d₂ dD h₂ hc₂ := by
      intro heq; cases heq
      cases sl₁ <;> cases lbl₁ <;> simp [sndLocalConflict] at hconf
    exact hI hv₁ hv₂ hne ⟨hne, Or.inl (Or.inl ⟨rfl, Or.inr hconf⟩)⟩
  -- (a) `1 ≤ x` from `.checkPos`.
  have hx_pos : 1 ≤ x := by
    obtain ⟨lbl, _, _, _, hlbl, _, hv⟩ := hget .checkPos
    cases lbl <;> simp [validSndLbl] at hlbl
    rename_i k
    obtain ⟨_, _, _, _, _, hmk⟩ := hm_in k
    have hmk_true : m k = true := by
      by_contra hne
      exact hno_conf hv hmk ⟨rfl, hne⟩
    exact (bitsVal_pos_iff S.L m).mpr ⟨k, hmk_true⟩
  -- (b) `x ≤ S.N` from `.checkLeN`.
  have hx_le_N : x ≤ S.N := by
    obtain ⟨lbl, _, _, _, hlbl, _, hv⟩ := hget .checkLeN
    cases lbl <;> simp [validSndLbl] at hlbl
    rename_i opt
    have hN_lt : S.N < 2 ^ S.L := by have := S.h2N; omega
    rw [show S.N = bitsVal S.L (natBits S.L S.N) from (bitsVal_natBits hN_lt).symm]
    rw [bitsVal_le_iff_msb]
    cases opt with
    | none =>
      left; intro k
      obtain ⟨_, _, _, _, _, hmk⟩ := hm_in k
      by_contra hne; exact hno_conf hv hmk hne
    | some d =>
      right
      refine ⟨d, fun k hk => ?_, ?_⟩
      · obtain ⟨_, _, _, _, _, hmk⟩ := hm_in k
        by_contra hne; exact hno_conf hv hmk (Or.inl ⟨hk, hne⟩)
      · obtain ⟨_, _, _, _, _, hmd⟩ := hm_in d
        by_contra hnot; exact hno_conf hv hmd (Or.inr ⟨rfl, hnot⟩)
  -- (c) Circuit acceptance: `(S.stages snd.1).adj ⟨x, hx_lt⟩ snd.2.1`.
  have hadj : (S.stages snd.1).adj ⟨x, hx_lt⟩ snd.2.1 := by
    let st := S.stages snd.1
    let C := st.circuit snd.2.1
    have hwire_ex : ∀ g : Fin S.D, ∃ v : Bool,
        ∃ c₁ c₂ cD hlbl hco, FVertex.sndAct snd (.circWire g) (.bit v) c₁ c₂ cD hlbl hco ∈ I := by
      intro g
      obtain ⟨lbl, c₁, c₂, cD, hlbl, hco, hmem⟩ := hget (.circWire g)
      cases lbl <;> simp [validSndLbl] at hlbl
      exact ⟨_, c₁, c₂, cD, hlbl, hco, hmem⟩
    let wval : Fin (S.L + st.numGates) → Bool := fun w =>
      if h : w.1 < S.L then m ⟨w.1, h⟩
      else (hwire_ex ⟨w.1 - S.L, by have := w.2; have := st.gates_le; omega⟩).choose
    have hcons : ∀ g : Fin st.numGates,
        wval ⟨S.L + g.1, by omega⟩ =
          C.table g (wval ⟨(C.inL g).1, by omega⟩) (wval ⟨(C.inR g).1, by omega⟩) := by
      intro g
      let gD : Fin S.D := ⟨g.1, lt_of_lt_of_le g.2 st.gates_le⟩
      obtain ⟨lbl, _, _, _, hlbl, _, hgate⟩ := hget (.circGate gD)
      cases lbl <;> simp [validSndLbl] at hlbl
      rename_i a b
      have hL_eq : wval ⟨(C.inL g).1, by omega⟩ = a := by
        dsimp only [wval]
        split_ifs with hlt
        · obtain ⟨_, _, _, _, _, hmk⟩ := hm_in ⟨(C.inL g).1, hlt⟩
          by_contra hne; exact hno_conf hgate hmk ⟨g.2, Or.inl ⟨rfl, hne⟩⟩
        · let g' : Fin S.D := ⟨(C.inL g).1 - S.L, by have := (C.inL g).2; have := st.gates_le; omega⟩
          obtain ⟨_, _, _, _, _, hwg⟩ := (hwire_ex g').choose_spec
          by_contra hne
          exact hno_conf hgate hwg ⟨g.2, Or.inl ⟨(by
            change (C.inL g).1 = S.L + g'.1; dsimp only [g']; omega), hne⟩⟩
      have hR_eq : wval ⟨(C.inR g).1, by omega⟩ = b := by
        dsimp only [wval]
        split_ifs with hlt
        · obtain ⟨_, _, _, _, _, hmk⟩ := hm_in ⟨(C.inR g).1, hlt⟩
          by_contra hne; exact hno_conf hgate hmk ⟨g.2, Or.inr ⟨rfl, hne⟩⟩
        · let g' : Fin S.D := ⟨(C.inR g).1 - S.L, by have := (C.inR g).2; have := st.gates_le; omega⟩
          obtain ⟨_, _, _, _, _, hwg⟩ := (hwire_ex g').choose_spec
          by_contra hne
          exact hno_conf hgate hwg ⟨g.2, Or.inr (Or.inl ⟨(by
            change (C.inR g).1 = S.L + g'.1; dsimp only [g']; omega), hne⟩)⟩
      have hOut_eq : wval ⟨S.L + g.1, by omega⟩ = C.table g a b := by
        have hnot : ¬ (S.L + g.1 < S.L) := by omega
        simp only [wval, hnot, ↓reduceDIte]
        have hgeq : (⟨S.L + g.1 - S.L, by have := g.2; have := st.gates_le; omega⟩ : Fin S.D) = gD :=
          Fin.ext (by dsimp only [gD]; omega)
        rw [hgeq]
        obtain ⟨_, _, _, _, _, hwg⟩ := (hwire_ex gD).choose_spec
        by_contra hne
        exact hno_conf hgate hwg ⟨g.2, Or.inr (Or.inr ⟨rfl, hne⟩)⟩
      rw [hL_eq, hR_eq, hOut_eq]
    have heval := (C.wire_consistent_iff wval).mp hcons
    have hlast := heval ⟨S.L + st.numGates - 1, by have := st.gates_pos; omega⟩
    have hlast_true : wval ⟨S.L + st.numGates - 1, by have := st.gates_pos; omega⟩ = true := by
      have hnot : ¬ (S.L + st.numGates - 1 < S.L) := by have := st.gates_pos; omega
      simp only [wval, hnot, ↓reduceDIte]
      let gLast : Fin S.D := ⟨S.L + st.numGates - 1 - S.L, by have := st.gates_pos; have := st.gates_le; omega⟩
      obtain ⟨_, _, _, hlbl_last, _, _⟩ := (hwire_ex gLast).choose_spec
      exact hlbl_last (by dsimp only [gLast, st]; have := (S.stages snd.1).gates_pos; omega)
    have hin_eq : (fun i : Fin S.L => wval ⟨i.1, by have := i.2; omega⟩) = natBits S.L x := by
      rw [hnatBits_m]; ext i; simp [wval, i.2]
    rw [hlast_true, hin_eq] at hlast
    exact (st.circuit_spec snd.2.1 ⟨x, hx_lt⟩).mp hlast.symm
  -- (d) Polynomial test values at `.polySum j (Fin.last S.L)` equal `(binPoly p L x).eval (j+1)`.
  have htest_val : ∀ j : Fin S.b, ∃ c₁ c₂ cD hlbl hco,
      FVertex.sndAct snd (.polySum j (Fin.last S.L))
        (.fieldVal ((binPoly S.p S.L x).eval ((j.1 + 1 : ℕ) : ZMod S.p)))
        c₁ c₂ cD hlbl hco ∈ I := by
    intro j
    have hsum_ex : ∀ k : Fin (S.L + 1), ∃ v : ZMod S.p,
        ∃ c₁ c₂ cD hlbl hco, FVertex.sndAct snd (.polySum j k) (.fieldVal v) c₁ c₂ cD hlbl hco ∈ I := by
      intro k
      obtain ⟨lbl, c₁, c₂, cD, hlbl, hco, hmem⟩ := hget (.polySum j k)
      cases lbl with
      | fieldVal v => exact ⟨v, c₁, c₂, cD, hlbl, hco, hmem⟩
      | _ => exact absurd hlbl (by simp [validSndLbl])
    have hind : ∀ n (hn : n ≤ S.L),
        (hsum_ex ⟨n, by omega⟩).choose =
          ∑ i ∈ (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < n),
            if m i then ((j.1 + 1 : ℕ) : ZMod S.p) ^ i.1 else 0 := by
      intro n
      induction n with
      | zero =>
        intro _
        obtain ⟨_, _, _, hlbl0, _, _⟩ := (hsum_ex ⟨0, by omega⟩).choose_spec
        have h0 : (hsum_ex ⟨0, by omega⟩).choose = 0 := hlbl0 rfl
        have hemp : (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < 0) = ∅ := by
          ext i; simp
        rw [hemp, Finset.sum_empty]
        exact h0
      | succ n ih =>
        intro hn
        let k : Fin S.L := ⟨n, by omega⟩
        obtain ⟨lbl, _, _, _, hlbl, _, hstep⟩ := hget (.polyStep j k)
        cases lbl <;> simp [validSndLbl] at hlbl
        rename_i sp bit
        obtain ⟨_, _, _, _, _, hprev⟩ := (hsum_ex ⟨n, by omega⟩).choose_spec
        obtain ⟨_, _, _, _, _, hnext⟩ := (hsum_ex ⟨n + 1, by omega⟩).choose_spec
        obtain ⟨_, _, _, _, _, hmk⟩ := hm_in k
        have hsp : (hsum_ex ⟨n, by omega⟩).choose = sp := by
          by_contra hne; exact hno_conf hstep hprev ⟨rfl, Or.inl ⟨rfl, hne⟩⟩
        have hbit : m k = bit := by
          by_contra hne; exact hno_conf hstep hmk ⟨rfl, hne⟩
        have hnxt : (hsum_ex ⟨n + 1, by omega⟩).choose =
            sp + (if bit then ((j.1 + 1 : ℕ) : ZMod S.p) ^ k.1 else 0) := by
          by_contra hne; exact hno_conf hstep hnext ⟨rfl, Or.inr ⟨rfl, hne⟩⟩
        rw [hnxt, ← hsp, ← hbit, ih (by omega)]
        have hfilt : (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < n + 1) =
            insert k ((Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < n)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hi
            by_cases he : i.1 = n
            · left; exact Fin.ext he
            · right; omega
          · rintro (rfl | hi)
            · dsimp only [k]; omega
            · omega
        have hnot : k ∉ (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < n) := by
          simp [k]
        rw [hfilt, Finset.sum_insert hnot, add_comm]
    have hL_val := hind S.L le_rfl
    have hfilt_univ : (Finset.univ : Finset (Fin S.L)).filter (fun i => i.1 < S.L) = Finset.univ := by
      ext i; simp
    rw [hfilt_univ] at hL_val
    have heval_eq : (binPoly S.p S.L x).eval ((j.1 + 1 : ℕ) : ZMod S.p) =
        (hsum_ex (Fin.last S.L)).choose := by
      rw [show Fin.last S.L = ⟨S.L, by omega⟩ from rfl, hL_val]
      simp only [binPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hnatBits_m]
      refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
    rw [heval_eq]
    exact (hsum_ex (Fin.last S.L)).choose_spec
  -- (e) Conclude `y = ⟨x - 1, _⟩ ∈ Unavail`, plus `msgBit` and `port` witnesses!
  let y : Fin S.N := ⟨x - 1, by omega⟩
  have hy_val : y.1 + 1 = x := by dsimp only [y]; omega
  have hy_unavail : y ∈ S.Unavail I := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun w hw j hdep => ?_⟩
    obtain ⟨c₁, c₂, cD, hlbl, hco, hvt⟩ := htest_val j
    have hne : FVertex.sndAct snd (.polySum j (Fin.last S.L))
        (.fieldVal ((binPoly S.p S.L x).eval ((j.1 + 1 : ℕ) : ZMod S.p)))
        c₁ c₂ cD hlbl hco ≠ w := by
      intro heq; subst heq
      exact S.test_not_dep_same_index snd j _ c₁ c₂ cD hlbl hco y hdep
    apply hI hvt hw hne
    refine ⟨hne, Or.inl ?_⟩
    cases w <;> simp only [rawEdge]
    all_goals try exact Or.inl ⟨j, _, rfl, rfl, y, by simpa [hy_val] using hadj, by simp [hy_val], hdep⟩
    · exact Or.inr ⟨j, _, rfl, rfl, y, by simpa [hy_val] using hadj, by simp [hy_val], hdep⟩
  refine ⟨y, hy_unavail, ?_, ?_⟩
  · intro k
    obtain ⟨c₁, c₂, cD, hlbl, hco, hmk⟩ := hm_in k
    refine ⟨_, Finset.mem_filter.mpr ⟨hmk, rfl⟩, rfl, ?_⟩
    rw [hy_val, hnatBits_m]
  · obtain ⟨lbl, c₁, c₂, cD, hlbl, hco, hport⟩ := hget .port
    exact ⟨_, Finset.mem_filter.mpr ⟨hport, rfl⟩, trivial⟩

/-! ## 3. Full relay slot extraction & output binary-tree cut injectivity -/

lemma rly_slots_full {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) (r : S.Rly) (hfull : S.isRlyFull I r = true) :
    (∀ (hlt : r.1.1.1 < 2 * S.t) (sl : RlyInSlot S.L),
      ∃ lbl c₁ c₂ cD hlbl hc₂ hcD, FVertex.rlyInAct r hlt sl lbl c₁ c₂ cD hlbl hc₂ hcD ∈ I) ∧
    (∀ (heq : r.1.1.1 = 2 * S.t) (sl : RlyOutSlot S.t S.L),
      ∃ lbl c₁ c₂ hlbl hc₂, FVertex.rlyOutAct r heq sl lbl c₁ c₂ hlbl hc₂ ∈ I) := by
  classical
  have hcard : (S.IrlyAct I r).card = S.rlySlots r := of_decide_eq_true hfull
  constructor
  · intro hlt
    let slotOf : S.FVertex → RlyInSlot S.L
      | .rlyInAct _ _ sl _ _ _ _ _ _ _ => sl
      | _ => .port
    have hinj : Set.InjOn slotOf (S.IrlyAct I r : Set S.FVertex) := by
      intro u hu v hv heq
      by_contra hne
      have huI := (Finset.mem_filter.mp hu).1; have hvI := (Finset.mem_filter.mp hv).1
      have huR := (Finset.mem_filter.mp hu).2; have hvR := (Finset.mem_filter.mp hv).2
      cases u <;> cases v <;> simp at huR hvR
      · subst huR hvR; dsimp only [slotOf] at heq
        exact hI huI hvI hne ⟨hne, Or.inl (Or.inl ⟨rfl, Or.inl heq⟩)⟩
      · subst huR hvR; omega
      · subst huR hvR; omega
      · subst huR hvR; omega
    have hcard_img : ((S.IrlyAct I r).image slotOf).card = Fintype.card (RlyInSlot S.L) := by
      rw [Finset.card_image_of_injOn hinj, hcard,
        Fintype.card_congr (rlyInSlotEquiv S.L), Fintype.card_fin]
      dsimp only [ColoringParams.rlySlots]
      split_ifs with h
      · omega
      · rfl
    have huniv := Finset.eq_univ_of_card _ hcard_img
    intro sl
    have hmem : sl ∈ (S.IrlyAct I r).image slotOf := by rw [huniv]; exact Finset.mem_univ sl
    rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
    have hvI := (Finset.mem_filter.mp hv).1; have hvR := (Finset.mem_filter.mp hv).2
    cases v <;> simp at hvR
    · subst hvR; exact ⟨_, _, _, _, _, _, _, hvI⟩
    · subst hvR; omega
  · intro heq
    let slotOf : S.FVertex → RlyOutSlot S.t S.L
      | .rlyOutAct _ _ sl _ _ _ _ _ => sl
      | _ => .msgBit ⟨0, by have := S.hL; omega⟩
    have hinj : Set.InjOn slotOf (S.IrlyAct I r : Set S.FVertex) := by
      intro u hu v hv hse
      by_contra hne
      have huI := (Finset.mem_filter.mp hu).1; have hvI := (Finset.mem_filter.mp hv).1
      have huR := (Finset.mem_filter.mp hu).2; have hvR := (Finset.mem_filter.mp hv).2
      cases u <;> cases v <;> simp at huR hvR
      · subst huR hvR; omega
      · subst huR hvR; omega
      · subst huR hvR; omega
      · subst huR hvR; dsimp only [slotOf] at hse
        exact hI huI hvI hne ⟨hne, Or.inl (Or.inl ⟨rfl, Or.inl hse⟩)⟩
    have hcard_img : ((S.IrlyAct I r).image slotOf).card = Fintype.card (RlyOutSlot S.t S.L) := by
      rw [Finset.card_image_of_injOn hinj, hcard,
        Fintype.card_congr (rlyOutSlotEquiv S.t S.L), Fintype.card_fin]
      dsimp only [ColoringParams.rlySlots]; simp [heq]; rfl
    have huniv := Finset.eq_univ_of_card _ hcard_img
    intro sl
    have hmem : sl ∈ (S.IrlyAct I r).image slotOf := by rw [huniv]; exact Finset.mem_univ sl
    rcases Finset.mem_image.mp hmem with ⟨v, hv, rfl⟩
    have hvI := (Finset.mem_filter.mp hv).1; have hvR := (Finset.mem_filter.mp hv).2
    cases v <;> simp at hvR
    · subst hvR; omega
    · subst hvR; exact ⟨_, _, _, _, _, hvI⟩

lemma rly_bit_ex {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) (r : S.Rly) (hfull : S.isRlyFull I r = true)
    (k : Fin S.L) :
    ∃ b : Bool,
      (∀ hlt : r.1.1.1 < 2 * S.t, ∃ c₁ c₂ cD hlbl hc₂ hcD,
        FVertex.rlyInAct r hlt (.msgBit k) (.bit b) c₁ c₂ cD hlbl hc₂ hcD ∈ I) ∧
      (∀ heq : r.1.1.1 = 2 * S.t, ∃ c₁ c₂ hlbl hc₂,
        FVertex.rlyOutAct r heq (.msgBit k) (.bit b) c₁ c₂ hlbl hc₂ ∈ I) := by
  by_cases hlt : r.1.1.1 < 2 * S.t
  · obtain ⟨lbl, c₁, c₂, cD, hlbl, hc₂, hcD, hmem⟩ := (S.rly_slots_full hI r hfull).1 hlt (.msgBit k)
    cases lbl <;> simp [validRlyInLbl] at hlbl
    exact ⟨_, fun _ => ⟨c₁, c₂, cD, hlbl, hc₂, hcD, hmem⟩, fun heq => by omega⟩
  · have heq : r.1.1.1 = 2 * S.t := by have := r.1.1.2; omega
    obtain ⟨lbl, c₁, c₂, hlbl, hc₂, hmem⟩ := (S.rly_slots_full hI r hfull).2 heq (.msgBit k)
    cases lbl <;> simp [validRlyOutLbl] at hlbl
    exact ⟨_, fun h => by omega, fun _ => ⟨c₁, c₂, hlbl, hc₂, hmem⟩⟩

lemma rly_port_ex {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) (r : S.Rly) (hfull : S.isRlyFull I r = true)
    (hlt : r.1.1.1 < 2 * S.t) :
    ∃ p : Bool × Fin S.R_net, ∃ c₁ c₂ cD hlbl hc₂ hcD,
      FVertex.rlyInAct r hlt .port (.port p.1 p.2) c₁ c₂ cD hlbl hc₂ hcD ∈ I := by
  obtain ⟨lbl, c₁, c₂, cD, hlbl, hc₂, hcD, hmem⟩ := (S.rly_slots_full hI r hfull).1 hlt .port
  cases lbl <;> simp [validRlyInLbl] at hlbl
  rename_i f cp
  exact ⟨(f, cp), c₁, c₂, cD, hlbl, hc₂, hcD, hmem⟩

lemma fullOut_rmsg_inj {I : Finset S.FVertex}
    (hI : S.FGraph.IsIndepSet (I : Set S.FVertex)) :
    let rmsgBits : S.Rly → Fin S.L → Bool := fun r k =>
      if h : S.isRlyFull I r = true then (S.rly_bit_ex hI r h k).choose else false
    let rmsg : S.Rly → ℕ := fun r => bitsVal S.L (rmsgBits r)
    let FullOut : Finset S.Rly :=
      Finset.univ.filter (fun r => r.1.1.1 = 2 * S.t ∧ S.isRlyFull I r = true)
    Set.InjOn rmsg (FullOut : Set S.Rly) := by
  classical
  intro rmsgBits rmsg FullOut
  let O : Finset (Addr S.t) := FullOut.image (fun r => r.1.2.1)
  let outRly : Addr S.t → S.Rly := fun a =>
    ⟨(⟨2 * S.t, by omega⟩, a, ⟨0, S.R_net_pos⟩), fun _ => rfl⟩
  have hout_eq : ∀ r ∈ FullOut, outRly r.1.2.1 = r := by
    intro r hr
    have hcol : r.1.1.1 = 2 * S.t := (Finset.mem_filter.mp hr).2.1
    have hcp : r.1.2.2.1 = 0 := r.2 (Or.inr hcol)
    exact Subtype.ext (Prod.ext (Fin.ext hcol.symm) (Prod.ext rfl (Fin.ext hcp.symm)))
  have hcut_ex : ∀ a ∈ O, ∀ (d : Fin S.t) (k : Fin S.L), ∃ b : Bool,
      ∃ c₁ c₂ hlbl hc₂,
        FVertex.rlyOutAct (outRly a) rfl (.cutBit d k) (.bit b) c₁ c₂ hlbl hc₂ ∈ I := by
    intro a ha d k
    rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
    have hfull' : S.isRlyFull I (outRly r.1.2.1) = true :=
      (hout_eq r hr).symm ▸ (Finset.mem_filter.mp hr).2.2
    obtain ⟨lbl, c₁, c₂, hlbl, hc₂, hmem⟩ :=
      (S.rly_slots_full hI (outRly r.1.2.1) hfull').2 rfl (.cutBit d k)
    cases lbl <;> simp [validRlyOutLbl] at hlbl
    exact ⟨_, c₁, c₂, hlbl, hc₂, hmem⟩
  let cutBits : Addr S.t → Fin S.t → Fin S.L → Bool := fun a d k =>
    if ha : a ∈ O then (hcut_ex a ha d k).choose else false
  let cut : Addr S.t → Fin S.t → ℕ := fun a d => bitsVal S.L (cutBits a d)
  have hpair_of : ∀ (r : S.Rly) (hr : r ∈ FullOut) (d : Fin S.t) (k : Fin S.L),
      ∃ bm bc c₁ c₂ hlbl hc₂,
        FVertex.rlyOutAct (outRly r.1.2.1) rfl (.cmpPair d k) (.bitPair bm bc) c₁ c₂ hlbl hc₂ ∈ I ∧
        bm = rmsgBits (outRly r.1.2.1) k ∧ bc = cutBits r.1.2.1 d k := by
    intro r hr d k
    have ha : r.1.2.1 ∈ O := Finset.mem_image_of_mem _ hr
    have hfull' : S.isRlyFull I (outRly r.1.2.1) = true :=
      (hout_eq r hr).symm ▸ (Finset.mem_filter.mp hr).2.2
    obtain ⟨blbl, c₁, c₂, bhlbl, bhc₂, hcm⟩ :=
      (S.rly_slots_full hI (outRly r.1.2.1) hfull').2 rfl (.cmpPair d k)
    cases blbl <;> simp [validRlyOutLbl] at bhlbl
    rename_i bm bc
    obtain ⟨_, _, _, _, hmk⟩ := (S.rly_bit_ex hI (outRly r.1.2.1) hfull' k).choose_spec.2 rfl
    obtain ⟨_, _, _, _, hck⟩ := (hcut_ex r.1.2.1 ha d k).choose_spec
    have hbm : bm = rmsgBits (outRly r.1.2.1) k := by
      simp only [rmsgBits, hfull', ↓reduceDIte]
      by_contra hne
      exact hI hcm hmk (by intro h; cases h)
        ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, hne⟩⟩)⟩
    have hbc : bc = cutBits r.1.2.1 d k := by
      simp only [cutBits, ha, ↓reduceDIte]
      by_contra hne
      exact hI hcm hck (by intro h; cases h)
        ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl, hne⟩⟩)⟩
    exact ⟨bm, bc, c₁, c₂, bhlbl, bhc₂, hcm, hbm, hbc⟩
  have hcuts : AddrTreeCuts O (fun a => rmsg (outRly a)) cut := by
    refine ⟨?_, ?_, ?_⟩
    · intro a ha b hb d hpref
      dsimp only [cut]; congr 1; ext k
      simp only [cutBits, ha, hb, ↓reduceDIte]
      obtain ⟨_, _, _, _, hca⟩ := (hcut_ex a ha d k).choose_spec
      obtain ⟨_, _, _, _, hcb⟩ := (hcut_ex b hb d k).choose_spec
      by_contra hne
      exact hI hca hcb (by intro h; cases h; exact hne rfl)
        ⟨(by intro h; cases h; exact hne rfl), Or.inl (Or.inr ⟨rfl, rfl, hne, hpref⟩)⟩
    · intro a ha d had
      rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
      have hfull' : S.isRlyFull I (outRly r.1.2.1) = true :=
        (hout_eq r hr).symm ▸ (Finset.mem_filter.mp hr).2.2
      obtain ⟨plbl, _, _, phlbl, _, hpiv⟩ :=
        (S.rly_slots_full hI (outRly r.1.2.1) hfull').2 rfl (.piv d)
      cases plbl <;> simp [validRlyOutLbl] at phlbl
      rename_i opt
      dsimp only [rmsg, cut]
      rw [bitsVal_le_iff_msb]
      cases opt with
      | none =>
        left; intro k
        obtain ⟨bm, bc, _, _, _, _, hcm, hbm, hbc⟩ := hpair_of r hr d k
        rw [← hbm, ← hbc]; by_contra hne
        exact hI hcm hpiv (by intro h; cases h)
          ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, hne⟩⟩)⟩
      | some q =>
        right
        refine ⟨q, fun k hk => ?_, ?_⟩
        · obtain ⟨bm, bc, _, _, _, _, hcm, hbm, hbc⟩ := hpair_of r hr d k
          rw [← hbm, ← hbc]; by_contra hne
          exact hI hcm hpiv (by intro h; cases h)
            ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨hk, hne⟩⟩⟩)⟩
        · obtain ⟨bm, bc, _, _, _, _, hcm, hbm, hbc⟩ := hpair_of r hr d q
          rw [← hbm, ← hbc]; by_contra hnot
          exact hI hcm hpiv (by intro h; cases h)
            ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, by
              simpa [outRly, had] using hnot⟩⟩⟩)⟩
    · intro a ha d had
      rcases Finset.mem_image.mp ha with ⟨r, hr, rfl⟩
      have hfull' : S.isRlyFull I (outRly r.1.2.1) = true :=
        (hout_eq r hr).symm ▸ (Finset.mem_filter.mp hr).2.2
      obtain ⟨plbl, _, _, phlbl, _, hpiv⟩ :=
        (S.rly_slots_full hI (outRly r.1.2.1) hfull').2 rfl (.piv d)
      cases plbl <;> simp [validRlyOutLbl] at phlbl
      rename_i opt
      cases opt with
      | none => exact absurd rfl (phlbl had)
      | some q =>
        dsimp only [rmsg, cut]
        rw [bitsVal_lt_iff_msb]
        refine ⟨q, fun k hk => ?_, ?_⟩
        · obtain ⟨bm, bc, _, _, _, _, hcm, hbm, hbc⟩ := hpair_of r hr d k
          rw [← hbm, ← hbc]; by_contra hne
          exact hI hcm hpiv (by intro h; cases h)
            ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, Or.inl ⟨hk, Ne.symm hne⟩⟩⟩)⟩
        · obtain ⟨bm, bc, _, _, _, _, hcm, hbm, hbc⟩ := hpair_of r hr d q
          rw [← hbm, ← hbc]
          have hpair_ok : bm = true ∧ bc = false := by
            by_contra hnot
            exact hI hcm hpiv (by intro h; cases h)
              ⟨(by intro h; cases h), Or.inl (Or.inl ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, by
                simpa [outRly, had] using hnot⟩⟩⟩)⟩
          exact ⟨hpair_ok.2, hpair_ok.1⟩
  have hinjO := addrTreeCuts_injOn O (fun a => rmsg (outRly a)) cut hcuts
  intro r₁ hr₁ r₂ hr₂ heq
  have ha₁ : r₁.1.2.1 ∈ O := Finset.mem_image_of_mem _ hr₁
  have ha₂ : r₂.1.2.1 ∈ O := Finset.mem_image_of_mem _ hr₂
  rw [← hout_eq r₁ hr₁, ← hout_eq r₂ hr₂] at heq ⊢
  rw [hinjO ha₁ ha₂ heq]

end ColoringSetup

end

end DensityFolkman
