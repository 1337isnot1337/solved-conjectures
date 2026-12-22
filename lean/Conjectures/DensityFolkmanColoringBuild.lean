import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanAccounting
import Conjectures.DensityFolkmanRouting
import Conjectures.DensityFolkmanCircuit
import Conjectures.DensityFolkmanColoringGraph

/-!
# Deletion-Resistant Low-Chromatic Graph: Full Definition & Proper Coloring (`coloring.md` §§2–3)

Builds the explicit graph `FGraph S` on `FVertex S` for any valid `ColoringSetup`
(extending `ColoringParams` with the size bounds `totalUnits < N`, `#Snd ≤ 2^t`,
`100 * H ≤ 2^t`), and proves:
1. Active slot types (`SndSlot`, `RlyInSlot`, `RlyOutSlot`) with explicit
   bijections to `Fin bS`, `Fin bRin`, `Fin bRout`.
2. Dependency lists (`vDeps`) with at most 3 `(object, coord)` entries and the
   discarded-variant invariant (`test_not_dep_same_index`).
3. Explicit proper coloring `fColor : S.FVertex → S.FColorIdx` (`fColor_proper`,
   `coloring.md` §3).
-/

namespace DensityFolkman

open Finset SimpleGraph

/-! ## 1. Slot types and explicit bijections with `Fin bS / Fin bRin / Fin bRout` -/

/-- Active slots of a sender (`coloring.md` §2). -/
inductive SndSlot (L D b : ℕ) : Type
  | port
  | msgBit (k : Fin L)
  | checkPos
  | checkLeN
  | checkNotSelf
  | circWire (g : Fin D)
  | circGate (g : Fin D)
  | polySum (j : Fin b) (k : Fin (L + 1))
  | polyStep (j : Fin b) (k : Fin L)
  deriving DecidableEq

/-- Canonical 0-based active slot index `SndSlot → Fin bS`, with `port ↦ 0`. -/
def SndSlot.idx {L D b : ℕ} : SndSlot L D b → Fin (4 + L + 2 * D + b * (2 * L + 1))
  | .port          => ⟨0, by omega⟩
  | .msgBit k      => ⟨1 + k.1, by omega⟩
  | .checkPos      => ⟨1 + L, by omega⟩
  | .checkLeN      => ⟨2 + L, by omega⟩
  | .checkNotSelf  => ⟨3 + L, by omega⟩
  | .circWire g    => ⟨4 + L + g.1, by omega⟩
  | .circGate g    => ⟨4 + L + D + g.1, by omega⟩
  | .polySum j k   => ⟨4 + L + 2 * D + j.1 * (2 * L + 1) + k.1, by
      have hj : j.1 + 1 ≤ b := j.2; have hk : k.1 ≤ L := Nat.le_of_lt_succ k.2; nlinarith⟩
  | .polyStep j k  => ⟨4 + L + 2 * D + j.1 * (2 * L + 1) + (L + 1) + k.1, by
      have hj : j.1 + 1 ≤ b := j.2; have hk : k.1 + 1 ≤ L := k.2; nlinarith⟩

private lemma mul_add_inj {M a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < M) (hb₂ : b₂ < M)
    (heq : a₁ * M + b₁ = a₂ * M + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have hM : 0 < M := by omega
  have h1 : (a₁ * M + b₁) / M = a₁ := by
    rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hb₁, add_zero]
  have h2 : (a₂ * M + b₂) / M = a₂ := by
    rw [Nat.mul_comm, Nat.mul_add_div hM, Nat.div_eq_of_lt hb₂, add_zero]
  have ha : a₁ = a₂ := by rw [← h1, ← h2, heq]
  exact ⟨ha, by rw [ha] at heq; omega⟩

lemma SndSlot.idx_injective {L D b : ℕ} : Function.Injective (@SndSlot.idx L D b) := by
  intro s₁ s₂ h
  have hv := congrArg Fin.val h
  cases s₁ <;> cases s₂ <;> dsimp only [SndSlot.idx] at hv
  all_goals try omega
  · rfl
  · exact congrArg SndSlot.msgBit (Fin.ext (by omega))
  · rfl
  · rfl
  · rfl
  · exact congrArg SndSlot.circWire (Fin.ext (by omega))
  · exact congrArg SndSlot.circGate (Fin.ext (by omega))
  · rename_i j₁ k₁ j₂ k₂
    have hp := mul_add_inj (M := 2 * L + 1) (a₁ := j₁.1) (b₁ := k₁.1) (a₂ := j₂.1) (b₂ := k₂.1)
      (by omega) (by omega) (by omega)
    exact congrArg₂ SndSlot.polySum (Fin.ext hp.1) (Fin.ext hp.2)
  · rename_i j₁ k₁ j₂ k₂
    have hp := mul_add_inj (M := 2 * L + 1) (a₁ := j₁.1) (b₁ := k₁.1) (a₂ := j₂.1) (b₂ := L + 1 + k₂.1)
      (by omega) (by omega) (by omega)
    omega
  · rename_i j₁ k₁ j₂ k₂
    have hp := mul_add_inj (M := 2 * L + 1) (a₁ := j₁.1) (b₁ := L + 1 + k₁.1) (a₂ := j₂.1) (b₂ := k₂.1)
      (by omega) (by omega) (by omega)
    omega
  · rename_i j₁ k₁ j₂ k₂
    have hp := mul_add_inj (M := 2 * L + 1) (a₁ := j₁.1) (b₁ := L + 1 + k₁.1) (a₂ := j₂.1) (b₂ := L + 1 + k₂.1)
      (by omega) (by omega) (by omega)
    exact congrArg₂ SndSlot.polyStep (Fin.ext hp.1) (Fin.ext (by omega))

lemma SndSlot.idx_surjective {L D b : ℕ} : Function.Surjective (@SndSlot.idx L D b) := by
  intro ⟨n, hn⟩
  by_cases h0 : n = 0
  · exact ⟨.port, Fin.ext (by simp [SndSlot.idx, h0])⟩
  · by_cases h1 : n < 1 + L
    · exact ⟨.msgBit ⟨n - 1, by omega⟩, Fin.ext (by simp [SndSlot.idx]; omega)⟩
    · by_cases h2 : n = 1 + L
      · exact ⟨.checkPos, Fin.ext (by simp [SndSlot.idx, h2])⟩
      · by_cases h3 : n = 2 + L
        · exact ⟨.checkLeN, Fin.ext (by simp [SndSlot.idx, h3])⟩
        · by_cases h4 : n = 3 + L
          · exact ⟨.checkNotSelf, Fin.ext (by simp [SndSlot.idx, h4])⟩
          · by_cases h5 : n < 4 + L + D
            · exact ⟨.circWire ⟨n - (4 + L), by omega⟩, Fin.ext (by simp [SndSlot.idx]; omega)⟩
            · by_cases h6 : n < 4 + L + 2 * D
              · exact ⟨.circGate ⟨n - (4 + L + D), by omega⟩, Fin.ext (by simp [SndSlot.idx]; omega)⟩
              · let m := n - (4 + L + 2 * D)
                let j := m / (2 * L + 1)
                let rem := m % (2 * L + 1)
                have hj : j < b := Nat.div_lt_of_lt_mul (by
                  have : m < b * (2 * L + 1) := by dsimp only [m]; omega
                  rwa [Nat.mul_comm] at this)
                have hrem : rem < 2 * L + 1 := Nat.mod_lt m (by omega)
                have hdm := Nat.div_add_mod m (2 * L + 1)
                by_cases hr : rem < L + 1
                · refine ⟨.polySum ⟨j, hj⟩ ⟨rem, hr⟩, Fin.ext ?_⟩
                  simp only [SndSlot.idx]
                  have : j * (2 * L + 1) + rem = m := by rw [Nat.mul_comm]; exact hdm
                  omega
                · refine ⟨.polyStep ⟨j, hj⟩ ⟨rem - (L + 1), by omega⟩, Fin.ext ?_⟩
                  simp only [SndSlot.idx]
                  have : j * (2 * L + 1) + rem = m := by rw [Nat.mul_comm]; exact hdm
                  omega

noncomputable def sndSlotEquiv (L D b : ℕ) :
    SndSlot L D b ≃ Fin (4 + L + 2 * D + b * (2 * L + 1)) :=
  Equiv.ofBijective SndSlot.idx ⟨SndSlot.idx_injective, SndSlot.idx_surjective⟩

noncomputable instance instFintypeSndSlot (L D b : ℕ) : Fintype (SndSlot L D b) :=
  Fintype.ofEquiv _ (sndSlotEquiv L D b).symm

/-- Active slots of a non-output relay (`col < 2t`). -/
inductive RlyInSlot (L : ℕ) : Type
  | port
  | msgBit (k : Fin L)
  | fwd (k : Fin L)
  deriving DecidableEq

def RlyInSlot.idx {L : ℕ} : RlyInSlot L → Fin (1 + 2 * L)
  | .port     => ⟨0, by omega⟩
  | .msgBit k => ⟨1 + k.1, by omega⟩
  | .fwd k    => ⟨1 + L + k.1, by omega⟩

lemma RlyInSlot.idx_bijective {L : ℕ} : Function.Bijective (@RlyInSlot.idx L) := by
  constructor
  · intro s₁ s₂ h
    have hv := congrArg Fin.val h
    cases s₁ <;> cases s₂ <;> dsimp only [RlyInSlot.idx] at hv
    all_goals try omega
    · rfl
    · exact congrArg RlyInSlot.msgBit (Fin.ext (by omega))
    · exact congrArg RlyInSlot.fwd (Fin.ext (by omega))
  · intro ⟨n, hn⟩
    by_cases h0 : n = 0
    · exact ⟨.port, Fin.ext (by simp [RlyInSlot.idx, h0])⟩
    · by_cases h1 : n < 1 + L
      · exact ⟨.msgBit ⟨n - 1, by omega⟩, Fin.ext (by simp [RlyInSlot.idx]; omega)⟩
      · exact ⟨.fwd ⟨n - (1 + L), by omega⟩, Fin.ext (by simp [RlyInSlot.idx]; omega)⟩

noncomputable def rlyInSlotEquiv (L : ℕ) : RlyInSlot L ≃ Fin (1 + 2 * L) :=
  Equiv.ofBijective RlyInSlot.idx RlyInSlot.idx_bijective

noncomputable instance instFintypeRlyInSlot (L : ℕ) : Fintype (RlyInSlot L) :=
  Fintype.ofEquiv _ (rlyInSlotEquiv L).symm

/-- Active slots of an output relay (`col = 2t`). -/
inductive RlyOutSlot (t L : ℕ) : Type
  | msgBit (k : Fin L)
  | cutBit (d : Fin t) (k : Fin L)
  | piv (d : Fin t)
  | cmpPair (d : Fin t) (k : Fin L)
  deriving DecidableEq

def RlyOutSlot.idx {t L : ℕ} : RlyOutSlot t L → Fin (L + t * (2 * L + 1))
  | .msgBit k    => ⟨k.1, by omega⟩
  | .cutBit d k  => ⟨L + d.1 * (2 * L + 1) + k.1, by
      have hd : d.1 + 1 ≤ t := d.2; have hk : k.1 + 1 ≤ L := k.2; nlinarith⟩
  | .piv d       => ⟨L + d.1 * (2 * L + 1) + L, by
      have hd : d.1 + 1 ≤ t := d.2; nlinarith⟩
  | .cmpPair d k => ⟨L + d.1 * (2 * L + 1) + (L + 1) + k.1, by
      have hd : d.1 + 1 ≤ t := d.2; have hk : k.1 + 1 ≤ L := k.2; nlinarith⟩

lemma RlyOutSlot.idx_bijective {t L : ℕ} : Function.Bijective (@RlyOutSlot.idx t L) := by
  constructor
  · intro s₁ s₂ h
    have hv := congrArg Fin.val h
    cases s₁ <;> cases s₂ <;> dsimp only [RlyOutSlot.idx] at hv
    all_goals try omega
    · exact congrArg RlyOutSlot.msgBit (Fin.ext (by omega))
    · rename_i d₁ k₁ d₂ k₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := k₁.1) (a₂ := d₂.1) (b₂ := k₂.1)
        (by omega) (by omega) (by omega)
      exact congrArg₂ RlyOutSlot.cutBit (Fin.ext hp.1) (Fin.ext hp.2)
    · rename_i d₁ k₁ d₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := k₁.1) (a₂ := d₂.1) (b₂ := L)
        (by omega) (by omega) (by omega)
      omega
    · rename_i d₁ k₁ d₂ k₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := k₁.1) (a₂ := d₂.1) (b₂ := L + 1 + k₂.1)
        (by omega) (by omega) (by omega)
      omega
    · rename_i d₁ d₂ k₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := L) (a₂ := d₂.1) (b₂ := k₂.1)
        (by omega) (by omega) (by omega)
      omega
    · rename_i d₁ d₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := L) (a₂ := d₂.1) (b₂ := L)
        (by omega) (by omega) (by omega)
      exact congrArg RlyOutSlot.piv (Fin.ext hp.1)
    · rename_i d₁ d₂ k₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := L) (a₂ := d₂.1) (b₂ := L + 1 + k₂.1)
        (by omega) (by omega) (by omega)
      omega
    · rename_i d₁ k₁ d₂ k₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := L + 1 + k₁.1) (a₂ := d₂.1) (b₂ := k₂.1)
        (by omega) (by omega) (by omega)
      omega
    · rename_i d₁ k₁ d₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := L + 1 + k₁.1) (a₂ := d₂.1) (b₂ := L)
        (by omega) (by omega) (by omega)
      omega
    · rename_i d₁ k₁ d₂ k₂
      have hp := mul_add_inj (M := 2 * L + 1) (a₁ := d₁.1) (b₁ := L + 1 + k₁.1) (a₂ := d₂.1) (b₂ := L + 1 + k₂.1)
        (by omega) (by omega) (by omega)
      exact congrArg₂ RlyOutSlot.cmpPair (Fin.ext hp.1) (Fin.ext (by omega))
  · intro ⟨n, hn⟩
    by_cases h0 : n < L
    · exact ⟨.msgBit ⟨n, h0⟩, Fin.ext rfl⟩
    · let m := n - L
      let d := m / (2 * L + 1)
      let rem := m % (2 * L + 1)
      have hd : d < t := Nat.div_lt_of_lt_mul (by
        have : m < t * (2 * L + 1) := by dsimp only [m]; omega
        rwa [Nat.mul_comm] at this)
      have hrem : rem < 2 * L + 1 := Nat.mod_lt m (by omega)
      have hdm : d * (2 * L + 1) + rem = m := by rw [Nat.mul_comm]; exact Nat.div_add_mod m (2 * L + 1)
      by_cases h1 : rem < L
      · exact ⟨.cutBit ⟨d, hd⟩ ⟨rem, h1⟩, Fin.ext (by simp only [RlyOutSlot.idx]; omega)⟩
      · by_cases h2 : rem = L
        · exact ⟨.piv ⟨d, hd⟩, Fin.ext (by simp only [RlyOutSlot.idx]; omega)⟩
        · exact ⟨.cmpPair ⟨d, hd⟩ ⟨rem - (L + 1), by omega⟩,
            Fin.ext (by simp only [RlyOutSlot.idx]; omega)⟩

noncomputable def rlyOutSlotEquiv (t L : ℕ) : RlyOutSlot t L ≃ Fin (L + t * (2 * L + 1)) :=
  Equiv.ofBijective RlyOutSlot.idx RlyOutSlot.idx_bijective

noncomputable instance instFintypeRlyOutSlot (t L : ℕ) : Fintype (RlyOutSlot t L) :=
  Fintype.ofEquiv _ (rlyOutSlotEquiv t L).symm

/-! ## 2. Uniform Label Types & Full Setup (`ColoringSetup`) -/

/-- Uniform finite label type for sender active slots. -/
inductive SndLbl (L p : ℕ) : Type
  | unit
  | bit (v : Bool)
  | pos (k : Fin L)
  | optPos (k : Option (Fin L))
  | dirPos (dir : Bool) (k : Fin L)
  | gatePair (a b : Bool)
  | fieldVal (v : ZMod p)
  | stepPair (v : ZMod p) (bit : Bool)
  deriving DecidableEq

/-- Uniform finite label type for relay active slots. -/
inductive RlyLbl (L R_net : ℕ) : Type
  | bit (v : Bool)
  | port (flip : Bool) (cp : Fin R_net)
  | fwd (flip : Bool) (cp : Fin R_net) (bit : Bool)
  | optPos (k : Option (Fin L))
  | bitPair (bm bc : Bool)
  deriving DecidableEq

/-- Extended setup adding the size inequalities `totalUnits < N`, `#Snd ≤ 2^t`,
`100 * H ≤ 2^t`, and an explicit numbering of senders and ordinary units. -/
structure ColoringSetup extends ColoringParams where
  hU_lt : toColoringParams.totalUnits < toColoringParams.N
  hSnd_le : Fintype.card toColoringParams.Snd ≤ 2 ^ toColoringParams.t
  h100H_le : 100 * toColoringParams.H ≤ 2 ^ toColoringParams.t
  /-- Private input address assigned injectively to each sender. -/
  privIn : toColoringParams.Snd → Addr toColoringParams.t
  privIn_inj : Function.Injective privIn
  /-- Explicit bijection numbering senders `0 .. #Snd - 1`. -/
  sndNum : toColoringParams.Snd ≃ Fin (Fintype.card toColoringParams.Snd)
  /-- Explicit bijection numbering relay ordinary units `0 .. #RlyUnits - 1`. -/
  rlyUnitNum : (Σ r : toColoringParams.Rly, Fin (toColoringParams.rlySlots r)) ≃
    Fin (∑ r : toColoringParams.Rly, toColoringParams.rlySlots r)

namespace ColoringSetup

variable (S : ColoringSetup)

/-- Number of basic cliques `N - U`. -/
def numBasic : ℕ := S.N - S.totalUnits

/-- Object ID (0-based in `Fin N`) of basic clique `u`. -/
def basicObj (u : Fin S.numBasic) : Fin S.N := ⟨u.1, by have := S.hU_lt; dsimp only [numBasic] at *; omega⟩

/-- Object ID (0-based in `Fin N`) of sender `snd`'s ordinary unit `j : Fin (bS - 1)`. -/
def sndUnitObj (snd : S.Snd) (j : Fin (S.bS - 1)) : Fin S.N :=
  ⟨S.numBasic + (S.sndNum snd).1 * (S.bS - 1) + j.1, by
    have h1 : (S.sndNum snd).1 + 1 ≤ Fintype.card S.Snd := (S.sndNum snd).2
    have h2 : j.1 + 1 ≤ S.bS - 1 := j.2
    have h3 : S.numBasic + S.totalUnits = S.N := Nat.sub_add_cancel (le_of_lt S.hU_lt)
    have h4 : Fintype.card S.Snd * (S.bS - 1) ≤ S.totalUnits := Nat.le_add_right _ _
    nlinarith⟩

/-- Object ID (0-based in `Fin N`) of relay `r`'s ordinary unit `j : Fin (rlySlots r)`. -/
def rlyUnitObj (r : S.Rly) (j : Fin (S.rlySlots r)) : Fin S.N :=
  ⟨S.numBasic + Fintype.card S.Snd * (S.bS - 1) + (S.rlyUnitNum ⟨r, j⟩).1, by
    have h1 := (S.rlyUnitNum ⟨r, j⟩).2
    have h3 : S.numBasic + S.totalUnits = S.N := Nat.sub_add_cancel (le_of_lt S.hU_lt)
    have h4 : S.totalUnits = Fintype.card S.Snd * (S.bS - 1) + ∑ r' : S.Rly, S.rlySlots r' := rfl
    omega⟩

/-- 1-based inclusive range `[selfLo snd, selfHi snd]` of sender `snd`'s own ordinary units. -/
def selfLo (snd : S.Snd) : ℕ := S.numBasic + (S.sndNum snd).1 * (S.bS - 1) + 1
def selfHi (snd : S.Snd) : ℕ := S.selfLo snd + (S.bS - 1) - 1

lemma sndUnitObj_in_selfRange (snd : S.Snd) (j : Fin (S.bS - 1)) :
    S.selfLo snd ≤ (S.sndUnitObj snd j).1 + 1 ∧ (S.sndUnitObj snd j).1 + 1 ≤ S.selfHi snd := by
  have hbS : 2 ≤ S.bS := by dsimp only [ColoringParams.bS]; omega
  dsimp only [selfLo, selfHi, sndUnitObj]
  omega

lemma basicObj_not_in_selfRange (snd : S.Snd) (u : Fin S.numBasic) :
    (S.basicObj u).1 + 1 < S.selfLo snd := by
  dsimp only [basicObj, selfLo]; omega

lemma sndUnitObj_not_in_other_selfRange {snd₁ snd₂ : S.Snd} (hne : snd₁ ≠ snd₂)
    (j : Fin (S.bS - 1)) :
    (S.sndUnitObj snd₁ j).1 + 1 < S.selfLo snd₂ ∨
      S.selfHi snd₂ < (S.sndUnitObj snd₁ j).1 + 1 := by
  have hbS : 2 ≤ S.bS := by dsimp only [ColoringParams.bS]; omega
  have hnum_ne : (S.sndNum snd₁).1 ≠ (S.sndNum snd₂).1 := fun h =>
    hne (S.sndNum.injective (Fin.ext h))
  dsimp only [sndUnitObj, selfLo, selfHi]
  rcases lt_or_gt_of_ne hnum_ne with hlt | hgt
  · left
    have h1 : (S.sndNum snd₁).1 + 1 ≤ (S.sndNum snd₂).1 := hlt
    have h2 : j.1 + 1 ≤ S.bS - 1 := j.2
    nlinarith
  · right
    have h1 : (S.sndNum snd₂).1 + 1 ≤ (S.sndNum snd₁).1 := hgt
    have hmul : (S.sndNum snd₂).1 * (S.bS - 1) + (S.bS - 1) ≤ (S.sndNum snd₁).1 * (S.bS - 1) := by
      have := Nat.mul_le_mul_right (S.bS - 1) h1; linarith
    omega

lemma rlyUnitObj_not_in_selfRange (snd : S.Snd) (r : S.Rly) (j : Fin (S.rlySlots r)) :
    S.selfHi snd < (S.rlyUnitObj r j).1 + 1 := by
  have hbS : 2 ≤ S.bS := by dsimp only [ColoringParams.bS]; omega
  have h1 : (S.sndNum snd).1 + 1 ≤ Fintype.card S.Snd := (S.sndNum snd).2
  have hmul : (S.sndNum snd).1 * (S.bS - 1) + (S.bS - 1) ≤ Fintype.card S.Snd * (S.bS - 1) := by
    have := Nat.mul_le_mul_right (S.bS - 1) h1; linarith
  dsimp only [rlyUnitObj, selfLo, selfHi]
  omega

/-- Input relay at column `0` for address `a : Addr t`. -/
def inputRelay (a : Addr S.t) : S.Rly :=
  ⟨(⟨0, by omega⟩, a, ⟨0, S.R_net_pos⟩), fun _ => rfl⟩

/-- Destination relay of non-output relay `r` (`r.1.1.1 < 2 * t`) on port `(flip, cp)`. -/
def nextRelay (r : S.Rly) (hlt : r.1.1.1 < 2 * S.t) (flip : Bool) (cp : Fin S.R_net) : S.Rly :=
  ⟨(⟨r.1.1.1 + 1, by omega⟩, S.stepAddr r.1.1 r.1.2.1 flip,
    if r.1.1.1 + 1 = 2 * S.t then ⟨0, S.R_net_pos⟩ else cp), by
    intro h
    dsimp only at h ⊢
    rcases h with h0 | h2t
    · omega
    · simp only [h2t, ↓reduceIte]⟩

/-- Unit `0` of any relay `r`. -/
def rlyUnit0 (r : S.Rly) : Fin S.N :=
  S.rlyUnitObj r ⟨0, by
    dsimp only [ColoringParams.rlySlots, ColoringParams.bRin, ColoringParams.bRout]
    split_ifs <;> have := S.hL <;> omega⟩

/-- Validity of a label for a sender active slot (`coloring.md` §2). -/
def validSndLbl (snd : S.Snd) : SndSlot S.L S.D S.b → SndLbl S.L S.p → Prop
  | .port,          .unit         => True
  | .msgBit _,      .bit _        => True
  | .checkPos,      .pos _        => True
  | .checkLeN,      .optPos _     => True
  | .checkNotSelf,  .dirPos _ _   => True
  | .circWire g,    .bit v        =>
      (g.1 + 1 = (S.stages snd.1).numGates → v = true)
  | .circGate _,    .gatePair _ _ => True
  | .polySum _ k,   .fieldVal v   => (k.1 = 0 → v = 0)
  | .polyStep _ _,  .stepPair _ _ => True
  | _,              _             => False

instance instDecValidSndLbl (snd : S.Snd) (sl : SndSlot S.L S.D S.b) (l : SndLbl S.L S.p) :
    Decidable (S.validSndLbl snd sl l) := by
  cases sl <;> cases l <;> unfold validSndLbl <;> infer_instance

/-- Discarded-variant condition at sender active slots (`coloring.md` §2):
1. Unused coordinates fixed to `0` to keep cardinality tight.
2. At a test slot `polySum j k` (`k.1 = L`), discard variants with `c₁ = j` or `c₂ = j`. -/
def validSndCoords (sl : SndSlot S.L S.D S.b) (c₁ c₂ cDest : Fin S.b) : Prop :=
  (sl.idx.1 = 0 → c₁.1 = 0) ∧
  (sl.idx.1 = S.bS - 1 → c₂.1 = 0) ∧
  (sl ≠ .port → cDest.1 = 0) ∧
  (∀ (j : Fin S.b) (k : Fin (S.L + 1)), sl = .polySum j k → k.1 = S.L → c₁ ≠ j ∧ c₂ ≠ j)

/-- Validity of a label for a non-output relay active slot. -/
def validRlyInLbl (r : S.Rly) : RlyInSlot S.L → RlyLbl S.L S.R_net → Prop
  | .port,     .port _ cp  => (r.1.1.1 + 1 = 2 * S.t → cp.1 = 0)
  | .msgBit _, .bit _      => True
  | .fwd _,    .fwd _ cp _ => (r.1.1.1 + 1 = 2 * S.t → cp.1 = 0)
  | _,         _           => False

/-- Validity of a label for an output relay active slot. -/
def validRlyOutLbl (r : S.Rly) : RlyOutSlot S.t S.L → RlyLbl S.L S.R_net → Prop
  | .msgBit _,    .bit _        => True
  | .cutBit _ _,  .bit _        => True
  | .piv d,       .optPos o     => (r.1.2.1 d = true → o ≠ none)
  | .cmpPair _ _, .bitPair _ _  => True
  | _,            _             => False

/-- Full vertex type of `FGraph S` (`coloring.md` §2). -/
inductive FVertex : Type
  | basic (u : Fin S.numBasic) (c : Fin S.b)
  | sndOrd (snd : S.Snd) (j : Fin (S.bS - 1)) (c : Fin S.b)
  | rlyOrd (r : S.Rly) (j : Fin (S.rlySlots r)) (c : Fin S.b)
  | sndAct (snd : S.Snd) (sl : SndSlot S.L S.D S.b) (lbl : SndLbl S.L S.p)
      (c₁ c₂ cDest : Fin S.b)
      (hlbl : S.validSndLbl snd sl lbl)
      (hcoords : S.validSndCoords sl c₁ c₂ cDest)
  | rlyInAct (r : S.Rly) (hlt : r.1.1.1 < 2 * S.t)
      (sl : RlyInSlot S.L) (lbl : RlyLbl S.L S.R_net)
      (c₁ c₂ cDest : Fin S.b)
      (hlbl : S.validRlyInLbl r sl lbl)
      (hc₂ : sl.idx.1 + 1 = S.bRin → c₂.1 = 0)
      (hcD : sl ≠ .port → cDest.1 = 0)
  | rlyOutAct (r : S.Rly) (heq : r.1.1.1 = 2 * S.t)
      (sl : RlyOutSlot S.t S.L) (lbl : RlyLbl S.L S.R_net)
      (c₁ c₂ : Fin S.b)
      (hlbl : S.validRlyOutLbl r sl lbl)
      (hc₂ : sl.idx.1 + 1 = S.bRout → c₂.1 = 0)
  deriving DecidableEq

/-- Explicit list of `(object, coord)` pairs that vertex `v` depends on (`≤ 3` entries). -/
def vDeps : S.FVertex → List (Fin S.N × Fin S.b)
  | .basic u c => [(S.basicObj u, c)]
  | .sndOrd snd j c => [(S.sndUnitObj snd j, c)]
  | .rlyOrd r j c => [(S.rlyUnitObj r j, c)]
  | .sndAct snd sl _ c₁ c₂ cDest _ _ =>
      (if h1 : 0 < sl.idx.1 then [(S.sndUnitObj snd ⟨sl.idx.1 - 1, by
        have := sl.idx.2; dsimp only [ColoringParams.bS] at *; omega⟩, c₁)] else []) ++
      (if h2 : sl.idx.1 < S.bS - 1 then [(S.sndUnitObj snd ⟨sl.idx.1, h2⟩, c₂)] else []) ++
      (if sl = .port then [(S.rlyUnit0 (S.inputRelay (S.privIn snd)), cDest)] else [])
  | .rlyInAct r hlt sl lbl c₁ c₂ cDest _ _ _ =>
      have hslots : S.rlySlots r = S.bRin := by
        dsimp only [ColoringParams.rlySlots]
        split_ifs with h
        · omega
        · rfl
      [(S.rlyUnitObj r ⟨sl.idx.1, by rw [hslots]; exact sl.idx.2⟩, c₁)] ++
      (if h2 : sl.idx.1 + 1 < S.bRin then
        [(S.rlyUnitObj r ⟨sl.idx.1 + 1, by rw [hslots]; exact h2⟩, c₂)] else []) ++
      (match sl, lbl with
       | .port, .port flip cp => [(S.rlyUnit0 (S.nextRelay r hlt flip cp), cDest)]
       | _, _ => [])
  | .rlyOutAct r heq sl _ c₁ c₂ _ _ =>
      have hslots : S.rlySlots r = S.bRout := by
        dsimp only [ColoringParams.rlySlots]; simp [heq]
      [(S.rlyUnitObj r ⟨sl.idx.1, by rw [hslots]; exact sl.idx.2⟩, c₁)] ++
      (if h2 : sl.idx.1 + 1 < S.bRout then
        [(S.rlyUnitObj r ⟨sl.idx.1 + 1, by rw [hslots]; exact h2⟩, c₂)] else [])

/-- Key property of discarded variants (`coloring.md` §3): a test vertex of index `j`
NEVER has any dependency `(y, j)` with coordinate `j`. -/
lemma test_not_dep_same_index (snd : S.Snd) (j : Fin S.b) (lbl : SndLbl S.L S.p)
    (c₁ c₂ cDest : Fin S.b) (hlbl : S.validSndLbl snd (.polySum j (Fin.last S.L)) lbl)
    (hcoords : S.validSndCoords (.polySum j (Fin.last S.L)) c₁ c₂ cDest) (y : Fin S.N) :
    (y, j) ∉ S.vDeps (.sndAct snd (.polySum j (Fin.last S.L)) lbl c₁ c₂ cDest hlbl hcoords) := by
  have hne := hcoords.2.2.2 j (Fin.last S.L) rfl rfl
  simp only [vDeps, List.mem_append, not_or]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · split_ifs
    · simp only [List.mem_singleton, Prod.mk.injEq, not_and]
      intro _; exact hne.1.symm
    · simp
  · split_ifs
    · simp only [List.mem_singleton, Prod.mk.injEq, not_and]
      intro _; exact hne.2.symm
    · simp
  · simp

/-! ## 3. Directed compatibility & symmetric edge relation `FGraph S` -/

/-- Pairwise incompatibility between two active slots within the SAME sender `snd`. -/
def sndLocalConflict (snd : S.Snd) :
    SndSlot S.L S.D S.b → SndLbl S.L S.p → SndSlot S.L S.D S.b → SndLbl S.L S.p → Prop
  | .checkPos, .pos k, .msgBit k', .bit v => k = k' ∧ v ≠ true
  | .checkLeN, .optPos none, .msgBit k, .bit v => v ≠ natBits S.L S.N k
  | .checkLeN, .optPos (some d), .msgBit k, .bit v =>
      (d < k ∧ v ≠ natBits S.L S.N k) ∨ (d = k ∧ ¬ (v = false ∧ natBits S.L S.N k = true))
  | .checkNotSelf, .dirPos false d, .msgBit k, .bit v =>
      (d < k ∧ v ≠ natBits S.L (S.selfLo snd) k) ∨
      (d = k ∧ ¬ (v = false ∧ natBits S.L (S.selfLo snd) k = true))
  | .checkNotSelf, .dirPos true d, .msgBit k, .bit v =>
      (d < k ∧ v ≠ natBits S.L (S.selfHi snd) k) ∨
      (d = k ∧ ¬ (natBits S.L (S.selfHi snd) k = false ∧ v = true))
  | .circGate g, .gatePair a b, .msgBit k, .bit v =>
      ∃ hg : g.1 < (S.stages snd.1).numGates,
        let C := (S.stages snd.1).circuit snd.2.1
        ((C.inL ⟨g.1, hg⟩).1 = k.1 ∧ v ≠ a) ∨
        ((C.inR ⟨g.1, hg⟩).1 = k.1 ∧ v ≠ b)
  | .circGate g, .gatePair a b, .circWire g', .bit v =>
      ∃ hg : g.1 < (S.stages snd.1).numGates,
        let C := (S.stages snd.1).circuit snd.2.1
        ((C.inL ⟨g.1, hg⟩).1 = S.L + g'.1 ∧ v ≠ a) ∨
        ((C.inR ⟨g.1, hg⟩).1 = S.L + g'.1 ∧ v ≠ b) ∨
        (g' = g ∧ v ≠ C.table ⟨g.1, hg⟩ a b)
  | .polyStep j k, .stepPair sp bit, .polySum j' k', .fieldVal v =>
      j = j' ∧ ((k'.1 = k.1 ∧ v ≠ sp) ∨
        (k'.1 = k.1 + 1 ∧ v ≠ sp + (if bit then ((j.1 + 1 : ℕ) : ZMod S.p) ^ k.1 else 0)))
  | .polyStep _ k, .stepPair _ bit, .msgBit k', .bit v =>
      k = k' ∧ v ≠ bit
  | _, _, _, _ => False

/-- Pairwise incompatibility within a non-output relay. -/
def rlyInLocalConflict :
    RlyInSlot S.L → RlyLbl S.L S.R_net → RlyInSlot S.L → RlyLbl S.L S.R_net → Prop
  | .fwd _, .fwd f c _, .port, .port f' c' => (f, c) ≠ (f', c')
  | .fwd k, .fwd _ _ b, .msgBit k', .bit v => k = k' ∧ b ≠ v
  | _, _, _, _ => False

/-- Pairwise incompatibility within an output relay `r`. -/
def rlyOutLocalConflict (r : S.Rly) :
    RlyOutSlot S.t S.L → RlyLbl S.L S.R_net → RlyOutSlot S.t S.L → RlyLbl S.L S.R_net → Prop
  | .cmpPair _ k, .bitPair bm _, .msgBit k', .bit v => k = k' ∧ bm ≠ v
  | .cmpPair d k, .bitPair _ bc, .cutBit d' k', .bit v => d = d' ∧ k = k' ∧ bc ≠ v
  | .cmpPair d k, .bitPair bm bc, .piv d', .optPos o =>
      d = d' ∧
      match o with
      | none => bm ≠ bc
      | some q => (q < k ∧ bm ≠ bc) ∨
          (q = k ∧ if r.1.2.1 d then ¬ (bm = true ∧ bc = false)
                   else ¬ (bm = false ∧ bc = true))
  | _, _, _, _ => False

/-- Directed edge relation `rawEdge u v` (symmetrized in `FGraph S`). -/
def rawEdge : S.FVertex → S.FVertex → Prop
  | .basic u₁ _, .basic u₂ _ => u₁ = u₂
  | .sndOrd s₁ j₁ _, .sndOrd s₂ j₂ _ => s₁ = s₂ ∧ j₁ = j₂
  | .sndOrd s₁ _ _, .sndAct s₂ _ _ _ _ _ _ _ => s₁ = s₂
  | .rlyOrd r₁ j₁ _, .rlyOrd r₂ j₂ _ => r₁ = r₂ ∧ j₁.1 = j₂.1
  | .rlyOrd r₁ _ _, .rlyInAct r₂ _ _ _ _ _ _ _ _ _ => r₁ = r₂
  | .rlyOrd r₁ _ _, .rlyOutAct r₂ _ _ _ _ _ _ _ => r₁ = r₂
  | .sndAct s₁ sl₁ l₁ _ _ _ _ _, v@(.sndAct s₂ sl₂ l₂ _ _ _ _ _) =>
      (s₁ = s₂ ∧ (sl₁ = sl₂ ∨ S.sndLocalConflict s₁ sl₁ l₁ sl₂ l₂)) ∨
      -- Mark edge from test vertex `(s₁, sl₁, l₁)` to any vertex carrying a matching `(y, j)`:
      (∃ (j : Fin S.b) (val : ZMod S.p),
        sl₁ = .polySum j (Fin.last S.L) ∧ l₁ = .fieldVal val ∧
        ∃ y : Fin S.N,
          (S.stages s₁.1).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ s₁.2.1 ∧
          (binPoly S.p S.L (y.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) = val ∧
          (y, j) ∈ S.vDeps v)
  | .sndAct s₁ sl₁ l₁ _ _ _ _ _, w =>
      -- Mark edges to non-sender-active vertices, plus sender→input-relay port trigger & msg forward:
      (∃ (j : Fin S.b) (val : ZMod S.p),
        sl₁ = .polySum j (Fin.last S.L) ∧ l₁ = .fieldVal val ∧
        ∃ y : Fin S.N,
          (S.stages s₁.1).adj ⟨y.1 + 1, by have := y.2; have := S.h2N; omega⟩ s₁.2.1 ∧
          (binPoly S.p S.L (y.1 + 1)).eval ((j.1 + 1 : ℕ) : ZMod S.p) = val ∧
          (y, j) ∈ S.vDeps w) ∨
      (match sl₁, l₁, w with
       | .port, _, .rlyOrd r j _ => r = S.inputRelay (S.privIn s₁) ∧ j.1 = 0
       | .msgBit k, .bit v, .rlyInAct r _ (.msgBit k') (.bit v') _ _ _ _ _ _ =>
           r = S.inputRelay (S.privIn s₁) ∧ k = k' ∧ v ≠ v'
       | _, _, _ => False)
  | .rlyInAct r₁ hlt₁ sl₁ l₁ _ _ _ _ _ _, .rlyInAct r₂ hlt₂ sl₂ l₂ _ _ _ _ _ _ =>
      (r₁ = r₂ ∧ (sl₁ = sl₂ ∨ S.rlyInLocalConflict sl₁ l₁ sl₂ l₂)) ∨
      -- Port destination uniqueness between distinct relays in the same column:
      (match sl₁, l₁, sl₂, l₂ with
       | .port, .port f₁ c₁, .port, .port f₂ c₂ =>
           r₁ ≠ r₂ ∧ r₁.1.1 = r₂.1.1 ∧
           S.nextRelay r₁ hlt₁ f₁ c₁ = S.nextRelay r₂ hlt₂ f₂ c₂
       | .fwd k, .fwd f c b, .msgBit k', .bit v =>
           r₂ = S.nextRelay r₁ hlt₁ f c ∧ k = k' ∧ b ≠ v
       | _, _, _, _ => False)
  | .rlyInAct r₁ hlt₁ sl₁ l₁ _ _ _ _ _ _, .rlyOutAct r₂ _ sl₂ l₂ _ _ _ _ =>
      match sl₁, l₁, sl₂, l₂ with
      | .fwd k, .fwd f c b, .msgBit k', .bit v =>
          r₂ = S.nextRelay r₁ hlt₁ f c ∧ k = k' ∧ b ≠ v
      | _, _, _, _ => False
  | .rlyInAct r₁ hlt₁ sl₁ l₁ _ _ _ _ _ _, .rlyOrd r₂ j₂ _ =>
      -- Trigger unit 0 at destination relay:
      match sl₁, l₁ with
      | .port, .port f c => r₂ = S.nextRelay r₁ hlt₁ f c ∧ j₂.1 = 0
      | _, _ => False
  | .rlyOutAct r₁ _ sl₁ l₁ _ _ _ _, .rlyOutAct r₂ _ sl₂ l₂ _ _ _ _ =>
      (r₁ = r₂ ∧ (sl₁ = sl₂ ∨ S.rlyOutLocalConflict r₁ sl₁ l₁ sl₂ l₂)) ∨
      -- Output ancestor cut agreement:
      (match sl₁, l₁, sl₂, l₂ with
       | .cutBit d k, .bit v₁, .cutBit d' k', .bit v₂ =>
           d = d' ∧ k = k' ∧ v₁ ≠ v₂ ∧ (∀ i : Fin S.t, i < d → r₁.1.2.1 i = r₂.1.2.1 i)
       | _, _, _, _ => False)
  | _, _ => False

/-- The deletion-resistant low-chromatic graph `FGraph S` (`coloring.md` §2). -/
def FGraph : SimpleGraph S.FVertex where
  Adj u v := u ≠ v ∧ (S.rawEdge u v ∨ S.rawEdge v u)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-! ## 4. Explicit Proper Coloring (`coloring.md` §3) -/

/-- Explicit finite color palette of polynomial size in `L` (`coloring.md` §3). -/
inductive FColorIdx : Type
  | basic (c : Fin S.b)
  | sndOrd (j : Fin (S.bS - 1)) (c : Fin S.b)
  | sndTest (j : Fin S.b) (v : ZMod S.p) (c₁ c₂ : Fin S.b)
  | sndAct (sl : SndSlot S.L S.D S.b) (lbl : SndLbl S.L S.p) (c₁ c₂ cDest : Fin S.b)
  | rlyOrd (col : Fin (2 * S.t + 1)) (j : Fin (max S.bRin S.bRout)) (c : Fin S.b)
  | rlyPort (col : Fin (2 * S.t + 1)) (predBit : Bool) (selfCp : Fin S.R_net)
      (lbl : RlyLbl S.L S.R_net) (c₁ c₂ cDest : Fin S.b)
  | rlyInAct (col : Fin (2 * S.t + 1)) (sl : RlyInSlot S.L) (lbl : RlyLbl S.L S.R_net)
      (c₁ c₂ : Fin S.b)
  | rlyOutCut (d : Fin S.t) (k : Fin S.L) (bit : Bool) (c₁ c₂ : Fin S.b)
  | rlyOutAct (sl : RlyOutSlot S.t S.L) (lbl : RlyLbl S.L S.R_net) (c₁ c₂ : Fin S.b)
  deriving DecidableEq

/-- Explicit coloring map `fColor : FVertex → FColorIdx` (`coloring.md` §3). -/
def fColor : S.FVertex → S.FColorIdx
  | .basic _ c => .basic c
  | .sndOrd _ j c => .sndOrd j c
  | .rlyOrd r j c => .rlyOrd r.1.1 ⟨j.1, by
      have hj := j.2
      dsimp only [ColoringParams.rlySlots] at hj
      split_ifs at hj <;> omega⟩ c
  | .sndAct _ (.polySum j k) (.fieldVal v) c₁ c₂ _ _ _ =>
      if k.1 = S.L then .sndTest j v c₁ c₂
      else .sndAct (.polySum j k) (.fieldVal v) c₁ c₂ ⟨0, by have := S.hb_eq; omega⟩
  | .sndAct _ sl lbl c₁ c₂ cDest _ _ => .sndAct sl lbl c₁ c₂ cDest
  | .rlyInAct r _ .port lbl c₁ c₂ cDest _ _ _ =>
      .rlyPort r.1.1 (r.1.2.1 ⟨r.1.1.1 % S.t, Nat.mod_lt _ S.ht1⟩) r.1.2.2 lbl c₁ c₂ cDest
  | .rlyInAct r _ sl lbl c₁ c₂ _ _ _ _ => .rlyInAct r.1.1 sl lbl c₁ c₂
  | .rlyOutAct _ _ (.cutBit d k) (.bit v) c₁ c₂ _ _ => .rlyOutCut d k v c₁ c₂
  | .rlyOutAct _ _ sl lbl c₁ c₂ _ _ => .rlyOutAct sl lbl c₁ c₂

private def FColorIdx.tag : S.FColorIdx → ℕ
  | .basic _ => 0
  | .sndOrd _ _ => 1
  | .sndTest _ _ _ _ => 2
  | .sndAct _ _ _ _ _ => 2
  | .rlyOrd _ _ _ => 3
  | .rlyPort _ _ _ _ _ _ _ => 4
  | .rlyInAct _ _ _ _ _ => 4
  | .rlyOutCut _ _ _ _ _ => 5
  | .rlyOutAct _ _ _ _ => 5

private lemma fColor_tag_sndAct (s : S.Snd) (sl : SndSlot S.L S.D S.b) (l : SndLbl S.L S.p)
    (c₁ c₂ cD : Fin S.b) (hl : S.validSndLbl s sl l) (hc : S.validSndCoords sl c₁ c₂ cD) :
    (S.fColor (.sndAct s sl l c₁ c₂ cD hl hc)).tag = 2 := by
  cases sl with
  | polySum j k =>
    cases l with
    | fieldVal v => simp only [fColor]; split_ifs <;> rfl
    | _ => rfl
  | _ => rfl

private lemma fColor_tag_rlyInAct (r : S.Rly) (hlt : r.1.1.1 < 2 * S.t)
    (sl : RlyInSlot S.L) (l : RlyLbl S.L S.R_net) (c₁ c₂ cD : Fin S.b)
    (hl : S.validRlyInLbl r sl l) (hc₂ : sl.idx.1 + 1 = S.bRin → c₂.1 = 0)
    (hcD : sl ≠ .port → cD.1 = 0) :
    (S.fColor (.rlyInAct r hlt sl l c₁ c₂ cD hl hc₂ hcD)).tag = 4 := by
  cases sl <;> rfl

private lemma fColor_tag_rlyOutAct (r : S.Rly) (heq : r.1.1.1 = 2 * S.t)
    (sl : RlyOutSlot S.t S.L) (l : RlyLbl S.L S.R_net) (c₁ c₂ : Fin S.b)
    (hl : S.validRlyOutLbl r sl l) (hc₂ : sl.idx.1 + 1 = S.bRout → c₂.1 = 0) :
    (S.fColor (.rlyOutAct r heq sl l c₁ c₂ hl hc₂)).tag = 5 := by
  cases sl with
  | cutBit d k => cases l <;> rfl
  | _ => rfl

private def FColorIdx.sndSlot? : S.FColorIdx → Option (SndSlot S.L S.D S.b)
  | .sndTest j _ _ _ => some (.polySum j (Fin.last S.L))
  | .sndAct sl _ _ _ _ => some sl
  | _ => none

private lemma fColor_sndSlot?_sndAct (s : S.Snd) (sl : SndSlot S.L S.D S.b) (l : SndLbl S.L S.p)
    (c₁ c₂ cD : Fin S.b) (hl : S.validSndLbl s sl l) (hc : S.validSndCoords sl c₁ c₂ cD) :
    (S.fColor (.sndAct s sl l c₁ c₂ cD hl hc)).sndSlot? = some sl := by
  cases sl with
  | polySum j k =>
    cases l with
    | fieldVal v =>
      simp only [fColor]
      split_ifs with hk
      · exact congrArg (fun x => some (SndSlot.polySum j x)) (Fin.ext hk.symm)
      · rfl
    | _ => rfl
  | _ => rfl

private lemma fColor_sndAct_slot_eq {s₁ s₂ : S.Snd} {sl₁ sl₂ : SndSlot S.L S.D S.b}
    {l₁ l₂ : SndLbl S.L S.p} {c₁ c₂ cD₁ d₁ d₂ cD₂ : Fin S.b}
    {hl₁ : S.validSndLbl s₁ sl₁ l₁} {hc₁ : S.validSndCoords sl₁ c₁ c₂ cD₁}
    {hl₂ : S.validSndLbl s₂ sl₂ l₂} {hc₂ : S.validSndCoords sl₂ d₁ d₂ cD₂}
    (heq : S.fColor (.sndAct s₁ sl₁ l₁ c₁ c₂ cD₁ hl₁ hc₁) =
      S.fColor (.sndAct s₂ sl₂ l₂ d₁ d₂ cD₂ hl₂ hc₂)) : sl₁ = sl₂ := by
  have h := congrArg (FColorIdx.sndSlot? S) heq
  rw [fColor_sndSlot?_sndAct, fColor_sndSlot?_sndAct] at h
  exact Option.some.inj h

/-- Key helper: `rawEdge u v` implies `fColor u ≠ fColor v` whenever `u ≠ v` (`coloring.md` §3). -/
lemma fColor_ne_of_rawEdge {u v : S.FVertex} (hne : u ≠ v) (h : S.rawEdge u v) :
    S.fColor u ≠ S.fColor v := by
  intro heq
  cases u with
  | basic u₁ c₁ =>
    cases v with
    | basic u₂ c₂ =>
      have hu : u₁ = u₂ := h
      have hc : c₁ = c₂ := by simpa [fColor] using heq
      exact hne (by subst hu hc; rfl)
    | _ => simp [rawEdge] at h
  | sndOrd s₁ j₁ c₁ =>
    cases v with
    | sndOrd s₂ j₂ c₂ =>
      rcases h with ⟨rfl, rfl⟩
      have hc : c₁ = c₂ := by simpa [fColor] using heq
      exact hne (by subst hc; rfl)
    | sndAct s₂ sl₂ l₂ d₁ d₂ cD₂ hl₂ hc₂ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_sndAct] at ht; simp [fColor, FColorIdx.tag] at ht
    | _ => simp [rawEdge] at h
  | rlyOrd r₁ j₁ c₁ =>
    cases v with
    | rlyOrd r₂ j₂ c₂ =>
      rcases h with ⟨rfl, hj⟩
      have hj' : j₁ = j₂ := Fin.ext hj
      have hc : c₁ = c₂ := (FColorIdx.rlyOrd.inj heq).2.2
      exact hne (by subst hj' hc; rfl)
    | rlyInAct r₂ hlt₂ sl₂ l₂ d₁ d₂ cD₂ hl₂ hc₂ hd₂ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_rlyInAct] at ht; simp [fColor, FColorIdx.tag] at ht
    | rlyOutAct r₂ heq₂ sl₂ l₂ d₁ d₂ hl₂ hc₂ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_rlyOutAct] at ht; simp [fColor, FColorIdx.tag] at ht
    | _ => simp [rawEdge] at h
  | sndAct s₁ sl₁ l₁ c₁ c₂ cD₁ hlbl₁ hc₁ =>
    cases v with
    | sndAct s₂ sl₂ l₂ d₁ d₂ cD₂ hlbl₂ hc₂ =>
      rcases h with ⟨rfl, hsame | hconf⟩ | ⟨j, val, rfl, rfl, y, _, _, hdep⟩
      · -- Same sender, same slot: same color forces same label and coords, hence `u = v`!
        subst hsame
        cases sl₁ with
        | polySum j k =>
          cases l₁ <;> cases l₂ <;> simp [validSndLbl] at hlbl₁ hlbl₂
          simp only [fColor] at heq
          by_cases hk : k.1 = S.L
          · simp only [hk, ↓reduceIte, FColorIdx.sndTest.injEq] at heq
            rcases heq with ⟨_, rfl, rfl, rfl⟩
            have hcd : cD₁ = cD₂ := Fin.ext ((hc₁.2.2.1 (by simp)).trans (hc₂.2.2.1 (by simp)).symm)
            exact hne (by subst hcd; rfl)
          · simp only [hk, ↓reduceIte, FColorIdx.sndAct.injEq] at heq
            rcases heq with ⟨_, hv, rfl, rfl, _⟩
            rcases SndLbl.fieldVal.inj hv with rfl
            have hcd : cD₁ = cD₂ := Fin.ext ((hc₁.2.2.1 (by simp)).trans (hc₂.2.2.1 (by simp)).symm)
            exact hne (by subst hcd; rfl)
        | _ =>
          simp only [fColor, FColorIdx.sndAct.injEq] at heq
          rcases heq with ⟨_, rfl, rfl, rfl, rfl⟩
          exact hne rfl
      · -- Same sender, local conflict: `fColor` forces `sl₁ = sl₂`, contradicting `sndLocalConflict`!
        have hEq : sl₁ = sl₂ := S.fColor_sndAct_slot_eq heq
        subst hEq
        cases sl₁ <;> cases l₁ <;> simp [sndLocalConflict] at hconf
      · -- Mark edge from test `j`: `sl₂` must also have color `sndTest j`, so `sl₂ = polySum j (last L)`!
        have hEq : SndSlot.polySum j (Fin.last S.L) = sl₂ := S.fColor_sndAct_slot_eq heq
        subst hEq
        exact S.test_not_dep_same_index s₂ j l₂ d₁ d₂ cD₂ hlbl₂ hc₂ y hdep
    | basic _ _ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_sndAct] at ht; simp [fColor, FColorIdx.tag] at ht
    | sndOrd _ _ _ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_sndAct] at ht; simp [fColor, FColorIdx.tag] at ht
    | rlyOrd _ _ _ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_sndAct] at ht; simp [fColor, FColorIdx.tag] at ht
    | rlyInAct _ _ _ _ _ _ _ _ _ _ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_sndAct, fColor_tag_rlyInAct] at ht; norm_num at ht
    | rlyOutAct _ _ _ _ _ _ _ _ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_sndAct, fColor_tag_rlyOutAct] at ht; norm_num at ht
  | rlyInAct r₁ hlt₁ sl₁ l₁ c₁ c₂ cD₁ hlbl₁ hc₁ hd₁ =>
    cases v with
    | rlyInAct r₂ hlt₂ sl₂ l₂ d₁ d₂ cD₂ hlbl₂ hc₂ hd₂ =>
      rcases h with ⟨rfl, hsame | hconf⟩ | hport
      · subst hsame
        cases sl₁ with
        | port =>
          simp only [fColor, FColorIdx.rlyPort.injEq] at heq
          rcases heq with ⟨_, _, _, rfl, rfl, rfl, rfl⟩
          exact hne rfl
        | _ =>
          simp only [fColor, FColorIdx.rlyInAct.injEq] at heq
          rcases heq with ⟨_, _, rfl, rfl, rfl⟩
          have hcd : cD₁ = cD₂ := Fin.ext ((hd₁ (by simp)).trans (hd₂ (by simp)).symm)
          exact hne (by subst hcd; rfl)
      · cases sl₁ <;> cases sl₂ <;> simp [rlyInLocalConflict] at hconf
        all_goals simp [fColor] at heq
      · cases sl₁ <;> cases l₁ <;> cases sl₂ <;> cases l₂ <;> simp at hport
        · -- Port conflict: `r₁ ≠ r₂`, same column, same nextRelay!
          rcases hport with ⟨hrne, hcol_eq, hnext_eq⟩
          simp only [fColor, FColorIdx.rlyPort.injEq] at heq
          rcases heq with ⟨_, hbit_eq, hcp_eq, _, _, _, _⟩
          have haddr_eq : S.stepAddr r₁.1.1 r₁.1.2.1 _ = S.stepAddr r₂.1.1 r₂.1.2.1 _ :=
            congrArg (fun r : S.Rly => r.1.2.1) hnext_eq
          rw [← hcol_eq] at haddr_eq
          have hbit_eq' : r₁.1.2.1 ⟨r₁.1.1.1 % S.t, Nat.mod_lt _ S.ht1⟩ =
              r₂.1.2.1 ⟨r₁.1.1.1 % S.t, Nat.mod_lt _ S.ht1⟩ := by
            convert hbit_eq using 2
            exact Fin.ext (by rw [hcol_eq])
          have ha_eq : r₁.1.2.1 = r₂.1.2.1 := S.stepAddr_inj_of_eq hbit_eq' haddr_eq
          exact hrne (Subtype.ext (Prod.ext hcol_eq (Prod.ext ha_eq hcp_eq)))
        · -- `fwd` vs `msgBit`: different `sl` (`fwd ≠ msgBit`)!
          simp [fColor] at heq
    | rlyOutAct _ _ _ _ _ _ _ _ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_rlyInAct, fColor_tag_rlyOutAct] at ht; norm_num at ht
    | rlyOrd _ _ _ =>
      have ht := congrArg (FColorIdx.tag S) heq
      rw [fColor_tag_rlyInAct] at ht; simp [fColor, FColorIdx.tag] at ht
    | _ => simp [rawEdge] at h
  | rlyOutAct r₁ heq₁ sl₁ l₁ c₁ c₂ hlbl₁ hc₁ =>
    cases v with
    | rlyOutAct r₂ heq₂ sl₂ l₂ d₁ d₂ hlbl₂ hc₂ =>
      rcases h with ⟨rfl, hsame | hconf⟩ | hcut
      · subst hsame
        cases sl₁ with
        | cutBit d k =>
          cases l₁ <;> cases l₂ <;> simp [validRlyOutLbl] at hlbl₁ hlbl₂
          simp only [fColor, FColorIdx.rlyOutCut.injEq] at heq
          rcases heq with ⟨_, _, rfl, rfl, rfl⟩
          exact hne rfl
        | _ =>
          simp only [fColor, FColorIdx.rlyOutAct.injEq] at heq
          rcases heq with ⟨_, rfl, rfl, rfl⟩
          exact hne rfl
      · cases sl₁ <;> cases sl₂ <;> simp [rlyOutLocalConflict] at hconf
        all_goals cases l₁ <;> cases l₂ <;> simp [fColor] at heq
      · cases sl₁ <;> cases l₁ <;> cases sl₂ <;> cases l₂ <;> simp at hcut
        rcases hcut with ⟨_, _, hvne, _⟩
        simp only [fColor, FColorIdx.rlyOutCut.injEq] at heq
        exact hvne heq.2.2.1
    | _ => simp [rawEdge] at h

/-- `fColor` is a proper coloring of `FGraph S` (`coloring.md` §3). -/
theorem fColor_proper {u v : S.FVertex} (hadj : S.FGraph.Adj u v) :
    S.fColor u ≠ S.fColor v := by
  rcases hadj with ⟨hne, h | h⟩
  · exact S.fColor_ne_of_rawEdge hne h
  · exact (S.fColor_ne_of_rawEdge hne.symm h).symm

end ColoringSetup

end DensityFolkman
