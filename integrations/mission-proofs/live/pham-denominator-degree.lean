import Mathlib
import Definitions.Def_Prove2MePhamDenominator

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/Denominator*.lean (the closure of DenominatorTheorem), curated by OpenAI
Codex and Cinna Davis. The question is Pham's on the denominator degree of orbit-level series. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`), with the version backports listed in the explanation; a new
bridge namespace `PhamBridge` (the platform's dynamics, cycle sets and polynomials agree with the
repository's; its level sets are the repository's `firstEntry` sets); and the final theorem
`solution`, which applies `DenominatorForest.pham_denominator_counterexample`.
-/

-- ===== from sc/lean/Conjectures/DenominatorDynamics.lean =====
section
/-!
Exact inverse moves for ordinary Bulgarian solitaire.

A partition is represented by its multiset of positive pile sizes. Sorting is
irrelevant to the operation. The inverse-move parameter is a distinct pile
size, not an occurrence of that size. These results supply the one-step
combinatorial semantics needed by the denominator-degree enumeration. They do
not assert stabilization of the limiting orbit counts or a degree bound.
-/

namespace DenominatorDynamics

def Positive (p : Multiset ℕ) : Prop := ∀ a ∈ p, 0 < a

def decrement : ℕ → Option ℕ
  | 0 => none
  | 1 => none
  | n + 2 => some (n + 1)

def shrink (p : Multiset ℕ) : Multiset ℕ := p.filterMap decrement

def forward (p : Multiset ℕ) : Multiset ℕ := p.card ::ₘ shrink p

def reverseMove (p : Multiset ℕ) (v : ℕ) : Multiset ℕ :=
  (p.erase v).map Nat.succ + Multiset.replicate (v + 1 - p.card) 1

def LegalSize (p : Multiset ℕ) (v : ℕ) : Prop := v ∈ p ∧ p.card ≤ v + 1

theorem shrink_add (p q : Multiset ℕ) : shrink (p + q) = shrink p + shrink q := by
  simp [shrink]

theorem shrink_cons_one (p : Multiset ℕ) : shrink (1 ::ₘ p) = shrink p :=
  Multiset.filterMap_cons_none 1 p rfl

theorem shrink_ones (n : ℕ) : shrink (Multiset.replicate n 1) = 0 := by
  induction n with
  | zero => simp [shrink]
  | succ n ih => simpa only [Multiset.replicate_succ, shrink_cons_one] using ih

theorem shrink_succ (p : Multiset ℕ) (hp : Positive p) :
    shrink (p.map Nat.succ) = p := by
  induction p using Multiset.induction_on with
  | empty => simp [shrink]
  | @cons a p ih =>
    have ha : 0 < a := hp a (by simp)
    have htail : Positive p := fun b hb => hp b (by simp [hb])
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
    simpa [shrink, decrement] using congrArg (fun s => (a + 1) ::ₘ s) (ih htail)

theorem shrink_positive (p : Multiset ℕ) : Positive (shrink p) := by
  intro b hb
  obtain ⟨a, _, ha⟩ := (Multiset.mem_filterMap _ _).mp hb
  cases a with
  | zero => simp [decrement] at ha
  | succ a =>
    cases a with
    | zero => simp [decrement] at ha
    | succ a => simp [decrement] at ha; omega

theorem reverse_positive (p : Multiset ℕ) (v : ℕ) : Positive (reverseMove p v) := by
  intro a ha
  rcases Multiset.mem_add.mp ha with ha | ha
  · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha
    omega
  · have := Multiset.eq_of_mem_replicate ha
    omega

theorem reverse_card (p : Multiset ℕ) (v : ℕ) (hv : LegalSize p v) :
    (reverseMove p v).card = v := by
  have hc := Multiset.card_erase_add_one hv.1
  have hl := hv.2
  simp only [reverseMove, Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  omega

theorem forward_reverse (p : Multiset ℕ) (hp : Positive p) (v : ℕ)
    (hv : LegalSize p v) : forward (reverseMove p v) = p := by
  have hpos : Positive (p.erase v) := fun a ha => hp a (Multiset.mem_of_mem_erase ha)
  rw [forward, reverse_card p v hv]
  rw [reverseMove, shrink_add, shrink_succ _ hpos, shrink_ones, add_zero]
  exact Multiset.cons_erase hv.1

theorem restore_shrink (p : Multiset ℕ) (hp : Positive p) :
    (shrink p).map Nat.succ + Multiset.replicate (p.count 1) 1 = p := by
  induction p using Multiset.induction_on with
  | empty => simp [shrink]
  | @cons a p ih =>
    have ha : 0 < a := hp a (by simp)
    have htail : Positive p := fun b hb => hp b (by simp [hb])
    have hi := ih htail
    by_cases ha1 : a = 1
    · subst a
      rw [shrink_cons_one]
      simpa [Multiset.replicate_succ] using
        congrArg (fun s => 1 ::ₘ s) hi
    · obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
      simpa [shrink, decrement, show b + 2 ≠ 1 by omega] using
        congrArg (fun s => (b + 2) ::ₘ s) hi

theorem card_shrink_add_ones (p : Multiset ℕ) (hp : Positive p) :
    (shrink p).card + p.count 1 = p.card := by
  have := congrArg Multiset.card (restore_shrink p hp)
  simpa using this

theorem sum_succ_map (p : Multiset ℕ) : (p.map Nat.succ).sum = p.sum + p.card := by
  induction p using Multiset.induction_on with
  | empty => simp
  | @cons a p ih => simp [ih, Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm]

theorem forward_preserves_mass (p : Multiset ℕ) (hp : Positive p) :
    (forward p).sum = p.sum := by
  have hs := congrArg Multiset.sum (restore_shrink p hp)
  have hc := card_shrink_add_ones p hp
  simp at hs
  simp only [forward, Multiset.sum_cons]
  omega

theorem reverse_preserves_mass (p : Multiset ℕ) (hp : Positive p) (v : ℕ)
    (hv : LegalSize p v) : (reverseMove p v).sum = p.sum := by
  have hm := forward_preserves_mass (reverseMove p v) (reverse_positive p v)
  rw [forward_reverse p hp v hv] at hm
  exact hm.symm

theorem forward_legal_size (p : Multiset ℕ) (hp : Positive p) :
    LegalSize (forward p) p.card := by
  have hc := card_shrink_add_ones p hp
  constructor
  · simp [forward]
  · simp only [forward, Multiset.card_cons]
    omega

theorem reverse_forward (p : Multiset ℕ) (hp : Positive p) :
    reverseMove (forward p) p.card = p := by
  have hc := card_shrink_add_ones p hp
  have he : p.card + 1 - ((shrink p).card + 1) = p.count 1 := by omega
  simpa only [reverseMove, forward, Multiset.erase_cons_head, Multiset.card_cons, he] using
    restore_shrink p hp

theorem inverse_move_complete (p q : Multiset ℕ) (hq : Positive q)
    (hforward : forward q = p) :
    LegalSize p q.card ∧ reverseMove p q.card = q := by
  subst p
  exact ⟨forward_legal_size q hq, reverse_forward q hq⟩

theorem distinct_sizes_distinct_preimages (p : Multiset ℕ) (v w : ℕ)
    (hv : LegalSize p v) (hw : LegalSize p w) :
    reverseMove p v = reverseMove p w ↔ v = w := by
  constructor
  · intro h
    have hc := congrArg Multiset.card h
    simpa only [reverse_card p v hv, reverse_card p w hw] using hc
  · rintro rfl
    rfl

/-- Every actual preimage has exactly one legal selected size, namely its length. -/
theorem preimage_iff (p q : Multiset ℕ) (hp : Positive p) :
    (Positive q ∧ forward q = p) ↔
      ∃ v, LegalSize p v ∧ q = reverseMove p v := by
  constructor
  · rintro ⟨hq, hf⟩
    obtain ⟨hl, hr⟩ := inverse_move_complete p q hq hf
    exact ⟨q.card, hl, hr.symm⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨reverse_positive p v, forward_reverse p hp v hv⟩

/-- A bijection between distinct legal part sizes and all positive preimages. -/
def preimageEquiv (p : Multiset ℕ) (hp : Positive p) :
    { v : ℕ // LegalSize p v } ≃ { q : Multiset ℕ // Positive q ∧ forward q = p } where
  toFun v := ⟨reverseMove p v, reverse_positive p v, forward_reverse p hp v v.property⟩
  invFun q := ⟨q.val.card, (inverse_move_complete p q q.property.1 q.property.2).1⟩
  left_inv v := Subtype.ext (reverse_card p v v.property)
  right_inv q := Subtype.ext (inverse_move_complete p q q.property.1 q.property.2).2

end DenominatorDynamics
end

-- ===== from sc/lean/Conjectures/DenominatorForest.lean =====
section
/-! Infinite head states for reverse Bulgarian solitaire. The finite cutoff
only certifies that all legal choices are enumerated. It is not part of the
semantic data, and the path counts are proved independent of it. -/

namespace DenominatorForest

structure State where
  value : Nat → Nat
  offset : Int
  cutoff : Nat
  tail_small : ∀ i, cutoff ≤ i → value i ≤ 1

namespace State

def Legal (s : State) (j : Nat) : Prop :=
  (j:Int)+s.offset ≤ s.value j ∧ (j=0 ∨ s.value j ≠ s.value (j-1)+1)

instance (s : State) (j : Nat) : Decidable (s.Legal j) :=
  inferInstanceAs (Decidable
    ((j:Int)+s.offset ≤ s.value j ∧ (j=0 ∨ s.value j ≠ s.value (j-1)+1)))

def searchBound (s : State) : Nat := max s.cutoff ((1-s.offset).toNat+1)

def moves (s : State) : Finset Nat := (Finset.range s.searchBound).filter s.Legal

theorem legal_lt_bound (s : State) (j : Nat) (hj : s.Legal j) : j < s.searchBound := by
  by_cases hcut : j < s.cutoff
  · exact hcut.trans_le (le_max_left _ _)
  · have hsmall := s.tail_small j (by omega)
    have hval := hj.1
    have hmax : (1-s.offset).toNat+1 ≤ s.searchBound := le_max_right _ _
    omega

@[simp] theorem mem_moves (s : State) (j : Nat) : j ∈ s.moves ↔ s.Legal j := by
  simp only [moves,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨s.legal_lt_bound j h,h⟩⟩

def step (s : State) (j : Nat) : State where
  value i := if i < j then s.value i+1 else s.value (i+1)
  offset := (s.value j:Int)-j-1
  cutoff := max j (s.cutoff-1)
  tail_small := by
    intro i hi
    have hj : j ≤ i := (le_max_left _ _).trans hi
    have hc : s.cutoff-1 ≤ i := (le_max_right _ _).trans hi
    simp only [show ¬i < j by omega]
    exact s.tail_small (i+1) (by omega)

def DataEq (s t : State) : Prop := (∀ i, s.value i=t.value i) ∧ s.offset=t.offset

theorem dataEq_refl (s : State) : s.DataEq s := ⟨fun _ => rfl,rfl⟩

theorem dataEq_symm {s t : State} (h : s.DataEq t) : t.DataEq s :=
  ⟨fun i => (h.1 i).symm,h.2.symm⟩

theorem dataEq_trans {s t u : State} (h : s.DataEq t) (h' : t.DataEq u) : s.DataEq u :=
  ⟨fun i => (h.1 i).trans (h'.1 i),h.2.trans h'.2⟩

theorem legal_congr {s t : State} (h : s.DataEq t) (j : Nat) : s.Legal j ↔ t.Legal j := by
  simp only [Legal,h.1 j,h.1 (j-1),h.2]

theorem moves_congr {s t : State} (h : s.DataEq t) : s.moves=t.moves := by
  ext j
  rw [mem_moves,mem_moves]
  exact legal_congr h j

theorem step_congr {s t : State} (h : s.DataEq t) (j : Nat) :
    (s.step j).DataEq (t.step j) := by
  constructor
  · intro i
    simp only [step,h.1 i,h.1 (i+1)]
  · simp only [step,h.1 j]

def Sorted (s : State) : Prop := ∀ i, s.value (i+1) ≤ s.value i+1

theorem sorted_dataEq {s t : State} (h : s.DataEq t) (hs : s.Sorted) : t.Sorted := by
  intro i
  simpa only [h.1 i,h.1 (i+1)] using hs i

theorem physical_antitone (s : State) (hs : s.Sorted) :
    Antitone (fun i => (s.value i:Int)-i) := by
  apply antitone_nat_of_succ_le
  intro i
  have hh := hs i
  omega

theorem step_sorted (s : State) (hs : s.Sorted) (j : Nat) : (s.step j).Sorted := by
  intro i
  have h0 := hs i
  have h1 := hs (i+1)
  dsimp [step]
  split_ifs <;> omega

theorem value_sub_index_le (s : State) (hs : s.Sorted) (j : Nat) :
    (s.value j:Int)-j ≤ s.value 0 := by
  simpa using s.physical_antitone hs (Nat.zero_le j)

theorem step_offset_le (s : State) (hs : s.Sorted) (j : Nat) :
    (s.step j).offset ≤ (s.value 0:Int)-1 := by
  have hh := s.value_sub_index_le hs j
  dsimp [step]
  omega

/-- The elementary depth bounds used to separate the finite right boundary
from every reverse move in a fixed initial part of the forest. -/
def WithinDepth (s : State) (d : Nat) : Prop :=
  (∀ i, s.value i ≤ d+1) ∧ -(d:Int)-1 ≤ s.offset

theorem step_withinDepth (s : State) (d j : Nat) (hs : s.WithinDepth d)
    (hj : s.Legal j) : (s.step j).WithinDepth (d+1) := by
  constructor
  · intro i
    have hi := hs.1 i
    have hi' := hs.1 (i+1)
    dsimp [step]
    split_ifs <;> omega
  · have hleg := hj.1
    have hoff := hs.2
    dsimp [step]
    omega

theorem legal_index_le_depth (s : State) (d j : Nat) (hs : s.WithinDepth d)
    (hj : s.Legal j) : j ≤ 2*d+2 := by
  have hv := hs.1 j
  have hoff := hs.2
  have hleg := hj.1
  omega

end State

def pathCount : Nat → State → Nat
  | 0,_ => 1
  | d+1,s => ∑ j ∈ s.moves, pathCount d (s.step j)

theorem pathCount_congr (d : Nat) (s t : State) (h : s.DataEq t) :
    pathCount d s=pathCount d t := by
  induction d generalizing s t with
  | zero => rfl
  | succ d ih =>
    simp only [pathCount]
    rw [State.moves_congr h]
    apply Finset.sum_congr rfl
    intro j _
    exact ih _ _ (State.step_congr h j)

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorHead.lean =====
section
namespace DenominatorForest

def headStep (a : List Nat) (j : Nat) : List Nat :=
  (List.range (a.length-1)).map (fun i => if i < j then a.getD i 0+1 else a.getD (i+1) 0)

def HeadLegal (a : List Nat) (s : Int) (j : Nat) : Prop :=
  (j:Int)+s ≤ a.getD j 0 ∧ (j=0 ∨ a.getD j 0 ≠ a.getD (j-1) 0+1)

instance (a : List Nat) (s : Int) (j : Nat) : Decidable (HeadLegal a s j) :=
  inferInstanceAs (Decidable
    ((j:Int)+s ≤ a.getD j 0 ∧ (j=0 ∨ a.getD j 0 ≠ a.getD (j-1) 0+1)))

def headChoices (a : List Nat) (s : Int) : Finset Nat :=
  (Finset.range a.length).filter (HeadLegal a s)

def freeChoices (a : List Nat) : Finset Nat :=
  (Finset.range a.length).filter (fun j => j=0 ∨ a.getD j 0 ≠ a.getD (j-1) 0+1)

def shiftHead (a : List Nat) (c : Nat) : List Nat := a.map (·+c)

@[simp] theorem headStep_length (a : List Nat) (j : Nat) :
    (headStep a j).length=a.length-1 := by simp [headStep]

theorem headStep_getD (a : List Nat) (j i : Nat) (hi : i < a.length-1) :
    (headStep a j).getD i 0=if i < j then a.getD i 0+1 else a.getD (i+1) 0 := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [headStep]

@[simp] theorem shiftHead_length (a : List Nat) (c : Nat) :
    (shiftHead a c).length=a.length := by simp [shiftHead]

theorem shiftHead_getD (a : List Nat) (c i : Nat) (hi : i < a.length) :
    (shiftHead a c).getD i 0=a.getD i 0+c := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi),List.getD_eq_getElem _ _ hi]
  simp [shiftHead]

@[simp] theorem mem_headChoices (a : List Nat) (s : Int) (j : Nat) :
    j ∈ headChoices a s ↔ j < a.length ∧ HeadLegal a s j := by
  simp [headChoices]

@[simp] theorem mem_freeChoices (a : List Nat) (j : Nat) :
    j ∈ freeChoices a ↔ j < a.length ∧ (j=0 ∨ a.getD j 0 ≠ a.getD (j-1) 0+1) := by
  simp [freeChoices]

theorem headChoices_free (a : List Nat) : headChoices a (-(a.length:Int))=freeChoices a := by
  ext j
  rw [mem_headChoices,mem_freeChoices]
  dsimp [HeadLegal]
  constructor
  · rintro ⟨hj,_,he⟩
    exact ⟨hj,he⟩
  · rintro ⟨hj,he⟩
    exact ⟨hj,by omega,he⟩

theorem headStep_shift (a : List Nat) (j c : Nat) :
    headStep (shiftHead a c) j=shiftHead (headStep a j) c := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    have hlen : i < a.length-1 := by simpa using hi
    have h0 := shiftHead_getD a c i (by omega)
    have h1 := shiftHead_getD a c (i+1) (by omega)
    have hs := headStep_getD (shiftHead a c) j i (by simpa using hlen)
    have ht := shiftHead_getD (headStep a j) c i (by simpa using hlen)
    rw [h0,h1] at hs
    rw [headStep_getD a j i hlen] at ht
    rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hi']
    rw [hs,ht]
    split_ifs <;> omega

theorem headChoices_shift (a : List Nat) (s : Int) (c : Nat) :
    headChoices (shiftHead a c) (s+c)=headChoices a s := by
  ext j
  by_cases hj : j < a.length
  · simp only [mem_headChoices,shiftHead_length,hj,true_and,HeadLegal]
    rw [shiftHead_getD a c j hj,shiftHead_getD a c (j-1) (by omega)]
    omega
  · simp [hj]

theorem freeChoices_shift (a : List Nat) (c : Nat) :
    freeChoices (shiftHead a c)=freeChoices a := by
  ext j
  by_cases hj : j < a.length
  · simp only [mem_freeChoices,shiftHead_length,hj,true_and]
    rw [shiftHead_getD a c j hj,shiftHead_getD a c (j-1) (by omega)]
    omega
  · simp [hj]

theorem headOffset_shift (a : List Nat) (c j : Nat) (hj : j < a.length) :
    ((shiftHead a c).getD j 0:Int)-j-1=((a.getD j 0:Int)-j-1)+c := by
  rw [shiftHead_getD a c j hj]
  omega

namespace State

/-- Attach a finite head to an infinite tail, with the specified total
length offset. -/
def splice (a : List Nat) (t : State) (s : Int) : State where
  value i := if i < a.length then a.getD i 0 else t.value (i-a.length)
  offset := s
  cutoff := a.length+t.cutoff
  tail_small := by
    intro i hi
    have hlen : ¬i < a.length := by omega
    simp only [hlen,↓reduceIte]
    exact t.tail_small _ (by omega)

def liftHead (a : List Nat) (t : State) : State := splice a t (t.offset-a.length)

theorem splice_value_head (a : List Nat) (t : State) (s : Int) (i : Nat)
    (hi : i < a.length) : (splice a t s).value i=a.getD i 0 := by simp [splice,hi]

theorem splice_value_tail (a : List Nat) (t : State) (s : Int) (i : Nat)
    (hi : a.length ≤ i) : (splice a t s).value i=t.value (i-a.length) := by
  simp [splice,show ¬i < a.length by omega]

theorem splice_head_legal (a : List Nat) (t : State) (s : Int) (j : Nat)
    (hj : j < a.length) : (splice a t s).Legal j ↔ HeadLegal a s j := by
  have hj' : j-1 < a.length := by omega
  simp only [Legal,HeadLegal,splice_value_head _ _ _ _ hj,splice_value_head _ _ _ _ hj']
  rfl

theorem splice_step_head (a : List Nat) (t : State) (s : Int) (j : Nat)
    (hj : j < a.length) :
    ((splice a t s).step j).DataEq
      (splice (headStep a j) t ((a.getD j 0:Int)-j-1)) := by
  constructor
  · intro i
    by_cases hi : i < a.length-1
    · rw [splice_value_head _ _ _ _ (by simpa using hi),headStep_getD a j i hi]
      dsimp [step]
      by_cases hij : i < j
      · simp only [hij,↓reduceIte]
        rw [splice_value_head _ _ _ _ (by omega)]
      · simp only [hij,↓reduceIte]
        rw [splice_value_head _ _ _ _ (by omega)]
    · rw [splice_value_tail _ _ _ _ (by simp; omega)]
      have hij : ¬i < j := by omega
      dsimp [step]
      simp only [hij,↓reduceIte,headStep_length]
      rw [splice_value_tail _ _ _ _ (by omega)]
      congr 1
      omega
  · dsimp [step,splice]
    simp only [hj,↓reduceIte]

end State
end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorSeries.lean =====
section
namespace DenominatorForest

noncomputable def series (s : State) : PowerSeries ℚ :=
  PowerSeries.mk (fun d => (pathCount d s:ℚ))

@[simp] theorem series_coeff (s : State) (d : Nat) :
    PowerSeries.coeff d (series s)=(pathCount d s:ℚ) := PowerSeries.coeff_mk _ _

theorem series_congr {s t : State} (h : s.DataEq t) : series s=series t := by
  ext d
  rw [series_coeff,series_coeff,pathCount_congr d s t h]

theorem series_rec (s : State) :
    series s=1+PowerSeries.X*(∑ j ∈ s.moves, series (s.step j)) := by
  ext d
  cases d with
  | zero => simp [series,pathCount,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ d =>
    simp [pathCount,PowerSeries.coeff_succ_X_mul]

/-- A homogeneous system in which every recursive term is delayed by one
power of `X` has only the zero formal-series solution. -/
theorem guarded_zero {I : Type*} (F : I → PowerSeries ℚ)
    (h : ∀ i, ∃ (S : Finset Nat) (child : Nat → I),
      F i=PowerSeries.X*(∑ j ∈ S, F (child j))) : ∀ i, F i=0 := by
  have hc : ∀ d i, PowerSeries.coeff d (F i)=0 := by
    intro d
    induction d with
    | zero =>
      intro i
      obtain ⟨S,child,hi⟩ := h i
      rw [hi]
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    | succ d ih =>
      intro i
      obtain ⟨S,child,hi⟩ := h i
      rw [hi,PowerSeries.coeff_succ_X_mul]
      simp [ih]
  intro i
  ext d
  simpa using hc d i

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorSplice.lean =====
section
namespace DenominatorForest.State

theorem liftHead_nil (t : State) : (liftHead [] t).DataEq t := by
  constructor
  · intro i
    simp [liftHead,splice]
  · simp [liftHead,splice]

theorem liftHead_step_tail (a : List Nat) (t : State) (j : Nat) :
    ((liftHead a t).step (a.length+j)).DataEq
      (liftHead (shiftHead a 1) (t.step j)) := by
  constructor
  · intro i
    by_cases hi : i < a.length
    · have hlarge : i < a.length+j := by omega
      change (if i < a.length+j then (splice a t _).value i+1
        else (splice a t _).value (i+1))=(splice (shiftHead a 1) (t.step j) _).value i
      rw [splice_value_head (shiftHead a 1) (t.step j) _ i (by simpa using hi),
        shiftHead_getD a 1 i hi]
      simp only [hlarge,↓reduceIte]
      rw [splice_value_head _ _ _ _ hi]
    · have hi' : a.length ≤ i := by omega
      have hip : a.length ≤ i+1 := by omega
      change (if i < a.length+j then (splice a t _).value i+1
        else (splice a t _).value (i+1))=(splice (shiftHead a 1) (t.step j) _).value i
      rw [splice_value_tail (shiftHead a 1) (t.step j) _ i (by simpa using hi'),
        shiftHead_length,splice_value_tail a t _ i hi',splice_value_tail a t _ (i+1) hip]
      dsimp [step]
      have he : i+1-a.length=(i-a.length)+1 := by omega
      rw [he]
      have hh : (i < a.length+j) ↔ i-a.length < j := by omega
      simp only [hh]
  · change ((splice a t _).value (a.length+j):Int)-(a.length+j)-1=
      ((t.step j).offset-(shiftHead a 1).length)
    rw [splice_value_tail _ _ _ _ (by omega),shiftHead_length]
    simp only [Nat.add_sub_cancel_left,step]
    omega

def Separated (a : List Nat) (t : State) : Prop :=
  a=[] ∨ t.value 0+2 ≤ a.getD (a.length-1) 0

theorem liftHead_legal_tail (a : List Nat) (t : State) (hsep : Separated a t) (j : Nat) :
    (liftHead a t).Legal (a.length+j) ↔ t.Legal j := by
  by_cases ha : a=[]
  · subst a
    simpa using legal_congr (liftHead_nil t) j
  have hl : 0 < a.length := List.ne_nil_iff_length_pos.mp ha
  have hlast := hsep.resolve_left ha
  have hcur : (liftHead a t).value (a.length+j)=t.value j := by
    change (splice a t _).value _=_
    rw [splice_value_tail _ _ _ _ (by omega)]
    simp
  by_cases hj : j=0
  · subst j
    have hprev : (liftHead a t).value (a.length+0-1)=a.getD (a.length-1) 0 := by
      apply splice_value_head
      omega
    simp only [Nat.add_zero] at hcur hprev
    dsimp [Legal]
    rw [hcur,hprev]
    dsimp only [liftHead,splice]
    omega
  · have hprev : (liftHead a t).value (a.length+j-1)=t.value (j-1) := by
      change (splice a t _).value _=_
      rw [splice_value_tail _ _ _ _ (by omega)]
      congr 1
      omega
    dsimp [Legal]
    rw [hcur,hprev]
    dsimp only [liftHead,splice]
    omega

theorem liftHead_legal_head (a : List Nat) (t : State) (hs : (liftHead a t).Sorted)
    (hoff : t.offset ≤ (a.getD (a.length-1) 0:Int)) (j : Nat) (hj : j < a.length) :
    (liftHead a t).Legal j ↔ j=0 ∨ a.getD j 0 ≠ a.getD (j-1) 0+1 := by
  have hlast : a.length-1 < a.length := by omega
  have hphys := (liftHead a t).physical_antitone hs (show j ≤ a.length-1 by omega)
  change ((splice a t _).value (a.length-1):Int)-((a.length-1:Nat):Int) ≤
    ((splice a t _).value j:Int)-j at hphys
  rw [splice_value_head _ _ _ _ hlast,splice_value_head _ _ _ _ hj] at hphys
  rw [show (liftHead a t).Legal j ↔ HeadLegal a (t.offset-a.length) j from
    splice_head_legal a t _ j hj]
  dsimp [HeadLegal]
  have hleg : (j:Int)+(t.offset-a.length) ≤ a.getD j 0 := by omega
  simp only [hleg,true_and]

theorem liftHead_moves (a : List Nat) (t : State) (hs : (liftHead a t).Sorted)
    (hsep : Separated a t) (hoff : a ≠ [] → t.offset ≤ (a.getD (a.length-1) 0:Int)) :
    (liftHead a t).moves=freeChoices a ∪ t.moves.image (fun j => a.length+j) := by
  ext i
  rw [mem_moves,Finset.mem_union,Finset.mem_image]
  by_cases hi : i < a.length
  · have ha : a ≠ [] := by intro hh; simp [hh] at hi
    rw [liftHead_legal_head a t hs (hoff ha) i hi]
    constructor
    · intro hh
      exact Or.inl ((mem_freeChoices a i).mpr ⟨hi,hh⟩)
    · intro hh
      rcases hh with hh|⟨j,_,hj⟩
      · exact ((mem_freeChoices a i).mp hh).2
      · omega
  · have he : a.length+(i-a.length)=i := by omega
    have hlegal : (liftHead a t).Legal i ↔ t.Legal (i-a.length) := by
      simpa only [he] using liftHead_legal_tail a t hsep (i-a.length)
    rw [hlegal]
    constructor
    · intro hh
      exact Or.inr ⟨i-a.length,(mem_moves _ _).mpr hh,he⟩
    · intro hh
      rcases hh with hh|⟨j,hj,he'⟩
      · have hh' := ((mem_freeChoices a i).mp hh).1
        omega
      · have heq : j=i-a.length := by omega
        rw [← heq]
        exact (mem_moves _ _).mp hj

theorem liftHead_moves_disjoint (a : List Nat) (t : State) :
    Disjoint (freeChoices a) (t.moves.image (fun j => a.length+j)) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have hi' := ((mem_freeChoices a i).mp hi).1
  obtain ⟨j,_,he⟩ := Finset.mem_image.mp hj
  omega

/-- If the first tail pile lies below the legal threshold, all tail piles
do, because physical pile sizes decrease with the index. -/
theorem splice_moves_blocked (a : List Nat) (t : State) (s : Int) (ht : t.Sorted)
    (hblock : (t.value 0:Int) < a.length+s) :
    (splice a t s).moves=headChoices a s := by
  ext j
  rw [mem_moves,mem_headChoices]
  by_cases hj : j < a.length
  · rw [splice_head_legal a t s j hj]
    simp only [hj,true_and]
  · have hphys := t.value_sub_index_le ht (j-a.length)
    have hnot : ¬(splice a t s).Legal j := by
      intro hh
      have hval := hh.1
      rw [splice_value_tail _ _ _ _ (by omega)] at hval
      change (j:Int)+s ≤ t.value (j-a.length) at hval
      omega
    simp only [hnot,hj,false_and]

theorem headStep_last_ge (a : List Nat) (t : State) (s : Int)
    (hs : (splice a t s).Sorted) (j : Nat) (hj : j < a.length)
    (hnew : 0 < (headStep a j).length) :
    a.getD (a.length-1) 0 ≤ (headStep a j).getD ((headStep a j).length-1) 0 := by
  have hlen : 0 < a.length-1 := by simpa only [headStep_length] using hnew
  have hl : 2 ≤ a.length := by omega
  have he : a.length-1-1=a.length-2 := by omega
  rw [headStep_length,he,headStep_getD a j (a.length-2) (by omega)]
  split_ifs with hij
  · have hh := hs (a.length-2)
    change (splice a t s).value (a.length-2+1) ≤ (splice a t s).value (a.length-2)+1 at hh
    rw [splice_value_head _ _ _ _ (by omega),splice_value_head _ _ _ _ (by omega)] at hh
    have he' : a.length-2+1=a.length-1 := by omega
    simpa only [he'] using hh
  · have he' : a.length-2+1=a.length-1 := by omega
    rw [he']

theorem splice_step_blocks_tail (a : List Nat) (t : State) (s : Int)
    (hs : (splice a t s).Sorted) (hsep : Separated a t)
    (j : Nat) (hj : j < a.length) :
    (t.value 0:Int) < (headStep a j).length+((a.getD j 0:Int)-j-1) := by
  have ha : a ≠ [] := by intro hh; simp [hh] at hj
  have hlast := hsep.resolve_left ha
  have hphys := (splice a t s).physical_antitone hs (show j ≤ a.length-1 by omega)
  dsimp only at hphys
  rw [splice_value_head _ _ _ _ (by omega),splice_value_head _ _ _ _ hj] at hphys
  rw [headStep_length]
  omega

theorem headStep_separated (a : List Nat) (t : State) (s : Int)
    (hs : (splice a t s).Sorted) (hsep : Separated a t)
    (j : Nat) (hj : j < a.length) : Separated (headStep a j) t := by
  by_cases hnew : headStep a j=[]
  · exact Or.inl hnew
  · right
    have ha : a ≠ [] := by intro hh; simp [hh] at hj
    have hlast := hsep.resolve_left ha
    exact hlast.trans (headStep_last_ge a t s hs j hj (List.ne_nil_iff_length_pos.mp hnew))

theorem step_value_zero_le (t : State) (ht : t.Sorted) (j : Nat) :
    (t.step j).value 0 ≤ t.value 0+1 := by
  dsimp [step]
  split_ifs
  · exact le_rfl
  · simpa using ht 0

structure Protected (a : List Nat) (t : State) : Prop where
  tail_sorted : t.Sorted
  full_sorted : (liftHead a t).Sorted
  separated : Separated a t
  high : a ≠ [] → t.offset ≤ (a.getD (a.length-1) 0:Int)

theorem protected_after_tail (a : List Nat) (t : State) (h : Protected a t) (j : Nat) :
    Protected (shiftHead a 1) (t.step j) := by
  refine ⟨t.step_sorted h.tail_sorted j,
    sorted_dataEq (liftHead_step_tail a t j) ((liftHead a t).step_sorted h.full_sorted _),?_,?_⟩
  · by_cases ha : a=[]
    · left
      simp [shiftHead,ha]
    · right
      have hlen : 0 < a.length := List.ne_nil_iff_length_pos.mp ha
      have hgap := h.separated.resolve_left ha
      have hzero := t.step_value_zero_le h.tail_sorted j
      rw [shiftHead_length,shiftHead_getD _ _ _ (by omega)]
      omega
  · intro hnew
    have ha : a ≠ [] := by intro he; simp [shiftHead,he] at hnew
    have hlen : 0 < a.length := List.ne_nil_iff_length_pos.mp ha
    have hgap := h.separated.resolve_left ha
    have hoff := t.step_offset_le h.tail_sorted j
    rw [shiftHead_length,shiftHead_getD _ _ _ (by omega)]
    omega

end DenominatorForest.State
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixPolynomials.lean =====
section
/-! Finite prefix recursions for the reverse-solitaire forest. Fuel is the
head length, and every child has length exactly one less. The public equations
therefore have no fuel or termination hypothesis. -/
namespace DenominatorForest
open Polynomial

def headOffset (a : List ℕ) (j : ℕ) : ℤ := (a.getD j 0 : ℤ)-j-1

noncomputable def deadAt : ℕ → List ℕ → ℤ → ℚ[X]
  | 0, _, _ => 1
  | n+1, a, s => 1+X*∑ j ∈ headChoices a s, deadAt n (headStep a j) (headOffset a j)

noncomputable def deadPoly (a : List ℕ) (s : ℤ) : ℚ[X] := deadAt a.length a s

theorem deadPoly_eq (a : List ℕ) (s : ℤ) :
    deadPoly a s=1+X*∑ j ∈ headChoices a s, deadPoly (headStep a j) (headOffset a j) := by
  cases a with
  | nil => simp [deadPoly,deadAt,headChoices]
  | cons b a =>
    unfold deadPoly
    simp only [List.length_cons,deadAt,headStep_length,Nat.add_sub_cancel]

@[simp] theorem deadPoly_nil (s : ℤ) : deadPoly [] s=1 := rfl

noncomputable def freePoly (a : List ℕ) : ℚ[X] := deadPoly a (-(a.length : ℤ))

theorem freePoly_eq (a : List ℕ) :
    freePoly a=1+X*∑ j ∈ freeChoices a, deadPoly (headStep a j) (headOffset a j) := by
  rw [freePoly,deadPoly_eq,headChoices_free]

@[simp] theorem freePoly_nil : freePoly []=1 := rfl

noncomputable abbrev prefixFirst := deadPoly

theorem prefixFirst_eq (a : List ℕ) (s : ℤ) :
    prefixFirst a s=1+X*∑ j ∈ headChoices a s, prefixFirst (headStep a j) (headOffset a j) :=
  deadPoly_eq a s

noncomputable def tailTerm (a : List ℕ) (s : ℤ) : ℚ[X] :=
  if (a.length : ℤ)+s ≤ 0 then X*freePoly a else 0

noncomputable def prefixAt : ℕ → List ℕ → ℤ → ℚ[X]
  | 0, a, s => tailTerm a s
  | n+1, a, s => tailTerm a s+X*∑ j ∈ headChoices a s,
      prefixAt n (headStep a j) (headOffset a j)

noncomputable def prefixSecond (a : List ℕ) (s : ℤ) : ℚ[X] := prefixAt a.length a s

theorem prefixSecond_eq (a : List ℕ) (s : ℤ) :
    prefixSecond a s=(if (a.length : ℤ)+s ≤ 0 then X*freePoly a else 0)+
      X*∑ j ∈ headChoices a s, prefixSecond (headStep a j) (headOffset a j) := by
  cases a with
  | nil => simp [prefixSecond,prefixAt,headChoices,tailTerm]
  | cons b a =>
    unfold prefixSecond
    simp only [List.length_cons,prefixAt,headStep_length,Nat.add_sub_cancel,tailTerm]

@[simp] theorem prefixSecond_nil (s : ℤ) :
    prefixSecond [] s=if s ≤ 0 then X else 0 := by
  simp [prefixSecond,prefixAt,tailTerm]

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorDecomposition.lean =====
section
namespace DenominatorForest

open Polynomial

theorem deadPoly_shift (a : List Nat) (s : Int) (c : Nat) :
    deadPoly (shiftHead a c) (s+c)=deadPoly a s := by
  have aux : ∀ N (a : List Nat), a.length=N → ∀ s c,
      deadPoly (shiftHead a c) (s+c)=deadPoly a s := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a ha s c
      rw [deadPoly_eq (shiftHead a c) (s+c),deadPoly_eq a s,headChoices_shift]
      apply congrArg (fun P : ℚ[X] => 1+X*P)
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := ((mem_headChoices a s j).mp hj).1
      have hoff : headOffset (shiftHead a c) j=headOffset a j+c := headOffset_shift a c j hj'
      rw [headStep_shift,hoff]
      exact ih (headStep a j).length (by rw [headStep_length]; omega)
        (headStep a j) rfl (headOffset a j) c
  exact aux a.length a rfl s c

theorem freePoly_shift (a : List Nat) (c : Nat) : freePoly (shiftHead a c)=freePoly a := by
  rw [freePoly_eq (shiftHead a c),freePoly_eq a,freeChoices_shift]
  apply congrArg (fun P : ℚ[X] => 1+X*P)
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := ((mem_freeChoices a j).mp hj).1
  have hoff : headOffset (shiftHead a c) j=headOffset a j+c := headOffset_shift a c j hj'
  rw [headStep_shift,hoff,deadPoly_shift]

@[simp] theorem polynomial_sum_coe {I : Type*} (S : Finset I) (f : I → ℚ[X]) :
    ((∑ i ∈ S, f i : ℚ[X]) : PowerSeries ℚ)=∑ i ∈ S, (f i : PowerSeries ℚ) :=
  map_sum (Polynomial.coeToPowerSeries.ringHom (R := ℚ)) f S

theorem deadPoly_coe_eq (a : List Nat) (s : Int) :
    (deadPoly a s : PowerSeries ℚ)=1+PowerSeries.X*
      ∑ j ∈ headChoices a s, (deadPoly (headStep a j) (headOffset a j):PowerSeries ℚ) := by
  rw [deadPoly_eq]
  simp

theorem freePoly_coe_eq (a : List Nat) :
    (freePoly a : PowerSeries ℚ)=1+PowerSeries.X*
      ∑ j ∈ freeChoices a, (deadPoly (headStep a j) (headOffset a j):PowerSeries ℚ) := by
  rw [freePoly_eq]
  simp

/-- Once the tail lies below the reverse-move threshold, the whole subtree
is the finite terminal-head polynomial. -/
theorem blocked_series (a : List Nat) (t : State) (s : Int)
    (ht : t.Sorted) (hs : (State.splice a t s).Sorted) (hsep : State.Separated a t)
    (hblock : (t.value 0:Int) < a.length+s) :
    series (State.splice a t s)=(deadPoly a s:PowerSeries ℚ) := by
  have aux : ∀ N (a : List Nat), a.length=N → ∀ t s,
      t.Sorted → (State.splice a t s).Sorted → State.Separated a t →
      (t.value 0:Int) < a.length+s →
      series (State.splice a t s)=(deadPoly a s:PowerSeries ℚ) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a ha t s ht hs hsep hb
      rw [series_rec,State.splice_moves_blocked a t s ht hb,deadPoly_coe_eq]
      apply congrArg (fun P : PowerSeries ℚ => 1+PowerSeries.X*P)
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := ((mem_headChoices a s j).mp hj).1
      have he := State.splice_step_head a t s j hj'
      rw [series_congr he]
      exact ih (headStep a j).length (by rw [headStep_length]; omega)
        (headStep a j) rfl t (headOffset a j) ht
        (State.sorted_dataEq he ((State.splice a t s).step_sorted hs j))
        (State.headStep_separated a t s hs hsep j hj')
        (State.splice_step_blocks_tail a t s hs hsep j hj')
  exact aux a.length a rfl t s ht hs hsep hblock

/-- A protected prefix supplies a fixed finite contribution at every tail
vertex. All infinite continuation comes from moves made in the tail. -/
theorem protected_series_rec (a : List Nat) (t : State) (h : State.Protected a t) :
    series (State.liftHead a t)=(freePoly a:PowerSeries ℚ)+PowerSeries.X*
      ∑ j ∈ t.moves, series (State.liftHead (shiftHead a 1) (t.step j)) := by
  rw [series_rec,State.liftHead_moves a t h.full_sorted h.separated h.high,
    Finset.sum_union (State.liftHead_moves_disjoint a t)]
  rw [Finset.sum_image (fun j _ k _ he => Nat.add_left_cancel he)]
  have hhead : (∑ j ∈ freeChoices a, series ((State.liftHead a t).step j))=
      ∑ j ∈ freeChoices a, (deadPoly (headStep a j) (headOffset a j):PowerSeries ℚ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := ((mem_freeChoices a j).mp hj).1
    have he := State.splice_step_head a t (t.offset-a.length) j hj'
    change series ((State.splice a t (t.offset-a.length)).step j)=_
    rw [series_congr he]
    exact blocked_series (headStep a j) t (headOffset a j) h.tail_sorted
      (State.sorted_dataEq he ((State.liftHead a t).step_sorted h.full_sorted j))
      (State.headStep_separated a t _ h.full_sorted h.separated j hj')
      (State.splice_step_blocks_tail a t _ h.full_sorted h.separated j hj')
  have htail : (∑ j ∈ t.moves, series ((State.liftHead a t).step (a.length+j)))=
      ∑ j ∈ t.moves, series (State.liftHead (shiftHead a 1) (t.step j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact series_congr (State.liftHead_step_tail a t j)
  rw [hhead,htail,freePoly_coe_eq]
  ring

/-- The exact product decomposition. It applies to the actual infinite
reverse-state path series, without a rationality assumption. -/
theorem protected_series (a : List Nat) (t : State) (h : State.Protected a t) :
    series (State.liftHead a t)=(freePoly a:PowerSeries ℚ)*series t := by
  let I := {q : List Nat × State // State.Protected q.1 q.2}
  let F : I → PowerSeries ℚ := fun q =>
    series (State.liftHead q.val.1 q.val.2)-(freePoly q.val.1:PowerSeries ℚ)*series q.val.2
  have hF : ∀ q : I, ∃ (S : Finset Nat) (child : Nat → I),
      F q=PowerSeries.X*(∑ j ∈ S, F (child j)) := by
    intro q
    let child : Nat → I := fun j => ⟨(shiftHead q.val.1 1,q.val.2.step j),
      State.protected_after_tail q.val.1 q.val.2 q.property j⟩
    refine ⟨q.val.2.moves,child,?_⟩
    dsimp [F,child]
    rw [protected_series_rec q.val.1 q.val.2 q.property,series_rec q.val.2]
    simp only [freePoly_shift]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    ring
  have hz := guarded_zero F hF (⟨(a,t),h⟩:I)
  exact sub_eq_zero.mp hz

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorSpecialTail.lean =====
section
namespace DenominatorForest

namespace State

/-- The binary tail starts with the two zeroes at the distinguished cut. -/
structure ZeroTail (t : State) : Prop where
  small : ∀ i, t.value i ≤ 1
  zero : t.value 0=0
  one : t.value 1=0
  offset : t.offset=0

theorem ZeroTail.sorted {t : State} (h : ZeroTail t) : t.Sorted := by
  intro i
  have hi := h.small (i+1)
  omega

theorem splice_legal_special (a : List Nat) (t : State) (s : Int)
    (ht : ZeroTail t) (hlo : 0 ≤ (a.length:Int)+s) (i : Nat) (hi : a.length ≤ i) :
    (splice a t s).Legal i ↔ i=a.length ∧ (a.length:Int)+s ≤ 0 := by
  constructor
  · intro h
    have hv := h.1
    rw [splice_value_tail a t s i hi] at hv
    change (i:Int)+s ≤ t.value (i-a.length) at hv
    have hsmall := ht.small (i-a.length)
    have hle : i ≤ a.length+1 := by omega
    have he : i=a.length := by
      by_contra hn
      have hk : i-a.length=1 := by omega
      rw [hk,ht.one] at hv
      omega
    refine ⟨he,?_⟩
    rw [he,Nat.sub_self,ht.zero] at hv
    exact hv
  · rintro ⟨rfl,h⟩
    constructor
    · change (a.length:Int)+s ≤ (splice a t s).value a.length
      rw [splice_value_tail a t s a.length le_rfl,Nat.sub_self,ht.zero]
      exact h
    · by_cases ha : a.length=0
      · exact Or.inl ha
      · right
        rw [splice_value_tail a t s a.length le_rfl,Nat.sub_self,ht.zero,
          splice_value_head a t s (a.length-1) (by omega)]
        omega

theorem splice_moves_special (a : List Nat) (t : State) (s : Int)
    (ht : ZeroTail t) (hlo : 0 ≤ (a.length:Int)+s) :
    (splice a t s).moves=headChoices a s ∪
      (if (a.length:Int)+s ≤ 0 then {a.length} else ∅) := by
  ext i
  rw [mem_moves,Finset.mem_union,mem_headChoices]
  by_cases hi : i < a.length
  · rw [splice_head_legal a t s i hi]
    have hn : i ≠ a.length := by omega
    simp only [hi,true_and]
    split_ifs <;> simp [hn]
  · rw [splice_legal_special a t s ht hlo i (by omega)]
    simp only [hi,false_and,false_or]
    split_ifs with hc <;> simp [hc]

theorem splice_moves_special_disjoint (a : List Nat) (s : Int) :
    Disjoint (headChoices a s) (if (a.length:Int)+s ≤ 0 then {a.length} else ∅) := by
  split_ifs
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have hh := ((mem_headChoices a s i).mp hi).1
    have he := Finset.mem_singleton.mp hj
    omega
  · exact Finset.disjoint_empty_right _

theorem step_dataEq_of_values {s t : State} (h : ∀ i, s.value i=t.value i) (j : Nat) :
    (s.step j).DataEq (t.step j) := by
  constructor
  · intro i
    simp only [step,h i,h (i+1)]
  · simp only [step,h j]

theorem splice_step_special (a : List Nat) (t : State) (s : Int) :
    ((splice a t s).step a.length).DataEq
      (liftHead (shiftHead a 1) (t.step 0)) := by
  have he : ((splice a t s).step a.length).DataEq ((liftHead a t).step a.length) :=
    step_dataEq_of_values (fun _ => rfl) a.length
  exact dataEq_trans he (by simpa only [Nat.add_zero] using liftHead_step_tail a t 0)

theorem protected_after_special (a : List Nat) (t : State) (s : Int)
    (ht : ZeroTail t) (hs : (splice a t s).Sorted)
    (hlast : a ≠ [] → 1 ≤ a.getD (a.length-1) 0) :
    Protected (shiftHead a 1) (t.step 0) := by
  refine ⟨t.step_sorted ht.sorted 0,
    sorted_dataEq (splice_step_special a t s) ((splice a t s).step_sorted hs _),?_,?_⟩
  · by_cases ha : a=[]
    · left
      simp [shiftHead,ha]
    · right
      have hlen := List.ne_nil_iff_length_pos.mp ha
      have hh := hlast ha
      rw [shiftHead_length,shiftHead_getD _ _ _ (by omega)]
      change t.value 1+2 ≤ a.getD (a.length-1) 0+1
      rw [ht.one]
      omega
  · intro _
    change (t.value 0:Int)-0-1 ≤ _
    rw [ht.zero]
    omega

theorem special_head_lower (a : List Nat) (t : State) (s : Int)
    (hs : (splice a t s).Sorted) (hlast : a ≠ [] → 1 ≤ a.getD (a.length-1) 0)
    (j : Nat) (hj : j < a.length) :
    0 ≤ ((headStep a j).length:Int)+headOffset a j := by
  have ha : a ≠ [] := by intro he; simp [he] at hj
  have hh := hlast ha
  have hp := (splice a t s).physical_antitone hs (show j ≤ a.length-1 by omega)
  dsimp only at hp
  rw [splice_value_head a t s (a.length-1) (by omega),splice_value_head a t s j hj] at hp
  rw [headStep_length]
  dsimp [headOffset]
  omega

theorem special_head_last (a : List Nat) (t : State) (s : Int)
    (hs : (splice a t s).Sorted) (hlast : a ≠ [] → 1 ≤ a.getD (a.length-1) 0)
    (j : Nat) (hj : j < a.length) :
    headStep a j ≠ [] → 1 ≤ (headStep a j).getD ((headStep a j).length-1) 0 := by
  intro hnew
  have ha : a ≠ [] := by intro he; simp [he] at hj
  exact (hlast ha).trans (headStep_last_ge a t s hs j hj
    (List.ne_nil_iff_length_pos.mp hnew))

end State

theorem prefixSecond_coe_eq (a : List Nat) (s : Int) :
    (prefixSecond a s : PowerSeries ℚ)=
      (if (a.length:Int)+s ≤ 0 then PowerSeries.X*(freePoly a:PowerSeries ℚ) else 0)+
      PowerSeries.X*∑ j ∈ headChoices a s,
        (prefixSecond (headStep a j) (headOffset a j):PowerSeries ℚ) := by
  rw [prefixSecond_eq]
  split_ifs <;> simp

/-- The exact affine decomposition over the distinguished binary tail. -/
theorem special_prefix_series (a : List Nat) (t : State) (s : Int)
    (ht : State.ZeroTail t) (hs : (State.splice a t s).Sorted)
    (hlast : a ≠ [] → 1 ≤ a.getD (a.length-1) 0)
    (hlo : 0 ≤ (a.length:Int)+s) :
    series (State.splice a t s)=(deadPoly a s:PowerSeries ℚ)+
      (prefixSecond a s:PowerSeries ℚ)*series (t.step 0) := by
  have aux : ∀ N (a : List Nat), a.length=N → ∀ t s,
      State.ZeroTail t → (State.splice a t s).Sorted →
      (a ≠ [] → 1 ≤ a.getD (a.length-1) 0) → 0 ≤ (a.length:Int)+s →
      series (State.splice a t s)=(deadPoly a s:PowerSeries ℚ)+
        (prefixSecond a s:PowerSeries ℚ)*series (t.step 0) := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a ha t s ht hs hlast hlo
      rw [series_rec,State.splice_moves_special a t s ht hlo,
        Finset.sum_union (State.splice_moves_special_disjoint a s)]
      have hhead : (∑ j ∈ headChoices a s, series ((State.splice a t s).step j))=
          (∑ j ∈ headChoices a s, (deadPoly (headStep a j) (headOffset a j):PowerSeries ℚ))+
          (∑ j ∈ headChoices a s, (prefixSecond (headStep a j) (headOffset a j):PowerSeries ℚ))*
            series (t.step 0) := by
        rw [Finset.sum_mul,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hj' := ((mem_headChoices a s j).mp hj).1
        have he := State.splice_step_head a t s j hj'
        rw [series_congr he]
        exact ih (headStep a j).length (by rw [headStep_length]; omega) (headStep a j) rfl
          t (headOffset a j) ht
          (State.sorted_dataEq he ((State.splice a t s).step_sorted hs j))
          (State.special_head_last a t s hs hlast j hj')
          (State.special_head_lower a t s hs hlast j hj')
      have htail : (∑ j ∈ (if (a.length:Int)+s ≤ 0 then {a.length} else ∅),
          series ((State.splice a t s).step j))=
          if (a.length:Int)+s ≤ 0 then (freePoly a:PowerSeries ℚ)*series (t.step 0) else 0 := by
        split_ifs
        · simp only [Finset.sum_singleton]
          rw [series_congr (State.splice_step_special a t s),
            protected_series _ _ (State.protected_after_special a t s ht hs hlast),freePoly_shift]
        · simp
      rw [hhead,htail,deadPoly_coe_eq,prefixSecond_coe_eq]
      split_ifs <;> ring
  exact aux a.length a rfl t s ht hs hlast hlo

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixTotals.lean =====
section
namespace DenominatorForest
open Polynomial

def phaseHead (word : List ℕ) (q : ℕ) : List ℕ :=
  if q=0 then [] else word.drop q

def phaseOffset (word : List ℕ) (q : ℕ) : ℤ :=
  (word.getD (if q=0 then word.length-1 else q-1) 0 : ℤ)-1

noncomputable def sumFirst (word : List ℕ) : ℚ[X] :=
  ∑ q ∈ Finset.range word.length, deadPoly (phaseHead word q) (phaseOffset word q)

noncomputable def sumSecond (word : List ℕ) : ℚ[X] :=
  ∑ q ∈ Finset.range word.length, prefixSecond (phaseHead word q) (phaseOffset word q)

def primaryWord : List ℕ := [0,0,0,1,0,0,1,0,1,1]
def dualWord : List ℕ := [0,0,1,0,1,1,0,1,1,1]

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorPeriodic.lean =====
section
namespace DenominatorForest

open Polynomial

def wordRoot (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1) (q : Nat) : State where
  value i := word.getD ((q+i)%word.length) 0
  offset := phaseOffset word q
  cutoff := 0
  tail_small i _ := hsmall ((q+i)%word.length)

theorem wordRoot_sorted (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1) (q : Nat) :
    (wordRoot word hsmall q).Sorted := by
  intro i
  have hh := hsmall ((q+(i+1))%word.length)
  dsimp [wordRoot]
  omega

theorem wordRoot_depth_zero (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1) (q : Nat) :
    (wordRoot word hsmall q).WithinDepth 0 := by
  constructor
  · intro i
    exact hsmall _
  · dsimp [wordRoot,phaseOffset]
    omega

theorem list_getD_drop (word : List Nat) (q i : Nat) :
    (word.drop q).getD i 0=word.getD (q+i) 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_drop]

theorem wordRoot_splice (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (q : Nat) (hq : q < word.length) :
    (wordRoot word hsmall q).DataEq
      (State.splice (phaseHead word q) (wordRoot word hsmall 0) (phaseOffset word q)) := by
  constructor
  · intro i
    by_cases hq0 : q=0
    · subst q
      simp [wordRoot,phaseHead,State.splice]
    · have hlen : (phaseHead word q).length=word.length-q := by
        simp [phaseHead,hq0]
      by_cases hi : i < word.length-q
      · rw [State.splice_value_head _ _ _ _ (by omega)]
        simp only [phaseHead,hq0,↓reduceIte,list_getD_drop]
        change word.getD ((q+i)%word.length) 0=word.getD (q+i) 0
        rw [Nat.mod_eq_of_lt (by omega)]
      · rw [State.splice_value_tail _ _ _ _ (by omega),hlen]
        change word.getD ((q+i)%word.length) 0=
          word.getD ((0+(i-(word.length-q)))%word.length) 0
        have he : q+i=word.length+(i-(word.length-q)) := by omega
        simp [he]
  · rfl

theorem phaseHead_last (word : List Nat) (q : Nat) (hq : q < word.length)
    (hlast : word.getD (word.length-1) 0=1) :
    phaseHead word q ≠ [] → 1 ≤ (phaseHead word q).getD ((phaseHead word q).length-1) 0 := by
  intro hne
  have hq0 : q ≠ 0 := by intro he; simp [phaseHead,he] at hne
  simp only [phaseHead,hq0,↓reduceIte,List.length_drop,list_getD_drop]
  have he : q+(word.length-q-1)=word.length-1 := by omega
  rw [he,hlast]

theorem phaseHead_lower (word : List Nat) (q : Nat) (hq : q < word.length)
    (hlast : word.getD (word.length-1) 0=1) :
    0 ≤ ((phaseHead word q).length:Int)+phaseOffset word q := by
  by_cases hq0 : q=0
  · subst q
    change 0 ≤ (0:Int)+((word.getD (word.length-1) 0:Int)-1)
    rw [hlast]
    omega
  · simp only [phaseHead,phaseOffset,hq0,↓reduceIte,List.length_drop]
    omega

theorem wordRoot_zeroTail (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hlen : 2 ≤ word.length) (hzero : word.getD 0 0=0) (hone : word.getD 1 0=0)
    (hlast : word.getD (word.length-1) 0=1) :
    State.ZeroTail (wordRoot word hsmall 0) := by
  refine ⟨fun i => hsmall _,?_,?_,?_⟩
  · simpa [wordRoot] using hzero
  · simpa [wordRoot,Nat.mod_eq_of_lt (show 1 < word.length by omega)] using hone
  · change (word.getD (word.length-1) 0:Int)-1=0
    rw [hlast]
    rfl

theorem wordRoot_step_zero (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1) :
    ((wordRoot word hsmall 0).step 0).DataEq (wordRoot word hsmall 1) := by
  constructor
  · intro i
    simp [State.step,wordRoot,Nat.add_comm]
  · simp [State.step,wordRoot,phaseOffset]

theorem wordRoot_series (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hlen : 2 ≤ word.length) (hzero : word.getD 0 0=0) (hone : word.getD 1 0=0)
    (hlast : word.getD (word.length-1) 0=1) (q : Nat) (hq : q < word.length) :
    series (wordRoot word hsmall q)=
      (deadPoly (phaseHead word q) (phaseOffset word q):PowerSeries ℚ)+
      (prefixSecond (phaseHead word q) (phaseOffset word q):PowerSeries ℚ)*
        series (wordRoot word hsmall 1) := by
  have he := wordRoot_splice word hsmall q hq
  rw [series_congr he,special_prefix_series]
  · rw [series_congr (wordRoot_step_zero word hsmall)]
  · exact wordRoot_zeroTail word hsmall hlen hzero hone hlast
  · exact State.sorted_dataEq he (wordRoot_sorted word hsmall q)
  · exact phaseHead_last word q hq hlast
  · exact phaseHead_lower word q hq hlast

noncomputable def wordSeries (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1) :
    PowerSeries ℚ := (1-PowerSeries.X)*∑ q ∈ Finset.range word.length,
      series (wordRoot word hsmall q)

/-- The complete rational identity before concrete polynomial simplification. -/
theorem wordSeries_identity (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hlen : 2 ≤ word.length) (hzero : word.getD 0 0=0) (hone : word.getD 1 0=0)
    (hlast : word.getD (word.length-1) 0=1) :
    (((1 : ℚ[X])-prefixSecond (phaseHead word 1) (phaseOffset word 1)):PowerSeries ℚ)*
      wordSeries word hsmall=
      (((1-Polynomial.X)*(sumFirst word*((1:ℚ[X])-prefixSecond (phaseHead word 1) (phaseOffset word 1))+
        sumSecond word*deadPoly (phaseHead word 1) (phaseOffset word 1)):ℚ[X]):PowerSeries ℚ) := by
  have hroot := wordRoot_series word hsmall hlen hzero hone hlast 1 (by omega)
  have hsum : (∑ q ∈ Finset.range word.length, series (wordRoot word hsmall q))=
      (sumFirst word:PowerSeries ℚ)+(sumSecond word:PowerSeries ℚ)*series (wordRoot word hsmall 1) := by
    unfold sumFirst sumSecond
    rw [polynomial_sum_coe,polynomial_sum_coe,Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro q hq
    exact wordRoot_series word hsmall hlen hzero hone hlast q (Finset.mem_range.mp hq)
  have hroot' : (1-(prefixSecond (phaseHead word 1) (phaseOffset word 1):PowerSeries ℚ))*
      series (wordRoot word hsmall 1)=(deadPoly (phaseHead word 1) (phaseOffset word 1):PowerSeries ℚ) := by
    rw [sub_mul,one_mul]
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hroot)
  unfold wordSeries
  rw [hsum]
  simp only [Polynomial.coe_sub,Polynomial.coe_one,Polynomial.coe_mul,Polynomial.coe_add,
    Polynomial.coe_X]
  calc
    _ = (1-PowerSeries.X)*((sumFirst word:PowerSeries ℚ)*
        (1-(prefixSecond (phaseHead word 1) (phaseOffset word 1):PowerSeries ℚ))+
        (sumSecond word:PowerSeries ℚ)*((1-(prefixSecond (phaseHead word 1) (phaseOffset word 1):PowerSeries ℚ))*
          series (wordRoot word hsmall 1))) := by ring
    _ = _ := by rw [hroot']

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorFiniteLists.lean =====
section
namespace DenominatorFinite

def Descending (l : List Nat) : Prop :=
  ∀ i j, i ≤ j → j < l.length → l.getD j 0 ≤ l.getD i 0

def Positive (l : List Nat) : Prop := ∀ a ∈ l, 0 < a

def Legal (l : List Nat) (j : Nat) : Prop :=
  j < l.length ∧ l.length ≤ l.getD j 0+1 ∧
    (j=0 ∨ l.getD j 0 ≠ l.getD (j-1) 0)

instance (l : List Nat) (j : Nat) : Decidable (Legal l j) :=
  inferInstanceAs (Decidable (j < l.length ∧ l.length ≤ l.getD j 0+1 ∧
    (j=0 ∨ l.getD j 0 ≠ l.getD (j-1) 0)))

def choices (l : List Nat) : Finset Nat := (Finset.range l.length).filter (Legal l)

@[simp] theorem mem_choices (l : List Nat) (j : Nat) : j ∈ choices l ↔ Legal l j := by
  simp only [choices,Finset.mem_filter,Finset.mem_range]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

theorem getD_mem (l : List Nat) (j : Nat) (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem l 0 hj]
  exact List.getElem_mem _

theorem coe_eraseIdx (l : List Nat) (j : Nat) (hj : j < l.length) :
    ((l.eraseIdx j):Multiset Nat)=(l:Multiset Nat).erase (l.getD j 0) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hj' : j < l.length := by simpa using hj
      simp only [List.eraseIdx_cons_succ,List.getD_cons_succ]
      change a ::ₘ (l.eraseIdx j:Multiset Nat)=(a ::ₘ (l:Multiset Nat)).erase (l.getD j 0)
      rw [ih j hj',Multiset.erase_cons_tail_of_mem (show l.getD j 0 ∈ (l:Multiset Nat) from getD_mem l j hj')]

def reverseList (l : List Nat) (j : Nat) : List Nat :=
  (l.eraseIdx j).map Nat.succ ++ List.replicate (l.getD j 0+1-l.length) 1

theorem reverse_coe (l : List Nat) (j : Nat) (hj : j < l.length) :
    (reverseList l j:Multiset Nat)=DenominatorDynamics.reverseMove (l:Multiset Nat) (l.getD j 0) := by
  change (l.eraseIdx j:Multiset Nat).map Nat.succ+
      Multiset.replicate (l.getD j 0+1-l.length) 1=
    ((l:Multiset Nat).erase (l.getD j 0)).map Nat.succ+
      Multiset.replicate (l.getD j 0+1-l.length) 1
  rw [coe_eraseIdx l j hj]

theorem reverse_length (l : List Nat) (j : Nat) (hj : Legal l j) :
    (reverseList l j).length=l.getD j 0 := by
  simp only [reverseList,List.length_append,List.length_map,List.length_replicate,
    List.length_eraseIdx_of_lt hj.1]
  have hl := hj.2.1
  have hpos : 0 < l.length := (Nat.zero_le j).trans_lt hj.1
  omega

theorem reverse_positive (l : List Nat) (j : Nat) : Positive (reverseList l j) := by
  intro a ha
  rcases List.mem_append.mp ha with ha|ha
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
    omega
  · have he := List.eq_of_mem_replicate ha
    omega

theorem getD_map_succ (l : List Nat) (i : Nat) (hi : i < l.length) :
    (l.map Nat.succ).getD i 0=l.getD i 0+1 := by
  rw [List.getD_eq_getElem (l.map Nat.succ) 0 (by simpa using hi),List.getElem_map,
    List.getD_eq_getElem l 0 hi]

theorem getD_eraseIdx (l : List Nat) (j i : Nat) (hj : j < l.length) (hi : i < l.length-1) :
    (l.eraseIdx j).getD i 0=if i < j then l.getD i 0 else l.getD (i+1) 0 := by
  have hi' : i < (l.eraseIdx j).length := by simpa only [List.length_eraseIdx_of_lt hj] using hi
  rw [List.getD_eq_getElem (l.eraseIdx j) 0 hi',List.getElem_eraseIdx]
  split_ifs with hij
  · rw [List.getD_eq_getElem l 0 (by omega)]
  · rw [List.getD_eq_getElem l 0 (by omega)]

theorem reverse_getD_head (l : List Nat) (j i : Nat) (hj : j < l.length) (hi : i < l.length-1) :
    (reverseList l j).getD i 0=(if i < j then l.getD i 0 else l.getD (i+1) 0)+1 := by
  have hi' : i < (l.eraseIdx j).length := by simpa only [List.length_eraseIdx_of_lt hj] using hi
  rw [reverseList,List.getD_append _ _ _ _ (by simpa using hi'),getD_map_succ _ _ hi',
    getD_eraseIdx l j i hj hi]

theorem reverse_getD_tail (l : List Nat) (j i : Nat) (hj : j < l.length)
    (hi : l.length-1 ≤ i) (hib : i < (reverseList l j).length) :
    (reverseList l j).getD i 0=1 := by
  have hl : ((l.eraseIdx j).map Nat.succ).length=l.length-1 := by
    simp [List.length_eraseIdx_of_lt hj]
  rw [reverseList,List.getD_append_right _ _ _ _ (by omega),hl]
  apply List.getD_replicate
  simp only [reverseList,List.length_append,hl,List.length_replicate] at hib
  omega

theorem reverse_descending (l : List Nat) (hd : Descending l) (j : Nat) (hj : Legal l j) :
    Descending (reverseList l j) := by
  intro i k hik hk
  by_cases hkhead : k < l.length-1
  · have hihead : i < l.length-1 := by omega
    rw [reverse_getD_head l j k hj.1 hkhead,reverse_getD_head l j i hj.1 hihead]
    split_ifs with hkj hij
    · have hh := hd i k hik (by omega)
      omega
    · omega
    · have hh := hd i (k+1) (by omega) (by omega)
      omega
    · have hh := hd (i+1) (k+1) (by omega) (by omega)
      omega
  · rw [reverse_getD_tail l j k hj.1 (by omega) hk]
    by_cases hihead : i < l.length-1
    · rw [reverse_getD_head l j i hj.1 hihead]
      omega
    · rw [reverse_getD_tail l j i hj.1 (by omega) (by omega)]

theorem choices_injective (l : List Nat) (hd : Descending l) :
    Set.InjOn (fun j => l.getD j 0) (choices l) := by
  intro i hi j hj he
  have hi' := (mem_choices l i).mp hi
  have hj' := (mem_choices l j).mp hj
  have hil := hi'.1
  have hjl := hj'.1
  change l.getD i 0=l.getD j 0 at he
  rcases lt_trichotomy i j with hij|hij|hij
  · have hj0 : j ≠ 0 := by omega
    have hneq := hj'.2.2.resolve_left hj0
    have h1 := hd i (j-1) (by omega) (by omega)
    have h2 := hd (j-1) j (by omega) hj'.1
    omega
  · exact hij
  · have hi0 : i ≠ 0 := by omega
    have hneq := hi'.2.2.resolve_left hi0
    have h1 := hd j (i-1) (by omega) (by omega)
    have h2 := hd (i-1) i (by omega) hi'.1
    omega

theorem legal_size_of_choice (l : List Nat) (j : Nat) (hj : Legal l j) :
    DenominatorDynamics.LegalSize (l:Multiset Nat) (l.getD j 0) := by
  exact ⟨getD_mem l j hj.1,hj.2.1⟩

theorem choice_of_legal_size (l : List Nat) (v : Nat)
    (hv : DenominatorDynamics.LegalSize (l:Multiset Nat) v) :
    ∃ j, Legal l j ∧ l.getD j 0=v := by
  obtain ⟨j,hj,hv'⟩ := List.getElem_of_mem hv.1
  have hex : ∃ j, j < l.length ∧ l.getD j 0=v :=
    ⟨j,hj,(List.getD_eq_getElem l 0 hj).trans hv'⟩
  let i := Nat.find hex
  have hi : i < l.length ∧ l.getD i 0=v := Nat.find_spec hex
  refine ⟨i,⟨hi.1,?_,?_⟩,hi.2⟩
  · have hh := hv.2
    change l.length ≤ v+1 at hh
    simpa only [hi.2] using hh
  · by_cases hi0 : i=0
    · exact Or.inl hi0
    · right
      intro he
      have hprev : i-1 < l.length ∧ l.getD (i-1) 0=v := ⟨by omega,he.symm.trans hi.2⟩
      have hh := Nat.find_min' hex hprev
      change i ≤ i-1 at hh
      omega

def legalSizes (p : Multiset Nat) : Finset Nat :=
  p.toFinset.filter (fun v => v ∈ p ∧ p.card ≤ v+1)

@[simp] theorem mem_legalSizes (p : Multiset Nat) (v : Nat) :
    v ∈ legalSizes p ↔ DenominatorDynamics.LegalSize p v := by
  simp only [legalSizes,Finset.mem_filter,Multiset.mem_toFinset]
  exact ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩

theorem choices_image (l : List Nat) :
    (choices l).image (fun j => l.getD j 0)=legalSizes (l:Multiset Nat) := by
  ext v
  rw [Finset.mem_image,mem_legalSizes]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact legal_size_of_choice l j ((mem_choices l j).mp hj)
  · intro hv
    obtain ⟨j,hj,he⟩ := choice_of_legal_size l v hv
    exact ⟨j,(mem_choices l j).mpr hj,he⟩

def actualPathCount : Nat → Multiset Nat → Nat
  | 0,_ => 1
  | d+1,p => ∑ v ∈ legalSizes p, actualPathCount d (DenominatorDynamics.reverseMove p v)

end DenominatorFinite
end

-- ===== from sc/lean/Conjectures/DenominatorLocality.lean =====
section
namespace DenominatorFinite

open DenominatorForest

/-- Agreement with an actual positive partition on a finite initial segment.
The length equation retains the information carried by the distant boundary. -/
structure Realizes (L W : Nat) (s : State) (l : List Nat) : Prop where
  descending : Descending l
  positive : Positive l
  length_offset : (l.length:Int)=(L:Int)+s.offset
  window : W ≤ l.length
  head_values : ∀ i, i < W → (l.getD i 0:Int)=(L:Int)-1-i+s.value i

theorem Realizes.legal_iff (L W : Nat) (s : State) (l : List Nat)
    (h : Realizes L W s l) (j : Nat) (hj : j < W) :
    Legal l j ↔ s.Legal j := by
  have hv := h.head_values j hj
  have hl := h.length_offset
  have hjl : j < l.length := hj.trans_le h.window
  by_cases hj0 : j=0
  · subst j
    constructor
    · intro hg
      refine ⟨?_,Or.inl rfl⟩
      have hh := hg.2.1
      omega
    · intro hg
      refine ⟨hjl,?_,Or.inl rfl⟩
      have hh := hg.1
      omega
  · have hp := h.head_values (j-1) (by omega)
    simp only [Legal,State.Legal,hjl,true_and,hj0,false_or]
    omega

theorem Realizes.legal_lt_window (L W : Nat) (s : State) (l : List Nat)
    (h : Realizes L W s l) (d : Nat) (hd : s.WithinDepth d)
    (hW : 2*d+3 < W) (j : Nat) (hj : Legal l j) : j < W := by
  by_contra hn
  have hlast : W-1 < W := by omega
  have hp := h.head_values (W-1) hlast
  have hv := hd.1 (W-1)
  have hl := h.length_offset
  have hoff := hd.2
  have hs := h.descending (W-1) j (by omega) hj.1
  have hleg := hj.2.1
  omega

theorem Realizes.choices_eq (L W : Nat) (s : State) (l : List Nat)
    (h : Realizes L W s l) (d : Nat) (hd : s.WithinDepth d)
    (hW : 2*d+3 < W) : choices l=s.moves := by
  ext j
  rw [mem_choices,State.mem_moves]
  constructor
  · intro hj
    exact (h.legal_iff L W s l j (h.legal_lt_window L W s l d hd hW j hj)).mp hj
  · intro hj
    have hb := s.legal_index_le_depth d j hd hj
    exact (h.legal_iff L W s l j (by omega)).mpr hj

theorem Realizes.after_reverse (L W : Nat) (s : State) (l : List Nat)
    (h : Realizes L W s l) (j : Nat) (hj : Legal l j) (hjW : j < W) :
    Realizes L (W-1) (s.step j) (reverseList l j) := by
  refine ⟨reverse_descending l h.descending j hj,reverse_positive l j,?_,?_,?_⟩
  · rw [reverse_length l j hj]
    have hv := h.head_values j hjW
    dsimp [State.step]
    omega
  · rw [reverse_length l j hj]
    have hl := hj.2.1
    have hw := h.window
    omega
  · intro i hi
    have hi' : i < l.length-1 := by have := h.window; omega
    rw [reverse_getD_head l j i hj.1 hi']
    have hv := h.head_values i (by omega)
    have hv' := h.head_values (i+1) (by omega)
    dsimp [State.step]
    split_ifs <;> omega

/-- Exact finite/infinite path-count correspondence at every bounded depth. -/
theorem pathCount_eq_actual (r d L W : Nat) (s : State) (l : List Nat)
    (h : Realizes L W s l) (hd : s.WithinDepth d) (hW : 2*d+3*r+4 ≤ W) :
    actualPathCount r (l:Multiset Nat)=pathCount r s := by
  induction r generalizing d W s l with
  | zero => rfl
  | succ r ih =>
    have hW' : 2*d+3 < W := by omega
    have hchoices := h.choices_eq L W s l d hd hW'
    rw [actualPathCount,← choices_image l,Finset.sum_image (choices_injective l h.descending),
      pathCount,← hchoices]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (mem_choices l j).mp hj
    have hjW := h.legal_lt_window L W s l d hd hW' j hj'
    have hsleg := (h.legal_iff L W s l j hjW).mp hj'
    rw [← reverse_coe l j hj'.1]
    exact ih (d+1) (W-1) (s.step j) (reverseList l j)
      (h.after_reverse L W s l j hj' hjW) (s.step_withinDepth d j hd hsleg) (by omega)

end DenominatorFinite
end

-- ===== from sc/lean/Conjectures/DenominatorCycles.lean =====
section
namespace DenominatorForest

def periodBit (word : List Nat) (i : Nat) : Nat := word.getD (i%word.length) 0

def priorBit (word : List Nat) (q : Nat) : Nat :=
  word.getD (if q=0 then word.length-1 else q-1) 0

def nextPhase (word : List Nat) (q : Nat) : Nat := (q+1)%word.length

def cycleList (word : List Nat) (k q : Nat) : List Nat :=
  (List.range (word.length*k-1+priorBit word q)).map
    (fun i => word.length*k-1-i+periodBit word (q+i))

@[simp] theorem cycleList_length (word : List Nat) (k q : Nat) :
    (cycleList word k q).length=word.length*k-1+priorBit word q := by
  simp [cycleList]

theorem cycleList_getD (word : List Nat) (k q i : Nat) (hi : i < (cycleList word k q).length) :
    (cycleList word k q).getD i 0=word.length*k-1-i+periodBit word (q+i) := by
  rw [List.getD_eq_getElem _ 0 hi]
  simp [cycleList]

theorem priorBit_le (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1) (q : Nat) :
    priorBit word q ≤ 1 := hsmall _

theorem periodBit_le (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1) (i : Nat) :
    periodBit word i ≤ 1 := hsmall _

theorem period_last_index (p k q : Nat) (hp : 0 < p) (hk : 0 < k) (hq : q < p) :
    (q+(p*k-1))%p=if q=0 then p-1 else q-1 := by
  have hL : 0 < p*k := Nat.mul_pos hp hk
  by_cases hq0 : q=0
  · subst q
    simpa using Nat.mul_sub_mod (x := 0) (n := p) (p := k) hL
  · rw [if_neg hq0]
    have he : q+(p*k-1)=p*k+(q-1) := by omega
    rw [he,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem periodBit_last (word : List Nat) (k q : Nat) (hp : 0 < word.length)
    (hk : 0 < k) (hq : q < word.length) :
    periodBit word (q+(word.length*k-1))=priorBit word q := by
  unfold periodBit priorBit
  rw [period_last_index word.length k q hp hk hq]

theorem priorBit_next (word : List Nat) (q : Nat) (hp : 0 < word.length) (hq : q < word.length) :
    priorBit word (nextPhase word q)=periodBit word q := by
  by_cases he : q+1=word.length
  · have hq' : q=word.length-1 := by omega
    simp only [nextPhase,he,Nat.mod_self,priorBit,ite_true,periodBit,Nat.mod_eq_of_lt hq]
    rw [hq']
  · have hn : q+1 < word.length := by omega
    simp [nextPhase,Nat.mod_eq_of_lt hn,priorBit,periodBit,Nat.mod_eq_of_lt hq]

theorem periodBit_next (word : List Nat) (q i : Nat) :
    periodBit word (nextPhase word q+i)=periodBit word (q+(i+1)) := by
  unfold periodBit nextPhase
  congr 1
  rw [Nat.mod_add_mod]
  congr 1
  omega

theorem cycleList_positive (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length) :
    DenominatorFinite.Positive (cycleList word k q) := by
  intro a ha
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
  have hi' : i < word.length*k-1+priorBit word q := List.mem_range.mp hi
  have hprev := priorBit_le word hsmall q
  by_cases hil : i < word.length*k-1
  · omega
  · have he : i=word.length*k-1 := by omega
    rw [he,Nat.sub_self,zero_add,periodBit_last word k q hp hk hq]
    omega

theorem cycleList_descending (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q : Nat) : DenominatorFinite.Descending (cycleList word k q) := by
  intro i j hij hj
  have hi : i < (cycleList word k q).length := by omega
  rw [cycleList_getD word k q j hj,cycleList_getD word k q i hi]
  have hprev := priorBit_le word hsmall q
  have hb := periodBit_le word hsmall (q+j)
  rw [cycleList_length] at hj
  rcases eq_or_lt_of_le hij with rfl|hij
  · rfl
  · omega

theorem cycleList_realizes (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q W : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length)
    (hW : W ≤ word.length*k-1) :
    DenominatorFinite.Realizes (word.length*k) W (wordRoot word hsmall q) (cycleList word k q) := by
  have hL := Nat.mul_pos hp hk
  refine ⟨cycleList_descending word hsmall k q,
    cycleList_positive word hsmall k q hp hk hq,?_,?_,?_⟩
  · rw [cycleList_length]
    change ((word.length*k-1+priorBit word q:Nat):Int)=
      (word.length*k:Nat)+((priorBit word q:Int)-1)
    omega
  · rw [cycleList_length]
    omega
  · intro i hi
    rw [cycleList_getD word k q i (by rw [cycleList_length]; omega)]
    change ((word.length*k-1-i+periodBit word (q+i):Nat):Int)=
      (word.length*k:Nat)-1-i+periodBit word (q+i)
    omega

/-- Every fixed-depth count stabilizes in the actual finite reverse graph. -/
theorem cycleList_pathCount (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (n k q : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length)
    (hL : 3*n+5 ≤ word.length*k) :
    DenominatorFinite.actualPathCount n (cycleList word k q:Multiset Nat)=
      pathCount n (wordRoot word hsmall q) := by
  apply DenominatorFinite.pathCount_eq_actual n 0 (word.length*k) (word.length*k-1)
  · exact cycleList_realizes word hsmall k q _ hp hk hq le_rfl
  · exact wordRoot_depth_zero word hsmall q
  · omega

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorCycleOrbit.lean =====
section
namespace DenominatorForest

theorem periodBit_add_repeat (word : List Nat) (k q : Nat) :
    periodBit word (q+word.length*k)=periodBit word q := by
  simp [periodBit]

theorem cycleList_legal_zero (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q : Nat) (hL : 2 ≤ word.length*k) :
    DenominatorFinite.Legal (cycleList word k q) 0 := by
  have hlen : 0 < (cycleList word k q).length := by rw [cycleList_length]; omega
  refine ⟨hlen,?_,Or.inl rfl⟩
  rw [cycleList_getD word k q 0 hlen,cycleList_length]
  have hprev := priorBit_le word hsmall q
  omega

theorem cycleList_reverse_zero (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length)
    (hL : 2 ≤ word.length*k) :
    DenominatorFinite.reverseList (cycleList word k q) 0=
      cycleList word k (nextPhase word q) := by
  have hlegal := cycleList_legal_zero word hsmall k q hL
  have hlen : (DenominatorFinite.reverseList (cycleList word k q) 0).length=
      (cycleList word k (nextPhase word q)).length := by
    rw [DenominatorFinite.reverse_length _ _ hlegal,cycleList_getD word k q 0 hlegal.1,
      cycleList_length,priorBit_next word q hp hq]
    simp
  apply List.ext_getElem hlen
  intro i hi hi'
  rw [← List.getD_eq_getElem _ 0 hi,← List.getD_eq_getElem _ 0 hi']
  have hprev := priorBit_le word hsmall q
  have hcur := periodBit_le word hsmall q
  have hnew : i < word.length*k-1+periodBit word q := by
    simpa only [cycleList_length,priorBit_next word q hp hq] using hi'
  by_cases hhead : i < (cycleList word k q).length-1
  · rw [DenominatorFinite.reverse_getD_head _ 0 i hlegal.1 hhead]
    simp only [Nat.not_lt_zero,↓reduceIte]
    rw [cycleList_getD word k q (i+1) (by omega),cycleList_getD word k _ i hi',periodBit_next]
    rw [cycleList_length] at hhead
    omega
  · rw [DenominatorFinite.reverse_getD_tail _ 0 i hlegal.1 (by omega) hi,
      cycleList_getD word k _ i hi',periodBit_next]
    rw [cycleList_length] at hhead
    by_cases he : i=word.length*k-1
    · have hc : periodBit word q=1 := by omega
      have hiadd : i+1=word.length*k := by omega
      rw [hiadd,periodBit_add_repeat,he,Nat.sub_self,hc]
    · have he' : i=word.length*k-2 := by omega
      have hp0 : priorBit word q=0 := by omega
      have hiadd : i+1=word.length*k-1 := by omega
      rw [hiadd,periodBit_last word k q hp hk hq,hp0]
      omega

theorem cycleList_forward_next (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length)
    (hL : 2 ≤ word.length*k) :
    DenominatorDynamics.forward (cycleList word k (nextPhase word q):Multiset Nat)=
      (cycleList word k q:Multiset Nat) := by
  have hlegal := cycleList_legal_zero word hsmall k q hL
  have hp' : DenominatorDynamics.Positive (cycleList word k q:Multiset Nat) :=
    cycleList_positive word hsmall k q hp hk hq
  have hf := DenominatorDynamics.forward_reverse (cycleList word k q:Multiset Nat) hp'
    ((cycleList word k q).getD 0 0) (DenominatorFinite.legal_size_of_choice _ _ hlegal)
  rw [← DenominatorFinite.reverse_coe _ _ hlegal.1,
    cycleList_reverse_zero word hsmall k q hp hk hq hL] at hf
  exact hf

def cycleSet (word : List Nat) (k : Nat) : Finset (Multiset Nat) :=
  (Finset.range word.length).image (fun q => (cycleList word k q:Multiset Nat))

theorem cycleSet_positive (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k : Nat) (hp : 0 < word.length) (hk : 0 < k) :
    ∀ p ∈ cycleSet word k, DenominatorDynamics.Positive p := by
  intro p hp'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp'
  exact cycleList_positive word hsmall k q hp hk (Finset.mem_range.mp hq)

theorem cycleSet_nonempty_parts (word : List Nat) (k : Nat) (hL : 2 ≤ word.length*k) :
    ∀ p ∈ cycleSet word k, p ≠ 0 := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
  intro he
  have hc := congrArg Multiset.card he
  change (cycleList word k q).length=0 at hc
  rw [cycleList_length] at hc
  omega

theorem cycleSet_forward (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k : Nat) (hp : 0 < word.length) (hk : 0 < k) (hL : 2 ≤ word.length*k) :
    ∀ p ∈ cycleSet word k, DenominatorDynamics.forward p ∈ cycleSet word k := by
  intro p hp'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp'
  have hq' := Finset.mem_range.mp hq
  have hprev : ∃ t, t < word.length ∧ nextPhase word t=q := by
    by_cases hq0 : q=0
    · refine ⟨word.length-1,by omega,?_⟩
      have he : word.length-1+1=word.length := by omega
      simp [nextPhase,he,hq0]
    · refine ⟨q-1,by omega,?_⟩
      have he : q-1+1=q := by omega
      simp [nextPhase,he,Nat.mod_eq_of_lt hq']
  obtain ⟨t,ht,he⟩ := hprev
  rw [← he,cycleList_forward_next word hsmall k t hp hk ht hL]
  exact Finset.mem_image.mpr ⟨t,Finset.mem_range.mpr ht,rfl⟩

def RotationsDistinct (word : List Nat) : Prop :=
  ∀ q r : Fin word.length,
    (∀ i : Fin word.length, periodBit word (q.val+i.val)=periodBit word (r.val+i.val)) → q=r

theorem descending_eq_of_coe (l r : List Nat) (hl : DenominatorFinite.Descending l)
    (hr : DenominatorFinite.Descending r) (he : (l:Multiset Nat)=(r:Multiset Nat)) : l=r := by
  have hpair : ∀ a : List Nat, DenominatorFinite.Descending a → a.Pairwise (· ≥ ·) := by
    intro a ha
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hh := ha i j (Nat.le_of_lt hij) hj
    simpa only [List.getD_eq_getElem a 0 hi,List.getD_eq_getElem a 0 hj] using hh
  exact List.Perm.eq_of_pairwise' (hpair l hl) (hpair r hr) (Multiset.coe_eq_coe.mp he)

theorem cycleList_injective (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hprim : RotationsDistinct word) (k : Nat) (hL : word.length+1 ≤ word.length*k) :
    Set.InjOn (fun q => (cycleList word k q:Multiset Nat)) (Finset.range word.length) := by
  intro q hq r hr he
  have hq' := Finset.mem_range.mp hq
  have hr' := Finset.mem_range.mp hr
  have hl := descending_eq_of_coe _ _ (cycleList_descending word hsmall k q)
    (cycleList_descending word hsmall k r) he
  have hrot : ∀ i : Fin word.length, periodBit word (q+i.val)=periodBit word (r+i.val) := by
    intro i
    have hiq : i.val < (cycleList word k q).length := by rw [cycleList_length]; omega
    have hir : i.val < (cycleList word k r).length := by rw [cycleList_length]; omega
    have hh := congrArg (fun l : List Nat => l.getD i.val 0) hl
    rw [cycleList_getD word k q i.val hiq,cycleList_getD word k r i.val hir] at hh
    omega
  exact congrArg Fin.val (hprim ⟨q,hq'⟩ ⟨r,hr'⟩ hrot)

theorem cycleSet_card (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hprim : RotationsDistinct word) (k : Nat) (hL : word.length+1 ≤ word.length*k) :
    (cycleSet word k).card=word.length := by
  rw [cycleSet,Finset.card_image_of_injOn (cycleList_injective word hsmall hprim k hL),Finset.card_range]

theorem cycleList_sum_eq (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length)
    (hL : 2 ≤ word.length*k) :
    (cycleList word k q:Multiset Nat).sum=(cycleList word k 0:Multiset Nat).sum := by
  have aux : ∀ q, q < word.length →
      (cycleList word k q:Multiset Nat).sum=(cycleList word k 0:Multiset Nat).sum := by
    intro q
    induction q with
    | zero => intro _; rfl
    | succ q ih =>
      intro hq'
      have hn : nextPhase word q=q+1 := Nat.mod_eq_of_lt hq'
      have hf := cycleList_forward_next word hsmall k q hp hk (by omega) hL
      rw [hn] at hf
      have hm := DenominatorDynamics.forward_preserves_mass (cycleList word k (q+1):Multiset Nat)
        (cycleList_positive word hsmall k (q+1) hp hk hq')
      rw [hf] at hm
      exact hm.symm.trans (ih (by omega))
  exact aux q hq

theorem cycleSet_mass (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k : Nat) (hp : 0 < word.length) (hk : 0 < k) (hL : 2 ≤ word.length*k) :
    ∀ p ∈ cycleSet word k, p.sum=(cycleList word k 0:Multiset Nat).sum := by
  intro p hp'
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp'
  exact cycleList_sum_eq word hsmall k q hp hk (Finset.mem_range.mp hq) hL

theorem cycleList_forward_drop (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q d : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length)
    (hL : 2 ≤ word.length*k) (hd : d ≤ q) :
    (DenominatorDynamics.forward^[d]) (cycleList word k q:Multiset Nat)=
      (cycleList word k (q-d):Multiset Nat) := by
  induction d generalizing q with
  | zero => simp
  | succ d ih =>
    have hq0 : 0 < q := by omega
    have hn : nextPhase word (q-1)=q := by
      unfold nextPhase
      rw [Nat.sub_add_cancel hq0,Nat.mod_eq_of_lt hq]
    have hf := cycleList_forward_next word hsmall k (q-1) hp hk (by omega) hL
    rw [hn] at hf
    rw [Function.iterate_succ_apply,hf,ih (q-1) (by omega) (by omega)]
    congr 2
    omega

theorem cycleList_zero_period (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k : Nat) (hp : 0 < word.length) (hk : 0 < k) (hL : 2 ≤ word.length*k) :
    (DenominatorDynamics.forward^[word.length]) (cycleList word k 0:Multiset Nat)=
      (cycleList word k 0:Multiset Nat) := by
  have hn : nextPhase word (word.length-1)=0 := by
    unfold nextPhase
    rw [Nat.sub_add_cancel hp,Nat.mod_self]
  have hf := cycleList_forward_next word hsmall k (word.length-1) hp hk (by omega) hL
  rw [hn] at hf
  have he : word.length=(word.length-1)+1 := by omega
  rw [he,Function.iterate_succ_apply,hf]
  simpa using cycleList_forward_drop word hsmall k (word.length-1) (word.length-1) hp hk (by omega) hL le_rfl

theorem cycleList_from_zero (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k q : Nat) (hp : 0 < word.length) (hk : 0 < k) (hq : q < word.length)
    (hL : 2 ≤ word.length*k) :
    (DenominatorDynamics.forward^[word.length-q]) (cycleList word k 0:Multiset Nat)=
      (cycleList word k q:Multiset Nat) := by
  have hn : nextPhase word (word.length-1)=0 := by
    unfold nextPhase
    rw [Nat.sub_add_cancel hp,Nat.mod_self]
  have hf := cycleList_forward_next word hsmall k (word.length-1) hp hk (by omega) hL
  rw [hn] at hf
  have he : word.length-q=(word.length-1-q)+1 := by omega
  rw [he,Function.iterate_succ_apply,hf,
    cycleList_forward_drop word hsmall k (word.length-1) (word.length-1-q) hp hk (by omega) hL (by omega)]
  congr 2
  omega

theorem cycleSet_eq_forward_orbit (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k : Nat) (hp : 0 < word.length) (hk : 0 < k) (hL : 2 ≤ word.length*k) :
    cycleSet word k=(Finset.range word.length).image
      (fun d => (DenominatorDynamics.forward^[d]) (cycleList word k 0:Multiset Nat)) := by
  have hiter : ∀ d, (DenominatorDynamics.forward^[d]) (cycleList word k 0:Multiset Nat) ∈ cycleSet word k := by
    intro d
    induction d with
    | zero => exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hp,rfl⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact cycleSet_forward word hsmall k hp hk hL _ ih
  ext p
  constructor
  · intro hp'
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp'
    have hq' := Finset.mem_range.mp hq
    by_cases hq0 : q=0
    · subst q
      exact Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr hp,rfl⟩
    · exact Finset.mem_image.mpr ⟨word.length-q,Finset.mem_range.mpr (by omega),
        cycleList_from_zero word hsmall k q hp hk hq' hL⟩
  · intro hp'
    obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp hp'
    exact hiter d

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorWordFacts.lean =====
section
namespace DenominatorForest

open Polynomial

theorem binary_getD (word : List Nat) (h : ∀ b ∈ word, b ≤ 1) :
    ∀ i, word.getD i 0 ≤ 1 := by
  intro i
  by_cases hi : i < word.length
  · exact h _ (DenominatorFinite.getD_mem word i hi)
  · rw [List.getD_eq_default word 0 (by omega)]
    omega

theorem primary_small : ∀ i, primaryWord.getD i 0 ≤ 1 :=
  binary_getD primaryWord (by simp [primaryWord])

theorem dual_small : ∀ i, dualWord.getD i 0 ≤ 1 :=
  binary_getD dualWord (by simp [dualWord])

theorem primary_length : primaryWord.length=10 := rfl

theorem dual_length : dualWord.length=10 := rfl

theorem primary_rotations_distinct : RotationsDistinct primaryWord := by
  unfold RotationsDistinct
  decide

theorem dual_rotations_distinct : RotationsDistinct dualWord := by
  unfold RotationsDistinct
  decide

theorem dual_reverse_complement : dualWord=primaryWord.reverse.map (fun b => 1-b) := rfl

noncomputable def primarySeries : PowerSeries ℚ := wordSeries primaryWord primary_small

noncomputable def dualSeries : PowerSeries ℚ := wordSeries dualWord dual_small

theorem primary_generic_identity :
    (((1 : ℚ[X])-prefixSecond (phaseHead primaryWord 1) (phaseOffset primaryWord 1)):PowerSeries ℚ)*
      primarySeries=
      (((1-Polynomial.X)*(sumFirst primaryWord*((1:ℚ[X])-prefixSecond (phaseHead primaryWord 1) (phaseOffset primaryWord 1))+
        sumSecond primaryWord*deadPoly (phaseHead primaryWord 1) (phaseOffset primaryWord 1)):ℚ[X]):PowerSeries ℚ) := by
  exact wordSeries_identity primaryWord primary_small (by decide) rfl rfl rfl

theorem dual_generic_identity :
    (((1 : ℚ[X])-prefixSecond (phaseHead dualWord 1) (phaseOffset dualWord 1)):PowerSeries ℚ)*
      dualSeries=
      (((1-Polynomial.X)*(sumFirst dualWord*((1:ℚ[X])-prefixSecond (phaseHead dualWord 1) (phaseOffset dualWord 1))+
        sumSecond dualWord*deadPoly (phaseHead dualWord 1) (phaseOffset dualWord 1)):ℚ[X]):PowerSeries ℚ) := by
  exact wordSeries_identity dualWord dual_small (by decide) rfl rfl rfl

theorem primary_cycle_card (k : Nat) (hk : 2 ≤ k) : (cycleSet primaryWord k).card=10 := by
  apply cycleSet_card primaryWord primary_small primary_rotations_distinct k
  change 11 ≤ 10*k
  omega

theorem dual_cycle_card (k : Nat) (hk : 2 ≤ k) : (cycleSet dualWord k).card=10 := by
  apply cycleSet_card dualWord dual_small dual_rotations_distinct k
  change 11 ≤ 10*k
  omega

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorFinitePaths.lean =====
section
/-! Actual finite ancestor sets for reverse Bulgarian solitaire. Positive,
nonempty partitions are preserved throughout; this excludes the spurious
orbit of the empty multiset under the total forward map. -/

namespace DenominatorFinite

open DenominatorDynamics

theorem forward_nonempty (p : Multiset Nat) : forward p ≠ 0 := by
  simp [forward]

theorem forward_positive (p : Multiset Nat) (hne : p ≠ 0) :
    DenominatorDynamics.Positive (forward p) := by
  intro a ha
  rcases Multiset.mem_cons.mp ha with rfl | ha
  · exact Multiset.card_pos.mpr hne
  · exact shrink_positive p a ha

theorem iterate_forward_positive (d : Nat) (p : Multiset Nat)
    (hp : DenominatorDynamics.Positive p) (hne : p ≠ 0) :
    DenominatorDynamics.Positive (forward^[d] p) ∧ forward^[d] p ≠ 0 := by
  induction d with
  | zero => exact ⟨hp,hne⟩
  | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨forward_positive _ ih.2,forward_nonempty _⟩

theorem iterate_forward_preserves_mass (d : Nat) (p : Multiset Nat)
    (hp : DenominatorDynamics.Positive p) (hne : p ≠ 0) :
    (forward^[d] p).sum=p.sum := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Function.iterate_succ_apply',
        forward_preserves_mass _ (iterate_forward_positive d p hp hne).1,ih]

theorem reverse_nonempty (p : Multiset Nat) (hp : DenominatorDynamics.Positive p)
    (v : Nat) (hv : LegalSize p v) : reverseMove p v ≠ 0 := by
  intro he
  have hc := reverse_card p v hv
  rw [he,Multiset.card_zero] at hc
  have hvpos := hp v hv.1
  omega

/-- Partitions that reach `p` after exactly `d` forward moves. -/
def ancestors : Nat → Multiset Nat → Finset (Multiset Nat)
  | 0,p => {p}
  | d+1,p => (legalSizes p).biUnion (fun v => ancestors d (reverseMove p v))

@[simp] theorem ancestors_zero (p : Multiset Nat) : ancestors 0 p={p} := rfl

theorem mem_ancestors (d : Nat) (p q : Multiset Nat)
    (hp : DenominatorDynamics.Positive p) (hne : p ≠ 0) :
    q ∈ ancestors d p ↔
      DenominatorDynamics.Positive q ∧ q ≠ 0 ∧ forward^[d] q=p := by
  induction d generalizing p with
  | zero =>
      simp only [ancestors_zero,Finset.mem_singleton,Function.iterate_zero, id_eq]
      constructor
      · intro he
        subst q
        exact ⟨hp,hne,rfl⟩
      · exact fun h => h.2.2
  | succ d ih =>
      simp only [ancestors,Finset.mem_biUnion,mem_legalSizes]
      constructor
      · rintro ⟨v,hv,hq⟩
        have hq' := (ih _ (DenominatorDynamics.reverse_positive p v)
          (reverse_nonempty p hp v hv)).mp hq
        refine ⟨hq'.1,hq'.2.1,?_⟩
        rw [Function.iterate_succ_apply',hq'.2.2,forward_reverse p hp v hv]
      · rintro ⟨hqpos,hqne,hq⟩
        have hr := iterate_forward_positive d q hqpos hqne
        rw [Function.iterate_succ_apply'] at hq
        obtain ⟨hv,he⟩ := inverse_move_complete p (forward^[d] q) hr.1 hq
        refine ⟨(forward^[d] q).card,hv,?_⟩
        exact (ih _ (DenominatorDynamics.reverse_positive _ _) (reverse_nonempty p hp _ hv)).mpr
          ⟨hqpos,hqne,he.symm⟩

theorem ancestors_preserve_mass (d : Nat) (p q : Multiset Nat)
    (hp : DenominatorDynamics.Positive p) (hne : p ≠ 0)
    (hq : q ∈ ancestors d p) : q.sum=p.sum := by
  obtain ⟨hqpos,hqne,he⟩ := (mem_ancestors d p q hp hne).mp hq
  rw [← he,iterate_forward_preserves_mass d q hqpos hqne]

theorem ancestors_disjoint (d : Nat) (p q : Multiset Nat)
    (hp : DenominatorDynamics.Positive p) (hpne : p ≠ 0)
    (hq : DenominatorDynamics.Positive q) (hqne : q ≠ 0) (hne : p ≠ q) :
    Disjoint (ancestors d p) (ancestors d q) := by
  apply Finset.disjoint_left.mpr
  intro r hrp hrq
  exact hne (((mem_ancestors d p r hp hpne).mp hrp).2.2.symm.trans
    ((mem_ancestors d q r hq hqne).mp hrq).2.2)

theorem card_ancestors (d : Nat) (p : Multiset Nat)
    (hp : DenominatorDynamics.Positive p) (hne : p ≠ 0) :
    (ancestors d p).card=actualPathCount d p := by
  induction d generalizing p with
  | zero => simp [actualPathCount]
  | succ d ih =>
      rw [ancestors,Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro v hv
        exact ih _ (DenominatorDynamics.reverse_positive p v)
          (reverse_nonempty p hp v ((mem_legalSizes p v).mp hv))
      · intro v hv w hw hne'
        have hv' := (mem_legalSizes p v).mp hv
        have hw' := (mem_legalSizes p w).mp hw
        exact ancestors_disjoint d _ _ (DenominatorDynamics.reverse_positive p v)
          (reverse_nonempty p hp v hv')
          (DenominatorDynamics.reverse_positive p w) (reverse_nonempty p hp w hw')
          (fun he => hne' ((distinct_sizes_distinct_preimages p v w hv' hw').mp he))

/-- All actual partitions that reach one of the designated roots at depth `d`. -/
def cycleAncestors (C : Finset (Multiset Nat)) (d : Nat) : Finset (Multiset Nat) :=
  C.biUnion (ancestors d)

def actualCycleCount (C : Finset (Multiset Nat)) (d : Nat) : Nat :=
  ∑ p ∈ C, actualPathCount d p

@[simp] theorem cycleAncestors_zero (C : Finset (Multiset Nat)) :
    cycleAncestors C 0=C := by simp [cycleAncestors,ancestors]

theorem mem_cycleAncestors (C : Finset (Multiset Nat)) (d : Nat) (q : Multiset Nat)
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0) :
    q ∈ cycleAncestors C d ↔
      DenominatorDynamics.Positive q ∧ q ≠ 0 ∧ forward^[d] q ∈ C := by
  simp only [cycleAncestors,Finset.mem_biUnion]
  constructor
  · rintro ⟨p,hp,hq⟩
    obtain ⟨hqpos,hqne,he⟩ := (mem_ancestors d p q (hpos p hp) (hne p hp)).mp hq
    exact ⟨hqpos,hqne,he.symm ▸ hp⟩
  · rintro ⟨hqpos,hqne,hq⟩
    exact ⟨forward^[d] q,hq,
      (mem_ancestors d _ _ (hpos _ hq) (hne _ hq)).mpr ⟨hqpos,hqne,rfl⟩⟩

theorem card_cycleAncestors (C : Finset (Multiset Nat)) (d : Nat)
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0) :
    (cycleAncestors C d).card=actualCycleCount C d := by
  rw [cycleAncestors,Finset.card_biUnion]
  · exact Finset.sum_congr rfl (fun p hp => card_ancestors d p (hpos p hp) (hne p hp))
  · intro p hp q hq hpq
    exact ancestors_disjoint d p q (hpos p hp) (hne p hp) (hpos q hq) (hne q hq) hpq

theorem cycleAncestors_subset_succ (C : Finset (Multiset Nat)) (d : Nat)
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) :
    cycleAncestors C d ⊆ cycleAncestors C (d+1) := by
  intro q hq
  obtain ⟨hqpos,hqne,hq⟩ := (mem_cycleAncestors C d q hpos hne).mp hq
  apply (mem_cycleAncestors C (d+1) q hpos hne).mpr
  exact ⟨hqpos,hqne,by simpa only [Function.iterate_succ_apply'] using hclosed _ hq⟩

theorem cycleAncestors_mono (C : Finset (Multiset Nat))
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) : Monotone (cycleAncestors C) := by
  exact monotone_nat_of_le_succ (fun d => cycleAncestors_subset_succ C d hpos hne hclosed)

theorem actualCycleCount_mono (C : Finset (Multiset Nat))
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) : Monotone (actualCycleCount C) := by
  intro d e hde
  rw [← card_cycleAncestors C d hpos hne,← card_cycleAncestors C e hpos hne]
  exact Finset.card_le_card (cycleAncestors_mono C hpos hne hclosed hde)

/-- The partitions whose first visit to `C` occurs at the indicated depth. -/
def firstEntry (C : Finset (Multiset Nat)) : Nat → Finset (Multiset Nat)
  | 0 => cycleAncestors C 0
  | d+1 => cycleAncestors C (d+1) \ cycleAncestors C d

@[simp] theorem firstEntry_zero (C : Finset (Multiset Nat)) : firstEntry C 0=C := by
  simp [firstEntry]

theorem mem_firstEntry (C : Finset (Multiset Nat)) (d : Nat) (q : Multiset Nat)
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) :
    q ∈ firstEntry C d ↔
      DenominatorDynamics.Positive q ∧ q ≠ 0 ∧ forward^[d] q ∈ C ∧
        ∀ e < d, forward^[e] q ∉ C := by
  cases d with
  | zero =>
      simp only [firstEntry_zero,Function.iterate_zero,id_eq,Nat.not_lt_zero,
        IsEmpty.forall_iff,implies_true,and_true]
      exact ⟨fun hq => ⟨hpos q hq,hne q hq,hq⟩,fun hq => hq.2.2⟩
  | succ d =>
      simp only [firstEntry,Finset.mem_sdiff]
      constructor
      · rintro ⟨hqnext,hqprev⟩
        obtain ⟨hqpos,hqne,hq⟩ := (mem_cycleAncestors C (d+1) q hpos hne).mp hqnext
        refine ⟨hqpos,hqne,hq,?_⟩
        intro e he hqe
        apply hqprev
        exact cycleAncestors_mono C hpos hne hclosed (by omega)
          ((mem_cycleAncestors C e q hpos hne).mpr ⟨hqpos,hqne,hqe⟩)
      · rintro ⟨hqpos,hqne,hq,hfirst⟩
        refine ⟨(mem_cycleAncestors C (d+1) q hpos hne).mpr ⟨hqpos,hqne,hq⟩,?_⟩
        intro hqprev
        exact hfirst d (by omega) ((mem_cycleAncestors C d q hpos hne).mp hqprev).2.2

theorem firstEntry_preserve_mass (C : Finset (Multiset Nat)) (d : Nat)
    (M : Nat) (hmass : ∀ p ∈ C, p.sum=M)
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) :
    ∀ q ∈ firstEntry C d, q.sum=M := by
  intro q hq
  obtain ⟨hqpos,hqne,hq,_⟩ := (mem_firstEntry C d q hpos hne hclosed).mp hq
  rw [← iterate_forward_preserves_mass d q hqpos hqne]
  exact hmass _ hq

theorem card_firstEntry_succ (C : Finset (Multiset Nat)) (d : Nat)
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) :
    (firstEntry C (d+1)).card+actualCycleCount C d=actualCycleCount C (d+1) := by
  rw [firstEntry,← card_cycleAncestors C d hpos hne,
    ← card_cycleAncestors C (d+1) hpos hne]
  exact Finset.card_sdiff_add_card_eq_card
    (cycleAncestors_subset_succ C d hpos hne hclosed)

noncomputable section

/-- The actual reverse-path count series for one fixed partition. -/
def actualPathSeries (p : Multiset Nat) : PowerSeries ℚ :=
  PowerSeries.mk (fun d => (actualPathCount d p : ℚ))

/-- The series of actual ancestor counts, summed over the distinct roots. -/
def ancestorSeries (C : Finset (Multiset Nat)) : PowerSeries ℚ :=
  PowerSeries.mk (fun d => (actualCycleCount C d : ℚ))

/-- The series that counts partitions by their exact first-entry depth. -/
def firstEntrySeries (C : Finset (Multiset Nat)) : PowerSeries ℚ :=
  PowerSeries.mk (fun d => ((firstEntry C d).card : ℚ))

@[simp] theorem coeff_actualPathSeries (p : Multiset Nat) (d : Nat) :
    PowerSeries.coeff d (actualPathSeries p)=(actualPathCount d p : ℚ) := by
  simp [actualPathSeries]

@[simp] theorem coeff_ancestorSeries (C : Finset (Multiset Nat)) (d : Nat) :
    PowerSeries.coeff d (ancestorSeries C)=(actualCycleCount C d : ℚ) := by
  simp [ancestorSeries]

@[simp] theorem coeff_firstEntrySeries (C : Finset (Multiset Nat)) (d : Nat) :
    PowerSeries.coeff d (firstEntrySeries C)=((firstEntry C d).card : ℚ) := by
  simp [firstEntrySeries]

theorem ancestorSeries_eq_sum (C : Finset (Multiset Nat)) :
    ancestorSeries C=∑ p ∈ C, actualPathSeries p := by
  ext d
  simp [actualCycleCount]

/-- Multiplication by `1-X` removes the preceding ancestor set, leaving
exactly the partitions that enter the forward-invariant set for the first time. -/
theorem firstEntrySeries_eq (C : Finset (Multiset Nat))
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) :
    firstEntrySeries C=(1-PowerSeries.X)*ancestorSeries C := by
  ext d
  rw [sub_mul,one_mul,map_sub,coeff_firstEntrySeries,coeff_ancestorSeries]
  cases d with
  | zero =>
      simp [actualCycleCount,actualPathCount,PowerSeries.coeff_zero_eq_constantCoeff]
  | succ d =>
      rw [PowerSeries.coeff_succ_X_mul,coeff_ancestorSeries]
      apply (eq_sub_iff_add_eq).mpr
      exact_mod_cast card_firstEntry_succ C d hpos hne hclosed

theorem firstEntry_coeff_identity (C : Finset (Multiset Nat)) (d : Nat)
    (hpos : ∀ p ∈ C, DenominatorDynamics.Positive p) (hne : ∀ p ∈ C, p ≠ 0)
    (hclosed : ∀ p ∈ C, forward p ∈ C) :
    PowerSeries.coeff d ((1-PowerSeries.X)*∑ p ∈ C, actualPathSeries p)=
      ((firstEntry C d).card : ℚ) := by
  rw [← ancestorSeries_eq_sum,← firstEntrySeries_eq C hpos hne hclosed,
    coeff_firstEntrySeries]

end

end DenominatorFinite
end

-- ===== from sc/lean/Conjectures/DenominatorLimit.lean =====
section
namespace DenominatorForest

open DenominatorFinite

theorem cycle_count_stabilizes (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hprim : RotationsDistinct word) (n k : Nat) (hp : 0 < word.length) (hk : 0 < k)
    (hperiod : word.length+1 ≤ word.length*k) (hdepth : 3*n+5 ≤ word.length*k) :
    actualCycleCount (cycleSet word k) n=
      ∑ q ∈ Finset.range word.length, pathCount n (wordRoot word hsmall q) := by
  unfold actualCycleCount cycleSet
  rw [Finset.sum_image (cycleList_injective word hsmall hprim k hperiod)]
  apply Finset.sum_congr rfl
  intro q hq
  exact cycleList_pathCount word hsmall n k q hp hk (Finset.mem_range.mp hq) hdepth

theorem ancestor_coeff_stabilizes (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hprim : RotationsDistinct word) (n k : Nat) (hp : 0 < word.length) (hk : 0 < k)
    (hperiod : word.length+1 ≤ word.length*k) (hdepth : 3*n+5 ≤ word.length*k) :
    PowerSeries.coeff n (ancestorSeries (cycleSet word k))=
      PowerSeries.coeff n (∑ q ∈ Finset.range word.length, series (wordRoot word hsmall q)) := by
  rw [ancestorSeries,PowerSeries.coeff_mk,
    cycle_count_stabilizes word hsmall hprim n k hp hk hperiod hdepth]
  simp only [map_sum,series_coeff,Nat.cast_sum]

/-- The limiting coefficient is the exact cardinality of a finite orbit level,
for every sufficiently large repetition. -/
theorem firstEntry_coeff_stabilizes (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hprim : RotationsDistinct word) (n k : Nat) (hp : 0 < word.length) (hk : 0 < k)
    (hperiod : word.length+1 ≤ word.length*k) (hdepth : 3*n+5 ≤ word.length*k) :
    ((firstEntry (cycleSet word k) n).card:ℚ)=PowerSeries.coeff n (wordSeries word hsmall) := by
  have hL : 2 ≤ word.length*k := by omega
  have hseries := firstEntrySeries_eq (cycleSet word k)
    (cycleSet_positive word hsmall k hp hk)
    (cycleSet_nonempty_parts word k hL)
    (cycleSet_forward word hsmall k hp hk hL)
  have he : PowerSeries.coeff n (firstEntrySeries (cycleSet word k))=
      PowerSeries.coeff n (wordSeries word hsmall) := by
    rw [hseries,wordSeries]
    have hc : ∀ m ≤ n, PowerSeries.coeff m (ancestorSeries (cycleSet word k))=
        PowerSeries.coeff m (∑ q ∈ Finset.range word.length, series (wordRoot word hsmall q)) := by
      intro m hm
      exact ancestor_coeff_stabilizes word hsmall hprim m k hp hk hperiod (by omega)
    cases n with
    | zero =>
      simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_zero_X_mul,sub_zero]
      exact hc 0 le_rfl
    | succ n =>
      simp only [sub_mul,one_mul,map_sub,PowerSeries.coeff_succ_X_mul]
      rw [hc (n+1) le_rfl,hc n (by omega)]
  simpa only [firstEntrySeries,PowerSeries.coeff_mk] using he

theorem wordSeries_level_limit (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (hprim : RotationsDistinct word) (hp : 0 < word.length) :
    ∀ n, ∃ K, ∀ k, K ≤ k →
      ((firstEntry (cycleSet word k) n).card:ℚ)=PowerSeries.coeff n (wordSeries word hsmall) := by
  intro n
  refine ⟨3*n+word.length+6,?_⟩
  intro k hk
  have hkL : k ≤ word.length*k := by
    calc
      k=1*k := by omega
      _ ≤ word.length*k := Nat.mul_le_mul_right k (by omega)
  exact firstEntry_coeff_stabilizes word hsmall hprim n k hp (by omega) (by omega) (by omega)

theorem primary_level_stabilizes (n k : Nat) (hk : n+2 ≤ k) :
    ((firstEntry (cycleSet primaryWord k) n).card:ℚ)=PowerSeries.coeff n primarySeries := by
  apply firstEntry_coeff_stabilizes primaryWord primary_small primary_rotations_distinct n k
  · decide
  · omega
  · change 11 ≤ 10*k
    omega
  · change 3*n+5 ≤ 10*k
    omega

theorem dual_level_stabilizes (n k : Nat) (hk : n+2 ≤ k) :
    ((firstEntry (cycleSet dualWord k) n).card:ℚ)=PowerSeries.coeff n dualSeries := by
  apply firstEntry_coeff_stabilizes dualWord dual_small dual_rotations_distinct n k
  · decide
  · omega
  · change 11 ≤ 10*k
    omega
  · change 3*n+5 ≤ 10*k
    omega

/-- Coefficientwise stabilization of exact first-entry levels in the finite
orbits associated with repeated copies of the word. -/
def IsOrbitLevelLimit (word : List Nat) (H : PowerSeries ℚ) : Prop :=
  ∀ n, ∃ K, ∀ k, K ≤ k →
    ((firstEntry (cycleSet word k) n).card:ℚ)=PowerSeries.coeff n H

theorem orbitLevelLimit_unique (word : List Nat) (H G : PowerSeries ℚ)
    (hH : IsOrbitLevelLimit word H) (hG : IsOrbitLevelLimit word G) : H=G := by
  ext n
  obtain ⟨K,hK⟩ := hH n
  obtain ⟨L,hL⟩ := hG n
  exact (hK (max K L) (le_max_left _ _)).symm.trans (hL (max K L) (le_max_right _ _))

theorem primary_level_limit : IsOrbitLevelLimit primaryWord primarySeries := by
  intro n
  exact ⟨n+2,fun k hk => primary_level_stabilizes n k hk⟩

theorem dual_level_limit : IsOrbitLevelLimit dualWord dualSeries := by
  intro n
  exact ⟨n+2,fun k hk => dual_level_stabilizes n k hk⟩

theorem levels_preserve_mass (word : List Nat) (hsmall : ∀ i, word.getD i 0 ≤ 1)
    (k n : Nat) (hp : 0 < word.length) (hk : 0 < k) (hL : 2 ≤ word.length*k) :
    ∀ p ∈ firstEntry (cycleSet word k) n,
      p.sum=(cycleList word k 0:Multiset Nat).sum :=
  firstEntry_preserve_mass (cycleSet word k) n _ (cycleSet_mass word hsmall k hp hk hL)
    (cycleSet_positive word hsmall k hp hk) (cycleSet_nonempty_parts word k hL)
    (cycleSet_forward word hsmall k hp hk hL)

end DenominatorForest
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData00.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem dead_000 : deadPoly [] 0 =
    (1 : ℚ[X]) := by
  simp

theorem dead_001 : deadPoly [] 1 =
    (1 : ℚ[X]) := by
  simp

theorem dead_002 : deadPoly [] 2 =
    (1 : ℚ[X]) := by
  simp

theorem dead_003 : deadPoly [] 3 =
    (1 : ℚ[X]) := by
  simp

theorem dead_004 : deadPoly [] 5 =
    (1 : ℚ[X]) := by
  simp

theorem dead_005 : deadPoly [] 6 =
    (1 : ℚ[X]) := by
  simp

theorem dead_006 : deadPoly [] 7 =
    (1 : ℚ[X]) := by
  simp

theorem dead_007 : deadPoly [1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [1] 0
  have hc : headChoices [1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_000] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_008 : deadPoly [1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [1] 1
  have hc : headChoices [1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_000] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_009 : deadPoly [1] 2 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1] 2
  have hc : headChoices [1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_010 : deadPoly [1] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1] 4
  have hc : headChoices [1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_011 : deadPoly [1] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1] 5
  have hc : headChoices [1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_012 : deadPoly [1] 6 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1] 6
  have hc : headChoices [1] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_013 : deadPoly [2] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [2] (-1)
  have hc : headChoices [2] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_001] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_014 : deadPoly [2] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [2] 1
  have hc : headChoices [2] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_001] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_015 : deadPoly [2] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [2] 2
  have hc : headChoices [2] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_001] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_016 : deadPoly [2] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2] 4
  have hc : headChoices [2] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_017 : deadPoly [2] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2] 5
  have hc : headChoices [2] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_018 : deadPoly [2] 6 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2] 6
  have hc : headChoices [2] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_019 : deadPoly [3] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [3] (-1)
  have hc : headChoices [3] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_002] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_020 : deadPoly [3] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [3] 0
  have hc : headChoices [3] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_002] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_021 : deadPoly [3] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [3] 4
  have hc : headChoices [3] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_022 : deadPoly [3] 6 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [3] 6
  have hc : headChoices [3] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_023 : deadPoly [4] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4] (-1)
  have hc : headChoices [4] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_003] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_024 : deadPoly [4] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4] 0
  have hc : headChoices [4] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_003] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_025 : deadPoly [4] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [4] 5
  have hc : headChoices [4] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_026 : deadPoly [4] 6 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [4] 6
  have hc : headChoices [4] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_027 : deadPoly [6] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6] (-1)
  have hc : headChoices [6] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_028 : deadPoly [6] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6] 0
  have hc : headChoices [6] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_029 : deadPoly [6] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6] 1
  have hc : headChoices [6] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_030 : deadPoly [6] 6 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6] 6
  have hc : headChoices [6] 6 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_031 : deadPoly [7] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7] (-1)
  have hc : headChoices [7] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData01.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem dead_032 : deadPoly [7] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7] 0
  have hc : headChoices [7] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_033 : deadPoly [7] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7] 2
  have hc : headChoices [7] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_034 : deadPoly [7] 6 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7] 6
  have hc : headChoices [7] 6 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_035 : deadPoly [8] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [8] (-1)
  have hc : headChoices [8] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_036 : deadPoly [8] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [8] 0
  have hc : headChoices [8] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_037 : deadPoly [8] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [8] 1
  have hc : headChoices [8] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_038 : deadPoly [8] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [8] 2
  have hc : headChoices [8] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_039 : deadPoly [8] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [8] 4
  have hc : headChoices [8] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_040 : deadPoly [8] 5 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [8] 5
  have hc : headChoices [8] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_041 : deadPoly [1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [1,1] (-1)
  have hc : headChoices [1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_007, dead_013] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_042 : deadPoly [1,1] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [1,1] 0
  have hc : headChoices [1,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_007, dead_013] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_043 : deadPoly [1,1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [1,1] 1
  have hc : headChoices [1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_007] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_044 : deadPoly [1,1] 3 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,1] 3
  have hc : headChoices [1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_045 : deadPoly [1,1] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,1] 4
  have hc : headChoices [1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_046 : deadPoly [1,1] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,1] 5
  have hc : headChoices [1,1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_047 : deadPoly [2,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [2,1] (-1)
  have hc : headChoices [2,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_008, dead_019] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_048 : deadPoly [2,1] 3 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2,1] 3
  have hc : headChoices [2,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_049 : deadPoly [2,1] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2,1] 5
  have hc : headChoices [2,1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_050 : deadPoly [2,2] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [2,2] (-2)
  have hc : headChoices [2,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_014, dead_020] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_051 : deadPoly [2,2] 3 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2,2] 3
  have hc : headChoices [2,2] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_052 : deadPoly [2,2] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2,2] 5
  have hc : headChoices [2,2] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_053 : deadPoly [3,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [3,1] (-1)
  have hc : headChoices [3,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_009, dead_023] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_054 : deadPoly [3,1] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [3,1] 4
  have hc : headChoices [3,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_055 : deadPoly [3,1] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [3,1] 5
  have hc : headChoices [3,1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_056 : deadPoly [3,2] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [3,2] (-2)
  have hc : headChoices [3,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_015, dead_024] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_057 : deadPoly [3,2] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [3,2] 4
  have hc : headChoices [3,2] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_058 : deadPoly [3,2] 5 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [3,2] 5
  have hc : headChoices [3,2] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_059 : deadPoly [5,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [5,1] (-1)
  have hc : headChoices [5,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_010, dead_027] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_060 : deadPoly [5,1] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [5,1] 0
  have hc : headChoices [5,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_010, dead_027] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_061 : deadPoly [5,1] 5 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,1] 5
  have hc : headChoices [5,1] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_010] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_062 : deadPoly [5,2] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [5,2] (-2)
  have hc : headChoices [5,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_016, dead_028] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_063 : deadPoly [5,2] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [5,2] 0
  have hc : headChoices [5,2] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_016, dead_028] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData02.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem dead_064 : deadPoly [5,2] 5 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,2] 5
  have hc : headChoices [5,2] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_016] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_065 : deadPoly [5,3] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [5,3] (-2)
  have hc : headChoices [5,3] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_021, dead_029] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_066 : deadPoly [5,3] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [5,3] (-1)
  have hc : headChoices [5,3] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_021, dead_029] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_067 : deadPoly [5,3] 5 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,3] 5
  have hc : headChoices [5,3] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_021] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_068 : deadPoly [6,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [6,1] (-1)
  have hc : headChoices [6,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_011, dead_031] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_069 : deadPoly [6,1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,1] 1
  have hc : headChoices [6,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_011] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_070 : deadPoly [6,1] 5 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,1] 5
  have hc : headChoices [6,1] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_011] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_071 : deadPoly [6,2] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [6,2] (-2)
  have hc : headChoices [6,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_017, dead_032] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_072 : deadPoly [6,2] 1 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [6,2] 1
  have hc : headChoices [6,2] 1 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_017, dead_032] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_073 : deadPoly [6,2] 5 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,2] 5
  have hc : headChoices [6,2] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_017] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_074 : deadPoly [6,4] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [6,4] (-2)
  have hc : headChoices [6,4] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_025, dead_033] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_075 : deadPoly [6,4] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [6,4] (-1)
  have hc : headChoices [6,4] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_025, dead_033] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_076 : deadPoly [6,4] 5 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,4] 5
  have hc : headChoices [6,4] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_025] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_077 : deadPoly [7,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,1] (-1)
  have hc : headChoices [7,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_012, dead_035] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_078 : deadPoly [7,1] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,1] 0
  have hc : headChoices [7,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_012, dead_035] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_079 : deadPoly [7,1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7,1] 1
  have hc : headChoices [7,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_012] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_080 : deadPoly [7,1] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7,1] 3
  have hc : headChoices [7,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_012] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_081 : deadPoly [7,1] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7,1] 4
  have hc : headChoices [7,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_012] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_082 : deadPoly [7,2] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,2] (-2)
  have hc : headChoices [7,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_018, dead_036] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_083 : deadPoly [7,2] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,2] 0
  have hc : headChoices [7,2] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_018, dead_036] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_084 : deadPoly [7,2] 1 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,2] 1
  have hc : headChoices [7,2] 1 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_018, dead_036] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_085 : deadPoly [7,2] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7,2] 3
  have hc : headChoices [7,2] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_018] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_086 : deadPoly [7,2] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7,2] 4
  have hc : headChoices [7,2] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_018] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_087 : deadPoly [7,3] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,3] (-2)
  have hc : headChoices [7,3] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_022, dead_037] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_088 : deadPoly [7,3] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,3] (-1)
  have hc : headChoices [7,3] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_022, dead_037] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_089 : deadPoly [7,3] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7,3] 3
  have hc : headChoices [7,3] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_022] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_090 : deadPoly [7,4] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,4] (-2)
  have hc : headChoices [7,4] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_026, dead_038] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_091 : deadPoly [7,4] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,4] (-1)
  have hc : headChoices [7,4] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_026, dead_038] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_092 : deadPoly [7,4] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [7,4] 4
  have hc : headChoices [7,4] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_026] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_093 : deadPoly [7,6] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,6] (-2)
  have hc : headChoices [7,6] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_030, dead_039] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_094 : deadPoly [7,6] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,6] (-1)
  have hc : headChoices [7,6] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_030, dead_039] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_095 : deadPoly [7,6] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,6] 0
  have hc : headChoices [7,6] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_030, dead_039] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData03.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem dead_096 : deadPoly [7,7] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,7] (-2)
  have hc : headChoices [7,7] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_034, dead_040] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_097 : deadPoly [7,7] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,7] (-1)
  have hc : headChoices [7,7] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_034, dead_040] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_098 : deadPoly [7,7] 1 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [7,7] 1
  have hc : headChoices [7,7] 1 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_034, dead_040] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_099 : deadPoly [0,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [0,1,1] 0
  have hc : headChoices [0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_041] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_100 : deadPoly [0,1,1] 3 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [0,1,1] 3
  have hc : headChoices [0,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_101 : deadPoly [0,1,1] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [0,1,1] 4
  have hc : headChoices [0,1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_102 : deadPoly [1,1,1] (-1) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (6 : ℚ[X])*X^2 + (6 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [1,1,1] (-1)
  have hc : headChoices [1,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_042, dead_047, dead_050] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_103 : deadPoly [1,1,1] 2 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,1,1] 2
  have hc : headChoices [1,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_104 : deadPoly [1,1,1] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,1,1] 4
  have hc : headChoices [1,1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_105 : deadPoly [2,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (5 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [2,1,1] (-2)
  have hc : headChoices [2,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_043, dead_053, dead_056] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_106 : deadPoly [2,1,1] 3 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2,1,1] 3
  have hc : headChoices [2,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_107 : deadPoly [2,1,1] 4 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [2,1,1] 4
  have hc : headChoices [2,1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_108 : deadPoly [4,1,1] (-1) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [4,1,1] (-1)
  have hc : headChoices [4,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_044, dead_059, dead_062] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_109 : deadPoly [4,1,1] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4,1,1] 4
  have hc : headChoices [4,1,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_044] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_110 : deadPoly [4,2,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [4,2,1] (-2)
  have hc : headChoices [4,2,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_048, dead_060, dead_065] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_111 : deadPoly [4,2,1] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4,2,1] 4
  have hc : headChoices [4,2,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_048] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_112 : deadPoly [4,2,2] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [4,2,2] (-3)
  have hc : headChoices [4,2,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_051, dead_063, dead_066] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_113 : deadPoly [4,2,2] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4,2,2] 4
  have hc : headChoices [4,2,2] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_051] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_114 : deadPoly [5,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [5,1,1] (-2)
  have hc : headChoices [5,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_045, dead_068, dead_071] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_115 : deadPoly [5,1,1] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [5,1,1] 0
  have hc : headChoices [5,1,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_045, dead_068] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_116 : deadPoly [5,1,1] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,1,1] 4
  have hc : headChoices [5,1,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_045] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_117 : deadPoly [5,3,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [5,3,1] (-2)
  have hc : headChoices [5,3,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_054, dead_069, dead_074] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_118 : deadPoly [5,3,1] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,3,1] 4
  have hc : headChoices [5,3,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_054] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_119 : deadPoly [5,3,2] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [5,3,2] (-3)
  have hc : headChoices [5,3,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_057, dead_072, dead_075] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_120 : deadPoly [5,3,2] 4 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,3,2] 4
  have hc : headChoices [5,3,2] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_057] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_121 : deadPoly [6,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,1,1] (-2)
  have hc : headChoices [6,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_046, dead_077, dead_082] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_122 : deadPoly [6,1,1] (-1) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,1,1] (-1)
  have hc : headChoices [6,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_046, dead_077, dead_082] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_123 : deadPoly [6,1,1] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,1,1] 0
  have hc : headChoices [6,1,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_046, dead_077] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_124 : deadPoly [6,1,1] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,1,1] 2
  have hc : headChoices [6,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_046] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_125 : deadPoly [6,1,1] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,1,1] 3
  have hc : headChoices [6,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_046] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_126 : deadPoly [6,2,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,2,1] (-2)
  have hc : headChoices [6,2,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_049, dead_078, dead_087] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_127 : deadPoly [6,2,1] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,2,1] 2
  have hc : headChoices [6,2,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_049] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData04.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem dead_128 : deadPoly [6,2,2] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,2,2] (-3)
  have hc : headChoices [6,2,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_052, dead_083, dead_088] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_129 : deadPoly [6,2,2] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,2,2] 2
  have hc : headChoices [6,2,2] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_052] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_130 : deadPoly [6,3,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,3,1] (-2)
  have hc : headChoices [6,3,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_055, dead_079, dead_090] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_131 : deadPoly [6,3,1] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,3,1] 3
  have hc : headChoices [6,3,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_055] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_132 : deadPoly [6,3,2] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,3,2] (-3)
  have hc : headChoices [6,3,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_058, dead_084, dead_091] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_133 : deadPoly [6,3,2] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [6,3,2] 3
  have hc : headChoices [6,3,2] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_058] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_134 : deadPoly [6,5,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,5,1] (-2)
  have hc : headChoices [6,5,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_061, dead_080, dead_093] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_135 : deadPoly [6,5,1] (-1) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,5,1] (-1)
  have hc : headChoices [6,5,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_061, dead_080, dead_093] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_136 : deadPoly [6,5,2] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,5,2] (-3)
  have hc : headChoices [6,5,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_064, dead_085, dead_094] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_137 : deadPoly [6,5,2] (-1) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,5,2] (-1)
  have hc : headChoices [6,5,2] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_064, dead_085, dead_094] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_138 : deadPoly [6,5,3] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,5,3] (-3)
  have hc : headChoices [6,5,3] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_067, dead_089, dead_095] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_139 : deadPoly [6,5,3] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,5,3] (-2)
  have hc : headChoices [6,5,3] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_067, dead_089, dead_095] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_140 : deadPoly [6,6,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,6,1] (-2)
  have hc : headChoices [6,6,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_070, dead_081, dead_096] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_141 : deadPoly [6,6,1] 0 =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 := by
  have h := deadPoly_eq [6,6,1] 0
  have hc : headChoices [6,6,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_070, dead_081] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_142 : deadPoly [6,6,2] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,6,2] (-3)
  have hc : headChoices [6,6,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_073, dead_086, dead_097] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_143 : deadPoly [6,6,2] 0 =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,6,2] 0
  have hc : headChoices [6,6,2] 0 = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_073, dead_086, dead_097] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_144 : deadPoly [6,6,4] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,6,4] (-3)
  have hc : headChoices [6,6,4] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_076, dead_092, dead_098] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_145 : deadPoly [6,6,4] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := deadPoly_eq [6,6,4] (-2)
  have hc : headChoices [6,6,4] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_076, dead_092, dead_098] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_146 : deadPoly [0,1,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (6 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [0,1,1,1] 0
  have hc : headChoices [0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_102] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_147 : deadPoly [0,1,1,1] 1 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [0,1,1,1] 1
  have hc : headChoices [0,1,1,1] 1 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_148 : deadPoly [0,1,1,1] 3 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [0,1,1,1] 3
  have hc : headChoices [0,1,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_149 : deadPoly [1,0,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (7 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [1,0,1,1] (-1)
  have hc : headChoices [1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_099, dead_105] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_150 : deadPoly [1,0,1,1] 2 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,0,1,1] 2
  have hc : headChoices [1,0,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_151 : deadPoly [1,0,1,1] 3 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,0,1,1] 3
  have hc : headChoices [1,0,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_152 : deadPoly [3,1,1,1] (-2) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (9 : ℚ[X])*X^2 + (12 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [3,1,1,1] (-2)
  have hc : headChoices [3,1,1,1] (-2) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_103, dead_108, dead_110, dead_112] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_153 : deadPoly [3,1,1,1] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [3,1,1,1] 3
  have hc : headChoices [3,1,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_103] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_154 : deadPoly [4,0,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [4,0,1,1] (-1)
  have hc : headChoices [4,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_100, dead_114] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_155 : deadPoly [4,0,1,1] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4,0,1,1] 3
  have hc : headChoices [4,0,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_100] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_156 : deadPoly [4,2,1,1] (-3) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (8 : ℚ[X])*X^2 + (9 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [4,2,1,1] (-3)
  have hc : headChoices [4,2,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_106, dead_115, dead_117, dead_119] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_157 : deadPoly [4,2,1,1] 3 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4,2,1,1] 3
  have hc : headChoices [4,2,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_106] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_158 : deadPoly [5,0,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,0,1,1] (-1)
  have hc : headChoices [5,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_101, dead_121] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_159 : deadPoly [5,0,1,1] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,0,1,1] 2
  have hc : headChoices [5,0,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_101] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData05.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem dead_160 : deadPoly [5,1,1,1] (-2) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (9 : ℚ[X])*X^2 + (12 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,1,1,1] (-2)
  have hc : headChoices [5,1,1,1] (-2) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_104, dead_122, dead_126, dead_128] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_161 : deadPoly [5,1,1,1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,1,1,1] 1
  have hc : headChoices [5,1,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_104] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_162 : deadPoly [5,2,1,1] (-3) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (8 : ℚ[X])*X^2 + (9 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,2,1,1] (-3)
  have hc : headChoices [5,2,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_107, dead_123, dead_130, dead_132] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_163 : deadPoly [5,2,1,1] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [5,2,1,1] 2
  have hc : headChoices [5,2,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_107] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_164 : deadPoly [5,4,1,1] (-2) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (8 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,4,1,1] (-2)
  have hc : headChoices [5,4,1,1] (-2) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_109, dead_124, dead_134, dead_136] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_165 : deadPoly [5,4,2,1] (-3) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (8 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,4,2,1] (-3)
  have hc : headChoices [5,4,2,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_111, dead_127, dead_135, dead_138] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_166 : deadPoly [5,4,2,2] (-4) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (8 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,4,2,2] (-4)
  have hc : headChoices [5,4,2,2] (-4) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_113, dead_129, dead_137, dead_139] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_167 : deadPoly [5,5,1,1] (-3) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (8 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,5,1,1] (-3)
  have hc : headChoices [5,5,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_116, dead_125, dead_140, dead_142] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_168 : deadPoly [5,5,1,1] (-1) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (5 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,5,1,1] (-1)
  have hc : headChoices [5,5,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_116, dead_125, dead_140] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_169 : deadPoly [5,5,3,1] (-3) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (7 : ℚ[X])*X^2 + (6 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,5,3,1] (-3)
  have hc : headChoices [5,5,3,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_118, dead_131, dead_141, dead_144] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_170 : deadPoly [5,5,3,2] (-4) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (8 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := deadPoly_eq [5,5,3,2] (-4)
  have hc : headChoices [5,5,3,2] (-4) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_120, dead_133, dead_143, dead_145] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_171 : deadPoly [0,1,0,1,1] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (7 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [0,1,0,1,1] (-1)
  have hc : headChoices [0,1,0,1,1] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_149] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_172 : deadPoly [0,1,0,1,1] 1 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [0,1,0,1,1] 1
  have hc : headChoices [0,1,0,1,1] 1 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_173 : deadPoly [0,1,0,1,1] 2 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [0,1,0,1,1] 2
  have hc : headChoices [0,1,0,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_174 : deadPoly [1,0,1,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [1,0,1,1,1] 0
  have hc : headChoices [1,0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_146] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_175 : deadPoly [1,0,1,1,1] 2 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [1,0,1,1,1] 2
  have hc : headChoices [1,0,1,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_176 : deadPoly [2,0,1,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (9 : ℚ[X])*X^3 + (12 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [2,0,1,1,1] (-1)
  have hc : headChoices [2,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_147, dead_152] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_177 : deadPoly [2,0,1,1,1] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [2,0,1,1,1] 2
  have hc : headChoices [2,0,1,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_147] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_178 : deadPoly [3,1,0,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (6 : ℚ[X])*X^2 + (11 : ℚ[X])*X^3 + (13 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [3,1,0,1,1] (-2)
  have hc : headChoices [3,1,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_150, dead_154, dead_156] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_179 : deadPoly [3,1,0,1,1] 2 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [3,1,0,1,1] 2
  have hc : headChoices [3,1,0,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_150] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_180 : deadPoly [4,0,1,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (9 : ℚ[X])*X^3 + (12 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [4,0,1,1,1] (-1)
  have hc : headChoices [4,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_148, dead_160] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_181 : deadPoly [4,0,1,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4,0,1,1,1] 0
  have hc : headChoices [4,0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_148] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_182 : deadPoly [4,1,0,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (6 : ℚ[X])*X^2 + (11 : ℚ[X])*X^3 + (13 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [4,1,0,1,1] (-2)
  have hc : headChoices [4,1,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_151, dead_158, dead_162] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_183 : deadPoly [4,1,0,1,1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [4,1,0,1,1] 1
  have hc : headChoices [4,1,0,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_151] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_184 : deadPoly [4,3,1,1,1] (-3) =
    (1 : ℚ[X]) + (5 : ℚ[X])*X^1 + (14 : ℚ[X])*X^2 + (24 : ℚ[X])*X^3 + (24 : ℚ[X])*X^4 + (12 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [4,3,1,1,1] (-3)
  have hc : headChoices [4,3,1,1,1] (-3) = {0,1,2,3,4} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_153, dead_161, dead_164, dead_165, dead_166] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_185 : deadPoly [4,4,0,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (6 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (8 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [4,4,0,1,1] (-2)
  have hc : headChoices [4,4,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_155, dead_159, dead_167] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_186 : deadPoly [4,4,2,1,1] (-4) =
    (1 : ℚ[X]) + (5 : ℚ[X])*X^1 + (13 : ℚ[X])*X^2 + (20 : ℚ[X])*X^3 + (18 : ℚ[X])*X^4 + (8 : ℚ[X])*X^5 := by
  have h := deadPoly_eq [4,4,2,1,1] (-4)
  have hc : headChoices [4,4,2,1,1] (-4) = {0,1,2,3,4} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_157, dead_163, dead_168, dead_169, dead_170] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_187 : deadPoly [0,0,1,0,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 + (7 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [0,0,1,0,1,1] 0
  have hc : headChoices [0,0,1,0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_171] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_188 : deadPoly [0,0,1,0,1,1] 1 =
    (1 : ℚ[X]) := by
  have h := deadPoly_eq [0,0,1,0,1,1] 1
  have hc : headChoices [0,0,1,0,1,1] 1 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_189 : deadPoly [1,1,0,1,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (5 : ℚ[X])*X^3 + (12 : ℚ[X])*X^4 + (18 : ℚ[X])*X^5 + (12 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [1,1,0,1,1,1] (-1)
  have hc : headChoices [1,1,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_174, dead_176] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_190 : deadPoly [1,1,0,1,1,1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 + (3 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [1,1,0,1,1,1] 1
  have hc : headChoices [1,1,0,1,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_174] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_191 : deadPoly [2,0,1,0,1,1] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (6 : ℚ[X])*X^3 + (11 : ℚ[X])*X^4 + (13 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [2,0,1,0,1,1] (-2)
  have hc : headChoices [2,0,1,0,1,1] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_172, dead_178] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData06.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem dead_192 : deadPoly [2,0,1,0,1,1] 1 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [2,0,1,0,1,1] 1
  have hc : headChoices [2,0,1,0,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_172] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_193 : deadPoly [3,0,1,0,1,1] (-2) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (6 : ℚ[X])*X^3 + (11 : ℚ[X])*X^4 + (13 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [3,0,1,0,1,1] (-2)
  have hc : headChoices [3,0,1,0,1,1] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_173, dead_182] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_194 : deadPoly [3,0,1,0,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 := by
  have h := deadPoly_eq [3,0,1,0,1,1] 0
  have hc : headChoices [3,0,1,0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_173] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_195 : deadPoly [3,1,0,1,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (9 : ℚ[X])*X^4 + (12 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [3,1,0,1,1,1] (-1)
  have hc : headChoices [3,1,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_175, dead_180] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_196 : deadPoly [3,2,0,1,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (7 : ℚ[X])*X^2 + (14 : ℚ[X])*X^3 + (24 : ℚ[X])*X^4 + (24 : ℚ[X])*X^5 + (12 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [3,2,0,1,1,1] (-2)
  have hc : headChoices [3,2,0,1,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_177, dead_181, dead_184] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_197 : deadPoly [3,3,1,0,1,1] (-3) =
    (1 : ℚ[X]) + (4 : ℚ[X])*X^1 + (10 : ℚ[X])*X^2 + (19 : ℚ[X])*X^3 + (28 : ℚ[X])*X^4 + (26 : ℚ[X])*X^5 + (12 : ℚ[X])*X^6 := by
  have h := deadPoly_eq [3,3,1,0,1,1] (-3)
  have hc : headChoices [3,3,1,0,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_179, dead_183, dead_185, dead_186] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_198 : deadPoly [0,1,1,0,1,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (5 : ℚ[X])*X^4 + (12 : ℚ[X])*X^5 + (18 : ℚ[X])*X^6 + (12 : ℚ[X])*X^7 := by
  have h := deadPoly_eq [0,1,1,0,1,1,1] 0
  have hc : headChoices [0,1,1,0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_189] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_199 : deadPoly [1,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (8 : ℚ[X])*X^4 + (15 : ℚ[X])*X^5 + (20 : ℚ[X])*X^6 + (12 : ℚ[X])*X^7 := by
  have h := deadPoly_eq [1,0,0,1,0,1,1] (-1)
  have hc : headChoices [1,0,0,1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_187, dead_191] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_200 : deadPoly [1,0,0,1,0,1,1] 0 =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 + (7 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 := by
  have h := deadPoly_eq [1,0,0,1,0,1,1] 0
  have hc : headChoices [1,0,0,1,0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_187] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_201 : deadPoly [2,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 + (11 : ℚ[X])*X^5 + (13 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 := by
  have h := deadPoly_eq [2,0,0,1,0,1,1] (-1)
  have hc : headChoices [2,0,0,1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_188, dead_193] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_202 : deadPoly [2,1,1,0,1,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (6 : ℚ[X])*X^2 + (10 : ℚ[X])*X^3 + (19 : ℚ[X])*X^4 + (36 : ℚ[X])*X^5 + (42 : ℚ[X])*X^6 + (24 : ℚ[X])*X^7 := by
  have h := deadPoly_eq [2,1,1,0,1,1,1] (-2)
  have hc : headChoices [2,1,1,0,1,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_190, dead_195, dead_196] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_203 : deadPoly [2,2,0,1,0,1,1] (-3) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (6 : ℚ[X])*X^2 + (10 : ℚ[X])*X^3 + (19 : ℚ[X])*X^4 + (28 : ℚ[X])*X^5 + (26 : ℚ[X])*X^6 + (12 : ℚ[X])*X^7 := by
  have h := deadPoly_eq [2,2,0,1,0,1,1] (-3)
  have hc : headChoices [2,2,0,1,0,1,1] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_192, dead_194, dead_197] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_204 : deadPoly [0,1,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 + (8 : ℚ[X])*X^5 + (15 : ℚ[X])*X^6 + (20 : ℚ[X])*X^7 + (12 : ℚ[X])*X^8 := by
  have h := deadPoly_eq [0,1,0,0,1,0,1,1] (-1)
  have hc : headChoices [0,1,0,0,1,0,1,1] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_199] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_205 : deadPoly [1,0,1,1,0,1,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (13 : ℚ[X])*X^4 + (24 : ℚ[X])*X^5 + (48 : ℚ[X])*X^6 + (60 : ℚ[X])*X^7 + (36 : ℚ[X])*X^8 := by
  have h := deadPoly_eq [1,0,1,1,0,1,1,1] (-1)
  have hc : headChoices [1,0,1,1,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_198, dead_202] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_206 : deadPoly [1,1,0,0,1,0,1,1] (-2) =
    (1 : ℚ[X]) + (3 : ℚ[X])*X^1 + (6 : ℚ[X])*X^2 + (9 : ℚ[X])*X^3 + (14 : ℚ[X])*X^4 + (27 : ℚ[X])*X^5 + (43 : ℚ[X])*X^6 + (46 : ℚ[X])*X^7 + (24 : ℚ[X])*X^8 := by
  have h := deadPoly_eq [1,1,0,0,1,0,1,1] (-2)
  have hc : headChoices [1,1,0,0,1,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_200, dead_201, dead_203] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_207 : deadPoly [0,0,1,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (12 : ℚ[X])*X^4 + (18 : ℚ[X])*X^5 + (35 : ℚ[X])*X^6 + (58 : ℚ[X])*X^7 + (66 : ℚ[X])*X^8 + (36 : ℚ[X])*X^9 := by
  have h := deadPoly_eq [0,0,1,0,0,1,0,1,1] (-1)
  have hc : headChoices [0,0,1,0,0,1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_204, dead_206] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem dead_208 : deadPoly [0,1,0,1,1,0,1,1,1] (-1) =
    (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (8 : ℚ[X])*X^4 + (13 : ℚ[X])*X^5 + (24 : ℚ[X])*X^6 + (48 : ℚ[X])*X^7 + (60 : ℚ[X])*X^8 + (36 : ℚ[X])*X^9 := by
  have h := deadPoly_eq [0,1,0,1,1,0,1,1,1] (-1)
  have hc : headChoices [0,1,0,1,1,0,1,1,1] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, dead_205] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_000 : prefixSecond [] 0 =
    (1 : ℚ[X])*X^1 := by
  norm_num

theorem second_001 : prefixSecond [] 1 =
    (0 : ℚ[X]) := by
  norm_num

theorem second_002 : prefixSecond [] 2 =
    (0 : ℚ[X]) := by
  norm_num

theorem second_003 : prefixSecond [] 3 =
    (0 : ℚ[X]) := by
  norm_num

theorem second_004 : prefixSecond [] 5 =
    (0 : ℚ[X]) := by
  norm_num

theorem second_005 : prefixSecond [] 6 =
    (0 : ℚ[X]) := by
  norm_num

theorem second_006 : prefixSecond [] 7 =
    (0 : ℚ[X]) := by
  norm_num

theorem second_007 : prefixSecond [1] 0 =
    (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [1] 0
  have hc : headChoices [1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_000] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_008 : prefixSecond [1] 1 =
    (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [1] 1
  have hc : headChoices [1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_000] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_009 : prefixSecond [1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1] 2
  have hc : headChoices [1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_010 : prefixSecond [1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1] 4
  have hc : headChoices [1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_011 : prefixSecond [1] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1] 5
  have hc : headChoices [1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_012 : prefixSecond [1] 6 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1] 6
  have hc : headChoices [1] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_013 : prefixSecond [2] (-1) =
    (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [2] (-1)
  have hc : headChoices [2] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_013, second_001] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_014 : prefixSecond [2] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2] 1
  have hc : headChoices [2] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_001] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData07.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem second_015 : prefixSecond [2] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2] 2
  have hc : headChoices [2] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_001] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_016 : prefixSecond [2] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2] 4
  have hc : headChoices [2] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_017 : prefixSecond [2] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2] 5
  have hc : headChoices [2] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_018 : prefixSecond [2] 6 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2] 6
  have hc : headChoices [2] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_019 : prefixSecond [3] (-1) =
    (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [3] (-1)
  have hc : headChoices [3] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_019, second_002] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_020 : prefixSecond [3] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3] 0
  have hc : headChoices [3] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_002] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_021 : prefixSecond [3] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3] 4
  have hc : headChoices [3] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_022 : prefixSecond [3] 6 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3] 6
  have hc : headChoices [3] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_023 : prefixSecond [4] (-1) =
    (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [4] (-1)
  have hc : headChoices [4] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_023, second_003] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_024 : prefixSecond [4] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4] 0
  have hc : headChoices [4] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_003] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_025 : prefixSecond [4] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4] 5
  have hc : headChoices [4] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_026 : prefixSecond [4] 6 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4] 6
  have hc : headChoices [4] 6 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_027 : prefixSecond [6] (-1) =
    (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [6] (-1)
  have hc : headChoices [6] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_027, second_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_028 : prefixSecond [6] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6] 0
  have hc : headChoices [6] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_029 : prefixSecond [6] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6] 1
  have hc : headChoices [6] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_030 : prefixSecond [6] 6 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6] 6
  have hc : headChoices [6] 6 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_004] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_031 : prefixSecond [7] (-1) =
    (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [7] (-1)
  have hc : headChoices [7] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_031, second_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_032 : prefixSecond [7] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7] 0
  have hc : headChoices [7] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_033 : prefixSecond [7] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7] 2
  have hc : headChoices [7] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_034 : prefixSecond [7] 6 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7] 6
  have hc : headChoices [7] 6 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_005] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_035 : prefixSecond [8] (-1) =
    (1 : ℚ[X])*X^1 + (1 : ℚ[X])*X^2 := by
  have h := prefixSecond_eq [8] (-1)
  have hc : headChoices [8] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_035, second_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_036 : prefixSecond [8] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [8] 0
  have hc : headChoices [8] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_037 : prefixSecond [8] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [8] 1
  have hc : headChoices [8] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_038 : prefixSecond [8] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [8] 2
  have hc : headChoices [8] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_039 : prefixSecond [8] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [8] 4
  have hc : headChoices [8] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_040 : prefixSecond [8] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [8] 5
  have hc : headChoices [8] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_006] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_041 : prefixSecond [1,1] (-1) =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [1,1] (-1)
  have hc : headChoices [1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_007, second_013] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_042 : prefixSecond [1,1] 0 =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [1,1] 0
  have hc : headChoices [1,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_007, second_013] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_043 : prefixSecond [1,1] 1 =
    (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [1,1] 1
  have hc : headChoices [1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_007] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_044 : prefixSecond [1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,1] 3
  have hc : headChoices [1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_045 : prefixSecond [1,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,1] 4
  have hc : headChoices [1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_046 : prefixSecond [1,1] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,1] 5
  have hc : headChoices [1,1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData08.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem second_047 : prefixSecond [2,1] (-1) =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [2,1] (-1)
  have hc : headChoices [2,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_008, second_019] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_048 : prefixSecond [2,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,1] 3
  have hc : headChoices [2,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_049 : prefixSecond [2,1] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,1] 5
  have hc : headChoices [2,1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_050 : prefixSecond [2,2] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [2,2] (-2)
  have hc : headChoices [2,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_050, second_014, second_020] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_051 : prefixSecond [2,2] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,2] 3
  have hc : headChoices [2,2] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_052 : prefixSecond [2,2] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,2] 5
  have hc : headChoices [2,2] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_053 : prefixSecond [3,1] (-1) =
    (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [3,1] (-1)
  have hc : headChoices [3,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_009, second_023] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_054 : prefixSecond [3,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3,1] 4
  have hc : headChoices [3,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_055 : prefixSecond [3,1] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3,1] 5
  have hc : headChoices [3,1] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_056 : prefixSecond [3,2] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [3,2] (-2)
  have hc : headChoices [3,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_056, second_015, second_024] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_057 : prefixSecond [3,2] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3,2] 4
  have hc : headChoices [3,2] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_058 : prefixSecond [3,2] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3,2] 5
  have hc : headChoices [3,2] 5 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_059 : prefixSecond [5,1] (-1) =
    (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [5,1] (-1)
  have hc : headChoices [5,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_010, second_027] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_060 : prefixSecond [5,1] 0 =
    (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [5,1] 0
  have hc : headChoices [5,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_010, second_027] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_061 : prefixSecond [5,1] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,1] 5
  have hc : headChoices [5,1] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_010] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_062 : prefixSecond [5,2] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [5,2] (-2)
  have hc : headChoices [5,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_062, second_016, second_028] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_063 : prefixSecond [5,2] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,2] 0
  have hc : headChoices [5,2] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_016, second_028] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_064 : prefixSecond [5,2] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,2] 5
  have hc : headChoices [5,2] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_016] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_065 : prefixSecond [5,3] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [5,3] (-2)
  have hc : headChoices [5,3] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_065, second_021, second_029] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_066 : prefixSecond [5,3] (-1) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,3] (-1)
  have hc : headChoices [5,3] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_021, second_029] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_067 : prefixSecond [5,3] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,3] 5
  have hc : headChoices [5,3] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_021] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_068 : prefixSecond [6,1] (-1) =
    (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [6,1] (-1)
  have hc : headChoices [6,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_011, second_031] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_069 : prefixSecond [6,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,1] 1
  have hc : headChoices [6,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_011] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_070 : prefixSecond [6,1] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,1] 5
  have hc : headChoices [6,1] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_011] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_071 : prefixSecond [6,2] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [6,2] (-2)
  have hc : headChoices [6,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_071, second_017, second_032] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_072 : prefixSecond [6,2] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,2] 1
  have hc : headChoices [6,2] 1 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_017, second_032] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_073 : prefixSecond [6,2] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,2] 5
  have hc : headChoices [6,2] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_017] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_074 : prefixSecond [6,4] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [6,4] (-2)
  have hc : headChoices [6,4] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_074, second_025, second_033] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_075 : prefixSecond [6,4] (-1) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,4] (-1)
  have hc : headChoices [6,4] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_025, second_033] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_076 : prefixSecond [6,4] 5 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,4] 5
  have hc : headChoices [6,4] 5 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_025] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_077 : prefixSecond [7,1] (-1) =
    (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [7,1] (-1)
  have hc : headChoices [7,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_012, second_035] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_078 : prefixSecond [7,1] 0 =
    (1 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [7,1] 0
  have hc : headChoices [7,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_012, second_035] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData09.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem second_079 : prefixSecond [7,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,1] 1
  have hc : headChoices [7,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_012] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_080 : prefixSecond [7,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,1] 3
  have hc : headChoices [7,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_012] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_081 : prefixSecond [7,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,1] 4
  have hc : headChoices [7,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_012] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_082 : prefixSecond [7,2] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [7,2] (-2)
  have hc : headChoices [7,2] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_082, second_018, second_036] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_083 : prefixSecond [7,2] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,2] 0
  have hc : headChoices [7,2] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_018, second_036] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_084 : prefixSecond [7,2] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,2] 1
  have hc : headChoices [7,2] 1 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_018, second_036] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_085 : prefixSecond [7,2] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,2] 3
  have hc : headChoices [7,2] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_018] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_086 : prefixSecond [7,2] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,2] 4
  have hc : headChoices [7,2] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_018] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_087 : prefixSecond [7,3] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [7,3] (-2)
  have hc : headChoices [7,3] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_087, second_022, second_037] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_088 : prefixSecond [7,3] (-1) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,3] (-1)
  have hc : headChoices [7,3] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_022, second_037] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_089 : prefixSecond [7,3] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,3] 3
  have hc : headChoices [7,3] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_022] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_090 : prefixSecond [7,4] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (1 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [7,4] (-2)
  have hc : headChoices [7,4] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_090, second_026, second_038] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_091 : prefixSecond [7,4] (-1) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,4] (-1)
  have hc : headChoices [7,4] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_026, second_038] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_092 : prefixSecond [7,4] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,4] 4
  have hc : headChoices [7,4] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_026] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_093 : prefixSecond [7,6] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [7,6] (-2)
  have hc : headChoices [7,6] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_093, second_030, second_039] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_094 : prefixSecond [7,6] (-1) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,6] (-1)
  have hc : headChoices [7,6] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_030, second_039] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_095 : prefixSecond [7,6] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,6] 0
  have hc : headChoices [7,6] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_030, second_039] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_096 : prefixSecond [7,7] (-2) =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 := by
  have h := prefixSecond_eq [7,7] (-2)
  have hc : headChoices [7,7] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_096, second_034, second_040] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_097 : prefixSecond [7,7] (-1) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,7] (-1)
  have hc : headChoices [7,7] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_034, second_040] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_098 : prefixSecond [7,7] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [7,7] 1
  have hc : headChoices [7,7] 1 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_034, second_040] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_099 : prefixSecond [0,1,1] 0 =
    (1 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [0,1,1] 0
  have hc : headChoices [0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_041] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_100 : prefixSecond [0,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [0,1,1] 3
  have hc : headChoices [0,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_101 : prefixSecond [0,1,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [0,1,1] 4
  have hc : headChoices [0,1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_102 : prefixSecond [1,1,1] (-1) =
    (1 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [1,1,1] (-1)
  have hc : headChoices [1,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_042, second_047, second_050] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_103 : prefixSecond [1,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,1,1] 2
  have hc : headChoices [1,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_104 : prefixSecond [1,1,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,1,1] 4
  have hc : headChoices [1,1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_105 : prefixSecond [2,1,1] (-2) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [2,1,1] (-2)
  have hc : headChoices [2,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_043, second_053, second_056] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_106 : prefixSecond [2,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,1,1] 3
  have hc : headChoices [2,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_107 : prefixSecond [2,1,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,1,1] 4
  have hc : headChoices [2,1,1] 4 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_108 : prefixSecond [4,1,1] (-1) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [4,1,1] (-1)
  have hc : headChoices [4,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_044, second_059, second_062] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_109 : prefixSecond [4,1,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4,1,1] 4
  have hc : headChoices [4,1,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_044] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_110 : prefixSecond [4,2,1] (-2) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [4,2,1] (-2)
  have hc : headChoices [4,2,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_048, second_060, second_065] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData10.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem second_111 : prefixSecond [4,2,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4,2,1] 4
  have hc : headChoices [4,2,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_048] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_112 : prefixSecond [4,2,2] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [4,2,2] (-3)
  have hc : headChoices [4,2,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_112, second_051, second_063, second_066] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_113 : prefixSecond [4,2,2] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4,2,2] 4
  have hc : headChoices [4,2,2] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_051] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_114 : prefixSecond [5,1,1] (-2) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [5,1,1] (-2)
  have hc : headChoices [5,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_045, second_068, second_071] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_115 : prefixSecond [5,1,1] 0 =
    (1 : ℚ[X])*X^3 + (1 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [5,1,1] 0
  have hc : headChoices [5,1,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_045, second_068] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_116 : prefixSecond [5,1,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,1,1] 4
  have hc : headChoices [5,1,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_045] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_117 : prefixSecond [5,3,1] (-2) =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 + (1 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [5,3,1] (-2)
  have hc : headChoices [5,3,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_054, second_069, second_074] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_118 : prefixSecond [5,3,1] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,3,1] 4
  have hc : headChoices [5,3,1] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_054] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_119 : prefixSecond [5,3,2] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [5,3,2] (-3)
  have hc : headChoices [5,3,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_119, second_057, second_072, second_075] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_120 : prefixSecond [5,3,2] 4 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,3,2] 4
  have hc : headChoices [5,3,2] 4 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_057] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_121 : prefixSecond [6,1,1] (-2) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,1,1] (-2)
  have hc : headChoices [6,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_046, second_077, second_082] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_122 : prefixSecond [6,1,1] (-1) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,1,1] (-1)
  have hc : headChoices [6,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_046, second_077, second_082] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_123 : prefixSecond [6,1,1] 0 =
    (1 : ℚ[X])*X^3 + (1 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,1,1] 0
  have hc : headChoices [6,1,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_046, second_077] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_124 : prefixSecond [6,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,1,1] 2
  have hc : headChoices [6,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_046] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_125 : prefixSecond [6,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,1,1] 3
  have hc : headChoices [6,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_046] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_126 : prefixSecond [6,2,1] (-2) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,2,1] (-2)
  have hc : headChoices [6,2,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_049, second_078, second_087] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_127 : prefixSecond [6,2,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,2,1] 2
  have hc : headChoices [6,2,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_049] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_128 : prefixSecond [6,2,2] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,2,2] (-3)
  have hc : headChoices [6,2,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_128, second_052, second_083, second_088] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_129 : prefixSecond [6,2,2] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,2,2] 2
  have hc : headChoices [6,2,2] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_052] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_130 : prefixSecond [6,3,1] (-2) =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 + (1 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,3,1] (-2)
  have hc : headChoices [6,3,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_055, second_079, second_090] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_131 : prefixSecond [6,3,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,3,1] 3
  have hc : headChoices [6,3,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_055] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_132 : prefixSecond [6,3,2] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,3,2] (-3)
  have hc : headChoices [6,3,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_132, second_058, second_084, second_091] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_133 : prefixSecond [6,3,2] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,3,2] 3
  have hc : headChoices [6,3,2] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_058] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_134 : prefixSecond [6,5,1] (-2) =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,5,1] (-2)
  have hc : headChoices [6,5,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_061, second_080, second_093] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_135 : prefixSecond [6,5,1] (-1) =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,5,1] (-1)
  have hc : headChoices [6,5,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_061, second_080, second_093] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_136 : prefixSecond [6,5,2] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,5,2] (-3)
  have hc : headChoices [6,5,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_136, second_064, second_085, second_094] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_137 : prefixSecond [6,5,2] (-1) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,5,2] (-1)
  have hc : headChoices [6,5,2] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_064, second_085, second_094] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_138 : prefixSecond [6,5,3] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,5,3] (-3)
  have hc : headChoices [6,5,3] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_138, second_067, second_089, second_095] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_139 : prefixSecond [6,5,3] (-2) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,5,3] (-2)
  have hc : headChoices [6,5,3] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_067, second_089, second_095] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_140 : prefixSecond [6,6,1] (-2) =
    (1 : ℚ[X])*X^2 + (2 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,6,1] (-2)
  have hc : headChoices [6,6,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_070, second_081, second_096] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_141 : prefixSecond [6,6,1] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,6,1] 0
  have hc : headChoices [6,6,1] 0 = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_070, second_081] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_142 : prefixSecond [6,6,2] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,6,2] (-3)
  have hc : headChoices [6,6,2] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_142, second_073, second_086, second_097] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData11.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem second_143 : prefixSecond [6,6,2] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,6,2] 0
  have hc : headChoices [6,6,2] 0 = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_073, second_086, second_097] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_144 : prefixSecond [6,6,4] (-3) =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 := by
  have h := prefixSecond_eq [6,6,4] (-3)
  have hc : headChoices [6,6,4] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_144, second_076, second_092, second_098] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_145 : prefixSecond [6,6,4] (-2) =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [6,6,4] (-2)
  have hc : headChoices [6,6,4] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_076, second_092, second_098] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_146 : prefixSecond [0,1,1,1] 0 =
    (1 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [0,1,1,1] 0
  have hc : headChoices [0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_102] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_147 : prefixSecond [0,1,1,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [0,1,1,1] 1
  have hc : headChoices [0,1,1,1] 1 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_148 : prefixSecond [0,1,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [0,1,1,1] 3
  have hc : headChoices [0,1,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_149 : prefixSecond [1,0,1,1] (-1) =
    (1 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [1,0,1,1] (-1)
  have hc : headChoices [1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_099, second_105] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_150 : prefixSecond [1,0,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,0,1,1] 2
  have hc : headChoices [1,0,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_151 : prefixSecond [1,0,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,0,1,1] 3
  have hc : headChoices [1,0,1,1] 3 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_152 : prefixSecond [3,1,1,1] (-2) =
    (1 : ℚ[X])*X^2 + (5 : ℚ[X])*X^3 + (10 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [3,1,1,1] (-2)
  have hc : headChoices [3,1,1,1] (-2) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_103, second_108, second_110, second_112] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_153 : prefixSecond [3,1,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3,1,1,1] 3
  have hc : headChoices [3,1,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_103] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_154 : prefixSecond [4,0,1,1] (-1) =
    (1 : ℚ[X])*X^3 + (3 : ℚ[X])*X^4 + (2 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [4,0,1,1] (-1)
  have hc : headChoices [4,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_100, second_114] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_155 : prefixSecond [4,0,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4,0,1,1] 3
  have hc : headChoices [4,0,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_100] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_156 : prefixSecond [4,2,1,1] (-3) =
    (1 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (7 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [4,2,1,1] (-3)
  have hc : headChoices [4,2,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_106, second_115, second_117, second_119] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_157 : prefixSecond [4,2,1,1] 3 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4,2,1,1] 3
  have hc : headChoices [4,2,1,1] 3 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_106] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_158 : prefixSecond [5,0,1,1] (-1) =
    (1 : ℚ[X])*X^3 + (3 : ℚ[X])*X^4 + (2 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,0,1,1] (-1)
  have hc : headChoices [5,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_101, second_121] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_159 : prefixSecond [5,0,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,0,1,1] 2
  have hc : headChoices [5,0,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_101] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_160 : prefixSecond [5,1,1,1] (-2) =
    (1 : ℚ[X])*X^2 + (5 : ℚ[X])*X^3 + (10 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,1,1,1] (-2)
  have hc : headChoices [5,1,1,1] (-2) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_104, second_122, second_126, second_128] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_161 : prefixSecond [5,1,1,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,1,1,1] 1
  have hc : headChoices [5,1,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_104] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_162 : prefixSecond [5,2,1,1] (-3) =
    (1 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (7 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,2,1,1] (-3)
  have hc : headChoices [5,2,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_107, second_123, second_130, second_132] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_163 : prefixSecond [5,2,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [5,2,1,1] 2
  have hc : headChoices [5,2,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_107] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_164 : prefixSecond [5,4,1,1] (-2) =
    (1 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,4,1,1] (-2)
  have hc : headChoices [5,4,1,1] (-2) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_109, second_124, second_134, second_136] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_165 : prefixSecond [5,4,2,1] (-3) =
    (1 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,4,2,1] (-3)
  have hc : headChoices [5,4,2,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_111, second_127, second_135, second_138] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_166 : prefixSecond [5,4,2,2] (-4) =
    (1 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (8 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,4,2,2] (-4)
  have hc : headChoices [5,4,2,2] (-4) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_166, second_113, second_129, second_137, second_139] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_167 : prefixSecond [5,5,1,1] (-3) =
    (1 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,5,1,1] (-3)
  have hc : headChoices [5,5,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_116, second_125, second_140, second_142] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_168 : prefixSecond [5,5,1,1] (-1) =
    (1 : ℚ[X])*X^3 + (2 : ℚ[X])*X^4 + (2 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,5,1,1] (-1)
  have hc : headChoices [5,5,1,1] (-1) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_116, second_125, second_140] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_169 : prefixSecond [5,5,3,1] (-3) =
    (1 : ℚ[X])*X^2 + (3 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 + (2 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,5,3,1] (-3)
  have hc : headChoices [5,5,3,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_118, second_131, second_141, second_144] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_170 : prefixSecond [5,5,3,2] (-4) =
    (1 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (8 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 := by
  have h := prefixSecond_eq [5,5,3,2] (-4)
  have hc : headChoices [5,5,3,2] (-4) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, dead_170, second_120, second_133, second_143, second_145] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_171 : prefixSecond [0,1,0,1,1] (-1) =
    (1 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [0,1,0,1,1] (-1)
  have hc : headChoices [0,1,0,1,1] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_149] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_172 : prefixSecond [0,1,0,1,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [0,1,0,1,1] 1
  have hc : headChoices [0,1,0,1,1] 1 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_173 : prefixSecond [0,1,0,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [0,1,0,1,1] 2
  have hc : headChoices [0,1,0,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_174 : prefixSecond [1,0,1,1,1] 0 =
    (1 : ℚ[X])*X^4 + (4 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [1,0,1,1,1] 0
  have hc : headChoices [1,0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_146] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData12.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem second_175 : prefixSecond [1,0,1,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [1,0,1,1,1] 2
  have hc : headChoices [1,0,1,1,1] 2 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_176 : prefixSecond [2,0,1,1,1] (-1) =
    (1 : ℚ[X])*X^3 + (5 : ℚ[X])*X^4 + (10 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [2,0,1,1,1] (-1)
  have hc : headChoices [2,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_147, second_152] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_177 : prefixSecond [2,0,1,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,0,1,1,1] 2
  have hc : headChoices [2,0,1,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_147] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_178 : prefixSecond [3,1,0,1,1] (-2) =
    (1 : ℚ[X])*X^3 + (5 : ℚ[X])*X^4 + (10 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [3,1,0,1,1] (-2)
  have hc : headChoices [3,1,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_150, second_154, second_156] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_179 : prefixSecond [3,1,0,1,1] 2 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3,1,0,1,1] 2
  have hc : headChoices [3,1,0,1,1] 2 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_150] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_180 : prefixSecond [4,0,1,1,1] (-1) =
    (1 : ℚ[X])*X^3 + (5 : ℚ[X])*X^4 + (10 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [4,0,1,1,1] (-1)
  have hc : headChoices [4,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_148, second_160] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_181 : prefixSecond [4,0,1,1,1] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4,0,1,1,1] 0
  have hc : headChoices [4,0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_148] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_182 : prefixSecond [4,1,0,1,1] (-2) =
    (1 : ℚ[X])*X^3 + (5 : ℚ[X])*X^4 + (10 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [4,1,0,1,1] (-2)
  have hc : headChoices [4,1,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_151, second_158, second_162] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_183 : prefixSecond [4,1,0,1,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [4,1,0,1,1] 1
  have hc : headChoices [4,1,0,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_151] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_184 : prefixSecond [4,3,1,1,1] (-3) =
    (1 : ℚ[X])*X^2 + (6 : ℚ[X])*X^3 + (16 : ℚ[X])*X^4 + (20 : ℚ[X])*X^5 + (12 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [4,3,1,1,1] (-3)
  have hc : headChoices [4,3,1,1,1] (-3) = {0,1,2,3,4} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_153, second_161, second_164, second_165, second_166] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_185 : prefixSecond [4,4,0,1,1] (-2) =
    (1 : ℚ[X])*X^3 + (4 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 + (4 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [4,4,0,1,1] (-2)
  have hc : headChoices [4,4,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_155, second_159, second_167] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_186 : prefixSecond [4,4,2,1,1] (-4) =
    (1 : ℚ[X])*X^2 + (5 : ℚ[X])*X^3 + (12 : ℚ[X])*X^4 + (14 : ℚ[X])*X^5 + (8 : ℚ[X])*X^6 := by
  have h := prefixSecond_eq [4,4,2,1,1] (-4)
  have hc : headChoices [4,4,2,1,1] (-4) = {0,1,2,3,4} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_157, second_163, second_168, second_169, second_170] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_187 : prefixSecond [0,0,1,0,1,1] 0 =
    (1 : ℚ[X])*X^5 + (4 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [0,0,1,0,1,1] 0
  have hc : headChoices [0,0,1,0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_171] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_188 : prefixSecond [0,0,1,0,1,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [0,0,1,0,1,1] 1
  have hc : headChoices [0,0,1,0,1,1] 1 = ∅ := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_189 : prefixSecond [1,1,0,1,1,1] (-1) =
    (1 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 + (14 : ℚ[X])*X^6 + (12 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [1,1,0,1,1,1] (-1)
  have hc : headChoices [1,1,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_174, second_176] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_190 : prefixSecond [1,1,0,1,1,1] 1 =
    (1 : ℚ[X])*X^5 + (4 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [1,1,0,1,1,1] 1
  have hc : headChoices [1,1,0,1,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_174] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_191 : prefixSecond [2,0,1,0,1,1] (-2) =
    (1 : ℚ[X])*X^4 + (5 : ℚ[X])*X^5 + (10 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [2,0,1,0,1,1] (-2)
  have hc : headChoices [2,0,1,0,1,1] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_172, second_178] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_192 : prefixSecond [2,0,1,0,1,1] 1 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [2,0,1,0,1,1] 1
  have hc : headChoices [2,0,1,0,1,1] 1 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_172] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_193 : prefixSecond [3,0,1,0,1,1] (-2) =
    (1 : ℚ[X])*X^4 + (5 : ℚ[X])*X^5 + (10 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [3,0,1,0,1,1] (-2)
  have hc : headChoices [3,0,1,0,1,1] (-2) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_173, second_182] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_194 : prefixSecond [3,0,1,0,1,1] 0 =
    (0 : ℚ[X]) := by
  have h := prefixSecond_eq [3,0,1,0,1,1] 0
  have hc : headChoices [3,0,1,0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_173] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_195 : prefixSecond [3,1,0,1,1,1] (-1) =
    (1 : ℚ[X])*X^4 + (5 : ℚ[X])*X^5 + (10 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [3,1,0,1,1,1] (-1)
  have hc : headChoices [3,1,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_175, second_180] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_196 : prefixSecond [3,2,0,1,1,1] (-2) =
    (1 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 + (16 : ℚ[X])*X^5 + (20 : ℚ[X])*X^6 + (12 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [3,2,0,1,1,1] (-2)
  have hc : headChoices [3,2,0,1,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_177, second_181, second_184] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_197 : prefixSecond [3,3,1,0,1,1] (-3) =
    (1 : ℚ[X])*X^3 + (6 : ℚ[X])*X^4 + (16 : ℚ[X])*X^5 + (20 : ℚ[X])*X^6 + (12 : ℚ[X])*X^7 := by
  have h := prefixSecond_eq [3,3,1,0,1,1] (-3)
  have hc : headChoices [3,3,1,0,1,1] (-3) = {0,1,2,3} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_179, second_183, second_185, second_186] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_198 : prefixSecond [0,1,1,0,1,1,1] 0 =
    (1 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 + (14 : ℚ[X])*X^7 + (12 : ℚ[X])*X^8 := by
  have h := prefixSecond_eq [0,1,1,0,1,1,1] 0
  have hc : headChoices [0,1,1,0,1,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_189] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_199 : prefixSecond [1,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X])*X^5 + (6 : ℚ[X])*X^6 + (14 : ℚ[X])*X^7 + (12 : ℚ[X])*X^8 := by
  have h := prefixSecond_eq [1,0,0,1,0,1,1] (-1)
  have hc : headChoices [1,0,0,1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_187, second_191] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_200 : prefixSecond [1,0,0,1,0,1,1] 0 =
    (1 : ℚ[X])*X^6 + (4 : ℚ[X])*X^7 + (6 : ℚ[X])*X^8 := by
  have h := prefixSecond_eq [1,0,0,1,0,1,1] 0
  have hc : headChoices [1,0,0,1,0,1,1] 0 = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_187] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_201 : prefixSecond [2,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X])*X^5 + (5 : ℚ[X])*X^6 + (10 : ℚ[X])*X^7 + (6 : ℚ[X])*X^8 := by
  have h := prefixSecond_eq [2,0,0,1,0,1,1] (-1)
  have hc : headChoices [2,0,0,1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_188, second_193] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_202 : prefixSecond [2,1,1,0,1,1,1] (-2) =
    (1 : ℚ[X])*X^4 + (7 : ℚ[X])*X^5 + (22 : ℚ[X])*X^6 + (34 : ℚ[X])*X^7 + (24 : ℚ[X])*X^8 := by
  have h := prefixSecond_eq [2,1,1,0,1,1,1] (-2)
  have hc : headChoices [2,1,1,0,1,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_190, second_195, second_196] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_203 : prefixSecond [2,2,0,1,0,1,1] (-3) =
    (1 : ℚ[X])*X^4 + (6 : ℚ[X])*X^5 + (16 : ℚ[X])*X^6 + (20 : ℚ[X])*X^7 + (12 : ℚ[X])*X^8 := by
  have h := prefixSecond_eq [2,2,0,1,0,1,1] (-3)
  have hc : headChoices [2,2,0,1,0,1,1] (-3) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_192, second_194, second_197] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_204 : prefixSecond [0,1,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X])*X^6 + (6 : ℚ[X])*X^7 + (14 : ℚ[X])*X^8 + (12 : ℚ[X])*X^9 := by
  have h := prefixSecond_eq [0,1,0,0,1,0,1,1] (-1)
  have hc : headChoices [0,1,0,0,1,0,1,1] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_199] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_205 : prefixSecond [1,0,1,1,0,1,1,1] (-1) =
    (1 : ℚ[X])*X^5 + (8 : ℚ[X])*X^6 + (28 : ℚ[X])*X^7 + (48 : ℚ[X])*X^8 + (36 : ℚ[X])*X^9 := by
  have h := prefixSecond_eq [1,0,1,1,0,1,1,1] (-1)
  have hc : headChoices [1,0,1,1,0,1,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_198, second_202] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_206 : prefixSecond [1,1,0,0,1,0,1,1] (-2) =
    (1 : ℚ[X])*X^5 + (7 : ℚ[X])*X^6 + (22 : ℚ[X])*X^7 + (34 : ℚ[X])*X^8 + (24 : ℚ[X])*X^9 := by
  have h := prefixSecond_eq [1,1,0,0,1,0,1,1] (-2)
  have hc : headChoices [1,1,0,0,1,0,1,1] (-2) = {0,1,2} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_200, second_201, second_203] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixData13.lean =====
section
/-! Generated finite recursion rows. Every coefficient identity
is proved from the recursive equation and earlier shorter-head rows. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial
theorem second_207 : prefixSecond [0,0,1,0,0,1,0,1,1] (-1) =
    (1 : ℚ[X])*X^6 + (8 : ℚ[X])*X^7 + (28 : ℚ[X])*X^8 + (48 : ℚ[X])*X^9 + (36 : ℚ[X])*X^10 := by
  have h := prefixSecond_eq [0,0,1,0,0,1,0,1,1] (-1)
  have hc : headChoices [0,0,1,0,0,1,0,1,1] (-1) = {0,1} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_204, second_206] at h
  calc
    _ = _ := h
    _ = _ := by ring

theorem second_208 : prefixSecond [0,1,0,1,1,0,1,1,1] (-1) =
    (1 : ℚ[X])*X^6 + (8 : ℚ[X])*X^7 + (28 : ℚ[X])*X^8 + (48 : ℚ[X])*X^9 + (36 : ℚ[X])*X^10 := by
  have h := prefixSecond_eq [0,1,0,1,1,0,1,1,1] (-1)
  have hc : headChoices [0,1,0,1,1,0,1,1,1] (-1) = {0} := by decide
  rw [hc] at h
  norm_num [Finset.sum_insert, headStep, headOffset, List.range_succ, freePoly, second_205] at h
  calc
    _ = _ := h
    _ = _ := by ring

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixRows.lean =====
section
namespace DenominatorForest.PrefixCertificate
open Polynomial

theorem primary_sumFirst : sumFirst primaryWord =
    (10 : ℚ[X]) + (13 : ℚ[X])*X^1 + (20 : ℚ[X])*X^2 + (30 : ℚ[X])*X^3 + (41 : ℚ[X])*X^4 + (54 : ℚ[X])*X^5 + (76 : ℚ[X])*X^6 + (90 : ℚ[X])*X^7 + (78 : ℚ[X])*X^8 + (36 : ℚ[X])*X^9 := by
  norm_num [sumFirst, phaseHead, phaseOffset, primaryWord, Finset.sum_range_succ, dead_000, dead_007, dead_041, dead_099, dead_149, dead_171, dead_187, dead_199, dead_204, dead_207]
  ring

theorem primary_sumSecond : sumSecond primaryWord =
    (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (7 : ℚ[X])*X^4 + (12 : ℚ[X])*X^5 + (18 : ℚ[X])*X^6 + (34 : ℚ[X])*X^7 + (54 : ℚ[X])*X^8 + (60 : ℚ[X])*X^9 + (36 : ℚ[X])*X^10 := by
  norm_num [sumSecond, phaseHead, phaseOffset, primaryWord, Finset.sum_range_succ, second_000, second_007, second_041, second_099, second_149, second_171, second_187, second_199, second_204, second_207]
  ring

theorem primary_first_root :
    deadPoly (phaseHead primaryWord 1) (phaseOffset primaryWord 1) =
      (1 : ℚ[X]) + (2 : ℚ[X])*X^1 + (4 : ℚ[X])*X^2 + (8 : ℚ[X])*X^3 + (12 : ℚ[X])*X^4 + (18 : ℚ[X])*X^5 + (35 : ℚ[X])*X^6 + (58 : ℚ[X])*X^7 + (66 : ℚ[X])*X^8 + (36 : ℚ[X])*X^9 := by
  simpa [phaseHead, phaseOffset, primaryWord] using dead_207

theorem primary_second_root :
    prefixSecond (phaseHead primaryWord 1) (phaseOffset primaryWord 1) =
      (1 : ℚ[X])*X^6 + (8 : ℚ[X])*X^7 + (28 : ℚ[X])*X^8 + (48 : ℚ[X])*X^9 + (36 : ℚ[X])*X^10 := by
  simpa [phaseHead, phaseOffset, primaryWord] using second_207

theorem dual_sumFirst : sumFirst dualWord =
    (10 : ℚ[X]) + (14 : ℚ[X])*X^1 + (23 : ℚ[X])*X^2 + (35 : ℚ[X])*X^3 + (50 : ℚ[X])*X^4 + (73 : ℚ[X])*X^5 + (102 : ℚ[X])*X^6 + (120 : ℚ[X])*X^7 + (96 : ℚ[X])*X^8 + (36 : ℚ[X])*X^9 := by
  norm_num [sumFirst, phaseHead, phaseOffset, dualWord, Finset.sum_range_succ, dead_000, dead_007, dead_042, dead_102, dead_146, dead_174, dead_189, dead_198, dead_205, dead_208]
  ring

theorem dual_sumSecond : sumSecond dualWord =
    (1 : ℚ[X])*X^1 + (3 : ℚ[X])*X^2 + (7 : ℚ[X])*X^3 + (12 : ℚ[X])*X^4 + (18 : ℚ[X])*X^5 + (35 : ℚ[X])*X^6 + (62 : ℚ[X])*X^7 + (88 : ℚ[X])*X^8 + (84 : ℚ[X])*X^9 + (36 : ℚ[X])*X^10 := by
  norm_num [sumSecond, phaseHead, phaseOffset, dualWord, Finset.sum_range_succ, second_000, second_007, second_042, second_102, second_146, second_174, second_189, second_198, second_205, second_208]
  ring

theorem dual_first_root :
    deadPoly (phaseHead dualWord 1) (phaseOffset dualWord 1) =
      (1 : ℚ[X]) + (1 : ℚ[X])*X^1 + (2 : ℚ[X])*X^2 + (4 : ℚ[X])*X^3 + (8 : ℚ[X])*X^4 + (13 : ℚ[X])*X^5 + (24 : ℚ[X])*X^6 + (48 : ℚ[X])*X^7 + (60 : ℚ[X])*X^8 + (36 : ℚ[X])*X^9 := by
  simpa [phaseHead, phaseOffset, dualWord] using dead_208

theorem dual_second_root :
    prefixSecond (phaseHead dualWord 1) (phaseOffset dualWord 1) =
      (1 : ℚ[X])*X^6 + (8 : ℚ[X])*X^7 + (28 : ℚ[X])*X^8 + (48 : ℚ[X])*X^9 + (36 : ℚ[X])*X^10 := by
  simpa [phaseHead, phaseOffset, dualWord] using second_208

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/Denominator.lean =====
section
/-! The finite-coefficient identity principle and exact polynomial certificates.
The degree bounds and the correspondence between the listed coefficients and
necklace orbit counts are explicit hypotheses, not project axioms. -/
noncomputable section
namespace Denominator
open Polynomial

/-- A polynomial of degree less than N is determined by its first N coefficients. -/
theorem finite_polynomial_identity (P : ℚ[X]) (N : Nat)
    (hd : P.natDegree < N) (hc : ∀ i < N, P.coeff i = 0) : P = 0 := by
  ext i
  simp only [Polynomial.coeff_zero]
  by_cases hi : i < N
  · exact hc i hi
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The note's finite-coefficient identity principle, including cancellation of B. -/
theorem finite_coefficient_identity (H : PowerSeries ℚ) (A B U V : ℚ[X]) (N : Nat)
    (hB : B.coeff 0 ≠ 0)
    (hrep : (B : PowerSeries ℚ) * H = (A : PowerSeries ℚ))
    (hdegree : max (U.natDegree + A.natDegree) (V.natDegree + B.natDegree) < N)
    (hcoeff : ∀ i < N, PowerSeries.coeff i
      ((U : PowerSeries ℚ) * H - (V : PowerSeries ℚ)) = 0) :
    (U : PowerSeries ℚ) * H = (V : PowerSeries ℚ) := by
  have hdiv := PowerSeries.X_pow_dvd_iff.mpr hcoeff
  have hprod : ((U*A - V*B : ℚ[X]) : PowerSeries ℚ) =
      ((U : PowerSeries ℚ) * H - (V : PowerSeries ℚ)) * (B : PowerSeries ℚ) := by
    simp only [Polynomial.coe_sub, Polynomial.coe_mul]
    rw [← hrep]
    ring
  have hzero : U*A - V*B = 0 := by
    apply finite_polynomial_identity _ N
    · exact lt_of_le_of_lt ((Polynomial.natDegree_sub_le _ _).trans
        (max_le_max Polynomial.natDegree_mul_le Polynomial.natDegree_mul_le)) hdegree
    · intro i hi
      rw [← Polynomial.coeff_coe, hprod]
      exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_of_dvd_left hdiv _) i hi
  have hz : ((U : PowerSeries ℚ) * H - (V : PowerSeries ℚ)) *
      (B : PowerSeries ℚ) = 0 * (B : PowerSeries ℚ) := by
    rw [← hprod, hzero]
    simp
  have hunit : IsUnit (B : PowerSeries ℚ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
    exact isUnit_iff_ne_zero.mpr hB
  exact sub_eq_zero.mp (hunit.mul_right_cancel hz)

/-- A polynomial certificate and a checked truncation give the low coefficients. -/
theorem coefficients_from_truncation (H : PowerSeries ℚ) (U V T W : ℚ[X]) (N : Nat)
    (htrunc : H.trunc N = T) (hcert : U*T - V = X^N * W) :
    ∀ i < N, PowerSeries.coeff i
      ((U : PowerSeries ℚ) * H - (V : PowerSeries ℚ)) = 0 := by
  have hdiff : (PowerSeries.X : PowerSeries ℚ)^N ∣ H - (T : PowerSeries ℚ) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    have h := congrArg (fun p : ℚ[X] => p.coeff i) htrunc
    simp only [PowerSeries.coeff_trunc, if_pos hi] at h
    simpa only [map_sub, Polynomial.coeff_coe, sub_eq_zero] using h
  have hpoly : (PowerSeries.X : PowerSeries ℚ)^N ∣
      ((U*T-V : ℚ[X]) : PowerSeries ℚ) := by
    rw [hcert]
    simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    exact dvd_mul_right _ _
  have hsum := dvd_add (dvd_mul_of_dvd_right hdiff (U : PowerSeries ℚ)) hpoly
  have heq : (U : PowerSeries ℚ) * (H - (T : PowerSeries ℚ)) +
      ((U*T-V : ℚ[X]) : PowerSeries ℚ) =
      (U : PowerSeries ℚ) * H - (V : PowerSeries ℚ) := by
    simp only [Polynomial.coe_sub, Polynomial.coe_mul]
    ring
  rw [heq] at hsum
  exact PowerSeries.X_pow_dvd_iff.mp hsum

def primaryQ : ℚ[X] := (1 : ℚ[X]) + (-1 : ℚ[X]) * X^3 + (-4 : ℚ[X]) * X^4 + (-6 : ℚ[X]) * X^5
def primaryR : ℚ[X] := (10 : ℚ[X]) + (4 : ℚ[X]) * X^1 + (10 : ℚ[X]) * X^2 + (8 : ℚ[X]) * X^3 + (-14 : ℚ[X]) * X^4 + (-34 : ℚ[X]) * X^5 + (14 : ℚ[X]) * X^6 + (2 : ℚ[X]) * X^7
def primaryT : ℚ[X] := (10 : ℚ[X]) + (4 : ℚ[X]) * X^1 + (10 : ℚ[X]) * X^2 + (18 : ℚ[X]) * X^3 + (30 : ℚ[X]) * X^4 + (52 : ℚ[X]) * X^5 + (96 : ℚ[X]) * X^6 + (164 : ℚ[X]) * X^7 + (280 : ℚ[X]) * X^8 + (484 : ℚ[X]) * X^9 + (860 : ℚ[X]) * X^10 + (1512 : ℚ[X]) * X^11 + (2588 : ℚ[X]) * X^12 + (4476 : ℚ[X]) * X^13 + (7856 : ℚ[X]) * X^14 + (13796 : ℚ[X]) * X^15 + (23900 : ℚ[X]) * X^16 + (41288 : ℚ[X]) * X^17 + (72076 : ℚ[X]) * X^18 + (126220 : ℚ[X]) * X^19 + (219664 : ℚ[X]) * X^20 + (380628 : ℚ[X]) * X^21 + (662252 : ℚ[X]) * X^22 + (1157000 : ℚ[X]) * X^23 + (2016604 : ℚ[X]) * X^24 + (3502748 : ℚ[X]) * X^25

theorem primary_certificate : primaryQ * primaryT - primaryR = X^26 * ((-6089776 : ℚ[X]) + (-10618116 : ℚ[X]) * X^1 + (-18511164 : ℚ[X]) * X^2 + (-26110616 : ℚ[X]) * X^3 + (-21016488 : ℚ[X]) * X^4) := by
  unfold primaryQ primaryR primaryT
  ring

theorem primary_coprime : IsCoprime primaryQ primaryR := by
  refine ⟨(Polynomial.C (1 / 9400 : ℚ)) * ((125210 : ℚ[X]) + (-28466 : ℚ[X]) * X^1 + (-89496 : ℚ[X]) * X^2 + (-34388 : ℚ[X]) * X^3 + (19558 : ℚ[X]) * X^4 + (6224 : ℚ[X]) * X^5 + (418 : ℚ[X]) * X^6), (Polynomial.C (1 / 9400 : ℚ)) * ((-11581 : ℚ[X]) + (7479 : ℚ[X]) * X^1 + (17539 : ℚ[X]) * X^2 + (10730 : ℚ[X]) * X^3 + (1254 : ℚ[X]) * X^4), ?_⟩
  unfold primaryQ primaryR
  norm_num
  ring_nf
  change Polynomial.C (1 / 9400 : ℚ) * Polynomial.C (9400 : ℚ) = Polynomial.C (1 : ℚ)
  rw [← map_mul]
  norm_num

/-- Conditional on the published degree bounds and the orbit-count truncation. -/
theorem primary_identity_of_representation (H : PowerSeries ℚ) (A B : ℚ[X])
    (hB : B.coeff 0 ≠ 0) (hrep : (B : PowerSeries ℚ) * H = (A : PowerSeries ℚ))
    (hAdegree : A.natDegree ≤ 20) (hBdegree : B.natDegree ≤ 10)
    (hcounts : H.trunc 26 = primaryT) :
    (primaryQ : PowerSeries ℚ) * H = (primaryR : PowerSeries ℚ) := by
  apply finite_coefficient_identity H A B primaryQ primaryR 26 hB hrep
  · have hQ : primaryQ.natDegree = 5 := by unfold primaryQ; compute_degree <;> norm_num
    have hR : primaryR.natDegree = 7 := by unfold primaryR; compute_degree <;> norm_num
    rw [hQ, hR]
    omega
  · exact coefficients_from_truncation H _ _ _ _ _ hcounts primary_certificate




def dualQ : ℚ[X] := (1 : ℚ[X]) + (-1 : ℚ[X]) * X^6 + (-8 : ℚ[X]) * X^7 + (-28 : ℚ[X]) * X^8 + (-48 : ℚ[X]) * X^9 + (-36 : ℚ[X]) * X^10
def dualR : ℚ[X] := (10 : ℚ[X]) + (5 : ℚ[X]) * X^1 + (12 : ℚ[X]) * X^2 + (20 : ℚ[X]) * X^3 + (32 : ℚ[X]) * X^4 + (58 : ℚ[X]) * X^5 + (97 : ℚ[X]) * X^6 + (92 : ℚ[X]) * X^7 + (-46 : ℚ[X]) * X^8 + (-227 : ℚ[X]) * X^9 + (-161 : ℚ[X]) * X^10 + (90 : ℚ[X]) * X^11 + (18 : ℚ[X]) * X^12
def dualT : ℚ[X] := (10 : ℚ[X]) + (5 : ℚ[X]) * X^1 + (12 : ℚ[X]) * X^2 + (20 : ℚ[X]) * X^3 + (32 : ℚ[X]) * X^4 + (58 : ℚ[X]) * X^5 + (107 : ℚ[X]) * X^6 + (177 : ℚ[X]) * X^7 + (286 : ℚ[X]) * X^8 + (509 : ℚ[X]) * X^9 + (967 : ℚ[X]) * X^10 + (1720 : ℚ[X]) * X^11 + (2877 : ℚ[X]) * X^12 + (4913 : ℚ[X]) * X^13 + (8634 : ℚ[X]) * X^14 + (14977 : ℚ[X]) * X^15 + (25395 : ℚ[X]) * X^16 + (43808 : ℚ[X]) * X^17 + (78441 : ℚ[X]) * X^18 + (140829 : ℚ[X]) * X^19 + (245866 : ℚ[X]) * X^20 + (421629 : ℚ[X]) * X^21 + (726359 : ℚ[X]) * X^22 + (1257624 : ℚ[X]) * X^23 + (2169685 : ℚ[X]) * X^24 + (3753113 : ℚ[X]) * X^25 + (6585850 : ℚ[X]) * X^26 + (11674025 : ℚ[X]) * X^27 + (20567307 : ℚ[X]) * X^28 + (35745520 : ℚ[X]) * X^29 + (61658097 : ℚ[X]) * X^30

theorem dual_certificate : dualQ * dualT - dualR = X^31 * ((-106367941 : ℚ[X]) + (-183876810 : ℚ[X]) * X^1 + (-318867333 : ℚ[X]) * X^2 + (-556621391 : ℚ[X]) * X^3 + (-978389544 : ℚ[X]) * X^4 + (-1720950653 : ℚ[X]) * X^5 + (-2901634972 : ℚ[X]) * X^6 + (-4182634728 : ℚ[X]) * X^7 + (-4246427376 : ℚ[X]) * X^8 + (-2219691492 : ℚ[X]) * X^9) := by
  unfold dualQ dualR dualT
  ring

theorem dual_coprime : IsCoprime dualQ dualR := by
  refine ⟨(Polynomial.C (1 / 4704240 : ℚ)) * ((82817290 : ℚ[X]) + (1169835 : ℚ[X]) * X^1 + (133646565 : ℚ[X]) * X^2 + (79997447 : ℚ[X]) * X^3 + (184740235 : ℚ[X]) * X^4 + (58139087 : ℚ[X]) * X^5 + (344190594 : ℚ[X]) * X^6 + (-86902660 : ℚ[X]) * X^7 + (-350789918 : ℚ[X]) * X^8 + (-843579379 : ℚ[X]) * X^9 + (322927344 : ℚ[X]) * X^10 + (73604358 : ℚ[X]) * X^11), (Polynomial.C (1 / 4704240 : ℚ)) * ((-7811305 : ℚ[X]) + (3788669 : ℚ[X]) * X^1 + (-5885425 : ℚ[X]) * X^2 + (6019175 : ℚ[X]) * X^3 + (2997737 : ℚ[X]) * X^4 + (30416891 : ℚ[X]) * X^5 + (15647328 : ℚ[X]) * X^6 + (74729696 : ℚ[X]) * X^7 + (106089396 : ℚ[X]) * X^8 + (147208716 : ℚ[X]) * X^9), ?_⟩
  unfold dualQ dualR
  norm_num
  ring_nf
  change Polynomial.C (1 / 4704240 : ℚ) * Polynomial.C (4704240 : ℚ) = Polynomial.C (1 : ℚ)
  rw [← map_mul]
  norm_num

/-- Conditional on the published degree bounds and the orbit-count truncation. -/
theorem dual_identity_of_representation (H : PowerSeries ℚ) (A B : ℚ[X])
    (hB : B.coeff 0 ≠ 0) (hrep : (B : PowerSeries ℚ) * H = (A : PowerSeries ℚ))
    (hAdegree : A.natDegree ≤ 20) (hBdegree : B.natDegree ≤ 10)
    (hcounts : H.trunc 31 = dualT) :
    (dualQ : PowerSeries ℚ) * H = (dualR : PowerSeries ℚ) := by
  apply finite_coefficient_identity H A B dualQ dualR 31 hB hrep
  · have hQ : dualQ.natDegree = 10 := by unfold dualQ; compute_degree <;> norm_num
    have hR : dualR.natDegree = 12 := by unfold dualR; compute_degree <;> norm_num
    rw [hQ, hR]
    omega
  · exact coefficients_from_truncation H _ _ _ _ _ hcounts dual_certificate




end Denominator
end

-- ===== from sc/lean/Conjectures/DenominatorPrefixCertificate.lean =====
section
/-! Exact all-degree numerator and denominator identities from the finite
prefix recursion. The connection to the actual orbit generating function is
proved separately from these polynomial computations. -/
namespace DenominatorForest.PrefixCertificate
open Polynomial

noncomputable def factorF : ℚ[X] := 1+X^3+4*X^4+6*X^5

theorem commonDenominator_factor :
    Denominator.dualQ=Denominator.primaryQ*factorF := by
  unfold Denominator.dualQ Denominator.primaryQ factorF
  ring

theorem primary_denominator :
    (1 : ℚ[X])-prefixSecond (phaseHead primaryWord 1) (phaseOffset primaryWord 1)=
      Denominator.dualQ := by
  rw [primary_second_root]
  unfold Denominator.dualQ
  ring

theorem dual_denominator :
    (1 : ℚ[X])-prefixSecond (phaseHead dualWord 1) (phaseOffset dualWord 1)=
      Denominator.dualQ := by
  rw [dual_second_root]
  unfold Denominator.dualQ
  ring

theorem primary_numerator :
    (1-X)*(sumFirst primaryWord*Denominator.dualQ+
      sumSecond primaryWord*deadPoly (phaseHead primaryWord 1) (phaseOffset primaryWord 1))=
      Denominator.primaryR*factorF := by
  rw [primary_sumFirst,primary_sumSecond,primary_first_root]
  unfold Denominator.dualQ Denominator.primaryR factorF
  ring

theorem dual_numerator :
    (1-X)*(sumFirst dualWord*Denominator.dualQ+
      sumSecond dualWord*deadPoly (phaseHead dualWord 1) (phaseOffset dualWord 1))=
      Denominator.dualR := by
  rw [dual_sumFirst,dual_sumSecond,dual_first_root]
  unfold Denominator.dualQ Denominator.dualR
  ring

theorem primary_denominator_degree : Denominator.primaryQ.natDegree=5 := by
  unfold Denominator.primaryQ
  compute_degree <;> norm_num

theorem dual_denominator_degree : Denominator.dualQ.natDegree=10 := by
  unfold Denominator.dualQ
  compute_degree <;> norm_num

end DenominatorForest.PrefixCertificate
end

-- ===== from sc/lean/Conjectures/DenominatorMinimality.lean =====
section
/-! A reduced polynomial denominator divides every denominator representing
the same formal power series. This proves degree minimality without assuming
any published degree bound. -/
namespace Denominator
open Polynomial

theorem reduced_denominator_dvd (H : PowerSeries ℚ) (Q R A B : ℚ[X])
    (hcoprime : IsCoprime Q R)
    (hQ : (Q : PowerSeries ℚ)*H=(R : PowerSeries ℚ))
    (hB : (B : PowerSeries ℚ)*H=(A : PowerSeries ℚ)) : Q ∣ B := by
  have hcross : Q*A=B*R := by
    apply Polynomial.coe_injective ℚ
    simp only [Polynomial.coe_mul]
    rw [← hB,← hQ]
    ring
  exact hcoprime.dvd_of_dvd_mul_right ⟨A,hcross.symm⟩

theorem reduced_denominator_degree_le (H : PowerSeries ℚ) (Q R A B : ℚ[X])
    (hcoprime : IsCoprime Q R)
    (hQ : (Q : PowerSeries ℚ)*H=(R : PowerSeries ℚ))
    (hB : (B : PowerSeries ℚ)*H=(A : PowerSeries ℚ)) (hB0 : B ≠ 0) :
    Q.natDegree ≤ B.natDegree :=
  Polynomial.natDegree_le_of_dvd (reduced_denominator_dvd H Q R A B hcoprime hQ hB) hB0

theorem primary_minimal_degree (H : PowerSeries ℚ)
    (hH : (primaryQ : PowerSeries ℚ)*H=(primaryR : PowerSeries ℚ))
    (A B : ℚ[X]) (hB : (B : PowerSeries ℚ)*H=(A : PowerSeries ℚ)) (hB0 : B ≠ 0) :
    5 ≤ B.natDegree := by
  have h := reduced_denominator_degree_le H primaryQ primaryR A B primary_coprime hH hB hB0
  have hdegree : primaryQ.natDegree=5 := by
    unfold primaryQ
    compute_degree <;> norm_num
  simpa only [hdegree] using h

theorem dual_minimal_degree (H : PowerSeries ℚ)
    (hH : (dualQ : PowerSeries ℚ)*H=(dualR : PowerSeries ℚ))
    (A B : ℚ[X]) (hB : (B : PowerSeries ℚ)*H=(A : PowerSeries ℚ)) (hB0 : B ≠ 0) :
    10 ≤ B.natDegree := by
  have h := reduced_denominator_degree_le H dualQ dualR A B dual_coprime hH hB hB0
  have hdegree : dualQ.natDegree=10 := by
    unfold dualQ
    compute_degree <;> norm_num
  simpa only [hdegree] using h

end Denominator
end

-- ===== from sc/lean/Conjectures/DenominatorTheorem.lean =====
section
namespace DenominatorForest

open Polynomial PrefixCertificate

theorem primary_common_denominator :
    (Denominator.dualQ:PowerSeries ℚ)*primarySeries=
      ((Denominator.primaryR*factorF:ℚ[X]):PowerSeries ℚ) := by
  have h := primary_generic_identity
  simpa only [← Polynomial.coe_sub,primary_denominator,primary_numerator] using h

theorem primary_identity :
    (Denominator.primaryQ:PowerSeries ℚ)*primarySeries=(Denominator.primaryR:PowerSeries ℚ) := by
  have h := primary_common_denominator
  rw [commonDenominator_factor,Polynomial.coe_mul,Polynomial.coe_mul] at h
  have hu : IsUnit (factorF:PowerSeries ℚ) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,Polynomial.coeff_coe]
    have hc : factorF.coeff 0=1 := by simp [factorF]
    rw [hc]
    exact isUnit_one
  apply hu.mul_left_cancel
  calc
    (factorF:PowerSeries ℚ)*((Denominator.primaryQ:PowerSeries ℚ)*primarySeries)=
        (Denominator.primaryQ:PowerSeries ℚ)*(factorF:PowerSeries ℚ)*primarySeries := by ring
    _ = (Denominator.primaryR:PowerSeries ℚ)*(factorF:PowerSeries ℚ) := h
    _ = (factorF:PowerSeries ℚ)*(Denominator.primaryR:PowerSeries ℚ) := by ring

theorem dual_identity :
    (Denominator.dualQ:PowerSeries ℚ)*dualSeries=(Denominator.dualR:PowerSeries ℚ) := by
  have h := dual_generic_identity
  simpa only [← Polynomial.coe_sub,dual_denominator,dual_numerator] using h

theorem primary_identity_of_orbit_limit (H : PowerSeries ℚ)
    (hH : IsOrbitLevelLimit primaryWord H) :
    (Denominator.primaryQ:PowerSeries ℚ)*H=(Denominator.primaryR:PowerSeries ℚ) := by
  rw [orbitLevelLimit_unique primaryWord H primarySeries hH primary_level_limit]
  exact primary_identity

theorem dual_identity_of_orbit_limit (H : PowerSeries ℚ)
    (hH : IsOrbitLevelLimit dualWord H) :
    (Denominator.dualQ:PowerSeries ℚ)*H=(Denominator.dualR:PowerSeries ℚ) := by
  rw [orbitLevelLimit_unique dualWord H dualSeries hH dual_level_limit]
  exact dual_identity

theorem primary_denominator_minimal (A B : ℚ[X])
    (hB : (B:PowerSeries ℚ)*primarySeries=(A:PowerSeries ℚ)) (hB0 : B ≠ 0) :
    5 ≤ B.natDegree :=
  Denominator.primary_minimal_degree primarySeries primary_identity A B hB hB0

theorem dual_denominator_minimal (A B : ℚ[X])
    (hB : (B:PowerSeries ℚ)*dualSeries=(A:PowerSeries ℚ)) (hB0 : B ≠ 0) :
    10 ≤ B.natDegree :=
  Denominator.dual_minimal_degree dualSeries dual_identity A B hB hB0

/-- The primary length-ten primitive necklace has an actual limiting level
series whose reduced denominator has degree five. -/
theorem pham_denominator_counterexample :
    primaryWord.length=10 ∧ RotationsDistinct primaryWord ∧
    IsOrbitLevelLimit primaryWord primarySeries ∧
    (Denominator.primaryQ:PowerSeries ℚ)*primarySeries=(Denominator.primaryR:PowerSeries ℚ) ∧
    IsCoprime Denominator.primaryQ Denominator.primaryR ∧
    Denominator.primaryQ.natDegree=5 ∧
    (∀ A B : ℚ[X], (B:PowerSeries ℚ)*primarySeries=(A:PowerSeries ℚ) → B ≠ 0 → 5 ≤ B.natDegree) :=
  ⟨primary_length,primary_rotations_distinct,primary_level_limit,primary_identity,
    Denominator.primary_coprime,primary_denominator_degree,primary_denominator_minimal⟩

/-- Reversing and complementing the word gives a primitive dual with reduced
denominator degree ten. Its limit is again derived from actual finite levels. -/
theorem pham_dual_denominator :
    dualWord=primaryWord.reverse.map (fun b => 1-b) ∧
    dualWord.length=10 ∧ RotationsDistinct dualWord ∧
    IsOrbitLevelLimit dualWord dualSeries ∧
    (Denominator.dualQ:PowerSeries ℚ)*dualSeries=(Denominator.dualR:PowerSeries ℚ) ∧
    IsCoprime Denominator.dualQ Denominator.dualR ∧
    Denominator.dualQ.natDegree=10 ∧
    (∀ A B : ℚ[X], (B:PowerSeries ℚ)*dualSeries=(A:PowerSeries ℚ) → B ≠ 0 → 10 ≤ B.natDegree) :=
  ⟨dual_reverse_complement,dual_length,dual_rotations_distinct,dual_level_limit,dual_identity,
    Denominator.dual_coprime,dual_denominator_degree,dual_denominator_minimal⟩

end DenominatorForest
end

open Prove2MePhamDenominator

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

namespace PhamBridge

theorem decrement_eq (n : ℕ) :
    Prove2MePhamDenominator.decrement n = DenominatorDynamics.decrement n := by
  rcases n with _ | _ | n <;> rfl

theorem forward_eq : Prove2MePhamDenominator.forward = DenominatorDynamics.forward := by
  funext p
  simp only [Prove2MePhamDenominator.forward, DenominatorDynamics.forward,
    DenominatorDynamics.shrink]
  congr 1

theorem cycleSet_eq (w : List ℕ) (k : ℕ) :
    Prove2MePhamDenominator.cycleSet w k = DenominatorForest.cycleSet w k := rfl

theorem zero_iterates (m : ℕ) :
    Multiset.card ((DenominatorDynamics.forward)^[m] (0 : Multiset ℕ)) ≤ 1 := by
  have h1 : DenominatorDynamics.forward 0 = {0} := by decide
  have h2 : DenominatorDynamics.forward {0} = {1} := by decide
  have h3 : DenominatorDynamics.forward {1} = {1} := by decide
  have key : ∀ m, (DenominatorDynamics.forward)^[m] (0 : Multiset ℕ) = 0 ∨
      (DenominatorDynamics.forward)^[m] (0 : Multiset ℕ) = {0} ∨
      (DenominatorDynamics.forward)^[m] (0 : Multiset ℕ) = {1} := by
    intro m
    induction m with
    | zero => exact Or.inl rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h | h <;> rw [h]
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inr h3)
  rcases key m with h | h | h <;> rw [h] <;> simp

theorem level_eq (n k : ℕ) (hk : 0 < k) :
    Prove2MePhamDenominator.Level (Prove2MePhamDenominator.cycleSet Prove2MePhamDenominator.word k) n =
      ↑(DenominatorFinite.firstEntry (DenominatorForest.cycleSet DenominatorForest.primaryWord k) n) := by
  have hsmall : ∀ i, DenominatorForest.primaryWord.getD i 0 ≤ 1 := by
    intro i
    simp only [DenominatorForest.primaryWord, List.getD_eq_getElem?_getD]
    rcases i with _|_|_|_|_|_|_|_|_|_|i <;> simp
  have hlen : DenominatorForest.primaryWord.length = 10 := rfl
  have hp : 0 < DenominatorForest.primaryWord.length := by rw [hlen]; norm_num
  have hL : 2 ≤ DenominatorForest.primaryWord.length * k := by rw [hlen]; omega
  ext q
  rw [Finset.mem_coe, DenominatorFinite.mem_firstEntry _ n q
    (DenominatorForest.cycleSet_positive _ hsmall k hp hk)
    (DenominatorForest.cycleSet_nonempty_parts _ k hL)
    (DenominatorForest.cycleSet_forward _ hsmall k hp hk hL)]
  simp only [Prove2MePhamDenominator.Level, Set.mem_setOf_eq, forward_eq, cycleSet_eq]
  constructor
  · rintro ⟨hpos, hin, hfirst⟩
    refine ⟨hpos, ?_, hin, hfirst⟩
    rintro rfl
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hin
    have hc := congrArg Multiset.card hr
    have hz := zero_iterates n
    change (DenominatorForest.cycleList DenominatorForest.primaryWord k r).length = _ at hc
    rw [DenominatorForest.cycleList_length, hlen] at hc
    omega
  · rintro ⟨hpos, _, hin, hfirst⟩
    exact ⟨hpos, hin, hfirst⟩

theorem orbitLevelLimit_of (H : PowerSeries ℚ)
    (h : DenominatorForest.IsOrbitLevelLimit DenominatorForest.primaryWord H) :
    Prove2MePhamDenominator.OrbitLevelLimit Prove2MePhamDenominator.word H := by
  intro n
  obtain ⟨K, hK⟩ := h n
  refine ⟨max K 1, fun k hk => ?_⟩
  rw [level_eq n k (by omega), Set.ncard_coe_finset]
  exact hK k (le_trans (le_max_left _ _) hk)

theorem den_eq : Prove2MePhamDenominator.denominator = Denominator.primaryQ := by
  unfold Prove2MePhamDenominator.denominator Denominator.primaryQ
  ring

theorem num_eq : Prove2MePhamDenominator.numerator = Denominator.primaryR := by
  unfold Prove2MePhamDenominator.numerator Denominator.primaryR
  ring

end PhamBridge

theorem solution :
    word.length = 10 ∧ RotationsDistinct word ∧
    ∃ H : PowerSeries ℚ, OrbitLevelLimit word H ∧
      (denominator : PowerSeries ℚ)*H=(numerator : PowerSeries ℚ) ∧
      IsCoprime denominator numerator ∧ denominator.natDegree=5 ∧
      ∀ A B : Polynomial ℚ, (B : PowerSeries ℚ)*H=(A : PowerSeries ℚ) →
        B ≠ 0 → 5 ≤ B.natDegree := by
  obtain ⟨hlen, hrot, hlim, hid, hcop, hdeg, hmin⟩ := DenominatorForest.pham_denominator_counterexample
  rw [PhamBridge.den_eq, PhamBridge.num_eq]
  exact ⟨hlen, hrot, _, PhamBridge.orbitLevelLimit_of _ hlim, hid, hcop, hdeg, hmin⟩
