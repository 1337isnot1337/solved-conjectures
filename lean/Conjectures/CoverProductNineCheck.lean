import Conjectures.CoverProductNineDecode

namespace CoverProduct.Nine
open Finset
noncomputable section


open Sat

def allFour := ((univ : Block).erase 0).powersetCard 4

def excludeZero (c : List Literal) : Prop :=
  (choices c).card = 70 ∧ ∀ X ∈ choices c, X.card = 4 ∧ 0 ∉ X

instance (c) : Decidable (excludeZero c) := by unfold excludeZero; infer_instance

def extendsAll (c : List Literal) (T : Block) : Prop :=
  T.card = 3 ∧ ∀ x : Point, x ∉ T → insert x T ∈ choices c

instance (c T) : Decidable (extendsAll c T) := by unfold extendsAll; infer_instance

/-- Check each input clause directly against its set-theoretic meaning. -/
def check (c : List Literal) : Bool :=
  match c with
  | [.neg i, .neg j] => decide (decode i ∩ decode j = ∅)
  | [.pos i] => decide (decode i = {0,1,2,3} ∨ decode i = {0,4,5,6})
  | .pos i :: .pos j :: t =>
    if t.length = 68 then decide (excludeZero c)
    else decide (extendsAll c (decode i ∩ decode j))
  | _ => false

variable {N : Block → Prop}

theorem Form.omit_clause (h : Form N) (c : List Literal) (hc : excludeZero c) :
    (val N).satisfies c := by
  have hs : choices c ⊆ allFour := by
    intro X hx
    obtain ⟨hc,ho⟩ := hc.2 X hx
    exact mem_powersetCard.mpr ⟨fun _ hm => mem_erase.mpr ⟨by grind,mem_univ _⟩,hc⟩
  have hn : allFour.card = 70 := by
    rw [allFour,card_powersetCard,card_erase_of_mem (mem_univ _),card_univ]
    decide
  obtain ⟨A,ha,hk,ho⟩ := h.omitZero
  have he := eq_of_subset_of_card_le hs (by rw [hc.1,hn])
  apply valid_pos ha
  rw [he]
  exact mem_powersetCard.mpr ⟨fun _ hm => mem_erase.mpr ⟨by grind,mem_univ _⟩,hk⟩

theorem Form.valid (h : Form N) (c : List Literal) (hc : check c = true) :
    (val N).satisfies c := by
  unfold check at hc
  split at hc
  · rename_i i j
    have he := of_decide_eq_true hc
    intro hi hj
    exact (h.meet _ _ hi hj).ne_empty he
  · rename_i i
    intro hi
    apply hi
    change N (decode i)
    rcases of_decide_eq_true hc with he | he
    · rw [he];exact h.first
    rw [he];exact h.second
  · split at hc
    · exact h.omit_clause _ (of_decide_eq_true hc)
    have he := of_decide_eq_true hc
    obtain ⟨x,hx,hu⟩ := h.extend _ he.1
    exact valid_pos hu (he.2 x hx)
  · contradiction

end
end CoverProduct.Nine
