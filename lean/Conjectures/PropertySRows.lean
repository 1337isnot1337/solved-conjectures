import Mathlib.Tactic

/-!
# The ten-row Property S certificate

Row zero encodes the three initial edges, with no block. The other
rows are indexed as in the written construction. Zero in the array
means absent, and a present block records one plus the tail quota.
-/

namespace PropertyS
open Finset

abbrev Block := Fin 5
abbrev Key := Fin 11 × Fin 3

def size : Block → ℕ := ![74,48,57,23,39]

def counts : Fin 11 → Block → ℕ :=
  ![![0,0,0,0,0], ![49,15,0,0,0], ![27,0,41,0,0], ![27,0,0,24,0],
    ![0,35,0,3,0], ![1,0,58,22,0], ![0,49,18,1,0], ![75,1,0,0,8],
    ![0,0,18,0,33], ![0,35,1,0,40], ![49,0,0,22,1]]

def sign (k : Key) := ![false,false,true,true,true,false,false,true,false,true,false] k.1

def usesBlock (k : Key) (i : Block) : Bool := counts k.1 i != 0
def quota (k : Key) (i : Block) : ℕ := counts k.1 i - 1
def firstPt (k : Key) : Fin 4 := ![1,2,3] k.2
def lastPt (k : Key) : Fin 4 := ![2,3,1] k.2

def extra (k : Key) : Finset (Fin 4) :=
  if k.1 = 0 then {0,firstPt k,lastPt k}
  else if sign k then {firstPt k,lastPt k} else {0}

def extraT (k : Key) : Finset (Fin 4) :=
  if k.1 = 0 then {0,firstPt k} else if sign k then {firstPt k} else ∅

def volume (k : Key) := (extra k).card + ∑ i, if usesBlock k i then size i else 0
def tailCount (k : Key) := (extraT k).card + ∑ i, quota k i

theorem sizes_pos : ∀ i, 0 < size i := by decide +kernel

theorem quota_le : ∀ k i, quota k i ≤ size i := by decide +kernel

theorem extra_sub : ∀ k, extraT k ⊆ extra k := by decide +kernel

theorem row_counts : ∀ k, tailCount k < volume k ∧ volume k < 2 * tailCount k ∧
    3 ≤ volume k ∧ volume k ≤ 163 := by
  decide +kernel

theorem shared_extra : ∀ k l, sign k = sign l → ∃ x, x ∈ extra k ∧ x ∈ extra l := by
  decide +kernel

theorem extra_safe : ∀ k l x, x ∈ extraT k → x ∈ extraT l →
    ∃ y, x ≠ y ∧ y ∈ extra k ∧ y ∈ extra l := by
  decide +kernel

theorem across : ∀ k l, sign k = false → sign l = true → ∀ i,
    usesBlock k i → usesBlock l i → quota k i + quota l i ≤ size i ∨
      ∃ j, i ≠ j ∧ usesBlock k j ∧ usesBlock l j := by
  decide +kernel

def Fits (c : Fin 4 → Bool) (d : Block → Bool) (k : Key) (b : Bool) : Prop :=
  (∀ x ∈ extra k, c x = b) ∧ ∀ i, usesBlock k i → d i = b

instance (c : Fin 4 → Bool) (d : Block → Bool) (k : Key) (b : Bool) :
    Decidable (Fits c d k b) := by unfold Fits; infer_instance

set_option maxHeartbeats 2000000 in
theorem bit_cert : ∀ a b c d e f g h i : Bool, ∃ k x,
    Fits ![a,b,c,d] ![e,f,g,h,i] k x := by
  decide +kernel

theorem fits (c : Fin 4 → Bool) (d : Block → Bool) : ∃ k x, Fits c d k x := by
  have he : c = ![c 0,c 1,c 2,c 3] := by funext i; fin_cases i <;> rfl
  have hd : d = ![d 0,d 1,d 2,d 3,d 4] := by funext i; fin_cases i <;> rfl
  rw [he,hd]
  exact bit_cert ..

end PropertyS
