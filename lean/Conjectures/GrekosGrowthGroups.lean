import Conjectures.GrekosOrderGrowth.Cyclic
import Conjectures.GrekosGrowthLift
import Conjectures.GrekosGrowthMark
import Conjectures.GrekosGrowthSeparation

/-! Adjoin one block to an arbitrary ordinary period. The new mark
obeys all earlier restrictions. The new restriction separates it
even if summands below the old cutoff are admitted without tests. -/

namespace GrekosOrderGrowth
open Block

theorem new_block {P : Set ℕ} {h m : ℕ} (hh : 3 ≤ h) (op : Ordinary P h m) (R : ℕ) :
    ∃ Q X M b, NewBlock P Q h m R X M b := by
  obtain ⟨M,hm,B,lt,zero,full,exclude⟩ := cyclic h hh
  have s : Alphabet h M B := ⟨hm,lt,zero,full,exclude⟩
  obtain ⟨X,hd,hi,hw⟩ := threshold (h:=h) op.pos (by omega) R
  have hx : 0 < X := Nat.zero_lt_of_lt hi
  let L := 4*h+1
  let Q := ordinary P X M B L
  let b := mark X M (4*h) L
  have sep : Separated {x | x ≤ R ∨ x ∈ Q} h (place X M L) b :=
    separation s hi (by unfold L; omega) fun _ hj =>
      mark_digit hx (by omega : 4*h < M) hj
  refine ⟨Q,X,place X M L,b,ordinary_full op (by omega) hx hd s L,
    hd.trans (start_dvd _),hi,mark_large _ _ (by omega) (by unfold L; omega),
    mark_old op hd _ _ _,strict_mark hh sep,fun _ hq => hq.1,?_,
    fun _ hn => cover op (by omega) hd hi hw.le s L hn,sep⟩
  intro n hn hp
  exact ⟨hp,by simp [bad_small s hn]⟩

end GrekosOrderGrowth
