import Conjectures.CompoundTraceAssignBound
import Conjectures.CompoundTraceBinaryCompare

/-! Bit tests for an alternating search. Store the two nonnegative
labels u and −v. A tight pair satisfies u = (−v) + price. -/

namespace CompoundTrace.AssignmentSolver
open Finset RandomTape.Binary RandomTape.Encoding

def inc (x : List Bool) (b : Bool) : Node :=
  let t := add x (word x.length 0).bits b
  ⟨t.bits, t.work + x.length⟩

theorem inc_word {a w : ℕ} {b : Bool} (h : a + digit b < 2^w) :
    inc (word w a).bits b = ⟨(word w (a + digit b)).bits,6*w⟩ := by
  have ha := read_word (show a < 2^w by omega)
  have hz := read_word (show 0 < 2^w by positivity)
  have hl := (word_shape w a).1
  have ht := (word_shape w 0).1
  obtain ⟨hr,he,hw⟩ := add_spec (word w a).bits (word w 0).bits b (by omega)
    (by rwa [ha,hz,add_zero,hl])
  rw [ha,hz,add_zero] at hr
  rw [hl] at he hw
  have hb := word_read (add (word w a).bits (word w 0).bits b).bits
  rw [hr,he] at hb
  dsimp only [inc]
  rw [hl,hw,← hb,show 5*w+w=6*w by omega]

def support (x : List Bool) : Test :=
  let t := cmp x (word x.length 0).bits true
  ⟨!t.yes,t.work + x.length + 1⟩

theorem support_eq {x : ℚ} (hx : 0 ≤ x) {b : ℕ} (hb : x.num.natAbs.size ≤ b) :
    support (word b x.num.natAbs).bits = ⟨decide (0 < x),6*b+1⟩ := by
  have hp := Rat.num_nonneg.mpr hx
  have he : ¬ x.num.natAbs ≤ 0 ↔ 0 < x := by rw [← Rat.num_pos]; omega
  dsimp only [support]
  rw [(word_shape b _).1,cmp_word hb (by simp)]
  simp [← he,show 5*b+b=6*b by omega]

def pair (a b : List Bool) (pos diag : Bool) : Test :=
  let t := inc b (!pos)
  let x := cmp a t.bits true
  let y := cmp t.bits a true
  ⟨(pos || diag) && x.yes && y.yes, t.work+x.work+y.work+4⟩

variable {I : Type} {Q : I → I → ℚ} {s : State I}

theorem pair_eq [LinearOrder I] {n : ℕ} (hb : Bounded s n) (i j : I) :
    pair (word (n+1) (s.u i).toNat).bits (word (n+1) (-s.v j).toNat).bits
      (decide (0 < Q j i)) (decide (j = i)) =
        ⟨decide (tight Q s i j),16*(n+1)+4⟩ := by
  have hi := hb i
  have hj := hb j
  have hlt : n+1 < 2^(n+1) := Nat.lt_two_pow_self
  have hd : digit (!decide (0 < Q j i)) ≤ 1 := by unfold digit; split <;> decide
  have hw : (-s.v j).toNat + digit (!decide (0 < Q j i)) < 2^(n+1) := by omega
  have ha := Nat.size_le.mpr (show (s.u i).toNat < 2^(n+1) by omega)
  have hc := Nat.size_le.mpr hw
  dsimp only [pair]
  rw [inc_word hw,cmp_word ha hc,cmp_word hc ha]
  dsimp only
  congr 1
  · apply Bool.eq_iff_iff.mpr
    by_cases h : 0 < Q j i
    · simp [tight,allowed,price,h,digit]
      omega
    by_cases e : j = i
    · subst j
      simp [tight,allowed,price,h,digit]
      omega
    simp [tight,allowed,e,h]
  · omega

end CompoundTrace.AssignmentSolver
