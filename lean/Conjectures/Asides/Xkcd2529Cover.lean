import Conjectures.Asides.Xkcd2529Band

/-! # Soundness of discarding sites which future pieces cannot touch -/

namespace MarbleWalk.Sweep.Band
variable {d : Axis} {l : ℕ} {P : Path} {x : ℕ} {b : Band} {t : State}

structure Models (b : Band) (d : Axis) (l : ℕ) (t : State) (P : Path) (x : ℕ) : Prop where
  simple : P.Nodup
  reads : ∀ (j : ℕ) (q : Point), d.localPt q → b.active t (j*b.step+d.idx q) →
    (d.pos (l+j)+q ∈ P ↔ x.testBit (j*b.step+d.idx q) = true)

theorem empty (b : Band) (d : Axis) (l : ℕ) (t : State) : b.Models d l t [] 0 :=
  ⟨by simp,by simp⟩

theorem Models.move (hm : b.Models d l t P x) (hs : b.safe)
    {a : Rule} (ha : a ∈ rules t) :
    b.Models d (l+a.move) a.dest P (b.advance a x) := by
  refine ⟨hm.simple,?_⟩
  intro j q hq hi
  rw [advance,kept b _ hi,Nat.testBit_shiftRight,Nat.add_assoc l a.move j]
  have he := b.inherit_bit hs ha hi
  rw [← Nat.add_assoc (a.move*b.step),← add_mul] at he ⊢
  exact hm.reads _ _ hq he

variable {a : Rule} {c : Letter} {w : Path}

theorem at_site (hr : b.represents d) (hw : w ∈ d.letters c) (j : ℕ) {q : Point}
    (hq : d.localPt q) :
    d.pos (l+j)+q ∈ shift (d.pos l) w ↔ (d.bits w).testBit (j*b.step+d.idx q) = true := by
  rw [Axis.pos_add,add_assoc,shift_mem,Axis.bits_at,hr.1]
  refine exists_congr fun p => and_congr_right fun hp => ?_
  rw [add_right_inj,eq_comm,d.digit ((d.small_letter hw).2 p hp) hq,eq_comm]

private theorem disjoint_bits (x y : ℕ) :
    x &&& y = 0 ↔ ∀ i, y.testBit i = true → x.testBit i ≠ true := by
  constructor
  · intro h i hy hx
    have he := congrArg (fun a : ℕ => a.testBit i) h
    simp [Nat.testBit_and,hx,hy] at he
  intro h
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hy : y.testBit j = true
  · simp [Nat.testBit_and,h j hy]
  simp [Nat.testBit_and,hy]

theorem Models.clean (hm : b.Models d l t P x) (hs : b.safe) (hr : b.represents d)
    (ha : a ∈ rules t) (hc : c ∈ a.letters) (hw : w ∈ d.letters c) :
    (P ++ shift (d.pos l) w).Nodup ↔ x &&& d.bits w = 0 := by
  have each (p : Point) (hp : p ∈ w) :
      d.pos l+p ∈ P ↔ x.testBit (d.idx p) = true := by
    have hu := b.uses hs ha hr hc hw hp
    simpa using hm.reads 0 p ((d.small_letter hw).2 _ hp) (by simpa using hu)
  rw [List.nodup_append,and_iff_right hm.simple,
    and_iff_right ((shift_nodup _ _).mpr (d.small_letter hw).1),disjoint_bits]
  constructor
  · intro h i hi ht
    obtain ⟨p,hp,rfl⟩ := (d.bits_at w _).mp hi
    exact h _ ((each p hp).mpr ht) _ (shift_mem.mpr ⟨p,hp,rfl⟩) rfl
  intro h y hy z hz he
  obtain ⟨p,hp,rfl⟩ := shift_mem.mp hz
  exact h _ ((d.bits_at w _).mpr ⟨p,hp,rfl⟩) ((each p hp).mp (he ▸ hy))

theorem Models.take (hm : b.Models d l t P x) (hs : b.safe) (hr : b.represents d)
    (ha : a ∈ rules t) (hc : c ∈ a.letters) (hw : w ∈ d.letters c) (he : x &&& d.bits w = 0) :
    b.Models d l t (P ++ shift (d.pos l) w) (x ||| d.bits w) := by
  refine ⟨(hm.clean hs hr ha hc hw).mpr he,?_⟩
  intro j q hq hi
  rw [List.mem_append,hm.reads j q hq hi,at_site hr hw j hq,Nat.testBit_or,Bool.or_eq_true]

end MarbleWalk.Sweep.Band
