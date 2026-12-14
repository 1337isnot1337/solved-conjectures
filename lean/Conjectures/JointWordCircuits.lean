import Conjectures.JointWordCover

/-! Signed incidences in a disjoint union of circuits. The two names at a phase
are the next letter and the inverse of the previous letter. The edge pairing
works on loops too and does not require separate nonempty letter classes. -/

namespace FerayNonpower.Joint

open Finset
open scoped Classical
noncomputable section

/-- `next` runs through the cycles of the list of words in order of application.
The alphabet consists of oriented generator names. -/
structure Circuits (I A : Type*) where
  next : Equiv.Perm I
  name : I → A
  flip : A → A
  invol : Function.Involutive flip
  reduced : ∀ i, name i ≠ flip (name (next.symm i))

namespace Circuits

variable {I A : Type*} (c : Circuits I A)

def back (i : I) : A := c.flip (c.name (c.next.symm i))

theorem back_next (i : I) : c.back (c.next i) = c.flip (c.name i) := by
  simp [back]

theorem name_prev (i : I) : c.name (c.next.symm i) = c.flip (c.back i) :=
  (c.invol _).symm

variable [Fintype I]

def port (a : A) : Finset I := univ.filter (fun i => c.name i = a ∨ c.back i = a)

@[simp] theorem mem_port (a : A) (i : I) :
    i ∈ c.port a ↔ c.name i = a ∨ c.back i = a := by simp [port]

theorem twofold [Fintype A] : Twofold c.port := by
  intro i
  have he : (univ.filter fun a => i ∈ c.port a) = {c.name i, c.back i} := by
    ext a; simp [eq_comm]
  rw [he, card_pair (show c.name i ≠ c.back i from c.reduced i)]

def go (a : A) (i : I) : I := if c.name i = a then c.next i else c.next.symm i

omit [Fintype I] in
theorem go_name (i : I) : c.go (c.name i) i = c.next i := by simp [go]

omit [Fintype I] in
theorem go_back (i : I) : c.go (c.back i) i = c.next.symm i := by
  simp [go, show c.name i ≠ c.back i from c.reduced i]

theorem go_mem {a : A} {i : I} (hi : i ∈ c.port a) : c.go a i ∈ c.port (c.flip a) := by
  rcases (c.mem_port a i).mp hi with rfl|rfl
  · rw [c.go_name, c.mem_port]
    exact Or.inr (c.back_next i)
  · rw [c.go_back, c.mem_port]
    exact Or.inl (c.name_prev i)

theorem go_reverse {a : A} {i : I} (hi : i ∈ c.port a) : c.go (c.flip a) (c.go a i) = i := by
  rcases (c.mem_port a i).mp hi with rfl|rfl
  · rw [c.go_name, ← c.back_next, c.go_back, Equiv.symm_apply_apply]
  · rw [c.go_back, ← c.name_prev, c.go_name, Equiv.apply_symm_apply]

def pairing (a : A) : {i // i ∈ c.port a} ≃ {i // i ∈ c.port (c.flip a)} where
  toFun i := ⟨_, c.go_mem i.property⟩
  invFun j := ⟨c.go (c.flip a) j, by simpa only [c.invol a] using c.go_mem j.property⟩
  left_inv i := Subtype.ext (c.go_reverse i.property)
  right_inv j := Subtype.ext (by simpa only [c.invol a] using c.go_reverse j.property)

def move (a : A) : Equiv.Perm I := (c.pairing a).extendSubtype

theorem move_mem {a : A} {i : I} (hi : i ∈ c.port a) : c.move a i = c.go a i :=
  Equiv.extendSubtype_apply_of_mem (c.pairing a) i hi

theorem move_port (a : A) :
    (c.port a).map (c.move a).toEmbedding = c.port (c.flip a) := by
  ext j
  rw [mem_map]
  constructor
  · rintro ⟨i,hi,rfl⟩
    rw [Equiv.toEmbedding_apply, c.move_mem hi]
    exact c.go_mem hi
  · intro hj
    obtain ⟨i,hi⟩ := (c.pairing a).surjective ⟨j,hj⟩
    exact ⟨i,i.property,(c.move_mem i.property).trans (congrArg Subtype.val hi)⟩

end Circuits

end
end FerayNonpower.Joint
