import Conjectures.JointWordSwitch

/-! When a selected generator is traversed in reverse, the cut lies at the
next phase. At that phase keep the color read through the full incoming
prefix, even at a wrap. This gives an exact label identity at the expense
of at most two exceptional sets per step in the coloring test. -/

namespace FerayNonpower.Joint

open Finset Equiv
open scoped Classical
noncomputable section

namespace Circuits

variable {I A V C : Type*} (c : Circuits I A) {target : A → Bool}
  (b : {a // target a = true})

/-- Positions using the selected generator in either direction. -/
def hit (i : I) : Prop := c.name i = b.val ∨ c.name i = c.flip b.val

def source (i : I) : I := if c.name i = b.val then c.next i else i

private theorem apart (i : I) (hn : c.name i = b.val) :
    c.name (c.next i) ≠ c.flip b.val := by
  have h := c.reduced (c.next i)
  rwa [Equiv.symm_apply_apply,hn] at h

theorem source_injective {i j : I} (hi : c.hit b i) (hj : c.hit b j)
    (he : c.source b i = c.source b j) : i = j := by
  unfold source at he
  split at he <;> split at he
  · exact c.next.injective he
  · next h₁ h₂ =>
    subst j
    exact (c.apart b i h₁ (hj.resolve_left h₂)).elim
  · next h₁ h₂ =>
    subst i
    exact (c.apart b j h₂ (hi.resolve_left h₁)).elim
  · exact he

theorem source_permutation [Finite I] :
    ∃ e : Perm I, ∀ i, c.hit b i → e i = c.source b i := by
  obtain ⟨e,he⟩ := Perm.exists_extending_pair
    (fun i : {i // c.hit b i} => i.val) (fun i => c.source b i.val) Subtype.val_injective
    (fun i j h => Subtype.ext (c.source_injective b i.property j.property h))
  exact ⟨e,fun i hi => he ⟨i,hi⟩⟩

variable {c} (ht : ∀ a, target (c.flip a) = !target a)
  (g : {a // target a = true} → Perm V) (q : I → Perm C)

/-- Enter a selected negative step's terminal phase through the actual edge. -/
def shifted (x : V → I → C) (v : V) (j : I) : C :=
  if c.name (c.next.symm j) = b.val then
    x ((follow ht g (c.name (c.next.symm j))).symm v) (c.next.symm j)
  else x v j

def restore (c : Circuits I A) (b : {a // target a = true}) (q : I → Perm C)
    (j : I) : Perm C :=
  if c.name (c.next.symm j) = b.val then q (c.next.symm j) else 1

def shiftedTwist (c : Circuits I A) (b : {a // target a = true}) (q : I → Perm C)
    (i : I) : Perm C :=
  (if c.name i = b.val then 1 else q i) * c.restore b q i

variable {ht g q} {x : V → I → C} {B : ℕ}

theorem Follows.restore (h : Follows ht g q x B) (j : I) :
    ∃ E : Finset V, E.card ≤ B ∧ ∀ v ∉ E,
      x v j = c.restore b q j (shifted b ht g x v j) := by
  by_cases he : c.name (c.next.symm j) = b.val
  · let i := c.next.symm j
    let f := follow ht g (c.name i)
    obtain ⟨E,hE,hf⟩ := h i
    refine ⟨E.map f.toEmbedding,by simpa using hE,?_⟩
    intro v hv
    have h₁ := hf (f.symm v) (fun hvi =>
      hv (mem_map.mpr ⟨f.symm v,hvi,f.apply_symm_apply v⟩))
    change x (f (f.symm v)) (c.next (c.next.symm j)) = q i (x (f.symm v) i) at h₁
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h₁
    rw [Circuits.restore,shifted,ite_eq_left he,ite_eq_left he]
    exact h₁
  · exact ⟨∅,by simp,fun v _ => by simp [Circuits.restore,shifted,he]⟩

theorem Follows.shifted (h : Follows ht g q x B) :
    Follows ht g (c.shiftedTwist b q) (Circuits.shifted b ht g x) (B + B) := by
  intro i
  obtain ⟨E,hE,he⟩ := h i
  obtain ⟨D,hD,hd⟩ := h.restore b i
  refine ⟨E ∪ D, (card_union_le _ _).trans (Nat.add_le_add hE hD), ?_⟩
  intro v hv
  rw [shiftedTwist, Perm.mul_apply, ← hd v (fun hvi => hv (mem_union_right _ hvi))]
  conv_lhs => unfold Circuits.shifted
  rw [Equiv.symm_apply_apply]
  by_cases h₁ : c.name i = b.val
  · simp [h₁]
  · simpa [h₁] using he v (fun hvi => hv (mem_union_left _ hvi))

variable [Fintype I] (ht g) (s : c.Starts)

/-- At a source, pull the label back through the prefix before a positive
step or through the prefix including a negative step. -/
def mark (v : V) (i : I) : V :=
  (walk ht g (s.base i) (if c.name i = b.val then offset s i + 1 else offset s i)).symm v

theorem shifted_at_source (colors : I → V → C) (v : V) {i : I} (hi : c.hit b i) :
    shifted b ht g (row ht g s colors) v (c.source b i) =
    colors (s.base i) (mark b ht g s v i) := by
  by_cases hn : c.name i = b.val
  · unfold source mark
    rw [ite_eq_left hn,ite_eq_left hn,shifted,Equiv.symm_apply_apply,ite_eq_left hn,
      walk,forward,reached]
    rfl
  · have hp : c.name (c.next.symm i) ≠ b.val := fun e =>
      c.reduced i ((hi.resolve_left hn).trans (congrArg c.flip e.symm))
    unfold source mark
    rw [ite_eq_right hn,ite_eq_right hn,shifted,ite_eq_right hp]
    rfl

theorem shifted_marginal [Fintype V] [Fintype C] (colors : I → V → C) (y : I → C) (i : I) :
    cylinder (empirical (shifted b ht g (row ht g s colors))) y {i} =
      (∑ v, if colors (s.base i) v = y i then (1 : ℝ) else 0) / Fintype.card V := by
  let j := c.next.symm i
  let f := follow ht g (c.name j)
  let e : Perm V := if c.name j = b.val
    then (f * walk ht g (s.base j) (offset s j)).symm
    else (walk ht g (s.base i) (offset s i)).symm
  have hb : s.base j = s.base i := by simpa [j] using (s.fixed j).symm
  have hr (v : V) : shifted b ht g (row ht g s colors) v i = colors (s.base i) (e v) := by
    change (if c.name j = b.val then row ht g s colors (f.symm v) j
      else row ht g s colors v i) = _
    unfold e
    by_cases hh : c.name j = b.val
    · rw [ite_eq_left hh,ite_eq_left hh,row,hb]; rfl
    · rw [ite_eq_right hh,ite_eq_right hh]; rfl
  rw [empirical_cylinder]
  congr 1
  rw [← Equiv.sum_comp e (fun v => if colors (s.base i) v = y i then (1 : ℝ) else 0)]
  exact sum_congr rfl fun v _ => if_congr (by simp [hr]) rfl rfl
end Circuits

end
end FerayNonpower.Joint
