module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridSlice.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Word
public import Conjectures.Erdos66GridChange

/-! Read a position of any earlier word. Restricted digits are placed
at their starting bit. Their remaining bits contribute identity factors.
The cutoff y only clips free bits. In particular y=0 gives the zero-free-bit
projection without imposing any condition on a restricted digit. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66
open Digit

abbrev Library := ℕ → ℕ → Word

def Radices (A : Library) : Prop := ∀ x w, (A x w).q = 2^w

namespace Word

def frozen (w : ℕ) : Word :=
  let F := (free w)
  ⟨F.q, {F.tile with D := {0}, lt := fun x hx ↦ by rw [mem_singleton.mp hx]; exact F.pos}, F.periodic⟩

@[simp] theorem frozen_q (w : ℕ) : (frozen w).q = 2^w := rfl
theorem frozen_D (w : ℕ) : (frozen w).D = {0} := rfl
theorem frozen_code (w x : ℕ) : (frozen w).code x = x%(2^w) := rfl

theorem frozen_join (w r : ℕ) : (frozen w).join (frozen r) = frozen (w+r) := by
  refine ext (pow_add _ _ _).symm ?_ ?_
  · intro x
    simp [join_D, frozen_D, packSet, pack]
  intro x
  exact congrArg (fun W ↦ W.code x) (free_join w r)

theorem frozen_zero : frozen 0 = free 0 := by
  refine ext rfl (fun x ↦ ?_) (fun _ ↦ rfl)
  simp [frozen_D, free_D]

theorem gather_frozen {f : ℕ → Word} {x w : ℕ}
    (h : ∀ i, x ≤ i → i < x+w → f i = frozen 1) :
    gather f x w = frozen w := by
  induction w with
  | zero => rw [gather, frozen_zero]
  | succ w ih =>
    rw [gather, ih (fun i hi hi' ↦ h i hi (by omega)), h _ (by omega) (by omega), frozen_join]

end Word

namespace Grid
variable (g : Grid) (A : Library)

def inside (i : ℕ) : Prop := ∃ x w, g.Restricted x w ∧ x < i ∧ i < x+w

def atom (y i : ℕ) : Word :=
  if h : ∃ w, g.Restricted i w then A i h.choose
  else if g.inside i then Word.free 0
  else if i < y then Word.free 1 else Word.frozen 1

def slice (y x w : ℕ) : Word := Word.gather (g.atom A y) x w
def full (x w : ℕ) : Word := g.slice A (x+w) x w
def lower : Word := g.full A 0 g.m

theorem slice_add (y x w r : ℕ) :
    g.slice A y x (w+r) = (g.slice A y x w).join (g.slice A y (x+w) r) :=
  Word.gather_add _ _ _ _

theorem slice_zero (y x : ℕ) : g.slice A y x 0 = Word.free 0 := rfl

theorem full_zero (x : ℕ) : g.full A x 0 = Word.free 0 := rfl

theorem full_eq {x w y : ℕ} (h : x+w ≤ y) :
    g.full A x w = g.slice A y x w := by
  apply Word.gather_eq
  intro i _ hi
  simp only [atom, hi, hi.trans_le h, ↓reduceIte]

theorem full_add (x w r : ℕ) :
    g.full A x (w+r) = (g.full A x w).join (g.full A (x+w) r) := by
  rw [full, slice_add, full_eq g A (by omega : x+w ≤ x+(w+r)), full, add_assoc]

variable {g} {x w : ℕ}

theorem Restricted.start (hr : g.Restricted x w) (y : ℕ) : g.atom A y x = A x w := by
  have h : ∃ z, g.Restricted x z := ⟨w,hr⟩
  rw [atom, dite_eq_left h, h.choose_spec.1.unique hr.1]

theorem inside.atom_unit {i : ℕ} (h : g.inside i) (y : ℕ) :
    g.atom A y i = Word.free 0 := by
  have hn : ¬∃ w, g.Restricted i w := by
    obtain ⟨x,w,hr,h₁,h₂⟩ := h
    rintro ⟨z,hz⟩
    exact h₂.not_ge (hr.1.before hz.1 h₁)
  rw [atom, dite_eq_right hn, ite_eq_left h]

theorem Restricted.word (hr : g.Restricted x w) (v : g.Valid) (y : ℕ) :
    g.slice A y x w = A x w := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (v.l_pos.trans_le (hr.1.range v).1).ne'
  rw [Nat.succ_eq_one_add] at hr ⊢
  rw [slice_add, slice, Word.gather_one, hr.start, slice,
    Word.gather_const (n := 0) (by
      intro i h₁ h₂
      exact inside.atom_unit A ⟨x,1+w,hr,by omega,by omega⟩ y), mul_zero, Word.join_empty]

theorem Restricted.full (hr : g.Restricted x w) (v : g.Valid) :
    g.full A x w = A x w := hr.word A v _

theorem Released.atom {i : ℕ} (hr : g.Released x w) (v : g.Valid)
    (h₁ : x ≤ i) (h₂ : i < x+w) (y : ℕ) :
    g.atom A y i = if i < y then Word.free 1 else Word.frozen 1 := by
  have hn : ¬∃ z, g.Restricted i z := by
    rintro ⟨z,hz⟩
    exact hr.excludes hz h₁ h₂ (v.l_pos.trans_le (hz.1.range v).1)
  have hi : ¬ g.inside i := by
    rintro ⟨a,z,hz,ha,hz'⟩
    have ho := hz.outside
    have he := hz.1.end_le
    unfold Released at hr
    omega
  rw [Grid.atom, dite_eq_right hn, ite_eq_right hi]

theorem Released.all_free (hr : g.Released x w) (v : g.Valid) {y : ℕ} (hy : x+w ≤ y) :
    g.slice A y x w = Word.free w := by
  simpa only [slice, mul_one] using Word.gather_const (f := g.atom A y) (n := 1) (x := x) (w := w)
    (fun _ h₁ h₂ ↦ (hr.atom A v h₁ h₂ y).trans (ite_eq_left (h₂.trans_le hy)))

theorem Released.full (hr : g.Released x w) (v : g.Valid) :
    g.full A x w = Word.free w := hr.all_free A v le_rfl

theorem Released.frozen (hr : g.Released x w) (v : g.Valid) {y : ℕ} (hy : y ≤ x) :
    g.slice A y x w = Word.frozen w := by
  apply Word.gather_frozen
  exact fun _ h₁ h₂ ↦ (hr.atom A v h₁ h₂ y).trans (ite_eq_right (not_lt.mpr (hy.trans h₁)))

theorem Released.clip (hr : g.Released x w) (v : g.Valid) (y : ℕ) :
    let k := min w (y-x)
    g.slice A y x w = (Word.free k).join (Word.frozen (w-k)) := by
  dsimp only
  by_cases hy : y ≤ x
  · rw [hr.frozen A v hy, Nat.sub_eq_zero_of_le hy, Nat.min_zero, Nat.sub_zero, Word.empty_join]
  let k := min w (y-x)
  have e : k+(w-k) = w := by omega
  have hL : g.Released x k := by unfold Released at hr ⊢; omega
  have hR : g.Released (x+k) (w-k) := by unfold Released at hr ⊢; omega
  rw [← e, slice_add, e]
  rw [hL.all_free A v (by omega : x+k ≤ y)]
  by_cases hw : w ≤ y-x
  · have ek : k = w := min_eq_left hw
    rw [ek, min_eq_left hw, Nat.sub_self, slice_zero, Word.frozen_zero]
  · rw [hR.frozen A v (by omega : y ≤ x+k)]

end Grid
end Erdos66
