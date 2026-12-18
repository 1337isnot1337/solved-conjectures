import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

/-!
# The two-grid construction for Erdős 917

A variant with paths in place of odd cycles. Each end of a path forbids
one of two auxiliary colors, with incompatible phases. Every possible
position of a break in the alternation is therefore a potential marked
row or column. This works for both parities of the side length.

The edges are specified by the family of colorings after one deletion.
Outside the complete join of the grids, we admit any edge whose endpoints
always have different colors in this family.
-/

noncomputable section
namespace Erdos917

variable {t m : ℕ}

abbrev Hue (t : ℕ) := Option (Fin t ⊕ Bool)
abbrev Cell (t m : ℕ) := Fin t × Fin m × Fin m
abbrev V (t m : ℕ) := Hue t ⊕ Bool ⊕ (Fin t × Bool) ⊕ (Fin t × Bool × Fin m) ⊕ Cell t m

def pal (a : Hue t) : V t m := .inl a
def sel (b : Bool) : V t m := .inr (.inl b)
def gate (i : Fin t) : V t m := .inr (.inr (.inl (i, true)))
def block (i : Fin t) : V t m := .inr (.inr (.inl (i, false)))
def line (i : Fin t) (b : Bool) (x : Fin m) : V t m :=
  .inr (.inr (.inr (.inl (i, b, x))))
def cell (a : Cell t m) : V t m := .inr (.inr (.inr (.inr a)))

def base (i : Fin t) : Hue t := some (.inl i)
def free (b : Bool) : Hue t := some (.inr b)

structure Spares (t : ℕ) where
  get : Fin t → Bool → Fin t
  inj : ∀ i, Function.Injective (get i)
  avoid : ∀ i b, get i b ≠ i

theorem spares_exists (ht : 3 ≤ t) : Nonempty (Spares t) := by
  let f (i : Fin t) : Bool → Fin t := fun b =>
    if i.val = 0 then if b then ⟨1, by omega⟩ else ⟨2, by omega⟩
    else if b then ⟨0, by omega⟩ else if i.val = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  refine ⟨f, ?_, ?_⟩
  · intro i a b h
    cases a <;> cases b <;> simp [f] at * <;> split_ifs at h <;> simp [Fin.ext_iff] at h
  · intro i b
    cases b <;> simp [f] <;> split_ifs <;> simp [Fin.ext_iff] <;> omega

structure State (t m : ℕ) where
  l : Cell t m
  r : Cell t m
  ne : l.1 ≠ r.1

namespace State

variable (w : State t m)

def active (i : Fin t) : Prop := i = w.l.1 ∨ i = w.r.1
instance (i : Fin t) : Decidable (w.active i) := by unfold active; infer_instance
def dir (i : Fin t) : Bool := decide (i = w.l.1)
def target (i : Fin t) : Fin m × Fin m := if i = w.l.1 then w.l.2 else w.r.2
def index (i : Fin t) (row : Bool) := if row then (w.target i).1 else (w.target i).2
def mark (i : Fin t) (row : Bool) : Hue t :=
  if row then (if w.active i then base i else free true) else free (w.dir i)

def entry (a : Cell t m) : Hue t :=
  if w.active a.1 ∧ a.2.1 = (w.target a.1).1 then
    if a.2.2 = (w.target a.1).2 then none else free (w.dir a.1)
  else base a.1

theorem entry_none (a : Cell t m) : w.entry a = none ↔ a = w.l ∨ a = w.r := by
  rcases a with ⟨i, x, y⟩
  have h := w.ne
  by_cases hl : i = w.l.1
  · subst i
    simp [entry, active, target, base, free, Prod.ext_iff, h]
    split_ifs <;> simp_all
  · simp [entry, active, target, base, free, Prod.ext_iff, hl]
    split_ifs <;> grind

theorem conflict {a b : Cell t m} (hab : a.1 ≠ b.1) (h : w.entry a = w.entry b) :
    (a = w.l ∧ b = w.r) ∨ (a = w.r ∧ b = w.l) := by
  have hz : w.entry a = none := by
    by_contra hne
    have hd : w.active a.1 → w.active b.1 → w.dir a.1 ≠ w.dir b.1 := by
      simp only [active, dir, ne_eq, decide_eq_decide]
      grind
    have hb : w.entry b ≠ none := h ▸ hne
    unfold entry at h hne hb
    split_ifs at h <;> simp [base, free, hab] at h <;> grind
  rw [hz] at h
  have ha := (w.entry_none a).mp hz
  have hb := (w.entry_none b).mp h.symm
  grind

end State

def phase (x : Fin m) := decide (x.val % 2 = 0)

def paint {α : Type} (f : Bool → α) (j : Fin m) (z : α) (x : Fin m) : α :=
  if x < j then f (phase x) else if x = j then z else f (!phase x)

theorem paint_step {α : Type} (f : Bool → α) (hf : Function.Injective f) (j : Fin m)
    (z : α) (hz : ∀ b, f b ≠ z) {x y : Fin m} (h : y.val = x.val + 1) :
    paint f j z x ≠ paint f j z y := by
  have he : phase y = !phase x := by
    unfold phase
    by_cases hx : x.val % 2 = 0
    · have hy : y.val % 2 ≠ 0 := by omega
      simp [hx, hy]
    · have hy : y.val % 2 = 0 := by omega
      simp [hx, hy]
  unfold paint
  rw [he, Bool.not_not]
  split_ifs <;> first | omega | exact hz _ | exact (hz _).symm | (intro h'; apply hf at h'; simp at h')

theorem path_forces_mark {α : Type} {ι : Type} (hm : 0 < m)
    (d : Fin m → α) (f : Bool → α) (j : ι → Fin m) (z : ι → α)
    (hc : ∀ x, ∃ w, d x = paint f (j w) (z w) x)
    (hp : ∀ x y : Fin m, y.val = x.val + 1 → d x ≠ d y) :
    ∃ x w, d x = z w := by
  by_contra! hn
  have aux : ∀ (n : ℕ) (h : n < m), d ⟨n,h⟩ = f (phase ⟨n,h⟩) ∧
      ∃ w, n < (j w).val := by
    intro n h
    induction n with
    | zero =>
      obtain ⟨w, hw⟩ := hc ⟨0,h⟩
      unfold paint at hw
      split_ifs at hw with hlt he
      · exact ⟨hw, w, hlt⟩
      · exact (hn _ _ hw).elim
      · simp [Fin.lt_def, Fin.ext_iff] at hlt he
        omega
    | succ n ih =>
      obtain ⟨heq, _⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := hc ⟨n+1,h⟩
      unfold paint at hw
      split_ifs at hw with hlt he
      · exact ⟨hw, w, hlt⟩
      · exact (hn _ _ hw).elim
      exfalso
      apply hp ⟨n, by omega⟩ ⟨n+1,h⟩ rfl
      rw [heq, hw]
      congr 1
      change decide (n % 2 = 0) = !decide ((n+1) % 2 = 0)
      by_cases hn' : n % 2 = 0
      · have hh : (n+1) % 2 ≠ 0 := by omega
        simp [hn', hh]
      · have hh : (n+1) % 2 = 0 := by omega
        simp [hn', hh]
  obtain ⟨_, w, hw⟩ := aux (m-1) (by omega)
  omega

variable (s : Spares t)

def code (w : State t m) : V t m → Hue t
  | .inl a => a
  | .inr (.inl b) => base (if b then w.l.1 else w.r.1)
  | .inr (.inr (.inl (i,b))) =>
    if b then (if w.active i then free true else base i) else free (!w.dir i)
  | .inr (.inr (.inr (.inl (i,b,x)))) =>
    paint (fun a => base (s.get i a)) (w.index i b) (w.mark i b) x
  | .inr (.inr (.inr (.inr a))) => w.entry a

def Cross (x y : V t m) : Prop :=
  ∃ a b : Cell t m, a.1 ≠ b.1 ∧ x = cell a ∧ y = cell b

def grid (m : ℕ) : SimpleGraph (V t m) where
  Adj x y := (x ≠ y ∧ ∀ w, code s w x ≠ code s w y) ∨ Cross x y
  symm := by
    constructor
    rintro x y (⟨hne,h⟩ | ⟨a,b,hab,rfl,rfl⟩)
    · exact .inl ⟨hne.symm, fun w => (h w).symm⟩
    · exact .inr ⟨b,a,hab.symm,rfl,rfl⟩
  loopless := by
    constructor
    rintro x (⟨hne,_⟩ | ⟨a,b,hab,rfl,h⟩)
    · exact hne rfl
    · simp only [cell, Sum.inr.injEq] at h
      exact hab (congrArg Prod.fst h)

theorem sole_conflict (w : State t m) {x y : V t m} (h : (grid s m).Adj x y)
    (he : code s w x = code s w y) :
    (x = cell w.l ∧ y = cell w.r) ∨ (x = cell w.r ∧ y = cell w.l) := by
  rcases h with ⟨_,hh⟩ | ⟨a,b,hab,rfl,rfl⟩
  · exact (hh w he).elim
  rcases w.conflict hab he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem vertex_count : Fintype.card (V t m) = t*(m^2+2*m+3)+5 := by
  simp [V, Cell, Hue]
  ring

end Erdos917
