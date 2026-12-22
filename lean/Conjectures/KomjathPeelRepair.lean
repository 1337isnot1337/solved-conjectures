import Conjectures.KomjathPeelOrder
import Mathlib.Tactic.Push

/-!
One-point repairs along the obtained order. A change can depend on earlier
changes, but no later decision can affect that edge. The companion of a
changed point in an old edge keeps its original color at the end.
-/

namespace KomjathPeel
open Set
universe u
variable {X : Type u} {F : Set (Set X)}

def Split (f : X → Bool) (G : Set (Set X)) : Prop :=
  ∀ A ∈ G, ∀ b : Bool, ∃ x ∈ A, f x = b

def Proper (G : Set (Set X)) : Prop := ∃ f, Split f G

def Essential (G : Set (Set X)) : Prop :=
  ∃ tail : Set X → Set X, (∀ A ∈ G, tail A ⊆ A ∧ (A \ tail A).Finite) ∧
    ∀ A ∈ G, ∀ B ∈ G, A ≠ B → Disjoint (tail A) (tail B)

theorem disjointify (o : Ordering F) : Essential F := by
  refine ⟨fun A => A \ before F o.r A, ?_, ?_⟩
  · intro A ha
    exact ⟨sdiff_subset, (o.overlap A ha).subset fun x hx =>
      ⟨hx.1, Classical.byContradiction fun hn => hx.2 ⟨hx.1, hn⟩⟩⟩
  intro A ha B hb hn
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases o.cmp A ha B hb hn with h | h
  · exact hy.2 ⟨A, ha, h, hx.1⟩
  · exact hx.2 ⟨B, hb, h, hy.1⟩

/-- A vertex of the old family must always retain a companion in a new edge. -/
def NoSingleton (C F : Set (Set X)) : Prop :=
  ∀ A ∈ C, ∀ B ∈ F, ∀ x ∈ A ∩ B, ∃ y ∈ A ∩ B, y ≠ x

private theorem bool_pair {X : Type*} {A : Set X} {f : X → Bool} {x y : X}
    (h : f x ≠ f y) (hx : x ∈ A) (hy : y ∈ A) (b : Bool) : ∃ z ∈ A, f z = b := by
  have : f x = b ∨ f y = b := by
    revert h
    cases f x <;> cases f y <;> cases b <;> decide
  exact this.elim (fun e => ⟨x, hx, e⟩) (fun e => ⟨y, hy, e⟩)

theorem repair {C : Set (Set X)} (o : Ordering F) (hi : ∀ A ∈ F, A.Infinite)
    (hn : NoSingleton C F) (hp : Proper C) : Proper (C ∪ F) := by
  classical
  obtain ⟨f, hf⟩ := hp
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨f, ?_⟩
    rintro A (h | h)
    · exact hf A h
    · exact ((hi A h) (Set.toFinite _)).elim
  have pick : ∀ A, ∃ x : X, A ∈ F → x ∈ A ∧ x ∉ before F o.r A := by
    intro A
    by_cases ha : A ∈ F
    · obtain ⟨x, hx, hne⟩ := ((hi A ha).sdiff (o.overlap A ha)).nonempty
      exact ⟨x, fun _ => ⟨hx, fun he => hne ⟨hx, he⟩⟩⟩
    exact ⟨Classical.arbitrary X, fun h => (ha h).elim⟩
  let p := fun A => (pick A).choose
  have ps := fun A => (pick A).choose_spec
  have early : ∀ A ∈ F, ∀ B ∈ F, p B ∈ A → B ≠ A → o.r B A := by
    intro A ha B hb h hn
    exact (o.cmp B hb A ha hn).resolve_right fun r => (ps B hb).2 ⟨A, ha, r, h⟩
  have uniq : ∀ A ∈ F, ∀ B ∈ F, p B = p A → B = A := by
    intro A ha B hb h
    by_contra hn'
    have hbA : p B ∈ A := h.symm ▸ (show p A ∈ A from (ps A ha).1)
    exact (ps A ha).2 ⟨B, hb, early A ha B hb hbA hn', (show p A ∈ B by rw [← h]; exact (ps B hb).1)⟩
  let step (A : Set X) (prev : ∀ B, o.r B A → Prop) : Prop :=
    ∀ x ∈ A, x ≠ p A →
      (if ∃ B ∈ F, ∃ r : o.r B A, prev B r ∧ p B = x then !(f x) else f x) = f (p A)
  let flip := o.wf.fix (C := fun _ => Prop) step
  let change := fun x => ∃ B ∈ F, flip B ∧ p B = x
  let g := fun x => if change x then !(f x) else f x
  have value (A : Set X) (ha : A ∈ F) : g (p A) = if flip A then !(f (p A)) else f (p A) := by
    have : change (p A) ↔ flip A := by
      constructor
      · rintro ⟨B, hb, h, e⟩
        exact uniq A ha B hb e ▸ h
      exact fun h => ⟨A, ha, h, rfl⟩
    simp only [g, this]
  have rule (A : Set X) (ha : A ∈ F) :
      flip A ↔ ∀ x ∈ A, x ≠ p A → g x = f (p A) := by
    have eqn : flip A = step A (fun B _ => flip B) := WellFounded.fix_eq o.wf step A
    rw [eqn]
    unfold step
    apply forall_congr'
    intro x
    apply forall_congr'
    intro hx
    apply forall_congr'
    intro hxp
    have hh : (∃ B ∈ F, ∃ _r : o.r B A, flip B ∧ p B = x) ↔ change x := by
      constructor
      · rintro ⟨B, hb, _, h, e⟩
        exact ⟨B, hb, h, e⟩
      rintro ⟨B, hb, h, e⟩
      exact ⟨B, hb, early A ha B hb (e.symm ▸ hx) (fun h => hxp (h ▸ e.symm)), h, e⟩
    simp only [hh, g]
  refine ⟨g, ?_⟩
  rintro A (ha | ha) b
  · obtain ⟨x, hx, hb⟩ := hf A ha b
    by_cases h : change x
    · obtain ⟨B, hB, hfB, rfl⟩ := h
      obtain ⟨y, hy, hn'⟩ := hn A ha B hB _ ⟨hx, (ps B hB).1⟩
      exact ⟨y, hy.1, ((rule B hB).mp hfB y hy.2 hn').trans hb⟩
    exact ⟨x, hx, by simpa only [g, ite_eq_right h] using hb⟩
  by_cases h : flip A
  · obtain ⟨y, hy, hn'⟩ := ((hi A ha).sdiff (Set.finite_singleton (p A))).nonempty
    have hne : g (p A) ≠ g y := by
      rw [value A ha, ite_eq_left h, (rule A ha).mp h y hy hn']
      simp
    exact bool_pair hne (ps A ha).1 hy b
  have hh := mt (rule A ha).mpr h
  push Not at hh
  obtain ⟨y, hy, _, he⟩ := hh
  have hne : g y ≠ g (p A) := by rwa [value A ha, ite_eq_right h]
  exact bool_pair hne hy (ps A ha).1 b

end KomjathPeel
