module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridSegments.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridSlice

/-! Induction on aligned segments, with both endpoints included as cuts. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos66.Grid
variable {g : Grid} {A A' : Library} {x w y : ℕ}

theorem segment_induction (v : g.Valid) {P : ℕ → ℕ → Prop}
    (empty : ∀ a, g.Edge a → P a 0)
    (atom : ∀ a z, g.Slot a z → P a z)
    (top : ∀ a z, g.m ≤ a → P a z)
    (join : ∀ a z r, g.Edge a → g.Edge (a+z) → g.Edge (a+(z+r)) →
      P a z → P (a+z) r → P a (z+r))
    (hx : g.Edge x) (hw : g.Edge (x+w)) : P x w := by
  induction w using Nat.strong_induction_on generalizing x with
  | h w ih =>
    by_cases hz : w = 0
    · exact hz.symm ▸ empty x hx
    by_cases htop : g.m ≤ x
    · exact top x w htop
    obtain ⟨z,ha⟩ := hx.begins v (lt_of_not_ge htop)
    have hp := v.l_pos.trans_le (ha.range v).1
    have hle := hw x z ha
    have hzr : z + (w-z) = w := by omega
    have h' : g.Edge (x+z+(w-z)) := by rwa [add_assoc,hzr]
    have h'' : g.Edge (x+(z+(w-z))) := by rwa [hzr]
    exact hzr ▸ join x z (w-z) hx ha.end_edge h'' (atom x z ha)
      (ih (w-z) (by omega) ha.end_edge h')

theorem lower_induction (v : g.Valid) {P : ℕ → ℕ → Prop}
    (empty : ∀ a, g.Edge a → P a 0)
    (atom : ∀ a z, g.Slot a z → P a z)
    (join : ∀ a z r, P a z → P (a+z) r → P a (z+r)) :
    P 0 g.m := by
  refine segment_induction v (P := fun a z ↦ a+z ≤ g.m → P a z)
    (fun a ha _ ↦ empty a ha) (fun a z h _ ↦ atom a z h) ?_ ?_ (edge_zero _)
    (edge_top (by omega)) (by omega)
  · intro a z ha h
    rw [show z=0 by omega]
    exact empty a (edge_top ha)
  intro a z r _ _ _ h₁ h₂ h
  exact join a z r (h₁ (by omega)) (h₂ (by omega))

theorem Released.radix (hr : g.Released x w) (A : Library) (v : g.Valid) (y : ℕ) :
    (g.slice A y x w).q = 2^w := by
  rw [hr.clip A v y, Word.join_q, Word.free_q, Word.frozen_q, ← pow_add]
  rw [Nat.add_sub_of_le (min_le_left _ _)]

theorem Slot.radix (h : g.Slot x w) (v : g.Valid) (hA : Radices A) (y : ℕ) :
    (g.slice A y x w).q = 2^w := by
  rcases h.cases with hr | ⟨h₁,h₂⟩
  · rw [hr.word A v y, hA]
  · exact Released.radix (g := g) (Or.inr ⟨h₁.ge,by rw [h₁,h₂]; exact le_rfl⟩) A v y

theorem slice_radix (v : g.Valid) (hA : Radices A) (y : ℕ)
    (hx : g.Edge x) (hw : g.Edge (x+w)) :
    (g.slice A y x w).q = 2^w := by
  refine segment_induction v (P := fun x w ↦ (g.slice A y x w).q = 2^w)
    (fun _ _ ↦ rfl) (fun _ _ h ↦ h.radix v hA y)
    (fun _ _ h ↦ Released.radix (g := g) (Or.inl h) A v y) ?_ hx hw
  intro a z r _ _ _ h₁ h₂
  rw [slice_add, Word.join_q, h₁, h₂, pow_add]

theorem full_radix (v : g.Valid) (hA : Radices A) (hx : g.Edge x) (hw : g.Edge (x+w)) :
    (g.full A x w).q = 2^w := slice_radix v hA _ hx hw

theorem lower_radix (v : g.Valid) (hA : Radices A) :
    (g.lower A).q = 2^g.m := full_radix v hA (edge_zero _) (edge_top (by omega))

theorem slice_congr (hw : g.Edge (x+w))
    (h : ∀ i r, x ≤ i → i+r ≤ x+w → g.Restricted i r → A i r = A' i r) :
    g.slice A y x w = g.slice A' y x w := by
  refine Word.gather_eq fun i hi hi' ↦ ?_
  unfold atom
  split_ifs with he
  · have hs := he.choose_spec.1
    have hend := hw _ _ hs
    exact h i _ hi (by omega) he.choose_spec
  all_goals rfl

theorem slice_smaller (hw : g.Edge (x+w)) (hne : ¬g.Restricted x w)
    (h : ∀ i r, r < w → A i r = A' i r) :
    g.slice A y x w = g.slice A' y x w := by
  apply slice_congr hw
  intro i r hi hr hrs
  apply h
  by_contra! h'
  have e : i = x := by omega
  have e' : r = w := by omega
  exact hne (e ▸ e' ▸ hrs)

end Erdos66.Grid
