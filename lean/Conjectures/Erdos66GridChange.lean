module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridChange.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridSlots

/-! A merger only acts on released positions. All older slots remain
entirely in one slot, including across a change of the epoch parameter. -/

@[expose] public section
namespace Erdos66.Grid
variable {g g' : Grid} {x w : ℕ}

def SameOrFree (g : Grid) (x w : ℕ) : Prop :=
  g.Restricted x w ∨ (g.low ≤ x ∧ x+w ≤ g.high)

structure Aligned (g g' : Grid) : Prop where
  grows : g'.m = g.m + g.h
  old : ∀ x w, g.Slot x w → g'.SameOrFree x w
  extra : g'.SameOrFree g.m g.h

theorem align_inside (v : g.Valid)
    (hm : g'.m = g.m + g.h) (hl : g'.l = g.l) (hh : g'.h = g.h)
    (ha : g'.high = g.low) : g.Aligned g' := by
  have hp := v.h_pos
  have he : g'.low + g.h = g.low := by rw [← hh]; exact ha
  constructor
  · exact hm
  · intro x w h
    rcases h with ⟨rfl,hx,hlo⟩ | ⟨rfl,hx,hlo,hhi⟩
    · by_cases hx' : x < g'.low
      · exact Or.inl ⟨Or.inl ⟨hl.symm,hl.symm ▸ hx,hx'⟩,hx'.ne⟩
      · have hend := between_multiples hx (g.l_dvd_h.trans g.h_dvd_low) hlo
        exact Or.inr ⟨le_of_not_gt hx',hend.trans_eq ha.symm⟩
    · exact Or.inl ⟨Or.inr ⟨hh.symm,hh.symm ▸ hx,by omega,by omega⟩, by omega⟩
  · have := g.high_le
    unfold high at this
    exact Or.inl ⟨Or.inr ⟨hh.symm,hh.symm ▸ g.h_dvd_m,by omega,by omega⟩,by omega⟩

theorem align_wrap (v : g.Valid) (v' : g'.Valid) (ha : g.a = 0)
    (hm : g'.m = g.m + g.h) (hl : g'.l = g.h) (hr : g'.r = 0) :
    g.Aligned g' := by
  have hhi : g'.high = g'.m := by rw [g'.m_decomp,hr,high]; simp
  have hlo : g.low = 0 := by rw [low, ha, zero_mul]
  have hv := v'.l_le
  have hp := v.h_pos
  constructor
  · exact hm
  · intro x w h
    rcases h with ⟨_,_,hlo'⟩ | ⟨rfl,hx,_,hhi'⟩
    · omega
    by_cases hx' : x < g'.low
    · exact Or.inl ⟨Or.inl ⟨hl.symm,hl.symm ▸ hx,hx'⟩,hx'.ne⟩
    · exact Or.inr ⟨le_of_not_gt hx',by omega⟩
  · unfold high at hhi
    unfold SameOrFree high
    exact Or.inr ⟨by omega,by omega⟩

theorem Valid.align (v : g.Valid) (B : ℕ → ℕ) : g.Aligned (advance B g) := by
  have v' := v.next B
  have hm := Valid.next_m (g := g) B
  by_cases ha : 0 < g.a
  · refine align_inside v hm ?_ ?_ ?_
    · rw [advance, ite_eq_left ha]
    · rw [advance, ite_eq_left ha]
      rfl
    · rw [advance, ite_eq_left ha]
      change (g.a-1)*g.h + g.h = g.a*g.h
      rw [← Nat.succ_mul, show (g.a-1).succ = g.a by omega]
  · refine align_wrap v v' (by omega) hm ?_ ?_ <;> rw [advance, ite_eq_right ha] <;>
      split_ifs <;> rfl

theorem Aligned.edge (h : g.Aligned g') (v' : g'.Valid) {y : ℕ}
    (hc : g'.Edge y) : g.Edge y := by
  intro a b hab
  rcases h.old a b hab with h | ⟨h₁,h₂⟩
  · exact hc a b h.1
  · have h := hc _ _ v'.free_slot
    unfold high at h₂
    omega

theorem previous_edge {B : ℕ → ℕ} {i j x : ℕ} (hij : i ≤ j)
    (hx : (schedule B j).Edge x) : (schedule B i).Edge x := by
  induction j, hij using Nat.le_induction with
  | base => exact hx
  | succ j hij ih =>
    exact ih (((valid B j).align B).edge (valid B (j+1)) hx)

theorem earlier_edges {B : ℕ → ℕ} {i j x w : ℕ} (hij : i ≤ j)
    (hx : (schedule B j).Slot x w) :
    (schedule B i).Edge x ∧ (schedule B i).Edge (x+w) :=
  ⟨previous_edge hij hx.start_edge, previous_edge hij hx.end_edge⟩

theorem lower_step {B : ℕ → ℕ} {j : ℕ} :
    let a := schedule B j
    let b := schedule B (j+1)
    a.Aligned b ∧ a.l ≤ b.l ∧ b.h ≤ 2*a.h := by
  refine ⟨(valid B j).align B,?_,(Valid.next_h B).2⟩
  rw [schedule, advance]
  have := (valid B j).l_le
  split_ifs <;> first | exact le_rfl | exact this

end Erdos66.Grid
