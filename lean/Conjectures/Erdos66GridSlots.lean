module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridSlots.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridGrowth

/-! The lower partition and the actual boundaries of a stage. -/

@[expose] public section
namespace Erdos66.Grid
variable (g : Grid)

def Slot (x w : ℕ) : Prop :=
  (w = g.l ∧ g.l ∣ x ∧ x < g.low) ∨
  (w = g.h ∧ g.h ∣ x ∧ g.low ≤ x ∧ x < g.m)

def Restricted (x w : ℕ) : Prop := g.Slot x w ∧ x ≠ g.low

def Released (x w : ℕ) : Prop := g.m ≤ x ∨ (g.low ≤ x ∧ x+w ≤ g.high)

def Edge (y : ℕ) : Prop := ∀ x w, g.Slot x w → y ≤ x ∨ x+w ≤ y

def freeBits (y : ℕ) := min (y-g.low) g.h + (y-g.m)

theorem freeBits_mono : Monotone g.freeBits := by
  intro x y h
  unfold freeBits
  omega

theorem freeBits_m : g.freeBits g.m = g.h := by
  have := g.high_le
  unfold high at this
  unfold freeBits
  omega

theorem freeBits_top {x : ℕ} (hx : g.m ≤ x) :
    g.freeBits x = g.h + (x-g.m) := by
  have := g.high_le
  unfold high at this
  unfold freeBits
  omega

theorem h_dvd_low : g.h ∣ g.low := dvd_mul_left _ _
theorem h_dvd_high : g.h ∣ g.high := dvd_add g.h_dvd_low (dvd_refl _)
theorem h_dvd_m : g.h ∣ g.m := dvd_mul_left _ _
theorem l_dvd_h : g.l ∣ g.h := dvd_mul_left _ _

theorem between_multiples {w x y : ℕ} (hx : w ∣ x) (hy : w ∣ y) (h : x < y) :
    x + w ≤ y := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hy hx)
  omega

variable {g} {x y w z : ℕ}

theorem Slot.l_dvd (h : g.Slot x w) : g.l ∣ x :=
  h.elim (fun a ↦ a.2.1) (fun a ↦ g.l_dvd_h.trans a.2.1)

theorem Slot.range (h : g.Slot x w) (v : g.Valid) : g.l ≤ w ∧ w ≤ g.h := by
  rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact ⟨by first | exact le_rfl | exact v.l_le,
    by first | exact le_rfl | exact v.l_le⟩

theorem Slot.end_le (h : g.Slot x w) : x+w ≤ g.m := by
  rcases h with ⟨rfl,hx,hl⟩ | ⟨rfl,hx,_,hm⟩
  · have := between_multiples hx (g.l_dvd_h.trans g.h_dvd_low) hl
    have := g.high_le
    unfold high at this
    omega
  · exact between_multiples hx g.h_dvd_m hm

theorem Slot.unique (h : g.Slot x w) (h' : g.Slot x z) : w = z := by
  unfold Slot at h h'
  omega

theorem Slot.before (h : g.Slot x w) (h' : g.Slot y z) (hxy : x < y) : x+w ≤ y := by
  rcases h with ⟨rfl,hd,_⟩ | ⟨rfl,hd,hl,_⟩
  · exact between_multiples hd h'.l_dvd hxy
  · rcases h' with ⟨_,_,hl'⟩ | ⟨_,hd',_⟩
    · omega
    · exact between_multiples hd hd' hxy

theorem Slot.start_edge (h : g.Slot x w) : g.Edge x := by
  intro a b ha
  exact (le_or_gt x a).imp_right (ha.before h)

theorem Slot.end_edge (h : g.Slot x w) : g.Edge (x+w) := by
  intro a b ha
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · exact Or.inl (h.before ha hlt)
  · rw [h.unique ha]
    exact Or.inr le_rfl
  · have := ha.before h hgt
    omega

theorem edge_top (hm : g.m ≤ x) : g.Edge x :=
  fun _ _ h ↦ Or.inr (h.end_le.trans hm)

theorem edge_zero (g : Grid) : g.Edge 0 := fun _ _ _ ↦ Or.inl (Nat.zero_le _)

theorem Slot.cases (h : g.Slot x w) :
    g.Restricted x w ∨ (x = g.low ∧ w = g.h) := by
  by_cases he : x = g.low
  · unfold Slot at h
    exact Or.inr ⟨he,by omega⟩
  · exact Or.inl ⟨h,he⟩

theorem Restricted.outside (h : g.Restricted x w) : x+w ≤ g.low ∨ g.high ≤ x := by
  obtain ⟨h,hn⟩ := h
  rcases h with ⟨rfl,hd,hl⟩ | ⟨rfl,hd,hl,_⟩
  · exact Or.inl (between_multiples hd (g.l_dvd_h.trans g.h_dvd_low) hl)
  · exact Or.inr (between_multiples g.h_dvd_low hd (lt_of_le_of_ne hl (Ne.symm hn)))

theorem Restricted.bits (h : g.Restricted x w) : g.freeBits (x+w) = g.freeBits x := by
  have he := h.1.end_le
  have ho := h.outside
  unfold high at ho
  unfold freeBits
  omega

theorem Released.bits (h : g.Released x w) : g.freeBits (x+w) = g.freeBits x + w := by
  have h' := g.high_le
  unfold Released high at h
  unfold high at h'
  unfold freeBits
  omega

theorem Released.excludes (h : g.Released x w) (hr : g.Restricted y z)
    (hy : x ≤ y) (hy' : y < x+w) (hz : 0 < z) : False := by
  have he := hr.1.end_le
  have ho := hr.outside
  unfold Released at h
  omega

theorem Valid.free_slot (v : g.Valid) : g.Slot g.low g.h :=
  Or.inr ⟨rfl,g.h_dvd_low,le_rfl,(Nat.lt_add_of_pos_right v.h_pos).trans_le g.high_le⟩

theorem Valid.cover (v : g.Valid) (hx : x < g.m) :
    ∃ a w, g.Slot a w ∧ a ≤ x ∧ x < a+w := by
  by_cases hl : x < g.low
  · refine ⟨g.l*(x/g.l),g.l,Or.inl ⟨rfl,dvd_mul_right _ _,
      (Nat.mul_div_le _ _).trans_lt hl⟩,Nat.mul_div_le _ _,?_⟩
    simpa only [Nat.mul_succ] using Nat.lt_mul_div_succ x v.l_pos
  · have hh := Nat.mul_div_le x g.h
    have hhd : g.h ∣ g.h*(x/g.h) := dvd_mul_right _ _
    have hh' : x < g.h*(x/g.h)+g.h := by
      simpa only [Nat.mul_succ] using Nat.lt_mul_div_succ x v.h_pos
    refine ⟨_,_,Or.inr ⟨rfl,hhd,?_,hh.trans_lt hx⟩,hh,hh'⟩
    by_contra! hn
    have := between_multiples hhd g.h_dvd_low hn
    omega

theorem Edge.begins (h : g.Edge x) (v : g.Valid) (hx : x < g.m) :
    ∃ w, g.Slot x w := by
  obtain ⟨a,w,ha,h₁,h₂⟩ := v.cover hx
  have := h a w ha
  exact ⟨w, (show a = x by omega) ▸ ha⟩

end Erdos66.Grid
