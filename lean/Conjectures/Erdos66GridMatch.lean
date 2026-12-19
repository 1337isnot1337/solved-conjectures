module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridMatch.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Match

/-! Counting lists across a common refinement. A shared restricted
position incurs two ordinary lists and one bit. Each free side costs at
most the actual bit length released on that side. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66.Grid

variable {g g' : Grid} {A : Library} {x w t : ℕ} {ε C : ℝ}

def Catalog (g : Grid) (A : Library) (ε C : ℝ) : Prop :=
  ∀ x w, g.Restricted x w → (A x w).tile.Good ε C

def Summary (g g' : Grid) (A : Library) (ε C : ℝ) (x w : ℕ) : Prop :=
  ∃ k z r : ℕ, 0 < r ∧ k*g.l ≤ w ∧ z ≤ k ∧
    log r ≤ ((k:ℝ) + 2*ε*w + (g.freeBits (x+w) - (g.freeBits x:ℝ)) +
      (g'.freeBits (x+w) - (g'.freeBits x:ℝ)))*log 2 ∧
    (g.full A x w).Matched (g'.full A x w) (2^w) ε ((2*C)^k) z r

theorem Summary.add (h : g.Summary g' A ε C x w) (h' : g.Summary g' A ε C (x+w) t)
    (he : 0 ≤ ε) (he' : ε ≤ 1) : g.Summary g' A ε C x (w+t) := by
  obtain ⟨k,z,r,hr,hk,hz,hl,hd⟩ := h
  obtain ⟨k',z',r',hr',hk',hz',hl',hd'⟩ := h'
  refine ⟨k+k',z+z',r*r',by positivity,?_,Nat.add_le_add hz hz',?_,?_⟩
  · rw [add_mul]
    exact Nat.add_le_add hk hk'
  · rw [Nat.cast_mul, log_mul (Nat.cast_pos.mpr hr).ne' (Nat.cast_pos.mpr hr').ne',
      ← Nat.add_assoc x, Nat.cast_add, Nat.cast_add]
    linarith
  rw [full_add, full_add, pow_add, pow_add]
  exact hd.add hd' he he'

theorem summary_unit (hw : g.l ≤ w) (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (ha : g.Restricted x w ∨ g.Released x w) (hb : g'.SameOrFree x w) :
    g.Summary g' A ε C x w := by
  have hl : (0:ℝ) < log 2 := log_pos (by norm_num)
  have hew : 0 ≤ 2*ε*(w:ℝ) := by positivity
  have hw' : 1*g.l ≤ w := by rwa [one_mul]
  rcases ha with a | a <;> rcases hb with b | b
  · obtain ⟨r,hr,hlog,hh⟩ := Word.common (hc x w a) he he' (hA x w)
    refine ⟨1,1,r,hr,hw',le_rfl,?_,?_⟩
    · rw [a.bits,b.bits,sub_self,sub_self,add_zero,add_zero,Nat.cast_one]
      exact hlog
    rw [a.full A v, b.full A v', pow_one]
    exact hh
  · have rb : g'.Released x w := Or.inr b
    refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,rb.bits,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    rw [a.full A v, rb.full A v', pow_one]
    exact Word.right_free (hc x w a) he' (hA x w)
  · refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,b.bits,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith) hl.le
    rw [a.full A v, b.full A v', pow_one]
    exact Word.left_free (hc' x w b) (hA x w)
  · have rb : g'.Released x w := Or.inr b
    refine ⟨1,0,2^w,by positivity,hw',by decide,?_,?_⟩
    · rw [log_power_two,a.bits,rb.bits,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) w]) hl.le
    rw [a.full A v, rb.full A v', pow_one]
    exact Word.both_free hC _ _

theorem Slot.same_or_free (h : g.Slot x w) : g.SameOrFree x w := by
  rcases h.cases with h | ⟨rfl,rfl⟩
  · exact Or.inl h
  · exact Or.inr ⟨le_rfl,le_rfl⟩

theorem summary_lower (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (halign : ∀ a z, g.Slot a z → g'.SameOrFree a z) :
    g.Summary g' A ε C 0 g.m := by
  have hp : 0 < g.m := (Nat.mul_pos g.d_pos v.h_pos).trans_le g.m_lo
  refine lower_induction v (P := fun x w ↦ 0 < w → g.Summary g' A ε C x w) ?_ ?_ ?_ hp
  · exact fun _ _ hh ↦ False.elim (lt_irrefl _ hh)
  · intro a z h _
    refine summary_unit (h.range v).1 he he' hC v v' hA hc hc' ?_ (halign a z h)
    exact h.same_or_free.imp_right Or.inr
  intro a z b h h' hz
  by_cases hez : z = 0
  · subst z
    rw [zero_add] at hz ⊢
    exact h' hz
  by_cases heb : b = 0
  · subst b
    exact h hz
  exact (h (by omega)).add (h' (by omega)) he he'

theorem summary (he : 0 ≤ ε) (he' : ε ≤ 1) (hC : 1 ≤ C)
    (v : g.Valid) (v' : g'.Valid) (hA : Radices A)
    (hc : g.Catalog A ε C) (hc' : g'.Catalog A ε C)
    (halign : g = g' ∨ g.Aligned g') :
    g.Summary g' A ε C 0 g'.m := by
  rcases halign with rfl | h
  · exact summary_lower he he' hC v v hA hc hc (fun _ _ ha ↦ ha.same_or_free)
  rw [h.grows]
  apply (summary_lower he he' hC v v' hA hc hc' h.old).add _ he he'
  rw [zero_add]
  exact summary_unit v.l_le he he' hC v v' hA hc hc' (Or.inr (Or.inl le_rfl)) h.extra

end Erdos66.Grid
