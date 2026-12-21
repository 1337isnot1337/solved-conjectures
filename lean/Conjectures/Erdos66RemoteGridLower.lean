module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteGridLower.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteGridSlot

/-! From low to high, append the slots of the actual later grid. Two
integer counters bound the number of appended positions and the charges
for earlier restrictions, independently of the age of the old stage. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

def LowerRuns (g r : Grid) (A : Library) (y : ℕ) (C b p T : ℝ) (x : ℕ) : Prop :=
  ∀ a ∈ (g.slice A y 0 x).D, ∀ z ∈ (r.full A 0 x).D,
  ∃ E : Run (g.slice A y 0 x) (r.full A 0 x) a z b p T,
    E.n * r.l ≤ x ∧
    E.product Part.u = g.freeCount y 0 x ∧
    E.product Part.f = r.freeCount r.m 0 x ∧
    ∃ e : ℕ, e*g.l ≤ min g.m x ∧ E.product Part.k ≤ C^e

variable {B : ℕ → ℕ} {A : Library} {i j x w y : ℕ} {C b p T : ℝ}

theorem lower_empty (g r : Grid) (A : Library) (y : ℕ) (C b p T : ℝ) :
    LowerRuns g r A y C b p T 0 := by
  intro a _ z _
  rw [slice_zero,full_zero]
  refine ⟨Run.empty a z b p T,?_,?_,?_,0,?_,?_⟩
  · exact Nat.zero_mul r.l |>.le
  · simp [Run.product_empty,freeCount]
  · simp [Run.product_empty,freeCount]
  · simp
  · simp [Run.product_empty]

namespace Frame

variable (H : Frame B A i j y C b p T)
include H

theorem extend (h : (schedule B j).Slot x w)
    (h0 : LowerRuns (schedule B i) (schedule B j) A y C b p T x) :
    LowerRuns (schedule B i) (schedule B j) A y C b p T (x+w) := by
  unfold LowerRuns
  rw [slice_add,full_add,freeCount_add,freeCount_add,zero_add,Nat.cast_mul,Nat.cast_mul]
  intro a ha z hz
  rw [Word.join_mem] at ha hz
  obtain ⟨D,hn,hu,hf,e,he,hk⟩ := h0 _ ha.1 _ hz.1
  obtain ⟨e',k,hq,he',hk',hc⟩ := H.slot h ha.2 hz.2
  refine ⟨D.append hq hc,?_,?_,?_,e+e',?_,?_⟩
  · change (D.n+1)*(schedule B j).l ≤ x+w
    rw [Nat.succ_mul]
    exact Nat.add_le_add hn (h.range (valid B j)).1
  · rw [Run.product_append,hu]
  · rw [Run.product_append,hf]
  · rw [add_mul]
    omega
  · rw [Run.product_append,pow_add]
    exact mul_le_mul hk hk' hc.weight (pow_nonneg (zero_le_one.trans H.c_one) _)

theorem finish {x : ℕ} (hx : (schedule B j).Edge x) (hx' : x ≤ (schedule B j).m)
    (h0 : LowerRuns (schedule B i) (schedule B j) A y C b p T x) :
    LowerRuns (schedule B i) (schedule B j) A y C b p T (schedule B j).m := by
  rcases hx'.eq_or_lt with h | h
  · exact h ▸ h0
  obtain ⟨w,hw⟩ := hx.begins (valid B j) h
  exact finish hw.end_edge hw.end_le (H.extend hw h0)
termination_by (schedule B j).m - x
decreasing_by
  have := (valid B j).l_pos.trans_le (hw.range (valid B j)).1
  omega

theorem lower : LowerRuns (schedule B i) (schedule B j) A y C b p T (schedule B j).m :=
  H.finish (edge_zero _) (Nat.zero_le _) (lower_empty _ _ _ _ _ _ _ _)

end Frame

theorem cost_count {g : Grid} (v : g.Valid) {e : ℕ} (he : e*g.l ≤ g.m) : e ≤ 4*g.d := by
  have h1 : g.m ≤ 2*g.d*g.h := (Nat.le_add_right _ _).trans g.m_hi
  have h2 := he.trans (h1.trans (Nat.mul_le_mul_left _ v.h_le))
  rw [show 2*g.d*(2*g.l)=4*g.d*g.l by ring] at h2
  exact Nat.le_of_mul_le_mul_right h2 v.l_pos

theorem cost_product {g r : Grid} (v : g.Valid) (hd : g.d ≤ r.d) {e : ℕ}
    (he : e*g.l ≤ g.m) {L : ℝ} (hl : 1 ≤ log L) :
    (√(log L))^e ≤ (log L)^(2*r.d) := by
  calc
    _ ≤ (√(log L))^(4*r.d) := pow_le_pow_right₀ (one_le_sqrt.mpr hl)
      ((cost_count v he).trans (Nat.mul_le_mul_left 4 hd))
    _ = _ := by
      rw [show 4*r.d=2*(2*r.d) by omega,pow_mul,sq_sqrt (zero_le_one.trans hl)]

end Erdos66.Remote
