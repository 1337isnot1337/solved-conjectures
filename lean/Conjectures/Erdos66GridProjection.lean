module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/GridProjection.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66GridFiber
public import Conjectures.Erdos66RemoteProjection

/-! Size and translations of every earlier projection. The cost counter
only charges old restricted positions. The upper clipping is crucial when
the old resolution is arbitrarily smaller than the new one. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace Erdos66
open Digit Remote

theorem Word.scale_eq (W : Word) : W.tile.scale = √((W.D.card:ℝ)^2 / W.q) := by
  unfold Tile.scale
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rfl

namespace Grid
variable {A : Library} {g : Grid} {y x w n : ℕ} {C : ℝ}

def CostLimit (g : Grid) (A : Library) (C : ℝ) : Prop :=
  ∀ x w, g.Restricted x w → (A x w).q ≤ (A x w).D.card ^ 2 ∧ (A x w).tile.scale ≤ C

def Projected (g : Grid) (A : Library) (C : ℝ) (y x w : ℕ) : Prop :=
  let lo := g.slice A y x w
  ∀ a ∈ lo.D, ∃ (d e : ℕ) (k : ℝ),
    e*g.l ≤ min g.m (x+w) - min g.m x ∧ k ≤ C^e ∧
    Earlier lo.q lo.D (g.slice A 0 x w).D (lo.fiber a) d (g.freeCount y x w) k

theorem Restricted.projected (h : g.Restricted x w) (v : g.Valid)
    (hy : g.m ≤ y) (hc : g.CostLimit A C) : g.Projected A C y x w := by
  intro a _
  obtain ⟨hsize,hscale⟩ := hc x w h
  refine ⟨0,1,(A x w).tile.scale,?_,by rwa [pow_one],?_⟩
  · have he := h.1.end_le
    have := (h.1.range v).1
    omega
  rw [h.word A v y,h.word A v 0,h.freeCount_eq hy,Nat.cast_one,Word.scale_eq]
  exact Earlier.restricted (A x w).pos (A x w).lt ((A x w).fiber_sub a) hsize

theorem Released.projected (h : g.Released x w) (v : g.Valid)
    (hy : g.m ≤ y) : g.Projected A C y x w := by
  intro a ha

  have ha' := ha
  rw [h.slice_D A v hy,mem_range] at ha'
  refine ⟨a,0,1,by simp,by simp,?_⟩
  rw [h.slice_fiber A v ha,h.zero_D A v,h.slice_D A v hy,h.radix A v y]
  exact Earlier.clipped (by rw [h.freeCount_eq hy]; exact Nat.pow_le_pow_right (by decide) (min_le_left _ _)) ha'

theorem Projected.add (h : g.Projected A C y x w)
    (h' : g.Projected A C y (x+w) n) (hC : 0 ≤ C)
    (hq : (g.slice A 0 x w).q = (g.slice A y x w).q) :
    g.Projected A C y x (w+n) := by
  intro a ha

  rw [slice_add,Word.join_mem] at ha
  obtain ⟨d,e,k,he,hk,h1⟩ := h _ ha.1
  obtain ⟨d',e',k',he',hk',h2⟩ := h' _ ha.2
  have hk'0 := zero_le_one.trans h2.facts.loss_one
  refine ⟨d + (g.slice A y x w).q*d', e+e', k*k', ?_,?_,?_⟩
  · rw [add_mul]
    omega
  · rw [pow_add]
    exact mul_le_mul hk hk' hk'0 (by positivity)
  rw [slice_add,slice_add,Word.join_q,Word.fiber_join,Word.join_D,Word.join_D,
    freeCount_add,Nat.cast_mul,hq]
  exact h1.join h2

theorem projected (v : g.Valid) (hA : Radices A) (hy : g.m ≤ y) (hC : 1 ≤ C)
    (hc : g.CostLimit A C) (hx : g.Edge x) (hw : g.Edge (x+w)) :
    g.Projected A C y x w := by
  refine segment_induction v (P := g.Projected A C y) ?_ ?_ ?_ ?_ hx hw
  · intro a _ b hb

    rw [slice_zero, Word.free_D, pow_zero, mem_range] at hb
    have he : (Word.free 0).fiber b = {0} := by
      ext z
      simp [Word.mem_fiber,Word.free_D,Word.free_code,Nat.mod_one]
    refine ⟨0,0,1,by simp,by simp,?_⟩
    rw [slice_zero, slice_zero, he, Word.free_D, Word.free_q, pow_zero, range_one]
    simpa [freeCount] using
      (Earlier.clipped (q := 1) (r := 1) (d := 0) le_rfl one_pos)
  · intro a z hz
    rcases hz.cases with h | ⟨rfl,rfl⟩
    · exact h.projected v hy hc
    · exact Released.projected (Or.inr ⟨le_rfl,le_rfl⟩) v hy
  · exact fun _ _ hh ↦ Released.projected (Or.inl hh) v hy
  · intro a z r he₁ he₂ _ ha hb
    exact ha.add hb (zero_le_one.trans hC) ((slice_radix v hA 0 he₁ he₂).trans
      (slice_radix v hA y he₁ he₂).symm)

end Grid

namespace Prepared
variable {B : ℕ → ℕ} {A : Library} {j : ℕ} {C : ℝ}

theorem cost_limit (hA : Prepared B A)
    (hC : ∀ x w, (Grid.schedule B j).Slot x w → (A x w).cost ≤ C) :
    (Grid.schedule B j).CostLimit A C := by
  intro x w h
  have hc := hA.stage_core h.1
  refine ⟨?_,hc.scale_hi.trans (hC _ _ h.1)⟩
  have h' := hc.scale_lo
  rw [Word.scale_eq, Real.one_le_sqrt, one_le_div (Nat.cast_pos.mpr (A x w).pos)] at h'
  exact_mod_cast h'

end Prepared
end Erdos66
