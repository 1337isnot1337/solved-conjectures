module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteGridTop.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteGridLower

/-! The last position is the entire later top. Its charged radius is
2^(y−m), even when the earlier interval ends below the top. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Grid

def freeStrings (g : Grid) (y : ℕ) := (2:ℝ)^(g.freeBits y)

def topRatio (r : Grid) (y z : ℕ) := (2:ℝ)^(y-r.m) / (2:ℝ)^(z-r.m)

theorem freeStrings_pos (g : Grid) (y : ℕ) : 0 < freeStrings g y := by
  unfold freeStrings
  positivity

variable {g r : Grid} {B : ℕ → ℕ} {A : Library} {i j y z t a u : ℕ}
    {b p T L : ℝ}

theorem top_free (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t) :
    g.freeCount y r.m t = 2^(y-r.m) := by
  rw [Released.freeCount_eq (g := g) (Or.inl hr) hy,min_eq_right (by omega)]

theorem old_free_total (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t) :
    (g.freeCount y 0 r.m : ℝ) * (↑(2^(y-r.m) : ℕ) : ℝ) = freeStrings g y := by
  have h := g.freeCount_add y 0 r.m t
  rw [zero_add] at h
  rw [← top_free hr hy ht,← Nat.cast_mul,← h]
  simp [freeCount,freeStrings,min_eq_left ht,freeBits]

theorem later_free_total (r : Grid) (y t : ℕ) :
    (r.freeCount r.m 0 r.m : ℝ) * (↑(2^(y-r.m) : ℕ) : ℝ) =
      freeStrings r (r.m+t) * topRatio r y (r.m+t) := by
  have h0 : r.freeBits 0 = 0 := by simp [freeBits]
  rw [freeStrings,topRatio,freeCount,zero_add,min_self,_root_.min_zero,h0,Nat.sub_zero,freeBits_m,
    freeBits_top r (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_add,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem checked_top (A : Library) (vg : g.Valid) (vr : r.Valid)
    (hr : g.m ≤ r.m) (hy : g.m ≤ y) (ht : y ≤ r.m+t)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (hT : 1 ≤ T)
    (ha : a ∈ (g.slice A y r.m t).D) (hu : u ∈ (r.full A r.m t).D) :
    let O := g.slice A y r.m t
    let N := r.full A r.m t
    ∃ he : N.q = O.q, Part.Checked b p T
      ⟨pairing O N a u he,↑(2^(y-r.m) : ℕ),↑(2^(y-r.m) : ℕ),1⟩ := by
  have hg : g.Released r.m t := Or.inl hr
  have hn : r.Released r.m t := Or.inl le_rfl
  have hq := (hn.radix A vr (r.m+t)).trans (hg.radix A vg y).symm
  have he : (r.full A r.m t).q = (g.slice A y r.m t).q := hq
  have hpos : 0 < 2^(y-r.m) := by positivity
  have ho : (g.slice A y r.m t).D ⊆ range (2^(y-r.m)) := by
    rw [hg.slice_D A vg hy,top_free hr hy ht]
  have h1 : (1:ℝ) ≤ (↑(2^(y-r.m) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_of_lt hpos
  refine ⟨he,h1,Nat.cast_nonneg _,zero_le_one,?_⟩
  exact top_position (A := pairing _ _ a u he) hpos ho
    (by change ((g.slice A y r.m t).fiber a).card ≤ 1; rw [hg.slice_fiber A vg ha,card_singleton])
    (by change ((r.full A r.m t).fiber u).card ≤ 1; rw [hn.full_fiber A vr hu,card_singleton])
    hb hp hT

def CompleteRun (g r : Grid) (A : Library) (y z : ℕ) (L b p T : ℝ) : Prop :=
  ∀ a ∈ (g.slice A y 0 z).D, ∀ u ∈ (r.full A 0 z).D,
  ∃ E : Run (g.slice A y 0 z) (r.full A 0 z) a u b p T,
    E.n ≤ 5*r.d ∧ E.product Part.k ≤ (log L)^(2*r.d) ∧
    E.product Part.u = freeStrings g y ∧
    E.product Part.f = freeStrings r z * topRatio r y z

theorem Frame.complete (H : Frame B A i j y (√(log L)) b p T) (hl : 1 ≤ log L)
    (hy : y ≤ z) (hz : (schedule B j).m ≤ z) :
    CompleteRun (schedule B i) (schedule B j) A y z L b p T := by
  have hr : (schedule B i).m ≤ (schedule B j).m := (strict_m B).monotone H.order
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hz
  unfold CompleteRun
  rw [slice_add,full_add,zero_add]
  intro a ha u hu
  rw [Word.join_mem] at ha hu
  obtain ⟨E,hn,ho,hn',e,he,hk⟩ := H.lower _ ha.1 _ hu.1
  obtain ⟨heq,hc⟩ := checked_top A (valid B i) (valid B j) hr H.low hy H.b_one H.p_one
    H.t_one ha.2 hu.2
  refine ⟨E.append heq hc,?_,?_,?_,?_⟩
  · change E.n+1 ≤ 5*(schedule B j).d
    have hd := (schedule B j).d_pos
    have := cost_count (valid B j) hn
    omega
  · rw [Run.product_append]
    change E.product Part.k * 1 ≤ _
    rw [mul_one]
    exact hk.trans (cost_product (valid B i) (mono_d B H.order)
      (he.trans (min_le_left _ _)) hl)
  · rw [Run.product_append,ho]
    exact old_free_total hr H.low hy
  · rw [Run.product_append,hn']
    exact later_free_total _ _ _

end Erdos66.Remote
