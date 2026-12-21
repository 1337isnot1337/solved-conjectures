module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteGridSlot.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteParts

/-! One actual lower digit of the later grid. At a reused restriction
flatness suffices. Every other restriction was supplied both the old
projection and the projection with its free bits set to zero. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

open Digit Grid

theorem flat_cyclic {W : Word} {d : ℕ} (hg : W.tile.Good (precision d) W.cost) :
    CyclicBound W.q W.D W.D (2*W.cost) := by
  intro v hv
  have h := (le_abs_self _).trans (hg.flat v hv)
  have h' := mul_le_mul_of_nonneg_right
    ((precision_lt d).le.trans (by norm_num : (1 : ℝ)/2 ≤ 1)) (zero_le_one.trans hg.lo)
  have he := cyclicPairs_eq_block (W.tile.table W.tile).toBlock (v := v) hv
  change (cyclicPairs W.q W.D W.D v).card = _ at he
  rw [he]
  linarith only [h,h',hg.hi]

variable {O N : Word} {a z d : ℕ} {P : Finset ℕ} {C b p T u k : ℝ}

theorem tested_pairing (hq : N.q = O.q) (h : N.Tested P) (a z : ℕ) :
    (pairing O N a z hq).Tested P N.coarse N.fine (hashSize N.q) := by
  constructor
  · change CyclicBound O.q P N.D (N.coarse * (1 + P.card / √(O.q : ℝ)))
    rw [← hq]
    exact h.full
  · change CyclicBound O.q P (N.fiber z)
      (N.fine + 20*(P.card / √(O.q : ℝ) / hashSize N.q))
    rw [← hq]
    exact h.label z

structure Limits (W : Word) (b p T : ℝ) : Prop where
  sameB : 2*W.cost ≤ b
  sameP : 2*W.cost ≤ p
  coarse : 2*W.coarse ≤ b
  fine : W.fine + 20 ≤ p
  hash : T ≤ hashSize W.q

theorem checked_fixed (hq : N.q = O.q)
    (ho : Earlier O.q O.D P (O.fiber a) d u k) (z : ℕ)
    {δ : ℕ} (hg : N.tile.Good (precision δ) N.cost) (hl : Limits N b p T)
    (ht : 1 ≤ T)
    (h : O = N ∨ N.Tested O.D ∧ N.Tested P) :
    Part.Checked b p T ⟨pairing O N a z hq,u,1,k⟩ := by
  have hu := ho.facts.free_one
  have hk := ho.facts.loss_one
  have hc := zero_le_one.trans (hg.lo.trans hg.hi)
  refine ⟨hu,zero_le_one,zero_le_one.trans hk,?_⟩
  rcases h with rfl | ⟨h1,h2⟩
  · exact Position.unchanged (flat_cyclic hg) (Subset.refl _) (Subset.refl _)
      (by positivity) hl.sameB hl.sameP hk hu le_rfl ht
  · have hn : 0 ≤ N.coarse :=
      mul_nonneg hc (pow_nonneg
        (log_nonneg (by exact_mod_cast Nat.one_le_of_lt N.pos)) _)
    exact Earlier.new_restriction (A := pairing O N a z hq) ho
      (tested_pairing hq h1 a z) (tested_pairing hq h2 a z) hn hl.coarse
      (by unfold Word.fine; positivity) hl.fine ht hl.hash

theorem checked_free (hq : N.q = O.q)
    (ho : Earlier O.q O.D P (O.fiber a) d u k) (hz : (N.fiber z).card ≤ 1)
    (hb : 1 ≤ b) (hp : 1 ≤ p) (ht : 1 ≤ T) :
    Part.Checked b p T ⟨pairing O N a z hq,u,O.q,k⟩ :=
  ⟨ho.facts.free_one,Nat.cast_nonneg _,zero_le_one.trans ho.facts.loss_one,
    Earlier.free_position (A := pairing O N a z hq) ho hb hp ht hz⟩

structure Frame (B : ℕ → ℕ) (A : Library) (i j y : ℕ) (C b p T : ℝ) : Prop where
  prepared : Prepared B A
  order : i ≤ j
  low : (schedule B i).m ≤ y
  cost : (schedule B i).CostLimit A C
  c_one : 1 ≤ C
  b_one : 1 ≤ b
  p_one : 1 ≤ p
  t_one : 1 ≤ T
  size : ∀ x w, (schedule B j).Slot x w → i < w^2 ∧ y < w^2
  limits : ∀ x w, (schedule B j).Slot x w → Limits (A x w) b p T

namespace Frame

variable {B : ℕ → ℕ} {A : Library} {i j y x w : ℕ} (H : Frame B A i j y C b p T)

include H

theorem slot (h : (schedule B j).Slot x w)
    (ha : a ∈ ((schedule B i).slice A y x w).D)
    (hz : z ∈ ((schedule B j).full A x w).D) :
    let g := schedule B i
    let r := schedule B j
    let O := g.slice A y x w
    let N := r.full A x w
    ∃ (e : ℕ) (k : ℝ) (he : N.q = O.q),
      e*g.l ≤ min g.m (x+w) - min g.m x ∧ k ≤ C^e ∧
      Part.Checked b p T ⟨pairing O N a z he,g.freeCount y x w,r.freeCount r.m x w,k⟩ := by
  obtain ⟨hx,hx'⟩ := earlier_edges H.order h
  have hi := valid B i
  have hj := valid B j
  have hq := slice_radix hi H.prepared.radix y hx hx'
  have hq' := full_radix hj H.prepared.radix h.start_edge h.end_edge
  obtain ⟨d,e,k,he,hk,ho⟩ := projected hi H.prepared.radix H.low H.c_one H.cost hx hx' a ha
  dsimp only
  rcases h.cases with hr | ⟨hx₀,hw⟩
  · rw [hr.freeCount_eq le_rfl,Nat.cast_one,hr.full A hj]
    rw [hr.full A hj] at hq'
    refine ⟨e,k,hq'.trans hq.symm,he,hk,?_⟩
    refine checked_fixed _ ho z (H.prepared.stage_core h) (H.limits x w h) H.t_one ?_
    by_cases hr' : (schedule B i).Restricted x w
    · exact Or.inl (hr'.word A hi y)
    · have hb := (valid_delay B j).2.trans (h.range hj).1
      obtain ⟨hi',hy⟩ := H.size x w h
      exact Or.inr ⟨H.prepared.test_earlier hb hi' hy hx hx' hr',
        H.prepared.test_earlier hb hi' (Nat.zero_lt_of_lt hy) hx hx' hr'⟩
  · have hr : (schedule B j).Released x w :=
      Or.inr ⟨hx₀.ge, by rw [hx₀,hw]; exact le_rfl⟩
    have hm := h.end_le
    have hfree : (schedule B j).freeCount (schedule B j).m x w = 2^w := by
      rw [hr.freeCount_eq le_rfl,min_eq_left (by omega)]
    have hz' := hr.full_fiber A hj hz
    rw [hfree.trans hq.symm]
    refine ⟨e,k,hq'.trans hq.symm,he,hk,?_⟩
    exact checked_free (hq'.trans hq.symm) ho (by rw [hz',card_singleton]) H.b_one H.p_one H.t_one

end Frame
end Erdos66.Remote
