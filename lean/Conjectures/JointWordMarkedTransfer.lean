import Conjectures.JointWordMarkedCost

/-! In a fixed family of signed roots the effect of a common switch
on tests of marked samples is asymptotically the same as independent
cuts. Reweighting by a robust event preserves the comparison. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    [Fintype A] {m : ℕ} [NeZero m] {M : ℝ}

theorem Roots.marked_absolute (h : c.Roots len) (t : Finset I) (hs : ∀ i ∈ t, s.base i = i)
    (H : I → Reading J m → ℝ) (hM : 1 ≤ M) (hH : ∀ i r, |H i r| ≤ M) :
    Tendsto (fun N => uniformMean fun f => |markedCut ht b f len t H (N := N) -
      markedFresh ht f len t (h.times b) H|) atTop (𝓝 0) := by
  have : ∀ i, NeZero (len i) := fun i => ⟨(h.pos i).ne'⟩
  have hm : 0 < M := zero_lt_one.trans_le hM
  let K := blockCost t (fun i => Fin (len i)) M + 2 * M ^ t.card
  have hK : 0 < K := add_pos_of_nonneg_of_pos
    (blockCost_nonneg _ _ hm.le) (by positivity)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ρ := ε / (2 * K)
  have hp : 0 < ρ := by unfold ρ; positivity
  obtain ⟨q,hq,hc⟩ := common_marked len (fun i => c.mask (n := len i) b i) hp H hm.le hH
  have : NeZero q := ⟨hq.ne'⟩
  have hl : Tendsto (fun N : ℕ => N+1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tendsto_id
  have hlim := (h.follows_limit ht (twistRows b len s q m) (q+q) hp).comp hl
  filter_upwards [hc,hlim.eventually (gt_mem_nhds hp)] with N hN hsmall
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ((mean_const 0).ge.trans
    (mean_mono fun _ => abs_nonneg _))]
  refine (h.marked_mean ht b t hs H hM hp.le hH hN).trans_lt ?_
  calc
    _ ≤ blockCost t (fun i => Fin (len i)) M * ρ + 2 * M ^ t.card * ρ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall.le (by positivity))
    _ = K * ρ := by unfold K; ring
    _ = ε / 2 := by unfold ρ; field_simp
    _ < ε := half_lt_self hε

theorem Roots.marked_stationary (h : c.Roots len) {E : (N : ℕ) → Inputs target N → Prop}
    (he : Robust E) (t : Finset I) (hs : ∀ i ∈ t, s.base i = i)
    (H : I → Reading J m → ℝ) (hM : 1 ≤ M) (hH : ∀ i r, |H i r| ≤ M) :
    Tendsto (fun N => biased (E N) (fun g => markedFresh ht g len t (fun _ => 0) H) -
      biased (E N) (fun g => markedFresh ht g len t (h.times b) H)) atTop (𝓝 0) := by
  let U := fun N (a : Inputs target N) => markedFresh ht a len t (fun _ => 0) H
  let V := fun N (a : Inputs target N) => markedCut ht b a len t H
  let W := fun N (a : Inputs target N) => markedFresh ht a len t (h.times b) H
  have hb (N) (a) : |U N a| ≤ M ^ t.card := by
    unfold U markedFresh
    rw [Finset.abs_prod,← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => marked_bound (hH j) _
  have hx : Tendsto (fun N => biased (E N) (U N) - biased (E N) (V N)) atTop (𝓝 0) :=
    he.biased_move b U hb
  have hy := biased_close E V W (h.marked_absolute ht b t hs H hM hH)
  have hz := hx.add hy
  simp only [sub_add_sub_cancel,zero_add] at hz
  exact hz

end Circuits

end
end FerayNonpower.Joint
