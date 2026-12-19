import Conjectures.JointWordCounting

/-! A uniform statement over all arrays compatible with a common random tuple
of permutations. There is no independence assumption on the choice of array. -/

namespace FerayNonpower.Joint

open Finset Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A C : Type*} [Fintype I] [Fintype A] [Fintype C]
  (c : Circuits I A) (r : A → I → Equiv.Perm C) (target : A → Bool)

/-- Uniform probability of even one compatible row law far from the
product of its marginals. It is a fraction of tuples, not of arrays. -/
def exceptional (V : Type*) [Fintype V] (B : ℕ) (ε : ℝ) : ℝ :=
  fraction (fun g : {a // target a = true} → Equiv.Perm V =>
    ∃ x : V → I → C, c.Admits r target x B g ∧ ε ≤ distance (empirical x))

theorem exceptional_nonneg (V : Type*) [Fintype V] (B : ℕ) (ε : ℝ) :
    0 ≤ c.exceptional r target V B ε := by
  unfold exceptional
  exact fraction_nonneg _

variable {c target} {len : I → ℕ} [Nonempty C]

theorem Roots.estimate (h : c.Roots len) (ht : ∀ a, target (c.flip a) = !target a)
    (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (V : Type*) [Fintype V] [Nonempty V], (B : ℝ) / Fintype.card V ≤ δ →
      c.exceptional r target V B ε ≤
        bound (Fintype.card V) (Fintype.card (I → C)) B (Fintype.card {a // target a = true}) δ := by
  obtain ⟨δ,hd,hs⟩ := h.stability ht r he
  refine ⟨δ,hd,?_⟩
  intro V _ _ hB
  refine le_trans (fraction_mono ?_) (c.excess_bound (V := V) r target B δ)
  rintro g ⟨x,ha,hfar⟩
  refine ⟨x,le_of_not_gt ?_,ha⟩
  intro hlt
  exact hfar.not_gt (hs _ (empirical_total x) (empirical_nonneg x) hlt.le
    fun a y s hsub => (ha.near ht a y s hsub).trans hB)

/-- Uniformity in the choice of array includes every family of colorings
selected after seeing the same input permutations. -/
theorem Roots.array_limit (h : c.Roots len) (ht : ∀ a, target (c.flip a) = !target a)
    (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N => c.exceptional r target (Fin N) B ε) atTop (𝓝 0) := by
  obtain ⟨δ,hd,hs⟩ := h.estimate (r := r) ht B he
  have small : Tendsto (fun N : ℕ => (B : ℝ) / N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (bound_vanishes (Fintype.card (I → C)) B (Fintype.card {a // target a = true}) hd)
    (Eventually.of_forall fun N => c.exceptional_nonneg r target (Fin N) B ε) ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), small.eventually (gt_mem_nhds hd)] with N hN hB
  have : NeZero N := ⟨hN.ne'⟩
  have hb := hs (Fin N)
  rw [Fintype.card_fin] at hb
  exact hb hB.le

end Circuits

end
end FerayNonpower.Joint
