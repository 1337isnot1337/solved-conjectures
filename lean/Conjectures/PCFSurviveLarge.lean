import Conjectures.PCFSurviveRate

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

variable [NeZero R]

theorem cheap_cost (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r)
    (hm : m ≤ i) (blocks : Blocks N A Q a I B)
    (few : 100*((T ∩ I.biUnion B).card:ℝ) ≤ 99*(T.card:ℝ)) :
    cost N A (stage N A f σ ω i) (slot f σ i T) ≤
      (996/1000)*(1/R/remain R i) := by
  have hR := hi.trans_le z.rR
  have ht := z.pos.trans_le (z.remain_ge hi.le)
  have h' : remain R i ≤ α^3/1000 := (remain_anti R hm).trans_eq z.m_time
  have half : remain R i ≤ 1/2 := by
    have l := pow_le_pow_left₀ z.alpha_pos.le z.alpha_max 3
    linarith only [l,h']
  have b : 0 < 1-3*α := by linarith [z.alpha_max]
  have size := h.covered.slot_ratio hR (d:=99/100) (by linarith) (by norm_num) hs
  have out := h.outside.slot_ratio hR (d:=1)
    (by rw [one_mul]; exact_mod_cast card_le_card sdiff_subset) (by norm_num) hs
  rw [cost_split _ _ _ _ _ _ _ (I.biUnion B)]
  refine (add_le_add (cost_bound hq b ht size ?_)
    (cost_bound hq (b:=1000) (by norm_num) ht out ?_)).trans ?_
  · intro x hx
    have hx' := (mem_inter.mp (mem_filter.mp hx).1).1
    exact (h.inside x hx').lower (lists x) (degree x) z.pos z.small
      ω i hR.le (z.remain_ge hi.le)
  · intro x hx
    obtain ⟨tx,n⟩ := mem_sdiff.mp (mem_filter.mp hx).1
    have flex : Flexible N A Q a x := fun y => n (mem_biUnion.mpr (blocks.cover x y))
    refine (mul_le_mul_of_nonneg_right (by linarith : 1000*remain R i ≤ α^3)
      (Nat.cast_nonneg (α:=ℝ) Q)).trans ?_
    exact (h.inside x tx).flexible (lists x) (degree x) z.pos z.small
      (by linarith [z.alpha_max]) z.alpha flex ω i hR.le (z.remain_ge hi.le) half
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e : (99/100+ε^2)/(1-3*α) ≤ 993/1000 :=
    (div_le_iff₀ b).mpr (by linarith [z.eps_sq,z.alpha_max])
  linarith only [e,z.eps_sq,z.alpha_max]

end
end PCF
