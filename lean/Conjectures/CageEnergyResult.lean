import Conjectures.CageEnergyBound

namespace MooreGap.Cage.Energy
open Finset Filter
open scoped Topology
noncomputable section

theorem choose_damping {b M C : ℝ} (gap : b - M^2 < C) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ b - Real.log r - r^2*M^2 < C := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have e := (tendsto_const_nhds (x := b) |>.sub (h.log one_ne_zero)).sub
    ((h.pow 2).mul_const (M^2))
  rw [Real.log_one,sub_zero,one_pow,one_mul] at e
  exact ((h.eventually (lt_mem_nhds zero_lt_one)).and
    ((show ∀ᶠ x : ℝ in 𝓝[<] 1, x < 1 from self_mem_nhdsWithin).and
      (e.eventually (gt_mem_nhds gap)))).exists

theorem eventually_upper {I : Type*} {l : Filter I} {W m loss E : I → ℝ} {b M C : ℝ}
    (hW : Tendsto W l (𝓝 1)) (hm : Tendsto m l (𝓝 M))
    (hl : Tendsto loss l (𝓝 0)) (gap : b - M^2 < C)
    (control : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ i in l,
      E i ≤ W i ^ 2 * (b - Real.log r) - r^2*(m i)^2 - 2*Real.log (1-r)*loss i) :
    ∀ᶠ i in l, E i < C := by
  obtain ⟨r,hr,hr',h⟩ := choose_damping gap
  have lim := (((hW.pow 2).mul_const (b - Real.log r)).sub
    ((hm.pow 2).const_mul (r^2))).sub (hl.const_mul (2 * Real.log (1-r)))
  rw [one_pow,one_mul,mul_zero,sub_zero] at lim
  filter_upwards [control r hr hr',lim.eventually (gt_mem_nhds h)] with i hu hv
  exact hu.trans_lt hv

end
end MooreGap.Cage.Energy

/-! The second moment supplies a strict gap below the equilibrium energy. -/
namespace MooreGap.Cage.Energy
open Finset Filter
open scoped Topology
noncomputable section

theorem mode_sum {X : Type} [Fintype X] (w x : X → ℝ) (z : ℝ) :
    (∑ i, w i * mode z (x i)) = (∑ i, w i * x i ^ 2)/(2*z) - ∑ i, w i := by
  simp only [mode,mul_sub,mul_one,← mul_div_assoc,sum_sub_distrib,sum_div]

theorem strict {I : Type*} {l : Filter I} {X : I → Type} [∀ i, Fintype (X i)]
    {z : ℝ} (hz : 2 ≤ z) (w x : ∀ i, X i → ℝ) (keep : ∀ i, X i → X i → Prop)
    [∀ i, DecidableRel (keep i)]
    (hw : ∀ᶠ i in l, ∀ a, 0 ≤ w i a) (hx : ∀ᶠ i in l, ∀ a, |x i a| ≤ 2 * Real.sqrt z)
    (hne : ∀ᶠ i in l, ∀ a b, keep i a b → x i a ≠ x i b)
    (hW : Tendsto (fun i => ∑ a, w i a) l (𝓝 1))
    (h₂ : Tendsto (fun i => ∑ a, w i a * x i a ^ 2) l (𝓝 (z+1)))
    (loss : Tendsto (fun i => pairs (w i) (fun a b => if keep i a b then 0 else 1)) l (𝓝 0)) :
    ∀ᶠ i in l, pairs (w i) (fun a b => if keep i a b then Real.log |x i a - x i b| else 0) <
      Real.log z / 2 - ((z+1)/(2*z) - 1)^2/2 := by
  have hm : Tendsto (fun i => ∑ a, w i a * mode z (x i a)) l (𝓝 ((z+1)/(2*z) - 1)) := by
    simp only [mode_sum]
    exact (h₂.div_const (2*z)).sub hW
  have neg : (z+1)/(2*z) - 1 < 0 := by
    apply sub_neg.mpr
    exact (div_lt_iff₀ (by linarith : 0 < 2*z)).mpr (by linarith)
  refine eventually_upper (b := Real.log z / 2) hW hm loss ?_ ?_
  · linarith only [sq_pos_of_ne_zero neg.ne]
  · intro r hr hr'
    filter_upwards [hw,hx,hne] with i p q n
    exact bound (by linarith only [hz]) hr hr' (w i) (x i) (keep i) p q n

end
end MooreGap.Cage.Energy
