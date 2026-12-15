import Conjectures.JointWordBiasedMove

/-! Transfer all stationarity identities to the enlarged sample using the
absolute comparison error before taking the average over input tuples. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)] [∀ N, Nonempty (Ω N)]

theorem biased_close (E : (N : ℕ) → Ω N → Prop) (f g : (N : ℕ) → Ω N → ℝ)
    (he : Tendsto (fun N => uniformMean fun x => |f N x - g N x|) atTop (𝓝 0)) :
    Tendsto (fun N => biased (E N) (f N) - biased (E N) (g N)) atTop (𝓝 0) := by
  have hh := he.const_mul 2
  rw [mul_zero] at hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with N hN
  rw [Real.dist_eq,sub_zero,biased,biased,← mean_sub]
  refine (mean_abs _).trans_lt (lt_of_le_of_lt ?_ hN)
  exact bias_bound (E N) (f := fun x => |f N x - g N x|) fun _ => abs_nonneg _

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a)
    {E : (N : ℕ) → Inputs target N → Prop}

def more (len : I → ℕ) (E : (N : ℕ) → Inputs target N → Prop) (N : ℕ) (x : Copies (E N)) :=
  family ht len N (sampleOf (E N) x)

theorem Roots.biased_stationary (h : c.Roots len) (he : Robust E)
    (S : Finset I) (hs : ∀ i ∈ S, s.base i = i) (b : {z // target z = true}) :
    StationaryTests (more ht len E) S (h.times b) := by
  intro F
  let U := fun N (a : Inputs target N) => productTest S coord F (family ht len N a)
  let V := fun N (a : Inputs target N) => jointCut ht b a len S F
  let W := fun N (a : Inputs target N) => jointFresh ht a len S (h.times b) F
  let Z := fun N (a : Inputs target N) =>
    productTest S coord (advance (h.times b) F) (family ht len N a)
  have hx : Tendsto (fun N => biased (E N) (U N) - biased (E N) (V N)) atTop (𝓝 0) :=
    he.biased_move b U (M := ∏ i ∈ S, ‖F i‖) (fun N a => product_bound F (family ht len N a))
  have hy := biased_close E V W (h.absolute_cuts ht S hs b F)
  have hz := biased_close E W Z (absolute_transfer ht len S (h.times b) F)
  have hu := (hx.add hy).add hz
  simp only [sub_add_sub_cancel,zero_add] at hu
  exact hu
end Circuits

end
end FerayNonpower.Joint
