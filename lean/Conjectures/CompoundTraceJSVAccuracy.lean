import Conjectures.CompoundTraceJSVObservable

/-! Converting additive accuracy into relative accuracy. The lower
bound on each observed class is independent of its current hole weight. -/

namespace CompoundTrace.RandomTape.JSV
open Finset
noncomputable section

structure Relative (K a u : ℝ) : Prop where
  pos : 0 < u
  err : K * |a-u| ≤ u

variable {n T : ℕ} {M M' : Input n} {H : Holes n}

theorem Balanced.truth_lower (b : Balanced M H) (h : total M ≤ total M') (i : Test n) :
    total M ≤ 4 * (truth M M' H i * mass M H) := by
  have ht := b.total_pos
  rcases i with _|(_|⟨x,v⟩) <;> rw [truth,div_mul_cancel₀ _ b.mass_pos.ne']
  · linarith
  · linarith
  exact b.low x v

theorem Balanced.relative (b : Balanced M H) (h : total M ≤ total M') (i : Test n)
    {a : ℝ} (ht : 0 < T) (ha : |a - truth M M' H i| ≤ 1/(accuracy n T : ℝ)) :
    Relative (32*T) a (truth M M' H i) := by
  let u := truth M M' H i
  have hl : total M ≤ 4 * (u * mass M H) := b.truth_lower h i
  have hp : 0 < u * mass M H := by linarith only [hl,b.total_pos]
  have up : 0 < u := pos_of_mul_pos_left hp b.mass_pos.le
  refine ⟨up,(mul_le_mul_of_nonneg_left ha (by positivity)).trans ?_⟩
  rw [← mul_div_assoc,mul_one,div_le_iff₀ (by unfold accuracy; positivity)]
  apply le_of_mul_le_mul_right _ b.mass_pos
  calc
    _ ≤ (32*T) * ((1+4*(n:ℝ)^2)*total M) :=
      mul_le_mul_of_nonneg_left b.mass_upper (by positivity)
    _ ≤ (32*T) * ((1+4*(n:ℝ)^2)*(4*(u*mass M H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)
    _ = (128*T*(1+4*(n:ℝ)^2))*(u*mass M H) := by ring
    _ ≤ (accuracy n T : ℝ)*(u*mass M H) := by
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      unfold accuracy
      push_cast
      have hn : 1 + 4*(n:ℝ)^2 ≤ 8*((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α:=ℝ) n]
      exact (mul_le_mul_of_nonneg_left hn (by positivity)).trans
        (by nlinarith [show 0 ≤ ((n:ℝ)+1)^2 from sq_nonneg _])
    _ = _ := by change _ = u * _ * _; ring

namespace Relative

variable {K a u b v : ℝ}

theorem lower (h : Relative K a u) (hk : 3 ≤ K) : 2*u ≤ 3*a := by
  have t := (mul_le_mul_of_nonneg_right hk (abs_nonneg (a-u))).trans h.err
  linarith only [t,neg_le_abs (a-u)]

theorem positive (h : Relative K a u) (hk : 3 ≤ K) : 0 < a := by
  linarith only [h.lower hk,h.pos]

theorem ratio (h : Relative K a u) (g : Relative K b v) (hk : 3 ≤ K) :
    K * |a/b-u/v| ≤ 3*(u/v) := by
  have pb := g.positive hk
  have pv := g.pos
  have pu := h.pos
  rw [div_sub_div _ _ pb.ne' pv.ne',abs_div,abs_of_pos (mul_pos pb pv),
    mul_comm b u,
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) pv]
  have sub : |a*v-u*b| ≤ |a-u| *v + u*|b-v| := by
    rw [show a*v-u*b = (a-u)*v-u*(b-v) by ring]
    simpa only [abs_mul,abs_of_pos pv,abs_of_pos pu] using
      abs_sub ((a-u)*v) (u*(b-v))
  have est : K * |a*v-u*b| ≤ 3*u*b := by
    refine (mul_le_mul_of_nonneg_left sub (by linarith : 0 ≤ K)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right h.err pv.le,
      mul_le_mul_of_nonneg_left g.err pu.le,mul_le_mul_of_nonneg_left (g.lower hk) pu.le]
  exact (mul_le_mul_of_nonneg_right est pv.le).trans_eq (by ring)

theorem factor (h : Relative K a u) (g : Relative K b v) (hk : 6 ≤ K) :
    u/v ≤ 2*(a/b) ∧ a/b ≤ 2*(u/v) := by
  have p := h.ratio g (by linarith)
  have q := (mul_le_mul_of_nonneg_right hk (abs_nonneg (a/b-u/v))).trans p
  constructor <;> linarith only [q,neg_le_abs (a/b-u/v),le_abs_self (a/b-u/v),abs_nonneg (a/b-u/v)]

end Relative

end
end CompoundTrace.RandomTape.JSV
