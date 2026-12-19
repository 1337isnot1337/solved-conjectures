import Conjectures.JointWordOffsetPlay

/-! Bounded tests remain bounded at each discrete step. A pair touching a
slot of vanishing mass contributes zero to the limit, independently of
its arithmetic data. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {P : Type} {m : ℕ} [NeZero m] (e : Option P ≃ P)
    {M : ℝ} {H : SlotTest P (ZMod m)} {z : SlotState P (ZMod m)}

def SlotBound (H : SlotTest P (ZMod m)) (M : ℝ) :=
  ∀ z, GoodMass z.1 → |H z| ≤ M

def meshTerm (D : ℕ) (H : SlotTest P (ZMod m)) (z : SlotState P (ZMod m)) (p : P × P) :=
  z.1 p.1 * z.1 p.2 * offsetPlay e p D H z

def meshKernel (D : ℕ) (H : SlotTest P (ZMod m)) (z : SlotState P (ZMod m)) :=
  ∑' p, meshTerm e D H z p

omit [NeZero m] in
theorem SlotBound.pair (h : SlotBound H M) (hz : GoodMass z.1) (p : P × P) (D : ℕ) :
    |offsetPlay e p D H z| ≤ M := by
  let q := lastOffset D (z.1 p.1)
  let f := fun k : ℕ => H (play e p z (mesh q k) (k + (0 : ZMod m)))
  have hh : offsetPlay e p D H z = uniformMean (fun k : Fin (q+1) => f k.val) := by
    unfold offsetPlay markedGrid offsetMean uniformMean
    rw [Fintype.card_fin,Fin.sum_univ_eq_sum_range]
  rw [hh]
  exact mean_bound fun k => h _ (good_play e p z hz (mesh_mem k.isLt.le) _)

omit [NeZero m] in
theorem SlotBound.term (h : SlotBound H M) (hz : GoodMass z.1) (p : P × P) (D : ℕ) :
    |meshTerm e D H z p| ≤ M * (z.1 p.1 * z.1 p.2) := by
  have hp := mul_nonneg (hz.1 p.1) (hz.1 p.2)
  rw [meshTerm,abs_mul,abs_of_nonneg hp,mul_comm M]
  exact mul_le_mul_of_nonneg_left (h.pair e hz p D) hp

omit [NeZero m] in
theorem SlotBound.total (h : SlotBound H M) (hz : GoodMass z.1) (D : ℕ) :
    HasSum (meshTerm e D H z) (meshKernel e D H z) :=
  (Summable.of_norm_bounded ((prob_pairs hz).summable.mul_left M)
    (fun p => by rw [Real.norm_eq_abs]; exact h.term e hz p D)).hasSum

omit [NeZero m] in
theorem SlotBound.kernel (h : SlotBound H M) (D : ℕ) : SlotBound (meshKernel e D H) M := by
  intro y hy
  have hs := (h.total e hy D).summable
  have hu := (prob_pairs hy).mul_left M
  rw [mul_one] at hu
  rw [meshKernel,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.norm).trans (hasSum_le ?_ hs.norm.hasSum hu)
  intro p
  rw [Real.norm_eq_abs]
  exact h.term e hy p D

variable {F : ℕ → SlotTest P (ZMod m)} {L : SlotTest P (ZMod m)}
    {Z : ℕ → SlotState P (ZMod m)}

theorem TestLimit.weighted (h : TestLimit F L) (hb : ∀ n, SlotBound (F n) M)
    (hz : Matches Z z) (p : P × P) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Tendsto (fun n => meshTerm e (φ n) (F (φ n)) (Z n) p) atTop (𝓝 (slotTerm e L z p)) := by
  have hw := (hz.masses p.1).mul (hz.masses p.2)
  by_cases hp : z.1 p.1 * z.1 p.2 = 0
  · rw [hp] at hw
    have he := hw.const_mul M
    rw [mul_zero] at he
    rw [slotTerm,hp,zero_mul,Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq,sub_zero]
    exact ((hb (φ n)).term e (hz.good n) p _).trans_lt hn
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
  exact hw.mul (h.pair e p hz (lt_of_le_of_ne (hz.limit.1 _) (Ne.symm h₁))
    (lt_of_le_of_ne (hz.limit.1 _) (Ne.symm h₂)) hφ)

theorem TestLimit.kernel (h : TestLimit F L) (hb : ∀ n, SlotBound (F n) M)
    (ha : AdmissibleTest e L) :
    TestLimit (fun n => meshKernel e n (F n)) (slotKernel e L) := by
  intro φ hφ W y hy
  exact weighted_sums (fun n => (hb (φ n)).total e (hy.good n) (φ n))
    (ha _ hy.limit).2.hasSum (fun n => prob_pairs (hy.good n)) (prob_pairs hy.limit)
    (fun n p => (hb (φ n)).term e (hy.good n) p (φ n))
    (fun p => h.weighted e hb hy p hφ) (fun p => (hy.masses p.1).mul (hy.masses p.2))

omit [NeZero m] in
theorem SlotBound.iterate (h : SlotBound H M) (D r : ℕ) :
    SlotBound ((meshKernel e D)^[r] H) M := by
  induction r with
  | zero => exact h
  | succ r ih => rw [Function.iterate_succ_apply']; exact ih.kernel e D

theorem TestLimit.iterate [Countable P] (h : TestLimit F L) (hb : ∀ n, SlotBound (F n) M)
    (hl : RegularSlot L M) (r : ℕ) :
    TestLimit (fun n => (meshKernel e n)^[r] (F n)) ((slotKernel e)^[r] L) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    exact TestLimit.kernel e (F := fun n => (meshKernel e n)^[r] (F n))
      (L := (slotKernel e)^[r] L) (by exact ih) (fun n => (hb n).iterate e n r)
      ((hl.iterate e r).admissible e)

end
end FerayNonpower.Joint
