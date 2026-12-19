import Conjectures.JointWordSources
import Conjectures.NonpowerWordCollisions

/-! Compare the colors at the actual cuts in all circuits to colors of
independent labels. The observables here can depend jointly on every hit. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {I A V C : Type*} [Fintype I] [Fintype C] [Fintype V]

/-- A different deterministic color map at every position. -/
def paint (colors : I → V → C) (x : I → V) (i : I) : C := colors i (x i)

omit [Fintype C] in
theorem paint_mass (colors : I → V → C) (z : I → C) :
    empirical (paint colors) z =
      ∏ i, ((∑ v, if colors i v = z i then (1 : ℝ) else 0) / Fintype.card V) := by
  unfold empirical
  rw [prod_div_distrib,Fintype.prod_sum,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases h : paint colors x = z
  · rw [ite_eq_left h]
    exact (prod_eq_one fun i _ => ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

theorem array_mean [Nonempty V] (x : V → I → C) (f : (I → C) → ℝ) :
    uniformMean (fun v => f (x v)) = ∑ z, empirical x z * f z := by
  unfold uniformMean
  rw [← empirical_average x f,mul_div_cancel_left₀ _ (by positivity)]

theorem color_test [Nonempty V] (x : V → I → C) (colors : I → V → C)
    (hm : ∀ z i, cylinder (empirical x) z {i} =
      (∑ v, if colors i v = z i then (1 : ℝ) else 0) / Fintype.card V)
    (f : (I → C) → ℝ) {M : ℝ} (hf : ∀ z, |f z| ≤ M) :
    |uniformMean (fun v => f (x v)) - uniformMean (fun y => f (paint colors y))| ≤
      2 * M * distance (empirical x) := by
  rw [array_mean x, array_mean (paint colors), ← sum_sub_distrib,distance]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show ∀ a : ℝ, 2 * M * (a / 2) = a * M by intro a; ring, sum_mul]
  apply sum_le_sum
  intro z _
  rw [← sub_mul,abs_mul,paint_mass]
  simp only [hm]
  exact mul_le_mul_of_nonneg_left (hf z) (abs_nonneg _)

namespace Circuits

variable {c : Circuits I A} {target : A → Bool}
  (ht : ∀ a, target (c.flip a) = !target a)
  (b : {a // target a = true})
  (g : {a // target a = true} → Perm V)
  (s : c.Starts) (colors : I → V → C)

def observe (c : Circuits I A) (b : {a // target a = true}) (z : I → C)
    (i : {i // c.hit b i}) : C := z (c.source b i.val)

def recorded (v : V) (i : {i // c.hit b i}) : C :=
  colors (s.base i.val) (mark b ht g s v i.val)

def independent (s : c.Starts) (b : {a // target a = true}) (colors : I → V → C)
    (y : I → V) (i : {i // c.hit b i}) : C := colors (s.base i.val) (y i.val)

omit [Fintype C] in
theorem independent_mean (f : ({i // c.hit b i} → C) → ℝ) :
    uniformMean (fun y => f (c.observe b (paint (fun i => colors (s.base i)) y))) =
      uniformMean (fun y => f (independent s b colors y)) := by
  obtain ⟨e,he⟩ := c.source_permutation b
  let E := Equiv.arrowCongr e.symm (Equiv.refl V)
  have hh (y : I → V) :
      c.observe b (paint (fun i => colors (s.base i)) y) = independent s b colors (E y) := by
    funext i
    have hb : s.base (c.source b i.val) = s.base i.val := by
      unfold source
      split
      · exact s.fixed _
      · rfl
    change colors (s.base (c.source b i.val)) (y (c.source b i.val)) =
      colors (s.base i.val) (y (e i.val))
    rw [hb,he i.val i.property]
  simp_rw [hh]
  exact mean_equiv E (fun y => f (independent s b colors y))

variable [Nonempty V]

theorem endpoint_test (f : ({i // c.hit b i} → C) → ℝ) {M : ℝ} (hf : ∀ z, |f z| ≤ M) :
    |uniformMean (fun v => f (recorded ht b g s colors v)) -
      uniformMean (fun y => f (independent s b colors y))| ≤
    2 * M * distance (empirical (shifted b ht g (row ht g s colors))) := by
  have ha (v : V) :
      c.observe b (shifted b ht g (row ht g s colors) v) = recorded ht b g s colors v :=
    funext fun i => shifted_at_source b ht g s colors v i.property
  have h := color_test _ (fun i => colors (s.base i))
    (shifted_marginal b ht g s colors) (fun z => f (c.observe b z)) (fun z => hf _)
  simp_rw [ha] at h
  rw [independent_mean] at h
  exact h

/-- Compare arbitrary bounded tests of the two joint endpoint-color lists. -/
theorem endpoints_test (f : ({i // c.hit b i} → C) → ({i // c.hit b i} → C) → ℝ)
    {M : ℝ} (hf : ∀ z w, |f z w| ≤ M) :
    |uniformMean (fun u => uniformMean (fun v =>
       f (recorded ht b g s colors u) (recorded ht b g s colors v))) -
     uniformMean (fun x => uniformMean (fun y =>
       f (independent s b colors x) (independent s b colors y)))| ≤
    4 * M * distance (empirical (shifted b ht g (row ht g s colors))) := by
  refine (double_test (recorded ht b g s colors) (independent s b colors) f hf
    (fun φ hφ => endpoint_test ht b g s colors φ hφ)).trans_eq ?_
  ring

variable [Fintype A] {len : I → ℕ}

/-- Probability of even one allowed family of colorings and one joint
bounded test separating the actual and independent endpoint colors. -/
def endpoint_error (W : Type*) [Fintype W] (len : I → ℕ) (R : I → Perm C) (B : ℕ) (ε : ℝ) :=
  fraction (fun a : {z // target z = true} → Perm W =>
    ∃ d, Allowed ht a len s R d B ∧
    ∃ f : ({i // c.hit b i} → C) → ({i // c.hit b i} → C) → ℝ, (∀ z w, |f z w| ≤ 1) ∧
      ε ≤ |uniformMean (fun u => uniformMean (fun v =>
        f (recorded ht b a s d u) (recorded ht b a s d v))) -
      uniformMean (fun x => uniformMean (fun y =>
        f (independent s b d x) (independent s b d y)))|)

theorem Roots.endpoint_bound (h : c.Roots len) (R : I → Perm C) (B : ℕ) (ε : ℝ) :
    0 ≤ endpoint_error ht b s V len R B ε ∧
      endpoint_error ht b s V len R B ε ≤
        fails V ht (c.shiftedTwist b (wrap len s R)) (B + B) (ε / 4) := by
  unfold endpoint_error fails
  refine ⟨fraction_nonneg _, fraction_mono ?_⟩
  rintro a ⟨d,hd,f,hf,hfar⟩
  refine ⟨_,(hd.steps h).shifted b,?_⟩
  have hp := hfar.trans (endpoints_test ht b a s d f hf)
  rw [mul_one] at hp
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by rwa [mul_comm])

omit [Fintype V] [Nonempty V] in
theorem Roots.endpoint_limit [Nonempty C] (h : c.Roots len)
    (R : I → Perm C) (B : ℕ) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun N => endpoint_error ht b s (Fin N) len R B ε) atTop (𝓝 0) := by
  have lim := h.follows_limit ht (c.shiftedTwist b (wrap len s R)) (B + B)
    (show 0 < ε / 4 by positivity)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have : NeZero N := ⟨hN.ne'⟩
    exact (h.endpoint_bound ht b s (V := Fin N) R B ε).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have : NeZero N := ⟨hN.ne'⟩
    exact (h.endpoint_bound ht b s (V := Fin N) R B ε).2
end Circuits

end
end FerayNonpower.Joint
