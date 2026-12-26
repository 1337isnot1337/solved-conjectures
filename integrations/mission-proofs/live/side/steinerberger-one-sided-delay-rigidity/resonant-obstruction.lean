import Mathlib
import Definitions.Def_Prove2MeSteinerbergerDelayPeriods

/-
Formalization of the resonant-period obstruction in the solved-conjectures record
results/steinerberger-one-sided-delay-rigidity/PROOF.md
(https://github.com/1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
curated by OpenAI Codex and Cinna Davis; coordination issue #1092). The written argument is the
record's; this Lean proof is new (the record has no Lean formalization of this step).
-/

set_option autoImplicit false

open Prove2MeSteinerbergerDelayPeriods

open scoped BigOperators

theorem solution (T : ℝ) (hT : 0 < T) (hR : Resonant T) (f : ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) (hp : Function.Periodic f T) (hE : OneSided f)
    (hn : ∃ x, f x < 0) : ∃ c : ℝ, ∀ x, f x=c := by
  obtain ⟨m, hm⟩ := hR
  have hp1 : Function.Periodic f 1 := by
    rw [← hm]; exact hp.int_mul m
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hc : Continuous f := hf.continuous
  have hdp : Function.Periodic (deriv f) 1 := by
    intro x
    have hfun : (fun y => f (y + 1)) = f := funext hp1
    calc deriv f (x + 1) = deriv (fun y => f (y + 1)) x := (deriv_comp_add_const (f := f) 1 x).symm
      _ = deriv f x := by rw [hfun]
  have hzero : ∀ x, f x < 0 → deriv f x = 0 := by
    intro x hx
    have h := hE x hx
    rw [hp1 x, hp1.sub_eq x, hdp x, hdp.sub_eq x] at h
    linarith
  obtain ⟨x0, hx0⟩ := hn
  refine ⟨f x0, ?_⟩
  let S : Set ℝ := {x | f x = f x0}
  have hclosed : IsClosed S := isClosed_eq hc continuous_const
  have hU : IsOpen {y : ℝ | f y < 0} := isOpen_lt hc continuous_const
  have hopen : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro x hx
    have hxS : f x = f x0 := hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x (show f x < 0 by rw [hxS]; exact hx0)
    refine ⟨ε, hε, fun y hy => ?_⟩
    have hb := (convex_ball x ε).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hd z) (fun z hz => by rw [hzero z (hball hz), norm_zero])
      (Metric.mem_ball_self hε) hy
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hb
    show f y = f x0
    rw [hb, hxS]
  have huniv : S = Set.univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x0, rfl⟩
  intro x
  have hx : x ∈ S := huniv ▸ Set.mem_univ x
  exact hx
