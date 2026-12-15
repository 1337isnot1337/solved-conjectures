import Conjectures.JointWordPalette

/-! The simultaneous version of the row test. All designated starts
carry their own coloring of the same labels. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

namespace Circuits

variable {I A V C : Type*} [Fintype I] [Fintype V] [Nonempty V] [Fintype C]
    {c : Circuits I A} {target : A → Bool} {len : I → ℕ} {s : c.Starts}
    (ht : ∀ a, target (c.flip a) = !target a) (b : {a // target a = true})
    (g : {a // target a = true} → Perm V) {B : ℕ} {ρ M : ℝ}

theorem near_colors (d : I → V → C) (near : error ht b g s d < ρ)
    (hM : 0 ≤ M)
    (H : (I → C) → (I → C) → ℝ) (hH : ∀ r t, |H r t| ≤ M) :
    let p := paint (fun j => d (s.base j))
    let a := lifted ht b g s
    |pairMean (fun u v => H (p (a u)) (p (a v))) -
      pairMean (fun x y => H (p x) (p y))| ≤ 4 * M * ρ := by
  intro p a
  have he (v : V) : shifted b ht g (row ht g s d) v = p (a v) :=
    funext (lifted_color ht b g s d v)
  have hu (f : (I → C) → ℝ) (hf : ∀ z, |f z| ≤ M) :
      |uniformMean (fun v => f (p (a v))) - uniformMean (fun x => f (p x))| ≤ 2 * M * ρ := by
    have hh := color_test _ (fun j => d (s.base j)) (shifted_marginal b ht g s d) f hf
    have h₁ := hh.trans (mul_le_mul_of_nonneg_left near.le (by positivity : 0 ≤ 2 * M))
    simp_rw [he] at h₁
    exact h₁
  refine (double_test (fun v => p (a v)) p H hH hu).trans_eq ?_
  ring

theorem Roots.all_colors (h : c.Roots len) (d : I → V → C)
    (ha : Allowed ht g len s (fun _ => 1) d B) (hx : ¬ exceptionalRow ht g C B ρ)
    (hM : 0 ≤ M)
    (H : (I → C) → (I → C) → ℝ) (hH : ∀ r t, |H r t| ≤ M) :
    let p := paint (fun j => d (s.base j))
    let a := lifted ht b g s
    |pairMean (fun u v => H (p (a u)) (p (a v))) -
      pairMean (fun x y => H (p x) (p y))| ≤ 4 * M * ρ := by
  intro p a
  have near : error ht b g s d < ρ := by
    apply lt_of_not_ge
    intro hfar
    have hf := (ha.steps h).shifted b
    have heq : c.shiftedTwist b (wrap len s (fun _ => (1 : Perm C))) = fun _ => 1 := by
      funext k
      simp [shiftedTwist,restore,wrap,← Perm.inv_def]
    rw [heq] at hf
    exact hx ⟨_,hf,hfar⟩
  exact near_colors ht b g d near hM H hH

omit [Fintype V] [Nonempty V] [Fintype C] in
theorem Roots.align_all (h : c.Roots len) (s : c.Starts) (S : Finset I)
    (hs : ∀ i ∈ S, s.base i = i) [∀ i, NeZero (len i)] :
    ∃ e : ∀ i, Fin (len i) ↪ I,
      (∀ i ∈ S, ∀ k, s.base (e i k) = i) ∧
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k l, e i k ≠ e j l) ∧
      ∀ i ∈ S, ∀ u v,
        walk ht (change g b u v) i (len i) =
          walk ht g i (len i) * switches (c.mask b i) true
            (lifted ht b g s u ∘ e i) (lifted ht b g s v ∘ e i) (len i) := by
  have ha (i : I) : ∃ e : Fin (len i) ↪ I, i ∈ S →
      (∀ k, s.base (e k) = i) ∧ ∀ u v,
        walk ht (change g b u v) i (len i) = walk ht g i (len i) * switches
          (c.mask b i) true (lifted ht b g s u ∘ e) (lifted ht b g s v ∘ e) (len i) := by
    by_cases hi : i ∈ S
    · obtain ⟨e,he,hw⟩ := h.align_marks ht b g (hs i hi) (n := len i) rfl
      exact ⟨e,fun _ => ⟨he,hw⟩⟩
    · exact ⟨⟨_,h.phase_injective rfl⟩,fun hn => (hi hn).elim⟩
  choose e he using ha
  refine ⟨e,fun i hi => (he i hi).1,?_,fun i hi => (he i hi).2⟩
  intro i hi j hj hij k l hkl
  exact hij (((he i hi).1 k).symm.trans ((congrArg s.base hkl).trans ((he j hj).1 l)))

end Circuits

end
end FerayNonpower.Joint
