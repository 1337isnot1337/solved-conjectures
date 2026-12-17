import Conjectures.JointWordPowerLabel

/-! Linearity gives the labelled comparison for all polynomials.
Both arguments of the approximating polynomial stay in [0,1]. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J K : Type} [Fintype J]  {m : ℕ} [NeZero m]
variable {n k N : ℕ}

namespace Circuits

variable {I A : Type} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a)

variable (j : (N : ℕ) → Fin (N+1)) (d : ℕ) [NeZero d]

theorem Roots.power_polynomial (h : c.Roots len) (hi : s.base i = i) (P : Polynomial ℝ) :
    Tendsto (labelGap ht i (len i) d (fun x => P.eval x) j) atTop (𝓝 0) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    have hu := hp.add hq
    rw [zero_add] at hu
    refine hu.congr fun N => ?_
    simp only [labelGap,Polynomial.eval_add,fixedPower,fixedMark,divideMean,mean_add]
    ring
  | monomial n a =>
    have hu := (h.power_tests ht hi j d n).const_mul a
    rw [mul_zero] at hu
    refine hu.congr fun N => ?_
    simp only [labelGap,Polynomial.eval_monomial,fixedPower,fixedMark,divideMean,mean_smul,mul_sub]

omit [Fintype I] in
theorem label_gap_close {f g : ℝ → ℝ} {ε : ℝ}
    (h : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x - g x| ≤ ε) (i : I) (n N : ℕ) :
    |labelGap ht i n d f j N - labelGap ht i n d g j N| ≤ ε + ε := by
  have hl (W : Perm (Fin (N+1))) (a : Fin (N+1)) :
      localMass W a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(localMass_bounds _ _).1.le,(localMass_bounds _ _).2⟩
  rw [labelGap,labelGap,sub_sub_sub_comm]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · unfold fixedPower
    rw [← mean_sub]
    exact FerayNonpower.mean_bound fun _ => h _ (hl _ _)
  unfold fixedMark
  rw [← mean_sub]
  apply FerayNonpower.mean_bound
  intro v
  unfold divideMean
  rw [← mean_sub]
  apply FerayNonpower.mean_bound
  intro a
  have ha : (1 : ℝ) ≤ childrenCount d a := by
    exact_mod_cast (show 1 ≤ childrenCount d a from Nat.gcd_pos_of_pos_right _ (NeZero.pos d))
  have hp := hl (walk ht v i n) 0
  exact h _ ⟨div_nonneg hp.1 (zero_le_one.trans ha),
    (div_le_self hp.1 ha).trans hp.2⟩

end Circuits

end
end FerayNonpower.Joint
