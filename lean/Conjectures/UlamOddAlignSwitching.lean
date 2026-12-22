import Conjectures.UlamOddAlignSwitch

namespace Ulam.Odd.Align
open Finset Function PCF
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V] [Nonempty V] {A R : System V}
    {S : Finset V} {e : Finset V} {d i q : ℕ} {B : ℝ}

def unitHit (R : System V) (S : Finset V) (d : ℕ) :=
  (codegree R S:ℝ)/(Fintype.card V:ℝ)^d

theorem switch_prob (a : Uniform d A) (r : Uniform q R) (hd : 0 < d)
    (sz : S.card+d=q) (he : e ∈ A) (i : ℕ) :
    unitHit R S d * prob (fun f => H A R S f = i ∧ e ∈ available A R S f) ≤
      prob (fun f => i+1 ≤ H A R S f ∧ e ∈ tally A R S f) := by
  conv_rhs => rw [← prob_mix e,prob_bind]
  conv_lhs => arg 2; unfold prob
  rw [← avg_mul]
  apply avg_mono
  intro f
  split
  · next m =>
    rw [mul_one]
    have h := hit_low (e:=e) r ((congrArg (S.card+·) (a _ he)).trans sz)
    rw [a _ he] at h
    exact h.trans (prob_mono (fun g hg => switch_gain a hd m.2 m.1 g hg))
  rw [mul_zero]
  exact prob_nonneg _

omit [Fintype V] [Nonempty V] in
theorem card_prob {Ω : Type} [Fintype Ω] (A : System V) (T : Ω → System V)
    (sub : ∀ f, T f ⊆ A) (P : Ω → Prop) :
    ∑ e ∈ A, prob (fun f => P f ∧ e ∈ T f) =
      avg (fun f => if P f then ((T f).card:ℝ) else 0) := by
  let g (f : Ω) (e : Finset V) := P f ∧ e ∈ T f
  rw [← avg_filter A g]
  congr 1
  funext f
  by_cases h : P f
  · have e : A.filter (g f) = T f := by
      ext b
      exact ⟨fun m => (mem_filter.mp m).2.2,fun m => mem_filter.mpr ⟨sub f m,h,m⟩⟩
    rw [e,ite_eq_left h]
  simp [g,h]

def tailMass {Ω : Type} [Fintype Ω] (Y : Ω → ℕ) (i : ℕ) :=
  avg fun ω => if i ≤ Y ω then (Y ω:ℝ) else 0

theorem switch_bound (a : Uniform d A) (r : Uniform q R) (hd : 0 < d)
    (sz : S.card+d=q) (bound : ∀ x, (degree A x:ℝ) ≤ B)
    (small : d*(i:ℝ)*B ≤ A.card/2) :
    unitHit R S d * (A.card/2:ℝ) * prob (fun f => H A R S f = i) ≤
      tailMass (H A R S) (i+1) := by
  have h := sum_le_sum (s:=A) fun e he => switch_prob a r hd sz he i
  rw [← mul_sum,card_prob A (available A R S)
    (fun _ => Duo.avoid_sub _ _) (fun f => H A R S f = i),
    card_prob A (tally A R S) (fun _ => filter_subset _ _) (fun f => i+1 ≤ H A R S f)] at h
  refine (le_trans ?_ h).trans_eq ?_
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by unfold unitHit; positivity)
    rw [prob,← avg_mul]
    exact avg_mono fun f => by
      by_cases m : H A R S f = i
      · simp only [m,ite_true,mul_one]
        exact available_half a bound small m
      simp [m]
  unfold tailMass
  congr 1
  funext f
  by_cases m : i+1 ≤ H A R S f <;> simp [m]
  rfl

theorem expected_hits (a : Uniform d A) (r : Uniform q R) (sz : S.card+d=q) :
    unitHit R S d * A.card ≤ avg (fun f => (H A R S f:ℝ)) := by
  unfold H tally
  rw [avg_filter A (fun f e => hit R S e f)]
  have one (e) (m : e ∈ A) : unitHit R S d ≤ prob (hit R S e) := by
    unfold unitHit
    rw [← a e m]
    exact hit_low r ((congrArg (S.card+·) (a _ m)).trans sz)
  simpa only [sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)] using sum_le_sum one

end
end Ulam.Odd.Align
