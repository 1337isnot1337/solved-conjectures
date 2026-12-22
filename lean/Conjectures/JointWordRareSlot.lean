import Conjectures.JointWordFewSlots

/-! The expected total missing probability over a sample equals
the number of probes times the one-probe expectation. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

theorem miss_range (hx : GoodMass x) (i L : ℕ) :
    (1 - x i) ^ L ∈ Set.Icc (0 : ℝ) 1 := by
  have hn := sub_nonneg.mpr (part_bound hx.1 hx.2 i)
  exact ⟨pow_nonneg hn _,pow_le_one₀ hn (sub_le_self _ (hx.1 _))⟩

theorem miss_abs (hx : GoodMass x) (i L : ℕ) : |(1 - x i) ^ L| ≤ 1 := by
  rw [abs_of_nonneg (miss_range hx i L).1]
  exact (miss_range hx i L).2

def missTotal (L : ℕ) (x : ℕ → ℝ) (w : Fin n → ℕ) := ∑ i, (1 - x (w i)) ^ L

theorem missTotal_abs (hx : GoodMass x) (L : ℕ) (w : Fin n → ℕ) :
    |missTotal L x w| ≤ n * (1 : ℝ) := abs_total fun _ => miss_abs hx _ _

theorem miss_total (hx : GoodMass x) (L n : ℕ) :
    sampleMean x (missTotal (n := n) L x) = n * rare L x := by
  induction n with
  | zero =>
    unfold missTotal
    simp only [sampleMean,univ_eq_empty,sum_empty,
      weight_const (sample_weight hx _),Nat.cast_zero,zero_mul]
  | succ n ih =>
    rw [take_first hx (missTotal_abs hx L)]
    trans weightMean x (fun i => 1 * (1 - x i)^L + 1 * ((n : ℝ) * rare L x))
    · refine congrArg (weightMean x) (funext fun i => ?_)
      let a := (1 - x i)^L
      have h := weight_linear (sample_weight hx n) (A := fun _ => a)
        (fun _ => miss_abs hx i L) (missTotal_abs hx L) 1 1
      change (sampleMean x fun w => 1 * a + 1 * missTotal L x w) =
        1 * weightMean _ (fun _ => a) + 1 * sampleMean x (missTotal (n := n) L x) at h
      rw [weight_const (sample_weight hx n),ih] at h
      refine Eq.trans ?_ h
      refine congrArg (sampleMean (k := n) x) (funext fun w => ?_)
      simp only [missTotal,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,one_mul,a]
    rw [weight_linear hx (fun i => miss_abs hx i L)
      (B := fun _ => (n : ℝ) * rare L x) (fun _ => le_rfl) 1 1,weight_const hx]
    change 1 * rare L x + 1 * (n * rare L x) = _
    push_cast
    ring

end
end FerayNonpower.Joint
