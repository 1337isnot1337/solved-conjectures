import Conjectures.CompoundTraceJSVBits

/-! Second moment of the empirical average under independent, uniform
blocks. Independence is used only to cancel the centered cross term. -/

namespace CompoundTrace.RandomTape.JSV.Chain
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem mean_add (f g : I → ℝ) :
    mean (fun i => f i + g i) = mean f + mean g := by
  simp only [mean,sum_add_distrib,add_div]

theorem mean_sub (f g : I → ℝ) :
    mean (fun i => f i - g i) = mean f - mean g := by
  simp only [mean,sum_sub_distrib,sub_div]

theorem mean_scale (c : ℝ) (f : I → ℝ) :
    mean (fun i => c * f i) = c * mean f := by
  simp only [mean,← mul_sum,mul_div_assoc]

theorem mean_const [Nonempty I] (c : ℝ) : mean (fun _ : I => c) = c := by
  have pos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ pos.ne']

theorem mean_mono {f g : I → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (Nat.cast_nonneg _)

theorem mean_range [Nonempty I] {f : I → ℝ} (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ mean f ∧ mean f ≤ 1 :=
  ⟨(mean_const (I:=I) 0).symm.trans_le (mean_mono fun i => (h i).1),
    (mean_mono fun i => (h i).2).trans_eq (mean_const 1)⟩

theorem mean_sq_pair [Nonempty I] [Nonempty J] {f : I → ℝ} (hf : mean f = 0)
    (g : J → ℝ) :
    mean (fun v : I × J => (f v.1 + g v.2)^2) =
      mean (fun i => f i ^ 2) + mean (fun j => g j ^ 2) := by
  have eq (i : I) (j : J) : (f i + g j)^2 = f i^2 + (2*f i)*g j + g j^2 := by ring
  rw [mean_prod]
  simp only [eq,mean_add,mean_const,mean_scale]
  simp only [mul_comm (2*f _) (mean g),mean_scale,hf,mul_zero,add_zero]

variable [Nonempty I] {f : I → ℝ}

def centeredSum (f : I → ℝ) {n : ℕ} (v : Fin n → I) :=
  ∑ i, (f (v i) - mean f)

theorem centered_sq (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    mean (fun i => (f i - mean f)^2) ≤ 1 := by
  obtain ⟨a,b⟩ := mean_range h
  refine le_trans (mean_mono (g:=fun _ => 1) fun i => ?_) (mean_const 1).le
  have hh : |f i - mean f| ≤ 1 := abs_le.mpr ⟨by linarith [h i],by linarith [h i]⟩
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) hh 2

theorem sum_second (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) (n : ℕ) :
    mean (fun v : Fin n → I => centeredSum f v ^ 2) ≤ n := by
  induction n with
  | zero => simp [centeredSum,mean]
  | succ n ih =>
    let E := Fin.consEquiv (fun _ : Fin (n+1) => I)
    have eq := mean_reindex E
      (fun v => ((f v.1-mean f) + centeredSum f v.2)^2)
      (fun v => centeredSum f v ^ 2) (fun v => by
        unfold centeredSum
        rw [Fin.sum_univ_succ (n:=n)]
        simp only [E,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ])
    have hz : mean (fun i => f i - mean f) = 0 := by rw [mean_sub,mean_const,sub_self]
    rw [← eq,mean_sq_pair hz, Nat.cast_succ,add_comm (n:ℝ)]
    exact add_le_add (centered_sq h) ih

theorem empirical_sq (h : ∀ i, 0 ≤ f i ∧ f i ≤ 1) {N : ℕ} (hp : 0 < N) :
    mean (fun v : Fin N → I => (mean (fun i => f (v i)) - mean f)^2) ≤ 1/N := by
  have hp' : (0:ℝ) < N := by exact_mod_cast hp
  have eq (v : Fin N → I) : (mean (fun i => f (v i)) - mean f)^2 =
      (1/(N:ℝ)^2) * centeredSum f v ^ 2 := by
    rw [centeredSum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [mean,Fintype.card_fin]
    field_simp
  simp only [eq,mean_scale]
  exact (mul_le_mul_of_nonneg_left (sum_second h N) (by positivity)).trans_eq (by field_simp)

end
end CompoundTrace.RandomTape.JSV.Chain
