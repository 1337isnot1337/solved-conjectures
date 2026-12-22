import Conjectures.Erdos176Family

/-! Summing incident costs gives a single assignment on the full tuple alphabet. -/
namespace E176.Family
open Finset Real
open scoped Classical
noncomputable section

variable (F : Family) {η : ℝ} {J : ℕ}

private theorem geometric (n : ℕ) :
    (∑ i ∈ range n, 2 * exp (-(J:ℝ) - i)) ≤ 4 * exp (-(J:ℝ)) := by
  have step (i : ℕ) :
      2 * exp (-(J:ℝ) - i) + 4 * exp (-(J:ℝ) - ↑(i+1)) ≤ 4 * exp (-(J:ℝ)-i) := by
    have h : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    have he := mul_le_mul_of_nonneg_left h (exp_pos (-(J:ℝ) - ↑(i+1))).le
    rw [← exp_add, Nat.cast_add_one, show -(J:ℝ)-((i:ℝ)+1)+1 = -J-i by ring] at he
    rw [Nat.cast_add_one]
    linarith
  have total : (∑ i ∈ range n, 2 * exp (-(J:ℝ)-i)) + 4*exp (-(J:ℝ)-n) ≤
      4*exp (-(J:ℝ)) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith [step n]
  exact (le_add_of_nonneg_right (by positivity)).trans total

theorem assign (he : 0 < η)
    (small : 4 * exp (-(J:ℝ)) ≤ 1 - 1/exp (η^2/8))
    (large : ∀ i : ℕ, ↑J+(i:ℝ) ≤ η^2/16 * F.B i)
    (cheap : ∀ i, (F.complexity i:ℝ) ≤ exp (η^2/16 * F.B i)) :
    ∃ X : ℤ → ℝ, (∀ n, X n = 1 ∨ X n = -1) ∧
    ∀ i a d, F.Step i d → F.flat i a d →
      |∑ j : Fin (F.B i), X (pt a d j.val)| < η * F.B i := by
  let L := fun e : F.Event => F.B e.1
  have hl (e : F.Event) : 0 < L e := lt_of_lt_of_le (by decide) (F.g e.1).hb
  have through (x : F.Tuple) (K : Finset F.Event) (hx : ∀ e ∈ K, ∃ j, e.2.val j = x) :
      ∑ e ∈ K, Local.fee η (L e) ≤ 1 - 1/exp (η^2/8) := by
    let N := K.sup Sigma.fst + 1
    have hN : ∀ e ∈ K, e.1 ∈ range N :=
      fun e h => mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=Sigma.fst) h))
    rw [← sum_fiberwise_of_maps_to' (g:=Sigma.fst) hN (fun i => Local.fee η (F.B i))]
    refine le_trans ?_ ((geometric N).trans small)
    refine sum_le_sum fun i _ => ?_
    let M := K.filter fun e => e.1 = i
    have hb := F.incidence (i:=i) (x:=x) M (fun _ h => (mem_filter.mp h).2)
      (fun e h => hx e (mem_filter.mp h).1)
    rw [sum_const,nsmul_eq_mul,Local.fee]
    calc
      _ ≤ exp (η^2/16*F.B i) * (2*exp (-(η^2/8)*F.B i)) :=
        mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hb) (cheap i)) (by positivity)
      _ = 2 * exp (-(η^2/16*F.B i)) := by rw [mul_left_comm,← exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith [large i])) (by positivity)
  obtain ⟨σ,hσ⟩ := Local.all_words L (fun e => e.2.val) hl F.sparse he through
  refine ⟨fun n => E176.sign (σ (F.letter n)),fun n => ?_,fun i a d h₁ h₂ => ?_⟩
  · have H (b : Bool) : E176.sign b = 1 ∨ E176.sign b = -1 := by cases b <;> simp [E176.sign]
    exact H _
  exact hσ ⟨i,F.word i a d,a,d,h₁,h₂,rfl⟩

end
end E176.Family
