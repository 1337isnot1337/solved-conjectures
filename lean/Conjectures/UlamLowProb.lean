import Conjectures.UlamLowPair

namespace Ulam.Low
open Finset Function PCF Moment
open scoped Classical
noncomputable section

variable {n k : ℕ} {S : Fin k → Side n}

def scale (n k : ℕ) := (n:ℝ)^(2*(k-1))

theorem scale_pos (hn : 8 ≤ n) (k : ℕ) : 0 < scale n k := by
  have : 0 < n := by omega
  unfold scale
  positivity

theorem rest_card (i : Fin k) : (univ.erase i).card = k-1 := by
  rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]

def hit (x : Tuple S) (i : Fin k) (ω : Alignment n k) (j : Fin k) (σ : Move n) :=
  rotate σ (x j).val = rotate (ω i) (x i).val

theorem wins_mix (x : Tuple S) (i : Fin k) (ω τ : Alignment n k) :
    wins x (mix (univ.erase i) ω τ) ↔ ∀ j ∈ univ.erase i, hit x i ω j (τ j) := by
  constructor
  · intro e j m
    simpa only [mix,ite_eq_left m,notMem_erase,ite_false,hit] using e j i
  intro f
  have one (j : Fin k) :
      rotate (mix (univ.erase i) ω τ j) (x j).val = rotate (ω i) (x i).val := by
    by_cases eq : j = i
    · subst j; simp [mix]
    have m : j ∈ univ.erase i := mem_erase.mpr ⟨eq,mem_univ _⟩
    rw [mix,ite_eq_left m]
    exact f _ m
  exact fun j l => (one j).trans (one l).symm

theorem win_prob (hn : 8 ≤ n) (i : Fin k) (x : Tuple S) :
    1 ≤ scale n k * prob (wins x) := by
  rw [← prob_mix (univ.erase i),prob_bind,← avg_mul]
  refine le_trans (avg_const (S:=Alignment n k) 1).symm.le (avg_mono ?_)
  intro ω
  simp only [wins_mix]
  rw [prob_all _ (hit x i ω)]
  have h (j) (_ : j ∈ univ.erase i) : 1 ≤ (n:ℝ)^2*prob (hit x i ω j) := hit_low hn _ _
  have g := prod_le_prod₀ (fun _ _ => zero_le_one) h
  rw [prod_const_one,prod_mul_distrib,prod_const,rest_card,← pow_mul] at g
  exact g

theorem win_joint (i : Fin k) (x y : Tuple S) :
    prob (fun ω => wins x ω ∧ wins y ω) = avg (fun ω =>
      ∏ j ∈ univ.erase i, prob (fun σ => hit x i ω j σ ∧ hit y i ω j σ)) := by
  rw [← prob_mix (univ.erase i),prob_bind]
  congr 1
  funext ω
  rw [← prob_all (univ.erase i) (fun j σ => hit x i ω j σ ∧ hit y i ω j σ)]
  congr 1
  funext τ
  simp only [wins_mix,forall_and]

end
end Ulam.Low
