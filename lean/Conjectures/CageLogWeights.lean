import Conjectures.CageLogBasic

/-! Collecting the coefficients of the finite linear expression. -/
namespace MooreGap.Cage.Log
open Finset
noncomputable section

def Linear (T : (ℕ → ℝ) → ℝ) : Prop :=
  ∃ a : ℕ → ℝ, ∀ f, T f = ∑ j ∈ range 258, a j * f j

namespace Linear
variable {T S : (ℕ → ℝ) → ℝ}

theorem eval {i : ℕ} (h : i < 258) : Linear (fun f => f i) := by
  refine ⟨fun j => if i = j then 1 else 0, fun f => ?_⟩
  simp [ite_mul,h]

theorem add (t : Linear T) (s : Linear S) : Linear (fun f => T f + S f) := by
  obtain ⟨a,ha⟩ := t
  obtain ⟨c,hc⟩ := s
  exact ⟨fun j => a j + c j, fun f => by simp only [ha,hc,add_mul,sum_add_distrib]⟩

theorem sub (t : Linear T) (s : Linear S) : Linear (fun f => T f - S f) := by
  obtain ⟨a,ha⟩ := t
  obtain ⟨c,hc⟩ := s
  exact ⟨fun j => a j - c j, fun f => by simp only [ha,hc,sub_mul,sum_sub_distrib]⟩

theorem scale (r : ℝ) (t : Linear T) : Linear (fun f => r*T f) := by
  obtain ⟨a,ha⟩ := t
  exact ⟨fun j => r * a j, fun f => by simp only [ha,mul_sum,mul_assoc]⟩

theorem half (t : Linear T) : Linear (fun f => T f / 2) := by
  simp only [div_eq_inv_mul]
  exact scale _ t

theorem sum {n : ℕ} {F : ℕ → (ℕ → ℝ) → ℝ} (h : ∀ j < n, Linear (F j)) :
    Linear (fun f => ∑ j ∈ range n, F j f) := by
  induction n with
  | zero =>
    exact ⟨fun _ => 0, fun _ => by simp⟩
  | succ n ih =>
    simp only [sum_range_succ]
    exact (ih (fun j hj => h j (by omega))).add (h n (by omega))

end Linear

theorem price_linear : Linear price := by
  have hm : Linear mainTerm := by
    unfold mainTerm
    refine (Linear.scale _ ?_).add (Linear.scale _ ?_)
    · exact Linear.sum (F:=fun j f => f j) (fun _ h => Linear.eval (by omega))
    · exact (Linear.scale _ (Linear.eval (by decide))).sub
        ((Linear.eval (by decide)).sub (Linear.eval (by decide)))
  have hs : Linear series := by
    unfold series
    exact Linear.sum (F:=fun j f => b^(j+1)/((j:ℝ)+1)*(f (j+1)-f j))
      (fun _ h => Linear.scale _ ((Linear.eval (by omega)).sub (Linear.eval (by omega))))
  unfold price
  exact ((hm.half.sub (Linear.scale _ (Linear.eval (by decide)))).add hs).half

end
end MooreGap.Cage.Log
