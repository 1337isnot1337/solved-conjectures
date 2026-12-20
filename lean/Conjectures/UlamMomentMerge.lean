import Conjectures.UlamMomentAxes
import Conjectures.UlamMomentPermutation

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {n r : ℕ} {s t : Sample n r} {p : Pattern r}

def axisL (p : Pattern r) (s t : Sample n r) :=
  merge (fun j => (p j).1) (left s) (left t)

def axisR (p : Pattern r) (s t : Sample n r) :=
  merge (fun j => (p j).2) (right s) (right t)

theorem axisL_move (σ : Move n) :
    agrees (axisL p s t) (axisL p (pushed σ s) (pushed σ t)) σ.1 := by
  funext i
  cases i <;> rfl

theorem axisR_move (σ : Move n) :
    agrees (axisR p s t) (axisR p (pushed σ s) (pushed σ t)) σ.2 := by
  funext i
  cases i <;> rfl

def span (a : Fin r → Option (Fin r)) := Fintype.card (Fin r ⊕ ↥(fresh a))

theorem span_add (p : Pattern r) :
    4*r = points p + (span (fun j => (p j).1) + span (fun j => (p j).2)) := by
  rw [points_eq]
  simp only [span,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  have h := slots_add (fun j => (p j).1)
  have t := slots_add (fun j => (p j).2)
  omega

theorem span_small (a : Fin r → Option (Fin r)) (few : 8*r^2 ≤ n) :
    2*(span a)^2 ≤ n := by
  have cap : span a ≤ 2*r := by
    simp only [span,Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    have h := slots_add a
    omega
  calc
    _ ≤ 2*(2*r)^2 := by gcongr
    _ = 8*r^2 := by ring
    _ ≤ _ := few

theorem coincident_high (pn : 0 < n) (few : 8*r^2 ≤ n)
    (hs : Ordered s) (ht : Ordered t) (e : Exact p s t) (σ : Move n) :
    (n:ℝ)^(4*r)*prob (fun τ => pushed τ s = pushed σ s ∧ pushed τ t = pushed σ t)
      ≤ 4*(n:ℝ)^points p := by
  have l : Injective (axisL p s t) := e.1.merge_inj hs.1 ht.1
  have h : Injective (axisR p s t) := e.2.merge_inj hs.2 ht.2
  have a := agrees_high pn (span_small (fun j => (p j).1) few) l
    (agrees_target l (axisL_move σ))
  have b := agrees_high pn (span_small (fun j => (p j).2) few) h
    (agrees_target h (axisR_move σ))
  let E := agrees (axisL p s t) (axisL p (pushed σ s) (pushed σ t))
  let F := agrees (axisR p s t) (axisR p (pushed σ s) (pushed σ t))
  have bound (τ : Move n) (g : pushed τ s = pushed σ s ∧ pushed τ t = pushed σ t) :
      E τ.1 ∧ F τ.2 := by
    unfold E F
    rw [← g.1,← g.2]
    exact ⟨axisL_move τ,axisR_move τ⟩
  refine (mul_le_mul_of_nonneg_left (prob_mono bound) (by positivity : 0 ≤ (n:ℝ)^(4*r))).trans ?_
  rw [move_prob,span_add p,pow_add,pow_add,mul_assoc,mul_comm 4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_mul_mul_comm]
  exact (mul_le_mul a b (mul_nonneg (by positivity) (prob_nonneg _)) (by norm_num)).trans
    (by norm_num)

end
end Ulam.Moment
