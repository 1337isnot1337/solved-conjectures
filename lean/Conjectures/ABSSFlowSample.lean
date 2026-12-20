import Conjectures.ABSSFlowLift
import Conjectures.ABSSFlowFractional

/-! Each block admits a distribution on bijections supported on positive-weight assignments. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {X I : Finset V}
  {w : V → V → ℝ} {b K : ℝ}

structure Sample (X I : Finset V) (w : V → V → ℝ) (b K : ℝ)
    (p : (V → V) → ℝ) : Prop where
  nn : ∀ f, 0 ≤ p f
  one : ∑ f, p f = 1
  bij : ∀ f, 0 < p f → Set.BijOn f ↑X ↑I
  uses : ∀ f, 0 < p f → ∀ x ∈ X, 0 < w x (f x)
  cap : ∀ x ∈ X, ∀ i ∈ I, chance p (fun f => f x = i) ≤ 16*K/b

omit [Fintype V] [DecidableEq V] in
private theorem matrix (h : Block X I w b K) :
    ∃ P : V → V → ℝ, (∀ x i, 0 ≤ P x i) ∧
      (∀ x ∈ X, ∀ i ∈ I, (X.card:ℝ)*P x i ≤ 16*w x i) ∧
      (∀ x ∈ X, ∑ i ∈ I, P x i = 1) ∧ (∀ i ∈ I, ∑ x ∈ X, P x i = 1) := by
  by_cases pos : 0 < X.card
  · obtain ⟨P,_,rest⟩ := fractional h.size pos (fun x hx i hi => (h.entry x hx i hi).1)
      h.row h.col h.excess
    exact ⟨P,rest⟩
  have a : X = ∅ := card_eq_zero.mp (by omega)
  have c : I = ∅ := card_eq_zero.mp (h.size.symm.trans (by omega))
  exact ⟨fun _ _ => 0,by simp [a,c]⟩

private theorem point_le {S : Type} [Fintype S] {p : S → ℝ} {E : S → Prop}
    (nn : ∀ s, 0 ≤ p s) (x : S) (h : E x) : p x ≤ chance p E :=
  single_le_sum (fun s _ => nn s) (mem_filter.mpr ⟨mem_univ x,h⟩)

theorem sample (h : Block X I w b K) (pb : 0 < b) :
    ∃ p, Sample X I w b K p := by
  obtain ⟨P,nn,cap,row,col⟩ := matrix h
  obtain ⟨p,nn',one,bij,hit⟩ := lift h.size nn row col
  refine ⟨p,nn',one,bij,?_,?_⟩
  · intro f pf x hx
    have hi := (bij f pf).mapsTo hx
    have pos : 0 < P x (f x) := by
      rw [← hit x hx (f x) hi]
      exact pf.trans_le (point_le nn' f rfl)
    have px := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
    have pm : 0 < (X.card:ℝ)*P x (f x) := by positivity
    linarith [cap x hx _ hi]
  intro x hx i hi
  rw [hit x hx i hi,le_div_iff₀' pb]
  exact (mul_le_mul_of_nonneg_right (h.enough ⟨x,hx⟩) (nn x i)).trans
    ((cap x hx i hi).trans (mul_le_mul_of_nonneg_left (h.entry x hx i hi).2 (by norm_num)))

end
end ABSS.Flow
