import Conjectures.PCFCoupleDiff
import Conjectures.PCFPickProb

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

theorem Coupling.step (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (pos : 0 < Q) (L : Chronology σ) (he : ¬ E ω) {j : V}
    (hj : j ∈ I) (test : (T ∩ B j).Nonempty) (hx : x ∈ past f σ q (B j))
    (group : M.group x = B j) (palette : M.colors x = padded (B j) (A j)) :
    (L.conflict M N A f).rate x ω * Q ≤
      1000000*(a*Q + ((L.mistakes M N A f q (B j) x ω).card:ℝ)) := by
  obtain ⟨m,fresh,lt⟩ := mem_filter.mp hx
  have enough : (Q:ℝ)/20000 ≤ ((L.actual N A f x ω).card:ℝ) := by
    rw [Chronology.actual,liftSet_card]
    exact h.spare ω he j hj test _ lt x (mem_filter.mpr ⟨m,fresh,rfl⟩)
  have kp : (0:ℝ) < (L.actual N A f x ω).card := lt_of_lt_of_le (by positivity) enough
  have bound := pick_mismatch (L.actual N A f x ω) (L.pool M x ω)
    (card_pos.mp (Nat.cast_pos.mp kp))
  have step := ((le_div_iff₀ kp).mp bound).trans (h.delta ha L he hj test m group palette lt)
  have low := mul_le_mul_of_nonneg_left enough
    (show 0 ≤ (L.conflict M N A f).rate x ω from prob_nonneg _)
  have s : (L.conflict M N A f).rate x ω * ((L.actual N A f x ω).card:ℝ) ≤
      50*a*Q + 2*(L.mistakes M N A f q (B j) x ω).card := step
  linarith only [low,s,Nat.cast_nonneg (α:=ℝ) (L.mistakes M N A f q (B j) x ω).card]

end
end PCF
