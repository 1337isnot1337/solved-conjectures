import Conjectures.PCFCoupleTail

/-! Apply the same adaptive deviation estimate to the test
itself, across all the blocks. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

theorem Coupling.mismatch (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (pos : 0 < Q)
    (tiny : 1000000*(a+2*a*exp 2000000) ≤ 1/1000)
    (L : Chronology σ)
    (sys : ∀ j ∈ I, ∀ y ∈ B j, M.group y = B j ∧ M.colors y = padded (B j) (A j)) :
    prob (fun ω => E ω ∨ (T.card:ℝ)/100 <
      (((L.conflict M N A f).hits (past f σ q (T ∩ I.biUnion B)) ω).card:ℝ)) ≤
      prob E + (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) +
        exp (-(T.card:ℝ)/10000000) := by
  let U := T ∩ I.biUnion B
  let S := past f σ q U
  let P := L.conflict M N A f
  let bad := L.unusual M N A f q U a Q
  let excess := fun ω => (∑ x ∈ S, P.rate x ω) + (T.card:ℝ)/200 < ((P.hits S ω).card:ℝ)
  have sz : (S.card:ℝ) ≤ T.card :=
    Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans inter_subset_left))
  have tail : prob excess ≤ exp (-(T.card:ℝ)/10000000) := by
    refine (P.tail L.inj S (t:=1/400) (by norm_num) (by norm_num) _).trans
      (exp_le_exp.mpr ?_)
    linarith only [sz,Nat.cast_nonneg (α:=ℝ) T.card]
  have b := h.unusual ha small L sys
  refine le_trans (prob_mono ?_) ((prob_or (fun ω => E ω ∨ bad ω) excess).trans
    (add_le_add ((prob_or E bad).trans (add_le_add_right b _)) tail))
  intro ω many
  by_cases fail : E ω ∨ bad ω
  · exact Or.inl fail
  obtain ⟨he,no⟩ := not_or.mp fail
  replace many := many.resolve_left he
  have lim (x : V) (hx : x ∈ S) : P.rate x ω ≤ 1/1000 :=
    h.rate ha small pos tiny L sys he hx (fun m => no ⟨x,(mem_filter.mp hx).1,m⟩)
  have bound := sum_le_sum (s:=S) lim
  rw [sum_const,nsmul_eq_mul] at bound
  change (T.card:ℝ)/100 < ((P.hits S ω).card:ℝ) at many
  apply Or.inr
  unfold excess
  linarith only [bound,many,sz,Nat.cast_nonneg (α:=ℝ) T.card]

end
end PCF
