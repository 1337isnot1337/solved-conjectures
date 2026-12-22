import Conjectures.PCFCoupleBlock

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

def Chronology.unusual (L : Chronology σ) (M : System V (C ⊕ V)) (N : V → Finset V)
    (A : V → Finset C) (f : V → Option C) (q : ℕ) (U : Finset V) (a : ℝ) (Q : ℕ)
    (ω : Tape V C) :=
  ∃ x ∈ U, (L.conflict M N A f).excess (past f σ q (M.group x)) (a*Q) ω

theorem Coupling.unusual (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (small : a ≤ 1/100) (L : Chronology σ)
    (sys : ∀ j ∈ I, ∀ y ∈ B j, M.group y = B j ∧ M.colors y = padded (B j) (A j)) :
    prob (L.unusual M N A f q (T ∩ I.biUnion B) a Q) ≤
    (T.card:ℝ)*(2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
  let U := T ∩ I.biUnion B
  let dev (x : V) := (L.conflict M N A f).excess (past f σ q (M.group x)) (a*Q)
  have one (x : V) (hx : x ∈ U) : prob (dev x) ≤ (2*(Q:ℝ)+1)*exp (-(a^2)*Q/10) := by
    obtain ⟨j,hj,m⟩ := mem_biUnion.mp (mem_inter.mp hx).2
    unfold dev
    rw [(sys j hj x m).1]
    exact (L.conflict M N A f).excess_prob L.inj ha small
      ((h.blocks.block _ hj).short small f σ q)
  refine (prob_exists U dev).trans ((sum_le_sum (s:=U) one).trans ?_)
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  have le : (U.card:ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card inter_subset_left)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le (by positivity)) (exp_pos _).le

end
end PCF
