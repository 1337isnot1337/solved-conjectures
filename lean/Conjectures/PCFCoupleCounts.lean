import Conjectures.PCFCouplePairs

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

theorem Coupling.exceptions (h : Coupling N A Q a I B f σ q T E)
    (L : Chronology σ) (M : System V (C ⊕ V)) (he : ¬ E ω) {j : V}
    (hj : j ∈ I) (test : (T ∩ B j).Nonempty) (lt : (σ x).val < q) :
    ((L.exceptions M N A f q (B j) x ω).card:ℝ) ≤
      3*a*Q + (L.mistakes M N A f q (B j) x ω).card := by
  have union (X Y : Finset V) : ((X ∪ Y).card:ℝ) ≤ (X.card:ℝ) + Y.card :=
    by exact_mod_cast card_union_le X Y
  unfold Chronology.exceptions
  refine (union _ _).trans (add_le_add_left ?_ _)
  refine (union _ _).trans ?_
  have e := add_le_add
    ((union (proposers f (B j)) (slot f σ (σ x).val (B j))).trans
      (add_le_add (h.initial j hj test) (h.rounds j hj test _ lt)))
    (h.losses ω he j hj test _ lt.le)
  exact e.trans_eq (by ring)

end
end PCF
