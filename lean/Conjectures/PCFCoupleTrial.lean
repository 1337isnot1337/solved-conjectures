import Conjectures.PCFBlockFamily
import Conjectures.PCFRoundStage
import Conjectures.PCFSlots

/-! Deterministic bounds on a test and the blocks it meets.
The event E may include exceptions involving the entire tape.
No transition probability is conditioned on avoiding E. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

structure Coupling (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (I : Finset V) (B : V → Finset V) (f : V → Option C) (σ : V → Fin R)
    (q : ℕ) (T : Finset V) (E : Tape V C → Prop) : Prop where
  blocks : Blocks N A Q a I B
  lists : ∀ x, (A x).card = Q
  short : T.card ≤ Q
  covered : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)
  first : ((proposers f T).card:ℝ) ≤ (T.card:ℝ)/1000
  late : ((left f σ q T).card:ℝ) ≤ (T.card:ℝ)/1000
  drop : ∀ ω, ¬ E ω → ((holes (stage N A f σ ω q) (past f σ q T)).card:ℝ) ≤ (T.card:ℝ)/1000
  initial : ∀ j ∈ I, (T ∩ B j).Nonempty → ((proposers f (B j)).card:ℝ) ≤ a*Q
  rounds : ∀ j ∈ I, (T ∩ B j).Nonempty → ∀ i < q, ((slot f σ i (B j)).card:ℝ) ≤ a*Q
  losses : ∀ ω, ¬ E ω → ∀ j ∈ I, (T ∩ B j).Nonempty → ∀ i ≤ q,
    ((holes (stage N A f σ ω i) (past f σ i (B j))).card:ℝ) ≤ a*Q
  spare : ∀ ω, ¬ E ω → ∀ j ∈ I, (T ∩ B j).Nonempty → ∀ i < q,
    ∀ x ∈ slot f σ i (B j), (Q:ℝ)/20000 ≤ ((PCF.spare N A (stage N A f σ ω i) x).card:ℝ)

end
end PCF
