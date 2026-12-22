import Conjectures.PCFCoupleCounts
import Conjectures.PCFCoupleLists

/-! The two residual palettes agree except for at most 50 a Q
symbols and two for each earlier mismatch in this block. -/

namespace PCF
open Finset Real
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {Q R q i : ℕ} {a : ℝ} {x y z : V} {T : Finset V} {f : V → Option C}
  {σ : V → Fin R} {ω : Tape V C} {E : Tape V C → Prop} {M : System V (C ⊕ V)}

theorem Coupling.delta (h : Coupling N A Q a I B f σ q T E)
    (ha : 0 < a) (L : Chronology σ) (he : ¬ E ω) {j : V}
    (hj : j ∈ I) (test : (T ∩ B j).Nonempty) (hx : x ∈ B j)
    (group : M.group x = B j) (palette : M.colors x = padded (B j) (A j))
    (lt : (σ x).val < q) :
    ((L.actual N A f x ω \ L.pool M x ω).card:ℝ) +
    (L.pool M x ω \ L.actual N A f x ω).card ≤
      50*a*Q + 2*(L.mistakes M N A f q (B j) x ω).card := by
  let X := L.exceptions M N A f q (B j) x ω
  let g (y : V) := (stage N A f σ ω (σ x).val y).map (Sum.inl (β:=V))
  let u := M.ideal (L.prior x) ω
  let P := liftSet V (A x)
  let D := padded (B j) (A j)
  have eq : L.actual N A f x ω = couplingResidual P g (N x) := lift_residual _ _ _
  have eq' : L.pool M x ω = couplingResidual D u (B j) := by
    rw [Chronology.pool,System.remaining,group,palette]
    rfl
  have one : ((couplingResidual P g (N x) \ couplingResidual D u (B j)).card:ℝ) ≤
      ((P \ D).card:ℝ) + (((B j \ N x).card:ℝ) + X.card) := by
    exact_mod_cast residual_loss (S:=N x) (T:=B j) (X:=X) (f:=g) (g:=u) P D
      (fun _ hy ny => L.pair lt (mem_inter.mp hy).2 ny)
  have two : ((couplingResidual D u (B j) \ couplingResidual P g (N x)).card:ℝ) ≤
      ((D \ P).card:ℝ) + (((N x \ B j).card:ℝ) + X.card) := by
    exact_mod_cast residual_loss (S:=B j) (T:=N x) (X:=X) (f:=u) (g:=g) D P
      (fun _ hy ny => (L.pair lt (mem_inter.mp hy).1 ny).symm)
  have block := h.blocks.block j hj
  rw [eq,eq']
  refine (add_le_add one two).trans ?_
  have ex : (X.card:ℝ) ≤ 3*a*Q + (L.mistakes M N A f q (B j) x ω).card :=
    h.exceptions L M he hj test lt
  have d : ((P \ D).card:ℝ) + (D \ P).card ≤ 11*a*Q := block.delta ha.le h.lists hx
  linarith only [d,ex,block.missing _ hx,block.outside _ hx,
    mul_nonneg ha.le (Nat.cast_nonneg (α:=ℝ) Q)]

end
end PCF
