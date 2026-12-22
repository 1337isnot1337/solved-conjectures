import Conjectures.CliqueFreePackingSharpHistory
import Conjectures.CliqueFreePackingSharpSafe

/-! Propagate every board invariant through a successful draw. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V] {k : ℕ}
    {parts : B → Finset V} {t : ℕ} {U η : ℝ} {s : Step B k V}

theorem Outcome.advance_run (o : Outcome s) (h : s.Valid)
    (start : Run s.G parts s.D s.f s.a U η t) (hR : 0 ≤ s.a.R) (hu : 1 ≤ U)
    (cap : ∀ i, s.M i ≤ U) (unmarked : ∀ i, s.mark i = 0 → s.M i ≤ 1)
    (idle : ∀ i, 1 ≤ idleMass s.q (s.N i) *
      Real.exp (cost η s.a.R*(s.a.θ*survival s.a.θ t))) :
    Run s.G parts s.after s.next s.a U η (t+1) := by
  have hn (i) := (h.nonnegative i).1
  refine ⟨start.part,advance_safe start.safe _ _,hn,h.support_iff,
    h.load_bound hR,fun _ hi => h.count_bound hi,?_,?_,?_,?_⟩
  · intro i hi
    have before : i ∈ support s.D i.1 := advance_subset _ _ _ _ _ hi
    rw [h.inc_eq,show survival s.a.θ (t+1) = survival s.a.θ t * (1-s.a.θ) from pow_succ _ _]
    exact (start.growth i before).next (h.raw_nonneg i) hu (idle_pos h.rare.lt_one _)
      (idle i) (s.M i) (h.marks i) (unmarked i) (cap i) (h.growth i)
  · intro b z hz
    have old := Step.before_site hz
    obtain ⟨d,g,i,c,skip⟩ := o.lines b z hz
    have nn := stats_nn s.G hn (fun _ hi => h.count_bound hi) (h.pi_nonneg old)
    rw [s.pi_eq]
    exact (start.traces b z old).next c nn
      (sum_nonneg fun j _ => h.rare.nonneg j) (h.rare.rate b z) skip
  · intro b
    push_cast
    refine (abs_sub_le _ _ _).trans ((add_le_add (o.order b) (start.order b)).trans ?_)
    exact le_of_eq (by ring)
  intro b X hx Y hy
  have a := start.boxes b X (fun _ hi => (mem_sdiff.mp (hx hi)).1)
    Y (fun _ hi => (mem_sdiff.mp (hy hi)).1)
  refine (o.rectangle b X hx Y hy).trans ((add_le_add a le_rfl).trans ?_)
  push_cast
  exact le_of_eq (by ring)

end
end CliqueFreePacking.Sharp
