import Conjectures.CliqueFreePackingSharpContext
import Conjectures.CliqueFreePackingSharpOneRound

/-! A prefix satisfying the run invariants supplies the inputs to the
group law, ordinary proposals and local expected values. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift Iteration
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    {G : SimpleGraph V} {D : B → Board k V} {f : Weights B k V}
    {parts : B → Finset V} {C η α d r X U μ θ : ℝ} {n T t : ℕ}

theorem design_integer (d r X η α θ : ℝ) (k : ℕ) :
    ∃ m : ℕ, (design d r X η α θ k).K = m := by
  exact ⟨Clock.cutoffIndex X + 1,by simp [design]⟩

theorem design_gap (d r X η α θ : ℝ) (k : ℕ) :
    (design d r X η α θ k).Z ≤
      ((design d r X η α θ k).R - (design d r X η α θ k).R₀)^2 := by
  dsimp [design]
  exact le_of_eq (by ring)

theorem Level.ready (s : Level C η α n d r X U μ θ k) (c : Clock X r θ T) (ht : t ≤ T)
    (run : Run G parts D f (design d r X η α θ k) U η t)
    (hm : CoverMatching G D) (tri : NoClique G 3) :
    Ready G D f (design d r X η α θ k) r U μ (r^100)⁻¹ η (survival θ t) := by
  have h := s.context c ht run
  have hl := s.survival_lower c ht
  rw [← one_div,div_le_iff₀ s.scale.pos] at hl
  exact ⟨s.mean c,s.valid,s.init_pos.le,rfl,(s.prob t).1,(s.prob t).2,s.pos,s.small,hl,
    s.group_bound,s.small_cell,s.small_load,s.size_room,trimmed_neighbors hm tri,h.live,
    h.supplied.plan,h.tiny,run.cap,run.count,s.groups _ s.load_positive.le s.load_upper,s.dist⟩

end
end CliqueFreePacking.Sharp
