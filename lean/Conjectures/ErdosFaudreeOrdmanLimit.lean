import Conjectures.ErdosFaudreeOrdmanMasks
import Conjectures.ErdosFaudreeOrdmanTemplate
import Conjectures.ErdosFaudreeOrdmanSupport

/-! All cover numbers at least nine are below the target for
sufficiently large orders. Only the seven small cover numbers
can affect the upper limit. -/

namespace ErdosFaudreeOrdmanCliqueRatio
open Finset Filter ErdosFaudreeOrdmanRectangle
open ErdosFaudreeOrdmanRectangle.Lift ErdosFaudreeOrdmanRectangle.Profiles
open scoped Classical
noncomputable section

theorem large_cover {q : ℕ} (hq : 9 ≤ q) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), cc G = q → rate G < 1/56 := by
  let z := (1/56 : ℝ)*q
  have plans : ∀ x ∈ laws (Finset (Fin q)), Template (meet (masks q)) z x := by
    rintro x ⟨hx,sx⟩
    obtain ⟨A,fa,p,b,good,cost,exact'⟩ := nonnegative_nine (masks q)
      (by simpa using hq) hx sx
    rw [Fintype.card_fin] at cost
    exact template hx sx (fun a => (good a).1.le) exact' (by unfold z; linarith)
  filter_upwards [cost_of_plans plans,eventually_gt_atTop 0] with n h hn
  intro G eq
  exact rate_bound G hn (show 0 < q by omega) eq (h G eq)

theorem upper_nine {q : ℕ} (hq : 9 ≤ q) : FixedUpper q := by
  intro ε he
  filter_upwards [large_cover hq] with n h
  intro G _ size
  exact (h G size).le.trans (le_add_of_nonneg_right he.le)

theorem seven_remaining : Tendsto R atTop (nhds (1/56)) ↔ ∀ q ∈ Icc 2 8, FixedUpper q := by
  rw [ratio_iff]
  constructor
  · intro all q h
    exact all q (mem_Icc.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans (by decide)⟩)
  intro small q h
  rcases le_or_gt q 8 with low|high
  · exact small q (mem_Icc.mpr ⟨(mem_Icc.mp h).1,low⟩)
  exact upper_nine high

end
end ErdosFaudreeOrdmanCliqueRatio
