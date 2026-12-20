import Conjectures.UlamLowRange
import Conjectures.UlamHighRange
import Conjectures.UlamExamplesSize

namespace Ulam
open Finset Function Filter
open scoped Classical
noncomputable section

variable {V X Y I : Type} {a n k m : ℕ}

open Examples Real

theorem two_examples :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n.choose 3 →
      ∃ H : Fin 2 → System (Fin n), Inputs H m ∧
        ∀ F, Piece H F → (F.card:ℝ) ≤ C*twoRate n (sqrt ((m:ℝ)/n)) := by
  refine ⟨200000,by norm_num,?_⟩
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 16,t.eventually (eventually_ge_atTop 1)] with n hn hl
  intro m hm size
  have claim : ∃ u : ℕ, Witness n m u ∧ (u:ℝ) ≤ 200000*twoRate n (sqrt ((m:ℝ)/n)) := by
    by_cases h : m ≤ (n/8)^3
    · obtain ⟨a,b,s,room,e,r⟩ := sizes hn h rfl
      rcases le_or_gt (2*m) ((n-1).choose 2) with l|l
      · exact low_range hn hl l rfl s room e r
      exact high_range hn hl hm h l rfl room e r
    exact ⟨m,top_range hn hl (lt_of_not_ge h) size⟩
  obtain ⟨u,⟨H,g,b⟩,le⟩ := claim
  exact ⟨H,g,fun F hf => (Nat.cast_le.mpr (b F hf)).trans le⟩
end
end Ulam
