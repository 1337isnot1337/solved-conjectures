import Conjectures.RohrbachMeasureBox
import Conjectures.RohrbachBracketRound

namespace Rohrbach
open Finset
noncomputable section

open MeasureTheory Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

theorem attained (hn : 0 < n) {S : Set ℝ} (hc : IsClosed S) (hz : 0 ∈ S) :
    ∃ c, IsGreatest {b : ℝ | ∃ u, Fits n u b ∧ ∀ i < n, u i ∈ S} c := by
  have he : (feasible n S).Nonempty :=
    ⟨_,in_box (zero_fits n) le_rfl hn (fun _ _ => hz)⟩
  obtain ⟨p,hp,hm⟩ := (compact_feasible n hc).exists_isMaxOn he value_cont.continuousOn
  refine ⟨value p,⟨_,feasible_iff.mp hp⟩,?_⟩
  rintro c ⟨w,h,hw⟩
  rcases le_total 0 c with hl|hl
  · exact hm (in_box h hl hn hw)
  exact hl.trans p.1.property.1

theorem peak_max (hn : 0 < n) : IsGreatest (levels n) (peak n) := by
  obtain ⟨c,hc⟩ := attained hn isClosed_univ (Set.mem_univ 0)
  obtain ⟨w,h,_⟩ := hc.1
  have ht : IsGreatest (levels n) c := by
    refine ⟨⟨w,h⟩,?_⟩
    rintro b ⟨u,hu⟩
    exact hc.2 ⟨u,hu,fun i _ => Set.mem_univ _⟩
  rwa [peak,ht.csSup_eq]

theorem discrete_max (hn : 0 < n) (D : ℕ) :
    IsGreatest (lattice n D) (discrete n D) := by
  have hz : (0:ℝ) ∈ onMesh D := mem_image.mpr ⟨0,by simp,by simp⟩
  obtain ⟨c,hc⟩ := attained hn (onMesh D).finite_toSet.isClosed hz
  change IsGreatest (lattice n D) c at hc
  rwa [discrete,hc.csSup_eq]

end
end Rohrbach
