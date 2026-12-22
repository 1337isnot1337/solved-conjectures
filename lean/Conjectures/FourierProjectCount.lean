import Conjectures.FourierProjectAverage
import Conjectures.FourierProjectRestriction
import Conjectures.FourierProjectLaw

namespace FourierDim.Project
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]
variable (D : Submodule (ZMod 2) G) [Fintype (G ⧸ D)] [DecidableEq (G ⧸ D)]

theorem class_survives [Fintype (Input G)] (f : G → ℝ) (y : G ⧸ D)
    (hy : y ∈ (Pairs.support f).image D.mkQ) :
    Fintype.card (Input G) ≤ ((Pairs.support f).filter fun a => D.mkQ a = y).card *
      (univ.filter fun x => y ∈ Pairs.support (restrict D f x)).card := by
  let T := (Pairs.support f).filter fun a => D.mkQ a = y
  have live : ∃ a ∈ T, f a ≠ 0 := by
    obtain ⟨a,ha,eq⟩ := mem_image.mp hy
    exact ⟨a,mem_filter.mpr ⟨ha,eq⟩,(mem_filter.mp ha).2⟩
  have eq (x : Input G) : y ∈ Pairs.support (restrict D f x) ↔ ∑ a ∈ T, twist f x a ≠ 0 := by
    rw [show Pairs.support (restrict D f x) =
        univ.filter (fun z => restrict D f x z ≠ 0) from rfl,
      mem_filter,restrict,Pairs.push_support_sum,twist_support]
    exact and_iff_right (mem_univ _)
  simp_rw [eq]
  exact nonzero_count f T live

theorem exists_answer (f : G → ℝ) :
    ∃ x : Input G, ((Pairs.support f).image D.mkQ).card ^ 2 ≤
      (Pairs.support f).card * (Pairs.support (restrict D f x)).card := by
  let _ := inputs G
  let S := Pairs.support f
  let T := S.image D.mkQ
  let k := fun y => (S.filter fun a => D.mkQ a = y).card
  have maps : ∀ a ∈ S, D.mkQ a ∈ T := fun _ ha => mem_image_of_mem _ ha
  have total : ∑ y ∈ T, k y = S.card := by
    simpa [k] using sum_fiberwise_of_maps_to maps (fun _ : G => (1:ℕ))
  obtain ⟨x,hx⟩ := average_classes T k (fun x => Pairs.support (restrict D f x))
    (class_survives D f)
  rw [total] at hx
  exact ⟨x,hx⟩

end
end FourierDim.Project
