import StarDefs

/-! # Interval counts on ordered tuples -/

namespace Stars
open Finset

variable {r : ℕ} {A : Type*} [DecidableEq A]

/-- A tuple works in order l if no split has a heavy outcome at a later
coordinate. All denominators count tuples in the original relation. -/
def LevelWorks (R : Finset (Fin r → A)) (d : ℕ → ℕ) (C : ℕ)
    (l : List (Fin r)) (x : Fin r → A) : Prop :=
  ∀ i, 1 ≤ i → i < r → 1 < d i → ∀ y ∈ l.drop i,
    let F := fiber R (l.take i).toFinset x
    C * blockProduct d i (l.idxOf y + 1) * (F.filter fun z => z y = x y).card ≤ F.card

end Stars

/-! # Density under refinement of a coordinate prefix -/

namespace Stars
open Finset

variable {r : ℕ} {A : Type*} [DecidableEq A]

/-- Restricting a subfamily of a prefix fiber still gives a subfamily
of the corresponding fiber of the original relation. -/
theorem fiber_subset_of_prefix {R X : Finset (Fin r → A)} {x : Fin r → A}
    {P T : Finset (Fin r)} {z : Fin r → A} (sub : X ⊆ fiber R P x) :
    fiber X T z ⊆ fiber R T z := by
  intro y hy
  obtain ⟨h, e⟩ := mem_fiber.mp hy
  exact mem_fiber.mpr ⟨(mem_fiber.mp (sub h)).1, e⟩

/-- If a subset has density strictly above the given threshold in a prefix
fiber, the same strict inequality holds in some finer fiber meeting it. -/
theorem prefix_density {C t : ℕ} {R X : Finset (Fin r → A)} {x : Fin r → A}
    {P T : Finset (Fin r)} (sub : X ⊆ fiber R P x) (inc : P ⊆ T)
    (large : t * (fiber R P x).card < C * X.card) :
    ∃ z ∈ X, t * (fiber R T z).card < C * (fiber X T z).card := by
  classical
  let D := fiber R P x
  let key := fun y : Fin r → A => fun i : ↥T => y i
  have counts (Y : Finset (Fin r → A)) (hY : Y ⊆ D) :
      Y.card = ∑ a ∈ D.image key, (Y.filter fun y => key y = a).card :=
    card_eq_sum_card_fiberwise (f := key) (fun _ hy => mem_image_of_mem key (hY hy))
  have part (Y : Finset (Fin r → A)) (z : Fin r → A) :
      (Y.filter fun y => key y = key z) = fiber Y T z := by
    ext y
    rw [mem_filter, mem_fiber]
    exact and_congr_right fun _ =>
      ⟨fun e i hi => (congrFun e ⟨i, hi⟩).symm,
       fun e => funext fun i => (e i i.property).symm⟩
  by_contra bad
  apply (not_le_of_gt large)
  change C * X.card ≤ t * D.card
  rw [counts X sub, counts D (Subset.refl _), mul_sum, mul_sum]
  apply sum_le_sum
  intro a _
  by_cases h : (X.filter fun y => key y = a).Nonempty
  · obtain ⟨z, hz⟩ := h
    obtain ⟨hzX, rfl⟩ := mem_filter.mp hz
    have refineD : fiber D T z = fiber R T z := by
      ext y
      simp only [D, mem_fiber]
      refine ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, ?_⟩, e.2⟩⟩
      exact (mem_fiber.mp (sub hzX)).2.trans (Agree.mono inc e.2)
    rw [part, part, refineD]
    exact le_of_not_gt fun hlt => bad ⟨z, hzX, hlt⟩
  · simp [not_nonempty_iff_eq_empty.mp h]

end Stars
