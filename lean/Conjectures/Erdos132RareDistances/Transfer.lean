import Conjectures.Erdos132RareDistances.Plane
import Conjectures.Erdos132RareDistances.Separation

/-!
# Transfer of the normalized statements along similarities
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

section
variable {α β : Type*} [MetricSpace α] [MetricSpace β] {c : ℝ} {φ : α → β}

/-- A similarity with factor `c` turns second-largest distance `s`, with `c * s = 1`, into one. -/
theorem twoTop_image (h : Scales c φ) {P : Finset α} {s D : ℝ} (hs : c * s = 1) (hlt : s < D)
    (hsm : s ∈ distances P) (hDm : D ∈ distances P) (hle : ∀ d ∈ distances P, d = D ∨ d ≤ s) :
    TwoTop (P.image φ) (c * D) := by
  have hm : ∀ d ∈ distances P, c * d ∈ distances (P.image φ) := fun d hd => by
    rw [h.distances]; exact mem_image_of_mem _ hd
  refine ⟨by rw [← hs]; exact mul_lt_mul_of_pos_left hlt h.pos, hm D hDm, by rw [← hs]; exact hm s hsm, ?_⟩
  intro d hd
  rw [h.distances] at hd
  obtain ⟨e, he, rfl⟩ := mem_image.1 hd
  refine (hle e he).imp (fun h1 => by rw [h1]) fun h1 => ?_
  rw [← hs]; exact mul_le_mul_of_nonneg_left h1 h.pos.le

end

section
variable {α β : Type*} [MetricSpace α] [MetricSpace β] {φ : α → β}

theorem image_nbr (h : Scales 1 φ) (P : Finset α) (d : ℝ) (x : α) :
    nbr (P.image φ) d (φ x) = (nbr P d x).image φ := by
  have := h.nbr P d x; rwa [one_mul] at this

theorem image_distances (h : Scales 1 φ) (P : Finset α) : distances (P.image φ) = distances P := by
  rw [h.distances]; simp

theorem image_pairCount (h : Scales 1 φ) (P : Finset α) {d : ℝ} (hd : 0 < d) :
    pairCount (P.image φ) d = pairCount P d := by
  have := h.pairCount P hd; rwa [one_mul] at this

theorem image_rare (h : Scales 1 φ) (P : Finset α) : rare (P.image φ) = rare P := by
  ext d; have := h.mem_rare P d; rwa [one_mul] at this

theorem image_twoTop (h : Scales 1 φ) {P : Finset α} {Δ : ℝ} (hP : TwoTop P Δ) : TwoTop (P.image φ) Δ :=
  ⟨hP.one_lt, by rw [image_distances h]; exact hP.top_mem, by rw [image_distances h]; exact hP.one_mem,
    by rw [image_distances h]; exact hP.le_or⟩

theorem image_ends (h : Scales 1 φ) (P : Finset α) (Δ : ℝ) : ends (P.image φ) Δ = (ends P Δ).image φ := by
  rw [ends, ends, filter_image]
  congr 1; exact filter_congr fun x _ => by rw [image_nbr h, image_nonempty]

theorem image_active (h : Scales 1 φ) (P : Finset α) (Δ : ℝ) : active (P.image φ) Δ = (active P Δ).image φ := by
  rw [active, active, filter_image]
  congr 1; exact filter_congr fun x _ => by rw [image_nbr h, image_nbr h, image_nonempty, image_nonempty]

theorem image_leaves (h : Scales 1 φ) (P : Finset α) (Δ : ℝ) : leaves (P.image φ) Δ = (leaves P Δ).image φ := by
  rw [leaves, image_active h, image_ends h, ← image_sdiff _ _ h.injective, filter_image, leaves]
  congr 1
  refine filter_congr fun x _ => ?_
  rw [image_nbr h]
  constructor
  · rintro ⟨_, hw', he⟩
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hw'
    exact ⟨w, hw, image_injective h.injective (by rw [he, image_singleton])⟩
  · rintro ⟨w, hw, he⟩; exact ⟨φ w, mem_image_of_mem _ hw, by rw [he, image_singleton]⟩

theorem image_leafWeight (h : Scales 1 φ) (P : Finset α) (Δ : ℝ) :
    leafWeight (P.image φ) Δ = leafWeight P Δ := by
  rw [leafWeight, image_leaves h, sum_image fun x _ y _ h' => h.injective h']
  refine sum_congr rfl fun y _ => ?_
  rw [image_nbr h, sum_image fun x _ y _ h' => h.injective h']
  exact sum_congr rfl fun w _ => by rw [image_nbr h, card_image_of_injective _ h.injective]

theorem image_classCount (h : Scales 1 φ) (P : Finset α) (Δ : ℝ) :
    classCount (P.image φ) Δ = classCount P Δ := by
  have : ((ends P Δ).image φ).image (nbr (P.image φ) Δ) =
      ((ends P Δ).image (nbr P Δ)).image (fun s => s.image φ) := by
    rw [image_image, image_image]
    exact image_congr fun x _ => image_nbr h P Δ x
  rw [classCount, image_ends h, this, card_image_of_injective _ (image_injective h.injective), classCount]

end

/-- The isometry from the Euclidean plane to `ℂ`, as a similarity. -/
theorem scales_one : Scales 1 (toC : Plane → ℂ) :=
  ⟨one_pos, fun x y => by rw [one_mul, toC.dist_map]⟩

end

end Erdos132RareDistances
