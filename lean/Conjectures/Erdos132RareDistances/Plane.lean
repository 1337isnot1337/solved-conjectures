import Conjectures.Erdos132RareDistances.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Similarities and the Euclidean plane
-/

namespace Erdos132RareDistances

open Finset

noncomputable section
open Classical

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

section
variable {α β : Type*} [MetricSpace α] [MetricSpace β]

/-- A map which multiplies all distances by `c > 0`. -/
structure Scales (c : ℝ) (φ : α → β) : Prop where
  pos : 0 < c
  dist_eq : ∀ x y, dist (φ x) (φ y) = c * dist x y

variable {c : ℝ} {φ : α → β}

theorem Scales.injective (h : Scales c φ) : Function.Injective φ := fun x y hxy => by
  have := h.dist_eq x y
  rw [hxy, dist_self] at this
  exact dist_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left h.pos.ne')

theorem Scales.eq_iff (h : Scales c φ) (x y : α) (d : ℝ) : dist (φ x) (φ y) = c * d ↔ dist x y = d := by
  rw [h.dist_eq]; exact mul_right_inj' h.pos.ne'

theorem Scales.distances (h : Scales c φ) (P : Finset α) :
    distances (P.image φ) = (distances P).image (c * ·) := by
  ext d
  simp only [mem_distances, mem_image]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne, hd⟩
    exact ⟨_, ⟨x, hx, y, hy, fun h => hne (by rw [h]), rfl⟩, by rw [← hd, h.dist_eq]⟩
  · rintro ⟨_, ⟨x, hx, y, hy, hne, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h.injective.ne hne, h.dist_eq _ _⟩

theorem Scales.nbr (h : Scales c φ) (P : Finset α) (d : ℝ) (x : α) :
    nbr (P.image φ) (c * d) (φ x) = (nbr P d x).image φ := by
  ext y
  simp only [Erdos132RareDistances.nbr, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hd⟩; exact ⟨z, ⟨hz, (h.eq_iff _ _ _).1 hd⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hd⟩, rfl⟩; exact ⟨⟨z, hz, rfl⟩, (h.eq_iff _ _ _).2 hd⟩

theorem Scales.pairCount (h : Scales c φ) (P : Finset α) {d : ℝ} (hd : 0 < d) :
    pairCount (P.image φ) (c * d) = pairCount P d := by
  have h1 := two_mul_pairCount (P.image φ) (mul_pos h.pos hd)
  have h2 := two_mul_pairCount P hd
  have h3 : (opairs (P.image φ) (c * d)).card = (opairs P d).card := by
    rw [card_opairs, card_opairs, sum_image fun x _ y _ h' => h.injective h']
    exact sum_congr rfl fun x _ => by rw [h.nbr, card_image_of_injective _ h.injective]
  omega

theorem Scales.mem_rare (h : Scales c φ) (P : Finset α) (d : ℝ) :
    c * d ∈ rare (P.image φ) ↔ d ∈ rare P := by
  have h1 : c * d ∈ Erdos132RareDistances.distances (P.image φ) ↔ d ∈ Erdos132RareDistances.distances P := by
    rw [h.distances, mem_image]
    exact ⟨fun ⟨e, he, hed⟩ => by rwa [← mul_left_cancel₀ h.pos.ne' hed], fun hd => ⟨d, hd, rfl⟩⟩
  simp only [rare, mem_filter, h1, card_image_of_injective P h.injective]
  exact and_congr_right fun hd => by rw [h.pairCount P (distances_pos hd)]

theorem Scales.card_rare (h : Scales c φ) (P : Finset α) : (rare (P.image φ)).card = (rare P).card := by
  have : rare (P.image φ) = (rare P).image (c * ·) := by
    ext d
    rw [mem_image]
    constructor
    · intro hd
      have h1 := (mem_filter.1 hd).1
      rw [h.distances, mem_image] at h1
      obtain ⟨e, -, rfl⟩ := h1
      exact ⟨e, (h.mem_rare P e).1 hd, rfl⟩
    · rintro ⟨e, he, rfl⟩; exact (h.mem_rare P e).2 he
  rw [this, card_image_of_injective _ (mul_right_injective₀ h.pos.ne')]

end

/-- An isometry from the Euclidean plane onto `ℂ`. -/
def toC : Plane ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- The Euclidean plane identified with `ℂ` and scaled by `c`. -/
theorem scales_toC {c : ℝ} (hc : 0 < c) : Scales c fun x : Plane => (c : ℂ) * toC x :=
  ⟨hc, fun x y => by
    rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, ← dist_eq_norm,
      toC.dist_map]⟩

end

end Erdos132RareDistances
