import Conjectures.ErdosPurdyStrausAreas.Defs
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Prod

/-!
# Affine maps of the plane and the area ratio

An affine equivalence multiplies every determinant `det2` by one nonzero constant, so it
preserves `HasAreaRatio`.
-/

namespace ErdosPurdyStrausAreas

/-- The determinant of an affine equivalence of the plane. -/
def affDet (f : Pt ≃ᵃ[ℝ] Pt) : ℝ :=
  (f.linear (1, 0)).1 * (f.linear (0, 1)).2 - (f.linear (1, 0)).2 * (f.linear (0, 1)).1

lemma det2_map (f : Pt ≃ᵃ[ℝ] Pt) (a b c : Pt) :
    det2 (f a) (f b) (f c) = affDet f * det2 a b c := by
  have hv : ∀ x y : Pt, f y - f x = f.linear (y - x) := fun x y =>
    (f.toAffineMap.linear_apply_vsub y x).symm
  have hl : ∀ v : Pt, f.linear v = v.1 • f.linear (1, 0) + v.2 • f.linear (0, 1) := by
    intro v
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h1 : ∀ x y : Pt, (f y).1 - (f x).1 = (f y - f x).1 := fun _ _ => rfl
  have h2 : ∀ x y : Pt, (f y).2 - (f x).2 = (f y - f x).2 := fun _ _ => rfl
  unfold det2 affDet
  rw [h1, h2, h1, h2, hv a b, hv a c, hl (b - a), hl (c - a)]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  ring

lemma affDet_ne_zero (f : Pt ≃ᵃ[ℝ] Pt) : affDet f ≠ 0 := by
  have h := det2_map f.symm (f (0, 0)) (f (1, 0)) (f (0, 1))
  simp only [AffineEquiv.symm_apply_apply] at h
  rw [det2_map f] at h
  have e : det2 (0, 0) (1, 0) (0, 1) = 1 := by norm_num [det2]
  rw [e] at h
  intro hz
  rw [hz] at h
  simp at h

/-- The affine equivalence `(x, y) ↦ (a x + b y + u, c x + d y + v)`. -/
noncomputable def mkAff (a b c d u v : ℝ) (h : a * d - b * c ≠ 0) : Pt ≃ᵃ[ℝ] Pt :=
  let L : Pt ≃ₗ[ℝ] Pt :=
    { toFun := fun p => (a * p.1 + b * p.2, c * p.1 + d * p.2)
      map_add' := fun p q => by
        ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
      map_smul' := fun r p => by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring
      invFun := fun p => ((d * p.1 - b * p.2) / (a * d - b * c),
        (a * p.2 - c * p.1) / (a * d - b * c))
      left_inv := fun p => by
        ext <;> simp only <;> rw [div_eq_iff h] <;> ring
      right_inv := fun p => by
        ext <;> simp only <;> rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff h] <;>
          ring }
  L.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ Pt ((u, v) : Pt))

@[simp] lemma mkAff_apply (a b c d u v : ℝ) (h : a * d - b * c ≠ 0) (p : Pt) :
    mkAff a b c d u v h p = (a * p.1 + b * p.2 + u, c * p.1 + d * p.2 + v) := by
  change (u, v) + (a * p.1 + b * p.2, c * p.1 + d * p.2) = _
  ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- An invertible affine image has the same area ratio. -/
theorem HasAreaRatio.image {S : Finset Pt} {r : ℝ} (h : HasAreaRatio S r) (f : Pt ≃ᵃ[ℝ] Pt) :
    HasAreaRatio (S.image f) r := by
  obtain ⟨u, hu, ⟨a, ha, b, hb, c, hc, hm⟩, hlow, hhigh, ⟨d, hd, e, he, g, hg, hM⟩⟩ :=
    h.exists_unit
  have hD : 0 < |affDet f| := abs_pos.2 (affDet_ne_zero f)
  have hr : 0 < r := by
    have := hhigh a ha b hb c hc
    rw [hm] at this
    by_contra hn
    push Not at hn
    nlinarith
  have key : ∀ x y z : Pt, |det2 (f x) (f y) (f z)| = |affDet f| * |det2 x y z| :=
    fun x y z => by rw [det2_map, abs_mul]
  have mem : ∀ x ∈ S, f x ∈ S.image f := fun x hx => Finset.mem_image_of_mem _ hx
  refine hasAreaRatio_of_dets (u := |affDet f| * u) (mul_pos hD hu) hr
    ⟨_, mem a ha, _, mem b hb, _, mem c hc, by rw [key, hm]⟩ ?_ ?_
    ⟨_, mem d hd, _, mem e he, _, mem g hg, by rw [key, hM]; ring⟩
  · simp only [Finset.forall_mem_image]
    intro x hx y hy z hz hne
    rw [key]
    exact mul_le_mul_of_nonneg_left
      (hlow x hx y hy z hz (fun h0 => hne (by rw [det2_map, h0, mul_zero]))) hD.le
  · simp only [Finset.forall_mem_image]
    intro x hx y hy z hz
    rw [key, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hhigh x hx y hy z hz) hD.le

end ErdosPurdyStrausAreas
