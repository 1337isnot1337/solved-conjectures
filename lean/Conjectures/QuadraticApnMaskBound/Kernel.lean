import Conjectures.QuadraticApnMaskBound.Pfaffian
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Equation (1) of `MATRICES.md`: the kernel of a sum of two forms with disjoint radicals

For symmetric bilinear forms `B₁, B₂` on a finite-dimensional binary space with
`ker B₁ ∩ ker B₂ = 0`, the map `z ↦ B₁ z = B₂ z` on `ker (B₁ + B₂)` is injective with values in the
annihilator of `ker B₁ + ker B₂`, so

`dim ker (B₁ + B₂) + dim ker B₁ + dim ker B₂ ≤ dim V`.

For a quadratic APN map this applies to any two distinct nonzero masks.
-/

set_option linter.unusedSectionVars false

namespace QuadraticApnMaskBound

open Module

section General

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]

/-- `MATRICES.md`, equation (1), for two symmetric forms with disjoint radicals. -/
theorem finrank_ker_add_le (B₁ B₂ : LinearMap.BilinForm (ZMod 2) V)
    (h₁ : ∀ x y, B₁ x y = B₁ y x) (h₂ : ∀ x y, B₂ x y = B₂ y x)
    (hdisj : LinearMap.ker B₁ ⊓ LinearMap.ker B₂ = ⊥) :
    finrank (ZMod 2) (LinearMap.ker (B₁ + B₂)) + finrank (ZMod 2) (LinearMap.ker B₁) +
      finrank (ZMod 2) (LinearMap.ker B₂) ≤ finrank (ZMod 2) V := by
  set K := LinearMap.ker (B₁ + B₂)
  have hz : ∀ z ∈ K, ∀ y, B₁ z y = B₂ z y := by
    intro z hz y
    have := congrArg (fun φ => φ y) (LinearMap.mem_ker.1 hz)
    simp only [LinearMap.add_apply, LinearMap.zero_apply] at this
    have h2 : B₁ z y = -B₂ z y := eq_neg_of_add_eq_zero_left this
    rw [h2, ZMod.neg_eq_self_mod_two]
  let φ : K →ₗ[ZMod 2] Module.Dual (ZMod 2) V :=
    (B₁ : V →ₗ[ZMod 2] Module.Dual (ZMod 2) V) ∘ₗ K.subtype
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨z, hzK⟩ hz0
    have hz1 : B₁ z = 0 := LinearMap.mem_ker.1 hz0
    have hz2 : B₂ z = 0 := by
      ext y; rw [← hz z hzK y]; exact congrArg (fun f => f y) hz1
    have : z ∈ LinearMap.ker B₁ ⊓ LinearMap.ker B₂ := ⟨hz1, hz2⟩
    rw [hdisj] at this
    simpa using this
  have hrange : LinearMap.range φ ≤ (LinearMap.ker B₁ ⊔ LinearMap.ker B₂).dualAnnihilator := by
    rintro _ ⟨⟨z, hzK⟩, rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    intro w hw
    obtain ⟨k1, hk1, k2, hk2, rfl⟩ := Submodule.mem_sup.1 hw
    change B₁ z (k1 + k2) = 0
    rw [map_add, h₁ z k1, hz z hzK k2, h₂ z k2]
    rw [LinearMap.mem_ker.1 hk1, LinearMap.mem_ker.1 hk2]; simp
  have h1 : finrank (ZMod 2) K ≤ finrank (ZMod 2) (LinearMap.ker B₁ ⊔ LinearMap.ker B₂).dualAnnihilator := by
    calc finrank (ZMod 2) K = finrank (ZMod 2) (LinearMap.range φ) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ _ := Submodule.finrank_mono hrange
  have h2 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.ker B₁ ⊔ LinearMap.ker B₂)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker B₁) (LinearMap.ker B₂)
  rw [hdisj, finrank_bot] at h3
  omega

end General

section APN

variable {V Y : Type*} [AddCommGroup V] [Module (ZMod 2) V] [AddCommGroup Y] [Module (ZMod 2) Y]
  [Fintype V] [Fintype Y] {F : V → Y} (hq : IsQuadratic F)
include hq

lemma mem_ker_bilin_iff (b : Module.Dual (ZMod 2) Y) (x : V) :
    x ∈ LinearMap.ker (bilin hq b) ↔ x ∈ rad F b := by
  rw [LinearMap.mem_ker, mem_rad]
  constructor
  · intro h z; exact congrArg (fun f => f z) h
  · intro h; ext z; exact h z

lemma bilin_add (b c : Module.Dual (ZMod 2) Y) : bilin hq (b + c) = bilin hq b + bilin hq c := by
  ext x z; simp [bilin_apply, form]

lemma card_ker_bilin (b : Module.Dual (ZMod 2) Y) :
    (rad F b).card = 2 ^ finrank (ZMod 2) (LinearMap.ker (bilin hq b)) := by
  classical
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := ↥(LinearMap.ker (bilin hq b)))
  rw [ZMod.card] at h
  rw [← h, Fintype.card_subtype]
  congr 1; ext x; simp [mem_ker_bilin_iff hq]

/-- `MATRICES.md`, equation (1), in the APN setting: for distinct nonzero masks `b, c`,
`|K_{b+c}| · |K_b| · |K_c| ≤ |V|`, i.e. `dim K_{b+c} ≤ 2m - d_b - d_c`. -/
theorem card_rad_add_mul_le (hapn : IsAPN F) (hVY : Fintype.card V = Fintype.card Y)
    {b c : Module.Dual (ZMod 2) Y} (hb : b ≠ 0) (hc : c ≠ 0) (hne : b ≠ c) :
    (rad F (b + c)).card * (rad F b).card * (rad F c).card ≤ Fintype.card V := by
  have hdisj : LinearMap.ker (bilin hq b) ⊓ LinearMap.ker (bilin hq c) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx1, hx2⟩
    exact rad_disjoint hq hapn hVY hb hc hne ((mem_ker_bilin_iff hq b x).1 hx1)
      ((mem_ker_bilin_iff hq c x).1 hx2)
  have h := finrank_ker_add_le (bilin hq b) (bilin hq c)
    (fun x y => by simp only [bilin_apply]; exact form_comm hq b x y)
    (fun x y => by simp only [bilin_apply]; exact form_comm hq c x y) hdisj
  rw [card_ker_bilin hq, card_ker_bilin hq, card_ker_bilin hq, bilin_add hq,
    Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, ← pow_add, ← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) h

end APN

end QuadraticApnMaskBound
