import Conjectures.FerayWordSupportOrbit

/-! A support too large for the binomial argument still forces
independent choices of sign under disjoint transpositions. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {x y : Fin n}

theorem swap_mem_markStab (hx : x ∉ A) (hy : y ∉ A) : swap x y ∈ markStab A := by
  rw [mem_markStab]
  exact fun _ hz => swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz))

private theorem fixed_from_swaps (V : FDRep ℂ (S n)) (v : V)
    (hf : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → V.ρ (swap x y) v = v) :
    ∀ g ∈ markStab A, V.ρ g v = v := by
  suffices ∀ k, ∀ g ∈ markStab A, g.support.card = k → V.ρ g v = v from
    fun g hg => this _ g hg rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hg hk
    by_cases he : ∀ a, g a = a
    · have h : g = 1 := Equiv.ext he
      rw [h, map_one]; rfl
    push Not at he
    obtain ⟨x,hx⟩ := he
    have h₁ : x ∉ A := fun h => hx ((mem_markStab _ _).mp hg x h)
    have h₂ : g x ∉ A := fun h => hx (g.injective ((mem_markStab _ _).mp hg (g x) h))
    have hlt := card_support_swap_mul hx
    rw [hk] at hlt
    have h := ih _ hlt _ ((markStab A).mul_mem (swap_mem_markStab h₁ h₂) hg) rfl
    rw [map_mul, Module.End.mul_apply] at h
    have hh := congrArg (V.ρ (swap x (g x))) h
    rw [← Module.End.mul_apply, ← map_mul, show swap x (g x) * swap x (g x) = 1 from
      by simpa only [swap_inv] using inv_mul_cancel (swap x (g x)), map_one, Module.End.one_apply, hf x h₁ _ h₂ hx.symm] at hh
    exact hh

theorem support_moves_by_swap (i : IrredChar (S n)) (ha : A.card < supportSize i)
    (b : Bool) (v : i.rep) (hv : v ≠ 0) :
    ∃ x ∉ A, ∃ y ∉ A, x ≠ y ∧ twistAction b i.rep (swap x y) v ≠ v := by
  by_contra! hh
  exact (not_le.mpr ha) (supportSize_min i b A
    ⟨v,hv,fixed_from_swaps (twistRep b i.rep) v hh⟩)

theorem outside_swap_conjugate {u w : Fin n} (hx : x ∉ A) (hy : y ∉ A) (hu : u ∉ A)
    (hw : w ∉ A) (hxy : x ≠ y) (huw : u ≠ w) :
    ∃ t ∈ markStab A, t * swap x y = swap u w * t := by
  let s := swap x u
  have hs : s ∈ markStab A := swap_mem_markStab hx hu
  have hsy : s y ∉ A := by
    intro h
    exact hy (by rwa [show y = s y from (s.injective ((mem_markStab _ _).mp hs _ h)).symm])
  let t := swap (s y) w * s
  have htx : t x = u := by
    have h : s x = u := swap_apply_left _ _
    have he : u ≠ s y := h ▸ s.injective.ne hxy
    unfold t
    rw [Perm.mul_apply, h, swap_apply_of_ne_of_ne he huw]
  have hty : t y = w := swap_apply_left _ _
  refine ⟨t, (markStab A).mul_mem (swap_mem_markStab hsy hw) hs, ?_⟩
  rw [← htx, ← hty]
  apply Equiv.ext
  intro z
  simp [Perm.mul_apply, swap_apply_def, apply_ite t]


end
end FerayConjugatePowerWord.Mixture
