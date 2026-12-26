import Conjectures.CillerueloQuasiSidon.RolesAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The rank step of the role-separating code (roles.md)

In roles.md the second role writes, on each coordinate, a linear function of its free bits, and
these must have full rank on every set `S_x` (minus the forbidden set). Each coordinate lies in
at most two of the sets. `exists_rows_spanning` proves that such rows exist over any field
whenever every set has at least `dim V` coordinates: process the coordinates one at a time and
avoid the (at most two) proper spans still being built, using
`exists_not_mem_two_addSubgroups`.
-/

namespace CillerueloQuasiSidon

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
/-- Choosing a vector outside the spans attached to at most two indices. -/
private lemma exists_avoid {ι : Type*} (D : Set ι) (H : ι → Submodule K V)
    (hD : ∀ x y z, x ∈ D → y ∈ D → z ∈ D → x = y ∨ x = z ∨ y = z)
    (hne : ∀ x ∈ D, H x ≠ ⊤) : ∃ v : V, ∀ x ∈ D, v ∉ H x := by
  classical
  by_cases hD0 : D = ∅
  · exact ⟨0, by simp [hD0]⟩
  obtain ⟨x₁, hx₁⟩ := Set.nonempty_iff_ne_empty.2 hD0
  have htop : ∀ x ∈ D, (H x).toAddSubgroup ≠ ⊤ := by
    intro x hx h
    apply hne x hx
    rw [eq_top_iff]
    intro v _
    have : v ∈ (H x).toAddSubgroup := by rw [h]; trivial
    exact this
  by_cases h2 : ∃ x₂ ∈ D, x₂ ≠ x₁
  · obtain ⟨x₂, hx₂, hne₂⟩ := h2
    obtain ⟨v, hv1, hv2⟩ := exists_not_mem_two_addSubgroups (htop x₁ hx₁) (htop x₂ hx₂)
    refine ⟨v, fun x hx => ?_⟩
    rcases hD x₁ x₂ x hx₁ hx₂ hx with h | h | h
    · exact absurd h.symm hne₂
    · rw [← h]; exact hv1
    · rw [← h]; exact hv2
  · push Not at h2
    obtain ⟨v, hv1, -⟩ := exists_not_mem_two_addSubgroups (htop x₁ hx₁) (htop x₁ hx₁)
    exact ⟨v, fun x hx => by rw [h2 x hx]; exact hv1⟩

/-- Rows of full rank on every set. If each coordinate `e` lies in at most two of the sets
`S x`, and every `S x` has at least `finrank K V` coordinates, there are vectors `ℓ e` such
that `ℓ '' S x` spans `V` for every `x`. -/
theorem exists_rows_spanning {ι E : Type*} [Fintype E] [DecidableEq E] (S : ι → Finset E)
    (hdeg : ∀ e x y z, e ∈ S x → e ∈ S y → e ∈ S z → x = y ∨ x = z ∨ y = z)
    (hcard : ∀ x, finrank K V ≤ (S x).card) :
    ∃ ℓ : E → V, ∀ x, Submodule.span K (ℓ '' ↑(S x)) = ⊤ := by
  classical
  -- invariant over the processed coordinates `P`
  have main : ∀ P : Finset E, ∃ ℓ : E → V, ∀ x,
      min (finrank K V) (S x ∩ P).card ≤
        finrank K (Submodule.span K (ℓ '' ↑(S x ∩ P))) := by
    intro P
    induction P using Finset.induction_on with
    | empty => exact ⟨0, fun x => by simp⟩
    | insert e P heP ih =>
      obtain ⟨ℓ, hℓ⟩ := ih
      set H : ι → Submodule K V := fun x => Submodule.span K (ℓ '' ↑(S x ∩ P)) with hH
      obtain ⟨v, hv⟩ := exists_avoid {x | e ∈ S x ∧ H x ≠ ⊤} H
        (fun x y z hx hy hz => hdeg e x y z hx.1 hy.1 hz.1) (fun x hx => hx.2)
      refine ⟨Function.update ℓ e v, fun x => ?_⟩
      have himg : (Function.update ℓ e v) '' ↑(S x ∩ P) = ℓ '' ↑(S x ∩ P) := by
        apply Set.image_congr
        intro i hi
        have : i ≠ e := by
          rintro rfl; exact heP (Finset.mem_inter.1 hi).2
        simp [this]
      by_cases hex : e ∈ S x
      · have hset : S x ∩ insert e P = insert e (S x ∩ P) := by
          ext i; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2 | h2⟩
            · left; exact h2
            · right; exact ⟨h1, h2⟩
          · rintro (h | ⟨h1, h2⟩)
            · subst h; exact ⟨hex, Or.inl rfl⟩
            · exact ⟨h1, Or.inr h2⟩
        have hcardi : (S x ∩ insert e P).card = (S x ∩ P).card + 1 := by
          rw [hset, Finset.card_insert_of_notMem]
          intro h; exact heP (Finset.mem_inter.1 h).2
        have himg2 : (Function.update ℓ e v) '' ↑(S x ∩ insert e P) =
            insert v (ℓ '' ↑(S x ∩ P)) := by
          rw [hset, Finset.coe_insert, Set.image_insert_eq, himg]
          simp
        rw [hcardi, himg2]
        have hle : H x ≤ Submodule.span K (insert v (ℓ '' ↑(S x ∩ P))) :=
          Submodule.span_mono (Set.subset_insert _ _)
        by_cases htop : H x = ⊤
        · have : Submodule.span K (insert v (ℓ '' ↑(S x ∩ P))) = ⊤ :=
            eq_top_iff.2 (htop ▸ hle)
          rw [this, finrank_top]
          exact min_le_left _ _
        · have hvn : v ∉ H x := hv x ⟨hex, htop⟩
          have hlt : H x < Submodule.span K (insert v (ℓ '' ↑(S x ∩ P))) := by
            refine lt_of_le_of_ne hle (fun h => hvn ?_)
            rw [h]
            exact Submodule.subset_span (Set.mem_insert _ _)
          have := Submodule.finrank_lt_finrank_of_lt hlt
          have h0 := hℓ x
          change min (finrank K V) (S x ∩ P).card ≤ finrank K (H x) at h0
          omega
      · have hset : S x ∩ insert e P = S x ∩ P := by
          ext i; simp only [Finset.mem_inter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2 | h2⟩
            · subst h2; exact absurd h1 hex
            · exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, Or.inr h2⟩
        rw [hset, himg]
        exact hℓ x
  obtain ⟨ℓ, hℓ⟩ := main Finset.univ
  refine ⟨ℓ, fun x => ?_⟩
  have h := hℓ x
  rw [Finset.inter_univ, min_eq_left (hcard x)] at h
  exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) h)

end CillerueloQuasiSidon
