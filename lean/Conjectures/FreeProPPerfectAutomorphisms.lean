import Conjectures.FreeProPPerfectAutomorphisms.Existence
import Conjectures.FreeProPPerfectAutomorphisms.Abelianization
import Conjectures.FreeProPPerfectAutomorphisms.Frattini
import Conjectures.FreeProPPerfectAutomorphisms.Quotient

/-!
# Determinants on commensurators of free pro-p groups

This file collects the results of `results/free-pro-p-perfect-automorphisms/PROOF.md`.  Let `p` be a
prime and `F` a free pro-`p` group of finite rank `d ≥ 2` (`IsFreeProP p x` for a basis
`x : Fin d → F`; such groups exist, see `exists_free`).

* `theoremA` (file `Frattini`): the determinant of the action on the abelianization of the Frattini
  subgroup is a continuous homomorphism from `SAut(F)` to the `p`-adic units with infinite image, and
  `SAut(F)` is perfect neither as an abstract nor as a topological group.
  `delta_formula` gives the explicit value and `exists_mem_SAut_resPhi_notMem` is the consequence
  for Remark 7.13 of the source paper.
* `lemma1`, `lemma1_odd` (file `ModP`), `lemma2`, `lemma3` (file `Extension`).
* `theoremB_two`, `theoremB_odd`, `theoremB_even`, `quotient_isCyclic` and `corollaryC` (file
  `Quotient`): the group `Comm(F) / SComm(F)`.

The determinants are defined by the action on continuous homomorphisms `U → k`.  The file
`Abelianization` shows that for `k = ℤ_p` this is the determinant on `U / [U,U] ≅ ℤ_p ^ d`.

No cited theorem is assumed.  In particular the facts from Propositions 7.10 and 7.14 of the source
paper that the written proof cites are proved in the file `Kernel`.
-/

namespace FreeProPPerfectAutomorphisms

/-- Free pro-`p` groups of every finite rank exist. -/
theorem exists_free (p : ℕ) [Fact p.Prime] (d : ℕ) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (x : Fin d → F), IsFreeProP p x :=
  ⟨FreePro p (Fin d), inferInstance, inferInstance, FreePro.of p (Fin d), isFreeProP_freePro⟩

variable {p : ℕ} [hp : Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

/-- **The formula in Theorem A.**  Let `x_0, …, x_{d-1}` be a basis of `F`, where `d = m + 2`.  There
is a unique automorphism `α` of `F` with `x_0 ↦ x_0 * (x_1 * x_0⁻¹ * x_1⁻¹ * x_0) ^ p` that fixes
the other `x_i`.  It lies in `SAut(F)`, and its determinant on the abelianization of the Frattini
subgroup is `((1 + p) ^ p - p ^ p) ^ (p ^ (d - 1))`. -/
theorem delta_formula {m : ℕ} {x : Fin (m + 2) → F} (hx : IsFreeProP p x) :
    ∃! α : F ≃ₜ* F, (α (x 0) = x 0 * (x 1 * (x 0)⁻¹ * (x 1)⁻¹ * x 0) ^ p ∧
      ∀ i, i ≠ 0 → α (x i) = x i) ∧ ∃ h : α ∈ SAut F p,
        (delta F p ⟨α, h⟩ : ℤ_[p]) = (((1 + p) ^ p - p ^ p : ℕ) : ℤ_[p]) ^ p ^ (m + 1) := by
  have := hx.proP.toProfin
  obtain ⟨α, hα⟩ := exists_isAlpha hx
  refine ⟨α, ⟨hα, hα.mem_SAut hx, ?_⟩, fun β hβ => ?_⟩
  · refine (hα.detHom_resPhi hx).trans ?_
    have h1 := one_lt_base (p := p)
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  · have h1 := hx.generates.hom_ext (φ := (β : F →ₜ* F)) (ψ := (α : F →ₜ* F)) fun i => by
      by_cases hi : i = 0
      · rw [hi]; exact hβ.1.1.trans hα.1.symm
      · exact (hβ.1.2 i hi).trans (hα.2 i hi).symm
    exact DFunLike.ext _ _ fun u => DFunLike.congr_fun h1 u

/-- The numerical values of `((1 + p) ^ p - p ^ p) ^ (p ^ (d - 1))` for
`(p, d) = (2, 2), (2, 3), (2, 4), (3, 2)`. -/
theorem delta_values :
    ((1 + 2) ^ 2 - 2 ^ 2) ^ 2 ^ (2 - 1) = 25 ∧ ((1 + 2) ^ 2 - 2 ^ 2) ^ 2 ^ (3 - 1) = 625 ∧
      ((1 + 2) ^ 2 - 2 ^ 2) ^ 2 ^ (4 - 1) = 390625 ∧
      ((1 + 3) ^ 3 - 3 ^ 3) ^ 3 ^ (2 - 1) = 50653 := by
  norm_num

section Extra

variable {p : ℕ} [hp : Fact p.Prime] {F F' : Type} [Group F] [TopologicalSpace F]
  [Group F'] [TopologicalSpace F']

/-- **When `SComm(F)` is everything.**  For a free pro-`p` group of finite rank `d ≥ 2` the quotient
`Comm(F) / SComm(F)` is trivial exactly if `p = 2`, or `p = 3` and `d` is even. -/
theorem SComm_eq_top_iff {d : ℕ} (hd : 2 ≤ d) {x : Fin d → F} (hx : IsFreeProP p x) :
    SComm F p = ⊤ ↔ p = 2 ∨ p = 3 ∧ Even d := by
  by_cases hp2 : p = 2
  · subst hp2
    exact ⟨fun _ => Or.inl rfl, fun _ => theoremB_two hd hx⟩
  obtain ⟨hN, -, hcard⟩ := quotient_isCyclic hp2 hd hx
  have h2 := hp.1.two_le
  rw [← Subgroup.index_eq_one, Subgroup.index, hcard]
  split_ifs with ho
  · have h3 := Nat.not_even_iff_odd.2 ho
    constructor
    · intro h; omega
    · rintro (h | h)
      · exact absurd h hp2
      · exact absurd h.2 h3
  · have h3 := Nat.not_odd_iff_even.1 ho
    constructor
    · intro h
      have h4 : p ≠ 4 := by rintro rfl; exact absurd hp.1 (by decide)
      exact Or.inr ⟨by omega, h3⟩
    · rintro (h | h)
      · exact absurd h hp2
      · rw [h.1]

/-- The closed commutator subgroup of `SAut(F)` is a proper subgroup. -/
theorem closure_commutator_SAut_ne_top {d : ℕ} (hd : 2 ≤ d) {x : Fin d → F}
    (hx : IsFreeProP p x) : closure (commutator (SAut F p) : Set (SAut F p)) ≠ Set.univ :=
  fun h => (theoremA hd hx).2.2.2 (dense_iff_closure_eq.2 h)

omit hp in
/-- Two free pro-`p` groups with bases indexed by the same set are isomorphic, by an isomorphism
that maps one basis to the other. -/
theorem IsFreeProP.exists_equiv {ι : Type} {x : ι → F} {y : ι → F'} (hx : IsFreeProP p x)
    (hy : IsFreeProP p y) : ∃ e : F ≃ₜ* F', ∀ i, e (x i) = y i := by
  obtain ⟨φ, hφ, -⟩ := hx.lift F' hy.proP y
  obtain ⟨ψ, hψ, -⟩ := hy.lift F hx.proP x
  have h1 : ψ.comp φ = ContinuousMonoidHom.id F := (hx.lift F hx.proP x).unique
    (fun i => (congrArg ψ (hφ i)).trans (hψ i)) fun _ => rfl
  have h2 : φ.comp ψ = ContinuousMonoidHom.id F' := (hy.lift F' hy.proP y).unique
    (fun i => (congrArg φ (hψ i)).trans (hφ i)) fun _ => rfl
  exact ⟨{ φ.toMonoidHom with
    invFun := ψ
    left_inv := fun u => DFunLike.congr_fun h1 u
    right_inv := fun u => DFunLike.congr_fun h2 u
    continuous_toFun := φ.continuous_toFun
    continuous_invFun := ψ.continuous_toFun }, hφ⟩

end Extra

end FreeProPPerfectAutomorphisms
