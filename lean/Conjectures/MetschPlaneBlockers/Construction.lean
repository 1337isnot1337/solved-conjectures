import Conjectures.MetschPlaneBlockers.Lemmas

/-!
# Metsch's family of `F(q)` lines blocking all planes of `PG(5,q)`

Model: `V = G × W` with `G = K²` and `W = L²`, where `L/K` is a quadratic
extension, so that `dim_K V = 6`.  The line `g` of the note is `G × 0`.  The
`q² + 1` solids `G × σ`, for the `L`-lines `σ` of `W`, form a line spread in the
quotient by `g`.  For a point `P` of `g` the hyperplane `H_P` through the solid
`G × (L × 0)` is `G × (L × e(P))`, where `e` is a bijection from the points of
`g` to the points of the projective line `ℙ_K(L)`.
-/

namespace MetschPlaneBlockers

open Module

section Construction

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- The ambient six-dimensional space `(K × K) × (L × L)`. -/
abbrev Amb := (K × K) × (L × L)

/-- The line `g = G × 0`. -/
def gLine : Submodule K (Amb K L) := LinearMap.ker (LinearMap.snd K (K × K) (L × L))

variable {K L}

theorem mem_gLine (v : Amb K L) : v ∈ gLine K L ↔ v.2 = 0 := Iff.rfl

/-- The spread element attached to an `L`-point of `W = L × L`. -/
def spreadElt (p : Projectivization L (L × L)) : Submodule K (L × L) :=
  p.submodule.restrictScalars K

theorem mem_spreadElt (p : Projectivization L (L × L)) (x : L × L) :
    x ∈ spreadElt (K := K) p ↔ ∃ t : L, t • p.rep = x := by
  rw [spreadElt, Submodule.restrictScalars_mem, Projectivization.submodule_eq,
    Submodule.mem_span_singleton]

theorem finrank_spreadElt (hL : finrank K L = 2) (p : Projectivization L (L × L)) :
    finrank K (spreadElt (K := K) p) = 2 := by
  let m : L →ₗ[K] (L × L) :=
    { toFun := fun t => t • p.rep
      map_add' := fun a b => add_smul a b _
      map_smul' := fun c t => smul_assoc c t _ }
  have hm : Function.Injective m := by
    intro a b h
    have h' : (a - b) • p.rep = 0 := by
      rw [sub_smul]; exact sub_eq_zero.mpr h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right p.rep_nonzero)
  have hr : LinearMap.range m = spreadElt p := by
    ext x; rw [mem_spreadElt]; rfl
  rw [← hr, LinearMap.finrank_range_of_inj hm, hL]

theorem spreadElt_eq_of_mem {p p' : Projectivization L (L × L)} {x : L × L} (hx0 : x ≠ 0)
    (hx : x ∈ spreadElt (K := K) p) (hx' : x ∈ spreadElt (K := K) p') : p = p' := by
  obtain ⟨t, rfl⟩ := (mem_spreadElt p _).mp hx
  obtain ⟨t', ht'⟩ := (mem_spreadElt p' _).mp hx'
  have ht : t ≠ 0 := by rintro rfl; simp at hx0
  rw [← p.mk_rep, ← p'.mk_rep, Projectivization.mk_eq_mk_iff']
  refine ⟨t⁻¹ * t', ?_⟩
  rw [mul_smul, ht', smul_smul, inv_mul_cancel₀ ht, one_smul]

variable [Fintype K] [Fintype L]

noncomputable scoped instance : Fintype (Projectivization L (L × L)) := Fintype.ofFinite _
noncomputable scoped instance : Fintype (Projectivization K (K × K)) := Fintype.ofFinite _
noncomputable scoped instance (σ : Submodule K (L × L)) : Fintype (σ →ₗ[K] (K × K)) :=
  haveI : Finite (σ →ₗ[K] (K × K)) := Module.finite_of_finite K
  Fintype.ofFinite _

open Classical in
/-- First part of the family: for each spread solid `G × σ`, the `q⁴` lines of
it that are skew to `g`, as graphs of linear maps `σ → G`. -/
noncomputable def famI : Finset (Submodule K (Amb K L)) :=
  Finset.univ.biUnion fun p : Projectivization L (L × L) =>
    Finset.univ.image fun f : spreadElt (K := K) p →ₗ[K] (K × K) => graphSub f

/-- The point of `g` attached to a point `P` of `ℙ_K(G)`. -/
noncomputable def ptOf (P : Projectivization K (K × K)) : Submodule K (Amb K L) :=
  K ∙ ((P.rep, 0) : Amb K L)

/-- The hyperplane `H = G × (L × Q)` through the solid `G × (L × 0)`. -/
noncomputable def hypOf (Q : Projectivization K L) : Submodule K (Amb K L) :=
  LinearMap.ker (Q.submodule.mkQ ∘ₗ (LinearMap.snd K L L) ∘ₗ
    (LinearMap.snd K (K × K) (L × L)))

omit [Fintype K] [Fintype L] in
theorem mem_hypOf (Q : Projectivization K L) (v : Amb K L) :
    v ∈ hypOf Q ↔ v.2.2 ∈ Q.submodule := by
  simp [hypOf, Submodule.Quotient.mk_eq_zero]

open Classical in
/-- Second part of the family: the lines `≠ g` through the point `P` of `g`
inside the hyperplane `H_{e(P)}`. -/
noncomputable def linesII (e : Projectivization K (K × K) ≃ Projectivization K L)
    (P : Projectivization K (K × K)) : Finset (Submodule K (Amb K L)) :=
  (Finset.univ.filter fun x : Amb K L => x ∈ hypOf (e P) ∧ x ∉ gLine K L).image
    fun x => ptOf P ⊔ K ∙ x

open Classical in
noncomputable def famII (e : Projectivization K (K × K) ≃ Projectivization K L) :
    Finset (Submodule K (Amb K L)) :=
  Finset.univ.biUnion (linesII e)

open Classical in
/-- Metsch's family. -/
noncomputable def metschFamily (e : Projectivization K (K × K) ≃ Projectivization K L) :
    Finset (Submodule K (Amb K L)) :=
  famI ∪ famII e

end Construction

end MetschPlaneBlockers
