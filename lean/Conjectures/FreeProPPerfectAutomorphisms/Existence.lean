import Conjectures.FreeProPPerfectAutomorphisms.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Existence of free pro-p groups

The free pro-`p` group on `ι` is constructed as the closure of the free group in the product of its
finite `p`-quotients (its pro-`p` completion).  `isFreeProP_freePro` proves the universal property.
-/

namespace FreeProPPerfectAutomorphisms

variable (p : ℕ) (ι : Type)

/-- The normal subgroups of the discrete free group whose quotient is a finite `p`-group. -/
def PIndex : Type :=
  {N : Subgroup (FreeGroup ι) // N.Normal ∧ N.FiniteIndex ∧
    ∀ g : FreeGroup ι, ∃ k : ℕ, g ^ p ^ k ∈ N}

variable {p ι}

instance (N : PIndex p ι) : N.1.Normal := N.2.1

/-- A finite `p`-quotient of the free group. -/
def PQuot (N : PIndex p ι) : Type := FreeGroup ι ⧸ N.1

instance (N : PIndex p ι) : Group (PQuot N) := inferInstanceAs (Group (FreeGroup ι ⧸ N.1))
instance (N : PIndex p ι) : Finite (PQuot N) :=
  have := N.2.2.1
  inferInstanceAs (Finite (FreeGroup ι ⧸ N.1))
instance (N : PIndex p ι) : TopologicalSpace (PQuot N) := ⊥
instance (N : PIndex p ι) : DiscreteTopology (PQuot N) := ⟨rfl⟩

theorem isPGroup_pQuot (N : PIndex p ι) : IsPGroup p (PQuot N) := by
  intro g
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  obtain ⟨k, hk⟩ := N.2.2.2 g
  exact ⟨k, (QuotientGroup.eq_one_iff (N := N.1) (g ^ p ^ k)).2 hk⟩

variable (p ι)

/-- The diagonal map from the free group to the product of its finite `p`-quotients. -/
def diag : FreeGroup ι →* ∀ N : PIndex p ι, PQuot N :=
  MonoidHom.pi fun N => QuotientGroup.mk' N.1

/-- The free pro-`p` group on `ι`: the pro-`p` completion of the free group on `ι`. -/
def FreePro : Type := (diag p ι).range.topologicalClosure

instance : Group (FreePro p ι) := inferInstanceAs (Group (diag p ι).range.topologicalClosure)
instance : TopologicalSpace (FreePro p ι) :=
  inferInstanceAs (TopologicalSpace (diag p ι).range.topologicalClosure)

/-- The inclusion into the product of the finite `p`-quotients. -/
def FreePro.incl : FreePro p ι →ₜ* ∀ N : PIndex p ι, PQuot N :=
  FreeProPPerfectAutomorphisms.incl _

/-- The basis of the free pro-`p` group. -/
def FreePro.of (i : ι) : FreePro p ι :=
  ⟨diag p ι (FreeGroup.of i), Subgroup.le_topologicalClosure _ ⟨_, rfl⟩⟩

variable {p ι}

instance : Profin (∀ N : PIndex p ι, PQuot N) := {}

instance : Profin (FreePro p ι) :=
  Profin.of_isClosed (Subgroup.isClosed_topologicalClosure (diag p ι).range)

theorem proP_freePro : ProP p (FreePro p ι) := by
  refine ProP.of_injective ?_ (FreePro.incl p ι) Subtype.val_injective
  refine ProP.of_basis fun W hW h1 => ?_
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.1 hW 1 h1
  refine ⟨Subgroup.pi (s : Set (PIndex p ι)) fun _ => ⊥, fun g hg => hs fun N hN => ?_, fun g => ?_⟩
  · have h2 : g N = 1 := hg N hN
    rw [h2]
    exact (hu N hN).2
  · choose k hk using fun N => isPGroup_pQuot N (g N)
    refine ⟨s.sup k, fun N hN => ?_⟩
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := k) hN)
    change g N ^ p ^ s.sup k = 1
    rw [hm, pow_add, pow_mul, hk, one_pow]

theorem isFreeProP_freePro : IsFreeProP p (FreePro.of p ι) := by
  refine IsFreeProP.of_finite proP_freePro (fun T hT h1 => ?_) fun P _ _ _ _ hP f => ?_
  · rw [eq_top_iff]
    have h2 : (diag p ι).range ≤ T.map (FreePro.incl p ι).toMonoidHom := by
      rw [MonoidHom.range_eq_map, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
        Subgroup.closure_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨_, h1 i, rfl⟩
    have h3 := Subgroup.topologicalClosure_minimal _ h2
      (hT.isCompact.image (FreePro.incl p ι).continuous_toFun).isClosed
    intro g _
    obtain ⟨t, ht, h4⟩ := h3 g.2
    have : t = g := Subtype.val_injective h4
    exact this ▸ ht
  · have hN : ∀ g : FreeGroup ι, ∃ k : ℕ, g ^ p ^ k ∈ (FreeGroup.lift f).ker := fun g => by
      obtain ⟨k, hk⟩ := hP (FreeGroup.lift f g)
      exact ⟨k, by rw [MonoidHom.mem_ker, map_pow, hk]⟩
    let N : PIndex p ι := ⟨(FreeGroup.lift f).ker, inferInstance,
      Subgroup.finiteIndex_ker _, hN⟩
    let ψ : PQuot N →* P := QuotientGroup.kerLift (FreeGroup.lift f)
    refine ⟨⟨ψ.comp ((Pi.evalMonoidHom _ N).comp (FreePro.incl p ι).toMonoidHom), ?_⟩, fun i => ?_⟩
    · exact (continuous_of_discreteTopology (f := ψ)).comp
        ((continuous_apply N).comp (FreePro.incl p ι).continuous_toFun)
    · change FreeGroup.lift f (FreeGroup.of i) = f i
      exact FreeGroup.lift_apply_of

end FreeProPPerfectAutomorphisms
