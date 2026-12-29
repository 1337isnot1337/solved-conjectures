import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.FreeAbelianGroup.Finsupp
import Mathlib.Topology.Algebra.Group.GroupTopology
import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# The free topological group and the free abelian topological group

`FreeTopGroup X` is the free group on `X` and `FreeTopAbGroup X` is its abelianization, written
multiplicatively. Each carries the finest group topology for which the canonical map from `X` is
continuous. The universal properties are `FreeTopGroup.continuous_lift` and
`FreeTopAbGroup.continuous_lift`.

`words ι n` is the set of all products of at most `n` elements of `ι(X) ∪ ι(X)⁻¹`.
-/

universe u v

open Set Filter Topology Pointwise

namespace FreeGroupsSuitableSets

/-! ## The finest group topology -/

section Finest

variable {X : Type u} {G : Type v} [TopologicalSpace X] [Group G]

/-- A homomorphism from a group with the finest group topology that makes `ι : X → G` continuous
is continuous as soon as its composition with `ι` is continuous. -/
theorem continuous_of_comp {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (ι : X → G) (φ : G →* H) (h : Continuous (φ ∘ ι)) :
    Continuous[(GroupTopology.coinduced ι).toTopologicalSpace, _] φ := by
  rw [continuous_iff_le_induced]
  let b : GroupTopology G :=
    { toTopologicalSpace := TopologicalSpace.induced φ inferInstance
      toIsTopologicalGroup := isTopologicalGroup_induced φ }
  refine sInf_le ⟨b, ?_, rfl⟩
  exact continuous_iff_coinduced_le.1 (continuous_induced_rng.2 h)

/-- Every group topology that makes `ι` continuous is coarser than the finest one. -/
theorem isOpen_of_groupTopology (ι : X → G) (b : GroupTopology G)
    (h : Continuous[_, b.toTopologicalSpace] ι) {U : Set G}
    (hU : IsOpen[b.toTopologicalSpace] U) :
    IsOpen[(GroupTopology.coinduced ι).toTopologicalSpace] U := by
  have : (GroupTopology.coinduced ι).toTopologicalSpace ≤ b.toTopologicalSpace :=
    sInf_le ⟨b, continuous_iff_coinduced_le.1 h, rfl⟩
  exact this U hU

/-- The products of at most `n` elements of `ι(X) ∪ ι(X)⁻¹`. -/
def words (ι : X → G) (n : ℕ) : Set G := (insert 1 (range ι ∪ (range ι)⁻¹)) ^ n

omit [TopologicalSpace X] in
theorem words_mono (ι : X → G) : Monotone (words ι) := fun _ _ h =>
  Set.pow_subset_pow_right (mem_insert _ _) h

omit [TopologicalSpace X] in
theorem words_mul (ι : X → G) (m n : ℕ) : words ι m * words ι n = words ι (m + n) :=
  (pow_add _ _ _).symm

omit [TopologicalSpace X] in
theorem words_inv (ι : X → G) (n : ℕ) : (words ι n)⁻¹ = words ι n := by
  rw [words, ← inv_pow]
  congr 1
  rw [Set.inv_insert, inv_one, Set.union_inv, inv_inv, union_comm]

omit [TopologicalSpace X] in
theorem one_mem_words (ι : X → G) (n : ℕ) : 1 ∈ words ι n :=
  Set.one_mem_pow (mem_insert _ _)

omit [TopologicalSpace X] in
theorem mem_words_one (ι : X → G) (x : X) : ι x ∈ words ι 1 := by
  rw [words, pow_one]
  exact .inr (.inl ⟨x, rfl⟩)

omit [TopologicalSpace X] in
theorem iUnion_words {ι : X → G} (h : Subgroup.closure (range ι) = ⊤) :
    ⋃ n, words ι n = univ := by
  refine eq_univ_of_forall fun g => ?_
  have hg : g ∈ Subgroup.closure (range ι) := h ▸ Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    exact mem_iUnion.2 ⟨1, mem_words_one ι y⟩
  | one => exact mem_iUnion.2 ⟨0, one_mem_words ι 0⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨m + n, words_mul ι m n ▸ mul_mem_mul hm hn⟩
  | inv x _ hx =>
    obtain ⟨m, hm⟩ := mem_iUnion.1 hx
    exact mem_iUnion.2 ⟨m, words_inv ι m ▸ Set.inv_mem_inv.2 hm⟩

theorem isCompact_words [CompactSpace X] [TopologicalSpace G] [IsTopologicalGroup G] {ι : X → G}
    (h : Continuous ι) (n : ℕ) : IsCompact (words ι n) := by
  have h1 : IsCompact (insert (1 : G) (range ι ∪ (range ι)⁻¹)) :=
    ((isCompact_range h).union (isCompact_range h).inv).insert 1
  induction n with
  | zero => simp only [words, pow_zero]; exact isCompact_singleton
  | succ n ih => rw [words, pow_succ]; exact ih.mul h1

end Finest

/-! ## The free topological group `F(X)` -/

/-- The free topological group `F(X)`. -/
def FreeTopGroup (X : Type u) : Type u := FreeGroup X

instance (X : Type u) : Group (FreeTopGroup X) := inferInstanceAs (Group (FreeGroup X))

namespace FreeTopGroup

/-- The canonical map from `X` to `F(X)`. -/
def of {X : Type u} (x : X) : FreeTopGroup X := FreeGroup.of x

theorem of_injective {X : Type u} : Function.Injective (of (X := X)) := FreeGroup.of_injective

theorem closure_range_of (X : Type u) : Subgroup.closure (range (of (X := X))) = ⊤ :=
  FreeGroup.closure_range_of X

/-- The extension of a map to a homomorphism. -/
def lift {X : Type u} {H : Type*} [Group H] (f : X → H) : FreeTopGroup X →* H := FreeGroup.lift f

@[simp] theorem lift_of {X : Type u} {H : Type*} [Group H] (f : X → H) (x : X) :
    lift f (of x) = f x := FreeGroup.lift_apply_of

theorem hom_ext {X : Type u} {H : Type*} [Group H] {φ ψ : FreeTopGroup X →* H}
    (h : ∀ x, φ (of x) = ψ (of x)) : φ = ψ := FreeGroup.ext_hom _ _ h

variable {X : Type u} [TopologicalSpace X]

instance : TopologicalSpace (FreeTopGroup X) := (GroupTopology.coinduced of).toTopologicalSpace

instance : IsTopologicalGroup (FreeTopGroup X) := (GroupTopology.coinduced of).toIsTopologicalGroup

theorem continuous_of : Continuous (of (X := X)) := GroupTopology.coinduced_continuous of

/-- **Universal property of `F(X)`.** A continuous map from `X` to a topological group extends to
a continuous homomorphism, which is unique by `hom_ext`. -/
theorem continuous_lift {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {f : X → H} (hf : Continuous f) : Continuous (lift f) :=
  continuous_of_comp of (lift f) (by convert hf using 1; ext x; simp)

end FreeTopGroup

/-! ## The free abelian topological group `A(X)` -/

/-- The free abelian topological group `A(X)`, written multiplicatively. Its additive version is
the group `FreeAbelianGroup X` of Mathlib by definition. -/
def FreeTopAbGroup (X : Type u) : Type u := Abelianization (FreeGroup X)

instance (X : Type u) : CommGroup (FreeTopAbGroup X) :=
  inferInstanceAs (CommGroup (Abelianization (FreeGroup X)))

namespace FreeTopAbGroup

/-- The canonical map from `X` to `A(X)`. -/
def of {X : Type u} (x : X) : FreeTopAbGroup X := Abelianization.of (FreeGroup.of x)

/-- The extension of a map to a homomorphism. -/
def lift {X : Type u} {H : Type*} [CommGroup H] (f : X → H) : FreeTopAbGroup X →* H :=
  Abelianization.lift (FreeGroup.lift f)

@[simp] theorem lift_of {X : Type u} {H : Type*} [CommGroup H] (f : X → H) (x : X) :
    lift f (of x) = f x := by
  change Abelianization.lift (FreeGroup.lift f) (Abelianization.of (FreeGroup.of x)) = f x
  rw [Abelianization.lift_apply_of, FreeGroup.lift_apply_of]

theorem hom_ext {X : Type u} {H : Type*} [Group H] {φ ψ : FreeTopAbGroup X →* H}
    (h : ∀ x, φ (of x) = ψ (of x)) : φ = ψ :=
  Abelianization.hom_ext _ _ (FreeGroup.ext_hom _ _ h)

/-- The canonical homomorphism from `F(X)` to `A(X)`. -/
def ofFree (X : Type u) : FreeTopGroup X →* FreeTopAbGroup X := Abelianization.of

@[simp] theorem ofFree_of {X : Type u} (x : X) : ofFree X (.of x) = of x := rfl

theorem ofFree_surjective (X : Type u) : Function.Surjective (ofFree X) :=
  QuotientGroup.mk_surjective

theorem closure_range_of (X : Type u) : Subgroup.closure (range (of (X := X))) = ⊤ := by
  have h : range (of (X := X)) = ofFree X '' range (FreeTopGroup.of (X := X)) := by
    rw [← range_comp]; rfl
  rw [h, ← MonoidHom.map_closure, FreeTopGroup.closure_range_of, ← MonoidHom.range_eq_map]
  exact MonoidHom.range_eq_top.2 (ofFree_surjective X)

/-- The coefficients of an element of `A(X)`, as a function `X → ℤ` with finite support. -/
noncomputable def coeff {X : Type u} (s : FreeTopAbGroup X) : X →₀ ℤ :=
  FreeAbelianGroup.toFinsupp (Additive.ofMul s)

@[simp] theorem coeff_of {X : Type u} (x : X) : coeff (of x) = Finsupp.single x 1 :=
  FreeAbelianGroup.toFinsupp_of x

theorem coeff_injective {X : Type u} : Function.Injective (coeff (X := X)) :=
  (FreeAbelianGroup.equivFinsupp X).injective.comp Additive.ofMul.injective

@[simp] theorem coeff_mul {X : Type u} (s t : FreeTopAbGroup X) :
    coeff (s * t) = coeff s + coeff t := map_add FreeAbelianGroup.toFinsupp _ _

@[simp] theorem coeff_one {X : Type u} : coeff (1 : FreeTopAbGroup X) = 0 :=
  map_zero FreeAbelianGroup.toFinsupp

@[simp] theorem coeff_inv {X : Type u} (s : FreeTopAbGroup X) : coeff s⁻¹ = - coeff s :=
  map_neg FreeAbelianGroup.toFinsupp _

@[simp] theorem coeff_pow {X : Type u} (s : FreeTopAbGroup X) (n : ℕ) :
    coeff (s ^ n) = n • coeff s := map_nsmul FreeAbelianGroup.toFinsupp _ _

variable {X : Type u} [TopologicalSpace X]

instance : TopologicalSpace (FreeTopAbGroup X) := (GroupTopology.coinduced of).toTopologicalSpace

instance : IsTopologicalGroup (FreeTopAbGroup X) :=
  (GroupTopology.coinduced of).toIsTopologicalGroup

theorem continuous_of : Continuous (of (X := X)) := GroupTopology.coinduced_continuous of

/-- **Universal property of `A(X)`.** A continuous map from `X` to an abelian topological group
extends to a continuous homomorphism, which is unique by `hom_ext`. -/
theorem continuous_lift {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    {f : X → H} (hf : Continuous f) : Continuous (lift f) :=
  continuous_of_comp of (lift f) (by convert hf using 1; ext x; simp)

theorem continuous_ofFree : Continuous (ofFree X) :=
  continuous_of_comp FreeTopGroup.of (ofFree X) continuous_of

end FreeTopAbGroup

end FreeGroupsSuitableSets
