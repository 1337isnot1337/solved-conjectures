import Conjectures.WreathCycleIndex.Wreath
import Mathlib.Order.Setoid.Basic
import Mathlib.Order.Hom.Basic
import Mathlib.GroupTheory.GroupAction.Embedding
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Group.Action.End
import Mathlib.Algebra.Group.Subgroup.Actions
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Orbits of a generalised wreath product on tuples

Tuples are indexed by an arbitrary set `N` and are functions `x : N → ∏ i, X i`; tuples of distinct
points are embeddings. Partitions of `N` are modelled by `Setoid N`, whose order is refinement and
whose infimum is the coarsest common refinement.

The type of a tuple is an order-preserving map `φ` from `I` to the partitions of `N`. For a fixed
type `φ`, the orbits of the generalised wreath product correspond to the families of orbits of the
groups `G i` on injective maps `B / φ i → X i`, where `B` runs over the blocks of
`above φ i = ⨅ j > i, φ j`: see `orbitsEquiv`.
-/

open Equiv Function

noncomputable section

namespace WreathCycleIndex

/-- The set of orbits of `G` on `Y`. -/
abbrev Orb (G Y : Type*) [Group G] [MulAction G Y] := MulAction.orbitRel.Quotient G Y

/-- The orbit of `y`. -/
abbrev orb (G : Type*) {Y : Type*} [Group G] [MulAction G Y] (y : Y) : Orb G Y :=
  Quotient.mk (MulAction.orbitRel G Y) y

theorem orb_eq {G Y : Type*} [Group G] [MulAction G Y] {x y : Y} :
    orb G x = orb G y ↔ ∃ g : G, g • x = y := by
  rw [Quotient.eq, MulAction.orbitRel_apply]
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g⁻¹, by simp⟩
  · rintro ⟨g, rfl⟩; exact ⟨g⁻¹, by simp⟩

section Partitions

variable {I : Type*} [PartialOrder I] {N : Type*}

/-- `π_i⁺`: the coarsest common refinement of the partitions `φ j` with `j > i`. It has one block if
`i` is maximal. -/
def above (φ : I →o Setoid N) (i : I) : Setoid N := ⨅ j : Set.Ioi i, φ j

theorem iInf_rel {ι : Sort*} (r : ι → Setoid N) (a b : N) : (⨅ j, r j) a b ↔ ∀ j, r j a b := by
  change (∀ s ∈ Set.range r, s a b) ↔ _
  simp

theorem above_rel (φ : I →o Setoid N) (i : I) (a b : N) :
    above φ i a b ↔ ∀ j, i < j → φ j a b := by
  rw [above, iInf_rel]
  exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j j.2⟩

theorem le_above (φ : I →o Setoid N) (i : I) : φ i ≤ above φ i :=
  fun a b h => (above_rel φ i a b).2 fun _ hj => φ.monotone hj.le h

/-- The block of `π_i⁺` that contains a given block of `π_i`. -/
def up (φ : I →o Setoid N) (i : I) : Quotient (φ i) → Quotient (above φ i) :=
  Quotient.map id (le_above φ i)

/-- `B / π_i`: the set of blocks of `π_i` that lie in the block `B` of `π_i⁺`. -/
abbrev Blocks (φ : I →o Setoid N) (i : I) (B : Quotient (above φ i)) :=
  {b : Quotient (φ i) // up φ i b = B}

variable {X : I → Type*}

/-- The type of a tuple `x`: two positions are in the same block of the `i`-th partition if their
entries have the same coordinates `j` for all `j ≥ i`. -/
def typeOf (x : N → ∀ i, X i) : I →o Setoid N where
  toFun i :=
    { r := fun a b => ∀ j, i ≤ j → x a j = x b j
      iseqv := ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm,
        fun h h' j hj => (h j hj).trans (h' j hj)⟩ }
  monotone' := fun _ _ hij _ _ h l hl => h l (hij.trans hl)

theorem typeOf_rel (x : N → ∀ i, X i) (i : I) (a b : N) :
    typeOf x i a b ↔ ∀ j, i ≤ j → x a j = x b j := Iff.rfl

theorem above_typeOf (x : N → ∀ i, X i) (i : I) (a b : N) :
    above (typeOf x) i a b ↔ restr (x a) i = restr (x b) i := by
  rw [above_rel]
  constructor
  · intro h; funext j; exact h j j.2 j le_rfl
  · intro h j hj l hl; exact congrFun h ⟨l, hj.trans_le hl⟩

/-- The entries of a tuple are distinct exactly if the coarsest common refinement of all partitions of
its type is the partition into single points. -/
theorem injective_iff (x : N → ∀ i, X i) : Injective x ↔ ⨅ i, typeOf x i = ⊥ := by
  have key : ∀ a b, (⨅ i, typeOf x i) a b ↔ x a = x b := by
    intro a b
    rw [iInf_rel]
    exact ⟨fun h => funext fun i => h i i le_rfl, fun h i j _ => by rw [h]⟩
  constructor
  · intro h
    refine le_antisymm (fun a b hab => ?_) bot_le
    exact h ((key a b).1 hab)
  · intro h a b hab
    have := (key a b).2 hab
    rw [h] at this
    exact this

/-- The injective map `u_{i,B} : B / π_i → X i` given by a tuple of type `φ`: the block of `a` goes to
the `i`-th coordinate of `x a`. -/
def loc {φ : I →o Setoid N} (x : N → ∀ i, X i) (h : typeOf x = φ) (i : I)
    (B : Quotient (above φ i)) : Blocks φ i B ↪ X i where
  toFun b := Quotient.lift (fun a => x a i) (fun a a' (haa : φ i a a') => by
    subst h; exact haa i le_rfl) b.1
  inj' := by
    subst h
    rintro ⟨b, hb⟩ ⟨b', hb'⟩ e
    induction b using Quotient.inductionOn with | _ a => ?_
    induction b' using Quotient.inductionOn with | _ a' => ?_
    have h1 : above (typeOf x) i a a' := Quotient.exact (hb.trans hb'.symm)
    refine Subtype.ext (Quotient.sound fun j hj => ?_)
    rcases hj.eq_or_lt with rfl | hj
    · exact e
    · exact congrFun ((above_typeOf x i a a').1 h1) ⟨j, hj⟩

theorem loc_mk {φ : I →o Setoid N} (x : N → ∀ i, X i) (h : typeOf x = φ) (i : I)
    (B : Quotient (above φ i)) (a : N) (ha : up φ i (Quotient.mk _ a) = B) :
    loc x h i B ⟨Quotient.mk _ a, ha⟩ = x a i := rfl

/-- The tuple given by a family of injective maps `B / π_i → X i`. -/
def glue {φ : I →o Setoid N} (u : ∀ i B, Blocks φ i B ↪ X i) (a : N) (i : I) : X i :=
  u i (up φ i (Quotient.mk _ a)) ⟨Quotient.mk _ a, rfl⟩

theorem glue_eq {φ : I →o Setoid N} (u : ∀ i B, Blocks φ i B ↪ X i) (i : I)
    (B : Quotient (above φ i)) (a : N) (ha : up φ i (Quotient.mk _ a) = B) :
    glue u a i = u i B ⟨Quotient.mk _ a, ha⟩ := by
  subst ha; rfl

variable [Finite I]

theorem typeOf_glue {φ : I →o Setoid N} (u : ∀ i B, Blocks φ i B ↪ X i) : typeOf (glue u) = φ := by
  have key : ∀ i a b, typeOf (glue u) i a b ↔ φ i a b := by
    intro i
    induction i using WellFoundedGT.induction with
    | _ i ih =>
      intro a b
      constructor
      · intro h
        have h1 : above φ i a b := (above_rel φ i a b).2 fun j hj =>
          (ih j hj a b).1 fun l hl => h l (hj.le.trans hl)
        have h2 := h i le_rfl
        rw [glue_eq u i (Quotient.mk _ b) a (Quotient.sound h1), glue_eq u i (Quotient.mk _ b) b rfl]
          at h2
        exact Quotient.exact (congrArg Subtype.val ((u i _).injective h2))
      · intro h j hj
        rcases hj.eq_or_lt with rfl | hj
        · have h1 := le_above φ i h
          rw [glue_eq u i (Quotient.mk _ b) a (Quotient.sound h1),
            glue_eq u i (Quotient.mk _ b) b rfl]
          congr 2
          exact Quotient.sound h
        · exact (ih j hj a b).2 (φ.monotone hj.le h) j le_rfl
  ext i a b
  exact key i a b

/-- Part (b) of the proof of Theorem 1: a family of injective maps is recovered from its tuple. -/
theorem loc_glue {φ : I →o Setoid N} (u : ∀ i B, Blocks φ i B ↪ X i) (i : I)
    (B : Quotient (above φ i)) : loc (glue u) (typeOf_glue u) i B = u i B := by
  ext ⟨b, hb⟩
  induction b using Quotient.inductionOn with | _ a => ?_
  exact glue_eq u i B a hb

variable [∀ i, Nonempty (X i)] {G : ∀ i, Subgroup (Perm (X i))}

theorem typeOf_smul (g : genWreath G) (x : N → ∀ i, X i) : typeOf (g • x) = typeOf x := by
  obtain ⟨σ, f, hf⟩ := g
  ext i a b
  change (∀ j, i ≤ j → σ (x a) j = σ (x b) j) ↔ ∀ j, i ≤ j → x a j = x b j
  rw [hf, hf]
  constructor
  · intro h; exact f.agree (isUpperSet_Ici i) h
  · intro h j hj
    have : restr (x a) j = restr (x b) j := funext fun l => h l (hj.trans (le_of_lt l.2))
    rw [Family.act, Family.act, this, h j hj]

/-- The orbits on tuples of type `φ`: two such tuples are in the same orbit if and only if all their
maps `u_{i,B}` and `v_{i,B}` are in the same orbit of `G i`. -/
theorem same_orbit_iff {φ : I →o Setoid N} {x y : N → ∀ i, X i} (hx : typeOf x = φ)
    (hy : typeOf y = φ) :
    (∃ g : genWreath G, g • x = y) ↔
      ∀ i B, ∃ g : G i, g • loc x hx i B = loc y hy i B := by
  classical
  constructor
  · rintro ⟨⟨σ, f, hf⟩, rfl⟩ i B
    induction B using Quotient.inductionOn with | _ a => ?_
    refine ⟨f i (restr (x a) i), ?_⟩
    ext ⟨b, hb⟩
    induction b using Quotient.inductionOn with | _ b => ?_
    have h1 : above φ i b a := Quotient.exact hb
    subst hx
    rw [Embedding.smul_apply, loc_mk, loc_mk, ← (above_typeOf x i b a).1 h1]
    change _ = σ (x b) i
    rw [hf]
    rfl
  · intro h
    choose g hg using h
    let f : Family G := fun i z =>
      if h : ∃ a, restr (x a) i = z then g i (Quotient.mk _ h.choose) else 1
    refine ⟨⟨f.toPerm, f.toPerm_mem⟩, ?_⟩
    funext a i
    have h1 : ∃ a', restr (x a') i = restr (x a) i := ⟨a, rfl⟩
    have h2 : (Quotient.mk (above φ i) h1.choose) = Quotient.mk _ a := by
      refine Quotient.sound ?_
      have := (above_typeOf x i _ _).2 h1.choose_spec
      rwa [hx] at this
    have h3 : f i (restr (x a) i) = g i (Quotient.mk _ a) := by
      simp only [f, dite_eq_left h1, h2]
    change (f i (restr (x a) i) : Perm (X i)) (x a i) = y a i
    rw [h3]
    exact DFunLike.congr_fun (hg i (Quotient.mk _ a)) ⟨Quotient.mk _ a, rfl⟩

/-! ### The orbits of a given type -/

section General

variable {Y : Type*} [MulAction (genWreath G) Y] (ι : Y → N → ∀ i, X i)

/-- The type of an orbit of tuples. Here `Y` is a set of tuples: `ι` is an injective equivariant map
to all tuples. It is used for all tuples and for the tuples of distinct points. -/
def orbType (hs : ∀ (g : genWreath G) y, ι (g • y) = g • ι y) :
    Orb (genWreath G) Y → (I →o Setoid N) :=
  Quotient.lift (fun y => typeOf (ι y)) (by
    rintro _ y ⟨g, rfl⟩
    simp only [hs, typeOf_smul])

variable (hι : Injective ι) (hs : ∀ (g : genWreath G) y, ι (g • y) = g • ι y)

omit [Finite I] [∀ i, Nonempty (X i)] in
theorem orb_congr_loc {φ : I →o Setoid N} {x y : N → ∀ i, X i} (h : x = y) (hx : typeOf x = φ)
    (hy : typeOf y = φ) : loc x hx = loc y hy := by subst h; rfl

theorem typeOf_out (ω : Orb (genWreath G) Y) : typeOf (ι ω.out) = orbType ι hs ω := by
  conv_rhs => rw [← Quotient.out_eq ω]
  rfl

/-- The families of orbits that belong to an orbit of tuples of type `φ`. -/
def orbLoc (φ : I →o Setoid N) (ω : {ω : Orb (genWreath G) Y // orbType ι hs ω = φ}) (i : I)
    (B : Quotient (above φ i)) : Orb (G i) (Blocks φ i B ↪ X i) :=
  orb (G i) (loc (ι ω.1.out) ((typeOf_out ι hs ω.1).trans ω.2) i B)

theorem orbLoc_mk {φ : I →o Setoid N} (y : Y) (h : typeOf (ι y) = φ) (i : I)
    (B : Quotient (above φ i)) :
    orbLoc ι hs φ ⟨orb _ y, h⟩ i B = orb (G i) (loc (ι y) h i B) := by
  obtain ⟨g, hg⟩ := orb_eq.1 (Quotient.out_eq (orb (genWreath G) y))
  refine orb_eq.2 ((same_orbit_iff _ h).1 ⟨g, ?_⟩ i B)
  rw [← hs, hg]

include hι in
theorem orbLoc_bijective {φ : I →o Setoid N} (hφ : ∀ x, typeOf x = φ → ∃ y, ι y = x) :
    Bijective (orbLoc ι hs φ) := by
  constructor
  · rintro ⟨ω, hω⟩ ⟨ω', hω'⟩ h
    induction ω using Quotient.inductionOn with | _ y => ?_
    induction ω' using Quotient.inductionOn with | _ y' => ?_
    apply Subtype.ext
    have h1 : ∀ i B, ∃ g : G i, g • loc (ι y) hω i B = loc (ι y') hω' i B := fun i B => by
      have := congrFun (congrFun h i) B
      rw [orbLoc_mk ι hs y hω, orbLoc_mk ι hs y' hω'] at this
      exact orb_eq.1 this
    obtain ⟨g, hg⟩ := (same_orbit_iff hω hω').2 h1
    exact orb_eq.2 ⟨g, hι (by rw [hs, hg])⟩
  · intro η
    let u : ∀ i B, Blocks φ i B ↪ X i := fun i B => (η i B).out
    obtain ⟨y, hy⟩ := hφ (glue u) (typeOf_glue u)
    have hy' : typeOf (ι y) = φ := by rw [hy, typeOf_glue]
    refine ⟨⟨orb _ y, hy'⟩, ?_⟩
    funext i B
    rw [orbLoc_mk ι hs y hy', orb_congr_loc hy hy' (typeOf_glue u), loc_glue]
    exact Quotient.out_eq _

/-- The orbits on tuples of type `φ` correspond to the families of orbits of `G i` on the injective
maps `B / π_i → X i`. -/
def orbitsEquiv {φ : I →o Setoid N} (hφ : ∀ x, typeOf x = φ → ∃ y, ι y = x) :
    {ω : Orb (genWreath G) Y // orbType ι hs ω = φ} ≃
      ∀ i B, Orb (G i) (Blocks φ i B ↪ X i) :=
  Equiv.ofBijective _ (orbLoc_bijective ι hι hs hφ)

end General

end Partitions

end WreathCycleIndex
