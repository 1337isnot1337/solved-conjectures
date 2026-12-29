import Conjectures.JustInfiniteCommensuratorTypes.LemmaOne
import Mathlib.GroupTheory.Perm.Option
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# The tower of Theorem 1

`towerOne` is the tower `(P'_j, S_j, Y_j, ι'_j)` of Section 3 of the written proof, with
`P'_j = Alt(Y_j)`, `S_j = Alt(5)` and `Y_{j+1} = E'_j`.  Its group is `M'`.  The simple groups
`P_j < P'_j` are given by `quarter j`, and `M` is the open subgroup `towerOne.sub quarter` of `M'`.
-/

namespace JustInfiniteCommensuratorTypes

open SemidirectProduct Equiv

/-- A homomorphism from a nonabelian simple group to an abelian group is trivial. -/
theorem hom_eq_one {S A : Type*} [Group S] [IsSimpleGroup S] [CommGroup A]
    (hS : ∃ a b : S, a * b ≠ b * a) (f : S →* A) : f = 1 := by
  rcases (MonoidHom.normal_ker f).eq_bot_or_eq_top with h | h
  · obtain ⟨a, b, hab⟩ := hS
    exact absurd ((MonoidHom.ker_eq_bot_iff f).1 h (by rw [map_mul, map_mul, mul_comm])) hab
  · ext x
    exact MonoidHom.mem_ker.1 (h ▸ Subgroup.mem_top x)

/-- `S ^ X ⋊ P` has no nontrivial abelian quotient if `S` and `P` are nonabelian simple. -/
theorem Wr.hom_eq_one {X S P A : Type} [Finite X] [Group S] [Group P] [MulAction P X]
    [IsSimpleGroup S] [IsSimpleGroup P] [CommGroup A] (hS : ∃ a b : S, a * b ≠ b * a)
    (hP : ∃ a b : P, a * b ≠ b * a) (f : Wr X S P →* A) : f = 1 := by
  classical
  refine SemidirectProduct.hom_ext ?_ ?_
  · refine MonoidHom.ext fun u => ?_
    refine (Subgroup.pi_mem_of_mulSingle_mem (H := (f.comp inl).ker) u fun y => ?_)
    exact DFunLike.congr_fun (JustInfiniteCommensuratorTypes.hom_eq_one hS
      ((f.comp inl).comp (MonoidHom.mulSingle (fun _ : X => S) y))) (u y)
  · rw [JustInfiniteCommensuratorTypes.hom_eq_one hP (f.comp inr)]
    rfl

section Alt

variable {X : Type} [Fintype X] [DecidableEq X]

theorem alt_nonabelian (h : 5 ≤ Fintype.card X) :
    ∃ a b : alternatingGroup X, a * b ≠ b * a := by
  by_contra! hc
  have h1 : Subgroup.center (alternatingGroup X) = ⊥ :=
    alternatingGroup.center_eq_bot (by rw [Nat.card_eq_fintype_card]; omega)
  have h2 : Subgroup.center (alternatingGroup X) = ⊤ :=
    eq_top_iff.2 fun a _ => Subgroup.mem_center_iff.2 fun b => hc b a
  have := alternatingGroup.isSimpleGroup (α := X) (by rwa [Nat.card_eq_fintype_card])
  exact bot_ne_top (h1.symm.trans h2)

theorem alt_simple (h : 5 ≤ Fintype.card X) : IsSimpleGroup (alternatingGroup X) :=
  alternatingGroup.isSimpleGroup (by rwa [Nat.card_eq_fintype_card])

end Alt

/-- The alternating group of degree 5. -/
abbrev A5 : Type := alternatingGroup (Fin 5)

instance : IsSimpleGroup A5 := alt_simple (by simp)

theorem A5_nonabelian : ∃ a b : A5, a * b ≠ b * a := alt_nonabelian (by simp)

/-- A finite set `Y` with at least 5 elements and a nonabelian simple subgroup `Q` of `Alt(Y)`. -/
structure StageOne where
  Y : Type
  [fintypeY : Fintype Y]
  [decY : DecidableEq Y]
  card : 5 ≤ Fintype.card Y
  Q : Subgroup (alternatingGroup Y)
  [simpleQ : IsSimpleGroup Q]
  nonabelianQ : ∃ a b : Q, a * b ≠ b * a

namespace StageOne

attribute [instance] fintypeY decY simpleQ

variable (Z : StageOne)

instance : IsSimpleGroup (alternatingGroup Z.Y) := alt_simple Z.card

/-- The group `E' = T ⋊ Alt(Y)`. -/
abbrev E' : Type := Wr Z.Y A5 (alternatingGroup Z.Y)

/-- The group `E = T ⋊ Q`. -/
abbrev E : Type := Wr Z.Y A5 Z.Q

/-- The inclusion of `E` in `E'`. -/
def j : Z.E →* Z.E' where
  toFun e := ⟨e.left, e.right⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem j_injective : Function.Injective Z.j := fun _ _ h =>
  SemidirectProduct.ext (congrArg (fun x : Z.E' => x.left) h)
    (Subtype.ext (congrArg (fun x : Z.E' => x.right) h))

theorem exists_j {e : Z.E'} (h : e.right ∈ Z.Q) : ∃ x, Z.j x = e := ⟨⟨e.left, ⟨e.right, h⟩⟩, rfl⟩

noncomputable instance : Fintype Z.E :=
  have : Finite Z.E := Finite.of_equiv ((Z.Y → A5) × Z.Q) SemidirectProduct.equivProd.symm
  Fintype.ofFinite _

noncomputable instance : Fintype Z.E' :=
  have : Finite Z.E' := Finite.of_equiv ((Z.Y → A5) × alternatingGroup Z.Y) SemidirectProduct.equivProd.symm
  Fintype.ofFinite _

noncomputable instance : DecidableEq Z.E := Classical.decEq _

noncomputable instance : DecidableEq Z.E' := Classical.decEq _

theorem five_le_card_E : 5 ≤ Fintype.card Z.E := by
  obtain ⟨y⟩ : Nonempty Z.Y := Fintype.card_pos_iff.1 (by have := Z.card; omega)
  have h1 : Fintype.card A5 ≤ Fintype.card Z.E :=
    Fintype.card_le_of_injective (fun s => (inl (Pi.mulSingle y s) : Z.E)) fun s t h =>
      Pi.mulSingle_injective y (inl_injective h)
  have h2 : 5 ≤ Fintype.card A5 := by
    rw [← Nat.card_eq_fintype_card, nat_card_alternatingGroup, Nat.card_fin]
    decide
  omega

theorem five_le_card_E' : 5 ≤ Fintype.card Z.E' :=
  Z.five_le_card_E.trans (Fintype.card_le_of_injective _ Z.j_injective)

/-- Left multiplication, as a homomorphism to the alternating group. -/
noncomputable def leftAlt {W : Type} [Group W] [Fintype W] [DecidableEq W]
    (hW : ∀ f : W →* ℤˣ, f = 1) : W →* alternatingGroup W :=
  (MulAction.toPermHom W W).codRestrict _ fun e =>
    Equiv.Perm.mem_alternatingGroup.2
      (DFunLike.congr_fun (hW (Equiv.Perm.sign.comp (MulAction.toPermHom W W))) e)

theorem sign_E (f : Z.E →* ℤˣ) : f = 1 := Wr.hom_eq_one A5_nonabelian Z.nonabelianQ f

theorem sign_E' (f : Z.E' →* ℤˣ) : f = 1 := Wr.hom_eq_one A5_nonabelian (alt_nonabelian Z.card) f

/-- The homomorphism `ι'`. -/
noncomputable def ι : Z.E' →* alternatingGroup Z.E' := leftAlt Z.sign_E'

/-- Right cosets of `E` in `E'`: a bijection `E × R → E'` of the form `(x, r) ↦ x * ρ r`. -/
theorem exists_cosets : ∃ (R : Type) (_ : Nonempty R) (ρ : R → Z.E') (c : Z.E × R ≃ Z.E'),
    ∀ x r, c (x, r) = Z.j x * ρ r := by
  classical
  let K := Z.j.range
  let R := Quotient (QuotientGroup.rightRel K)
  have hk : ∀ (x : Z.E) (z : Z.E'), (Quotient.mk'' (Z.j x * z) : R) = Quotient.mk'' z :=
    fun x z => Quotient.sound' (QuotientGroup.rightRel_apply.2
      ⟨x⁻¹, by rw [map_inv, mul_inv_rev, mul_inv_cancel_left]⟩)
  have hinj : Function.Injective fun q : Z.E × R => Z.j q.1 * q.2.out := by
    rintro ⟨x, r⟩ ⟨y, s⟩ h
    replace h : Z.j x * r.out = Z.j y * s.out := h
    have h1 := congrArg (fun z => (Quotient.mk'' z : R)) h
    simp only [hk, Quotient.out_eq'] at h1
    subst h1
    rw [Z.j_injective (mul_right_cancel h)]
  have hsurj : Function.Surjective fun q : Z.E × R => Z.j q.1 * q.2.out := fun z => by
    obtain ⟨x, hx⟩ := QuotientGroup.rightRel_apply.1
      (Quotient.exact' (Quotient.out_eq' (Quotient.mk'' z : R)))
    exact ⟨⟨x, Quotient.mk'' z⟩, by change Z.j x * _ = z; rw [hx, inv_mul_cancel_right]⟩
  exact ⟨R, ⟨Quotient.mk'' 1⟩, fun r => r.out, Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

/-- The index set of the cosets. -/
def R : Type := Z.exists_cosets.choose

instance : Nonempty Z.R := Z.exists_cosets.choose_spec.choose

/-- The representatives of the cosets. -/
noncomputable def ρ : Z.R → Z.E' := Z.exists_cosets.choose_spec.choose_spec.choose

/-- The decomposition of `E'` into cosets. -/
noncomputable def c : Z.E × Z.R ≃ Z.E' :=
  Z.exists_cosets.choose_spec.choose_spec.choose_spec.choose

theorem c_apply (x : Z.E) (r : Z.R) : Z.c (x, r) = Z.j x * Z.ρ r :=
  Z.exists_cosets.choose_spec.choose_spec.choose_spec.choose_spec x r

/-- A permutation `a` of `E` gives the permutation `x ρ ↦ a(x) ρ` of `E'`. -/
noncomputable def spread : Perm Z.E →* Perm Z.E' where
  toFun a := (Z.c.symm.trans (a.prodCongr (Equiv.refl _))).trans Z.c
  map_one' := by ext1 x; simp
  map_mul' a b := by ext1 x; simp [Function.comp_def, Prod.map]

theorem spread_apply (a : Perm Z.E) (x : Z.E) (r : Z.R) :
    Z.spread a (Z.c (x, r)) = Z.c (a x, r) := by simp [spread]

theorem spread_injective : Function.Injective Z.spread := fun a b h => by
  obtain ⟨r⟩ := (inferInstance : Nonempty Z.R)
  ext1 x
  have := DFunLike.congr_fun h (Z.c (x, r))
  rw [spread_apply, spread_apply] at this
  exact congrArg Prod.fst (Z.c.injective this)

/-- `spread` on even permutations. -/
noncomputable def spreadAlt : alternatingGroup Z.E →* alternatingGroup Z.E' :=
  (Z.spread.comp (alternatingGroup Z.E).subtype).codRestrict _ fun a =>
    Equiv.Perm.mem_alternatingGroup.2 (DFunLike.congr_fun
      (have := alt_simple Z.five_le_card_E
       hom_eq_one (alt_nonabelian Z.five_le_card_E)
        (Equiv.Perm.sign.comp (Z.spread.comp (alternatingGroup Z.E).subtype))) a)

theorem spreadAlt_injective : Function.Injective Z.spreadAlt := fun _ _ h =>
  Subtype.ext (Z.spread_injective (congrArg Subtype.val h))

/-- The next stage: the set `E'` with the group of all permutations `x ρ ↦ a(x) ρ`, where `a` is an
even permutation of `E`. -/
noncomputable def next : StageOne where
  Y := Z.E'
  card := Z.five_le_card_E'
  Q := Z.spreadAlt.range
  simpleQ := by
    have := alt_simple Z.five_le_card_E
    exact (MonoidHom.ofInjective Z.spreadAlt_injective).symm.isSimpleGroup
  nonabelianQ := by
    obtain ⟨a, b, hab⟩ := alt_nonabelian Z.five_le_card_E
    let f := MonoidHom.ofInjective Z.spreadAlt_injective
    exact ⟨f a, f b, fun h => hab (f.injective (by rw [map_mul, map_mul, h]))⟩

theorem ι_injective : Function.Injective Z.ι := fun e f h => by
  have := DFunLike.congr_fun (congrArg Subtype.val h) (1 : Z.E')
  change e * 1 = f * 1 at this
  simpa using this

/-- Equation (1) of the written proof: `ι'(E') ∩ P⁺ = ι'(E)`. -/
theorem ι_mem_iff (e : Z.E') : Z.ι e ∈ Z.spreadAlt.range ↔ e.right ∈ Z.Q := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨r⟩ := (inferInstance : Nonempty Z.R)
    have h1 : Z.spread a (Z.c (1, r)) = e * Z.c (1, r) :=
      DFunLike.congr_fun (congrArg Subtype.val ha) (Z.c (1, r))
    rw [spread_apply, c_apply, c_apply, map_one Z.j, one_mul] at h1
    rw [← mul_right_cancel (b := Z.ρ r) h1]
    exact ((a : Perm Z.E) 1).right.2
  · intro h
    obtain ⟨x, rfl⟩ := Z.exists_j h
    refine ⟨leftAlt Z.sign_E x, Subtype.ext (Equiv.ext fun z => ?_)⟩
    obtain ⟨⟨y, r⟩, rfl⟩ := Z.c.surjective z
    change Z.spread _ (Z.c (y, r)) = Z.j x * Z.c (y, r)
    rw [spread_apply, c_apply, c_apply, ← mul_assoc, ← map_mul]
    rfl

/-- The embedding of `Alt(5)` in the alternating group of degree 6 as the stabilizer of a point. -/
def stab : A5 →* alternatingGroup (Option (Fin 5)) where
  toFun a := ⟨Equiv.optionCongr a, Equiv.Perm.mem_alternatingGroup.2 (by
    rw [Equiv.optionCongr_sign]; exact Equiv.Perm.mem_alternatingGroup.1 a.2)⟩
  map_one' := by ext x; cases x <;> rfl
  map_mul' a b := by ext x; cases x <;> rfl

theorem stab_injective : Function.Injective stab := fun _ _ h =>
  Subtype.ext (Equiv.optionCongr_injective (congrArg Subtype.val h))

/-- The first stage: a set with 6 elements and the stabilizer of a point. -/
noncomputable def first : StageOne where
  Y := Option (Fin 5)
  card := by simp
  Q := stab.range
  simpleQ := (MonoidHom.ofInjective stab_injective).symm.isSimpleGroup
  nonabelianQ := by
    obtain ⟨a, b, hab⟩ := A5_nonabelian
    let f := MonoidHom.ofInjective stab_injective
    exact ⟨f a, f b, fun h => hab (f.injective (by rw [map_mul, map_mul, h]))⟩

theorem mem_first_Q {a : alternatingGroup (Option (Fin 5))} :
    a ∈ first.Q ↔ a.1 none = none := by
  constructor
  · rintro ⟨b, rfl⟩
    rfl
  · intro h
    have h1 : Equiv.optionCongr (Equiv.removeNone a.1) = a.1 := by
      ext1 x
      cases x with
      | none => exact h.symm
      | some x =>
        rw [Equiv.optionCongr_apply, Option.map_some]
        exact Equiv.removeNone_some _ ⟨_, (Option.ne_none_iff_exists'.1 fun hx =>
          absurd (a.1.injective (hx.trans h.symm)) (by simp)).choose_spec⟩
    refine ⟨⟨Equiv.removeNone a.1, Equiv.Perm.mem_alternatingGroup.2 ?_⟩, Subtype.ext h1⟩
    rw [← Equiv.optionCongr_sign, h1]
    exact Equiv.Perm.mem_alternatingGroup.1 a.2

end StageOne

/-- The stages of the construction. -/
noncomputable def stageOne : ℕ → StageOne := fun n => Nat.rec StageOne.first (fun _ Z => Z.next) n

/-- The tower `(P'_j, S_j, Y_j, ι'_j)` of Section 3. -/
noncomputable def towerOne : Tower where
  P j := alternatingGroup (stageOne j).Y
  S _ := A5
  Y j := (stageOne j).Y
  nonabelian _ := A5_nonabelian
  ι j := (stageOne j).ι
  ι_injective j := (stageOne j).ι_injective
  condA j y y' := by
    classical
    obtain ⟨s, hs⟩ := exists_ne (1 : A5)
    refine ⟨Pi.mulSingle y s, supp_mulSingle y s, fun h => hs ?_⟩
    have h1 : @HMul.hMul (stageOne j).E' (stageOne j).E' (stageOne j).E' _
      (inl (Pi.mulSingle y s)) y' = y' := h
    have h2 := inl_injective ((mul_eq_right.1 h1).trans (map_one _).symm)
    simpa using congrFun h2 y

/-- The simple subgroups `P_j` of `P'_j = Alt(Y_j)`. -/
noncomputable def quarter (j : ℕ) : Subgroup (towerOne.P j) := (stageOne j).Q

theorem quarter_mem_iff (j : ℕ) (e : towerOne.E j) :
    towerOne.ι j e ∈ quarter (j + 1) ↔ e.right ∈ quarter j := (stageOne j).ι_mem_iff e

/-- The group `M`, as an open subgroup of the group `M' = towerOne.M`. -/
noncomputable def small : Subgroup towerOne.M :=
  towerOne.sub quarter fun j e => (quarter_mem_iff j e).2

/-- `M'_i ∩ M = M_i` in the notation of the written proof: the projection of an element of
`M'_i ∩ M` to `P'_i` lies in `P_i`. -/
theorem quarter_of_mem {g : towerOne.M} (hg : g ∈ small) {i : ℕ} {a : towerOne.P i}
    (h : towerOne.Val g i a) : a ∈ quarter i := by
  obtain ⟨k, hk⟩ := hg
  -- descend from a large index
  have key : ∀ n, ∀ i, ∀ a : towerOne.P i, towerOne.Val g i a → k ≤ i + n → a ∈ quarter i := by
    intro n
    induction n with
    | zero =>
      intro i a h hi
      obtain ⟨b, hb, h'⟩ := hk i hi
      exact h.unique h' ▸ hb
    | succ n ih =>
      intro i a h hi
      obtain ⟨e, rfl, he⟩ := h.succ
      exact (quarter_mem_iff i e).1 (ih (i + 1) _ he (by omega))
  exact key k i a h (by omega)

theorem quarter_zero_ne_top : quarter 0 ≠ ⊤ := by
  intro h
  let a : alternatingGroup (Option (Fin 5)) :=
    ⟨Equiv.swap none (some 0) * Equiv.swap (some 1) (some 2),
      Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩
  have h1 : a ∈ StageOne.first.Q := by
    change a ∈ quarter 0
    rw [h]
    trivial
  exact absurd (StageOne.mem_first_Q.1 h1) (by decide)

theorem small_ne_top : small ≠ ⊤ := by
  intro h
  refine quarter_zero_ne_top (eq_top_iff.2 fun a _ => ?_)
  obtain ⟨g, hg⟩ := Tower.val_surjective 0 a
  exact quarter_of_mem (h ▸ Subgroup.mem_top g) hg

theorem isOpen_small : IsOpen (small : Set towerOne.M) := Tower.isOpen_sub

theorem topologicallySimple_small : TopologicallySimple small :=
  Tower.topologicallySimple_sub fun j => (stageOne j).simpleQ

theorem topologicallySimple_big : TopologicallySimple towerOne.M :=
  Tower.topologicallySimple fun j => alt_simple (stageOne j).card

end JustInfiniteCommensuratorTypes
