import Conjectures.WreathCycleIndex.Cycles

/-!
# Theorems 1 and 2: the orbit counts

* `tupleOrbits G n` is `F_n(G)`, the number of orbits on `n`-tuples of distinct points.
* `fixedOrbits G τ` is `M_τ(G)`, the number of orbits on injective maps `N → X` fixed by `τ`.

Both are cardinals, so the theorems hold for arbitrary groups on arbitrary nonempty sets. The
versions with natural numbers are for groups with finitely many orbits on tuples (`IsOligomorphic`).
-/

open Equiv Function Cardinal

noncomputable section

namespace WreathCycleIndex

attribute [local instance] Fintype.ofFinite

universe u v w

/-- `F_n(G)`: the number of orbits of `G` on `n`-tuples of distinct points, as a cardinal. -/
def tupleOrbits {X : Type w} (G : Subgroup (Perm X)) (n : ℕ) : Cardinal.{w} := #(Orb G (Fin n ↪ X))

/-- `M_τ(G)`: the number of orbits of `G` on injective maps `N → X` that `τ` fixes, as a cardinal. -/
def fixedOrbits {X : Type w} {N : Type v} (G : Subgroup (Perm X)) (τ : Perm N) :
    Cardinal.{max v w} := #{ω : Orb G (N ↪ X) // pull τ ω = ω}

theorem tupleOrbits_zero {X : Type w} (G : Subgroup (Perm X)) : tupleOrbits G 0 = 1 := by
  have : Unique (Orb G (Fin 0 ↪ X)) :=
    { default := orb G ⟨Fin.elim0, fun a => a.elim0⟩
      uniq := fun ω => by
        induction ω using Quotient.inductionOn with | _ y => ?_
        exact congrArg _ (Embedding.ext fun a => a.elim0) }
  exact Cardinal.mk_eq_one _

/-- The number of orbits on injective maps from an `n`-element set does not depend on the set. -/
theorem mk_orb_embedding {X : Type w} (G : Subgroup (Perm X)) (A : Type v) [Finite A] :
    #(Orb G (A ↪ X)) = lift.{v} (tupleOrbits G (Nat.card A)) := by
  have h := Cardinal.lift_mk_eq'.2 ⟨pullEquiv (G := G) (Finite.equivFin A)⟩
  rw [tupleOrbits, ← Cardinal.lift_id'.{w, max v w} #(Orb G (A ↪ X)), ← h, Cardinal.lift_umax.{w, v}]

/-- For the identity permutation, `M_τ(G)` is the number of all orbits on injective maps. -/
theorem fixedOrbits_one {X : Type w} {N : Type v} [Finite N] (G : Subgroup (Perm X)) :
    fixedOrbits G (1 : Perm N) = lift.{v} (tupleOrbits G (Nat.card N)) := by
  rw [← mk_orb_embedding]
  exact Cardinal.mk_congr (Equiv.subtypeUnivEquiv fun ω => pull_refl ω)

/-! ### Finite sums and products of cardinals -/

theorem lift_finset_sum {A : Type*} (s : Finset A) (f : A → Cardinal.{w}) :
    lift.{u} (∑ a ∈ s, f a) = ∑ a ∈ s, lift.{u} (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lift_add, ih]

theorem lift_finset_prod {A : Type*} (s : Finset A) (f : A → Cardinal.{w}) :
    lift.{u} (∏ a ∈ s, f a) = ∏ a ∈ s, lift.{u} (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, lift_mul, ih]

theorem sum_eq_of_finite {A : Type u} [h : Fintype A] (f : A → Cardinal.{v}) :
    Cardinal.sum f = lift.{u} (∑ a, f a) := by
  revert f
  refine Fintype.induction_empty_option ?_ ?_ ?_ A (h_fintype := h)
  · intro α β hβ e h f
    let := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp f, ← h]
    exact mk_congr (e.sigmaCongrLeft).symm
  · intro f
    rw [Fintype.univ_pempty, Finset.sum_empty, lift_zero]
    exact mk_eq_zero _
  · intro α hα h f
    have e : (Σ a, (f a).out) ≃ (f none).out ⊕ Σ a : α, (f (some a)).out :=
      { toFun := fun p => match p with
          | ⟨none, x⟩ => Sum.inl x
          | ⟨some a, x⟩ => Sum.inr ⟨a, x⟩
        invFun := Sum.elim (fun x => ⟨none, x⟩) fun p => ⟨some p.1, p.2⟩
        left_inv := by rintro ⟨_ | a, x⟩ <;> rfl
        right_inv := by rintro (x | ⟨a, x⟩) <;> rfl }
    rw [Fintype.sum_option, lift_add, ← h]
    refine (mk_congr e).trans ?_
    rw [mk_sum, mk_out]
    congr 1
    · exact congrFun Cardinal.lift_umax.{v, u} _
    · exact Cardinal.lift_id'.{v, u} _

theorem mk_sigma_finite {A : Type u} [Finite A] {T : A → Type max u w} :
    #(Σ a, T a) = ∑ a, #(T a) := by
  rw [mk_sigma, sum_eq_of_finite, Cardinal.lift_id'.{u, max u w}]

theorem mk_pi_finite {A : Type u} [Finite A] {T : A → Type max u w} :
    #(∀ a, T a) = ∏ a, #(T a) := by
  rw [mk_pi, prod_eq_of_fintype, Cardinal.lift_id'.{u, max u w}]

/-! ### Theorem 1 -/

section Theorem1

variable {I : Type u} [PartialOrder I] [Finite I] {N : Type v} [Finite N] {X : I → Type w}
  [∀ i, Nonempty (X i)] (G : ∀ i, Subgroup (Perm (X i)))

instance finite_setoid : Finite (Setoid N) :=
  Finite.of_injective (fun r : Setoid N => fun a b => r a b) fun _ _ h =>
    Setoid.ext fun a b => iff_of_eq (congrFun (congrFun h a) b)

instance finite_orderHom : Finite (I →o Setoid N) :=
  Finite.of_injective (fun φ : I →o Setoid N => (φ : I → Setoid N)) DFunLike.coe_injective

instance finite_quotient (r : Setoid N) : Finite (Quotient r) := Quotient.finite _

/-- The orbits of all tuples, sorted by type. -/
def allTuplesEquiv : Orb (genWreath G) (N → ∀ i, X i) ≃
    Σ φ : I →o Setoid N, ∀ i (B : Quotient (above φ i)), Orb (G i) (Blocks φ i B ↪ X i) :=
  (Equiv.sigmaFiberEquiv (orbType (G := G) (fun x : N → ∀ i, X i => x) fun _ _ => rfl)).symm.trans
    (Equiv.sigmaCongrRight fun _ =>
      orbitsEquiv _ (fun _ _ h => h) (fun _ _ => rfl) fun x _ => ⟨x, rfl⟩)

/-- The type of an orbit of tuples of distinct points. -/
abbrev embType : Orb (genWreath G) (N ↪ ∀ i, X i) → (I →o Setoid N) :=
  orbType (fun x : N ↪ ∀ i, X i => ⇑x) fun _ _ => rfl

omit [Finite N] in
theorem embType_inf (ω : Orb (genWreath G) (N ↪ ∀ i, X i)) : ⨅ i, embType G ω i = ⊥ := by
  induction ω using Quotient.inductionOn with | _ x => ?_
  exact (injective_iff x).1 x.injective

/-- The orbits of tuples of distinct points of a given type. -/
def embOrbitsEquiv {φ : I →o Setoid N} (h : ⨅ i, φ i = ⊥) :
    {ω : Orb (genWreath G) (N ↪ ∀ i, X i) // embType G ω = φ} ≃
      ∀ i (B : Quotient (above φ i)), Orb (G i) (Blocks φ i B ↪ X i) :=
  orbitsEquiv _ DFunLike.coe_injective (fun _ _ => rfl) fun x hx =>
    ⟨⟨x, (injective_iff x).2 (by rw [hx, h])⟩, rfl⟩

/-- The orbits of tuples of distinct points, sorted by type. -/
def distinctTuplesEquiv : Orb (genWreath G) (N ↪ ∀ i, X i) ≃
    Σ φ : {φ : I →o Setoid N // ⨅ i, φ i = ⊥},
      ∀ i (B : Quotient (above φ.1 i)), Orb (G i) (Blocks φ.1 i B ↪ X i) :=
  (Equiv.sigmaFiberEquiv fun ω => (⟨embType G ω, embType_inf G ω⟩ :
      {φ : I →o Setoid N // ⨅ i, φ i = ⊥})).symm.trans
    (Equiv.sigmaCongrRight fun φ =>
      (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff).trans (embOrbitsEquiv G φ.2))

omit [∀ i, Nonempty (X i)] in
theorem mk_family (φ : I →o Setoid N) :
    #(∀ i (B : Quotient (above φ i)), Orb (G i) (Blocks φ i B ↪ X i)) =
      lift.{max u v} (∏ i, ∏ B : Quotient (above φ i),
        tupleOrbits (G i) (Nat.card (Blocks φ i B))) := by
  rw [mk_pi, prod_eq_of_fintype]
  simp_rw [mk_pi_finite.{v, w}, mk_orb_embedding, lift_finset_prod, lift_lift]

/-- **Theorem 1**, all tuples. The number of orbits of the generalised wreath product on tuples
indexed by a finite set `N` is the sum over all order-preserving maps `φ` from `I` to the partitions
of `N` of `∏ i, ∏ B, F_{|B/π_i|}(G i)`, where `B` runs over the blocks of `π_i⁺`. The sets `X i` may be
infinite and the numbers are cardinals. -/
theorem card_orbits_tuples :
    #(Orb (genWreath G) (N → ∀ i, X i)) =
      lift.{max u v} (∑ φ : I →o Setoid N, ∏ i, ∏ B : Quotient (above φ i),
        tupleOrbits (G i) (Nat.card (Blocks φ i B))) := by
  rw [mk_congr (allTuplesEquiv G), mk_sigma_finite.{max u v, w}, lift_finset_sum]
  exact Finset.sum_congr rfl fun φ _ => mk_family G φ

/-- **Theorem 1**, tuples of distinct points. Only the maps `φ` for which the coarsest common refinement
of all `π_i` is the partition into single points occur. -/
theorem card_orbits_distinct :
    #(Orb (genWreath G) (N ↪ ∀ i, X i)) =
      lift.{max u v} (∑ φ : {φ : I →o Setoid N // ⨅ i, φ i = ⊥},
        ∏ i, ∏ B : Quotient (above φ.1 i), tupleOrbits (G i) (Nat.card (Blocks φ.1 i B))) := by
  rw [mk_congr (distinctTuplesEquiv G), mk_sigma_finite.{max u v, w}, lift_finset_sum]
  exact Finset.sum_congr rfl fun φ _ => mk_family G φ.1

end Theorem1

/-! ### Theorem 2 -/

section Theorem2

/-- The permutation of the blocks of an invariant partition. -/
def quotPerm {N : Type*} (τ : Perm N) (r : Setoid N) (h : ∀ a b, r (τ a) (τ b) ↔ r a b) :
    Perm (Quotient r) :=
  Quotient.congr τ fun a b => (h a b).symm

theorem quotPerm_mk {N : Type*} (τ : Perm N) (r : Setoid N) (h : ∀ a b, r (τ a) (τ b) ↔ r a b)
    (a : N) : quotPerm τ r h (Quotient.mk _ a) = Quotient.mk _ (τ a) := rfl

theorem quotPerm_pow_mk {N : Type*} (τ : Perm N) (r : Setoid N)
    (h : ∀ a b, r (τ a) (τ b) ↔ r a b) (n : ℕ) (a : N) :
    (quotPerm τ r h ^ n) (Quotient.mk _ a) = Quotient.mk _ ((τ ^ n) a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih, quotPerm_mk]

variable {I : Type u} [PartialOrder I] {N : Type v} {X : I → Type w}

/-- All partitions `φ i` are invariant under `τ`. -/
def Invariant (τ : Perm N) (φ : I →o Setoid N) : Prop :=
  ∀ i a b, φ i (τ a) (τ b) ↔ φ i a b

theorem Invariant.above {τ : Perm N} {φ : I →o Setoid N} (h : Invariant τ φ) (i : I) (a b : N) :
    above φ i (τ a) (τ b) ↔ above φ i a b := by
  simp only [above_rel, h _ a b]

/-- The permutation induced by `τ` on the blocks of `π_i⁺`. -/
abbrev blockPerm {τ : Perm N} {φ : I →o Setoid N} (h : Invariant τ φ) (i : I) :
    Perm (Quotient (above φ i)) := quotPerm τ (above φ i) (h.above i)

theorem up_quotPerm {τ : Perm N} {φ : I →o Setoid N} (h : Invariant τ φ) (i : I)
    (b : Quotient (φ i)) : up φ i (quotPerm τ (φ i) (h i) b) = blockPerm h i (up φ i b) := by
  induction b using Quotient.inductionOn with | _ a => ?_
  rfl

variable [Finite N]

/-- `τ_{i,O}` for the cycle `O` of the block `B`: the permutation of `B / π_i` that is induced by
`τ ^ |O|`. -/
def inducedPerm {τ : Perm N} {φ : I →o Setoid N} (h : Invariant τ φ) (i : I)
    (B : Quotient (above φ i)) : Perm (Blocks φ i B) :=
  ret (up_quotPerm h i) B

theorem inducedPerm_mk {τ : Perm N} {φ : I →o Setoid N} (h : Invariant τ φ) (i : I)
    (B : Quotient (above φ i)) (a : N) (ha : up φ i (Quotient.mk _ a) = B) :
    (inducedPerm h i B ⟨Quotient.mk _ a, ha⟩ : Quotient (φ i)) =
      Quotient.mk _ ((τ ^ cycSize (blockPerm h i) B) a) :=
  quotPerm_pow_mk τ (φ i) (h i) _ a

variable [Finite I] [∀ i, Nonempty (X i)] (G : ∀ i, Subgroup (Perm (X i)))

omit [Finite N] in
/-- An orbit that is fixed by `τ` has an invariant type. -/
theorem invariant_of_fixed {τ : Perm N} {ω : Orb (genWreath G) (N ↪ ∀ i, X i)}
    (h : pull τ ω = ω) : Invariant τ (embType G ω) := by
  intro i a b
  have : embType G (pull τ ω) i a b ↔ embType G ω i a b := by rw [h]
  rw [← this]
  induction ω using Quotient.inductionOn with | _ x => ?_
  exact Iff.rfl

omit [Finite N] in
/-- The orbits of type `φ` that are fixed by `τ`, in terms of the families of orbits. -/
theorem fixed_iff {τ : Perm N} {φ : I →o Setoid N} (hφ : Invariant τ φ) (h : ⨅ i, φ i = ⊥)
    (ω : {ω : Orb (genWreath G) (N ↪ ∀ i, X i) // embType G ω = φ}) :
    pull τ ω.1 = ω.1 ↔ ∀ i, Consistent (G i) (up_quotPerm hφ i) (embOrbitsEquiv G h ω i) := by
  obtain ⟨ω, hω⟩ := ω
  induction ω using Quotient.inductionOn with | _ x => ?_
  have hx : typeOf (τ.toEmbedding.trans x) = φ := by
    ext i a b
    rw [← hφ i a b, ← show typeOf x = φ from hω]
    exact Iff.rfl
  have key : ∀ i B, embOrbitsEquiv G h ⟨orb _ (τ.toEmbedding.trans x), hx⟩ i B =
      pull (shift (up_quotPerm hφ i) 1 (B := B) (B' := blockPerm hφ i B) rfl)
        (embOrbitsEquiv G h ⟨orb _ x, hω⟩ i (blockPerm hφ i B)) := by
    intro i B
    refine (orbLoc_mk _ _ _ hx i B).trans ?_
    refine Eq.trans ?_ (congrArg _ (orbLoc_mk (G := G) _ _ x hω i (blockPerm hφ i B))).symm
    refine congrArg (orb (G i)) ?_
    ext ⟨b, hb⟩
    induction b using Quotient.inductionOn with | _ a => ?_
    rfl
  constructor
  · intro hf i B
    have e : (⟨orb _ (τ.toEmbedding.trans x), hx⟩ :
        {ω : Orb (genWreath G) (N ↪ ∀ i, X i) // embType G ω = φ}) = ⟨orb _ x, hω⟩ :=
      Subtype.ext hf
    exact (key i B).symm.trans (by rw [e])
  · intro hc
    have : (⟨orb _ (τ.toEmbedding.trans x), hx⟩ :
        {ω : Orb (genWreath G) (N ↪ ∀ i, X i) // embType G ω = φ}) = ⟨orb _ x, hω⟩ :=
      (embOrbitsEquiv G h).injective (funext fun i => funext fun B => (key i B).trans (hc i B))
    exact congrArg Subtype.val this

/-- The maps `φ` that occur in Theorem 2. -/
abbrev InvariantMaps (I : Type u) [PartialOrder I] (τ : Perm N) :=
  {φ : I →o Setoid N // Invariant τ φ ∧ ⨅ i, φ i = ⊥}

/-- The orbits on tuples of distinct points that are fixed by `τ`. -/
def fixedOrbitsEquiv (τ : Perm N)
    (rep : ∀ (φ : InvariantMaps I τ) (i : I), Cyc (blockPerm φ.2.1 i) → Quotient (above φ.1 i))
    (hrep : ∀ φ i O, Quotient.mk _ (rep φ i O) = O) :
    {ω : Orb (genWreath G) (N ↪ ∀ i, X i) // pull τ ω = ω} ≃
      Σ φ : InvariantMaps I τ, ∀ i (O : Cyc (blockPerm φ.2.1 i)),
        {ω : Orb (G i) (Blocks φ.1 i (rep φ i O) ↪ X i) //
          pull (inducedPerm φ.2.1 i (rep φ i O)) ω = ω} :=
  (Equiv.sigmaFiberEquiv fun ω : {ω : Orb (genWreath G) (N ↪ ∀ i, X i) // pull τ ω = ω} =>
      (⟨embType G ω.1, invariant_of_fixed G ω.2, embType_inf G ω.1⟩ :
        InvariantMaps I τ)).symm.trans
    (Equiv.sigmaCongrRight fun φ =>
      Equiv.trans
        { toFun := fun ω => ⟨⟨ω.1.1, congrArg Subtype.val ω.2⟩, ω.1.2⟩
          invFun := fun ω => ⟨⟨ω.1.1, ω.2⟩, Subtype.ext ω.1.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
        (((embOrbitsEquiv G φ.2.2).subtypeEquiv fun ω => fixed_iff G φ.2.1 φ.2.2 ω).trans
          (Equiv.subtypePiEquivPi.trans
            (Equiv.piCongrRight fun i =>
              consistentEquiv (up_quotPerm φ.2.1 i) (rep φ i) (hrep φ i)))))

/-- **Theorem 2.** The number of orbits of the generalised wreath product on injective maps
`N → ∏ i, X i` that are fixed by a permutation `τ` of the finite set `N`. The sum runs over the
order-preserving maps `φ` from `I` to the `τ`-invariant partitions of `N` for which the coarsest common
refinement of all `π_i` is the partition into single points. The last product runs over the cycles `O`
of `τ` on the blocks of `π_i⁺`; `rep φ i O` is an arbitrary block on `O`, and `inducedPerm` is the
permutation of `B / π_i` induced by `τ ^ |O|`. -/
theorem card_fixed_orbits (τ : Perm N)
    (rep : ∀ (φ : InvariantMaps I τ) (i : I), Cyc (blockPerm φ.2.1 i) → Quotient (above φ.1 i))
    (hrep : ∀ φ i O, Quotient.mk _ (rep φ i O) = O) :
    fixedOrbits (genWreath G) τ =
      lift.{u} (∑ φ : InvariantMaps I τ, ∏ i, ∏ O : Cyc (blockPerm φ.2.1 i),
        fixedOrbits (G i) (inducedPerm φ.2.1 i (rep φ i O))) := by
  rw [fixedOrbits, mk_congr (fixedOrbitsEquiv G τ rep hrep), mk_sigma_finite.{max u v, w},
    lift_finset_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  rw [mk_pi, prod_eq_of_fintype]
  simp_rw [mk_pi_finite.{v, w}]
  rfl

end Theorem2

/-! ### Oligomorphic groups -/

/-- `G` has finitely many orbits on `X ^ n` for every `n`. -/
def IsOligomorphic {X : Type*} (G : Subgroup (Perm X)) : Prop := ∀ n : ℕ, Finite (Orb G (Fin n → X))

/-- `F_n(G)` as a natural number. -/
def tupleCount {X : Type*} (G : Subgroup (Perm X)) (n : ℕ) : ℕ := Nat.card (Orb G (Fin n ↪ X))

/-- `M_τ(G)` as a natural number. -/
def fixedCount {X N : Type*} (G : Subgroup (Perm X)) (τ : Perm N) : ℕ :=
  Nat.card {ω : Orb G (N ↪ X) // pull τ ω = ω}

theorem toNat_tupleOrbits {X : Type*} (G : Subgroup (Perm X)) (n : ℕ) :
    toNat (tupleOrbits G n) = tupleCount G n := rfl

theorem toNat_fixedOrbits {X N : Type*} (G : Subgroup (Perm X)) (τ : Perm N) :
    toNat (fixedOrbits G τ) = fixedCount G τ := rfl

theorem IsOligomorphic.finite_embedding {X : Type*} {G : Subgroup (Perm X)} (h : IsOligomorphic G)
    (A : Type*) [Finite A] : Finite (Orb G (A ↪ X)) := by
  have := h (Nat.card A)
  have h1 : Finite (Orb G (Fin (Nat.card A) ↪ X)) := by
    refine Finite.of_injective (β := Orb G (Fin (Nat.card A) → X))
      (Quotient.map (fun u => ⇑u) (by rintro _ u ⟨g, rfl⟩; exact ⟨g, rfl⟩)) fun ω ω' e => ?_
    induction ω using Quotient.inductionOn with | _ u => ?_
    induction ω' using Quotient.inductionOn with | _ u' => ?_
    obtain ⟨g, hg⟩ := orb_eq.1 e
    exact orb_eq.2 ⟨g, DFunLike.coe_injective hg⟩
  exact Finite.of_equiv _ (pullEquiv (G := G) (Finite.equivFin A))

/-- Permutation groups on finite sets are oligomorphic. -/
theorem isOligomorphic_of_finite {X : Type*} [Finite X] (G : Subgroup (Perm X)) :
    IsOligomorphic G := fun _ => Quotient.finite _

section Oligomorphic

variable {I : Type*} [PartialOrder I] [Finite I] {N : Type*} [Finite N] {X : I → Type*}
  [∀ i, Nonempty (X i)] {G : ∀ i, Subgroup (Perm (X i))}

/-- A generalised wreath product of oligomorphic groups is oligomorphic. -/
theorem isOligomorphic_genWreath (h : ∀ i, IsOligomorphic (G i)) :
    IsOligomorphic (genWreath G) := by
  intro n
  have : ∀ (φ : I →o Setoid (Fin n)) i (B : Quotient (above φ i)),
      Finite (Orb (G i) (Blocks φ i B ↪ X i)) := fun φ i B => (h i).finite_embedding _
  exact Finite.of_equiv _ (allTuplesEquiv G).symm

omit [PartialOrder I] [Finite I] [∀ i, Nonempty (X i)] in
theorem natCard_orb_embedding (H : Subgroup (Perm (∀ i, X i))) :
    Nat.card (Orb H (N ↪ ∀ i, X i)) = tupleCount H (Nat.card N) :=
  (Nat.card_congr (pullEquiv (Finite.equivFin N))).symm

/-- **Theorem 1** for oligomorphic factors, all tuples, as an equation of natural numbers. -/
theorem natCard_orbits_tuples (h : ∀ i, IsOligomorphic (G i)) :
    Nat.card (Orb (genWreath G) (N → ∀ i, X i)) =
      ∑ φ : I →o Setoid N, ∏ i, ∏ B : Quotient (above φ i),
        tupleCount (G i) (Nat.card (Blocks φ i B)) := by
  have : ∀ (φ : I →o Setoid N) i (B : Quotient (above φ i)),
      Finite (Orb (G i) (Blocks φ i B ↪ X i)) := fun φ i B => (h i).finite_embedding _
  rw [Nat.card_congr (allTuplesEquiv G), Nat.card_sigma]
  simp_rw [Nat.card_pi]
  refine Finset.sum_congr rfl fun φ _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun B _ => ?_
  exact (Nat.card_congr (pullEquiv (Finite.equivFin _))).symm

/-- **Theorem 1** for oligomorphic factors, tuples of distinct points. -/
theorem tupleCount_genWreath (h : ∀ i, IsOligomorphic (G i)) :
    tupleCount (genWreath G) (Nat.card N) =
      ∑ φ : {φ : I →o Setoid N // ⨅ i, φ i = ⊥}, ∏ i, ∏ B : Quotient (above φ.1 i),
        tupleCount (G i) (Nat.card (Blocks φ.1 i B)) := by
  have : ∀ (φ : I →o Setoid N) i (B : Quotient (above φ i)),
      Finite (Orb (G i) (Blocks φ i B ↪ X i)) := fun φ i B => (h i).finite_embedding _
  rw [← natCard_orb_embedding, Nat.card_congr (distinctTuplesEquiv G), Nat.card_sigma]
  simp_rw [Nat.card_pi]
  refine Finset.sum_congr rfl fun φ _ => Finset.prod_congr rfl fun i _ =>
    Finset.prod_congr rfl fun B _ => ?_
  exact (Nat.card_congr (pullEquiv (Finite.equivFin _))).symm

/-- **Theorem 2** for oligomorphic factors, as an equation of natural numbers. -/
theorem fixedCount_genWreath (h : ∀ i, IsOligomorphic (G i)) (τ : Perm N)
    (rep : ∀ (φ : InvariantMaps I τ) (i : I), Cyc (blockPerm φ.2.1 i) → Quotient (above φ.1 i))
    (hrep : ∀ φ i O, Quotient.mk _ (rep φ i O) = O) :
    fixedCount (genWreath G) τ =
      ∑ φ : InvariantMaps I τ, ∏ i, ∏ O : Cyc (blockPerm φ.2.1 i),
        fixedCount (G i) (inducedPerm φ.2.1 i (rep φ i O)) := by
  have : ∀ (φ : I →o Setoid N) i (B : Quotient (above φ i)),
      Finite (Orb (G i) (Blocks φ i B ↪ X i)) := fun φ i B => (h i).finite_embedding _
  rw [fixedCount, Nat.card_congr (fixedOrbitsEquiv G τ rep hrep), Nat.card_sigma]
  simp_rw [Nat.card_pi]
  rfl

end Oligomorphic

end WreathCycleIndex
