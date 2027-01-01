import Conjectures.InnerAutomorphismsNotClosed.ConvBasis
import Conjectures.InnerAutomorphismsNotClosed.FreeProduct
import Mathlib.Basic.Countable.Basic
import Mathlib.Topology.Algebra.Group.Basic

/-!
# The profinite completion `E` of `J`

`EE p` is the inverse limit `E` of the groups `J / J'` with `J' ∈ 𝒥`, defined as the closure of `J` in
the product of these groups, and `je : J → E` is the canonical map.

* `exists_extension_hom` is (3.1).
* `exists_basis_closure`: the closure in `E` of a subgroup `K ≤ J` that is a free group and contains a
  member of `𝒥` as a subgroup of `p`-power type is a free pro-`p` group of finite rank.  For `K = F`
  this says that `F̄` is a free pro-`p` group.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms

variable (p : ℕ) [hp : Fact p.Prime]

/-- The finite discrete group `J / J'`. -/
def JQuot (A : JIdx p) : Type := JJ p ⧸ A.K

instance (A : JIdx p) : Group (JQuot p A) := inferInstanceAs (Group (JJ p ⧸ A.K))
instance (A : JIdx p) : Finite (JQuot p A) := inferInstanceAs (Finite (JJ p ⧸ A.K))
instance (A : JIdx p) : TopologicalSpace (JQuot p A) := ⊥
instance (A : JIdx p) : DiscreteTopology (JQuot p A) := ⟨rfl⟩

/-- The diagonal map. -/
def diagJ : JJ p →* ∀ A : JIdx p, JQuot p A := MonoidHom.pi fun A => QuotientGroup.mk' A.K

/-- The profinite group `E`. -/
def EE : Type := (diagJ p).range.topologicalClosure

noncomputable instance : Group (EE p) := inferInstanceAs (Group (diagJ p).range.topologicalClosure)
instance : TopologicalSpace (EE p) :=
  inferInstanceAs (TopologicalSpace (diagJ p).range.topologicalClosure)
instance : Profin (∀ A : JIdx p, JQuot p A) := {}
instance : Profin (EE p) := Profin.of_isClosed (Subgroup.isClosed_topologicalClosure (diagJ p).range)

/-- The canonical map `J → E`. -/
noncomputable def je : JJ p →* EE p :=
  (diagJ p).codRestrict _ fun g => Subgroup.le_topologicalClosure _ ⟨g, rfl⟩

variable {p}

/-- The projection `E → J / J'`. -/
noncomputable def prE (A : JIdx p) : EE p →ₜ* JQuot p A where
  toMonoidHom := (Pi.evalMonoidHom _ A).comp (diagJ p).range.topologicalClosure.subtype
  continuous_toFun := (continuous_apply A).comp continuous_subtype_val

theorem prE_je (A : JIdx p) (g : JJ p) : prE A (je p g) = (QuotientGroup.mk g : JJ p ⧸ A.K) := rfl

theorem prE_je_eq_one (A : JIdx p) (g : JJ p) : prE A (je p g) = 1 ↔ g ∈ A.K := by
  rw [prE_je]; exact QuotientGroup.eq_one_iff g

theorem dense_je : Dense (Set.range (je p)) := by
  refine fun x => (closure_subtype (p := (· ∈ (diagJ p).range.topologicalClosure))).2 ?_
  have h3 : (Subtype.val '' Set.range (je p) : Set (∀ A : JIdx p, JQuot p A)) = (diagJ p).range := by
    ext y; constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩; exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩
  exact h3 ▸ x.2

theorem prE_eq_one_of_le {A B : JIdx p} (h : A.K ≤ B.K) {e : EE p} (he : prE A e = 1) :
    prE B e = 1 := by
  have h2 : (fun e : EE p => prE B e) =
      fun e => QuotientGroup.map A.K B.K (MonoidHom.id _) h (prE A e) := by
    refine Continuous.ext_on dense_je (prE B).continuous_toFun
      ((continuous_of_discreteTopology (α := JQuot p A)).comp (prE A).continuous_toFun) ?_
    rintro _ ⟨g, rfl⟩; rfl
  exact (congrFun h2 e).trans ((congrArg _ he).trans (map_one _))

/-- The kernels of the projections are a basis of neighbourhoods of 1. -/
theorem exists_prE_subset {W : Set (EE p)} (hW : W ∈ 𝓝 1) :
    ∃ A : JIdx p, ∀ e : EE p, prE A e = 1 → e ∈ W := by
  obtain ⟨O, hO, hOW⟩ := (mem_nhds_induced _ _ _).1 hW
  rw [nhds_pi, mem_pi'] at hO
  obtain ⟨s, t, ht, hst⟩ := hO
  obtain ⟨A, hA⟩ := JIdx.exists_le s
  refine ⟨A, fun e he => hOW (hst fun B hB => ?_)⟩
  have h3 : e.1 B = 1 := prE_eq_one_of_le (hA B hB) he
  rw [h3]; exact mem_of_mem_nhds (ht B)

theorem isOpen_prE (A : JIdx p) : IsOpen ((prE A).toMonoidHom.ker : Set (EE p)) :=
  (isOpen_discrete ({1} : Set (JQuot p A))).preimage (prE A).continuous_toFun

theorem exists_je_eq (A : JIdx p) (e : EE p) : ∃ g, prE A (je p g) = prE A e := by
  have h1 : IsOpen {x | prE A x = prE A e} :=
    (isOpen_discrete ({prE A e} : Set (JQuot p A))).preimage (prE A).continuous_toFun
  obtain ⟨_, h2, g, rfl⟩ := dense_je.inter_open_nonempty _ h1 ⟨e, rfl⟩
  exact ⟨g, h2⟩

/-- **(3.1)** If `β` is a homomorphism from `J` to a finite group such that `ker β ≤ F` and `β(F)` is
a `p`-group, then `β` extends to a continuous homomorphism on `E`. -/
theorem exists_extension_hom {Q : Type} [Group Q] [Finite Q] [TopologicalSpace Q]
    (β : JJ p →* Q) (h : β.ker ≤ FJ p) (hp : ∀ g ∈ FJ p, ∃ k : ℕ, β g ^ p ^ k = 1) :
    ∃ b : EE p →ₜ* Q, ∀ g, b (je p g) = β g := by
  let A := JIdx.ofHom β h hp
  let ψ : JQuot p A →* Q := QuotientGroup.kerLift β
  exact ⟨⟨ψ.comp (prE A).toMonoidHom,
    (continuous_of_discreteTopology (f := ψ)).comp (prE A).continuous_toFun⟩, fun g => rfl⟩

/-! ### Countability -/

/-- A finitely generated group has only countably many subgroups of finite index. -/
theorem countable_finiteIndex (G : Type) [Group G] [Group.FG G] :
    Countable {K : Subgroup G // K.FiniteIndex} := by
  classical
  obtain ⟨-, S, -, hS⟩ := Group.fg_iff'.1 (inferInstance : Group.FG G)
  have key : ∀ K : {K : Subgroup G // K.FiniteIndex},
      ∃ c : Σ n : ℕ, (S → Equiv.Perm (Fin n)) × Fin n, ∃ φ : G →* Equiv.Perm (Fin c.1),
        (∀ s : S, φ s = c.2.1 s) ∧ ∀ g, g ∈ K.1 ↔ φ g c.2.2 = c.2.2 := by
    rintro ⟨K, hK⟩
    have hf : Finite (G ⧸ K) := inferInstance
    let e := Finite.equivFin (G ⧸ K)
    let φ : G →* Equiv.Perm (Fin (Nat.card (G ⧸ K))) :=
      e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ K))
    have h1 : ∀ g x, φ g (e x) = e (g • x) := fun g x => by
      change e (g • e.symm (e x)) = _
      rw [e.symm_apply_apply]
    refine ⟨⟨_, fun s => φ s, e ((1 : G) : G ⧸ K)⟩, φ, fun _ => rfl, fun g => ?_⟩
    change g ∈ K ↔ φ g (e ((1 : G) : G ⧸ K)) = e ((1 : G) : G ⧸ K)
    rw [h1, e.injective.eq_iff]
    change _ ↔ ((g * 1 : G) : G ⧸ K) = ((1 : G) : G ⧸ K)
    rw [mul_one, eq_comm, QuotientGroup.eq, inv_one, one_mul]
  choose c φ hφ hc using key
  refine Function.Injective.countable (f := c) fun K L h => Subtype.ext (Subgroup.ext fun g => ?_)
  rw [hc, hc]
  have h2 : ∀ (a b : Σ n : ℕ, (S → Equiv.Perm (Fin n)) × Fin n) (φ : G →* Equiv.Perm (Fin a.1))
      (ψ : G →* Equiv.Perm (Fin b.1)), a = b → (∀ s : S, φ s = a.2.1 s) → (∀ s : S, ψ s = b.2.1 s) →
      (φ g a.2.2 = a.2.2 ↔ ψ g b.2.2 = b.2.2) := by
    rintro a _ φ ψ rfl h3 h4
    have : φ = ψ := MonoidHom.eq_of_eqOn_dense hS fun s hs => (h3 ⟨s, hs⟩).trans (h4 ⟨s, hs⟩).symm
    rw [this]
  exact h2 _ _ _ _ h (hφ K) (hφ L)

instance : Countable (JIdx p) := by
  have := countable_finiteIndex (JJ p)
  exact Function.Injective.countable
    (f := fun A : JIdx p => (⟨A.K, A.finite⟩ : {K : Subgroup (JJ p) // K.FiniteIndex}))
    fun A B h => JIdx.ext' (congrArg Subtype.val h)

instance (A : JIdx p) : SecondCountableTopology (JQuot p A) := inferInstance
instance : SecondCountableTopology (EE p) := IsInducing.subtypeVal.secondCountableTopology

/-! ### Closures of free subgroups -/

/-- The closure in `E` of a subgroup of `J`. -/
noncomputable def clJ (K : Subgroup (JJ p)) : Subgroup (EE p) := (K.map (je p)).topologicalClosure

theorem isClosed_clJ (K : Subgroup (JJ p)) : IsClosed (clJ K : Set (EE p)) :=
  Subgroup.isClosed_topologicalClosure _

theorem je_mem_clJ {K : Subgroup (JJ p)} {g : JJ p} (h : g ∈ K) : je p g ∈ clJ K :=
  Subgroup.le_topologicalClosure _ ⟨g, h, rfl⟩

theorem clJ_mono {K L : Subgroup (JJ p)} (h : K ≤ L) : clJ K ≤ clJ L :=
  Subgroup.topologicalClosure_mono (Subgroup.map_mono h)

/-- Every element of the closure of `K` agrees with an element of `K` modulo `J'`. -/
theorem exists_mem_of_mem_clJ {K : Subgroup (JJ p)} {e : EE p} (he : e ∈ clJ K) (A : JIdx p) :
    ∃ g ∈ K, prE A (je p g) = prE A e := by
  have h1 : IsOpen {x | prE A x = prE A e} :=
    (isOpen_discrete ({prE A e} : Set (JQuot p A))).preimage (prE A).continuous_toFun
  obtain ⟨_, h2, g, hg, rfl⟩ := mem_closure_iff.1 he _ h1 rfl
  exact ⟨g, hg, h2⟩

/-- Membership in the closure of `K`. -/
theorem mem_clJ_iff {K : Subgroup (JJ p)} {e : EE p} :
    e ∈ clJ K ↔ ∀ A : JIdx p, ∃ g ∈ K, prE A (je p g) = prE A e := by
  refine ⟨fun h A => exists_mem_of_mem_clJ h A, fun h => mem_closure_iff_nhds.2 fun W hW => ?_⟩
  have hW' : (fun x => e * x) ⁻¹' W ∈ 𝓝 (1 : EE p) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨A, hA⟩ := exists_prE_subset hW'
  obtain ⟨g, hg, h1⟩ := h A
  refine ⟨je p g, ?_, g, hg, rfl⟩
  have h2 : e⁻¹ * je p g ∈ (fun x => e * x) ⁻¹' W := hA _ (by rw [map_mul, map_inv, h1, inv_mul_cancel])
  simpa using h2

/-- If `K` contains a member of `𝒥`, then the closure of `K` is open. -/
theorem isOpen_clJ {K : Subgroup (JJ p)} (A : JIdx p) (h : A.K ≤ K) : IsOpen (clJ K : Set (EE p)) := by
  refine Subgroup.isOpen_mono (H₁ := (prE A).toMonoidHom.ker) (fun e he => ?_) (isOpen_prE A)
  have h1 := dense_je.open_subset_closure_inter (isOpen_prE A) he
  refine closure_mono ?_ h1
  rintro _ ⟨h2, g, rfl⟩
  exact ⟨g, h ((prE_je_eq_one A g).1 h2), rfl⟩

/-- The closure of a subgroup `K` that is a free group and contains a member `A` of `𝒥` is a free
pro-`p` group of finite rank, if all elements of `K` have a power of `p`-power order in `A`. -/
theorem exists_basis_closure {K : Subgroup (JJ p)} (hK : IsFreeGroup K) (A : JIdx p) (hA : A.K ≤ K)
    (hpow : ∀ g ∈ K, ∃ k : ℕ, g ^ p ^ k ∈ A.K) (hne : K ≠ ⊥) :
    ∃ (m : ℕ) (x : Fin (m + 1) → clJ K), IsFreeProP p x := by
  classical
  have : K.FiniteIndex := Subgroup.finiteIndex_of_le hA
  have hfg : Group.FG K := (Group.fg_iff_subgroup_fg _).2
    (Subgroup.fg_of_index_ne_zero _)
  have hgen := finite_generators K
  let X := IsFreeGroup.Generators K
  have hX : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    refine hne ((Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_)
    have h1 : MonoidHom.id K = 1 := IsFreeGroup.ext_hom fun a => (h.false a).elim
    exact congrArg Subtype.val (DFunLike.congr_fun h1 ⟨g, hg⟩)
  let b : X → clJ K := fun a => ⟨je p (IsFreeGroup.of a : K), je_mem_clJ (IsFreeGroup.of a : K).2⟩
  have : Profin (clJ K) := Profin.of_isClosed (isClosed_clJ K)
  have hproP : ProP p (clJ K) := by
    refine ProP.of_basis fun W hW h1 => ?_
    obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 hW
    have h1O : (1 : EE p) ∈ O := by rw [← hOW] at h1; exact h1
    obtain ⟨B, hB⟩ := exists_prE_subset (hO.mem_nhds h1O)
    refine ⟨(prE B).toMonoidHom.ker.comap (clJ K).subtype, fun e he => ?_, fun e => ?_⟩
    · rw [← hOW]; exact hB _ he
    · obtain ⟨g, hg, h2⟩ := exists_mem_of_mem_clJ e.2 B
      obtain ⟨k, hk⟩ := hpow g hg
      obtain ⟨l, hl⟩ := B.pow _ (A.le hk)
      refine ⟨k + l, ?_⟩
      change prE B ((e : EE p) ^ p ^ (k + l)) = 1
      rw [map_pow, ← h2, ← map_pow, ← map_pow, prE_je_eq_one, pow_add, pow_mul]
      exact hl
  have hb : IsFreeProP p b := by
    refine IsFreeProP.of_finite hproP (fun T hT h1 => ?_) fun P _ _ _ _ hP f => ?_
    · -- generation
      have h2 : ∀ g : K, je p g ∈ T.map (clJ K).subtype := by
        intro g
        have h3 : (⊤ : Subgroup K) ≤ (T.map (clJ K).subtype).comap ((je p).comp K.subtype) := by
          have h4 : Subgroup.closure (Set.range (IsFreeGroup.of : X → K)) = ⊤ := by
            refine (Subgroup.eq_top_iff' _).2 fun g => ?_
            let S := Subgroup.closure (Set.range (IsFreeGroup.of : X → K))
            let φ : K →* S := IsFreeGroup.lift fun a => ⟨IsFreeGroup.of a,
              Subgroup.subset_closure ⟨a, rfl⟩⟩
            have h5 : S.subtype.comp φ = MonoidHom.id K := IsFreeGroup.ext_hom fun a => by
              change ((φ (IsFreeGroup.of a) : S) : K) = _
              rw [IsFreeGroup.lift_of]; rfl
            have h6 : ((φ g : S) : K) = g := DFunLike.congr_fun h5 g
            rw [← h6]; exact (φ g).2
          rw [← h4, Subgroup.closure_le]
          rintro _ ⟨a, rfl⟩
          exact ⟨_, h1 a, rfl⟩
        exact h3 (Subgroup.mem_top g)
      have h3 : clJ K ≤ T.map (clJ K).subtype := by
        refine Subgroup.topologicalClosure_minimal _ ?_
          ((isClosed_clJ K).isClosedEmbedding_subtypeVal.isClosedMap _ hT)
        rintro _ ⟨g, hg, rfl⟩
        exact h2 ⟨g, hg⟩
      refine (Subgroup.eq_top_iff' _).2 fun e => ?_
      obtain ⟨t, ht, h4⟩ := h3 e.2
      have : t = e := Subtype.val_injective h4
      exact this ▸ ht
    · -- extension of homomorphisms to finite `p`-groups
      let φ : K →* P := IsFreeGroup.lift f
      obtain ⟨B, -, hB⟩ := A.exists_le_ker hA hP φ
      let q : K →* JQuot p B := (QuotientGroup.mk' B.K).comp K.subtype
      let g : q.range →* P := q.rangeRestrict.liftOfSurjective q.rangeRestrict_surjective ⟨φ, by
        intro u hu
        rw [MonoidHom.ker_rangeRestrict, MonoidHom.mem_ker] at hu
        exact hB u ((QuotientGroup.eq_one_iff _).1 hu) u.2⟩
      have hg : ∀ u : K, g (q.rangeRestrict u) = φ u := fun u =>
        MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
      let r : clJ K →* q.range := ((prE B).toMonoidHom.comp (clJ K).subtype).codRestrict q.range
        fun e => by
          obtain ⟨g, hg, h2⟩ := exists_mem_of_mem_clJ e.2 B
          exact ⟨⟨g, hg⟩, h2⟩
      have hr : Continuous r := Continuous.subtype_mk
        ((prE B).continuous_toFun.comp continuous_subtype_val) _
      refine ⟨⟨g.comp r, (continuous_of_discreteTopology (f := g)).comp hr⟩, fun a => ?_⟩
      have h1 : r (b a) = q.rangeRestrict (IsFreeGroup.of a) := rfl
      change g (r (b a)) = f a
      rw [h1, hg]
      exact IsFreeGroup.lift_of f a
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.card_pos (α := X)).ne'
  exact ⟨m, _, hb.reindex ((Finite.equivFin X).trans (finCongr hm)).symm⟩

end InnerAutomorphismsNotClosed
