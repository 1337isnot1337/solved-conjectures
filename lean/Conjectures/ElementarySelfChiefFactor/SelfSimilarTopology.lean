import Conjectures.ElementarySelfChiefFactor.SelfSimilar

/-!
# Lemma 2: the self-similar group `H`

`Good A` says that the group `A` of permutations of `Ω` has a topology for which it is an elementary and
topologically perfect group and `W`, with the product topology, is an open subgroup.  The file proves that
`H₀` is good, that `Θ(A)` is good if `A` is, and that the union `H` of the groups `H n` is good.  Since
`Θ(H) = H`, the group `H` is isomorphic to `N(H) ⋊ Q` as a topological group (`lemma_2`).
-/

namespace ElementarySelfChiefFactor

open Set Topology Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup
open Equiv (Perm)

universe u

variable {B : Type u} [Group B] {Λ 𝕃 : Type} [LinearOrder Λ] [LinearOrder 𝕃] [Nonempty 𝕃] {D₀ : Base B}

section Base

variable {A : Subgroup (Perm (Om 𝕃 D₀))} (hA : H0 𝕃 D₀ ≤ A)

/-- The data of the wreath power `N(A)`: the group `A` acts on `Ω`, the base point is 0 and the compact open
subgroup is `W`. -/
@[reducible] noncomputable def DA : Base A where
  Z := Om 𝕃 D₀
  trans := ⟨fun z z' => by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (NN 𝕃 D₀) z z'
    exact ⟨⟨perm₀ D₀ g, hA ⟨g, rfl⟩⟩, hg⟩⟩
  o := 0
  U := (W0 𝕃 D₀).subgroupOf A
  fix _ h := fix_W0 D₀ h

/-- The inclusion `W → A`. -/
noncomputable def kA : NN.Wt 𝕃 D₀ →* A :=
  ((perm₀ D₀).comp (NN.kap 𝕃 D₀)).codRestrict A fun _ => hA ⟨_, rfl⟩

omit [Nonempty 𝕃] in
theorem mem_range_kA {a : A} : a ∈ range (kA hA) ↔ (a : Perm (Om 𝕃 D₀)) ∈ W0 𝕃 D₀ := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.2, rfl⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨⟨g, hg⟩, Subtype.ext h⟩

/-! ### Comparison with the wreath power of the group of all permutations -/

/-- The identity map on functions of finite support. -/
def cOm : Om Λ (DA hA) ≃ Om Λ (DT 𝕃 D₀) := ⟨fun z => ⟨z.val, z.fin⟩, fun z => ⟨z.val, z.fin⟩, fun _ => rfl, fun _ => rfl⟩

/-- The identity map on indices. -/
def cIdx : Idx Λ (DA hA) ≃ Idx Λ (DT 𝕃 D₀) :=
  ⟨fun i => ⟨i.lev, cOm hA i.s, i.eq_o⟩, fun i => ⟨i.lev, (cOm hA).symm i.s, i.eq_o⟩, fun _ => rfl, fun _ => rfl⟩

/-- The inclusion of `N(A)` in the wreath power of the group of all permutations. -/
noncomputable def cN : NN Λ (DA hA) →* NN Λ (DT 𝕃 D₀) where
  toFun g := ⟨fun i => (g ((cIdx hA).symm i) : Perm (Om 𝕃 D₀)),
    g.fin.preimage (cIdx hA).symm.injective.injOn⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem cN_apply (g : NN Λ (DA hA)) (i : Idx Λ (DA hA)) :
    cN hA g (cIdx hA i) = (g i : Perm (Om 𝕃 D₀)) := rfl

theorem cN_injective : Function.Injective (cN hA : NN Λ (DA hA) →* _) := fun g h hgh =>
  NN.ext fun i => Subtype.ext (by rw [← cN_apply, hgh, cN_apply])

theorem exists_cN {x : NN Λ (DT 𝕃 D₀)} (hx : ∀ i, x i ∈ A) : ∃ g, cN hA g = x :=
  ⟨⟨fun i => ⟨x (cIdx hA i), hx _⟩, x.fin.preimage (cIdx hA).injective.injOn⟩, rfl⟩

variable (c : Λ ×ₗ 𝕃 ≃o 𝕃) {Q : Type} [Group Q] (τ : Q →* (Λ ≃o Λ))

/-- The inclusion of `N(A) ⋊ Q`. -/
noncomputable def cH : HH (DA hA) τ →* HH (DT 𝕃 D₀) τ :=
  SemidirectProduct.map (cN hA) (MonoidHom.id Q) fun _ => rfl

/-- The action of `N(A) ⋊ Q` on `Ω`. -/
noncomputable def fH : HH (DA hA) τ →* Perm (Om 𝕃 D₀) := (permH c τ).comp (cH hA τ)

theorem fH_injective {τ : Q →* (Λ ≃o Λ)} (hτ : Function.Injective τ) : Function.Injective (fH hA c τ) := by
  refine (permH_injective c hτ).comp fun x y h => SemidirectProduct.ext ?_ ?_
  · exact cN_injective hA (congrArg (fun y : HH (DT 𝕃 D₀) τ => y.left) h)
  · exact congrArg (fun y : HH (DT 𝕃 D₀) τ => y.right) h

theorem range_fH : (fH hA c τ).range = Θ c τ A := by
  ext σ
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨cH hA τ x, fun i => (x.left ((cIdx hA).symm i)).2, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨g, hg⟩ := exists_cN hA hx
    exact ⟨⟨g, x.right⟩, congrArg (permH c τ) (SemidirectProduct.ext hg rfl)⟩

/-! ### Lemma 1 with topologies -/

theorem lab_mem {g : NN 𝕃 D₀} (hg : g ∈ NN.wU 𝕃 D₀) (i : Idx Λ (DT 𝕃 D₀)) : lab c g i ∈ NN.wU 𝕃 D₀ :=
  fun _ => hg _

/-- The element of `W ≤ N(A)` that corresponds to an element of `W ≤ H₀`. -/
noncomputable def sW (w : NN.Wt 𝕃 D₀) : NN.Wt Λ (DA hA) :=
  ⟨⟨fun i => kA hA ⟨lab c (NN.kap 𝕃 D₀ w) (cIdx hA i), lab_mem c w.2 _⟩, by
    convert Set.finite_empty
    refine eq_empty_of_forall_notMem fun i hi => hi ?_
    exact ⟨_, lab_mem c w.2 _, rfl⟩⟩, fun i => ⟨_, lab_mem c w.2 _, rfl⟩⟩

theorem cN_sW (w : NN.Wt 𝕃 D₀) : cN hA (NN.kap Λ (DA hA) (sW hA c w)) = splN c (NN.kap 𝕃 D₀ w) := rfl

/-- The element `sW w` of `N(A)` acts on `Ω` like `w`. -/
theorem fH_sW (w : NN.Wt 𝕃 D₀) :
    fH hA c τ (SemidirectProduct.inl (NN.kap Λ (DA hA) (sW hA c w))) = perm₀ D₀ (NN.kap 𝕃 D₀ w) := by
  rw [← permN_splN c, ← cN_sW hA c, ← permH_inl c (τ := τ)]
  exact congrArg (permH c τ) (SemidirectProduct.map_inl _ _ _ _)

theorem sW_bijective : Function.Bijective (sW hA c) := by
  constructor
  · intro w w' h
    refine NN.kap_injective (perm₀_injective D₀ ?_)
    rw [← permN_splN c, ← permN_splN c, ← cN_sW hA, ← cN_sW hA, h]
  · intro w
    obtain ⟨g, hg⟩ := exists_splN c (x := cN hA (NN.kap Λ (DA hA) w)) fun i => W0_le_H0 D₀ (NN.kap_mem w _)
    have hgU : g ∈ NN.wU 𝕃 D₀ := by
      intro m
      obtain ⟨⟨i, j⟩, rfl⟩ := (idxE c).surjective m
      have h1 : cN hA (NN.kap Λ (DA hA) w) i ∈ W0 𝕃 D₀ := NN.kap_mem w ((cIdx hA).symm i)
      rw [hg] at h1
      exact (perm₀_mem_W0 D₀).1 h1 j
    exact ⟨⟨g, hgU⟩, NN.kap_injective (cN_injective hA ((cN_sW hA c _).trans hg.symm))⟩

variable [TopologicalSpace B] [TDLCSC B] [D₀.CompactOpen] [Countable 𝕃]

omit [TDLCSC B] [Countable 𝕃] in
theorem isOpen_DA [TopologicalSpace A] (hκ : IsOpenEmbedding (kA hA)) : (DA hA).CompactOpen := by
  have h1 : (((DA hA).U : Subgroup A) : Set A) = range (kA hA) := by
    ext a; exact (mem_range_kA hA).symm
  exact ⟨by rw [h1]; exact hκ.isOpen_range, by rw [h1]; exact isCompact_range hκ.continuous⟩

omit [TDLCSC B] [Countable 𝕃] in
/-- **Lemma 1**, first part: the product topologies on `W` as a subgroup of `H₀` and as a subgroup of `N(A)`
agree. -/
theorem isHomeomorph_sW [TopologicalSpace A] [TDLCSC A] [Countable Λ] (hκ : IsOpenEmbedding (kA hA)) :
    IsHomeomorph (sW hA c) := by
  have := isOpen_DA hA hκ
  refine isHomeomorph_iff_continuous_bijective.2 ⟨?_, sW_bijective hA c⟩
  refine continuous_iff_continuousAt.2 fun w => NN.continuousAt_wt fun i => ?_
  let f : NN.Wt 𝕃 D₀ → NN.Wt 𝕃 D₀ := fun w => ⟨lab c (NN.kap 𝕃 D₀ w) (cIdx hA i), lab_mem c w.2 _⟩
  have hf : ContinuousAt f w := NN.continuousAt_wt fun j => (NN.continuous_lab _).continuousAt
  exact hκ.continuous.continuousAt.comp hf

omit [TDLCSC B] [Countable 𝕃] in
theorem isOpenEmbedding_sW [TopologicalSpace A] [TDLCSC A] [Countable Λ] [TopologicalSpace Q]
    [DiscreteTopology Q] (hκ : IsOpenEmbedding (kA hA)) :
    have := isOpen_DA hA hκ
    IsOpenEmbedding fun w => (SemidirectProduct.inl (NN.kap Λ (DA hA) (sW hA c w)) : HH (DA hA) τ) := by
  have := isOpen_DA hA hκ
  exact isOpenEmbedding_inl.comp (NN.isOpenEmbedding_kap.comp (isHomeomorph_sW hA c hκ).isOpenEmbedding)

end Base

/-! ### Good groups of permutations -/

variable [TopologicalSpace B] [TDLCSC B] [D₀.CompactOpen] [Countable 𝕃]

/-- `A` has a topology for which it is elementary and topologically perfect and `W` is an open subgroup with its
given topology. -/
def Good {A : Subgroup (Perm (Om 𝕃 D₀))} (hA : H0 𝕃 D₀ ≤ A) : Prop :=
  ∃ _ : TopologicalSpace A, Elementary A ∧ TopPerfect A ∧ IsOpenEmbedding (kA hA)

omit [Nonempty 𝕃] [TDLCSC B] [D₀.CompactOpen] [Countable 𝕃] in
theorem topPerfect_of_equiv {G G' : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (h : TopPerfect G) (f : G →* G') (hf : Continuous f)
    (hs : Function.Surjective f) : TopPerfect G' :=
  topPerfect_iff.2 (eq_top_iff.2 fun x _ => by
    obtain ⟨y, rfl⟩ := hs x
    exact h.map_mem f hf y)

omit [Nonempty 𝕃] [TDLCSC B] [D₀.CompactOpen] [Countable 𝕃] in
theorem Good.of_hom {A : Subgroup (Perm (Om 𝕃 D₀))} (hA : H0 𝕃 D₀ ≤ A) {G : Type u} [Group G]
    [TopologicalSpace G] (hE : Elementary G) (hp : TopPerfect G) (f : G →* Perm (Om 𝕃 D₀))
    (hf : Function.Injective f) (hr : f.range = A) (κ : NN.Wt 𝕃 D₀ → G) (hκ : IsOpenEmbedding κ)
    (h : ∀ w, f (κ w) = perm₀ D₀ (NN.kap 𝕃 D₀ w)) : Good hA := by
  subst hr
  let e : G ≃* f.range := MonoidHom.ofInjective hf
  let _ : TopologicalSpace f.range := .induced e.symm inferInstance
  let e' : f.range ≃ₜ G := e.symm.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  have h1 : Elementary f.range := hE.of_mulEquiv e.symm e'.continuous e'.symm.continuous
  have := hE.tdlcsc
  have := h1.tdlcsc
  refine ⟨inferInstance, h1, topPerfect_of_equiv hp e.toMonoidHom e'.symm.continuous e.surjective, ?_⟩
  convert e'.symm.isOpenEmbedding.comp hκ
  exact funext fun w => Subtype.ext (h w).symm

omit [Nonempty 𝕃] in
theorem good_H0 (hE : Elementary B) (hp : TopPerfect B) : Good (le_refl (H0 𝕃 D₀)) :=
  .of_hom _ (NN.lemma_3 hE) (topPerfect_nn hp) (perm₀ D₀) (perm₀_injective D₀) rfl (NN.kap 𝕃 D₀)
    NN.isOpenEmbedding_kap fun _ => rfl

variable (c : Λ ×ₗ 𝕃 ≃o 𝕃) [Countable Λ] [Nonempty Λ] {Q : Type} [Group Q] [Countable Q] [Group.IsPerfect Q]
  {τ : Q →* (Λ ≃o Λ)} (hτ : Function.Injective τ)

omit [TDLCSC B] [Countable 𝕃] in
include hτ in
/-- If `A` is good, then `Θ(A)` is good. -/
theorem Good.Θ {A : Subgroup (Perm (Om 𝕃 D₀))} {hA : H0 𝕃 D₀ ≤ A} (h : Good hA) :
    Good (H0_le_Θ c τ hA) := by
  obtain ⟨_, hE, hp, hκ⟩ := h
  have := hE.tdlcsc
  have := isOpen_DA hA hκ
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have h1 := proposition_5_1 (D := DA hA) hτ hE hp
  exact .of_hom _ h1.elementary h1.perfect (fH hA c τ) (fH_injective hA c hτ) (range_fH hA c τ) _
    (isOpenEmbedding_sW hA c τ hκ) (fH_sW hA c τ)

include hτ in
theorem good_Hn (hE : Elementary B) (hp : TopPerfect B) : ∀ n, Good (H0_le_Hn c τ (D₀ := D₀) n)
  | 0 => good_H0 hE hp
  | n + 1 => (good_Hn hE hp n).Θ c hτ

omit [Nonempty 𝕃] [TDLCSC B] [D₀.CompactOpen] [Countable 𝕃] [Countable Λ] [Nonempty Λ] [LinearOrder Λ] [LinearOrder 𝕃] [TopologicalSpace B] [Group B] in
/-- A homomorphism is continuous if its restriction to an open subgroup is continuous. -/
theorem continuous_of_openEmbedding {X G G' : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] {κ : X → G}
    (hκ : IsOpenEmbedding κ) {x : X} (hx : κ x = 1) (f : G →* G') (hf : Continuous fun x => f (κ x)) :
    Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [← hx]
  exact (hκ.continuousAt_iff (g := f)).1 hf.continuousAt

include hτ in
/-- The union `H` of the groups `H n` is good. -/
theorem good_Hω (hE : Elementary B) (hp : TopPerfect B) : Good (H0_le_Hω c τ (D₀ := D₀)) := by
  have hg := good_Hn (D₀ := D₀) c hτ hE hp
  choose t hEn hpn hκn using hg
  have := fun n => (hEn n).tdlcsc
  have hle : ∀ n, Hn c τ D₀ n ≤ Hω c τ D₀ := le_iSup _
  let κ := kA (H0_le_Hω c τ (D₀ := D₀))
  have hκi : Function.Injective κ := fun w w' h =>
    NN.kap_injective (perm₀_injective D₀ (congrArg Subtype.val h))
  let j : ∀ n, Hn c τ D₀ n →* Hω c τ D₀ := fun n => Subgroup.inclusion (hle n)
  have hjκ : ∀ n w, j n (kA (H0_le_Hn c τ n) w) = κ w := fun n w => rfl
  have hconj : ∀ s, ConjNear κ s := by
    intro s V hV
    obtain ⟨n, hn⟩ := (mem_Hω c τ).1 s.2
    let s' : Hn c τ D₀ n := ⟨s, hn⟩
    have h1 : kA (H0_le_Hn c τ n) '' V ∈ 𝓝 (1 : Hn c τ D₀ n) := by
      rw [← map_one (kA (H0_le_Hn c τ n)), ← (hκn n).map_nhds_eq]
      exact image_mem_map hV
    have h2 : Continuous fun w => s' * kA (H0_le_Hn c τ n) w * s'⁻¹ :=
      (continuous_const.mul (hκn n).continuous).mul continuous_const
    filter_upwards [h2.continuousAt.preimage_mem_nhds (x := 1) (by simpa using h1)] with w hw
    obtain ⟨v, hv, hv'⟩ := hw
    exact ⟨v, hv, congrArg (j n) hv'⟩
  choose S hS hSd using fun n => TopologicalSpace.exists_countable_dense (Hn c τ D₀ n)
  have hgen : Subgroup.closure (range κ ∪ ⋃ n, j n '' S n) = ⊤ := by
    refine eq_top_iff.2 fun s _ => ?_
    obtain ⟨n, hn⟩ := (mem_Hω c τ).1 s.2
    let s' : Hn c τ D₀ n := ⟨s, hn⟩
    have h1 : (fun x => x⁻¹ * s') ⁻¹' range (kA (H0_le_Hn c τ n)) ∈ 𝓝 s' :=
      ((hκn n).isOpen_range.preimage (by fun_prop)).mem_nhds ⟨1, by simp⟩
    obtain ⟨d, ⟨w, hw⟩, hdS⟩ := mem_closure_iff_nhds.1 (hSd n s') _ h1
    have h2 : s = j n d * κ w := by
      rw [← hjκ n, hw, ← map_mul, mul_inv_cancel_left]; rfl
    rw [h2]
    exact mul_mem (Subgroup.subset_closure (.inr (mem_iUnion.2 ⟨n, d, hdS, rfl⟩)))
      (Subgroup.subset_closure (.inl ⟨w, rfl⟩))
  obtain ⟨_, _, hκ⟩ := exists_glue κ hκi (countable_iUnion fun n => (hS n).image _) hgen
    fun s _ => ⟨hconj s, hconj s⁻¹⟩
  have hj : ∀ n, IsOpenEmbedding (j n) := fun n =>
    isOpenEmbedding_of_comp (j n) (Subgroup.inclusion_injective _) (kA (H0_le_Hn c τ n)) (hκn n) hκ
  refine ⟨inferInstance, Ranked.elementary (.of_directed (fun n => (j n).range)
    (fun n => (hj n).isOpen_range) (Monotone.directed_le fun m n h => ?_) (fun s => ?_) fun n => ?_), ?_, hκ⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨⟨x, Hn_mono c τ h x.2⟩, rfl⟩
  · obtain ⟨n, hn⟩ := (mem_Hω c τ).1 s.2
    exact ⟨n, ⟨s, hn⟩, rfl⟩
  · obtain ⟨g, hg, hg'⟩ := exists_lift (j n) (hj n).isInducing (hj n).injective (j n).range.subtype
      continuous_subtype_val fun x => x.2
    exact (hEn n).ranked.of_injective g hg fun x y hxy =>
      Subtype.ext ((hg' x).symm.trans ((congrArg _ hxy).trans (hg' y)))
  · refine topPerfect_iff.2 (eq_top_iff.2 fun s _ => ?_)
    obtain ⟨n, hn⟩ := (mem_Hω c τ).1 s.2
    exact (hpn n).map_mem (j n) (hj n).continuous ⟨s, hn⟩

include hτ in
/-- **Lemma 2.** If `B` is elementary and topologically perfect, then `H`, with its action on `Ω`, is admissible,
and `W` is an open subgroup of `H`.  The group `H` is `N(H) ⋊ Q`, also as a topological group, every nontrivial
closed normal subgroup of `H` contains `N(H)`, and `B` is isomorphic to a closed subgroup of `H`. -/
theorem lemma_2 [NoMinOrder Λ] [TopologicalSpace Q] [DiscreteTopology Q]
    (ht : ∀ k l : Λ, ∃ q : Q, τ q k = l) (hE : Elementary B) (hp : TopPerfect B) :
    ∃ (_ : TopologicalSpace (Hω c τ D₀)) (_ : TDLCSC (Hω c τ D₀))
      (_ : (DA (H0_le_Hω c τ (D₀ := D₀))).CompactOpen),
      Admissible (Hω c τ D₀) ∧ (∀ z : Om 𝕃 D₀, IsOpen (MulAction.stabilizer (Hω c τ D₀) z : Set (Hω c τ D₀))) ∧
      IsOpenEmbedding (kA (H0_le_Hω c τ (D₀ := D₀))) ∧
      (∃ e : HH (DA (H0_le_Hω c τ (D₀ := D₀))) τ ≃ₜ* Hω c τ D₀,
        (∀ x, (e x : Perm (Om 𝕃 D₀)) = fH (H0_le_Hω c τ) c τ x) ∧
        ∀ R : Subgroup (Hω c τ D₀), R.Normal → IsClosed (R : Set (Hω c τ D₀)) → R ≠ ⊥ →
          ∀ g : NN Λ (DA (H0_le_Hω c τ (D₀ := D₀))), e (SemidirectProduct.inl g) ∈ R) ∧
      ∃ b : B →* Hω c τ D₀, IsClosedEmbedding b := by
  have hA := H0_le_Hω c τ (D₀ := D₀)
  obtain ⟨_, hHE, hHp, hκ⟩ := good_Hω (D₀ := D₀) c hτ hE hp
  have := hHE.tdlcsc
  have hD := isOpen_DA hA hκ
  have hs := isOpenEmbedding_sW hA c τ hκ
  have hstab := fun z : Om 𝕃 D₀ => (DA hA).isOpen_stabilizer z
  have htr : MulAction.IsPretransitive (Hω c τ D₀) (Om 𝕃 D₀) := (DA hA).trans
  have hadm : Admissible (Hω c τ D₀) := by
    refine ⟨hHE, ?_, hHp, Om 𝕃 D₀, inferInstance, inferInstance, inferInstance, htr, hstab⟩
    obtain ⟨a, b, hab⟩ := exists_pair_ne (Om 𝕃 D₀)
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq (Hω c τ D₀) a b
    refine ⟨x, 1, ?_⟩
    rintro rfl
    exact hab (by simpa using hx)
  have hr : (fH hA c τ).range = Hω c τ D₀ := (range_fH hA c τ).trans (Θ_Hω c τ)
  let f : HH (DA hA) τ →* Hω c τ D₀ := (fH hA c τ).codRestrict _ fun x => hr.le ⟨x, rfl⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y h => fH_injective hA c hτ (congrArg Subtype.val h), fun a => ?_⟩
    obtain ⟨x, hx⟩ : (a : Perm (Om 𝕃 D₀)) ∈ (fH hA c τ).range := hr.ge a.2
    exact ⟨x, Subtype.ext hx⟩
  let e₀ : HH (DA hA) τ ≃* Hω c τ D₀ := MulEquiv.ofBijective f hf
  have hfs : ∀ w, e₀ (SemidirectProduct.inl (NN.kap Λ (DA hA) (sW hA c w))) = kA hA w := fun w =>
    Subtype.ext (fH_sW hA c τ w)
  have h1 : Continuous e₀ := by
    refine continuous_of_openEmbedding hs (x := 1) ?_ e₀.toMonoidHom (hκ.continuous.congr fun w => (hfs w).symm)
    refine hf.1 ((hfs 1).trans ?_)
    rw [map_one, map_one]
  have h2 : Continuous e₀.symm := by
    refine continuous_of_openEmbedding hκ (x := 1) (map_one _) e₀.symm.toMonoidHom (hs.continuous.congr fun w => ?_)
    exact (e₀.symm_apply_eq.2 (hfs w).symm).symm
  let e : HH (DA hA) τ ≃ₜ* Hω c τ D₀ := { e₀ with continuous_toFun := h1, continuous_invFun := h2 }
  refine ⟨inferInstance, inferInstance, hD, hadm, hstab, hκ, ⟨e, fun x => rfl, fun R hn hR hR1 g => ?_⟩, ?_⟩
  · have h3 : R.comap e₀.toMonoidHom ≠ ⊥ := fun h => hR1 (by
      rw [← Subgroup.map_comap_eq_self_of_surjective (f := e₀.toMonoidHom) e₀.surjective R, h, Subgroup.map_bot])
    exact proposition_5_2 hτ ht hHp (R := R.comap e₀.toMonoidHom) (hn.comap _) (hR.preimage h1) h3 ⟨g, rfl⟩
  · obtain ⟨i⟩ : Nonempty (Idx 𝕃 D₀) := ⟨.mk' (Classical.arbitrary 𝕃) 0⟩
    let g : NN 𝕃 D₀ →* Hω c τ D₀ := (perm₀ D₀).codRestrict _ fun x => hA ⟨x, rfl⟩
    have hg : IsOpenEmbedding g := isOpenEmbedding_of_comp g
      (fun x y h => perm₀_injective D₀ (congrArg Subtype.val h)) (NN.kap 𝕃 D₀) NN.isOpenEmbedding_kap hκ
    have hg' : IsClosedEmbedding g := ⟨hg.isEmbedding, by
      have := Subgroup.isClosed_of_isOpen g.range (by exact hg.isOpen_range)
      exact this⟩
    exact ⟨g.comp (NN.sg i), hg'.comp (NN.isClosedEmbedding_sg i)⟩

end ElementarySelfChiefFactor
