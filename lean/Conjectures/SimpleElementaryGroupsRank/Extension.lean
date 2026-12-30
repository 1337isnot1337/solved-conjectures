import Conjectures.SimpleElementaryGroupsRank.Start
import Conjectures.SimpleElementaryGroupsRank.WreathTopology

/-!
# The group `H' = N ⋊ Q`

Let `Q` be a countable discrete perfect group that acts faithfully, transitively and by order
automorphisms on `Λ`.  It permutes the levels of the wreath power `N`.  This file proves Proposition 5 of
the written proof: `H' = N ⋊ Q` is admissible, every nontrivial closed normal subgroup of `H'` contains
`N`, and `N` has an open subgroup `L` with a compact normal subgroup `M` such that `L/M ≅ H`.
-/

namespace SimpleElementaryGroupsRank

open Set Topology Filter AmenableNonElementaryGroup

universe u

section Shift

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H}

/-- `(q z) l = z (q⁻¹ l)` -/
def shOm (q : Λ ≃o Λ) (z : Om Λ D) : Om Λ D :=
  ⟨fun l => z (q⁻¹ l), z.fin.preimage (q⁻¹ : Λ ≃o Λ).injective.injOn⟩

instance : MulAction (Λ ≃o Λ) (Om Λ D) where
  smul := shOm
  one_smul _ := rfl
  mul_smul p q z := by
    ext l
    change z ((p * q)⁻¹ l) = z (q⁻¹ (p⁻¹ l))
    rw [mul_inv_rev]; rfl

theorem sh_apply (q : Λ ≃o Λ) (z : Om Λ D) (l : Λ) : (q • z) l = z (q⁻¹ l) := rfl

theorem sh_apply' (q : Λ ≃o Λ) (z : Om Λ D) (l : Λ) : (q • z) (q l) = z l := by
  rw [sh_apply, RelIso.inv_apply_self]

/-- `q (l, s) = (q l, s ∘ q⁻¹)` -/
def shIdx (q : Λ ≃o Λ) (i : Idx Λ D) : Idx Λ D :=
  ⟨q i.lev, q • i.s, fun k hk => i.eq_o _ (by
    rw [← q.le_iff_le, RelIso.apply_inv_self]; exact hk)⟩

instance : MulAction (Λ ≃o Λ) (Idx Λ D) where
  smul := shIdx
  one_smul _ := rfl
  mul_smul p q i := by
    change shIdx (p * q) i = shIdx p (shIdx q i)
    simp only [shIdx, mul_smul]
    rfl

theorem sh_mk' (q : Λ ≃o Λ) (l : Λ) (z : Om Λ D) : q • Idx.mk' l z = Idx.mk' (q l) (q • z) := by
  rw [← Idx.mk'_self (q • Idx.mk' l z)]
  refine Idx.mk'_eq.2 fun k hk => ?_
  have hk : l < q⁻¹ k := by
    rw [← q.lt_iff_lt, RelIso.apply_inv_self]; exact hk
  exact Om.res_of_lt hk z

namespace NN

/-- `q g q⁻¹` has the label `g (q⁻¹ i)` at `i`. -/
def shFun (q : Λ ≃o Λ) (g : NN Λ D) : NN Λ D :=
  ⟨fun i => g (q⁻¹ • i), g.fin.preimage (MulAction.injective q⁻¹).injOn⟩

theorem shFun_apply (q : Λ ≃o Λ) (g : NN Λ D) (i : Idx Λ D) : shFun q g i = g (q⁻¹ • i) := rfl

/-- `q (g z) = (q g q⁻¹) (q z)` -/
theorem sh_smul (q : Λ ≃o Λ) (g : NN Λ D) (z : Om Λ D) : q • g • z = shFun q g • q • z := by
  ext l
  rw [sh_apply, smul_apply, smul_apply, shFun_apply, sh_mk', inv_smul_smul]
  rfl

theorem sh_smul_idx (q : Λ ≃o Λ) (g : NN Λ D) (i : Idx Λ D) : q • g • i = shFun q g • q • i := by
  rw [← Idx.mk'_self i, smul_mk', sh_mk', sh_mk', smul_mk', sh_smul]

/-- The action of the order automorphisms of `Λ` on `N` by conjugation. -/
def shN : (Λ ≃o Λ) →* MulAut (NN Λ D) where
  toFun q :=
    { toFun := shFun q
      invFun := shFun q⁻¹
      left_inv := fun g => by ext i; simp [shFun_apply]
      right_inv := fun g => by ext i; simp [shFun_apply]
      map_mul' := fun g h => by
        ext i
        rw [shFun_apply, mul_apply, mul_apply, shFun_apply, shFun_apply]
        congr 2
        rw [eq_inv_smul_iff, sh_smul_idx, smul_inv_smul] }
  map_one' := by ext g i; change g ((1 : Λ ≃o Λ)⁻¹ • i) = g i; simp
  map_mul' p q := by
    ext g i
    change g ((p * q)⁻¹ • i) = g (q⁻¹ • p⁻¹ • i)
    rw [mul_inv_rev, mul_smul]

theorem shN_apply (q : Λ ≃o Λ) (g : NN Λ D) (i : Idx Λ D) : shN q g i = g (q⁻¹ • i) := rfl

theorem sh_smul' (q : Λ ≃o Λ) (g : NN Λ D) (z : Om Λ D) : q • g • z = shN q g • q • z :=
  sh_smul q g z

theorem shN_sg (q : Λ ≃o Λ) (i : Idx Λ D) (h : H) : shN q (sg i h) = sg (q • i) h := by
  ext j
  rw [shN_apply]
  by_cases hj : j = q • i
  · rw [hj, inv_smul_smul, sg_same, sg_same]
  · rw [sg_ne hj, sg_ne fun h' => hj (by rw [← h', smul_inv_smul])]

/-- `Q ∩ N = 1`: an order automorphism of `Λ` that moves a point up does not act on `Ω` like an
element of `N`. -/
theorem not_lt_of_smul_eq (g : NN Λ D) (q : Λ ≃o Λ) (h : ∀ z : Om Λ D, g • z = q • z) (l : Λ) :
    ¬ l < q l := by
  intro hl
  obtain ⟨c, hc⟩ := exists_ne D.o
  refine hc ?_
  have h1 : (g • Om.upd (0 : Om Λ D) l c) (q l) = c := by
    rw [h, sh_apply', Om.upd_same]
  have h2 : (g • (0 : Om Λ D)) (q l) = D.o := by rw [h, sh_apply']; rfl
  rw [← h1, ← h2, smul_apply, smul_apply, Om.upd_ne _ hl.ne']
  congr 2
  exact Idx.mk'_eq.2 fun k hk => Om.upd_ne _ (hl.trans hk).ne' _

theorem eq_one_of_smul_eq (g : NN Λ D) (q : Λ ≃o Λ) (h : ∀ z : Om Λ D, g • z = q • z) : q = 1 := by
  refine RelIso.ext fun l => ?_
  refine le_antisymm (not_lt.1 (not_lt_of_smul_eq g q h l)) (not_lt.1 fun h' => ?_)
  refine not_lt_of_smul_eq g⁻¹ q⁻¹ (fun z => ?_) (q l) (by rwa [RelIso.inv_apply_self])
  rw [inv_smul_eq_iff, h, smul_inv_smul]

end NN

end Shift

/-! ### The group `H'` -/

section Ext

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]

open NN

variable (D) in
/-- The group `H' = N ⋊ Q`. -/
abbrev HH (τ : Q →* (Λ ≃o Λ)) : Type u := NN Λ D ⋊[(shN (D := D)).comp τ] Q

variable {τ : Q →* (Λ ≃o Λ)}

/-- The action of `H'` on `Ω`. -/
noncomputable def permHH : HH D τ →* Equiv.Perm (Om Λ D) :=
  SemidirectProduct.lift (MulAction.toPermHom _ _) ((MulAction.toPermHom _ _).comp τ) fun q => by
    refine MonoidHom.ext fun g => Equiv.ext fun z => ?_
    change shN (τ q) g • z = τ q • g • (τ q)⁻¹ • z
    rw [sh_smul', smul_inv_smul]

noncomputable instance : MulAction (HH D τ) (Om Λ D) := MulAction.compHom _ permHH

theorem hh_smul (x : HH D τ) (z : Om Λ D) : x • z = x.left • τ x.right • z := rfl

theorem inl_smul (g : NN Λ D) (z : Om Λ D) : (SemidirectProduct.inl g : HH D τ) • z = g • z := by
  rw [hh_smul]; simp

theorem faithful_hh (hτ : Function.Injective τ) : FaithfulSMul (HH D τ) (Om Λ D) := by
  refine ⟨fun {x y} h => ?_⟩
  suffices h : y⁻¹ * x = 1 by exact (inv_mul_eq_one.1 h).symm
  have h1 : ∀ z : Om Λ D, (y⁻¹ * x) • z = z := fun z => by rw [mul_smul, h, inv_smul_smul]
  generalize y⁻¹ * x = v at h1
  have h2 : τ v.right = 1 := eq_one_of_smul_eq v.left⁻¹ _ fun z => by
    rw [inv_smul_eq_iff]; exact (h1 z).symm
  refine SemidirectProduct.ext ?_ (hτ (h2.trans (map_one τ).symm))
  refine FaithfulSMul.eq_of_smul_eq_smul (α := Om Λ D) fun z => ?_
  have := h1 z
  rw [hh_smul, h2, one_smul] at this
  rw [this]; exact (one_smul _ z).symm

instance : MulAction.IsPretransitive (HH D τ) (Om Λ D) := by
  refine ⟨fun z w => ?_⟩
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (NN Λ D) z w
  exact ⟨SemidirectProduct.inl g, by rw [inl_smul, hg]⟩

instance [Nonempty Λ] : Nontrivial (Om Λ D) := by
  obtain ⟨l⟩ := ‹Nonempty Λ›
  obtain ⟨c, hc⟩ := exists_ne D.o
  refine ⟨Om.upd 0 l c, 0, fun h => hc ?_⟩
  have := congrArg (fun z : Om Λ D => z l) h
  simpa only [Om.upd_same, Om.zero_apply] using this

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [TopologicalSpace Q]
  [DiscreteTopology Q]

theorem continuous_shN (q : Λ ≃o Λ) : Continuous (shN q : NN Λ D → NN Λ D) := by
  refine continuous_of_wt (shN q).toMonoidHom ?_
  let f : Wt Λ D → Wt Λ D := fun w => ⟨shN q (kap Λ D w), fun i => kap_mem w (q⁻¹ • i)⟩
  have h2 : ContinuousAt f 1 := continuousAt_wt fun i => (continuous_lab (q⁻¹ • i)).continuousAt
  exact isOpenEmbedding_kap.continuous.continuousAt.comp h2

theorem continuous_action :
    Continuous fun p : Q × NN Λ D => (shN (D := D)).comp τ p.1 p.2 :=
  continuous_prod_of_discrete_left.2 fun q => continuous_shN (τ q)

instance : IsTopologicalGroup (HH D τ) := isTopologicalGroup_semidirect continuous_action

/-- `N` is topologically perfect. -/
theorem topPerfect_nn (hp : TopPerfect H) : TopPerfect (NN Λ D) := by
  refine topPerfect_iff.2 (eq_top_iff.2 ?_)
  have h1 : (⨆ i : Idx Λ D, (sg i).range : Subgroup (NN Λ D)) ≤ clComm (NN Λ D) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨h, rfl⟩
    exact hp.map_mem _ (isClosedEmbedding_sg i).continuous h
  intro g _
  have h2 := closure_mono (show _ ⊆ (clComm (NN Λ D) : Set (NN Λ D)) from h1) (dense_iSup_sg g)
  rwa [isClosed_clComm.closure_eq] at h2

/-- **Proposition 5 (1).** `H'` is admissible, with its action on `Ω`. -/
theorem proposition_5_1 [Nonempty Λ] [Countable Q] [Group.IsPerfect Q] (hτ : Function.Injective τ)
    (hH : Elementary H) (hp : TopPerfect H) : Admissible (HH D τ) := by
  have h1 : Elementary (HH D τ) := elementary_semidirect_discrete (lemma_3 hH) continuous_action
  have := faithful_hh (D := D) hτ
  refine ⟨h1, ?_, topPerfect_semidirect continuous_action (topPerfect_nn hp)
    topPerfect_of_isPerfect, Om Λ D, inferInstance, inferInstance, this, inferInstance, fun z => ?_⟩
  · obtain ⟨a, b, hab⟩ := exists_pair_ne (Om Λ D)
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq (HH D τ) a b
    refine ⟨x, 1, ?_⟩
    rintro rfl
    exact hab (by simpa using hx)
  · refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer (NN Λ D) z).map
      (SemidirectProduct.inl : _ →* HH D τ)) ?_
      (isOpenEmbedding_inl.isOpenMap _ (isOpen_stabilizer z))
    rintro _ ⟨g, hg, rfl⟩
    change (SemidirectProduct.inl g : HH D τ) • z = z
    rw [inl_smul]; exact hg

omit [DiscreteTopology Q] in
/-- **Proposition 5 (2).** Every nontrivial closed normal subgroup of `H'` contains `N`. -/
theorem proposition_5_2 [NoMinOrder Λ] (hτ : Function.Injective τ)
    (ht : ∀ k l : Λ, ∃ q : Q, τ q k = l) (hp : TopPerfect H) {R : Subgroup (HH D τ)} (hn : R.Normal)
    (hR : IsClosed (R : Set (HH D τ))) (hR1 : R ≠ ⊥) :
    (SemidirectProduct.inl : NN Λ D →* HH D τ).range ≤ R := by
  have := faithful_hh (D := D) hτ
  let ι : NN Λ D →* HH D τ := SemidirectProduct.inl
  have hι : ∀ (g : NN Λ D) (z : Om Λ D), ι g • z = g • z := inl_smul
  -- `R` meets `N` nontrivially
  obtain ⟨m, hmR, hm1⟩ : ∃ m, ι m ∈ R ∧ m ≠ 1 := by
    by_contra hc
    push Not at hc
    refine hR1 (eq_bot_iff.2 fun r hr => ?_)
    have hcomm : ∀ n : NN Λ D, r * ι n = ι n * r := by
      intro n
      have h1 : r * ι n * r⁻¹ * (ι n)⁻¹ ∈ R := by
        have := R.mul_mem hr (hn.conj_mem _ (R.inv_mem hr) (ι n))
        simpa only [mul_assoc] using this
      have h2 : r * ι n * r⁻¹ * (ι n)⁻¹ = ι ((r * ι n * r⁻¹ * (ι n)⁻¹).left) := by
        refine SemidirectProduct.ext rfl ?_
        change _ = (1 : Q)
        simp [ι]
      rw [h2] at h1
      rw [hc _ h1, map_one, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
      exact h2
    change r = 1
    refine FaithfulSMul.eq_of_smul_eq_smul (α := Om Λ D) fun z => ?_
    rw [one_smul]
    ext l
    obtain ⟨k, hk⟩ := exists_lt l
    have h3 : r • z ∈ (Idx.mk' k z).cone := by
      obtain ⟨h, hh⟩ := mem_cone_iff.1 (show z ∈ (Idx.mk' k z).cone from rfl)
      refine mem_cone_iff.2 ⟨h, fun h4 => hh ?_⟩
      rw [← hι, ← mul_smul, ← hcomm, mul_smul, smul_left_cancel_iff, hι] at h4
      exact h4
    exact Idx.mk'_eq.1 h3 l hk
  -- `R` contains some `H^[i]`
  obtain ⟨i, hi⟩ : ∃ i, ∀ h, ι (sg i h) ∈ R := by
    obtain ⟨z, hz⟩ : ∃ z : Om Λ D, m • z ≠ z := by
      by_contra hc
      push Not at hc
      exact hm1 (FaithfulSMul.eq_of_smul_eq_smul (α := Om Λ D) fun z => by rw [hc, one_smul])
    obtain ⟨l, hl⟩ : ∃ l, (m • z) l ≠ z l := by
      by_contra hc
      push Not at hc
      exact hz (Om.ext hc)
    obtain ⟨k, hk⟩ := exists_lt l
    let i := Idx.mk' k z
    have hmi : m • i ≠ i := fun h => hl (by
      rw [smul_mk'] at h
      exact Idx.mk'_eq.1 h l hk)
    have hd : Disjoint (m • i).cone i.cone := Idx.disjoint_cone hmi rfl
    refine ⟨i, hp.map_mem_of_commutators (ι.comp (sg i))
      (continuous_inl.comp (isClosedEmbedding_sg i).continuous) hR ?_⟩
    have key : ∀ a b : H, ι (sg i (a⁻¹ * b * a * b⁻¹)) ∈ R := by
      intro a b
      obtain ⟨x, hxd⟩ : ∃ x, x = m * sg i a * m⁻¹ := ⟨_, rfl⟩
      have hx : ∀ z ∉ (m • i).cone, x • z = z := fun z hz => by
        rw [hxd, mul_smul, mul_smul, sg_smul_of_notMem, smul_inv_smul]
        rwa [← smul_mem_cone m, smul_inv_smul]
      have hxi : x • m • i = m • i := by
        rw [hxd, mul_smul, inv_smul_smul, mul_smul, sg_smul_self]
      have hc : ∀ b, x * sg i b = sg i b * x := by
        intro b
        refine FaithfulSMul.eq_of_smul_eq_smul (α := Om Λ D) fun z => ?_
        rw [mul_smul, mul_smul]
        by_cases hz : z ∈ i.cone
        · have h1 : sg i b • z ∈ i.cone := by
            have := (smul_mem_cone (sg i b) i z).2 hz
            rwa [sg_smul_self] at this
          rw [hx _ (hd.notMem_of_mem_right h1), hx _ (hd.notMem_of_mem_right hz)]
        · rw [sg_smul_of_notMem hz, sg_smul_of_notMem]
          by_cases hz' : z ∈ (m • i).cone
          · have h1 := (smul_mem_cone x (m • i) z).2 hz'
            rw [hxi] at h1
            exact hd.notMem_of_mem_left h1
          · rwa [hx z hz']
      have h1 : ι (x * (sg i a)⁻¹) ∈ R := by
        have h2 := R.mul_mem hmR (hn.conj_mem _ (R.inv_mem hmR) (ι (sg i a)))
        simpa only [hxd, map_mul, map_inv, mul_assoc] using h2
      have h2 : ι (x * (sg i a)⁻¹ * (sg i b * (x * (sg i a)⁻¹)⁻¹ * (sg i b)⁻¹)) ∈ R := by
        have := R.mul_mem h1 (hn.conj_mem _ (R.inv_mem h1) (ι (sg i b)))
        simpa only [map_mul, map_inv] using this
      have h3 : x * (sg i a)⁻¹ * (sg i b * (x * (sg i a)⁻¹)⁻¹ * (sg i b)⁻¹) =
          sg i (a⁻¹ * b * a * b⁻¹) := by
        have h4 : x * sg i (a⁻¹ * b * a) = sg i (a⁻¹ * b * a) * x := hc _
        have h5 : x * (sg i a)⁻¹ * (sg i b * (x * (sg i a)⁻¹)⁻¹ * (sg i b)⁻¹) =
            x * sg i (a⁻¹ * b * a) * x⁻¹ * (sg i b)⁻¹ := by
          simp only [map_mul, map_inv, mul_inv_rev, inv_inv, mul_assoc]
        rw [h5, h4, mul_inv_cancel_right, ← map_inv, ← map_mul]
      rwa [h3] at h2
    intro a b
    have := key a⁻¹ b
    rwa [inv_inv] at this
  -- `R` contains all `H^[j]`
  have hall : ∀ j h, ι (sg j h) ∈ R := by
    intro j h
    obtain ⟨q, hq⟩ := ht j.lev i.lev
    obtain ⟨g, hg, hg'⟩ := exists_smul_idx (i := τ q • j) (j := i) hq
    have h1 : ι g * SemidirectProduct.inr q * ι (sg j h) * (ι g * SemidirectProduct.inr q)⁻¹ =
        ι (sg i h) := by
      have h2 : (SemidirectProduct.inr q * ι (sg j h) * SemidirectProduct.inr q⁻¹ : HH D τ) =
          ι (sg (τ q • j) h) := by
        rw [← SemidirectProduct.inl_aut]
        exact congrArg _ (shN_sg (τ q) j h)
      rw [mul_inv_rev, ← map_inv SemidirectProduct.inr]
      calc _ = ι g * (SemidirectProduct.inr q * ι (sg j h) * SemidirectProduct.inr q⁻¹) *
            (ι g)⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [h2, ← map_inv, ← map_mul, ← map_mul, conj_sg hg', hg]
    have h3 := hn.conj_mem _ (hi h) (ι g * SemidirectProduct.inr q)⁻¹
    rw [← h1] at h3
    generalize ι g * SemidirectProduct.inr q = v at h3
    simpa only [mul_assoc, inv_mul_cancel_left, inv_inv, inv_mul_cancel, mul_one] using h3
  rintro _ ⟨g, rfl⟩
  have h1 : (⨆ i : Idx Λ D, (sg i).range : Subgroup (NN Λ D)) ≤ R.comap ι := by
    refine iSup_le fun i => ?_
    rintro _ ⟨h, rfl⟩
    exact hall i h
  have h2 := closure_mono (show _ ⊆ (R.comap ι : Set (NN Λ D)) from h1) (dense_iSup_sg g)
  have h3 : IsClosed (R.comap ι : Set (NN Λ D)) := hR.preimage continuous_inl
  rwa [h3.closure_eq] at h2

/-- The label at `i` depends continuously on the element of `N`, at the point 1. -/
theorem continuousAt_label (i : Idx Λ D) : ContinuousAt (fun g : NN Λ D => g i) 1 := by
  rw [ContinuousAt, nhds_one, tendsto_map'_iff]
  exact (continuous_lab i).tendsto' _ _ rfl

/-- **Proposition 5 (3).** There are an open subgroup `L ≤ N` and a continuous open surjection `π : L → H`
with compact kernel. -/
theorem proposition_5_3 [Nonempty Λ] [Countable Q] :
    ∃ (L : Subgroup (HH D τ)) (π : L →* H), IsOpen (L : Set (HH D τ)) ∧
      L ≤ (SemidirectProduct.inl : NN Λ D →* HH D τ).range ∧ IsOpenQuotientMap π ∧
      IsCompact (π.ker : Set L) := by
  classical
  have := tdlcsc_of_discrete Q
  have : TDLCSC (HH D τ) := tdlcsc_semidirect continuous_action
  obtain ⟨l⟩ := ‹Nonempty Λ›
  let i₀ : Idx Λ D := Idx.mk' l 0
  let L₀ : Set (NN Λ D) := {g | ∀ i ≠ i₀, g i ∈ D.U}
  have hfix : ∀ g ∈ L₀, g • i₀ = i₀ := by
    intro g hg
    refine smul_eq_iff.2 ⟨rfl, fun k hk => ?_⟩
    have h1 : i₀.s k = D.o := by
      change (if l < k then (0 : Om Λ D) k else D.o) = D.o
      exact ite_self _
    rw [h1]
    exact D.fix _ (hg _ (Idx.ne_of_lev (ne_of_gt hk)))
  let LN : Subgroup (NN Λ D) :=
    { carrier := L₀
      one_mem' := fun i _ => D.U.one_mem
      mul_mem' := fun {g h} hg hh i hi => by
        rw [mul_apply]
        refine D.U.mul_mem (hg _ fun h' => hi ?_) (hh i hi)
        exact smul_left_cancel _ (h'.trans (hfix h hh).symm)
      inv_mem' := fun {g} hg i hi => by
        rw [inv_apply]
        refine D.U.inv_mem (hg _ fun h' => hi ?_)
        rw [← hfix g hg, ← h', smul_inv_smul] }
  let L : Subgroup (HH D τ) := LN.map SemidirectProduct.inl
  have hL : IsOpen (L : Set (HH D τ)) :=
    isOpenEmbedding_inl.isOpenMap _ (isOpen_of_wU_le fun g hg i _ => hg i)
  have hmem : ∀ x : L, x.1.left ∈ LN ∧ x.1.right = 1 := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨hg, rfl⟩
  have := TDLCSC.of_isOpen hL
  let π : L →* H :=
    { toFun := fun x => x.1.left i₀
      map_one' := rfl
      map_mul' := fun x y => by
        have h1 : (x * y).1.left = x.1.left * y.1.left := by
          rw [Subgroup.coe_mul, SemidirectProduct.mul_left, (hmem x).2, map_one, MulAut.one_apply]
        rw [h1, mul_apply, hfix _ (hmem y).1] }
  have hπ : Continuous π := by
    refine continuous_of_continuousAt_one π ?_
    have h1 : ContinuousAt (fun g : NN Λ D => g i₀) (1 : L).1.left := continuousAt_label i₀
    exact h1.comp (f := fun x : L => x.1.left)
      (continuous_left.comp continuous_subtype_val).continuousAt
  have hs : Function.Surjective π := fun h =>
    ⟨⟨SemidirectProduct.inl (sg i₀ h), sg i₀ h, fun i hi => by
      rw [sg_ne hi]; exact D.U.one_mem, rfl⟩, sg_same i₀ h⟩
  refine ⟨L, π, hL, ?_, ⟨hs, hπ, MonoidHom.isOpenMap_of_sigmaCompact π hs hπ⟩, ?_⟩
  · rintro _ ⟨g, _, rfl⟩
    exact ⟨g, rfl⟩
  · have hLc : IsClosed (L : Set (HH D τ)) := L.isClosed_of_isOpen hL
    rw [Topology.IsInducing.subtypeVal.isCompact_iff]
    refine (isCompact_wU.image continuous_inl).of_isClosed_subset
      (hLc.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage hπ)) ?_
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.1.left, fun i => ?_, SemidirectProduct.ext rfl (hmem x).2.symm⟩
    by_cases hi : i = i₀
    · subst hi
      rw [show x.1.left i₀ = 1 from hx]
      exact D.U.one_mem
    · exact (hmem x).1 i hi

end Ext

end SimpleElementaryGroupsRank
