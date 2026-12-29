import Conjectures.FreeProPPerfectAutomorphisms.Commensurator
import Conjectures.FreeProPPerfectAutomorphisms.Family

/-!
# The determinant on the commensurator (Lemmas 2 and 3)

For a homomorphism `q : (ℤ/p)ˣ → A` with `q (-1) = 1`, or for any `q` if the rank of `F` is odd,
there is a homomorphism `Comm(F) → A` whose value on the class of an automorphism `α` of any open
subgroup is `q (det α)`.
-/

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F]
variable {A : Type} [CommGroup A] {q : (ZMod p)ˣ →* A}

/-- A surjective open embedding is an isomorphism. -/
noncomputable def isoOfSurjective {V W : Type} [Group V] [TopologicalSpace V] [Group W]
    [TopologicalSpace W] {k : W →ₜ* V} (hk : Topology.IsOpenEmbedding k)
    (hs : Function.Surjective k) : W ≃ₜ* V :=
  ContinuousMulEquiv.mk' (hk.isEmbedding.toHomeomorphOfSurjective hs) fun v w => map_mul k v w

omit hp in
theorem isOpenEmbedding_compHom {V W : Type} [Group V] [TopologicalSpace V] [Group W]
    [TopologicalSpace W] {i : V →ₜ* F} {k : W →ₜ* V} (hi : Topology.IsOpenEmbedding i)
    (hk : Topology.IsOpenEmbedding k) : Topology.IsOpenEmbedding (i.comp k) := hi.comp hk

/-- **Lemmas 2 and 3, general form.** -/
theorem exists_extension (hp2 : p ≠ 2) {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    (hq : SignOK q (m + 1)) : ∃ D : Comm F →* A,
      ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
        D (toComm hU α) = q (detHom U (ZMod p) α) := by
  have hF := hx.proP
  have := hF.toProfin
  obtain ⟨ω, hstep, hpush⟩ := exists_canonical hp2 hx hq
  -- the quotient of the volumes of `f` and `i` does not change on open subgroups
  have hres : ∀ n : ℕ, ∀ (V W : Type) [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W]
      (i f : V →ₜ* F) (hi : Topology.IsOpenEmbedding i) (hf : Topology.IsOpenEmbedding f)
      (k : W →ₜ* V), Topology.IsOpenEmbedding k → k.toMonoidHom.range.index = n →
      ∀ (hik : Topology.IsOpenEmbedding (i.comp k)) (hfk : Topology.IsOpenEmbedding (f.comp k))
        (a : A), Vol.Eqv (ω V f hf) (Vol.smul a (ω V i hi)) →
        Vol.Eqv (ω W (f.comp k) hfk) (Vol.smul a (ω W (i.comp k) hik)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro V W _ _ _ _ i f hi hf k hk hn hik hfk a ha
    have hV := hF.of_emb hi
    have := hV.toProfin
    by_cases hkt : k.toMonoidHom.range = ⊤
    · let e := isoOfSurjective hk (MonoidHom.range_eq_top.1 hkt)
      have h1 := hpush V W f hf e hfk
      have h2 := hpush V W i hi e hik
      intro n y hy
      have h3 := ha n _ (hy.map e)
      rw [← h1, ← h2] at h3
      change (ω W (f.comp k) hfk).val n (fun l => e.symm (e (y l))) =
        a * (ω W (i.comp k) hik).val n (fun l => e.symm (e (y l))) at h3
      simp only [e.symm_apply_apply] at h3
      exact h3
    · obtain ⟨M, hkM, hMo, hM⟩ := hV.exists_index (Subgroup.isClosed_of_isOpen _ hk.isOpen_range) hkt
      have hMi := isIndexP_incl hMo hM
      let k' : W →ₜ* M := ⟨k.toMonoidHom.codRestrict M fun w => hkM ⟨w, rfl⟩,
        k.continuous_toFun.subtype_mk _⟩
      have hk' : Topology.IsOpenEmbedding k' := Topology.IsOpenEmbedding.of_comp _ hMi.emb hk
      have hiM := hi.comp hMi.emb
      have hfM := hf.comp hMi.emb
      obtain ⟨n', z, hz, -⟩ := exists_basis_signOK hx hq hi
      have h1 : Vol.Eqv (ω M (f.comp (incl M)) hfM) (Vol.smul a (ω M (i.comp (incl M)) hiM)) :=
        (hstep V M f hf (incl M) hMi hfM).unique hz hMi ((hstep V M i hi (incl M) hMi hiM).smul a) ha
      refine ih k'.toMonoidHom.range.index ?_ M W (i.comp (incl M)) (f.comp (incl M)) hiM hfM k' hk'
        rfl hik hfk a h1
      have h2 : k.toMonoidHom.range = k'.toMonoidHom.range.map M.subtype :=
        MonoidHom.range_comp (M.subtype) k'.toMonoidHom
      have h3 := Subgroup.index_map_of_injective k'.toMonoidHom.range M.subtype_injective
      rw [← h2, hn, Subgroup.range_subtype, hM] at h3
      have hne : n ≠ 0 := by
        rw [← hn]
        have := Subgroup.quotient_finite_of_isOpen k.toMonoidHom.range hk.isOpen_range
        exact (Subgroup.finiteIndex_of_finite_quotient (H := k.toMonoidHom.range)).index_ne_zero
      rw [h3] at hne ⊢
      exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)) hp.1.one_lt
  -- the relation that defines the homomorphism
  let R : Comm F → A → Prop := fun c a => ∀ (V : Type) [Group V] [TopologicalSpace V]
    (i f : V →ₜ* F) (hi : Topology.IsOpenEmbedding i) (hf : Topology.IsOpenEmbedding f),
    c = cls hi hf → Vol.Eqv (ω V f hf) (Vol.smul a (ω V i hi))
  have hR : ∀ {V : Type} [Group V] [TopologicalSpace V] {i f : V →ₜ* F}
      (hi : Topology.IsOpenEmbedding i) (hf : Topology.IsOpenEmbedding f) (a : A),
      Vol.Eqv (ω V f hf) (Vol.smul a (ω V i hi)) → R (cls hi hf) a := by
    intro V _ _ i f hi hf a h W _ _ i' f' hi' hf' he
    obtain ⟨X, k, k', hk, hk', h1, h2⟩ := exists_common hi hf hi' hf' he
    obtain ⟨n, z, hz, -⟩ := exists_basis_signOK hx hq hi'
    obtain ⟨b, hb⟩ := Vol.exists_smul (ω W f' hf') (ω W i' hi') hz
    have e1 := hres _ V X i f hi hf k hk rfl (isOpenEmbedding_compHom hi hk) (isOpenEmbedding_compHom hf hk) a h
    have e2 := hres _ W X i' f' hi' hf' k' hk' rfl (isOpenEmbedding_compHom hi' hk') (isOpenEmbedding_compHom hf' hk') b hb
    obtain ⟨n', z', hz', -⟩ := exists_basis_signOK hx hq (isOpenEmbedding_compHom hi hk)
    have key : ∀ (g g' : X →ₜ* F) (hg : Topology.IsOpenEmbedding g)
        (hg' : Topology.IsOpenEmbedding g'), g = g' → ω X g hg = ω X g' hg' := by
      rintro g _ hg hg' rfl; rfl
    rw [key _ _ (isOpenEmbedding_compHom hi hk) (isOpenEmbedding_compHom hi' hk') h1, key _ _ (isOpenEmbedding_compHom hf hk) (isOpenEmbedding_compHom hf' hk') h2] at e1
    obtain rfl := Vol.smul_cancel hz' (e1.symm.trans e2)
    exact hb
  have hex : ∀ c : Comm F, ∃ a, R c a := fun c => by
    obtain ⟨U, hU, f, hf, rfl⟩ := exists_cls c
    obtain ⟨n, z, hz, -⟩ := exists_basis_signOK hx hq hf
    obtain ⟨a, ha⟩ := Vol.exists_smul (ω U f hf) (ω U (incl U) (LocalIso.isOpenEmbedding_incl hU)) hz
    exact ⟨a, hR _ _ a ha⟩
  choose D hD using hex
  have hDeq : ∀ {V : Type} [Group V] [TopologicalSpace V] {i f : V →ₜ* F}
      (hi : Topology.IsOpenEmbedding i) (hf : Topology.IsOpenEmbedding f) (a : A),
      Vol.Eqv (ω V f hf) (Vol.smul a (ω V i hi)) → D (cls hi hf) = a := by
    intro V _ _ i f hi hf a h
    obtain ⟨n, z, hz, -⟩ := exists_basis_signOK hx hq hi
    exact Vol.smul_cancel hz ((hD _ V i f hi hf rfl).symm.trans h)
  refine ⟨MonoidHom.mk' D fun a b => ?_, fun U hU α => ?_⟩
  · obtain ⟨V, _, _, i, f, g, hi, hf, hg, rfl, rfl⟩ := exists_cls_mul a b
    rw [cls_mul]
    refine hDeq hi hg _ fun n y hy => ?_
    rw [hD _ V f g hf hg rfl n y hy]
    change _ * _ = _ * _ * _
    rw [hD _ V i f hi hf rfl n y hy]
    exact (mul_assoc _ _ _).symm
  · have hi := LocalIso.isOpenEmbedding_incl hU
    have hf : Topology.IsOpenEmbedding ((incl U).comp (α : U →ₜ* U)) :=
      hi.comp α.toHomeomorph.isOpenEmbedding
    rw [← cls_eq_toComm hU α hf]
    refine hDeq hi hf _ fun n y hy => ?_
    have h1 := hpush U U (incl U) hi α hf
    rw [← h1]
    change _ = q _ * (ω U ((incl U).comp (α : U →ₜ* U)) hf).val n (fun l => α.symm (y l))
    rw [← Vol.val_aut _ _ _ (hy.map α.symm)]
    simp only [α.apply_symm_apply]

/-- The group `(ℤ/p)ˣ / {±1}`. -/
def UnitsModSign (p : ℕ) : Type := (ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)

instance (p : ℕ) : CommGroup (UnitsModSign p) :=
  inferInstanceAs (CommGroup ((ZMod p)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod p)ˣ)))

/-- The homomorphism `(ℤ/p)ˣ → (ℤ/p)ˣ / {±1}`. -/
def modSign (p : ℕ) : (ZMod p)ˣ →* UnitsModSign p :=
  QuotientGroup.mk' (Subgroup.zpowers (-1 : (ZMod p)ˣ))

theorem modSign_eq_one_iff {p : ℕ} {a : (ZMod p)ˣ} : modSign p a = 1 ↔ a = 1 ∨ a = -1 := by
  refine (QuotientGroup.eq_one_iff a).trans ⟨fun h => ?_, ?_⟩
  · obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 h
    rcases Int.even_or_odd n with h1 | h1
    · exact Or.inl h1.neg_one_zpow
    · exact Or.inr h1.neg_one_zpow
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

/-- **Lemma 2.**  Let `p` be odd and `F` a free pro-`p` group of finite rank `≥ 1`.  There is a
homomorphism from `Comm(F)` to `(ℤ/p)ˣ / {±1}` whose value on every automorphism of every open
subgroup `U` is the class of its determinant modulo `p` on the abelianization of `U`. -/
theorem lemma2 (hp2 : p ≠ 2) {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) :
    ∃ D : Comm F →* UnitsModSign p,
      ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
        D (toComm hU α) = modSign p (detHom U (ZMod p) α) :=
  exists_extension hp2 hx (Or.inl (modSign_eq_one_iff.2 (Or.inr rfl)))

/-- **Lemma 3.**  If moreover the rank of `F` is odd, there is a homomorphism from `Comm(F)` to
`(ℤ/p)ˣ` whose value on every automorphism of every open subgroup `U` is its determinant modulo `p`
on the abelianization of `U`. -/
theorem lemma3 (hp2 : p ≠ 2) {m : ℕ} (hm : Odd (m + 1)) {x : Fin (m + 1) → F}
    (hx : IsFreeProP p x) : ∃ D : Comm F →* (ZMod p)ˣ,
      ∀ (U : Subgroup F) (hU : IsOpen (U : Set F)) (α : U ≃ₜ* U),
        D (toComm hU α) = detHom U (ZMod p) α :=
  exists_extension (q := MonoidHom.id _) hp2 hx (Or.inr hm)

end FreeProPPerfectAutomorphisms
