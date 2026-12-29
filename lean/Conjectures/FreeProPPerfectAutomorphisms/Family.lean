import Conjectures.FreeProPPerfectAutomorphisms.Volume

/-!
# Compatible volumes on all open subgroups

Let `F` be a free pro-`p` group of finite rank and `p` odd.  A volume on `F` determines volumes on
all open subgroups of `F`, by chains of subgroups of index `p`, and the result does not depend on
the chain (`Path.unique`).  We get a canonical volume on `V` for every open embedding
`j : V → F`, compatible with subgroups of index `p` (`exists_canonical`).
-/

namespace FreeProPPerfectAutomorphisms

variable {p : ℕ} [hp : Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F]
variable {A : Type} [CommGroup A] {q : (ZMod p)ˣ →* A}

/-- The inclusion of a subgroup in a larger subgroup. -/
def inclLe {V U : Subgroup F} (h : V ≤ U) : V →ₜ* U :=
  ⟨Subgroup.inclusion h, continuous_inclusion h⟩

@[simp] theorem inclLe_apply {V U : Subgroup F} (h : V ≤ U) (v : V) : (inclLe h v : F) = v := rfl

theorem mem_range_inclLe {V U : Subgroup F} (h : V ≤ U) (u : U) :
    u ∈ (inclLe h).toMonoidHom.range ↔ (u : F) ∈ V :=
  ⟨by rintro ⟨v, rfl⟩; exact v.2, fun hu => ⟨⟨u, hu⟩, rfl⟩⟩

theorem range_inclLe {V U : Subgroup F} (h : V ≤ U) :
    (inclLe h).toMonoidHom.range = V.subgroupOf U :=
  Subgroup.ext fun u => mem_range_inclLe h u

omit hp in
theorem isIndexP_inclLe {V U : Subgroup F} (h : V ≤ U) (hV : IsOpen (V : Set F))
    (hi : V.relIndex U = p) : IsIndexP p (inclLe h) := by
  refine ⟨?_, by rw [range_inclLe]; exact hi⟩
  have h1 : Topology.IsOpenEmbedding (Subtype.val : V → F) := hV.isOpenEmbedding_subtypeVal
  refine ⟨⟨?_, Subgroup.inclusion_injective h⟩, ?_⟩
  · exact Topology.IsInducing.of_comp (continuous_inclusion h) continuous_subtype_val
      h1.isInducing
  · have : Set.range (inclLe h) = (Subtype.val : U → F) ⁻¹' V :=
      Set.ext fun u => mem_range_inclLe h u
    rw [this]
    exact hV.preimage continuous_subtype_val

omit hp in
theorem IsIndexP.relIndex {V U : Subgroup F} {h : V ≤ U} (hi : IsIndexP p (inclLe h)) :
    V.relIndex U = p := by
  rw [← hi.index, range_inclLe]; rfl

theorem isOpen_of_inclLe {V U : Subgroup F} {h : V ≤ U} (hU : IsOpen (U : Set F))
    (hi : Topology.IsOpenEmbedding (inclLe h)) : IsOpen (V : Set F) := by
  have h1 := (hU.isOpenEmbedding_subtypeVal.comp hi).isOpen_range
  convert h1
  ext v
  exact ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩

/-- `ω'` is obtained from `ω` along a chain of subgroups of index `p` from `U` to `W`. -/
inductive Path (q : (ZMod p)ˣ →* A) :
    ∀ U : Subgroup F, Vol U q → ∀ W : Subgroup F, Vol W q → Prop
  | refl (U : Subgroup F) (ω ω' : Vol U q) (h : Vol.Eqv ω ω') : Path q U ω U ω'
  | step (U V W : Subgroup F) (h : V ≤ U) (ω : Vol U q) (ω₁ : Vol V q) (ω₂ : Vol W q)
      (hi : IsIndexP p (inclLe h)) (hs : IsStep (inclLe h) ω ω₁) (hP : Path q V ω₁ W ω₂) :
      Path q U ω W ω₂

namespace Path

theorem le {U W : Subgroup F} {ω : Vol U q} {τ : Vol W q} (h : Path q U ω W τ) : W ≤ U := by
  induction h with
  | refl => exact le_rfl
  | step U V W h ω ω₁ ω₂ hi hs hP ih => exact ih.trans h

theorem congr_left {U W : Subgroup F} {ω ω' : Vol U q} {τ : Vol W q} (h : Path q U ω W τ)
    (he : Vol.Eqv ω ω') : Path q U ω' W τ := by
  cases h with
  | refl _ _ _ h => exact refl _ _ _ (he.symm.trans h)
  | step _ V _ h _ ω₁ _ hi hs hP => exact step _ V _ h _ ω₁ _ hi (hs.congr he) hP

theorem trans {U V W : Subgroup F} {ω : Vol U q} {ω₁ : Vol V q} {τ : Vol W q}
    (h : Path q U ω V ω₁) (h' : Path q V ω₁ W τ) : Path q U ω W τ := by
  induction h with
  | refl U ω ω' h => exact h'.congr_left h.symm
  | step U V W h ω ω₁ ω₂ hi hs hP ih => exact step _ _ _ h _ _ _ hi hs (ih h')

end Path

/-- The open subgroups of `F` are free with a rank that satisfies the sign hypothesis. -/
theorem exists_basis_signOK {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    (hq : SignOK q (m + 1)) {V : Type} [Group V] [TopologicalSpace V] {j : V →ₜ* F}
    (hj : Topology.IsOpenEmbedding j) :
    ∃ n, ∃ z : Fin (n + 1) → V, IsFreeProP p z ∧ SignOK q (n + 1) := by
  obtain ⟨z, hz⟩ := exists_basis_of_isOpenEmbedding _ hx hj rfl
  refine ⟨_, z, hz, hq.imp id fun h => ?_⟩
  have hm : Even m := by
    rcases Nat.even_or_odd m with h1 | h1
    · exact h1
    · exact absurd h (Nat.not_odd_iff_even.2 h1.add_one)
  exact (hm.mul_left _).add_one

theorem exists_basis_subgroup {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    (hq : SignOK q (m + 1)) {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    ∃ n, ∃ z : Fin (n + 1) → U, IsFreeProP p z ∧ SignOK q (n + 1) :=
  exists_basis_signOK hx hq (j := incl U) hU.isOpenEmbedding_subtypeVal

/-- A proper open subgroup lies in a subgroup of index `p`. -/
theorem exists_between (hF : ProP p F) {U W : Subgroup F} (hU : IsOpen (U : Set F))
    (hW : IsOpen (W : Set F)) (h : W < U) :
    ∃ V : Subgroup F, W ≤ V ∧ V ≤ U ∧ IsOpen (V : Set F) ∧ V.relIndex U = p := by
  have hUP := hF.of_isOpen hU
  have := hUP.toProfin
  obtain ⟨M, hWM, hMo, hM⟩ := hUP.exists_index (T := W.subgroupOf U)
    (Subgroup.isClosed_of_isOpen _ (hW.preimage continuous_subtype_val))
    (fun h1 => h.not_ge (Subgroup.subgroupOf_eq_top.1 h1))
  refine ⟨M.map U.subtype, fun w hw => ⟨⟨w, h.le hw⟩, hWM hw, rfl⟩, Subgroup.map_subtype_le M,
    hU.isOpenEmbedding_subtypeVal.isOpenMap _ hMo, ?_⟩
  change ((M.map U.subtype).subgroupOf U).index = p
  rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective U.subtype_injective, hM]

theorem relIndex_ne_zero [Profin F] {U W : Subgroup F} (hW : IsOpen (W : Set F)) :
    W.relIndex U ≠ 0 := by
  have := W.quotient_finite_of_isOpen hW
  have : W.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact fun h => this.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h)

namespace Path

theorem exists_path {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x) (hq : SignOK q (m + 1))
    (n : ℕ) : ∀ {U W : Subgroup F}, IsOpen (U : Set F) → IsOpen (W : Set F) → W ≤ U →
      W.relIndex U = n → ∀ ω : Vol U q, ∃ τ, Path q U ω W τ := by
  have hF := hx.proP
  have := hF.toProfin
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U W hU hW hWU hn ω
  rcases hWU.eq_or_lt with rfl | hlt
  · exact ⟨ω, refl _ _ _ fun _ _ _ => rfl⟩
  obtain ⟨V, hWV, hVU, hV, hi⟩ := exists_between hF hU hW hlt
  obtain ⟨n', z, hz, hq'⟩ := exists_basis_subgroup hx hq hU
  have hj := isIndexP_inclLe hVU hV hi
  obtain ⟨ω₁, h₁⟩ := exists_isStep hq' hz hj ω
  have h2 := Subgroup.relIndex_mul_relIndex W V U hWV hVU
  obtain ⟨τ, hτ⟩ := ih (W.relIndex V) (by
    rw [← hn, ← h2, hi]
    exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (relIndex_ne_zero hW)) hp.1.one_lt)
    hV hW hWV rfl ω₁
  exact ⟨τ, step _ _ _ hVU _ _ _ hj h₁ hτ⟩

theorem not_step {U V : Subgroup F} (h : V ≤ U) (hi : IsIndexP p (inclLe h)) : ¬ U ≤ V := fun h' => by
  have h1 := hi.relIndex
  rw [Subgroup.relIndex_eq_one.2 h'] at h1
  exact hp.1.one_lt.ne h1

/-- **The volume at the end of a chain does not depend on the chain.** -/
theorem unique (hp2 : p ≠ 2) {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    (hq : SignOK q (m + 1)) (n : ℕ) : ∀ {U W : Subgroup F}, IsOpen (U : Set F) →
      IsOpen (W : Set F) → W.relIndex U = n → ∀ {ω : Vol U q} {τ₁ τ₂ : Vol W q},
      Path q U ω W τ₁ → Path q U ω W τ₂ → Vol.Eqv τ₁ τ₂ := by
  have hF := hx.proP
  have := hF.toProfin
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U W hU hW hn ω τ₁ τ₂ h₁ h₂
  cases h₁ with
  | refl _ _ _ h =>
    cases h₂ with
    | refl _ _ _ h' => exact h.symm.trans h'
    | step _ V _ hVU _ ω₂ _ hi hs hP => exact absurd hP.le (not_step hVU hi)
  | step _ V₁ _ hV₁ _ ω₁ _ hi₁ hs₁ hP₁ =>
    cases h₂ with
    | refl _ _ _ h' => exact absurd hP₁.le (not_step hV₁ hi₁)
    | step _ V₂ _ hV₂ _ ω₂ _ hi₂ hs₂ hP₂ =>
      obtain ⟨n', z, hz, hq'⟩ := exists_basis_subgroup hx hq hU
      have hlt : ∀ {V : Subgroup F} (h : V ≤ U), IsIndexP p (inclLe h) → W ≤ V →
          W.relIndex V < n := fun {V} h hi hWV => by
        have h2 := Subgroup.relIndex_mul_relIndex W V U hWV h
        rw [← hn, ← h2, hi.relIndex]
        exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero (relIndex_ne_zero hW)) hp.1.one_lt
      have hV₁o := isOpen_of_inclLe hU hi₁.emb
      have hV₂o := isOpen_of_inclLe hU hi₂.emb
      by_cases hV : V₁ = V₂
      · subst hV
        exact ih _ (hlt hV₁ hi₁ hP₁.le) hV₁o hW rfl
          (hP₁.congr_left (hs₁.unique hz hi₁ hs₂ fun _ _ _ => rfl)) hP₂
      -- the intersection
      let X := V₁ ⊓ V₂
      have hXo : IsOpen (X : Set F) := hV₁o.inter hV₂o
      have hUP := hF.of_isOpen hU
      have hN₁ := hUP.normal_of_index hi₁.emb.isOpen_range hi₁.index
      have hN₂ := hUP.normal_of_index hi₂.emb.isOpen_range hi₂.index
      have hrel : ∀ {V V' : Subgroup F} (h : V ≤ U) (h' : V' ≤ U), IsIndexP p (inclLe h) →
          IsIndexP p (inclLe h') → V ≠ V' → (V ⊓ V').relIndex V = p := by
        intro V V' h h' hi hi' hne
        have hN := hUP.normal_of_index hi'.emb.isOpen_range hi'.index
        rw [range_inclLe] at hN
        rw [inf_comm, Subgroup.inf_relIndex_right]
        have hd : V'.relIndex V ∣ p := by
          rw [← hi'.relIndex, ← Subgroup.relIndex_subgroupOf h]
          exact Subgroup.relIndex_dvd_index_of_normal _ _
        refine ((Nat.dvd_prime hp.1).1 hd).resolve_left fun h1 => hne ?_
        have hle := Subgroup.relIndex_eq_one.1 h1
        have h3 := Subgroup.relIndex_mul_relIndex V V' U hle h'
        rw [hi.relIndex, hi'.relIndex] at h3
        have h4 : V.relIndex V' = 1 := Nat.eq_of_mul_eq_mul_right hp.1.pos (h3.trans (one_mul p).symm)
        exact le_antisymm hle (Subgroup.relIndex_eq_one.1 h4)
      have hX₁ := isIndexP_inclLe (inf_le_left : X ≤ V₁) hXo (hrel hV₁ hV₂ hi₁ hi₂ hV)
      have hX₂ := isIndexP_inclLe (p := p) (inf_le_right : X ≤ V₂) hXo
        ((congrArg (Subgroup.relIndex · V₂) (inf_comm V₁ V₂)).trans
          (hrel hV₂ hV₁ hi₂ hi₁ (Ne.symm hV)))
      obtain ⟨n₁, z₁, hz₁, hq₁⟩ := exists_basis_subgroup hx hq hV₁o
      obtain ⟨n₂, z₂, hz₂, hq₂⟩ := exists_basis_subgroup hx hq hV₂o
      obtain ⟨σ₁, hσ₁⟩ := exists_isStep hq₁ hz₁ hX₁ ω₁
      obtain ⟨σ₂, hσ₂⟩ := exists_isStep hq₂ hz₂ hX₂ ω₂
      have hd : Vol.Eqv σ₁ σ₂ := diamond hp2 hq' hz hi₁ hi₂ hX₁ hX₂ (fun _ => rfl)
        (fun h => hV (by
          rw [range_inclLe, range_inclLe, Subgroup.subgroupOf_inj, inf_eq_left.2 hV₁,
            inf_eq_left.2 hV₂] at h
          exact h))
        (fun u h1 h2 => ⟨⟨u, (mem_range_inclLe hV₁ u).1 h1, (mem_range_inclLe hV₂ u).1 h2⟩, rfl⟩)
        hs₁ hσ₁ hs₂ hσ₂
      have hWX : W ≤ X := le_inf hP₁.le hP₂.le
      obtain ⟨τ, hτ⟩ := exists_path hx hq _ hXo hW hWX rfl σ₁
      have e1 := ih _ (hlt hV₁ hi₁ hP₁.le) hV₁o hW rfl hP₁
        (step _ _ _ inf_le_left _ _ _ hX₁ hσ₁ hτ)
      have e2 := ih _ (hlt hV₂ hi₂ hP₂.le) hV₂o hW rfl hP₂
        (step _ _ _ inf_le_right _ _ _ hX₂ hσ₂ (hτ.congr_left hd))
      exact e1.trans e2.symm

end Path

/-- A family of volumes on the open subgroups of `F` that is compatible with subgroups of index
`p`. -/
theorem exists_family (hp2 : p ≠ 2) {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    (hq : SignOK q (m + 1)) : ∃ ω : ∀ U : Subgroup F, IsOpen (U : Set F) → Vol U q,
      ∀ (U V : Subgroup F) (h : V ≤ U) (hU : IsOpen (U : Set F)) (hV : IsOpen (V : Set F)),
        IsIndexP p (inclLe h) → IsStep (inclLe h) (ω U hU) (ω V hV) := by
  have hT : IsOpen ((⊤ : Subgroup F) : Set F) := isOpen_univ
  obtain ⟨n, z, hz, -⟩ := exists_basis_subgroup hx hq hT
  obtain ⟨ω₀, -⟩ := Vol.exists_val q hz 1
  choose ω hω using fun (U : Subgroup F) (hU : IsOpen (U : Set F)) =>
    Path.exists_path hx hq _ hT hU le_top rfl ω₀
  refine ⟨ω, fun U V h hU hV hi => ?_⟩
  obtain ⟨n', z', hz', hq'⟩ := exists_basis_subgroup hx hq hU
  obtain ⟨τ, hτ⟩ := exists_isStep hq' hz' hi (ω U hU)
  have h1 := Path.unique hp2 hx hq _ hT hV rfl (hω V hV)
    ((hω U hU).trans (Path.step _ _ _ h _ _ _ hi hτ (Path.refl _ _ _ fun _ _ _ => rfl)))
  exact fun m' y hy hyV w hw =>
    (h1 _ _ ((hw.isFreeProP hy hi hyV).reindex _)).trans (hτ m' y hy hyV w hw)

/-! ### Volumes for open embeddings -/

/-- **Canonical volumes.**  There is a volume `ω j` on `V` for every open embedding `j : V → F`,
compatible with subgroups of index `p` and with isomorphisms. -/
theorem exists_canonical (hp2 : p ≠ 2) {m : ℕ} {x : Fin (m + 1) → F} (hx : IsFreeProP p x)
    (hq : SignOK q (m + 1)) :
    ∃ ω : ∀ (V : Type) [Group V] [TopologicalSpace V] (j : V →ₜ* F), Topology.IsOpenEmbedding j →
        Vol V q,
      (∀ (V W : Type) [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] (j : V →ₜ* F)
        (hj : Topology.IsOpenEmbedding j) (i : W →ₜ* V) (_ : IsIndexP p i)
        (hji : Topology.IsOpenEmbedding (j.comp i)), IsStep i (ω V j hj) (ω W (j.comp i) hji)) ∧
      ∀ (V W : Type) [Group V] [TopologicalSpace V] [Group W] [TopologicalSpace W] (j : V →ₜ* F)
        (hj : Topology.IsOpenEmbedding j) (e : W ≃ₜ* V)
        (hje : Topology.IsOpenEmbedding (j.comp (e : W →ₜ* V))),
        Vol.push e (ω W (j.comp (e : W →ₜ* V)) hje) = ω V j hj := by
  obtain ⟨τ, hτ⟩ := exists_family hp2 hx hq
  let ω : ∀ (V : Type) [Group V] [TopologicalSpace V] (j : V →ₜ* F), Topology.IsOpenEmbedding j →
      Vol V q := fun V _ _ j hj => Vol.push (embEquiv hj).symm (τ _ hj.isOpen_range)
  refine ⟨ω, ?_, ?_⟩
  · intro V W _ _ _ _ j hj i hi hji
    have hle : (j.comp i).toMonoidHom.range ≤ j.toMonoidHom.range := by
      rintro _ ⟨w, rfl⟩; exact ⟨i w, rfl⟩
    refine IsStep.push (j := inclLe hle) (e := (embEquiv hj).symm) (β := (embEquiv hji).symm)
      (fun u => ?_) (hτ _ _ hle hj.isOpen_range hji.isOpen_range ?_)
    · rw [ContinuousMulEquiv.eq_symm_apply]
      refine Subtype.ext ?_
      change (embEquiv hji ((embEquiv hji).symm u) : F) = u
      rw [(embEquiv hji).apply_symm_apply]
    · refine isIndexP_inclLe hle hji.isOpen_range ?_
      have h1 : (j.comp i).toMonoidHom.range = i.toMonoidHom.range.map j.toMonoidHom :=
        MonoidHom.range_comp _ _
      have h2 : j.toMonoidHom.range = (⊤ : Subgroup V).map j.toMonoidHom :=
        MonoidHom.range_eq_map _
      rw [h1, h2, Subgroup.relIndex_map_map_of_injective _ _ hj.injective, Subgroup.relIndex_top_right,
        hi.index]
  · intro V W _ _ _ _ j hj e hje
    have key : ∀ (R R' : Subgroup F) (hR : IsOpen (R : Set F)) (hR' : IsOpen (R' : Set F))
        (a : V ≃ₜ* R) (b : V ≃ₜ* R'), (∀ v, (a v : F) = b v) →
        Vol.push a.symm (τ R hR) = Vol.push b.symm (τ R' hR') := by
      intro R R' hR hR' a b hab
      obtain rfl : R = R' := by
        ext u
        exact ⟨fun hu => by
          have := hab (a.symm ⟨u, hu⟩)
          rw [a.apply_symm_apply] at this
          exact (show u = _ from this) ▸ (b _).2, fun hu => by
          have := hab (b.symm ⟨u, hu⟩)
          rw [b.apply_symm_apply] at this
          exact (show _ = u from this) ▸ (a _).2⟩
      obtain rfl : a = b := DFunLike.ext _ _ fun v => Subtype.ext (hab v)
      rfl
    refine Eq.trans ?_ (key _ _ hje.isOpen_range hj.isOpen_range (e.symm.trans (embEquiv hje))
      (embEquiv hj) fun v => ?_)
    · rfl
    · exact congrArg j (e.apply_symm_apply v)

end FreeProPPerfectAutomorphisms
