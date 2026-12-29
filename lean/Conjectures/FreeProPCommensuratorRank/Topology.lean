import Conjectures.FreeProPCommensuratorRank.FreeFactor
import Conjectures.FreeProPPerfectAutomorphisms.Commensurator
import Mathlib.GroupTheory.Commensurable
import Mathlib.Topology.Algebra.FilterBasis

/-!
# The topological group Comm(F)

`emb` is the homomorphism `F → Comm F` that sends `x` to the class of the conjugation by `x`.  The
images of the open subgroups of `F` are a basis of neighbourhoods of 1 for a group topology on
`Comm F`.  If `F` is free pro-`p` of finite rank at least 2, this topology is Hausdorff and `emb` is
an open embedding.

The file also contains Fact 4 (`eq_one_of_commute_emb`), Fact 5 (`exists_centralizing`) and Lemma 1
(`lemma1`, `lemma1_elements`).
-/

namespace FreeProPCommensuratorRank

open FreeProPPerfectAutomorphisms FreeProPPerfectAutomorphisms.LocalIso Topology Pointwise

variable {F : Type} [Group F] [TopologicalSpace F]

section Emb

variable [IsTopologicalGroup F]

omit [IsTopologicalGroup F] in
theorem isOpenEmbedding_id : IsOpenEmbedding (ContinuousMonoidHom.id F) := IsOpenEmbedding.id

/-- Conjugation by `x`, as a continuous homomorphism. -/
def conjHom (x : F) : F →ₜ* F :=
  { (MulAut.conj x).toMonoidHom with
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const }

theorem conjHom_apply (x u : F) : conjHom x u = x * u * x⁻¹ := rfl

theorem isOpenEmbedding_conjHom (x : F) : IsOpenEmbedding (conjHom x) :=
  ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight x⁻¹)).isOpenEmbedding

/-- Conjugation by `x` as an isomorphism between open subgroups. -/
noncomputable def conjIso (x : F) : LocalIso F := span isOpenEmbedding_id (isOpenEmbedding_conjHom x)

theorem conjIso_rel {x u v : F} : (conjIso x).Rel u v ↔ x * u * x⁻¹ = v := by
  refine (span_rel _ _).trans ⟨?_, fun h => ⟨u, rfl, h⟩⟩
  rintro ⟨w, rfl, rfl⟩
  rfl

/-- The homomorphism `F → Comm F` given by conjugation. -/
noncomputable def emb : F →* Comm F where
  toFun x := commOf (conjIso x)
  map_one' := commOf_eq fun u v h => (ofAut_one_rel _).2 ⟨trivial, by simpa using conjIso_rel.1 h⟩
  map_mul' x y := commOf_eq fun u v h => comp_rel.2 ⟨y * u * y⁻¹, conjIso_rel.2 rfl,
    conjIso_rel.2 (by rw [← conjIso_rel.1 h]; group)⟩

/-- In `Comm F` the conjugate `g * u * g⁻¹` is the value `g(u)`, for `u` in the domain of `g`. -/
theorem conj_emb (g : LocalIso F) {u v : F} (h : g.Rel u v) :
    commOf g * emb u * (commOf g)⁻¹ = emb v := by
  rw [mul_inv_eq_iff_eq_mul]
  refine commOf_eq fun a b hab => ?_
  obtain ⟨c, h1, h2⟩ := comp_rel.1 hab
  obtain rfl := conjIso_rel.1 h1
  obtain ⟨hu, rfl⟩ := h
  obtain ⟨hc, rfl⟩ := h2
  have ha : a ∈ g.src := by
    have := g.src.mul_mem (g.src.mul_mem (g.src.inv_mem hu) hc) hu
    simpa [mul_assoc] using this
  refine comp_rel.2 ⟨_, ⟨ha, rfl⟩, conjIso_rel.2 ?_⟩
  have h3 : (⟨u * a * u⁻¹, hc⟩ : g.src) = ⟨u, hu⟩ * ⟨a, ha⟩ * ⟨u, hu⟩⁻¹ := rfl
  rw [h3, map_mul, map_mul, map_inv]
  rfl

omit [IsTopologicalGroup F] in
theorem commOf_surjective (g : Comm F) : ∃ φ : LocalIso F, commOf φ = g := Quotient.exists_rep g

omit [IsTopologicalGroup F] in
/-- An element of `Comm F` is 1 if it fixes the elements of an open subgroup. -/
theorem commOf_eq_one {g : LocalIso F} {U : Subgroup F} (hU : IsOpen (U : Set F))
    (h : ∀ u ∈ U, g.Rel u u) : commOf g = 1 :=
  Quotient.sound ⟨U, hU, fun u hu => ⟨u, h u hu, (ofAut_one_rel _).2 ⟨trivial, rfl⟩⟩⟩

/-- For `g` in `Comm F` and an open subgroup `U` there is an open subgroup `V` with
`g V g⁻¹ ⊆ U`. -/
theorem exists_conj_mem (g : Comm F) {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    ∃ V : Subgroup F, IsOpen (V : Set F) ∧ ∀ v ∈ V, ∃ u ∈ U, g * emb v * g⁻¹ = emb u := by
  obtain ⟨φ, rfl⟩ := commOf_surjective g
  refine ⟨(comp (ofAut hU 1) φ).src, (comp _ _).isOpen_src, fun v hv => ?_⟩
  obtain ⟨w, hw⟩ := exists_rel _ hv
  obtain ⟨u, h1, h2⟩ := comp_rel.1 hw
  exact ⟨u, ((ofAut_one_rel hU).1 h2).1, conj_emb φ h1⟩

end Emb

/-! ### The topology -/

section Topology

variable (F) in
/-- The images of the open subgroups of `F`. -/
@[instance_reducible] noncomputable def basis [Profin F] : GroupFilterBasis (Comm F) where
  sets := {S | ∃ U : Subgroup F, IsOpen (U : Set F) ∧ S = emb '' (U : Set F)}
  nonempty := ⟨_, ⊤, isOpen_univ, rfl⟩
  inter_sets := by
    rintro _ _ ⟨U, hU, rfl⟩ ⟨V, hV, rfl⟩
    exact ⟨_, ⟨U ⊓ V, hU.inter hV, rfl⟩, Set.subset_inter (Set.image_mono inf_le_left)
      (Set.image_mono inf_le_right)⟩
  one' := by
    rintro _ ⟨U, -, rfl⟩
    exact ⟨1, U.one_mem, map_one _⟩
  mul' := by
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨_, ⟨U, hU, rfl⟩, ?_⟩
    rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u * v, U.mul_mem hu hv, map_mul _ _ _⟩
  inv' := by
    rintro _ ⟨U, hU, rfl⟩
    refine ⟨_, ⟨U, hU, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨u⁻¹, U.inv_mem hu, map_inv _ _⟩
  conj' := by
    rintro g _ ⟨U, hU, rfl⟩
    obtain ⟨V, hV, h⟩ := exists_conj_mem g hU
    refine ⟨_, ⟨V, hV, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨u, hu, h1⟩ := h v hv
    exact ⟨u, hu, h1.symm⟩

/-- The topology of `Comm F`: the images of the open subgroups of `F` are a basis of neighbourhoods
of 1. -/
noncomputable instance [Profin F] : TopologicalSpace (Comm F) := (basis F).topology

instance [Profin F] : IsTopologicalGroup (Comm F) := (basis F).isTopologicalGroup

variable [Profin F]

theorem hasBasis_nhds_one : (𝓝 (1 : Comm F)).HasBasis
    (fun U : Subgroup F => IsOpen (U : Set F)) fun U => emb '' (U : Set F) := by
  refine ⟨fun t => (basis F).nhds_one_hasBasis.mem_iff.trans ?_⟩
  constructor
  · rintro ⟨_, ⟨U, hU, rfl⟩, h⟩
    exact ⟨U, hU, h⟩
  · rintro ⟨U, hU, h⟩
    exact ⟨_, ⟨U, hU, rfl⟩, h⟩

theorem continuous_emb : Continuous (emb : F →* Comm F) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  refine hasBasis_nhds_one.tendsto_right_iff.2 fun U hU => ?_
  exact Filter.eventually_of_mem (hU.mem_nhds U.one_mem) fun u hu => ⟨u, hu, rfl⟩

theorem isOpen_map_emb {U : Subgroup F} (hU : IsOpen (U : Set F)) :
    IsOpen ((U.map emb : Subgroup (Comm F)) : Set (Comm F)) :=
  Subgroup.isOpen_of_mem_nhds _ (g := 1) (hasBasis_nhds_one.mem_of_mem hU)

theorem isOpen_range_emb : IsOpen ((emb : F →* Comm F).range : Set (Comm F)) := by
  rw [MonoidHom.range_eq_map]
  exact isOpen_map_emb isOpen_univ

theorem isCompact_range_emb : IsCompact ((emb : F →* Comm F).range : Set (Comm F)) :=
  isCompact_range continuous_emb

/-- A subgroup of `Comm F` is open if it contains the image of an open subgroup of `F`. -/
theorem isOpen_of_le {C : Subgroup (Comm F)} {U : Subgroup F} (hU : IsOpen (U : Set F))
    (h : ∀ u ∈ U, emb u ∈ C) : IsOpen (C : Set (Comm F)) := by
  refine Subgroup.isOpen_mono (H₁ := U.map emb) ?_ (isOpen_map_emb hU)
  rintro _ ⟨u, hu, rfl⟩
  exact h u hu

end Topology

/-! ### The free pro-`p` case -/

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {x : Fin (m + 1) → F}

theorem emb_injective [IsTopologicalGroup F] (hm : m ≠ 0) (hx : IsFreeProP p x) :
    Function.Injective (emb : F →* Comm F) := by
  refine (injective_iff_map_eq_one _).2 fun u hu => ?_
  obtain ⟨W, hW, h⟩ := Quotient.exact hu
  refine eq_one_of_commute hm hx hW fun w hw => ?_
  obtain ⟨v, h1, h2⟩ := h w hw
  obtain rfl := ((ofAut_one_rel _).1 h2).2
  exact mul_inv_eq_iff_eq_mul.1 (conjIso_rel.1 h1)

/-- **Fact 4.** The centralizer in `Comm F` of an open subgroup of `F` is trivial. -/
theorem eq_one_of_commute_emb [IsTopologicalGroup F] (hm : m ≠ 0) (hx : IsFreeProP p x)
    {U : Subgroup F} (hU : IsOpen (U : Set F)) {g : Comm F} (h : ∀ u ∈ U, g * emb u = emb u * g) :
    g = 1 := by
  obtain ⟨φ, rfl⟩ := commOf_surjective g
  refine commOf_eq_one (hU.inter φ.isOpen_src) (U := U ⊓ φ.src) fun u hu => ?_
  obtain ⟨v, hv⟩ := exists_rel φ hu.2
  have h1 := conj_emb φ hv
  rw [h u hu.1, mul_inv_cancel_right] at h1
  rwa [← emb_injective hm hx h1] at hv

theorem t2Space_comm [Profin F] (hm : m ≠ 0) (hx : IsFreeProP p x) : T2Space (Comm F) := by
  refine IsTopologicalGroup.t2Space_of_one_sep fun g hg => ?_
  by_cases h : g ∈ (emb : F →* Comm F).range
  · obtain ⟨u, rfl⟩ := h
    have hu : u ≠ 1 := by rintro rfl; exact hg (map_one _)
    obtain ⟨N, hN⟩ := exists_openNormal_le (isOpen_compl_singleton (x := u)) hu.symm
    refine ⟨_, hasBasis_nhds_one.mem_of_mem (i := N.toSubgroup) N.isOpen', ?_⟩
    rintro ⟨v, hv, h1⟩
    exact hN hv (emb_injective hm hx h1)
  · exact ⟨_, isOpen_range_emb.mem_nhds (Subgroup.one_mem _), h⟩

/-- `F` is an open subgroup of `Comm F`, with its own topology. -/
theorem isOpenEmbedding_emb [Profin F] (hm : m ≠ 0) (hx : IsFreeProP p x) :
    IsOpenEmbedding (emb : F →* Comm F) := by
  have := t2Space_comm hm hx
  exact ⟨(continuous_emb.isClosedEmbedding (emb_injective hm hx)).isEmbedding, isOpen_range_emb⟩

/-- **Fact 5.** If `C` is part of a basis of an open subgroup, with further basis elements, then a
nontrivial element of `Comm F` commutes with `C`. -/
theorem exists_centralizing [IsTopologicalGroup F] {W : Subgroup F} {ι : Type}
    {c : ι → F} {s : ℕ} (h : HasPart p W c (s + 1)) :
    ∃ g : Comm F, g ≠ 1 ∧ ∀ i, g * emb (c i) = emb (c i) * g := by
  obtain ⟨U, hU, -, z, hz, hzc⟩ := h.exists_option
  obtain ⟨φ, hφ, -⟩ := hz.lift U hz.proP fun o => o.elim (z none)⁻¹ fun i => z (some i)
  have h1 : φ.comp φ = ContinuousMonoidHom.id U := by
    refine (hz.lift U hz.proP z).unique (Option.rec ?_ fun i => ?_) fun _ => rfl
    · change φ (φ (z none)) = _
      rw [hφ, Option.elim_none, map_inv, hφ, Option.elim_none, inv_inv]
    · change φ (φ (z (some i))) = _
      rw [hφ, Option.elim_some, hφ, Option.elim_some]
  let α : U ≃ₜ* U :=
    { toFun := φ, invFun := φ, left_inv := DFunLike.congr_fun h1, right_inv := DFunLike.congr_fun h1,
      map_mul' := map_mul φ, continuous_toFun := φ.continuous_toFun,
      continuous_invFun := φ.continuous_toFun }
  refine ⟨commOf (ofAut hU α), fun hne => ?_, fun i => ?_⟩
  · obtain ⟨V, hV, h⟩ := Quotient.exact hne
    have := hz.proP.toProfin
    obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (index_ne_zero_of_isOpen (U := V.comap U.subtype) (hV.preimage continuous_subtype_val))
      (z none)
    obtain ⟨v, ⟨h2, h3⟩, h4⟩ := h _ hm
    have h5 : φ (z none ^ n) = z none ^ n :=
      Subtype.ext (h3.trans ((ofAut_one_rel _).1 h4).2.symm)
    rw [map_pow, hφ, Option.elim_none, inv_pow, inv_eq_iff_mul_eq_one, ← pow_add] at h5
    exact basis_pow_ne_one hz none (by omega) h5
  · have h2 : (ofAut hU α).Rel (c i) (c i) := by
      rw [← hzc i]
      exact ⟨(z _).2, congrArg Subtype.val (hφ (some (Sum.inl i)))⟩
    exact mul_inv_eq_iff_eq_mul.1 (conj_emb _ h2)

/-- **Lemma 1, for bases.** Two families with the same index set that are parts of bases of open
subgroups, each with further basis elements, are conjugate in `Comm F`. -/
theorem exists_conj_of_hasPart (hx : IsFreeProP p x) {W W' : Subgroup F}
    {ι : Type} [Finite ι] {c c' : ι → F} {s s' : ℕ} (h : HasPart p W c (s + 1))
    (h' : HasPart p W' c' (s' + 1)) : ∃ φ : LocalIso F, ∀ i, φ.Rel (c i) (c' i) := by
  wlog hle : Nat.card ι + s ≤ Nat.card ι + s' generalizing W W' c c' s s'
  · obtain ⟨φ, hφ⟩ := this h' h (by omega)
    exact ⟨φ.inv, fun i => inv_rel.2 (hφ i)⟩
  obtain ⟨k, hk⟩ := h.card_eq hx
  obtain ⟨l, hl⟩ := h'.card_eq hx
  have hk' : Nat.card ι + s = p ^ k * m := by omega
  have hl' : Nat.card ι + s' = p ^ l * m := by omega
  obtain ⟨n, hn⟩ : ∃ n, Nat.card ι + s' = p ^ n * (Nat.card ι + s) := by
    by_cases hm : m = 0
    · exact ⟨0, by rw [hk', hl', hm]; simp⟩
    · have h1 : p ^ k ≤ p ^ l := by
        rw [hk', hl'] at hle
        exact Nat.le_of_mul_le_mul_right hle (Nat.pos_of_ne_zero hm)
      have h2 := (Nat.pow_le_pow_iff_right hp.1.one_lt).1 h1
      exact ⟨l - k, by rw [hk', hl', ← mul_assoc, ← pow_add, Nat.sub_add_cancel h2]⟩
  obtain ⟨t, h1, h2⟩ := h.iterate n
  obtain rfl : t = s' := by omega
  obtain ⟨U, hU, -, z, hz, hzc⟩ := h1
  obtain ⟨U', hU', -, z', hz', hzc'⟩ := h'
  obtain ⟨e, he⟩ := hz.exists_aut_of_basis hz'
  refine ⟨⟨U, U', hU, hU', e⟩, fun i => ?_⟩
  rw [← hzc, ← hzc']
  exact ⟨(z _).2, congrArg Subtype.val (he _)⟩

/-- A nontrivial element is part of a basis with further basis elements, if the rank is at least 2.
-/
theorem hasPart_singleton_succ (hm : m ≠ 0) (hx : IsFreeProP p x) {W : Subgroup F}
    (hW : IsOpen (W : Set F)) {u : F} (hu : u ≠ 1) (huW : u ∈ W) :
    ∃ s, HasPart p W (fun _ : Fin 1 => u) (s + 1) := by
  obtain ⟨s, hs⟩ := hasPart_singleton hx hW hu huW
  obtain ⟨k, hk⟩ := hs.card_eq hx
  have : p ^ k * m ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.1.ne_zero) hm
  rw [Nat.card_fin] at hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := s) (by omega)
  exact ⟨t, hs⟩

/-- **Lemma 1, second part.** Any two nontrivial elements of `F` are conjugate in `Comm F`. -/
theorem lemma1_elements [IsTopologicalGroup F] (hm : m ≠ 0) (hx : IsFreeProP p x) {u v : F}
    (hu : u ≠ 1) (hv : v ≠ 1) : ∃ g : Comm F, g * emb u * g⁻¹ = emb v := by
  obtain ⟨s, hs⟩ := hasPart_singleton_succ hm hx isOpen_univ hu (Subgroup.mem_top u)
  obtain ⟨s', hs'⟩ := hasPart_singleton_succ hm hx isOpen_univ hv (Subgroup.mem_top v)
  obtain ⟨φ, hφ⟩ := exists_conj_of_hasPart hx hs hs'
  exact ⟨commOf φ, conj_emb φ (hφ 0)⟩

/-- **Lemma 1, first part.** Let `C` and `C'` be closed subgroups of infinite index of `F`, free
pro-`p` on finite families with the same index set.  Then `g C g⁻¹ = C'` for some `g` in `Comm F`.
-/
theorem lemma1 [Profin F] (hm : m ≠ 0) (hx : IsFreeProP p x) {C C' : Subgroup F}
    (hC : IsClosed (C : Set F)) (hC' : IsClosed (C' : Set F)) (hi : C.index = 0) (hi' : C'.index = 0)
    {r : ℕ}
    {c : Fin r → C} {c' : Fin r → C'} (hc : IsFreeProP p c) (hc' : IsFreeProP p c') :
    ∃ g : Comm F, MulAut.conj g • C.map emb = C'.map emb := by
  have := t2Space_comm hm hx
  have key : ∀ {C : Subgroup F} (_ : IsClosed (C : Set F)) (_ : C.index = 0) {c : Fin r → C}
      (_ : IsFreeProP p c), ∃ s, HasPart p ⊤ (fun i => (c i : F)) (s + 1) := by
    intro C hC hi c hc
    obtain ⟨s, hs⟩ := hasPart_of_basis hx hc
    have h1 := hs.index_eq_zero_iff.1 (by rwa [cl_eq_of_generates hC hc.generates])
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h1
    exact ⟨t, hs⟩
  obtain ⟨s, hs⟩ := key hC hi hc
  obtain ⟨s', hs'⟩ := key hC' hi' hc'
  obtain ⟨φ, hφ⟩ := exists_conj_of_hasPart hx hs hs'
  have hle : ∀ {D D' : Subgroup F} {d : Fin r → D} {d' : Fin r → D'} (_ : IsClosed (D : Set F))
      (_ : IsClosed (D' : Set F)) (_ : Generates d) {g : Comm F}
      (_ : ∀ i, g * emb (d i : F) * g⁻¹ = emb (d' i : F)),
      MulAut.conj g • D.map emb ≤ D'.map emb := by
    intro D D' d d' hD hD' hd g h
    have h1 : IsClosed ((D'.map emb : Subgroup (Comm F)) : Set (Comm F)) :=
      (hD'.isCompact.image continuous_emb).isClosed
    have h2 := cl_le (c := fun i => (d i : F))
      (T := ((D'.map emb).comap (MulAut.conj g).toMonoidHom).comap emb)
      (h1.preimage ((continuous_const.mul continuous_emb).mul continuous_const))
      fun i => ⟨d' i, (d' i).2, (h i).symm⟩
    rw [cl_eq_of_generates hD hd] at h2
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact h2 hu
  refine ⟨commOf φ, le_antisymm (hle hC hC' hc.generates fun i => conj_emb φ (hφ i)) ?_⟩
  rw [Subgroup.subset_pointwise_smul_iff, ← map_inv]
  refine hle (d' := c) hC' hC hc'.generates fun i => ?_
  rw [← conj_emb φ (hφ i)]
  group

end FreeProPCommensuratorRank
