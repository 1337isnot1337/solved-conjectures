import Conjectures.FreeProPCommensuratorRank.Topology
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Closed commensurated subgroups

`IsCommensurated H` says that `H` and `g H g⁻¹` are commensurable for every `g`.  The file contains
Lemma 2 (`lemma2`): a nontrivial closed subgroup of `F` that is commensurated in `Comm F` is open.
-/

open Topology Pointwise

namespace FreeProPCommensuratorRank

open FreeProPPerfectAutomorphisms FreeProPPerfectAutomorphisms.LocalIso

/-! ### Commensurable subgroups -/

section Group

variable {G G' : Type} [Group G] [Group G']

/-- `H ⊓ g H g⁻¹` has finite index in `H` and in `g H g⁻¹`, for every `g`. -/
def IsCommensurated (H : Subgroup G) : Prop :=
  ∀ g : G, Subgroup.Commensurable (MulAut.conj g • H) H

/-- The definition in terms of the intersection. -/
theorem isCommensurated_iff {H : Subgroup G} : IsCommensurated H ↔
    ∀ g : G, (H ⊓ MulAut.conj g • H).relIndex H ≠ 0 ∧
      (H ⊓ MulAut.conj g • H).relIndex (MulAut.conj g • H) ≠ 0 := by
  refine forall_congr' fun g => ?_
  rw [Subgroup.inf_relIndex_left, Subgroup.inf_relIndex_right]
  simp only [Subgroup.Commensurable, Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero]

theorem mem_conj_smul {g h : G} {H : Subgroup G} : h ∈ MulAut.conj g • H ↔ g⁻¹ * h * g ∈ H := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  change g⁻¹ * h * g⁻¹⁻¹ ∈ H ↔ _
  rw [inv_inv]

/-- One of the two conditions, for all `g`, is enough. -/
theorem IsCommensurated.of_relIndex {H : Subgroup G}
    (h : ∀ g : G, (MulAut.conj g • H).IsFiniteRelIndex H) : IsCommensurated H := fun g => by
  refine ⟨h g, ?_⟩
  have h1 := (h g⁻¹).map (MulAut.conj g).toMonoidHom
  convert h1 using 1
  · ext u
    rw [Subgroup.mem_map_equiv, mem_conj_smul]
    simp [mul_assoc]
  · rfl

theorem IsCommensurated.inf {H K : Subgroup G} (hH : IsCommensurated H) (hK : IsCommensurated K) :
    IsCommensurated (H ⊓ K) := by
  refine IsCommensurated.of_relIndex fun g => ?_
  rw [Subgroup.smul_inf]
  have := (hH g).1
  have := (hK g).1
  exact (Subgroup.isFiniteRelIndex_of_le_right _ inf_le_left).inf
    (Subgroup.isFiniteRelIndex_of_le_right _ inf_le_right)

theorem IsCommensurated.map_equiv {H : Subgroup G} (hH : IsCommensurated H) (ψ : G ≃* G') :
    IsCommensurated (H.map ψ.toMonoidHom) := fun g => by
  obtain ⟨g, rfl⟩ := ψ.surjective g
  convert (hH g).map ψ.toMonoidHom using 1
  ext u
  obtain ⟨u, rfl⟩ := ψ.surjective u
  rw [mem_conj_smul, Subgroup.mem_map_equiv, Subgroup.mem_map_equiv, mem_conj_smul]
  simp

/-- A subgroup has finite relative index if finitely many cosets cover. -/
theorem isFiniteRelIndex_of_cover {H K : Subgroup G} {S : Set G} (hS : S.Finite)
    (h : ∀ k ∈ K, ∃ s ∈ S, s⁻¹ * k ∈ H) : H.IsFiniteRelIndex K := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient]
  choose s hs hsH using fun k : K => h k k.2
  have := hS.to_subtype
  refine Finite.of_injective (fun q : K ⧸ H.subgroupOf K => (⟨s q.out, hs _⟩ : S)) fun q q' hq => ?_
  have h1 : s q.out = s q'.out := congrArg Subtype.val hq
  rw [← q.out_eq', ← q'.out_eq']
  refine QuotientGroup.eq.2 ?_
  have h2 := H.mul_mem (H.inv_mem (hsH q.out)) (h1 ▸ hsH q'.out)
  rw [Subgroup.mem_subgroupOf]
  convert h2 using 1
  simp [mul_assoc]

/-- Representatives of the cosets. -/
theorem exists_cover {H K : Subgroup G} (h : H.IsFiniteRelIndex K) :
    ∃ S : Set G, S.Finite ∧ S ⊆ K ∧ ∀ k ∈ K, ∃ s ∈ S, s⁻¹ * k ∈ H := by
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex, Subgroup.finiteIndex_iff_finite_quotient] at h
  refine ⟨Set.range fun q : K ⧸ H.subgroupOf K => (q.out : G), Set.finite_range _, ?_, fun k hk => ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact q.out.2
  · refine ⟨_, ⟨((⟨k, hk⟩ : K) : K ⧸ H.subgroupOf K), rfl⟩, ?_⟩
    have h1 : (((⟨k, hk⟩ : K) : K ⧸ H.subgroupOf K).out : K ⧸ H.subgroupOf K) = (⟨k, hk⟩ : K) :=
      Quotient.out_eq' _
    exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h1)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The closure of a subgroup of finite index has finite index in the closure. -/
theorem isFiniteRelIndex_closure {H K : Subgroup G} (h : H.IsFiniteRelIndex K) :
    H.topologicalClosure.IsFiniteRelIndex K.topologicalClosure := by
  obtain ⟨S, hS, -, h1⟩ := exists_cover h
  refine isFiniteRelIndex_of_cover hS ?_
  have h2 : IsClosed (⋃ s ∈ S, (fun k => s⁻¹ * k) ⁻¹' (H.topologicalClosure : Set G)) :=
    hS.isClosed_biUnion fun s _ =>
      H.isClosed_topologicalClosure.preimage (continuous_const.mul continuous_id)
  intro k hk
  have h3 := closure_minimal (s := (K : Set G)) (fun k hk => by
    obtain ⟨s, hs, h4⟩ := h1 k hk
    exact Set.mem_biUnion hs (H.le_topologicalClosure h4)) h2 hk
  obtain ⟨s, hs, h4⟩ := Set.mem_iUnion₂.1 h3
  exact ⟨s, hs, h4⟩

theorem commensurable_closure {H K : Subgroup G} (h : H.Commensurable K) :
    H.topologicalClosure.Commensurable K.topologicalClosure :=
  ⟨isFiniteRelIndex_closure h.1, isFiniteRelIndex_closure h.2⟩

theorem conj_smul_closure (g : G) (H : Subgroup G) :
    MulAut.conj g • H.topologicalClosure = (MulAut.conj g • H).topologicalClosure := by
  refine SetLike.coe_injective ?_
  exact ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).image_closure (H : Set G)

/-- The closure of a commensurated subgroup is commensurated. -/
theorem IsCommensurated.closure {H : Subgroup G} (h : IsCommensurated H) :
    IsCommensurated H.topologicalClosure := fun g => by
  rw [conj_smul_closure]
  exact commensurable_closure (h g)

theorem isClosed_conj_smul {H : Subgroup G} (h : IsClosed (H : Set G)) (g : G) :
    IsClosed ((MulAut.conj g • H : Subgroup G) : Set G) :=
  ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)).isClosedMap _ h

end Group

/-! ### The subgroup `F` and Lemma 2 -/

variable {F : Type} [Group F] [TopologicalSpace F]

/-- `F` is commensurated in `Comm F`. -/
theorem isCommensurated_range [Profin F] : IsCommensurated (emb : F →* Comm F).range := by
  refine IsCommensurated.of_relIndex fun g => ?_
  obtain ⟨V, hV, h⟩ := exists_conj_mem g⁻¹ (U := ⊤) isOpen_univ
  have h1 : V.IsFiniteRelIndex ⊤ := by
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero, Subgroup.relIndex_top_right]
    exact index_ne_zero_of_isOpen hV
  have h2 := h1.map emb
  rw [← MonoidHom.range_eq_map] at h2
  have h3 : V.map emb ≤ MulAut.conj g • (emb : F →* Comm F).range := ?_
  · exact Subgroup.isFiniteRelIndex_of_le_left _ h3
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨u, -, hu⟩ := h v hv
  rw [mem_conj_smul]
  exact ⟨u, by rw [← hu, inv_inv]⟩

variable {p : ℕ} [hp : Fact p.Prime] {m : ℕ} {x : Fin (m + 1) → F}

/-- If an open subgroup has a basis whose first part lies in a set that is closed under conjugation
by `W`, there are such bases with arbitrarily many elements in this set. -/
theorem exists_hasPart_many {W : Subgroup F} {N : Set F} (hN : ∀ w ∈ W, ∀ u ∈ N, w * u * w⁻¹ ∈ N)
    {u : F} (hu : u ∈ N) {s : ℕ} (h : HasPart p W (fun _ : Fin 1 => u) (s + 1)) (n : ℕ) :
    ∃ (c : Fin (n + 1) → F) (s : ℕ), (∀ i, c i ∈ N) ∧ HasPart p W c (s + 1) := by
  induction n with
  | zero => exact ⟨_, s, fun _ => hu, h⟩
  | succ n ih =>
    obtain ⟨c, s, hc, h⟩ := ih
    obtain ⟨U, hU, hUW, z, hz, hzc⟩ := h.exists_option
    obtain ⟨V, hV, hle, -, w, hw, -, hw1⟩ := schreier_step hU hz
    have h2 := hp.1.two_le
    have h3 : n + 2 ≤ (n + 1) * p := by nlinarith
    obtain ⟨e⟩ : Nonempty (Fin (n + 2) ↪ Fin (n + 1) × ZMod p) := by
      have := Fintype.ofFinite (ZMod p)
      refine Function.Embedding.nonempty_of_card_le ?_
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ZMod.card]
      exact h3
    let e' : Fin (n + 2) ↪ Option ((Fin (n + 1) ⊕ Fin s) × ZMod p) :=
      ⟨fun i => some (Sum.inl (e i).1, (e i).2), fun i j hij => e.injective (Prod.ext_iff.2 (by
        simpa using hij))⟩
    refine ⟨fun i => w (e' i), (n + 1 + s) * p - (n + 2), fun i => ?_,
      HasPart.of_embedding hV (hle.trans hUW) hw e' (fun i => rfl) ?_⟩
    · change (w (some (Sum.inl (e i).1, (e i).2)) : F) ∈ N
      rw [hw1, hzc]
      exact hN _ (W.pow_mem (hUW (z none).2) _) _ (hc _)
    · have h4 : (n + 1) * p ≤ (n + 1 + s) * p := Nat.mul_le_mul_right _ (by omega)
      rw [Finite.card_option, Nat.card_prod, Nat.card_sum, Nat.card_zmod, Nat.card_fin,
        Nat.card_fin, Nat.card_fin]
      omega

/-- **Lemma 2.** Let `C` be a nontrivial closed subgroup of `F` that is commensurated in `Comm F`.
Then `C` is open in `F`. -/
theorem lemma2 [Profin F] (hm : m ≠ 0) (hx : IsFreeProP p x) {C : Subgroup F}
    (hC : IsClosed (C : Set F)) (h1 : C ≠ ⊥) (hcom : IsCommensurated (C.map emb)) :
    IsOpen (C : Set F) := by
  have hT2 := t2Space_comm hm hx
  have hinj := emb_injective hm hx
  obtain ⟨c, hcC, hc1⟩ : ∃ c ∈ C, c ≠ 1 := by
    by_contra h
    push Not at h
    exact h1 ((Subgroup.eq_bot_iff_forall C).2 h)
  -- powers
  have hpow : ∀ u : F, ∃ n : ℕ, u ^ (n + 1) ∈ C := by
    intro u
    by_cases hu : u = 1
    · exact ⟨0, by rw [hu, one_pow]; exact C.one_mem⟩
    obtain ⟨g, hg⟩ := lemma1_elements hm hx hc1 hu
    have h2 := (hcom g).2
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at h2
    obtain ⟨n, hn, -, h3⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h2 (a := emb u)
      (mem_conj_smul.2 ⟨c, hcC, by rw [← hg]; group⟩)
    obtain ⟨v, hv, h4⟩ := h3.1
    rw [← map_pow] at h4
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨k, hinj h4 ▸ hv⟩
  -- a coset of an open normal subgroup with a common exponent
  obtain ⟨n, a, V, haV⟩ : ∃ (n : ℕ) (a : F) (V : OpenNormalSubgroup F),
      ∀ v ∈ V.toSubgroup, (a * v) ^ (n + 1) ∈ C := by
    obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed
      (f := fun n : ℕ => {u : F | u ^ (n + 1) ∈ C}) (fun n => hC.preimage (continuous_pow _))
      (Set.eq_univ_of_forall fun u => Set.mem_iUnion.2 (hpow u))
    obtain ⟨V, hV⟩ := exists_openNormal_le (G := F)
      (isOpen_interior.preimage (continuous_const_mul a)) (by simpa using ha)
    exact ⟨n, a, V, fun v hv => interior_subset (s := {u : F | u ^ (n + 1) ∈ C}) (hV hv)⟩
  -- the normal part
  let N : Subgroup F :=
    { carrier := {u | u ∈ V.toSubgroup ∧ ∀ w ∈ V.toSubgroup, w * u * w⁻¹ ∈ C}
      one_mem' := ⟨V.toSubgroup.one_mem, fun w _ => by simp⟩
      mul_mem' := fun {u v} hu hv => ⟨V.toSubgroup.mul_mem hu.1 hv.1, fun w hw => by
        have := C.mul_mem (hu.2 w hw) (hv.2 w hw)
        convert this using 1; group⟩
      inv_mem' := fun {u} hu => ⟨V.toSubgroup.inv_mem hu.1, fun w hw => by
        have := C.inv_mem (hu.2 w hw)
        convert this using 1; group⟩ }
  have hNC : ∀ u ∈ N, u ∈ C := fun u hu => by simpa using hu.2 1 V.toSubgroup.one_mem
  have hNconj : ∀ w ∈ V.toSubgroup, ∀ u ∈ (N : Set F), w * u * w⁻¹ ∈ (N : Set F) :=
    fun w hw u hu => ⟨V.toSubgroup.mul_mem (V.toSubgroup.mul_mem hw hu.1) (V.toSubgroup.inv_mem hw),
      fun w' hw' => by
        have := hu.2 (w' * w) (V.toSubgroup.mul_mem hw' hw)
        convert this using 1; group⟩
  have hVc : IsClosed (V.toSubgroup : Set F) := Subgroup.isClosed_of_isOpen _ V.isOpen'
  have hNcl : IsClosed (N : Set F) := by
    have : (N : Set F) = (V.toSubgroup : Set F) ∩
        ⋂ w ∈ (V.toSubgroup : Set F), (fun u => w * u * w⁻¹) ⁻¹' (C : Set F) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_iInter₂]; rfl
    rw [this]
    exact hVc.inter (isClosed_biInter fun w _ =>
      hC.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  obtain ⟨u, huN, hu1⟩ : ∃ u ∈ N, u ≠ 1 := by
    obtain ⟨v, hv, hav⟩ : ∃ v ∈ V.toSubgroup, a * v ≠ 1 := by
      by_cases ha : a = 1
      · obtain ⟨k, hk, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
          (index_ne_zero_of_isOpen V.isOpen') c
        exact ⟨_, h2, by rw [ha, one_mul]; exact torsion_free hx hc1 hk.ne'⟩
      · exact ⟨1, V.toSubgroup.one_mem, by rwa [mul_one]⟩
    have hb := torsion_free hx hav (Nat.succ_ne_zero n)
    obtain ⟨k, hk, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
      (index_ne_zero_of_isOpen V.isOpen') ((a * v) ^ (n + 1))
    refine ⟨_, ⟨h2, fun w hw => ?_⟩, torsion_free hx hb hk.ne'⟩
    rw [← conj_pow, ← conj_pow]
    refine C.pow_mem ?_ _
    have h3 : w * (a * v) * w⁻¹ = a * (a⁻¹ * w * a * v * w⁻¹) := by group
    rw [h3]
    refine haV _ (V.toSubgroup.mul_mem (V.toSubgroup.mul_mem ?_ hv) (V.toSubgroup.inv_mem hw))
    simpa using V.isNormal'.conj_mem w hw a⁻¹
  -- a finitely generated complement
  obtain ⟨s, hs⟩ := hasPart_singleton_succ hm hx V.isOpen' hu1 huN.1
  obtain ⟨T, s', hTN, hT⟩ := exists_hasPart_many hNconj huN hs s
  obtain ⟨U, hU, hUV, z, hz, hzu⟩ := hs
  let d : Fin (s + 1) → F := fun i => z (Sum.inr i)
  have hd : HasPart p V.toSubgroup d (0 + 1) := HasPart.of_embedding hU hUV hz
    ⟨Sum.inr, Sum.inr_injective⟩ (fun _ => rfl) (by simp; omega)
  obtain ⟨φ, hφ⟩ := exists_conj_of_hasPart hx hT hd
  have hCc : IsClosed ((C.map emb : Subgroup (Comm F)) : Set (Comm F)) :=
    (hC.isCompact.image continuous_emb).isClosed
  have hY : cl d ≤ (MulAut.conj (commOf φ) • C.map emb).comap emb := by
    refine cl_le ((isClosed_conj_smul hCc _).preimage continuous_emb) fun i => ?_
    refine mem_conj_smul.2 ⟨T i, hNC _ (hTN i), ?_⟩
    rw [← conj_emb φ (hφ i)]
    group
  have hYfin : C.IsFiniteRelIndex (cl d) := by
    have h2 := (hcom (commOf φ)).2
    have h3 := h2.comap emb
    rw [Subgroup.comap_map_eq_self_of_injective hinj] at h3
    exact Subgroup.isFiniteRelIndex_of_le_right _ hY
  obtain ⟨S, hS, -, hcov⟩ := exists_cover hYfin
  have hdV : cl d ≤ V.toSubgroup := cl_le hVc fun i => hUV (z _).2
  -- conclusion
  have hnorm : cl d ≤ Subgroup.normalizer (N : Set F) := fun y hy => by
    refine Subgroup.mem_normalizer_iff.2 fun h => ⟨hNconj y (hdV hy) h, fun h2 => ?_⟩
    have := hNconj y⁻¹ (V.toSubgroup.inv_mem (hdV hy)) _ h2
    simpa [mul_assoc] using this
  have hJ : ((cl d ⊔ N : Subgroup F) : Set F) = (cl d : Set F) * (N : Set F) :=
    Subgroup.coe_mul_of_left_le_normalizer_right _ _ hnorm
  have hJc : IsClosed ((cl d ⊔ N : Subgroup F) : Set F) := by
    rw [hJ]
    exact (isClosed_cl.isCompact.mul hNcl.isCompact).isClosed
  have hUJ : U ≤ cl d ⊔ N := by
    have h2 := hz.generates ((cl d ⊔ N).comap U.subtype) (hJc.preimage continuous_subtype_val) (by
      rintro (i | i)
      · exact Subgroup.mem_sup_right (by change (z (Sum.inl i) : F) ∈ N; rw [hzu]; exact huN)
      · exact Subgroup.mem_sup_left (mem_cl (c := d) i))
    intro u hu
    exact (h2 ▸ Subgroup.mem_top _ : (⟨u, hu⟩ : U) ∈ (cl d ⊔ N).comap U.subtype)
  have hfin : C.IsFiniteRelIndex U := by
    refine isFiniteRelIndex_of_cover hS fun u hu => ?_
    have h2 : u ∈ ((cl d ⊔ N : Subgroup F) : Set F) := hUJ hu
    rw [hJ] at h2
    obtain ⟨y, hy, n, hn, rfl⟩ := h2
    obtain ⟨s, hs, h3⟩ := hcov y hy
    exact ⟨s, hs, by simpa [mul_assoc] using C.mul_mem h3 (hNC n hn)⟩
  have h2 : C.FiniteIndex := by
    rw [← Subgroup.isFiniteRelIndex_top_iff]
    refine hfin.trans ?_
    rw [Subgroup.isFiniteRelIndex_top_iff]
    exact ⟨index_ne_zero_of_isOpen hU⟩
  exact C.isOpen_of_isClosed_of_finiteIndex hC

end FreeProPCommensuratorRank
