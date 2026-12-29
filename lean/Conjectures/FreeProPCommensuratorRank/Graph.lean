import Conjectures.FreeProPCommensuratorRank.Commensurated

/-!
# The graph of an abstract isomorphism

Lemma 3 (`lemma3`), Lemma 4 (`lemma4`) and Lemma 5 (`lemma5`) of the written proof.

Lemma 3 is proved with the Baire category theorem.  The written proof uses the scale function of
Willis at this place.
-/

open Topology Pointwise

namespace FreeProPCommensuratorRank

open FreeProPPerfectAutomorphisms FreeProPPerfectAutomorphisms.LocalIso

variable {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
variable {E F : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F]
  [Profin E] [Profin F]
variable {l m : ℕ} {x : Fin (l + 1) → E} {y : Fin (m + 1) → F}

/-! ### Lemma 3 -/

/-- Closed subgroups that are not open cannot cover with countably many cosets. -/
theorem exists_isOpen_of_cover {ι : Type} [Countable ι] {Z : ι → Subgroup E}
    (hZ : ∀ i, IsClosed (Z i : Set E)) (r : ι → E) (h : ∀ e, ∃ i, (r i)⁻¹ * e ∈ Z i) :
    ∃ i, IsOpen (Z i : Set E) := by
  obtain ⟨i, a, ha⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun i => (fun e => (r i)⁻¹ * e) ⁻¹' (Z i : Set E))
    (fun i => (hZ i).preimage (continuous_const_mul _))
    (Set.eq_univ_of_forall fun e => Set.mem_iUnion.2 (h e))
  refine ⟨i, Subgroup.isOpen_of_mem_nhds _ (g := (r i)⁻¹ * a) ?_⟩
  have h1 : (fun e => r i * e) ⁻¹' interior ((fun e => (r i)⁻¹ * e) ⁻¹' (Z i : Set E)) ∈
      𝓝 ((r i)⁻¹ * a) := by
    refine (isOpen_interior.preimage (continuous_const_mul (r i))).mem_nhds ?_
    simpa using ha
  refine Filter.mem_of_superset h1 fun e he => ?_
  have h2 := interior_subset he
  simpa using h2

/-- **Lemma 3.** `F ∩ ψ(E) ≠ 1` for an isomorphism `ψ : Comm E → Comm F` of abstract groups. -/
theorem lemma3 (hl : l ≠ 0) (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y)
    (ψ : Comm E ≃* Comm F) :
    (emb : F →* Comm F).range ⊓ (emb : E →* Comm E).range.map ψ.toMonoidHom ≠ ⊥ := by
  intro hbot
  have hT2 := t2Space_comm hl hx
  have hinj := emb_injective hl hx
  have hinjF := emb_injective hm hy
  have H : ∀ (e : E) (f : F), ψ (emb e) = emb f → e = 1 := fun e f h => by
    have h1 : emb f ∈ (emb : F →* Comm F).range ⊓ (emb : E →* Comm E).range.map ψ.toMonoidHom :=
      ⟨⟨f, rfl⟩, ⟨emb e, ⟨e, rfl⟩, h⟩⟩
    rw [hbot, Subgroup.mem_bot, ← h] at h1
    exact hinj ((ψ.map_eq_one_iff.1 h1).trans (map_one _).symm)
  have hy0 : ∀ n : ℕ, y 0 ^ (n + 1) ≠ 1 := fun n => basis_pow_ne_one hy 0 (Nat.succ_ne_zero n)
  let z : Comm E := ψ.symm (emb (y 0))
  have hz : ψ z = emb (y 0) := ψ.apply_symm_apply _
  -- the elements of `E` that commute with a power of `z`
  let Z : ℕ → Subgroup E := fun n => (Subgroup.centralizer {z ^ (n + 1)}).comap emb
  have hZ : ∀ n e, e ∈ Z n ↔ z ^ (n + 1) * emb e = emb e * z ^ (n + 1) := fun n e =>
    Subgroup.mem_centralizer_singleton_iff.trans eq_comm
  have hZc : ∀ n, IsClosed (Z n : Set E) := fun n => by
    have : (Z n : Set E) = {e | z ^ (n + 1) * emb e = emb e * z ^ (n + 1)} := Set.ext (hZ n)
    rw [this]
    exact isClosed_eq (continuous_const.mul continuous_emb) (continuous_emb.mul continuous_const)
  have hZo : ∀ n, ¬ IsOpen (Z n : Set E) := fun n ho => by
    have h1 := eq_one_of_commute_emb hl hx ho (g := z ^ (n + 1)) fun u hu => (hZ n u).1 hu
    have h2 := congrArg ψ h1
    rw [map_pow, hz, map_one, ← map_pow] at h2
    exact hy0 n (hinjF (h2.trans (map_one _).symm))
  -- the elements of `E` that conjugate a power of `z` into `ψ⁻¹(F)`
  let P : ℕ → E → Prop := fun n e =>
    ∃ f : F, ψ (emb e) * emb (y 0) ^ (n + 1) * (ψ (emb e))⁻¹ = emb f
  have hP : ∀ e, ∃ n, P n e := fun e => by
    have h1 := (isCommensurated_range (F := F) (ψ (emb e))⁻¹).1
    rw [Subgroup.isFiniteRelIndex_iff_relIndex_ne_zero] at h1
    obtain ⟨n, hn, -, h2⟩ := Subgroup.exists_pow_mem_of_relIndex_ne_zero h1
      (a := emb (y 0)) ⟨_, rfl⟩
    obtain ⟨f, hf⟩ := mem_conj_smul.1 h2.1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact ⟨k, f, by rw [hf, inv_inv]⟩
  -- finitely many cosets of `E ∩ z ^ n E z ^ (-n)`
  let D : ℕ → Subgroup E := fun n =>
    (MulAut.conj (z ^ (n + 1)) • (emb : E →* Comm E).range).comap emb
  have hD : ∀ n, (D n).IsFiniteRelIndex ⊤ := fun n => by
    have h1 := (isCommensurated_range (F := E) (z ^ (n + 1))).1.comap emb
    rwa [show (emb : E →* Comm E).range.comap emb = ⊤ from eq_top_iff.2 fun e _ => ⟨e, rfl⟩] at h1
  have key : ∀ n r e, P n r → P n e → r⁻¹ * e ∈ D n → r⁻¹ * e ∈ Z n := by
    rintro n r e ⟨f, hf⟩ ⟨f', hf'⟩ hk
    obtain ⟨k', hk'⟩ := mem_conj_smul.1 hk
    have h1 : r * k' * (r⁻¹ * e)⁻¹ * r⁻¹ = 1 := by
      refine H _ (f⁻¹ * f') ?_
      have h1 : ∀ (r : E) (f : F),
          ψ (emb r) * emb (y 0) ^ (n + 1) * (ψ (emb r))⁻¹ = emb f →
          emb f = ψ (emb r * z ^ (n + 1) * (emb r)⁻¹) := fun r f hf => by
        rw [← hf, map_mul, map_mul, map_inv, map_pow, hz]
      rw [map_mul (emb : F →* Comm F), map_inv, h1 r f hf, h1 e f' hf', ← map_inv, ← map_mul]
      congr 1
      simp only [map_mul, map_inv] at hk' ⊢
      rw [hk']
      group
    have h2 : k' = r⁻¹ * e := by
      have h3 : r * k' * (r⁻¹ * e)⁻¹ * r⁻¹ = r * (k' * (r⁻¹ * e)⁻¹) * r⁻¹ := by group
      rw [h3, conj_eq_one_iff, mul_inv_eq_one] at h1
      exact h1
    rw [h2] at hk'
    rw [hZ]
    conv_lhs => rw [hk']
    group
  choose T hT hTs hcov using fun n => exists_cover (hD n)
  classical
  let r : (Σ n, T n) → E := fun i =>
    if h : ∃ e, P i.1 e ∧ (i.2 : E)⁻¹ * e ∈ D i.1 then h.choose else 1
  have : ∀ n, Countable (T n) := fun n => (hT n).countable.to_subtype
  obtain ⟨i, hi⟩ := exists_isOpen_of_cover (Z := fun i : (Σ n, T n) => Z i.1) (fun i => hZc i.1) r
    fun e => by
      obtain ⟨n, hn⟩ := hP e
      obtain ⟨t, ht, h1⟩ := hcov n e (Subgroup.mem_top e)
      refine ⟨⟨n, t, ht⟩, ?_⟩
      have h : ∃ e, P n e ∧ (t : E)⁻¹ * e ∈ D n := ⟨e, hn, h1⟩
      have hr : r ⟨n, t, ht⟩ = h.choose := dite_eq_left h
      rw [hr]
      refine key n _ e h.choose_spec.1 hn ?_
      have h2 := (D n).mul_mem ((D n).inv_mem h.choose_spec.2) h1
      convert h2 using 1
      group
  exact hZo _ hi

/-! ### The graph and its closure -/

section Graph

variable {A B : Type} [Group A] [Group B]

/-- The graph of `ψ` on the subgroup `L`. -/
def graph (L : Subgroup A) (ψ : A ≃* B) : Subgroup (A × B) :=
  L.map ((MonoidHom.id A).prod ψ.toMonoidHom)

theorem mem_graph {L : Subgroup A} {ψ : A ≃* B} {a : A} {b : B} :
    (a, b) ∈ graph L ψ ↔ a ∈ L ∧ ψ a = b := by
  constructor
  · rintro ⟨c, hc, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact ⟨hc, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨a, h, rfl⟩

theorem conj_smul_graph (L : Subgroup A) (ψ : A ≃* B) (g : A) :
    MulAut.conj (g, ψ g) • graph L ψ = graph (MulAut.conj g • L) ψ := by
  ext ⟨a, b⟩
  rw [mem_conj_smul, mem_graph (L := MulAut.conj g • L), mem_conj_smul]
  change (g⁻¹ * a * g, (ψ g)⁻¹ * b * ψ g) ∈ graph L ψ ↔ _
  rw [mem_graph]
  refine and_congr_right fun _ => ?_
  rw [map_mul, map_mul, map_inv]
  constructor
  · intro h
    exact mul_left_cancel (mul_right_cancel h)
  · rintro rfl
    rfl

variable [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace B] [IsTopologicalGroup B]

/-- The closure of the graph is commensurable with its conjugates by the elements `(g, ψ(g))`. -/
theorem commensurable_closure_graph {L : Subgroup A} (hL : IsCommensurated L) (ψ : A ≃* B) (g : A) :
    Subgroup.Commensurable (MulAut.conj (g, ψ g) • (graph L ψ).topologicalClosure)
      (graph L ψ).topologicalClosure := by
  rw [conj_smul_closure, conj_smul_graph]
  exact commensurable_closure ((hL g).map _)

omit [TopologicalSpace A] [IsTopologicalGroup A] [TopologicalSpace B] [IsTopologicalGroup B] in
/-- The two kernels of a subgroup that is commensurable with these conjugates are commensurated. -/
theorem isCommensurated_ker {D : Subgroup (A × B)} {ψ : A ≃* B}
    (hD : ∀ g, Subgroup.Commensurable (MulAut.conj (g, ψ g) • D) D) :
    IsCommensurated (D.comap (MonoidHom.inl A B)) ∧ IsCommensurated (D.comap (MonoidHom.inr A B)) := by
  constructor
  · intro g
    convert (hD g).comap (MonoidHom.inl A B) using 1
    ext a
    rw [mem_conj_smul, Subgroup.mem_comap, Subgroup.mem_comap, mem_conj_smul]
    change (_, _) ∈ D ↔ (g⁻¹ * a * g, (ψ g)⁻¹ * 1 * ψ g) ∈ D
    rw [mul_one, inv_mul_cancel]
  · intro h
    obtain ⟨g, rfl⟩ := ψ.surjective h
    convert (hD g).comap (MonoidHom.inr A B) using 1
    ext a
    rw [mem_conj_smul, Subgroup.mem_comap, Subgroup.mem_comap, mem_conj_smul]
    change (_, _) ∈ D ↔ (g⁻¹ * 1 * g, (ψ g)⁻¹ * a * ψ g) ∈ D
    rw [mul_one, inv_mul_cancel]

end Graph

/-- Lemma 2, for subgroups of `Comm F`. -/
theorem lemma2' (hm : m ≠ 0) (hy : IsFreeProP p y) {C : Subgroup (Comm F)}
    (hC : IsClosed (C : Set (Comm F))) (hle : C ≤ (emb : F →* Comm F).range)
    (hcom : IsCommensurated C) : C.comap emb = ⊥ ∨ IsOpen ((C.comap emb : Subgroup F) : Set F) := by
  refine or_iff_not_imp_left.2 fun h => lemma2 hm hy (hC.preimage continuous_emb) h ?_
  rwa [Subgroup.map_comap_eq, inf_eq_right.2 hle]

/-- `Λ_E = E ∩ ψ⁻¹(F)`, as a subgroup of `Comm E`. -/
noncomputable def Lam (ψ : Comm E ≃* Comm F) : Subgroup (Comm E) :=
  (emb : E →* Comm E).range ⊓ (emb : F →* Comm F).range.comap ψ.toMonoidHom

theorem isCommensurated_Lam (ψ : Comm E ≃* Comm F) : IsCommensurated (Lam ψ) := by
  refine isCommensurated_range.inf ?_
  have := (isCommensurated_range (F := F)).map_equiv ψ.symm
  convert this using 1
  exact Subgroup.comap_equiv_eq_map_symm ψ _

/-- The closure of the graph of `ψ` on `Λ_E`, as a subgroup of `E × F`. -/
noncomputable def Del (ψ : Comm E ≃* Comm F) : Subgroup (E × F) :=
  (graph (Lam ψ) ψ).topologicalClosure.comap (emb.prodMap emb)

theorem isClosed_Del (ψ : Comm E ≃* Comm F) : IsClosed (Del ψ : Set (E × F)) :=
  (Subgroup.isClosed_topologicalClosure _).preimage
    ((continuous_emb.comp continuous_fst).prodMk (continuous_emb.comp continuous_snd))

/-- The graph itself lies in `Del`. -/
theorem mem_Del {ψ : Comm E ≃* Comm F} {e : E} {f : F} (h : ψ (emb e) = emb f) : (e, f) ∈ Del ψ :=
  Subgroup.le_topologicalClosure _ (mem_graph.2 ⟨⟨⟨e, rfl⟩, ⟨f, h.symm⟩⟩, h⟩)

/-- The closure of the graph is contained in `E × F`. -/
theorem closure_graph_le (ψ : Comm E ≃* Comm F) : (graph (Lam ψ) ψ).topologicalClosure ≤
    (emb : E →* Comm E).range.prod (emb : F →* Comm F).range := by
  refine Subgroup.topologicalClosure_minimal _ ?_ ?_
  · rintro ⟨a, b⟩ h
    obtain ⟨h1, rfl⟩ := mem_graph.1 h
    exact ⟨h1.1, h1.2⟩
  · rw [Subgroup.coe_prod]
    exact (Subgroup.isClosed_of_isOpen _ isOpen_range_emb).prod
      (Subgroup.isClosed_of_isOpen _ isOpen_range_emb)

/-- `N_E = {e | (e, 1) ∈ Δ}`, where `Δ` is the closure of the graph. -/
noncomputable def NE (ψ : Comm E ≃* Comm F) : Subgroup E := (Del ψ).comap (MonoidHom.inl E F)

/-- `N_F = {f | (1, f) ∈ Δ}`. -/
noncomputable def NF (ψ : Comm E ≃* Comm F) : Subgroup F := (Del ψ).comap (MonoidHom.inr E F)

theorem mem_NE {ψ : Comm E ≃* Comm F} {e : E} : e ∈ NE ψ ↔ (e, 1) ∈ Del ψ := Iff.rfl
theorem mem_NF {ψ : Comm E ≃* Comm F} {f : F} : f ∈ NF ψ ↔ (1, f) ∈ Del ψ := Iff.rfl

theorem NE_eq (ψ : Comm E ≃* Comm F) : NE ψ =
    ((graph (Lam ψ) ψ).topologicalClosure.comap (MonoidHom.inl (Comm E) (Comm F))).comap emb := by
  ext e
  change (emb e, emb (1 : F)) ∈ (graph (Lam ψ) ψ).topologicalClosure ↔
    (emb e, (1 : Comm F)) ∈ (graph (Lam ψ) ψ).topologicalClosure
  rw [map_one]

theorem NF_eq (ψ : Comm E ≃* Comm F) : NF ψ =
    ((graph (Lam ψ) ψ).topologicalClosure.comap (MonoidHom.inr (Comm E) (Comm F))).comap emb := by
  ext f
  change (emb (1 : E), emb f) ∈ (graph (Lam ψ) ψ).topologicalClosure ↔
    ((1 : Comm E), emb f) ∈ (graph (Lam ψ) ψ).topologicalClosure
  rw [map_one]

/-- **Lemma 4, first part.** Each of `N_E` and `N_F` is trivial or open. -/
theorem lemma4_open (hl : l ≠ 0) (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y)
    (ψ : Comm E ≃* Comm F) : (NE ψ = ⊥ ∨ IsOpen (NE ψ : Set E)) ∧
      (NF ψ = ⊥ ∨ IsOpen (NF ψ : Set F)) := by
  have h1 := isCommensurated_ker (commensurable_closure_graph (isCommensurated_Lam ψ) ψ)
  have hc := Subgroup.isClosed_topologicalClosure (graph (Lam ψ) ψ)
  rw [NE_eq, NF_eq]
  exact ⟨lemma2' hl hx (hc.preimage (Continuous.prodMk_left 1))
    (fun a ha => (closure_graph_le ψ ha).1) h1.1,
    lemma2' hm hy (hc.preimage (Continuous.prodMk_right 1))
    (fun a ha => (closure_graph_le ψ ha).2) h1.2⟩

/-- Lemma 3, in terms of elements. -/
theorem exists_mem_graph_ne_one (hl : l ≠ 0) (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y)
    (ψ : Comm E ≃* Comm F) : ∃ (e : E) (f : F), ψ (emb e) = emb f ∧ e ≠ 1 ∧ f ≠ 1 := by
  obtain ⟨⟨b, ⟨f, hf⟩, ⟨_, ⟨e, rfl⟩, he⟩⟩, hb⟩ :=
    (Subgroup.ne_bot_iff_exists_ne_one).1 (lemma3 hl hx hm hy ψ)
  have he' : ψ (emb e) = emb f := he.trans hf.symm
  refine ⟨e, f, he', ?_, ?_⟩
  · rintro rfl
    exact hb (Subtype.ext (he.symm.trans (by simp)))
  · rintro rfl
    exact hb (Subtype.ext (hf.symm.trans (map_one _)))

/-- **Lemma 4, second part.** `N_E` and `N_F` are both trivial or both open. -/
theorem lemma4 (hl : l ≠ 0) (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y)
    (ψ : Comm E ≃* Comm F) : (NE ψ = ⊥ ∧ NF ψ = ⊥) ∨
      (IsOpen (NE ψ : Set E) ∧ IsOpen (NF ψ : Set F)) := by
  obtain ⟨e, f, h, he, hf⟩ := exists_mem_graph_ne_one hl hx hm hy ψ
  have hD := mem_Del h
  have h1 : IsOpen (NE ψ : Set E) → NF ψ ≠ ⊥ := fun ho hbot => by
    obtain ⟨k, hk, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (index_ne_zero_of_isOpen ho) e
    have h3 : f ^ k ∈ NF ψ := by
      have h4 := (Del ψ).mul_mem ((Del ψ).inv_mem h2) ((Del ψ).pow_mem hD k)
      change ((e ^ k)⁻¹ * e ^ k, (1 : F)⁻¹ * f ^ k) ∈ Del ψ at h4
      rwa [inv_mul_cancel, inv_one, one_mul] at h4
    rw [hbot, Subgroup.mem_bot] at h3
    exact torsion_free hy hf hk.ne' h3
  have h2 : IsOpen (NF ψ : Set F) → NE ψ ≠ ⊥ := fun ho hbot => by
    obtain ⟨k, hk, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (index_ne_zero_of_isOpen ho) f
    have h3 : e ^ k ∈ NE ψ := by
      have h4 := (Del ψ).mul_mem ((Del ψ).inv_mem h2) ((Del ψ).pow_mem hD k)
      change ((1 : E)⁻¹ * e ^ k, (f ^ k)⁻¹ * f ^ k) ∈ Del ψ at h4
      rwa [inv_mul_cancel, inv_one, one_mul] at h4
    rw [hbot, Subgroup.mem_bot] at h3
    exact torsion_free hx he hk.ne' h3
  obtain ⟨h3 | h3, h4 | h4⟩ := lemma4_open hl hx hm hy ψ
  · exact Or.inl ⟨h3, h4⟩
  · exact absurd h3 (h2 h4)
  · exact absurd h4 (h1 h3)
  · exact Or.inr ⟨h3, h4⟩

/-- The graph is dense in `Del ψ`. -/
theorem exists_near (hl : l ≠ 0) (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y)
    {ψ : Comm E ≃* Comm F} {e : E} {f : F} (h : (e, f) ∈ Del ψ) {O : Set E} {K : Set F}
    (hO : IsOpen O) (hK : IsOpen K) (he : e ∈ O) (hf : f ∈ K) :
    ∃ e' ∈ O, ∃ f' ∈ K, ψ (emb e') = emb f' := by
  have h1 : (emb e, emb f) ∈ closure (graph (Lam ψ) ψ : Set (Comm E × Comm F)) := h
  obtain ⟨⟨a, b⟩, ⟨⟨e', he', rfl⟩, ⟨f', hf', rfl⟩⟩, h2⟩ := mem_closure_iff.1 h1 _
    (((isOpenEmbedding_emb hl hx).isOpenMap O hO).prod ((isOpenEmbedding_emb hm hy).isOpenMap K hK))
    ⟨⟨e, he, rfl⟩, ⟨f, hf, rfl⟩⟩
  exact ⟨e', he', f', hf', (mem_graph.1 h2).2⟩

/-- An element of `Comm F` that commutes with a family commutes with the closed subgroup that the
family generates. -/
theorem commute_of_generates [T2Space (Comm F)] {C : Subgroup F} {ι : Type} {c : ι → C}
    (hc : Generates c) {g : Comm F} (h : ∀ i, g * emb (c i : F) = emb (c i : F) * g) :
    ∀ u ∈ C, g * emb u = emb u * g := by
  intro u hu
  let T : Subgroup C := ((Subgroup.centralizer {g}).comap emb).comap C.subtype
  have hT : ∀ v, v ∈ T ↔ g * emb (v : F) = emb (v : F) * g := fun v =>
    Subgroup.mem_centralizer_singleton_iff.trans eq_comm
  have hTc : IsClosed (T : Set C) := by
    have : (T : Set C) = {v : C | g * emb (v : F) = emb (v : F) * g} := Set.ext hT
    rw [this]
    have h1 := continuous_emb.comp (continuous_subtype_val (p := fun v => v ∈ C))
    exact isClosed_eq (continuous_const.mul h1) (h1.mul continuous_const)
  have h1 := hc T hTc fun i => (hT _).2 (h i)
  exact (hT ⟨u, hu⟩).1 (h1 ▸ Subgroup.mem_top _)

/-- **Lemma 5.** `N_E` and `N_F` are trivial. -/
theorem lemma5 (hl : l ≠ 0) (hx : IsFreeProP q x) (hm : m ≠ 0) (hy : IsFreeProP p y)
    (ψ : Comm E ≃* Comm F) : NE ψ = ⊥ ∧ NF ψ = ⊥ := by
  classical
  refine (lemma4 hl hx hm hy ψ).resolve_right fun ⟨hE, hF⟩ => ?_
  have hT2 := t2Space_comm hl hx
  have hT2' := t2Space_comm hm hy
  -- a basis of `N_E` and an open subgroup `K` of `N_F` of larger rank
  obtain ⟨k, -, ⟨a, ha⟩, -⟩ := card_basis_of_isOpen hx hE
  generalize q ^ k * l + 1 = n at a ha
  obtain ⟨K, hK, hKF, r, hnr, w, hw⟩ : ∃ K : Subgroup F, IsOpen (K : Set F) ∧ K ≤ NF ψ ∧
      ∃ r, n < r ∧ ∃ w : Fin r → K, IsFreeProP p w := by
    obtain ⟨f, hf, hf1⟩ : ∃ f ∈ NF ψ, f ≠ 1 := by
      obtain ⟨i, hi, -, h1⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
        (index_ne_zero_of_isOpen hF) (y 0)
      exact ⟨_, h1, basis_pow_ne_one hy 0 hi.ne'⟩
    obtain ⟨s, hs⟩ := hasPart_singleton_succ hm hy hF hf1 hf
    obtain ⟨s', ⟨U, hU, hUF, z, hz, -⟩, h2⟩ := hs.iterate n
    have h3 := Nat.lt_pow_self hp.1.one_lt (n := n)
    have h4 : p ^ n ≤ p ^ n * (Nat.card (Fin 1) + s) := Nat.le_mul_of_pos_right _ (by simp)
    refine ⟨U, hU, hUF, _, ?_, _, hz.reindex finSumFinEquiv.symm⟩
    rw [Nat.card_fin] at h2 h4
    omega
  -- generators of `N_E` in the graph, with values in `K`
  let co : Fin n → CHom (NE ψ) (ZMod q) := fun j => ha.coord.symm (Pi.single j 1)
  have hco : ∀ i j, (co j).1 (a i) = if i = j then 1 else 0 := fun i j => by
    rw [ha.coord_symm_apply, Pi.single_apply]
  have hex : ∀ i, ∃ (e : NE ψ) (f : K), ψ (emb (e : E)) = emb (f : F) ∧
      ∀ j, (co j).1 e = if i = j then 1 else 0 := by
    intro i
    have h1 : IsOpen (⋂ j, {e : NE ψ | (co j).1 e = if i = j then 1 else 0}) :=
      isOpen_iInter_of_finite fun j =>
        (isOpen_discrete ({if i = j then 1 else 0} : Set (ZMod q))).preimage (co j).2.1
    obtain ⟨_, ⟨e, he, rfl⟩, f, hf, h2⟩ := exists_near hl hx hm hy (mem_NE.1 (a i).2)
      (hE.isOpenMap_subtype_val _ h1) hK ⟨a i, Set.mem_iInter.2 (hco i), rfl⟩ K.one_mem
    exact ⟨e, ⟨f, hf⟩, h2, Set.mem_iInter.1 he⟩
  choose e f hef he using hex
  have hrep : ∀ (g : CHom (NE ψ) (ZMod q)) u, g.1 u = ∑ j, g.1 (a j) * (co j).1 u := by
    intro g u
    have h1 : g = ∑ j, g.1 (a j) • co j := ha.chom_ext fun i => by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      change _ = ∑ j, g.1 (a j) * (co j).1 (a i)
      simp [hco]
    conv_lhs => rw [h1]
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    rfl
  have hgen : IsFreeProP q e := ha.of_chom fun g hg => ha.chom_ext fun i => by
    have h1 := hg i
    rw [hrep] at h1
    simp only [he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h1
    rw [h1]; rfl
  have htriv : ∀ g : Comm E, (∀ i, g * emb (e i : E) = emb (e i : E) * g) → g = 1 := fun g hg =>
    eq_one_of_commute_emb hl hx hE (commute_of_generates hgen.generates hg)
  -- the closed subgroup generated by the values
  let c : Fin n → F := fun i => f i
  have hCK : cl c ≤ K := cl_le (Subgroup.isClosed_of_isOpen _ hK) fun i => (f i).2
  obtain ⟨r', hr', d, hd, s, hs⟩ := exists_hasPart_of_generates hy isClosed_cl hK hCK
    (generates_cl (c := c))
  have hs0 : s ≠ 0 := by
    rintro rfl
    obtain ⟨U, hU, hUK, z, hz, -⟩ := hs
    obtain ⟨i, hi, -, h1⟩ := card_basis_of_isOpen hy hU
    obtain ⟨j, hj, -, h2⟩ := card_basis_of_isOpen hy hK
    have h3 := h1 hz
    have h4 := h2 hw
    have h5 := Nat.le_of_dvd (hi ▸ pow_pos hp.1.pos i) (Subgroup.index_dvd_of_le hUK)
    rw [hi, hj] at h5
    have h6 := Nat.mul_le_mul_right m h5
    simp only [Nat.card_sum, Nat.card_fin] at h3 h4
    omega
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs0
  obtain ⟨g, hg1, hg⟩ := exists_centralizing hs
  have h1 := commute_of_generates hd hg
  refine hg1 (ψ.symm.map_eq_one_iff.1 (htriv _ fun i => ψ.injective ?_))
  rw [map_mul, map_mul, ψ.apply_symm_apply, hef]
  exact h1 _ (mem_cl (c := c) i)

end FreeProPCommensuratorRank
