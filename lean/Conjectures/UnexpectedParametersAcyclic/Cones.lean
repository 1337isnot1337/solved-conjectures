import Conjectures.UnexpectedParametersAcyclic.Balanced

/-!
# Cones, joins and vertex decompositions
-/

namespace UnexpectedParametersAcyclic

open Finset HollebenSkeletonQuestions

variable {V : Type*} [Fintype V] [DecidableEq V] {K : Type*} [Field K] {ε : V → Finset V → K}
  {Δ : PreAbstractSimplicialComplex V}

/-- A cone is Cohen–Macaulay if the link of the apex is. -/
theorem CMUpTo.cone (hε : Inc ε) {D : Set (Finset V)} {v : V} {m : ℕ}
    (hv : ∀ s ∈ D, insert v s ∈ D) (h : CMUpTo ε (lnk D {v}) m) : CMUpTo ε D (m + 1) := by
  intro σ hσ j hj
  by_cases hvσ : v ∈ σ
  · have h1 : lnk D σ = lnk (lnk D {v}) (σ.erase v) := by
      rw [lnk_lnk (disjoint_singleton_right.mpr (notMem_erase v σ)), union_comm, ← insert_eq,
        insert_erase hvσ]
    rw [h1]
    refine h _ (mem_lnk_singleton.mpr ⟨notMem_erase v σ, by rwa [insert_erase hvσ]⟩) j ?_
    rw [card_erase_of_mem hvσ]
    have := card_pos.mpr ⟨v, hvσ⟩
    omega
  · refine exactAt_cone hε (D := lnk D σ) (v := v) (fun s hs => ⟨?_, ?_⟩) j
    · rw [disjoint_insert_left]; exact ⟨hvσ, hs.1⟩
    · rw [insert_union]; exact hv _ hs.2

/-- A complex is Cohen–Macaulay if the deletion of a vertex and the link of the vertex are, where
the link has one dimension less. -/
theorem CMUpTo.of_del_lnk (hε : Inc ε) {D : Set (Finset V)} (hD : Down D) {v : V} {m : ℕ}
    (h1 : CMUpTo ε (del D v) (m + 1)) (h2 : CMUpTo ε (lnk D {v}) m) :
    CMUpTo ε D (m + 1) := by
  intro σ hσ j hj
  by_cases hvσ : v ∈ σ
  · have h3 : lnk D σ = lnk (lnk D {v}) (σ.erase v) := by
      rw [lnk_lnk (disjoint_singleton_right.mpr (notMem_erase v σ)), union_comm, ← insert_eq,
        insert_erase hvσ]
    rw [h3]
    refine h2 _ (mem_lnk_singleton.mpr ⟨notMem_erase v σ, by rwa [insert_erase hvσ]⟩) j ?_
    rw [card_erase_of_mem hvσ]
    have := card_pos.mpr ⟨v, hvσ⟩
    omega
  · have h3 : lnk (del D v) σ = del (lnk D σ) v := by
      ext s
      simp only [lnk, del, Set.mem_ofPred_eq, mem_union, hvσ, or_false]
      tauto
    have h4 := h1 σ ⟨hσ, hvσ⟩ j hj
    rw [h3] at h4
    by_cases hu : insert v σ ∈ D
    · have hvl : {v} ∈ lnk D σ := ⟨disjoint_singleton_left.mpr hvσ, by rwa [← insert_eq]⟩
      rcases j with _ | i
      · exact exactAt_zero hε hvl
      · refine h4.of_del_lnk hε (hD.link σ) ?_
        have h5 : lnk (lnk D σ) {v} = lnk (lnk D {v}) σ := by
          rw [lnk_lnk (disjoint_singleton_left.mpr hvσ), lnk_lnk (disjoint_singleton_right.mpr hvσ),
            union_comm]
        rw [h5]
        exact h2 σ (mem_lnk_singleton.mpr ⟨hvσ, hu⟩) i (by omega)
    · have h5 : del (lnk D σ) v = lnk D σ := by
        ext s
        refine ⟨fun h => h.1, fun h => ⟨h, fun hvs => hu (hD _ h.2 _ ?_)⟩⟩
        exact insert_subset (mem_union_left _ hvs) subset_union_right
      rwa [h5] at h4

/-! ### Cones -/

omit [Fintype V] in
theorem IsCone.insert_mem {v : V} (h : IsCone Δ v) : ∀ s ∈ faces Δ, insert v s ∈ faces Δ := by
  rintro s (rfl | hs)
  · exact .inr (by simpa using h.1)
  · exact .inr (h.2 s hs)

theorem IsCone.acyclic {v : V} (h : IsCone Δ v) : Acyclic K Δ := by
  obtain ⟨ε, hε⟩ : ∃ ε : V → Finset V → K, Inc ε :=
    ⟨_, inc_orderSign (LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective)⟩
  rw [acyclic_iff hε]
  exact exactAt_cone hε h.insert_mem

/-- Cones are collapsible. -/
theorem IsCone.collapsible {v : V} (h : IsCone Δ v) : Collapsible Δ := by
  classical
  suffices key : ∀ (n : ℕ) (Δ : PreAbstractSimplicialComplex V), IsCone Δ v →
      #{s : Finset V | s ∈ Δ ∧ v ∉ s} = n →
        ∃ P : PreAbstractSimplicialComplex V, (∀ s, s ∈ P ↔ s = {v}) ∧
          Relation.ReflTransGen ElementaryCollapse Δ P from ⟨v, key _ _ h rfl⟩
  intro n
  induction n with
  | zero =>
    intro Δ h hn
    refine ⟨Δ, fun s => ⟨fun hs => ?_, fun hs => hs ▸ h.1⟩, .refl⟩
    have h1 : ∀ t ∈ Δ, v ∈ t := fun t ht => by
      by_contra hv
      exact notMem_empty t (card_eq_zero.mp hn ▸ mem_filter.mpr ⟨mem_univ _, ht, hv⟩)
    by_contra hne
    have h2 : (s.erase v).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h3
      exact hne (by rw [← insert_erase (h1 s hs), h3, insert_empty_eq])
    exact notMem_erase v s (h1 _ ((Δ.isRelLowerSet_faces hs).2 (erase_subset v s) h2))
  | succ n ih =>
    intro Δ h hn
    obtain ⟨σ, hσ, hmax⟩ := exists_max_image _ card (card_pos.mp (by rw [hn]; omega))
    obtain ⟨-, hσD, hvσ⟩ := mem_filter.mp hσ
    have hσne := (Δ.isRelLowerSet_faces hσD).1
    have hfree : ∀ ρ ∈ Δ, σ ⊆ ρ → ρ = σ ∨ ρ = insert v σ := by
      intro ρ hρ hle
      have hlow : ∀ τ ∈ Δ, v ∉ τ → σ ⊆ τ → τ = σ := fun τ hτ hv hle =>
        (eq_of_subset_of_card_le hle (hmax τ (mem_filter.mpr ⟨mem_univ _, hτ, hv⟩))).symm
      by_cases hvρ : v ∈ ρ
      · have h1 : σ ⊆ ρ.erase v := fun x hx => mem_erase.mpr ⟨fun e => hvσ (e ▸ hx), hle hx⟩
        have h2 := hlow _ ((Δ.isRelLowerSet_faces hρ).2 (erase_subset v ρ) (hσne.mono h1))
          (notMem_erase v ρ) h1
        exact .inr (by rw [← h2, insert_erase hvρ])
      · exact .inl (hlow ρ hρ hvρ hle)
    let Δ' : PreAbstractSimplicialComplex V :=
      { faces := {ρ | ρ ∈ Δ ∧ ρ ≠ σ ∧ ρ ≠ insert v σ}
        isRelLowerSet_faces := fun ρ hρ => ⟨(Δ.isRelLowerSet_faces hρ.1).1, fun τ hle hτ =>
          ⟨(Δ.isRelLowerSet_faces hρ.1).2 hle hτ, fun e => by
            rcases hfree ρ hρ.1 (e ▸ hle) with h' | h'
            exacts [hρ.2.1 h', hρ.2.2 h'], fun e => by
            rcases hfree ρ hρ.1 ((subset_insert v σ).trans (e ▸ hle)) with h' | h'
            exacts [hρ.2.1 h', hρ.2.2 h']⟩⟩ }
    have hcone : IsCone Δ' v := by
      refine ⟨⟨h.1, fun e => hvσ (e ▸ mem_singleton_self v), fun e => ?_⟩, fun s hs => ?_⟩
      · obtain ⟨x, hx⟩ := hσne
        have : x ∈ ({v} : Finset V) := e ▸ mem_insert_of_mem hx
        exact hvσ (mem_singleton.mp this ▸ hx)
      · refine ⟨h.2 s hs.1, fun e => hvσ (e ▸ mem_insert_self v s), fun e => ?_⟩
        have h1 : σ ⊆ insert v s := e ▸ subset_insert v σ
        have h2 : σ ⊆ s := fun x hx =>
          (mem_insert.mp (h1 hx)).resolve_left fun e => hvσ (e ▸ hx)
        rcases hfree s hs.1 h2 with h' | h'
        exacts [hs.2.1 h', hs.2.2 h']
    obtain ⟨P, hP, hcol⟩ := ih Δ' hcone (by
      have : ({s : Finset V | s ∈ Δ' ∧ v ∉ s} : Finset _) =
          ({s : Finset V | s ∈ Δ ∧ v ∉ s} : Finset _).erase σ := by
        ext s
        simp only [mem_filter, mem_univ, true_and, mem_erase]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1.2.1, h1.1, h2⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h2, h1, fun e => h3 (e ▸ mem_insert_self v σ)⟩, h3⟩
      rw [this, card_erase_of_mem hσ, hn]; rfl)
    exact ⟨P, hP, .head ⟨σ, hσD, insert v σ, h.2 σ hσD, ssubset_insert hvσ, hfree,
      fun ρ => Iff.rfl⟩ hcol⟩

/-! ### Joins -/

section Join

variable {α β : Type*} [Fintype α] [Fintype β] {Δ : PreAbstractSimplicialComplex α}
  {Γ : PreAbstractSimplicialComplex β}

omit [Fintype α] [Fintype β] in
theorem isFace_join {s : Finset (α ⊕ β)} :
    IsFace (join Δ Γ) s ↔ IsFace Δ s.toLeft ∧ IsFace Γ s.toRight := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h1 : (∅ : Finset (α ⊕ β)).toLeft = ∅ := by ext; simp
    have h2 : (∅ : Finset (α ⊕ β)).toRight = ∅ := by ext; simp
    rw [h1, h2]
    simp [IsFace]
  · constructor
    · intro h; exact (h.resolve_left hs.ne_empty).2
    · intro h; exact .inr ⟨hs, h⟩

theorem faceSum_join {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    faceSum (join Δ Γ) f = faceSum Δ fun i => faceSum Γ fun j => f (i + j) := by
  classical
  rw [faceSum, faceSum]
  simp only [faceSum]
  rw [← sum_product']
  refine sum_bij' (fun s _ => (s.toLeft, s.toRight)) (fun p _ => p.1.disjSum p.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have := isFace_join.mp (mem_filter.mp hs).2
    simpa using this
  · rintro ⟨s, t⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and] at h ⊢
    rw [isFace_join]
    simpa using h
  · intro s _; exact toLeft_disjSum_toRight
  · rintro ⟨s, t⟩ _; simp
  · intro s _
    rw [card_toLeft_add_card_toRight]

theorem faceSum_top {R : Type*} [AddCommMonoid R] (f : ℕ → R) :
    faceSum (⊤ : PreAbstractSimplicialComplex α) f =
      ∑ j ∈ range (Fintype.card α + 1), (Fintype.card α).choose j • f j := by
  classical
  have h : ({s : Finset α | IsFace ⊤ s} : Finset _) = (univ : Finset α).powerset := by
    ext s
    simp only [mem_filter, mem_univ, true_and, powerset_univ, iff_true]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact .inl rfl
    · exact .inr hs
  rw [faceSum, filter_congr_decidable, h, sum_powerset_apply_card, card_univ]

omit [Fintype α] [Fintype β] in
/-- The join with a full simplex is a cone. -/
theorem isCone_join_top [DecidableEq α] [DecidableEq β] (a : α)
    (Γ : PreAbstractSimplicialComplex β) :
    IsCone (join (⊤ : PreAbstractSimplicialComplex α) Γ) (.inl a) := by
  have h1 : ∀ s : Finset α, IsFace ⊤ s := fun s => by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact .inl rfl
    · exact .inr hs
  constructor
  · exact ⟨singleton_nonempty _, h1 _, .inl (by ext; simp)⟩
  · intro s hs
    refine ⟨insert_nonempty _ _, h1 _, ?_⟩
    have : (insert (Sum.inl a) s).toRight = s.toRight := by ext; simp
    rw [this]
    exact hs.2.2

end Join

end UnexpectedParametersAcyclic
