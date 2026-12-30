import Conjectures.ToleranceOneLeray.Chordal

/-!
# The tolerance complex of a 2-collapsible complex

If `K` is 2-collapsible, then `T_1(K)` is 5-collapsible (Theorem B).
-/

namespace ToleranceOneLeray

open Finset UnexpectedParametersAcyclic

variable {V : Type*} [Fintype V] [DecidableEq V] {k : Type*} [Field k] {ε : V → Finset V → k}

/-- The Lemma before Theorem B, for 1-Leray complexes: the full simplex on `S` can be reduced by
elementary 2-collapses to every nonvoid 1-Leray complex on `S`. -/
theorem collapses_simplex_to (hε : Inc ε) (S : Finset V) :
    ∀ Z : Set (Finset V), Down Z → ∅ ∈ Z → RegLE ε Z 1 → (∀ F ∈ Z, F ⊆ S) →
      Collapses 2 {F | F ⊆ S} Z := by
  classical
  induction hn : #S using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    intro Z hZ hne h hS
    by_cases h1 : ∃ v ∈ S, {v} ∉ Z
    · obtain ⟨v, hv, hvZ⟩ := h1
      refine Relation.ReflTransGen.head ⟨{v}, S, singleton_subset_iff.mpr hv, by simp,
        fun ρ => and_comm, rfl⟩ ?_
      have e : {F | F ⊆ S} \ {ρ | {v} ⊆ ρ} = {F | F ⊆ S.erase v} := by
        ext F; simp [subset_erase]
      rw [e]
      refine ih _ (hn ▸ card_erase_lt_of_mem hv) (S.erase v) rfl Z hZ hne h fun F hF => ?_
      exact subset_erase.mpr ⟨hS F hF, fun h2 => hvZ (hZ _ hF _ (singleton_subset_iff.mpr h2))⟩
    push Not at h1
    rcases S.eq_empty_or_nonempty with rfl | hSn
    · have e : {F : Finset V | F ⊆ ∅} = Z := by
        ext F
        rw [Set.mem_ofPred_eq, subset_empty]
        exact ⟨fun h2 => h2 ▸ hne, fun h2 => subset_empty.mp (hS F h2)⟩
      rw [e]; exact Relation.ReflTransGen.refl
    obtain ⟨w, hw, hws⟩ := exists_simplicial hε hZ h hSn h1
    let L : Finset V → Set (Finset V) := fun T => {F | F ⊆ S ∧ (w ∈ F → Disjoint F T)}
    let A := S.filter fun u => {w, u} ∉ Z
    have hwA : w ∉ A := fun h2 => (mem_filter.mp h2).2 (by rw [pair_eq_singleton]; exact h1 w hw)
    have hstep := collapses_finset (e := 2) L A fun T hT u hu huT => by
      have huw : u ≠ w := fun e => hwA (e ▸ hu)
      have hwT : w ∉ T := fun h2 => hwA (hT h2)
      have huS := (mem_filter.mp hu).1
      refine Relation.ReflTransGen.single ⟨{w, u}, S \ T, ?_, card_le_two, fun ρ => ?_, ?_⟩
      · exact insert_subset (mem_sdiff.mpr ⟨hw, hwT⟩)
          (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huS, huT⟩))
      · rw [and_comm]
        refine and_congr_right fun h2 => ?_
        have h3 : w ∈ ρ := h2 (mem_insert_self _ _)
        rw [subset_sdiff]
        exact ⟨fun h4 => ⟨h4.1, h4.2 h3⟩, fun h4 => ⟨h4.1, fun _ => h4.2⟩⟩
      · ext F
        simp only [L, Set.mem_ofPred_eq, Set.mem_sdiff, disjoint_insert_right, insert_subset_iff,
          singleton_subset_iff]
        tauto
    have e0 : L ∅ = {F | F ⊆ S} := by ext F; simp [L]
    rw [e0] at hstep
    refine hstep.trans ?_
    have hZ0 := ih _ (hn ▸ card_erase_lt_of_mem hw) (S.erase w) rfl (del Z w) (down_del hZ w)
      ⟨hne, by simp⟩ (h.del w) fun F hF => subset_erase.mpr ⟨hS F hF.1, hF.2⟩
    have hl := hZ0.lift ∅ (fun _ _ => disjoint_empty_right _) (L A) (by
      intro ν hν hνZ
      have hwν := (subset_erase.mp hν)
      rw [empty_union]
      refine ⟨⟨hwν.1, fun h2 => absurd h2 hwν.2⟩, fun F hF hνF => ?_⟩
      rw [sdiff_empty]
      refine subset_erase.mpr ⟨hF.1, fun h2 => hνZ ⟨?_, hwν.2⟩⟩
      have h3 : ∀ a ∈ ν, {w, a} ∈ Z := fun a ha => by
        by_contra h4
        exact disjoint_left.mp (hF.2 h2) (hνF ha) (mem_filter.mpr ⟨hwν.1 ha, h4⟩)
      exact mem_of_pairs hε hZ hne h fun a ha b hb =>
        hws a (hwν.1 ha) b (hwν.1 hb) (h3 a ha) (h3 b hb))
    simp only [card_empty, add_zero, empty_subset, true_and, sdiff_empty] at hl
    suffices e : Z = L A \ {F | F ∈ {F | F ⊆ S.erase w} ∧ F ∉ del Z w} by
      rw [e]; exact hl
    ext F
    simp only [L, Set.mem_sdiff, Set.mem_ofPred_eq, UnexpectedParametersAcyclic.del, subset_erase]
    constructor
    · intro hF
      refine ⟨⟨hS F hF, fun h2 => disjoint_left.mpr fun a ha h3 => ?_⟩, fun h2 => h2.2 ⟨hF, h2.1.2⟩⟩
      exact (mem_filter.mp h3).2 (hZ _ hF _ (insert_subset h2 (singleton_subset_iff.mpr ha)))
    · rintro ⟨⟨h2, h3⟩, h4⟩
      by_cases h5 : w ∈ F
      · have h6 : ∀ a ∈ F, {w, a} ∈ Z := fun a ha => by
          by_contra h7
          exact disjoint_left.mp (h3 h5) ha (mem_filter.mpr ⟨h2 ha, h7⟩)
        exact mem_of_pairs hε hZ hne h fun a ha b hb =>
          hws a (h2 ha) b (h2 hb) (h6 a ha) (h6 b hb)
      · by_contra h6
        exact h4 ⟨⟨h2, h5⟩, fun h7 => h6 h7.1⟩

/-- The complex `Z_z` of the proof: the sets `ν ⊆ U` such that `(σ \ s) ∪ {z} ∪ ν` is a face for
some `s ∈ σ`. -/
def stepComplex (K : Set (Finset V)) (σ U : Finset V) (z : V) : Set (Finset V) :=
  {ν | ν ⊆ U ∧ ∃ s ∈ σ, insert z (σ.erase s ∪ ν) ∈ K}

omit [Fintype V] in
theorem down_stepComplex {K : Set (Finset V)} (hK : Down K) (σ U : Finset V) (z : V) :
    Down (stepComplex K σ U z) := fun _ hF _ hG => ⟨hG.trans hF.1, by
  obtain ⟨s, hs, h⟩ := hF.2
  exact ⟨s, hs, hK _ h _ (insert_subset_insert _ (union_subset_union_right hG))⟩⟩

/-- The complex `Z_z` is 1-Leray. -/
theorem regLE_stepComplex (hε : Inc ε) {K : Set (Finset V)} (hK : Down K) (h : RegLE ε K 2)
    {σ τ : Finset V} (hστ : σ ⊆ τ) (hσ : σ.Nonempty) (hσ2 : #σ ≤ 2) (hτ : τ ∈ K)
    (hmax : ∀ F ∈ K, σ ⊆ F → F ⊆ τ) {z : V} (hz : z ∉ τ) :
    RegLE ε (stepComplex K σ (τ \ σ) z) 1 := by
  -- the link of `z`, restricted to `τ`
  let Λ : Set (Finset V) := res (lnk K {z}) τ
  have hΛd : Down Λ := down_res (hK.link {z}) τ
  have hΛm : ∀ F, F ∈ Λ ↔ insert z F ∈ K ∧ F ⊆ τ := fun F => by
    simp only [Λ, res, Set.mem_ofPred_eq, mem_lnk_singleton]
    exact ⟨fun h1 => ⟨h1.1.2, h1.2⟩, fun h1 => ⟨⟨fun h2 => hz (h1.2 h2), h1.1⟩, h1.2⟩⟩
  have hΛ : RegLE ε Λ 1 := by
    intro W s hs
    have e : res Λ W = res (lnk K {z}) (τ ∩ W) := by
      ext F; simp only [Λ, res, Set.mem_ofPred_eq, subset_inter_iff, and_assoc]
    have hz' : z ∉ τ ∩ W := fun h1 => hz (mem_inter.mp h1).1
    rw [e, relExact_iff_exactAt (down_res (hK.link {z}) _), res_lnk]
    refine exactAt_lnk hε (down_res hK _) ?_
      ((relExact_iff_exactAt (down_res hK _)).mp (h _ (s + 1) (by omega)))
    rw [del_res, erase_insert hz']
    have e2 : res K (τ ∩ W) = res {F | F ⊆ τ} (τ ∩ W) := by
      ext F
      exact ⟨fun h1 => ⟨h1.2.trans inter_subset_left, h1.2⟩, fun h1 => ⟨hK _ hτ _ h1.1, h1.2⟩⟩
    rw [e2]
    refine (relExact_iff_exactAt (down_res (fun F hF G hG => ?_) _)).mp
      (regLE_simplex hε τ (τ ∩ W) s (by omega))
    exact Subset.trans hG hF
  have hσΛ : σ ∉ Λ := fun h1 =>
    hz (hmax _ ((hΛm σ).mp h1).1 (subset_insert _ _) (mem_insert_self _ _))
  have hc : #σ = 1 ∨ #σ = 2 := by have := hσ.card_pos; omega
  rcases hc with hc | hc
  · obtain ⟨a, rfl⟩ := card_eq_one.mp hc
    intro W s hs
    have e : res (stepComplex K {a} (τ \ {a}) z) W = res Λ ((τ \ {a}) ∩ W) := by
      ext F
      simp only [res, stepComplex, Set.mem_ofPred_eq, hΛm, mem_singleton, exists_eq_left,
        subset_inter_iff]
      have : ({a} : Finset V).erase a ∪ F = F := by simp
      rw [this]
      exact ⟨fun h1 => ⟨⟨h1.1.2, h1.1.1.trans sdiff_subset⟩, h1.1.1, h1.2⟩,
        fun h1 => ⟨⟨h1.2.1, h1.1.1⟩, h1.2.2⟩⟩
    rw [e]; exact hΛ _ s hs
  · obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
    have ha : a ∈ τ := hστ (by simp)
    have hb : b ∈ τ := hστ (by simp)
    have ea : ({a, b} : Finset V).erase a = {b} := by ext x; simp; grind
    have eb : ({a, b} : Finset V).erase b = {a} := by ext x; simp; grind
    have hm : ∀ {c c' : V}, c ∈ τ → ({c, c'} : Finset V) = {a, b} → ∀ F, F ∈ lnk Λ {c} ↔
        F ⊆ τ \ {a, b} ∧ insert z ({c} ∪ F) ∈ K := by
      intro c c' hcτ hcc F
      rw [mem_lnk_singleton, hΛm, ← insert_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨fun x hx => mem_sdiff.mpr ⟨h3 (mem_insert_of_mem hx), fun h4 => ?_⟩, h2⟩
        rw [← hcc] at h4
        rcases mem_insert.mp h4 with rfl | h4
        · exact h1 hx
        · obtain rfl := mem_singleton.mp h4
          refine hσΛ ((hΛm _).mpr ⟨hK _ h2 _ (insert_subset_insert _ ?_), hστ⟩)
          rw [← hcc]
          exact insert_subset_insert _ (singleton_subset_iff.mpr hx)
      · rintro ⟨h1, h2⟩
        refine ⟨fun h3 => (mem_sdiff.mp (h1 h3)).2 ?_, h2, insert_subset hcτ
          (h1.trans sdiff_subset)⟩
        rw [← hcc]; exact mem_insert_self _ _
    have hma := hm (c := a) (c' := b) ha rfl
    have hmb := hm (c := b) (c' := a) hb (pair_comm b a)
    have e : stepComplex K {a, b} (τ \ {a, b}) z = lnk Λ {a} ∪ lnk Λ {b} := by
      ext F
      rw [Set.mem_union, hma, hmb]
      simp only [stepComplex, Set.mem_ofPred_eq, mem_insert, mem_singleton, exists_eq_or_imp,
        exists_eq_left, ea, eb]
      tauto
    have ei : lnk Λ {a} ∩ lnk Λ {b} = missing Λ {a, b} := by
      rw [missing_eq_linkIntersection hΛd hσΛ]
      ext F
      have h1 : (∀ v ∈ ({a, b} : Finset V), ({a, b} : Finset V).erase v ∪ F ∈ Λ) ↔
          {b} ∪ F ∈ Λ ∧ {a} ∪ F ∈ Λ := by
        simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ea, eb]
      have h2 : Disjoint F ({a, b} : Finset V) ↔ a ∉ F ∧ b ∉ F := by
        rw [disjoint_insert_right, disjoint_singleton_right]
      rw [Set.mem_inter_iff, mem_lnk_singleton, mem_lnk_singleton, insert_eq, insert_eq]
      change _ ↔ Disjoint F ({a, b} : Finset V) ∧
        ∀ v ∈ ({a, b} : Finset V), F ∪ ({a, b} : Finset V).erase v ∈ Λ
      simp only [union_comm F, h1, h2]
      tauto
    have hr : RegLE ε (lnk Λ {a} ∩ lnk Λ {b}) 0 := by
      rw [ei]
      rcases (missing Λ {a, b}).eq_empty_or_nonempty with h1 | h1
      · rw [h1]
        intro W s _
        convert relExact_empty (ε := ε) s
        ext F; simp [res]
      · have := (proposition_six hε hΛd ((isLeray_iff hε hΛd).mpr hΛ) hσ h1).2
        rwa [hc] at this
    have hda := down_res (hΛd.link {a})
    have hdb := down_res (hΛd.link {b})
    have hdu : ∀ W, Down (res (lnk Λ {a}) W ∪ res (lnk Λ {b}) W) := fun W F hF G hG =>
      hF.elim (fun h1 => Or.inl (hda W _ h1 _ hG)) fun h1 => Or.inr (hdb W _ h1 _ hG)
    intro W s hs
    rw [e, res_union]
    refine RelExact.union hε (down_ordConnected (hdu W)) (down_downIn (hda W) _)
      (down_downIn (hdb W) _) (hΛ.link hε hΛd {a} W s hs) (hΛ.link hε hΛd {b} W s hs) fun t ht => ?_
    rw [← res_inter]; exact hr W t (by omega)

/-- The complex of the sets with at most one point outside `τ` is 1-collapsible. -/
theorem isCollapsible_tolerance_simplex (τ : Finset V) :
    IsCollapsible 1 (tolerance {F | F ⊆ τ} 1) := by
  let L : Finset V → Set (Finset V) := fun T => {F | #(F \ τ) ≤ 1 ∧ Disjoint F T}
  have hm : ∀ F, F ∈ tolerance {F | F ⊆ τ} 1 ↔ #(F \ τ) ≤ 1 := fun F => by
    constructor
    · rintro ⟨η, h1, h2, h3⟩
      exact (card_le_card (sdiff_subset_sdiff subset_rfl h1)).trans h3
    · intro h1
      exact ⟨F ∩ τ, inter_subset_right, inter_subset_left, by rwa [sdiff_inter_self_left]⟩
  have h1 := collapses_finset (e := 1) L (univ \ τ) fun T hT z hz hzT => by
    have hzτ := (mem_sdiff.mp hz).2
    refine Relation.ReflTransGen.single ⟨{z}, insert z τ, by simp, by simp, fun ρ => ?_, ?_⟩
    · rw [and_comm]
      refine and_congr_right fun h2 => ?_
      have hzρ := singleton_subset_iff.mp h2
      constructor
      · intro h3 x hx
        by_cases h4 : x ∈ τ
        · exact mem_insert_of_mem h4
        · rw [card_le_one.mp h3.1 x (mem_sdiff.mpr ⟨hx, h4⟩) z (mem_sdiff.mpr ⟨hzρ, hzτ⟩)]
          exact mem_insert_self _ _
      · intro h3
        refine ⟨(card_le_card (t := {z}) fun x hx => ?_).trans (by simp),
          disjoint_left.mpr fun x hx hxT => ?_⟩
        · obtain ⟨h4, h5⟩ := mem_sdiff.mp hx
          exact mem_singleton.mpr ((mem_insert.mp (h3 h4)).resolve_right h5)
        · rcases mem_insert.mp (h3 hx) with rfl | h4
          · exact hzT hxT
          · exact (mem_sdiff.mp (hT hxT)).2 h4
    · ext F
      simp only [L, Set.mem_ofPred_eq, Set.mem_sdiff, disjoint_insert_right, singleton_subset_iff]
      tauto
  have e1 : L ∅ = tolerance {F | F ⊆ τ} 1 := by ext F; simp [L, hm]
  have e2 : L (univ \ τ) = {F | F ⊆ τ} := by
    ext F
    simp only [L, Set.mem_ofPred_eq]
    constructor
    · intro h2 x hx
      by_contra h3
      exact disjoint_left.mp h2.2 hx (by simpa using h3)
    · intro h2
      exact ⟨by rw [sdiff_eq_empty_iff_subset.mpr h2]; simp,
        disjoint_left.mpr fun x hx h3 => (mem_sdiff.mp h3).2 (h2 hx)⟩
  rw [e1, e2] at h1
  exact h1.trans (collapses_simplex 1 τ)

/-- One elementary 2-collapse of `K` gives elementary 5-collapses of `T_1(K)`. -/
theorem collapses_tolerance_step {K K' : Set (Finset V)} (hK : Down K) (hc : IsCollapsible 2 K)
    (h : ElemCollapse 2 K K') : Collapses 5 (tolerance K 1) (tolerance K' 1) := by
  classical
  let o : LinearOrder V := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  have hε := inc_orderSign (K := ℚ) o
  have hreg := RegLE.of_isCollapsible hε hK hc
  have hK' := h.down hK
  obtain ⟨σ, τ, hστ, hσ2, hint, rfl⟩ := h
  have hτ : τ ∈ K := ((hint τ).mpr ⟨hστ, subset_rfl⟩).1
  have hmax : ∀ F ∈ K, σ ⊆ F → F ⊆ τ := fun F hF h1 => ((hint F).mp ⟨hF, h1⟩).2
  rcases σ.eq_empty_or_nonempty with rfl | hσ
  · have e1 : K = {F | F ⊆ τ} := by
      ext F; exact ⟨fun h1 => hmax F h1 (empty_subset _), fun h1 => hK _ hτ _ h1⟩
    have e2 : tolerance (K \ {ρ | ∅ ⊆ ρ}) 1 = ∅ := by
      ext F; simp [tolerance]
    rw [e2, e1]
    exact Collapses.mono (by norm_num) (isCollapsible_tolerance_simplex τ)
  let D : V → Set (Finset V) := fun z =>
    {F | insert z σ ⊆ F ∧ F \ insert z σ ⊆ τ \ σ ∧ F \ insert z σ ∉ stepComplex K σ (τ \ σ) z}
  let L : Finset V → Set (Finset V) := fun T => {F | F ∈ tolerance K 1 ∧ ∀ z ∈ T, F ∉ D z}
  -- the faces above a removed face
  have habove : ∀ z ∉ τ, ∀ ν ⊆ τ \ σ, ν ∉ stepComplex K σ (τ \ σ) z → ∀ F ∈ tolerance K 1,
      insert z σ ∪ ν ⊆ F → F.erase z ∈ K := by
    intro z hz ν hν hνZ F hF hsub
    have hzF : z ∈ F := hsub (mem_union_left _ (mem_insert_self _ _))
    have hσF : σ ⊆ F := (subset_insert _ _).trans (subset_union_left.trans hsub)
    rcases (mem_tolerance_one hK).mp hF with h1 | ⟨y, hy, h1⟩
    · exact absurd (hmax F h1 hσF hzF) hz
    · by_cases hyσ : y ∈ σ
      · refine absurd ⟨hν, y, hyσ, hK _ h1 _ ?_⟩ hνZ
        intro x hx
        have hzy : z ≠ y := fun e => hz (hστ (e ▸ hyσ))
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_erase.mpr ⟨hzy, hzF⟩
        rcases mem_union.mp hx with hx | hx
        · exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hσF (mem_erase.mp hx).2⟩
        · exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp (hν hx)).2 (e ▸ hyσ),
            hsub (mem_union_right _ hx)⟩
      · have h2 : σ ⊆ F.erase y := subset_erase.mpr ⟨hσF, hyσ⟩
        have h3 : y = z := by
          by_contra h3
          exact hz (hmax _ h1 h2 (mem_erase.mpr ⟨Ne.symm h3, hzF⟩))
        exact h3 ▸ h1
  have hzσ : ∀ z ∉ τ, z ∉ σ := fun z hz h1 => hz (hστ h1)
  have hstep := collapses_finset (e := 5) L (univ \ τ) fun T hT z hz hzT => by
    have hzτ := (mem_sdiff.mp hz).2
    have hcard : #(insert z σ) ≤ 3 := (card_insert_le _ _).trans (by omega)
    have hJ : Collapses 2 {F | F ⊆ τ \ σ} (stepComplex K σ (τ \ σ) z) := by
      by_cases hv : ∅ ∈ stepComplex K σ (τ \ σ) z
      · exact collapses_simplex_to hε _ _ (down_stepComplex hK _ _ _) hv
          (regLE_stepComplex hε hK hreg hστ hσ hσ2 hτ hmax hzτ) fun F hF => hF.1
      · have : stepComplex K σ (τ \ σ) z = ∅ := by
          by_contra h1
          obtain ⟨F, hF⟩ := Set.nonempty_iff_ne_empty.mpr h1
          exact hv (down_stepComplex hK _ _ _ _ hF _ (empty_subset _))
        rw [this]; exact collapses_simplex 2 _
    have hd : ∀ ν ⊆ τ \ σ, Disjoint ν (insert z σ) := fun ν hν => disjoint_left.mpr fun x hx h1 => by
      obtain ⟨h2, h3⟩ := mem_sdiff.mp (hν hx)
      rcases mem_insert.mp h1 with rfl | h1
      exacts [hzτ h2, h3 h1]
    have hl := hJ.lift (insert z σ) hd (L T) (by
      intro ν hν hνZ
      constructor
      · refine ⟨(mem_tolerance_one hK).mpr (Or.inr ⟨z, by simp, hK _ hτ _ fun x hx => ?_⟩), ?_⟩
        · obtain ⟨h1, h2⟩ := mem_erase.mp hx
          rcases mem_union.mp h2 with h2 | h2
          · exact hστ ((mem_insert.mp h2).resolve_left h1)
          · exact (mem_sdiff.mp (hν h2)).1
        · rintro z' hz' ⟨h1, -, -⟩
          have hz'τ := (mem_sdiff.mp (hT hz')).2
          have h2 := h1 (mem_insert_self z' σ)
          rcases mem_union.mp h2 with h2 | h2
          · rcases mem_insert.mp h2 with rfl | h2
            exacts [hzT hz', hzσ z' hz'τ h2]
          · exact hz'τ (mem_sdiff.mp (hν h2)).1
      · intro F hF hsub x hx
        obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
        rw [mem_insert, not_or] at h2
        have h3 := habove z hzτ ν hν hνZ F hF.1 hsub
        refine mem_sdiff.mpr ⟨hmax _ h3 (subset_erase.mpr ⟨(subset_insert _ _).trans
          (subset_union_left.trans hsub), hzσ z hzτ⟩) (mem_erase.mpr ⟨h2.1, h1⟩), h2.2⟩)
    refine Collapses.mono (by omega : 2 + #(insert z σ) ≤ 5) ?_
    have e : L (insert z T) = L T \ {F | insert z σ ⊆ F ∧ F \ insert z σ ∈ {F | F ⊆ τ \ σ} ∧
        F \ insert z σ ∉ stepComplex K σ (τ \ σ) z} := by
      ext F
      simp only [L, D, Set.mem_ofPred_eq, Set.mem_sdiff, mem_insert, forall_eq_or_imp]
      tauto
    rw [e]; exact hl
  have e1 : L ∅ = tolerance K 1 := by ext F; simp [L]
  have e2 : L (univ \ τ) = tolerance (K \ {ρ | σ ⊆ ρ}) 1 := by
    ext F
    rw [mem_tolerance_one hK']
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      push Not at h3
      obtain ⟨h3, h4⟩ := h3
      have hσF : σ ⊆ F := by
        by_contra h5
        rcases (mem_tolerance_one hK).mp h1 with h6 | ⟨y, hy, h6⟩
        · exact h3 ⟨h6, h5⟩
        · exact h4 y hy ⟨h6, fun h7 => h5 (Subset.trans h7 (erase_subset _ _))⟩
      obtain ⟨s, hs⟩ := hσ
      have hFK : F ∉ K := fun h5 => h4 s (hσF hs)
        ⟨hK _ h5 _ (erase_subset _ _), fun h6 => notMem_erase s F (h6 hs)⟩
      obtain ⟨z, hz, h5⟩ := ((mem_tolerance_one hK).mp h1).resolve_left hFK
      have h6 : σ ⊆ F.erase z := by
        by_contra h6; exact h4 z hz ⟨h5, h6⟩
      have h7 := hmax _ h5 h6
      have hzτ : z ∉ τ := fun h8 => hFK (hK _ hτ _ fun x hx => by
        by_cases h9 : x = z
        · exact h9 ▸ h8
        · exact h7 (mem_erase.mpr ⟨h9, hx⟩))
      refine h2 z (by simpa using hzτ) ⟨insert_subset hz hσF, fun x hx => ?_, ?_⟩
      · obtain ⟨h8, h9⟩ := mem_sdiff.mp hx
        rw [mem_insert, not_or] at h9
        exact mem_sdiff.mpr ⟨h7 (mem_erase.mpr ⟨h9.1, h8⟩), h9.2⟩
      · rintro ⟨-, s', hs', h8⟩
        refine h4 s' (hσF hs') ⟨hK _ h8 _ fun x hx => ?_, fun h9 => notMem_erase s' F (h9 hs')⟩
        obtain ⟨h9, h10⟩ := mem_erase.mp hx
        by_cases h11 : x ∈ insert z σ
        · rcases mem_insert.mp h11 with rfl | h11
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (mem_union_left _ (mem_erase.mpr ⟨h9, h11⟩))
        · exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr ⟨h10, h11⟩))
    · intro h1
      refine ⟨(mem_tolerance_one hK).mpr (h1.imp (fun h => h.1) fun ⟨y, hy, h⟩ => ⟨y, hy, h.1⟩), ?_⟩
      rintro z hz ⟨h2, h3, h4⟩
      have hzτ := (mem_sdiff.mp hz).2
      have hσF : σ ⊆ F := (subset_insert _ _).trans h2
      rcases h1 with h1 | ⟨y, hy, h1⟩
      · exact h1.2 hσF
      · have hyσ : y ∈ σ := by
          by_contra h5; exact h1.2 (subset_erase.mpr ⟨hσF, h5⟩ : σ ⊆ F.erase y)
        refine h4 ⟨h3, y, hyσ, hK _ h1.1 _ fun x hx => ?_⟩
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_erase.mpr ⟨fun e => hzσ x hzτ (e ▸ hyσ), h2 (mem_insert_self _ _)⟩
        rcases mem_union.mp hx with hx | hx
        · exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hσF (mem_erase.mp hx).2⟩
        · obtain ⟨h5, h6⟩ := mem_sdiff.mp hx
          exact mem_erase.mpr ⟨fun e => h6 (mem_insert_of_mem (e ▸ hyσ)), h5⟩
  rw [e1, e2] at hstep
  exact hstep

/-- **Theorem B.** If `K` is 2-collapsible, then `T_1(K)` is 5-collapsible. -/
theorem theorem_B {K : Set (Finset V)} (hK : Down K) (h : IsCollapsible 2 K) :
    IsCollapsible 5 (tolerance K 1) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    have : tolerance (∅ : Set (Finset V)) 1 = ∅ := by ext F; simp [tolerance]
    rw [this]; exact Relation.ReflTransGen.refl
  | head h1 hrest ih =>
    exact (collapses_tolerance_step hK (Relation.ReflTransGen.head h1 hrest) h1).trans
      (ih (h1.down hK))

end ToleranceOneLeray
