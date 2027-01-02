/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see ChenPrescribedParityMarker/LICENSE.

The sunflower lemmas and the induction are adapted from
integrations/mission-proofs/live/chen-parity-free-exact-one-marker.lean in this repository (proof by
Jaaaayden, written in an automated proving harness).  Changes: paths with prescribed parities instead of connected
sets.
-/
import Conjectures.ChenPrescribedParityMarker.FreeCase

/-!
# The prescribed-parity theorem for finite vertex types

A counterexample defines a haven: the value at `S` is the component that contains all paths of the
prescribed parities that avoid `S`.  Either `t` demands are independent in this haven, and
`free_case` applies, or a sunflower argument gives disjoint paths.

The sunflower argument follows the parity-free proof in `Free.lean`.
-/

namespace ChenPrescribedParityMarker

/-- Many petals give disjoint paths of the prescribed parities. -/
lemma parity_sunflower_fin {V ι : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (θ : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (ev : ι → Bool) (w t : ℕ) (hw : w + 1 ≤ θ) (S0 : Finset V)
    (hS0 : S0.card = w) (hsat : ∀ s ∈ S0, ∃ b ∈ h.β S0, G.Adj b s) (F : Finset (Finset V))
    (hF : ∀ U ∈ F, U.card ≤ w + 1 ∧ h.β U ⊆ h.β S0 ∧ ∃ i l, (PEl G e ev i l ∧
      ∀ v ∈ l, v ∈ h.β S0) ∧ e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U)
    (hFd : ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → h.β U ∪ h.β U' = h.β S0) (hFc : t + w ≤ F.card) (hex : t ≠ 0) :
    ∃ I : Finset ι, I.card = t ∧ HP G e ev I := by
  classical
  have hS0θ : S0.card ≤ θ := by omega
  have hbad : (F.filter (fun U => ¬ S0 ⊆ U)).card ≤ S0.card := by
    apply card_hit S0 (fun U : Finset V => {s | s ∈ S0 ∧ s ∉ U})
    · intro U hU U' hU' hne
      have hU := (Finset.mem_filter.mp hU).1
      have hU' := (Finset.mem_filter.mp hU').1
      rw [Set.disjoint_left]
      rintro s ⟨hs, hsU⟩ ⟨_, hsU'⟩
      obtain ⟨b, hb, hbs⟩ := hsat s hs
      have hsn := h.disj S0 hS0θ s hs
      rw [← hFd U hU U' hU' hne] at hb
      rcases hb with hb | hb
      · exact hsn ((hF U hU).2.1 (h.closed U ((hF U hU).1.trans hw) b hb s hsU hbs))
      · exact hsn ((hF U' hU').2.1 (h.closed U' ((hF U' hU').1.trans hw) b hb s hsU' hbs))
    · intro U hU
      have := (Finset.mem_filter.mp hU).2
      rw [Finset.not_subset] at this
      obtain ⟨s, hs, hsU⟩ := this
      exact ⟨s, hs, hs, hsU⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun U => S0 ⊆ U)
  obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq
    (show t ≤ (F.filter (fun U => S0 ⊆ U)).card by omega)
  have hQF : ∀ U ∈ Q, U ∈ F ∧ S0 ⊆ U := fun U hU => Finset.mem_filter.mp (hQ hU)
  have hQ1 : ∀ U, ∃ (i : ι) (l : List V), U ∈ Q → (PEl G e ev i l ∧ ∀ v ∈ l, v ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U := by
    intro U
    by_cases hU : U ∈ Q
    · obtain ⟨i, l, hl⟩ := (hF U (hQF U hU).1).2.2
      exact ⟨i, l, fun _ => hl⟩
    · have hne : F.Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        by_cases hQ0 : Q = ∅
        · exact absurd hQc (by
            rw [hQ0]; intro h1
            exact hex h1.symm)
        · obtain ⟨U', hU'⟩ := Finset.nonempty_iff_ne_empty.mpr hQ0
          have := (hQF U' hU').1
          rw [h0] at this; simp at this
      obtain ⟨U', hU'⟩ := hne
      obtain ⟨i, l, _⟩ := (hF U' hU').2.2
      exact ⟨i, l, fun h => absurd h hU⟩
  choose g p hg using hQ1
  -- a path that enters the smaller value would have to use the new vertex twice
  have hpE : ∀ U ∈ Q, ∀ v ∈ p U, v ∉ h.β U := by
    intro U hU v hv hvU
    have hUθ : U.card ≤ θ := (hF U (hQF U hU).1).1.trans hw
    obtain ⟨⟨⟨hl, _⟩, hlβ⟩, hx, hy⟩ := hg U hU
    have hone : (U \ S0).card ≤ 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (hQF U hU).2
      have h2 := (hF U (hQF U hU).1).1
      omega
    obtain ⟨l1, l2, e1⟩ := List.append_of_mem hv
    have hout : ∀ m : List V, m.IsChain G.Adj → (∀ z ∈ m, z ∈ p U) → v ∈ m →
        ∀ z ∈ m, z ∉ h.β U → ∃ u ∈ m, u ∈ U \ S0 := by
      intro m hm hmp hvm z hz hzU
      by_contra hcon
      push Not at hcon
      refine hzU (haven_list U hUθ hm ?_ hvm hvU z hz)
      intro u hu huU
      exact hcon u hu (Finset.mem_sdiff.mpr ⟨huU, fun h' => h.disj S0 hS0θ u h' (hlβ u (hmp u hu))⟩)
    rw [e1] at hl
    obtain ⟨u, hu, huU⟩ := hout (l1 ++ [v]) hl.left.2.1 (by intro z; rw [e1]; simp; tauto) (by simp)
      _ hl.left.start_mem hx
    obtain ⟨u', hu', huU'⟩ := hout (v :: l2) hl.right.2.1 (by intro z; rw [e1]; simp; tauto) (by simp)
      _ hl.right.end_mem hy
    have huu : u = u' := Finset.card_le_one.mp hone u huU u' huU'
    subst huu
    have hnv : u ≠ v := fun e' => h.disj U hUθ v (e' ▸ (Finset.mem_sdiff.mp huU).1) hvU
    have hu1 : u ∈ l1 := by simpa [hnv] using hu
    exact (List.nodup_append.mp hl.1).2.2 u hu1 u hu' rfl
  obtain ⟨I, hI, hP⟩ := hp_of_disjoint (G := G) (e := e) (ev := ev) Q g p (fun U hU => (hg U hU).1.1) (by
    intro U hU U' hU' hne v hv hv'
    have h1 := (hg U hU).1.2 v hv
    rw [← hFd U (hQF U hU).1 U' (hQF U' hU').1 hne] at h1
    rcases h1 with h1 | h1
    · exact hpE U hU v hv h1
    · exact hpE U' hU' v hv' h1)
  exact ⟨I, hI.trans hQc, hP⟩

set_option maxHeartbeats 1000000 in
/-- Either `t` demands are independent in the haven or there are disjoint paths for `t` demands. -/
lemma parity_sunflower {V ι : Type} [Fintype V] [Fintype ι] (G : SimpleGraph V) (θ t : ℕ)
    (h : Haven G θ) (e : ι × Bool ↪ V) (ev : ι → Bool) (ht0 : t ≠ 0) (hθ : 2 * t + (3 * t) * (2 * t + 1) + 4 * t + 4 ≤ θ)
    (hdem : ∀ S : Finset V, S.card ≤ θ → ∃ i l, PEl G e ev i l ∧ ∀ v ∈ l, v ∈ h.β S)
    (hno : ¬ ∃ I : Finset ι, I.card = t ∧ Ind h (ends e I)) :
    ∃ I : Finset ι, I.card = t ∧ HP G e ev I := by
  classical
  have mono : ∀ A B : Finset V, A ⊆ B → Ind h B → Ind h A := by
    intro A B hAB hB S
    refine (Finset.card_le_card ?_).trans (hB S)
    intro v hv
    exact mem_beh.mpr ⟨hAB (mem_beh.mp hv).1, (mem_beh.mp hv).2⟩
  have hends : ∀ I J : Finset ι, I ⊆ J → ends e I ⊆ ends e J := by
    intro I J hIJ v hv
    obtain ⟨i, hi, b, hb⟩ := mem_ends.mp hv
    exact mem_ends.mpr ⟨i, hIJ hi, b, hb⟩
  -- maximal family
  let FI : Finset (Finset ι) := Finset.univ.filter (fun I => Ind h (ends e I))
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image FI Finset.card ⟨∅, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun S => ?_⟩
    simp [ends, beh]⟩
  have hInd : Ind h (ends e I) := (Finset.mem_filter.mp hIF).2
  have hIt : I.card < t := by
    by_contra hge
    push Not at hge
    obtain ⟨I', hI', hc⟩ := Finset.exists_subset_card_eq hge
    exact hno ⟨I', hc, mono _ _ (hends _ _ hI') hInd⟩
  set W := ends e I with hW
  obtain ⟨w, hw⟩ : ∃ w, w = W.card := ⟨_, rfl⟩
  have hw2 : w = 2 * I.card := by rw [hw, hW, card_ends]
  have hwt : w ≤ 2 * t := by omega
  have hfull : ∀ S : Finset V, (∀ v ∈ W, v ∉ h.β S) → w ≤ S.card := by
    intro S hS
    refine le_trans ?_ (hInd S)
    rw [hw]
    exact Finset.card_le_card (fun v hv => mem_beh.mpr ⟨hv, hS v hv⟩)
  let FS : Finset (Finset V) := Finset.univ.filter (fun S => S.card ≤ w ∧ ∀ v ∈ W, v ∉ h.β S)
  obtain ⟨S1, hS1F, hS1min⟩ := Finset.exists_min_image FS (fun S => (h.β S).ncard) ⟨W, by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, fun v hv => h.disj W (by omega) v hv⟩⟩
  obtain ⟨_, hS1c, hS1W⟩ := Finset.mem_filter.mp hS1F
  -- saturate
  let S0 : Finset V := Finset.univ.filter (fun v => v ∉ h.β S1 ∧ ∃ b ∈ h.β S1, G.Adj b v)
  have hS01 : S0 ⊆ S1 := by
    intro v hv
    obtain ⟨_, h1, b, hb, hbv⟩ := Finset.mem_filter.mp hv
    by_contra hvS
    exact h1 (h.closed S1 (by omega) b hb v hvS hbv)
  have hS0c' := Finset.card_le_card hS01
  have hβ : h.β S0 = h.β S1 := by
    obtain ⟨c, hc⟩ := h.ne S1 (by omega)
    refine haven_eq h _ (h.conn S1 (by omega)) S0 (by omega) ?_ hc (h.anti _ _ hS01 (by omega) hc)
    intro v; simp [S0]
  have hS0W : ∀ v ∈ W, v ∉ h.β S0 := by rw [hβ]; exact hS1W
  have hS0c : S0.card = w := le_antisymm (by omega) (hfull S0 hS0W)
  have hsat : ∀ s ∈ S0, ∃ b ∈ h.β S0, G.Adj b s := by
    intro s hs; rw [hβ]; exact (Finset.mem_filter.mp hs).2.2
  have hmin : ∀ S : Finset V, S.card ≤ w → h.β S ⊆ h.β S0 → h.β S = h.β S0 := by
    intro S hSc hSs
    apply Set.eq_of_subset_of_ncard_le hSs _ (Set.toFinite _)
    rw [hβ]
    exact hS1min S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSc, fun v hv hvS =>
      hS0W v hv (hSs hvS)⟩)
  let PU : Finset V → Prop := fun U => U.card ≤ w + 1 ∧ h.β U ⊆ h.β S0 ∧ h.β U ≠ h.β S0
  have live : ∀ i, e (i, false) ∈ h.β S0 → e (i, true) ∈ h.β S0 →
      ∃ U, PU U ∧ e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U := by
    intro i hx hy
    have hiI : i ∉ I := fun hi => hS0W _ (mem_ends.mpr ⟨i, hi, false, rfl⟩) hx
    have hnI : ¬ Ind h (ends e (insert i I)) := by
      intro hbad
      have := hImax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbad⟩)
      rw [Finset.card_insert_of_notMem hiI] at this
      omega
    unfold Ind at hnI
    push Not at hnI
    obtain ⟨S', hS'⟩ := hnI
    have memI : ∀ v, v ∈ ends e (insert i I) → v = e (i, false) ∨ v = e (i, true) ∨ v ∈ W := by
      intro v hv
      obtain ⟨j, hj, b, rfl⟩ := mem_ends.mp hv
      rcases Finset.mem_insert.mp hj with rfl | hj
      · cases b <;> simp
      · exact Or.inr (Or.inr (mem_ends.mpr ⟨j, hj, b, rfl⟩))
    have hS'c : S'.card ≤ w + 1 := by
      have h1 : (beh h (ends e (insert i I)) S').card ≤ (ends e (insert i I)).card :=
        Finset.card_le_card (fun v hv => (mem_beh.mp hv).1)
      rw [card_ends, Finset.card_insert_of_notMem hiI] at h1
      omega
    obtain ⟨U, J, hUJ, hU0, hU', hJ⟩ := haven_submod h S0 S' (by omega)
    have hJc : (beh h W S').card ≤ J.card := by
      refine le_trans (Finset.card_le_card ?_) (hInd J)
      intro v hv
      obtain ⟨h1, h2⟩ := mem_beh.mp hv
      refine mem_beh.mpr ⟨h1, ?_⟩
      rw [hJ]
      rintro (h3 | h3)
      · exact hS0W v h1 h3
      · exact h2 h3
    -- helper for one end only
    have one : ∀ z, z ∈ h.β S0 → z ∉ h.β S' →
        (∀ v ∈ beh h (ends e (insert i I)) S', v = z ∨ v ∈ beh h W S') → False := by
      intro z hz hzS hall
      have h1 : (beh h (ends e (insert i I)) S') ⊆ insert z (beh h W S') := by
        intro v hv; exact Finset.mem_insert.mpr (hall v hv)
      have h2 := Finset.card_le_card h1
      have h3 := Finset.card_insert_le z (beh h W S')
      have h4 := hmin U (by omega) hU0
      exact hzS (hU' (h4 ▸ hz))
    by_cases hxS : e (i, false) ∈ h.β S'
    · exfalso
      by_cases hyS : e (i, true) ∈ h.β S'
      · have h1 : (beh h (ends e (insert i I)) S') ⊆ beh h W S' := by
          intro v hv
          obtain ⟨h1, h2⟩ := mem_beh.mp hv
          rcases memI v h1 with rfl | rfl | h3
          · exact absurd hxS h2
          · exact absurd hyS h2
          · exact mem_beh.mpr ⟨h3, h2⟩
        have h2 := Finset.card_le_card h1
        have h3 := hInd S'
        omega
      · refine one _ hy hyS ?_
        intro v hv
        obtain ⟨h1, h2⟩ := mem_beh.mp hv
        rcases memI v h1 with rfl | rfl | h3
        · exact absurd hxS h2
        · exact Or.inl rfl
        · exact Or.inr (mem_beh.mpr ⟨h3, h2⟩)
    · by_cases hyS : e (i, true) ∈ h.β S'
      · exfalso
        refine one _ hx hxS ?_
        intro v hv
        obtain ⟨h1, h2⟩ := mem_beh.mp hv
        rcases memI v h1 with rfl | rfl | h3
        · exact Or.inl rfl
        · exact absurd hyS h2
        · exact Or.inr (mem_beh.mpr ⟨h3, h2⟩)
      · refine ⟨U, ⟨?_, hU0, fun hbad => hxS (hU' (hbad ▸ hx))⟩, fun hb => hxS (hU' hb),
          fun hb => hyS (hU' hb)⟩
        have h1 : (beh h (ends e (insert i I)) S') ⊆
            insert (e (i, false)) (insert (e (i, true)) (beh h W S')) := by
          intro v hv
          obtain ⟨h1, h2⟩ := mem_beh.mp hv
          rcases memI v h1 with rfl | rfl | h3
          · simp
          · simp
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (mem_beh.mpr ⟨h3, h2⟩))
        have h2 := Finset.card_le_card h1
        have h3 := Finset.card_insert_le (e (i, false)) (insert (e (i, true)) (beh h W S'))
        have h4 := Finset.card_insert_le (e (i, true)) (beh h W S')
        omega
  let MU : Finset V → Prop := fun U => PU U ∧ ∀ U', PU U' → h.β U' ⊆ h.β U → h.β U' = h.β U
  have minex : ∀ U, PU U → ∃ M, MU M ∧ h.β M ⊆ h.β U := by
    intro U hU
    obtain ⟨M, hM, hMm⟩ := Finset.exists_min_image
      (Finset.univ.filter (fun U' => PU U' ∧ h.β U' ⊆ h.β U)) (fun S => (h.β S).ncard)
      ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU, subset_rfl⟩⟩
    obtain ⟨_, hM1, hM2⟩ := Finset.mem_filter.mp hM
    refine ⟨M, ⟨hM1, fun U' hU' hs => ?_⟩, hM2⟩
    exact Set.eq_of_subset_of_ncard_le hs (hMm U' (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hU', hs.trans hM2⟩)) (Set.toFinite _)
  have cover : ∀ U U', MU U → MU U' → h.β U ≠ h.β U' → h.β U ∪ h.β U' = h.β S0 := by
    intro U U' hU hU' hne
    have c1 := hU.1.1
    have c2 := hU'.1.1
    obtain ⟨A, J, hAJ, hA1, hA2, hJ⟩ := haven_submod h U U' (by omega)
    have hAc : w + 2 ≤ A.card := by
      by_contra hlt
      have hPA : PU A := by
        refine ⟨by omega, hA1.trans hU.1.2.1, fun hbad => hU.1.2.2 ?_⟩
        exact Set.Subset.antisymm hU.1.2.1 (hbad ▸ hA1)
      exact hne ((hU.2 A hPA hA1).symm.trans (hU'.2 A hPA hA2))
    rw [← hJ]
    exact hmin J (by omega) (hJ ▸ Set.union_subset hU.1.2.1 hU'.1.2.1)
  let Good : Finset (Finset V) → Prop := fun F =>
    (∀ U ∈ F, MU U ∧ ∃ i l, (PEl G e ev i l ∧ ∀ v ∈ l, v ∈ h.β S0) ∧
      e (i, false) ∉ h.β U ∧ e (i, true) ∉ h.β U) ∧
    ∀ U ∈ F, ∀ U' ∈ F, U ≠ U' → h.β U ≠ h.β U'
  obtain ⟨F, hFF, hFmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Good]⟩⟩
  have hF : Good F := (Finset.mem_filter.mp hFF).2
  by_cases hbig : t + w ≤ F.card
  · exact parity_sunflower_fin G θ h e ev w t (by omega) S0 hS0c hsat F
      (fun U hU => ⟨(hF.1 U hU).1.1.1, (hF.1 U hU).1.1.2.1, (hF.1 U hU).2⟩)
      (fun U hU U' hU' hne => cover U U' (hF.1 U hU).1 (hF.1 U' hU').1 (hF.2 U hU U' hU' hne)) hbig ht0
  exfalso
  let S := S0 ∪ F.biUnion id
  have hSc : S.card ≤ θ := by
    have h1 : (F.biUnion id).card ≤ F.card * (w + 1) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun U hU => (hF.1 U hU).1.1.1)
    have h2 : F.card * (w + 1) ≤ (3 * t) * (2 * t + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 := Finset.card_union_le S0 (F.biUnion id)
    have h4 : S.card = (S0 ∪ F.biUnion id).card := rfl
    omega
  obtain ⟨i, l, hl, hlS⟩ := hdem S hSc
  have hx := hlS _ hl.1.start_mem
  have hy := hlS _ hl.1.end_mem
  have hSS0 := h.anti S0 S Finset.subset_union_left hSc
  obtain ⟨U, hU, hxU, hyU⟩ := live i (hSS0 hx) (hSS0 hy)
  obtain ⟨M, hM, hMU⟩ := minex U hU
  by_cases hex : ∃ M' ∈ F, h.β M' = h.β M
  · obtain ⟨M', hM', hMM⟩ := hex
    have h1 : M' ⊆ S := by
      intro v hv
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨M', hM', hv⟩)
    exact hxU (hMU (hMM ▸ h.anti M' S h1 hSc hx))
  · push Not at hex
    have hMF : M ∉ F := fun hh => hex M hh rfl
    have hgood : Good (insert M F) := by
      constructor
      · intro U1 hU1
        rcases Finset.mem_insert.mp hU1 with rfl | hU1
        · exact ⟨hM, i, l, ⟨hl, fun v hv => hSS0 (hlS v hv)⟩, fun hb => hxU (hMU hb), fun hb => hyU (hMU hb)⟩
        · exact hF.1 U1 hU1
      · intro U1 hU1 U2 hU2 hne
        rcases Finset.mem_insert.mp hU1 with h1 | h1
        · rcases Finset.mem_insert.mp hU2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne
          · rw [h1]; exact (hex U2 h2).symm
        · rcases Finset.mem_insert.mp hU2 with h2 | h2
          · rw [h2]; exact hex U1 h1
          · exact hF.2 U1 h1 U2 h2 hne
    have := hFmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood⟩)
    rw [Finset.card_insert_of_notMem hMF] at this
    omega

lemma restr_lp {V : Type} {G : SimpleGraph V} {R : Set V} {l : List V} {a b : V}
    (h : LP (Restr G R) l a b) (hab : a ≠ b) : LP G l a b ∧ ∀ v ∈ l, v ∈ R := by
  refine ⟨⟨h.1, h.2.1.imp (fun _ _ h => h.1), h.2.2⟩, ?_⟩
  exact fun v hv => restr_sub h.conn h.start_mem h.end_mem hab hv

lemma lp_restr {V : Type} {G : SimpleGraph V} {R : Set V} {l : List V} {a b : V}
    (h : LP G l a b) (hR : ∀ v ∈ l, v ∈ R) : LP (Restr G R) l a b := by
  refine ⟨h.1, ?_, h.2.2⟩
  have := h.2.1
  clear h
  induction l with
  | nil => exact List.isChain_nil
  | cons x l ih =>
    cases l with
    | nil => exact List.isChain_singleton _
    | cons y l =>
      have h := List.isChain_cons_cons.mp this
      exact List.isChain_cons_cons.mpr ⟨⟨h.1, hR x (by simp), hR y (by simp)⟩,
        ih (fun v hv => hR v (List.mem_cons_of_mem _ hv)) h.2⟩

lemma ends_ne {V ι : Type} (e : ι × Bool ↪ V) (i : ι) : e (i, false) ≠ e (i, true) := by
  intro h; have := e.injective h; simp at this

lemma restr_pel {V ι : Type} {G : SimpleGraph V} {R : Set V} {e : ι × Bool ↪ V} {ev : ι → Bool}
    {i : ι} {l : List V} (h : PEl (Restr G R) e ev i l) : PEl G e ev i l ∧ ∀ v ∈ l, v ∈ R :=
  ⟨⟨(restr_lp h.1 (ends_ne e i)).1, h.2⟩, (restr_lp h.1 (ends_ne e i)).2⟩

/-- Add a path outside `R` to a packing inside `R`. -/
lemma add_hp {V ι : Type} {G : SimpleGraph V} {R : Set V} {e : ι × Bool ↪ V} {ev : ι → Bool}
    {I : Finset ι} (hP : HP (Restr G R) e ev I) (j : ι) (l : List V) (hl : PEl G e ev j l)
    (hd : ∀ v ∈ l, v ∉ R) : ∃ I' : Finset ι, I'.card = I.card + 1 ∧ HP G e ev I' := by
  classical
  obtain ⟨p, hp, hp3⟩ := hP
  have hjI : j ∉ I := fun hj =>
    hd _ hl.1.start_mem ((restr_pel (hp j hj)).2 _ (hp j hj).1.start_mem)
  have hne : ∀ i ∈ I, i ≠ j := fun i hi h => hjI (h ▸ hi)
  refine ⟨insert j I, Finset.card_insert_of_notMem hjI, Function.update p j l, ?_, ?_⟩
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa using hl
    · rw [Function.update_of_ne (hne i hi)]; exact (restr_pel (hp i hi)).1
  · intro v a ha b hb c hc hva hvb hvc
    have key : ∀ i ∈ insert j I, v ∈ Function.update p j l i →
        (i = j ∧ v ∈ l) ∨ (i ∈ I ∧ v ∈ p i ∧ v ∈ R) := by
      intro i hi hv
      by_cases h : i = j
      · subst h; exact Or.inl ⟨rfl, by simpa using hv⟩
      · have hi := Finset.mem_of_mem_insert_of_ne hi h
        rw [Function.update_of_ne h] at hv
        exact Or.inr ⟨hi, hv, (restr_pel (hp i hi)).2 v hv⟩
    rcases key a ha hva with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
      rcases key b hb hvb with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
    · exact Or.inl (a1.trans b1.symm)
    · exact absurd b3 (hd v a2)
    · exact absurd a3 (hd v b2)
    · rcases key c hc hvc with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
      · exact absurd a3 (hd v c2)
      · exact hp3 v a a1 b b1 c c1 a2 b2 c2

/-- The prescribed-parity theorem for lists of vertices: `t` different demands have
eligible paths with at most two through each vertex, or a bounded set that meets all eligible paths. -/
theorem parity_sets (t : ℕ) : ∃ f : ℕ, ∀ (V ι : Type) [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (e : ι × Bool ↪ V) (ev : ι → Bool), (∃ I : Finset ι, I.card = t ∧ HP G e ev I) ∨
      ∃ S : Finset V, S.card ≤ f ∧ PHit G e ev S := by
  classical
  induction t with
  | zero => exact ⟨0, fun V ι _ _ G e ev => Or.inl ⟨∅, rfl, fun _ => [], by simp, by simp⟩⟩
  | succ t ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨θ0, f1, hθ0⟩ := free_case (t + 1) (by omega)
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = θ0 + (2 * (t + 1) + (3 * (t + 1)) * (2 * (t + 1) + 1)
      + 4 * (t + 1) + 4) := ⟨_, rfl⟩
    refine ⟨θ + f + f + f1, fun V ι _ _ G e ev => ?_⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨hnp, hnh⟩ := hcon
    have hex : ∀ S : Finset V, ∃ (i : ι) (l : List V), S.card ≤ θ →
        PEl G e ev i l ∧ ∀ v ∈ l, v ∉ S := by
      have hex0 : ∀ S : Finset V, S.card ≤ θ → ∃ (i : ι) (l : List V),
          PEl G e ev i l ∧ ∀ v ∈ l, v ∉ S := by
        intro S hS
        have := hnh S (by omega)
        unfold PHit at this
        push Not at this
        obtain ⟨i, l, h1, h2⟩ := this
        exact ⟨i, l, h1, fun v hv hvS => h2 v hvS hv⟩
      intro S
      by_cases hS : S.card ≤ θ
      · obtain ⟨i, l, h⟩ := hex0 S hS
        exact ⟨i, l, fun _ => h⟩
      · obtain ⟨i, l, _⟩ := hex0 ∅ (by simp)
        exact ⟨i, l, fun h => absurd h hS⟩
    choose i0 l0 hl0 using hex
    let β : Finset V → Set V := fun S => Comp G {v | v ∉ S} (e (i0 S, false))
    have hstart : ∀ S : Finset V, S.card ≤ θ → e (i0 S, false) ∈ {v | v ∉ S} :=
      fun S hS => (hl0 S hS).2 _ (hl0 S hS).1.1.start_mem
    have hKβ : ∀ S : Finset V, S.card ≤ θ → ∀ v ∈ l0 S, v ∈ β S := fun S hS =>
      conn_sub_comp (hstart S hS) (hl0 S hS).1.1.conn (hl0 S hS).2 (hl0 S hS).1.1.start_mem comp_self
    have huniq : ∀ S : Finset V, S.card ≤ θ → ∀ (j : ι) (l : List V), PEl G e ev j l →
        (∀ v ∈ l, v ∉ S) → ∀ v ∈ l, v ∈ β S := by
      intro S hS j l hl hlS
      by_contra hnot
      have hdisj : ∀ v ∈ l, v ∉ β S := by
        intro v hv hvβ
        exact hnot (conn_sub_comp (hstart S hS) hl.1.conn hlS hv hvβ)
      rcases hf V ι (Restr G (β S)) e ev with ⟨I, hI, hP⟩ | ⟨S1, hS1, hh1⟩
      · obtain ⟨I', hI', hP'⟩ := add_hp hP j l hl hdisj
        exact hnp I' (by omega) hP'
      rcases hf V ι (Restr G {v | v ∉ S ∧ v ∉ β S}) e ev with ⟨I, hI, hP⟩ | ⟨S2, hS2, hh2⟩
      · obtain ⟨I', hI', hP'⟩ := add_hp hP (i0 S) (l0 S) (hl0 S hS).1
          (fun v hv hv' => hv'.2 (hKβ S hS v hv))
        exact hnp I' (by omega) hP'
      refine hnh (S ∪ S1 ∪ S2) ?_ ?_
      · have c1 := Finset.card_union_le (S ∪ S1) S2
        have c2 := Finset.card_union_le S S1
        omega
      · intro i l' hl'
        by_contra hno
        push Not at hno
        have hS' : ∀ v ∈ l', v ∈ {v | v ∉ S} := fun v hv hvS =>
          hno v (Finset.mem_union_left _ (Finset.mem_union_left _ hvS)) hv
        by_cases hm : ∃ v ∈ l', v ∈ β S
        · obtain ⟨v, hv, hvβ⟩ := hm
          have hs := conn_sub_comp (hstart S hS) hl'.1.conn hS' hv hvβ
          obtain ⟨u, hu, huK⟩ := hh1 i l' ⟨lp_restr hl'.1 hs, hl'.2⟩
          exact hno u (Finset.mem_union_left _ (Finset.mem_union_right _ hu)) huK
        · push Not at hm
          obtain ⟨u, hu, huK⟩ := hh2 i l' ⟨lp_restr hl'.1 (fun v hv => ⟨hS' v hv, hm v hv⟩), hl'.2⟩
          exact hno u (Finset.mem_union_right _ hu) huK
    let H : Haven G θ :=
      { β := β
        conn := fun S _ => comp_conn
        ne := fun S _ => ⟨_, comp_self⟩
        disj := fun S hS v hv hvβ => comp_sub (hstart S hS) hvβ hv
        closed := fun S hS a ha b hb hab => comp_closed (hstart S hS) ha hb hab
        anti := fun S S' hSS hS' => by
          have hS : S.card ≤ θ := (Finset.card_le_card hSS).trans hS'
          exact conn_sub_comp (hstart S hS) comp_conn
            (fun v hvβ hv => comp_sub (hstart S' hS') hvβ (hSS hv)) comp_self
            (huniq S hS _ _ (hl0 S' hS').1 (fun v hv hvS => (hl0 S' hS').2 v hv (hSS hvS)) _
              (hl0 S' hS').1.1.start_mem) }
    by_cases hInd : ∃ I : Finset ι, I.card = t + 1 ∧ Ind H (ends e I)
    · obtain ⟨I, hI, hInd⟩ := hInd
      rcases hθ0 V ι G e ev θ H I (by omega) hI hInd (fun i l hl S hS hlS => huniq S hS i l hl hlS)
        with ⟨I', hI', hP⟩ | ⟨S, hS, hh⟩
      · exact hnp I' hI' hP
      · exact hnh S (by omega) hh
    · obtain ⟨I, hI, hP⟩ := parity_sunflower G θ (t + 1) H e ev (by omega) (by omega)
        (fun S hS => ⟨i0 S, l0 S, (hl0 S hS).1, hKβ S hS⟩) hInd
      exact hnp I hI hP

end ChenPrescribedParityMarker
