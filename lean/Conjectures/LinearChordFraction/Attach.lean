import Conjectures.LinearChordFraction.Invariant

/-!
# One attachment (Section 3 of PROOF.md, "One attachment")

A new piece is taken from the induction hypothesis, its right side is matched into the designated
set `S` by the matching lemma, and the bounded set of designated right vertices supplied by the
lemma is deleted.
-/

namespace LinearChordFraction

open Finset
open scoped Classical

noncomputable section

lemma nb_succ_le (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ) (V' : Finset ℕ)
    (hin : ∀ x y, (Hg pc q).Adj x y → x ∈ Vs Z pc q ∧ y ∈ Vs Z pc q)
    (hinj : Set.InjOn (pc q).f (pc q).B) (v : ℕ) :
    (nb (Hg pc (q + 1)) V' v).card ≤
      (nb (Hg pc q) (Vs Z pc q) v).card + (nb (pc q).G V' v).card + 2 := by
  have hsub : nb (Hg pc (q + 1)) V' v ⊆ (nb (Hg pc q) (Vs Z pc q) v ∪ nb (pc q).G V' v) ∪
      ({(pc q).f v} ∪ (pc q).B.filter (fun b => (pc q).f b = v)) := by
    intro u hu
    simp only [nb, Finset.mem_filter] at hu
    rcases Hg_succ_adj.mp hu.2 with h | h | ⟨_, h | h⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨(hin _ _ h).2, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu.1, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_singleton.mpr h.2))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨h.1, h.2.symm⟩))
  have hfil : ((pc q).B.filter (fun b => (pc q).f b = v)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (Finset.card_union_le _ _)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left hfil _))
    _ = _ := by simp

set_option maxHeartbeats 1000000 in
/-- **One attachment.** -/
theorem attach {r : ℕ} {C τ η : ℝ} {K : ℕ} (IH : IndStmt r C) (hτ : 0 < τ) (hη : 0 < η)
    (c : Cst) (hc : Valid (min η (τ / 2)) c) (ε : ℝ) (hε : 0 < ε) :
    ∃ c', Valid (min η (τ / 2)) c' ∧ Weaker c c' ∧ ∃ M0 : ℕ, ∀ m ≥ M0,
      ∀ (Z : Finset ℕ) (pc : ℕ → Att) (q : ℕ), Z.card = m → Inv r τ C K c Z m pc q →
      ∀ S ⊆ Z, Sep (Hg pc q) S K → ε * m ≤ S.card →
      ∃ P : Att, Inv r τ C K c' Z m (Function.update pc q P) (q + 1) ∧ P.B.image P.f ⊆ S ∧
        (S.card : ℝ) ≤ P.B.card + ε * m := by
  set σm := min η (τ / 2) with hσmdef
  obtain ⟨hγ, hlam, hlam2, hσ0, hσm⟩ := hc
  have hσmpos : 0 < σm := lt_min hη (by linarith)
  have hσmτ : σm ≤ τ / 2 := min_le_right _ _
  set σ' := (c.σ + σm) / 2 with hσ'
  set σin := max c.σ (σm / 4) with hσin
  set R' : ℕ := 4 + ⌈(K : ℝ) / c.γ⌉₊ + ⌈2 / c.lam⌉₊ with hR'
  have hR'K : (K : ℝ) / c.γ ≤ R' := by
    have := Nat.le_ceil ((K : ℝ) / c.γ)
    have h2 : (⌈(K : ℝ) / c.γ⌉₊ : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈2 / c.lam⌉₊]
    linarith
  have hR'l : 2 / c.lam ≤ R' := by
    have := Nat.le_ceil (2 / c.lam)
    have h2 : (⌈2 / c.lam⌉₊ : ℝ) ≤ R' := by rw [hR']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈(K : ℝ) / c.γ⌉₊]
    linarith
  have hR'4 : 4 ≤ R' := by omega
  obtain ⟨Δp, γp, hγp, M0p, hIH⟩ := IH R' (τ / 2) (σm / 4) (by omega) (by linarith) (by positivity)
  have hσin_lt : σin < σ' := max_lt (by linarith) (by linarith)
  have hσin0 : 0 ≤ σin := le_max_of_le_left hσ0
  obtain ⟨β, hβ, del, hML⟩ := matching_lemma (c.Lc + 2) (c.D + Δp) (min c.γ (γp * ε)) ε σin σ'
    (lt_min hγ (by positivity)) hε hσin0 hσin_lt
  refine ⟨⟨c.D + Δp + 2, min c.γ β, min c.lam (ε / (Δp + 1)), σ', c.Lc + 2⟩,
    ⟨lt_min hγ hβ, lt_min hlam (by positivity), le_trans (min_le_left _ _) hlam2,
      by simp only; linarith, by simp only; linarith⟩,
    ⟨by simp only; omega, min_le_left _ _, min_le_left _ _, by simp only; linarith,
      by simp only; omega⟩, max ⌈(M0p : ℝ) / ε⌉₊ ⌈(del : ℝ) / ε⌉₊, ?_⟩
  intro m hm Z pc q hZ hI S hSZ hsep hSc
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hM0p : (M0p : ℝ) ≤ ε * m := by
    have h1 : ⌈(M0p : ℝ) / ε⌉₊ ≤ m := le_trans (le_max_left _ _) hm
    have h2 : (M0p : ℝ) / ε ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [div_le_iff₀ hε] at h2; linarith
  have hdel : (del : ℝ) ≤ ε * m := by
    have h1 : ⌈(del : ℝ) / ε⌉₊ ≤ m := le_trans (le_max_right _ _) hm
    have h2 : (del : ℝ) / ε ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    rw [div_le_iff₀ hε] at h2; linarith
  have hSm : S.card ≤ m := hZ ▸ Finset.card_le_card hSZ
  have hSmr : (S.card : ℝ) ≤ m := by exact_mod_cast hSm
  have hSM0 : M0p ≤ S.card := by
    have : (M0p : ℝ) ≤ S.card := le_trans hM0p hSc
    exact_mod_cast this
  set o := (Vs Z pc q).sup id + 1 with ho
  obtain ⟨A, B, G, hlow, hdAB, hBc, hRA, hA1, hMΔ, hGe, hdeg, hnb, hLSG, hPPG⟩ :=
    hIH S.card hSM0 o
  -- basic facts
  have hVs_lt : ∀ y ∈ Vs Z pc q, y < o := by
    intro y hy
    have := Finset.le_sup (f := id) hy
    simp only [id] at this
    omega
  have hfr : Disjoint (A ∪ B) (Vs Z pc q) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have := hlow x hx
    have := hVs_lt x hx'
    omega
  have hGin : ∀ x y, G.Adj x y → x ∈ A ∪ B ∧ y ∈ A ∪ B := by
    intro x y h
    rcases hGe x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨Finset.mem_union_left _ h1, Finset.mem_union_right _ h2⟩
    · exact ⟨Finset.mem_union_right _ h1, Finset.mem_union_left _ h2⟩
  have hHin : ∀ x y, (Hg pc q).Adj x y → x ∈ Vs Z pc q ∧ y ∈ Vs Z pc q :=
    fun x y h => hI.hg_in h
  have hZVs : Z ⊆ Vs Z pc q := Z_sub_Vs Z pc q
  have hAS : A.card ≤ S.card := le_trans (Nat.le_mul_of_pos_left _ (by omega)) hRA
  have hRAr : (R' : ℝ) * A.card ≤ S.card := by exact_mod_cast hRA
  have hAr0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  set O := Hg pc q ⊔ G with hO
  set V := Vs Z pc q ∪ (A ∪ B) with hV
  have hVc : (V.card : ℝ) ≤ ((c.Lc + 2 : ℕ) : ℝ) * m := by
    have h1 : V.card ≤ (Vs Z pc q).card + (A.card + B.card) :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h2 := hI.size
    have : V.card ≤ (c.Lc + 2) * m := by rw [hBc] at h1; nlinarith
    exact_mod_cast this
  have hΔ : ∀ v, (nb O V v).card ≤ c.D + Δp := by
    intro v
    have hsub : nb O V v ⊆ nb (Hg pc q) (Vs Z pc q) v ∪ nb G (A ∪ B) v := by
      intro u hu
      simp only [nb, Finset.mem_filter, hO, SimpleGraph.sup_adj] at hu
      rcases hu.2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(hHin _ _ h).2, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨(hGin _ _ h).2, h⟩)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add (hI.maxdeg v) (hnb v)
  have hLSO : LS O (min c.γ (γp * ε) * m) σin := by
    apply LS_sup _ _ (Vs Z pc q) (A ∪ B) hfr.symm hHin hGin hσin0
    · exact hI.ls.mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0) (le_max_left _ _)
    · apply hLSG.mono _ (le_max_right _ _)
      calc min c.γ (γp * ε) * m ≤ γp * ε * m := mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
        _ = γp * (ε * m) := by ring
        _ ≤ γp * S.card := mul_le_mul_of_nonneg_left hSc hγp.le
  have hBV : B ⊆ V := Finset.subset_union_right.trans Finset.subset_union_right |>.trans
    (by intro x hx; exact hx)
  have hBV' : B ⊆ V := fun x hx => Finset.mem_union_right _ (Finset.mem_union_right _ hx)
  have hθ : ε * m ≤ (B.card : ℝ) := by rw [hBc]; exact hSc
  obtain ⟨f, hfinj, hfmaps, Del, hDelB, hDelc, hLSnew⟩ :=
    hML m O V B S hVc hΔ hLSO hBV' hBc.symm hθ
  clear hBV
  set B' := B \ Del with hB'
  set P : Att := ⟨A, B', ind G (A ∪ B'), f⟩ with hP
  have hlt : ∀ i < q, (Function.update pc q P) i = pc i := fun i hi => Function.update_of_ne (by omega) _ _
  have hq : (Function.update pc q P) q = P := Function.update_self _ _ _
  have hHgq : Hg (Function.update pc q P) q = Hg pc q := Hg_congr hlt
  have hVsq : Vs Z (Function.update pc q P) q = Vs Z pc q := Vs_congr hlt
  have hVs1 : Vs Z (Function.update pc q P) (q + 1) = Vs Z pc q ∪ (A ∪ B') := by rw [Vs_succ, hVsq, hq]
  have hB'B : B' ⊆ B := Finset.sdiff_subset
  have hAB'_sub : A ∪ B' ⊆ A ∪ B := Finset.union_subset_union le_rfl hB'B
  have hAdel : Disjoint A Del := Finset.disjoint_of_subset_right hDelB hdAB
  have hfS : ∀ b ∈ B, f b ∈ S := fun b hb => hfmaps hb
  -- real-number facts about the new left side
  have hKA : (K : ℝ) * A.card ≤ c.γ * m := by
    calc (K : ℝ) * A.card = ((K : ℝ) / c.γ) * (c.γ * A.card) := by field_simp
      _ ≤ R' * (c.γ * A.card) := mul_le_mul_of_nonneg_right hR'K (by positivity)
      _ = c.γ * (R' * A.card) := by ring
      _ ≤ c.γ * m := mul_le_mul_of_nonneg_left (le_trans hRAr hSmr) hγ.le
  have h2A : 2 * (A.card : ℝ) ≤ c.lam * m := by
    calc 2 * (A.card : ℝ) = (2 / c.lam) * (c.lam * A.card) := by field_simp
      _ ≤ R' * (c.lam * A.card) := mul_le_mul_of_nonneg_right hR'l (by positivity)
      _ = c.lam * (R' * A.card) := by ring
      _ ≤ c.lam * m := mul_le_mul_of_nonneg_left (le_trans hRAr hSmr) hlam.le
  have hdegP : ∀ b ∈ B', (A.filter ((ind G (A ∪ B')).Adj b)).card = r := by
    intro b hb
    rw [← hdeg b (hB'B hb)]
    congr 1
    apply Finset.filter_congr
    intro a ha
    simp only [ind_adj]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, Finset.mem_union_right _ hb, Finset.mem_union_left _ ha⟩
  have hst := struct_extend hI.st P
    (Finset.disjoint_of_subset_left hAB'_sub hfr)
    (Finset.disjoint_of_subset_right hB'B hdAB)
    (by
      intro x y h
      simp only [hP, ind_adj] at h
      obtain ⟨h, hx, hy⟩ := h
      have hxn : x ∈ A → x ∉ B := fun hx' hx'' => Finset.disjoint_left.mp hdAB hx' hx''
      have hyn : y ∈ A → y ∉ B := fun hy' hy'' => Finset.disjoint_left.mp hdAB hy' hy''
      rcases hGe x y h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inl ⟨h1, ?_⟩
        rcases Finset.mem_union.mp hy with hy | hy
        · exact absurd h2 (hyn hy)
        · exact hy
      · refine Or.inr ⟨?_, h2⟩
        rcases Finset.mem_union.mp hx with hx | hx
        · exact absurd h1 (hxn hx)
        · exact hx)
    (hfinj.mono (by simpa using hB'B))
    (fun b hb => hSZ (hfS b (hB'B hb)))
    (fun b hb => le_of_eq (hdegP b hb))
    (hPPG.subgraph (ind_le _ _)) hA1
    (by
      intro i hi
      have h1 := hI.last i hi
      have : (2 * A.card : ℝ) ≤ (pc i).A.card := by linarith
      exact_mod_cast this)
    (hI.ls.mono hKA (le_trans hσm.le hσmτ))
    (hsep.mono le_rfl (by
      intro x hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      exact hfS b (hB'B hb)) le_rfl)
  refine ⟨P, ⟨hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · -- degEq
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [hlt i h]; exact hI.degEq i h
    · rw [hq]; exact hdegP
  · -- lower
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [hlt i h]; exact hI.lower i h
    · rw [hq]
      intro x hx z hz
      have := hlow x (hAB'_sub hx)
      have := hVs_lt z (hZVs hz)
      omega
  · -- Asmall
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · rw [hlt i h]; exact hI.Asmall i h
    · rw [hq]
      show 4 * A.card ≤ m
      calc 4 * A.card ≤ R' * A.card := Nat.mul_le_mul_right _ hR'4
        _ ≤ S.card := hRA
        _ ≤ m := hSm
  · -- maxdeg
    intro v
    have hin' : ∀ x y, (Hg (Function.update pc q P) q).Adj x y → x ∈ Vs Z (Function.update pc q P) q ∧ y ∈ Vs Z (Function.update pc q P) q := by
      rw [hHgq, hVsq]; exact hHin
    have hinj' : Set.InjOn ((Function.update pc q P) q).f ((Function.update pc q P) q).B := by
      rw [hq]; exact hfinj.mono (by simpa using hB'B)
    have h1 := nb_succ_le Z (Function.update pc q P) q (Vs Z (Function.update pc q P) (q + 1)) hin' hinj' v
    rw [hHgq, hVsq, hq] at h1
    have h2 : (nb P.G (Vs Z (Function.update pc q P) (q + 1)) v).card ≤ Δp := by
      refine le_trans (Finset.card_le_card ?_) (hnb v)
      intro u hu
      simp only [nb, Finset.mem_filter, hP, ind_adj] at hu ⊢
      exact ⟨hAB'_sub hu.2.2.2, hu.2.1⟩
    have h3 := hI.maxdeg v
    show _ ≤ c.D + Δp + 2
    omega
  · -- ls
    have hle : Hg (Function.update pc q P) (q + 1) ≤ ind (O ⊔ Mt B f) (V \ Del) := by
      intro x y h
      have hnotDel : ∀ z ∈ Vs Z pc q, z ∉ Del := fun z hz hzD =>
        Finset.disjoint_left.mp hfr (Finset.mem_union_right _ (hDelB hzD)) hz
      have hAB'V : ∀ z ∈ A ∪ B', z ∈ V \ Del := by
        intro z hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (hAB'_sub hz), ?_⟩
        rcases Finset.mem_union.mp hz with hz | hz
        · exact Finset.disjoint_left.mp hAdel hz
        · exact (Finset.mem_sdiff.mp hz).2
      have hVsV : ∀ z ∈ Vs Z pc q, z ∈ V \ Del := fun z hz =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hz, hnotDel z hz⟩
      rcases Hg_succ_adj.mp h with h | h | ⟨hne, h | h⟩
      · rw [hHgq] at h
        exact ⟨Or.inl (Or.inl h), hVsV _ (hHin _ _ h).1, hVsV _ (hHin _ _ h).2⟩
      · rw [hq] at h
        simp only [hP, ind_adj] at h
        exact ⟨Or.inl (Or.inr h.1), hAB'V _ h.2.1, hAB'V _ h.2.2⟩
      · rw [hq] at h
        simp only [hP] at h
        obtain ⟨hx, rfl⟩ := h
        refine ⟨Or.inr (Mt_adj.mpr ⟨hne, Or.inl ⟨hB'B hx, rfl⟩⟩),
          hAB'V _ (Finset.mem_union_right _ hx), hVsV _ (hZVs (hSZ (hfS x (hB'B hx))))⟩
      · rw [hq] at h
        simp only [hP] at h
        obtain ⟨hy, rfl⟩ := h
        refine ⟨Or.inr (Mt_adj.mpr ⟨hne, Or.inr ⟨hB'B hy, rfl⟩⟩),
          hVsV _ (hZVs (hSZ (hfS y (hB'B hy)))), hAB'V _ (Finset.mem_union_right _ hy)⟩
    exact (hLSnew.subgraph hle).mono
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0) le_rfl
  · -- last
    intro i hi
    have : i = q := by omega
    subst this
    rw [hq]
    show min c.lam (ε / (Δp + 1)) * m ≤ (A.card : ℝ)
    have hMΔr : (S.card : ℝ) ≤ Δp * A.card := by exact_mod_cast hMΔ
    calc min c.lam (ε / (Δp + 1)) * m ≤ ε / (Δp + 1) * m :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
      _ ≤ A.card := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  · -- size
    rw [hVs1]
    show (Vs Z pc q ∪ (A ∪ B')).card ≤ (c.Lc + 2) * m
    have h1 : (Vs Z pc q ∪ (A ∪ B')).card ≤ (Vs Z pc q).card + (A.card + B'.card) :=
      le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h2 : B'.card ≤ B.card := Finset.card_le_card hB'B
    have h3 := hI.size
    rw [hBc] at h2
    have h4 : (c.Lc + 2) * m = c.Lc * m + m + m := by ring
    omega
  · -- images
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    exact hfS b (hB'B hb)
  · -- coverage
    show (S.card : ℝ) ≤ B'.card + ε * m
    have h1 : B'.card = B.card - Del.card := Finset.card_sdiff_of_subset hDelB
    have h2 : Del.card ≤ B.card := Finset.card_le_card hDelB
    have h3 : (B'.card : ℝ) = B.card - Del.card := by rw [h1]; push_cast [Nat.cast_sub h2]; ring
    have h4 : (Del.card : ℝ) ≤ del := by exact_mod_cast hDelc
    rw [h3, hBc]
    linarith

end

end LinearChordFraction
