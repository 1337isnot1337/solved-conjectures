import Conjectures.CommonDecompositions.Sparse

/-!
# The three constructions used for sparse pairs

High edges paired in the order of their owners, batches of stars combined into rounds, and the
two arithmetic facts behind them.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-- Edges listed with two keys, each key class a star on either side: pair them in the order
of the keys. The number of parts is at most the total number of keys. -/
lemma matched_keys {U T : Finset (Sym2 V)} (k l : Sym2 V → ℕ) (KA KB : Finset ℕ)
    (hU : Loopless U) (hT : Loopless T) (h : U.card = T.card) (hk : ∀ e ∈ U, k e ∈ KA)
    (hl : ∀ e ∈ T, l e ∈ KB) (hUs : ∀ i, ∃ v : V, ∀ e ∈ U, k e = i → v ∈ e)
    (hTs : ∀ i, ∃ v : V, ∀ e ∈ T, l e = i → v ∈ e) : Matched U T (KA.card + KB.card) := by
  classical
  obtain ⟨f, hf, hfi, hfm⟩ := exists_monotone_bij U T k l h
  have hfT : ∀ e ∈ U, f e ∈ T := fun e he => hfi ▸ mem_image_of_mem _ he
  set pk : Sym2 V → ℕ × ℕ := fun e => (k e, l (f e)) with hpk
  have hcard : (U.image pk).card ≤ KA.card + KB.card := by
    set pos : Finset ℕ → ℕ → ℕ := fun H i => (H.filter (· < i)).card with hpos
    have hposmono : ∀ H, Monotone (pos H) := fun H i j hij =>
      card_le_card (monotone_filter_right _ fun x _ hx => lt_of_lt_of_le hx hij)
    have hposlt : ∀ H i j, i ∈ H → i < j → pos H i < pos H j := by
      intro H i j hi hij
      refine card_lt_card ⟨monotone_filter_right _ fun x _ hx => hx.trans hij, fun h => ?_⟩
      have := h (mem_filter.2 ⟨hi, hij⟩)
      exact lt_irrefl i (mem_filter.1 this).2
    have hposb : ∀ H i, i ∈ H → pos H i < H.card := by
      intro H i hi
      refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
      exact lt_irrefl i (mem_filter.1 (h hi)).2
    set code : ℕ × ℕ → ℕ := fun p => pos KA p.1 + pos KB p.2 with hcode
    have hinj : Set.InjOn code (U.image pk) := by
      have hlt : ∀ x ∈ U, ∀ y ∈ U, k x < k y → code (pk x) < code (pk y) := by
        intro x hx y hy h
        exact Nat.add_lt_add_of_lt_of_le (hposlt KA _ _ (hk x hx) h)
          (hposmono KB (hfm x hx y hy h))
      intro p hp p' hp' h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hp'
      rcases lt_trichotomy (k x) (k y) with h1 | h1 | h1
      · exact absurd h (hlt x hx y hy h1).ne
      · rcases lt_trichotomy (l (f x)) (l (f y)) with h2 | h2 | h2
        · have := hposlt KB _ _ (hl _ (hfT x hx)) h2
          simp only [hcode, hpk, h1] at h
          omega
        · simp only [hpk, h1, h2]
        · have := hposlt KB _ _ (hl _ (hfT y hy)) h2
          simp only [hcode, hpk, h1] at h
          omega
      · exact absurd h (hlt y hy x hx h1).ne'
    rw [← card_image_of_injOn hinj]
    refine (card_le_card (t := range (KA.card + KB.card)) fun z hz => ?_).trans
      (card_range _).le
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    exact mem_range.2 (Nat.add_lt_add (hposb KA _ (hk x hx)) (hposb KB _ (hl _ (hfT x hx))))
  refine Matched.of_fibers f hf hfi pk (U.image pk) (fun e he => mem_image_of_mem _ he)
    (fun p _ => ?_) hcard
  set F := U.filter (pk · = p) with hF
  have hFU : F ⊆ U := filter_subset _ _
  obtain ⟨v, hv⟩ := hUs p.1
  obtain ⟨w, hw⟩ := hTs p.2
  refine star_iso (v := v) (w := w) (fun e he => ?_) (hU.mono hFU) (fun e he => ?_)
    (hT.mono ((image_subset_image hFU).trans hfi.le))
    (card_image_of_injOn (hf.mono (coe_subset.2 hFU))).symm
  · rw [hF, mem_filter] at he
    exact hv e he.1 (congrArg Prod.fst he.2)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 he
    rw [hF, mem_filter] at hy
    exact hw _ (hfT y hy.1) (congrArg Prod.snd hy.2)

/-- Batches of stars combined into rounds. `iv e` is the rank of the reserved edge `f e` at its
owner, and `g e` names the small star of `B` containing `e`. -/
lemma matched_batches {W R loB : Finset (Sym2 V)} {f : Sym2 V → Sym2 V} (hf : Set.InjOn f W)
    (hfi : W.image f = R) (hWlo : W ⊆ loB) (hloB : Loopless loB) (hRl : Loopless R)
    (iv : Sym2 V → ℕ) (g : Sym2 V → V × ℕ) {L K N : ℕ}
    (hgL : ∀ k, (W.filter (g · = k)).card ≤ L) (hgstar : ∀ e ∈ W, (g e).1 ∈ e)
    (hdeg : ∀ v, deg loB v ≤ K) (HA : Finset V) (rk : V → ℕ) (hrk : Function.Injective rk)
    (hown : ∀ e ∈ W, ∃ v ∈ f e, v ∈ HA ∧ rk v = iv e ∧ ∀ w ∈ f e, w ∈ HA → iv e ≤ rk w)
    (hN : ∀ i, ((W.filter (iv · = i)).image g).card ≤ N) :
    Matched R W (N + 1 + (L + 1) * (HA.card + K)) := by
  classical
  have hRsubl : ∀ e ∈ W, f e ∈ R := fun e he => hfi ▸ mem_image_of_mem _ he
  set bk : Sym2 V → ℕ × (V × ℕ) := fun e => (iv e, g e) with hbk
  set BB : ℕ × (V × ℕ) → Finset (Sym2 V) := fun k => W.filter (bk · = k) with hBB
  set AA : ℕ × (V × ℕ) → Finset (Sym2 V) := fun k => (BB k).image f with hAA
  have hBBW : ∀ k, BB k ⊆ W := fun k => filter_subset _ _
  have hAAR : ∀ k, AA k ⊆ R := fun k => (image_subset_image (hBBW k)).trans hfi.le
  have hBBc : ∀ k, (BB k).card ≤ L := fun k => by
    refine (card_le_card fun e he => ?_).trans (hgL k.2)
    rw [hBB, mem_filter] at he
    exact mem_filter.2 ⟨he.1, congrArg Prod.snd he.2⟩
  have hAAc : ∀ k, (AA k).card = (BB k).card := fun k =>
    card_image_of_injOn (hf.mono (coe_subset.2 (hBBW k)))
  have hBstar : ∀ k, ∀ e ∈ BB k, k.2.1 ∈ e := by
    intro k e he
    rw [hBB, mem_filter] at he
    have h1 : (g e).1 = k.2.1 := congrArg (fun p => p.2.1) he.2
    exact h1 ▸ hgstar e he.1
  have hAown : ∀ k, ∀ e ∈ AA k, ∃ v, v ∈ e ∧ v ∈ HA ∧ rk v = k.1 ∧
      ∀ w ∈ e, w ∈ HA → k.1 ≤ rk w := by
    intro k e he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    rw [hBB, mem_filter] at hx
    have h1 : iv x = k.1 := congrArg Prod.fst hx.2
    exact h1 ▸ hown x hx.1
  have hAAdisj : ∀ k k' e, e ∈ AA k → e ∈ AA k' → k = k' := by
    intro k k' e he he'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    obtain ⟨y, hy, hxy⟩ := mem_image.1 he'
    rw [hBB, mem_filter] at hx hy
    obtain rfl := hf hy.1 hx.1 hxy
    exact hx.2.symm.trans hy.2
  -- every batch of `A` is a star at the vertex of rank `k.1`
  have hcenter : ∀ k ∈ W.image bk, ∃ v, rk v = k.1 ∧ ∀ e ∈ AA k, v ∈ e := by
    intro k hk
    obtain ⟨w0, hw0, hw0k⟩ := mem_image.1 hk
    have h1 : iv w0 = k.1 := congrArg Prod.fst hw0k
    obtain ⟨v, -, -, hv, -⟩ := hown w0 hw0
    refine ⟨v, h1 ▸ hv, fun e he => ?_⟩
    obtain ⟨u, hue, -, hu, -⟩ := hAown k e he
    have : u = v := hrk (by rw [hu, hv, h1])
    exact this ▸ hue
  set K0 := W.image bk with hK0
  set cf : ℕ × (V × ℕ) → ℕ × (V × ℕ) → Prop := fun k k' =>
    ¬ VDisj (BB k) (BB k') ∨ ¬ VDisj (AA k) (AA k') with hcf
  set Kc := N + 1 + (L + 1) * (HA.card + K) with hKc
  have hcount : ∀ k ∈ K0, (K0.filter fun k' => k' ≠ k ∧ cf k k' ∧ k'.1 ≤ k.1).card < Kc := by
    intro k hk
    obtain ⟨i, hi⟩ : ∃ i, i = k.1 := ⟨_, rfl⟩
    rw [← hi]
    have hsame : (K0.filter fun k' => k'.1 = i).card ≤ N := by
      have hsub : (K0.filter fun k' => k'.1 = i) ⊆
          ((W.filter (iv · = i)).image g).image fun s => (i, s) := by
        intro k' hk'
        rw [mem_filter] at hk'
        obtain ⟨e, he, rfl⟩ := mem_image.1 hk'.1
        refine mem_image.2 ⟨g e, mem_image_of_mem _ (mem_filter.2 ⟨he, hk'.2⟩), ?_⟩
        rw [← hk'.2]
      exact (card_le_card hsub).trans (card_image_le.trans (hN i))
    have hBv : (verts (BB k)).card ≤ L + 1 :=
      (card_verts_star (hBstar k) (hloB.mono ((hBBW k).trans hWlo))).trans
        (Nat.add_le_add_right (hBBc k) 1)
    have hAv : (verts (AA k)).card ≤ L + 1 := by
      obtain ⟨v, -, hv⟩ := hcenter k hk
      exact (card_verts_star hv (hRl.mono (hAAR k))).trans
        (Nat.add_le_add_right (hAAc k ▸ hBBc k) 1)
    set TB := (verts (BB k)).biUnion fun v => (loB.filter (v ∈ ·)).image bk with hTB
    set TA := (verts (AA k)).biUnion fun v =>
      K0.filter fun k' => k'.1 < i ∧ v ∈ verts (AA k') with hTA
    have hTBc : TB.card ≤ (L + 1) * K := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ K fun v _ => ?_).trans ?_)
      · exact card_image_le.trans (hdeg v)
      · exact Nat.mul_le_mul_right _ hBv
    have hTAc : TA.card ≤ (L + 1) * HA.card := by
      refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ HA.card fun v hv => ?_).trans
        (Nat.mul_le_mul_right _ hAv))
      -- the center of such a batch determines it
      have hinj : Set.InjOn Prod.fst (K0.filter fun k' => k'.1 < i ∧ v ∈ verts (AA k') :
          Set (ℕ × (V × ℕ))) := by
        have hedge : ∀ k' : ℕ × (V × ℕ), k'.1 < i → v ∈ verts (AA k') →
            ∃ h, rk h = k'.1 ∧ s(h, v) ∈ AA k' := by
          intro k' hlt hvk
          obtain ⟨e, he, hve⟩ := mem_verts.1 hvk
          obtain ⟨h, hhe, hhA, hh, -⟩ := hAown k' e he
          refine ⟨h, hh, ?_⟩
          have hne : h ≠ v := by
            intro heq
            obtain ⟨e0, he0, hve0⟩ := mem_verts.1 hv
            obtain ⟨-, -, -, -, hmin⟩ := hAown k e0 he0
            have := hmin h (heq ▸ hve0) hhA
            omega
          rwa [← (Sym2.mem_and_mem_iff hne).1 ⟨hhe, hve⟩]
        intro x hx y hy hxy
        rw [mem_coe, mem_filter] at hx hy
        obtain ⟨h1, hh1, he1⟩ := hedge x hx.2.1 hx.2.2
        obtain ⟨h2, hh2, he2⟩ := hedge y hy.2.1 hy.2.2
        have : h1 = h2 := hrk (by rw [hh1, hh2, hxy])
        exact hAAdisj x y _ he1 (this ▸ he2)
      rw [← card_image_of_injOn hinj]
      have : (K0.filter fun k' => k'.1 < i ∧ v ∈ verts (AA k')).image Prod.fst ⊆
          HA.image rk := by
        intro z hz
        obtain ⟨k', hk', rfl⟩ := mem_image.1 hz
        obtain ⟨e, he, -⟩ := mem_verts.1 (mem_filter.1 hk').2.2
        obtain ⟨h, -, hH, hh, -⟩ := hAown k' e he
        exact mem_image.2 ⟨h, hH, hh⟩
      exact (card_le_card this).trans card_image_le
    have hsub : (K0.filter fun k' => k' ≠ k ∧ cf k k' ∧ k'.1 ≤ k.1) ⊆
        (K0.filter fun k' => k'.1 = i) ∪ (TB ∪ TA) := by
      intro k' hk'
      obtain ⟨hk', -, hconf, hle'⟩ := mem_filter.1 hk'
      rw [← hi] at hle'
      rcases eq_or_lt_of_le hle' with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨hk', h⟩)
      refine mem_union_right _ ?_
      rcases hconf with h1 | h1
      · refine mem_union_left _ ?_
        obtain ⟨v, hv, hv'⟩ : ∃ v ∈ verts (BB k), v ∈ verts (BB k') := by
          by_contra hcon
          push Not at hcon
          exact h1 (vdisj_of_verts hcon)
        obtain ⟨e, he, hve⟩ := mem_verts.1 hv'
        rw [hBB, mem_filter] at he
        exact mem_biUnion.2 ⟨v, hv,
          mem_image.2 ⟨e, mem_filter.2 ⟨hWlo he.1, hve⟩, he.2⟩⟩
      · refine mem_union_right _ ?_
        obtain ⟨v, hv, hv'⟩ : ∃ v ∈ verts (AA k), v ∈ verts (AA k') := by
          by_contra hcon
          push Not at hcon
          exact h1 (vdisj_of_verts hcon)
        exact mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨hk', h, hv'⟩⟩
    rw [← hi] at hsub
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le TB TA
    have h3 : (L + 1) * (HA.card + K) = (L + 1) * HA.card + (L + 1) * K := mul_add _ _ _
    omega
  obtain ⟨col, hcol⟩ := exists_coloring K0 cf
    (fun x y h => h.imp (fun h1 h2 => h1 h2.symm) (fun h1 h2 => h1 h2.symm))
    (fun k => k.1) Kc (by omega) hcount
  refine Matched.symm ?_
  refine Matched.of_fibers (κ := Fin Kc) f hf hfi
    (fun e => if h : bk e ∈ K0 then col (bk e) else ⟨0, by omega⟩) univ
    (fun _ _ => mem_univ _) (fun j _ => ?_) (by simp)
  set T := K0.filter (col · = j) with hT
  have e1 : (W.filter fun e =>
      (if h : bk e ∈ K0 then col (bk e) else ⟨0, by omega⟩) = j) = T.biUnion BB := by
    ext e
    simp only [mem_filter, mem_biUnion, hT, hBB]
    constructor
    · rintro ⟨he, h⟩
      have hm' : bk e ∈ K0 := mem_image_of_mem _ he
      rw [dite_eq_left hm'] at h
      exact ⟨bk e, ⟨hm', h⟩, he, rfl⟩
    · rintro ⟨k, ⟨hk, hcj⟩, he, hek⟩
      have hm' : bk e ∈ K0 := mem_image_of_mem _ he
      refine ⟨he, ?_⟩
      rw [dite_eq_left hm']
      subst hek
      exact hcj
  rw [e1, biUnion_image]
  have hdis : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → VDisj (BB x) (BB y) ∧ VDisj (AA x) (AA y) := by
    intro x hx y hy hxy
    rw [hT, mem_filter] at hx hy
    have : ¬ cf x y := fun h => hcol x hx.1 y hy.1 hxy h (hx.2.trans hy.2.symm)
    simpa only [hcf, not_or, not_not] using this
  refine iso_biUnion T BB AA (fun x hx => ?_) (fun x hx y hy h => (hdis x hx y hy h).1)
    (fun x hx y hy h => (hdis x hx y hy h).2)
  rw [hT, mem_filter] at hx
  obtain ⟨v, -, hv⟩ := hcenter x hx.1
  exact star_iso (v := x.2.1) (w := v) (hBstar x) (hloB.mono ((hBBW x).trans hWlo))
    hv (hRl.mono (hAAR x)) (hAAc x).symm

/-- Consecutive groups of a balanced order that meet an interval of length at most `D`. -/
lemma group_span {l M L D j0 j1 s0 s1 : ℕ} (hM : 0 < M) (hlM : l ≤ M)
    (h1 : |(l : ℤ) * s1 - j1 * M| ≤ l * L)
    (h0 : |(l : ℤ) * s0 - ((j0 + 1 : ℕ) : ℤ) * M| ≤ l * L) (hs : s1 + 1 ≤ s0 + D) :
    j1 + 1 - j0 ≤ l * D / M + 2 * L + 2 := by
  have b1 := (abs_le.1 h1).1
  have b2 := (abs_le.1 h0).2
  have hst : (l : ℤ) * s1 ≤ l * (s0 + D) := by
    exact_mod_cast Nat.mul_le_mul_left l (show s1 ≤ s0 + D by omega)
  have hlL : (l : ℤ) * L ≤ M * L := by exact_mod_cast Nat.mul_le_mul_right L hlM
  rcases le_or_gt j1 (j0 + 2 * L) with h' | h'
  · exact (show j1 + 1 - j0 ≤ 2 * L + 2 by omega).trans
      (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have h : j0 + 1 + 2 * L ≤ j1 := by omega
  have key : (j1 - (j0 + 1 + 2 * L)) * M ≤ l * D := by
    zify [h]
    push_cast at b2
    linarith
  have := (Nat.le_div_iff_mul_le hM).2 key
  omega

/-- The quota at one vertex is at most the share `M / m` of its `s ≤ n` edges, rounded up. -/
lemma quota_bound {a b c m n s d : ℕ} (ha : 0 < a) (hbm : b ≤ m) (ham : a ≤ m)
    (hc : c = a - b) (hsn : s ≤ n) (h1 : d * a ≤ s * c + a) : d * m ≤ n * (m - b) + m := by
  have h4 : c * m ≤ (m - b) * a := by
    rcases le_or_gt b a with hab | hab
    · rw [hc]
      zify [hab, hbm]
      nlinarith
    · rw [hc, Nat.sub_eq_zero_of_le hab.le, zero_mul]
      exact Nat.zero_le _
  have h5 : (d - 1) * m ≤ s * (m - b) := by
    refine Nat.le_of_mul_le_mul_right ?_ ha
    have h6 : (d - 1) * a ≤ s * c := by
      rw [Nat.sub_mul, one_mul]
      omega
    calc (d - 1) * m * a = (d - 1) * a * m := by ring
      _ ≤ s * c * m := Nat.mul_le_mul_right _ h6
      _ = s * (c * m) := by ring
      _ ≤ s * ((m - b) * a) := Nat.mul_le_mul_left _ h4
      _ = s * (m - b) * a := by ring
  have h7 := h5.trans (Nat.mul_le_mul_right _ hsn)
  rw [Nat.sub_mul, one_mul] at h7
  omega

end CommonDecompositions
