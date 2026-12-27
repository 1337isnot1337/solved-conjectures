import Conjectures.KVWXColorability.Trees

/-!
# Splitting off a tree component

The configurations with a tree on a component `C` are the unions of a local configuration on `C`
(a choice, for each maximal block, of equality or of a root) and a configuration on the rest.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace KVWXColorability

variable {n q T : ℕ}

/-! ### Colourings -/

/-- Functions of the colours on `C` and outside `C` are independent. -/
lemma expect_mul_of_disjoint {β : Type*} [Fintype β] [Nonempty β] (C : Finset (Fin n))
    (f g : (Fin n → β) → ℝ) (hf : ∀ L L', (∀ v ∈ C, L v = L' v) → f L = f L')
    (hg : ∀ L L', (∀ v ∉ C, L v = L' v) → g L = g L') :
    𝔼 L, f L * g L = (𝔼 L, f L) * 𝔼 L, g L := by
  classical
  set E := Equiv.piEquivPiSubtypeProd (fun v => v ∈ C) (fun _ : Fin n => β) with hE
  obtain ⟨b⟩ := ‹Nonempty β›
  set f' : ({v // v ∈ C} → β) → ℝ := fun x => f (E.symm (x, fun _ => b)) with hf'
  set g' : ({v // v ∉ C} → β) → ℝ := fun y => g (E.symm (fun _ => b, y)) with hg'
  have h1 : ∀ x y, f (E.symm (x, y)) = f' x := fun x y => by
    refine hf _ _ fun v hv => ?_
    simp [hE, hv]
  have h2 : ∀ x y, g (E.symm (x, y)) = g' y := fun x y => by
    refine hg _ _ fun v hv => ?_
    simp [hE, hv]
  have key : ∀ F : (Fin n → β) → ℝ, 𝔼 L, F L = 𝔼 x, 𝔼 y, F (E.symm (x, y)) := by
    intro F
    rw [← expect_product' univ univ (fun x y => F (E.symm (x, y))), univ_product_univ]
    exact (Fintype.expect_equiv E.symm (fun p => F (E.symm (p.1, p.2))) F (fun p => rfl)).symm
  have hb : Nonempty β := ⟨b⟩
  rw [key, key f, key g]
  simp only [h1, h2, Fintype.expect_const]
  rw [expect_mul]
  exact expect_congr rfl fun x _ => by rw [mul_expect]

lemma mono_congr {L L' : Fin n → Fin q} {e : Sym2 (Fin n)} (h : ∀ v ∈ e, L v = L' v) :
    Mono L e ↔ Mono L' e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mono_mk, mono_mk, h a (Sym2.mem_mk_left _ _), h b (Sym2.mem_mk_right _ _)]

/-- The number of colourings constant on each piece of a forest. -/
lemma prob_const_on_forest {ι : Type*} [DecidableEq ι] {P : ι → Finset (Fin n)} {s : Finset ι}
    (h : HForest P s) (hne : ∀ i ∈ s, (P i).Nonempty) (hq : 0 < q) :
    𝔼 L : Fin n → Fin q,
      (if ∀ i ∈ s, ∀ x ∈ P i, ∀ y ∈ P i, L x = L y then (1 : ℝ) else 0)
      = 1 / (q : ℝ) ^ (∑ i ∈ s, ((P i).card - 1)) := by
  classical
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 hq
  obtain ⟨b⟩ := this
  obtain ⟨D, _, hD, huniq, hex⟩ := h.exists_determined (α := Fin q) hne
  set good := univ.filter (fun L : Fin n → Fin q => ∀ i ∈ s, ∀ x ∈ P i, ∀ y ∈ P i, L x = L y)
    with hgood
  set ext : ({v // v ∉ D} → Fin q) → (Fin n → Fin q) := fun g v =>
    if h : v ∈ D then b else g ⟨v, h⟩ with hext
  have hcard : good.card = Fintype.card ({v // v ∉ D} → Fin q) := by
    have hch : ∀ g : {v // v ∉ D} → Fin q, ∃ f, f ∈ good ∧ ∀ v ∉ D, f v = ext g v := by
      intro g
      obtain ⟨f, h1, h2⟩ := hex (ext g)
      exact ⟨f, mem_filter.2 ⟨mem_univ _, h1⟩, h2⟩
    choose φ hφ1 hφ2 using hch
    refine le_antisymm ?_ ?_
    · refine card_le_card_of_injOn (fun L (v : {v // v ∉ D}) => L v) (fun _ _ => mem_univ _)
        (fun L hL L' hL' heq => ?_)
      exact huniq L L' (mem_filter.1 hL).2 (mem_filter.1 hL').2 fun v hv =>
        congr_fun heq ⟨v, hv⟩
    · refine card_le_card_of_injOn φ (fun g _ => hφ1 g) (fun g _ g' _ heq => ?_)
      funext ⟨v, hv⟩
      have h1 := hφ2 g v hv
      have h2 := hφ2 g' v hv
      rw [heq, h2] at h1
      simpa [hext, hv] using h1.symm
  have hsub : Fintype.card {v // v ∉ D} = n - D.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  have hDn : D.card ≤ n := (card_le_univ D).trans_eq (Fintype.card_fin n)
  rw [Fintype.expect_eq_sum_div_card, sum_boole, ← hgood, hcard, Fintype.card_fun,
    Fintype.card_fun, hsub, Fintype.card_fin, Fintype.card_fin, ← hD]
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  push_cast
  rw [div_eq_div_iff (pow_pos hqr _).ne' (pow_pos hqr _).ne', one_mul, ← pow_add,
    Nat.sub_add_cancel hDn]

/-- Constancy on the maximal blocks of `S` follows from monochromatic edges. -/
lemma const_of_mono {L : Fin n → Fin q} {M : Finset (Sym2 (Fin n))} (hM : IsBlock M)
    (h : ∀ e ∈ M, Mono L e) : ∀ x ∈ verts M, ∀ y ∈ verts M, L x = L y := by
  intro x hx y hy
  obtain ⟨p⟩ := hM.conn x hx y hy
  clear hx hy
  induction p with
  | nil => rfl
  | @cons a c b hadj p ih =>
    rw [fromEdgeSet_adj] at hadj
    exact ((mono_mk L a c).1 (h _ (mem_coe.1 hadj.1))).trans ih

lemma prS_le (hq : 0 < q) {F S : Finset (Sym2 (Fin n))} (hS : S ⊆ F) :
    prS q F S ≤ 1 / (q : ℝ) ^ (∑ M ∈ maxBlocks S, ((verts M).card - 1)) := by
  have hne : ∀ M ∈ maxBlocks S, (verts M).Nonempty := fun M hM =>
    card_pos.1 (Nat.zero_lt_two.trans_le (mem_maxBlocks.1 hM).2.1.two_le)
  rw [← prob_const_on_forest (maxBlocks_forest S) hne hq]
  refine expect_le_expect fun L _ => ?_
  split
  · next h =>
    rw [ite_eq_left]
    intro M hM
    obtain ⟨hMS, hMb, _⟩ := mem_maxBlocks.1 hM
    exact const_of_mono hMb fun e he => (h e (hS (hMS he))).2 (hMS he)
  · split <;> positivity

/-- Disjoint parts of the test graph are coloured independently. -/
lemma prS_union (hq : 0 < q) (C : Finset (Fin n)) {F₁ F₂ S₁ S₂ : Finset (Sym2 (Fin n))}
    (h₁ : ∀ e ∈ F₁, ∀ v ∈ e, v ∈ C) (h₂ : ∀ e ∈ F₂, ∀ v ∈ e, v ∉ C) (hS₁ : S₁ ⊆ F₁)
    (hS₂ : S₂ ⊆ F₂) (hF : ∀ e ∈ F₁, e ∉ F₂) :
    prS q (F₁ ∪ F₂) (S₁ ∪ S₂) = prS q F₁ S₁ * prS q F₂ S₂ := by
  classical
  have : Nonempty (Fin q) := Fin.pos_iff_nonempty.1 hq
  have hsplit : ∀ L : Fin n → Fin q,
      (if (∀ e ∈ F₁ ∪ F₂, Mono L e ↔ e ∈ S₁ ∪ S₂) then (1 : ℝ) else 0)
        = (if (∀ e ∈ F₁, Mono L e ↔ e ∈ S₁) then 1 else 0) *
          (if (∀ e ∈ F₂, Mono L e ↔ e ∈ S₂) then 1 else 0) := by
    intro L
    have : (∀ e ∈ F₁ ∪ F₂, Mono L e ↔ e ∈ S₁ ∪ S₂) ↔
        (∀ e ∈ F₁, Mono L e ↔ e ∈ S₁) ∧ (∀ e ∈ F₂, Mono L e ↔ e ∈ S₂) := by
      have e1 : ∀ e ∈ F₁, (e ∈ S₁ ∪ S₂ ↔ e ∈ S₁) := fun e he => by
        rw [mem_union, or_iff_left fun h => hF e he (hS₂ h)]
      have e2 : ∀ e ∈ F₂, (e ∈ S₁ ∪ S₂ ↔ e ∈ S₂) := fun e he => by
        rw [mem_union, or_iff_right fun h => hF e (hS₁ h) he]
      constructor
      · intro h
        exact ⟨fun e he => (h e (mem_union_left _ he)).trans (e1 e he),
          fun e he => (h e (mem_union_right _ he)).trans (e2 e he)⟩
      · rintro ⟨ha, hb⟩ e he
        rcases mem_union.1 he with he | he
        exacts [(ha e he).trans (e1 e he).symm, (hb e he).trans (e2 e he).symm]
    rw [ite_zero_mul_ite_zero, mul_one]
    simp only [this]
  unfold prS
  simp only [hsplit]
  refine expect_mul_of_disjoint C _ _ (fun L L' h => ?_) (fun L L' h => ?_)
  · have : (∀ e ∈ F₁, Mono L e ↔ e ∈ S₁) ↔ (∀ e ∈ F₁, Mono L' e ↔ e ∈ S₁) :=
      forall₂_congr fun e he => by rw [mono_congr fun v hv => h v (h₁ e he v hv)]
    simp only [this]
  · have : (∀ e ∈ F₂, Mono L e ↔ e ∈ S₂) ↔ (∀ e ∈ F₂, Mono L' e ↔ e ∈ S₂) :=
      forall₂_congr fun e he => by rw [mono_congr fun v hv => h v (h₂ e he v hv)]
    simp only [this]

/-! ### Local configurations -/

/-- A choice of equality (`none`) or a root for every maximal block of `G`. -/
noncomputable def assigns (G : Finset (Sym2 (Fin n))) :
    Finset (Finset (Sym2 (Fin n)) → Option (Fin n)) := by
  classical exact Fintype.piFinset (fun M =>
    if M ∈ maxBlocks G then insertNone (verts M) else {none})

lemma mem_assigns {G : Finset (Sym2 (Fin n))} {a : Finset (Sym2 (Fin n)) → Option (Fin n)} :
    a ∈ assigns G ↔ (∀ M ∈ maxBlocks G, a M ∈ insertNone (verts M)) ∧
      ∀ M ∉ maxBlocks G, a M = none := by
  classical
  simp only [assigns, Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨fun M hM => ?_, fun M hM => ?_⟩
    · have := h M; rwa [ite_eq_left hM] at this
    · have := h M; rwa [ite_eq_right hM, mem_singleton] at this
  · intro h M
    split
    · next hM => exact h.1 M hM
    · next hM => exact mem_singleton.2 (h.2 M hM)

noncomputable def locE (G : Finset (Sym2 (Fin n)))
    (a : Finset (Sym2 (Fin n)) → Option (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  (maxBlocks G).filter (fun M => a M = none)

noncomputable def loc (G : Finset (Sym2 (Fin n)))
    (a : Finset (Sym2 (Fin n)) → Option (Fin n)) : Config n :=
  ((locE G a).biUnion id, fun i => (maxBlocks G).filter (fun M => a M = some i))

section Local

variable {G : Finset (Sym2 (Fin n))} {a : Finset (Sym2 (Fin n)) → Option (Fin n)}

lemma maxBlocks_unique {e : Sym2 (Fin n)} (he : ¬ e.IsDiag) {M N : Finset (Sym2 (Fin n))}
    (hM : M ∈ maxBlocks G) (hN : N ∈ maxBlocks G) (heM : e ∈ M) (heN : e ∈ N) : M = N := by
  refine maxBlocks_eq_of_two_le hM hN ?_
  have h1 : verts {e} ⊆ verts M ∩ verts N :=
    subset_inter (verts_mono (singleton_subset_iff.2 heM)) (verts_mono (singleton_subset_iff.2 heN))
  exact (two_le_card_verts (singleton_nonempty e) (fun x hx => by
    rw [mem_singleton] at hx; rw [hx]; exact he)).trans (card_le_card h1)

lemma loc_S_sub : (loc G a).1 ⊆ G :=
  biUnion_subset.2 fun _ hM => (mem_maxBlocks.1 (mem_filter.1 hM).1).1

lemma uni_loc_sub (i : Fin n) : uni ((loc G a).2 i) ⊆ G :=
  biUnion_subset.2 fun _ hM => (mem_maxBlocks.1 (mem_filter.1 hM).1).1

lemma maxBlocks_locS : maxBlocks (loc G a).1 = locE G a := by
  have hsub : ∀ M ∈ locE G a, M ⊆ (loc G a).1 := fun M hM => subset_biUnion_of_mem id hM
  refine Finset.ext fun N => ⟨fun hN => ?_, fun hN => ?_⟩
  · obtain ⟨hNS, hNb, hNm⟩ := mem_maxBlocks.1 hN
    obtain ⟨M0, hM0, hNM0⟩ := exists_maxBlock (hNS.trans loc_S_sub) hNb
    obtain ⟨e, he⟩ := hNb.nonempty
    obtain ⟨M, hM, heM⟩ := mem_biUnion.1 (hNS he)
    have h1 : M0 = M := maxBlocks_unique (hNb.not_diag e he) hM0 (mem_filter.1 hM).1 (hNM0 he) heM
    subst h1
    have := hNm M0 (hsub M0 hM) (mem_maxBlocks.1 hM0).2.1 hNM0
    exact this ▸ hM
  · obtain ⟨hNG, hNa⟩ := mem_filter.1 hN
    obtain ⟨_, hNb, hNm⟩ := mem_maxBlocks.1 hNG
    exact mem_maxBlocks.2 ⟨hsub N hN, hNb, fun N' hN' hb h => hNm N' (hN'.trans loc_S_sub) hb h⟩

lemma pieces_loc :
    pieces (loc G a) = (maxBlocks G).image (fun M => (a M, M)) := by
  ext ⟨o, B⟩
  rw [mem_image]
  cases o with
  | none =>
    rw [mem_pieces_none, maxBlocks_locS, locE, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨B, h1, by rw [h2]⟩
    · rintro ⟨M, hM, h⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact ⟨hM, h1⟩
  | some i =>
    rw [mem_pieces_some]
    change B ∈ (maxBlocks G).filter (fun M => a M = some i) ↔ _
    rw [mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨B, h1, by rw [h2]⟩
    · rintro ⟨M, hM, h⟩
      obtain ⟨h1, rfl⟩ := Prod.mk.inj h
      exact ⟨hM, h1⟩

lemma loc_injOn : Set.InjOn (loc G) (assigns G : Set _) := by
  intro a ha a' ha' h
  rw [mem_coe] at ha ha'
  funext M
  by_cases hM : M ∈ maxBlocks G
  · have h1 : (a M, M) ∈ pieces (loc G a') := by
      rw [← h, pieces_loc]; exact mem_image_of_mem (fun M => (a M, M)) hM
    rw [pieces_loc, mem_image] at h1
    obtain ⟨N, _, hN⟩ := h1
    obtain ⟨h2, rfl⟩ := Prod.mk.inj hN
    exact h2.symm
  · rw [(mem_assigns.1 ha).2 M hM, (mem_assigns.1 ha').2 M hM]

lemma size_le {R : Finset (Finset (Sym2 (Fin n)))} (hR : R ⊆ maxBlocks G)
    (hG : (verts G).card ≤ T + 1) : ∑ M ∈ R, ((verts M).card - 1) ≤ T := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · simp
  have h1 := maxBlocks_forest G R hR hne
  have h2 : (R.biUnion verts).card ≤ (verts G).card :=
    card_le_card (biUnion_subset.2 fun M hM => verts_mono (mem_maxBlocks.1 (hR hM)).1)
  omega

lemma loc_valid (hG : ∀ e ∈ G, ¬ e.IsDiag) (hsize : (verts G).card ≤ T + 1)
    (ha : a ∈ assigns G) : Valid T G (loc G a) := by
  classical
  have hmemB : ∀ i M, M ∈ (loc G a).2 i ↔ M ∈ maxBlocks G ∧ a M = some i := fun i M => by
    change M ∈ (maxBlocks G).filter (fun M => a M = some i) ↔ _
    rw [mem_filter]
  have hroot : ∀ M ∈ maxBlocks G, ∀ i, a M = some i → i ∈ verts M := by
    intro M hM i h
    have := (mem_assigns.1 ha).1 M hM
    rw [h] at this
    exact some_mem_insertNone.1 this
  have hnS : ∀ i, ∀ e ∈ uni ((loc G a).2 i), e ∉ (loc G a).1 := by
    intro i e he hS
    obtain ⟨M, hM, heM⟩ := mem_biUnion.1 he
    obtain ⟨N, hN, heN⟩ := mem_biUnion.1 hS
    rw [hmemB] at hM
    obtain ⟨hNm, hNa⟩ := mem_filter.1 hN
    have := maxBlocks_unique (hG e (uni_loc_sub i he)) hM.1 hNm heM heN
    rw [this, hNa] at hM
    exact absurd hM.2 (Option.some_ne_none i).symm
  refine ⟨loc_S_sub, fun i => ⟨fun M hM => (mem_maxBlocks.1 ((hmemB i M).1 hM).1).2.1,
      fun M hM => hroot M ((hmemB i M).1 hM).1 i ((hmemB i M).1 hM).2,
      fun M hM N hN hne v hv => ?_, size_le (filter_subset _ _) hsize⟩,
    fun i e he _ => ⟨uni_loc_sub i he, hnS i e he⟩, fun i j hij e he he' _ _ => ?_,
    fun e => ?_⟩
  · have hMm := (hmemB i M).1 hM
    have hNm := (hmemB i N).1 hN
    rw [mem_singleton]
    by_contra hvi
    refine hne (maxBlocks_eq_of_two_le hMm.1 hNm.1 ?_)
    exact one_lt_card.2 ⟨v, hv, i, mem_inter.2 ⟨hroot M hMm.1 i hMm.2, hroot N hNm.1 i hNm.2⟩, hvi⟩
  · obtain ⟨M, hM, heM⟩ := mem_biUnion.1 he
    obtain ⟨N, hN, heN⟩ := mem_biUnion.1 he'
    rw [hmemB] at hM hN
    have := maxBlocks_unique (hG e (uni_loc_sub i he)) hM.1 hN.1 heM heN
    rw [this, hN.2] at hM
    exact hij (Option.some.inj hM.2).symm
  · by_cases heG : e ∈ G
    swap
    · have h1 : e ∉ bg G (loc G a).1 (loc G a).2 := fun h =>
        heG (mem_sdiff.1 (mem_sdiff.1 h).1).1
      have h2 : occE (loc G a).2 e = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp h => heG ?_)
        obtain ⟨i, B⟩ := p
        rw [mem_occ, hmemB] at hp
        exact (mem_maxBlocks.1 hp.1).1 h.1
      rw [parity, ite_eq_right h1, h2]
      exact ⟨0, rfl⟩
    have hd := hG e heG
    have hb : IsBlock ({e} : Finset (Sym2 (Fin n))) := by
      induction e using Sym2.ind with
      | _ x y => exact isBlock_singleton (by simpa using hd)
    obtain ⟨M0, hM0, hsub⟩ := exists_maxBlock (singleton_subset_iff.2 heG) hb
    have heM0 := hsub (mem_singleton_self _)
    have huniq : ∀ i B, B ∈ (loc G a).2 i → e ∈ B → B = M0 ∧ a M0 = some i := by
      intro i B hB heB
      rw [hmemB] at hB
      have := maxBlocks_unique hd hB.1 hM0 heB heM0
      exact ⟨this, this ▸ hB.2⟩
    have hocc0 : (∀ i, a M0 = some i → i ∈ e) → occE (loc G a).2 e = 0 := by
      intro h
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hc => ?_)
      obtain ⟨i, B⟩ := p
      rw [mem_occ] at hp
      exact hc.2 (h i (huniq i B hp hc.1).2)
    rcases hr : a M0 with _ | r
    · have hS : e ∈ (loc G a).1 := mem_biUnion.2 ⟨M0, mem_filter.2 ⟨hM0, hr⟩, heM0⟩
      have h1 : e ∉ bg G (loc G a).1 (loc G a).2 := fun h => (mem_sdiff.1 (mem_sdiff.1 h).1).2 hS
      rw [parity, ite_eq_right h1, hocc0 (fun i h => by rw [hr] at h; simp at h)]
      exact ⟨0, rfl⟩
    have hM0r : M0 ∈ (loc G a).2 r := (hmemB r M0).2 ⟨hM0, hr⟩
    have hS : e ∉ (loc G a).1 := hnS r e (mem_biUnion.2 ⟨M0, hM0r, heM0⟩)
    by_cases hre : r ∈ e
    · have h1 : e ∉ bg G (loc G a).1 (loc G a).2 := fun h =>
        (mem_sdiff.1 h).2 (mem_rootEdges.2 ⟨r, mem_biUnion.2 ⟨M0, hM0r, heM0⟩, hre⟩)
      rw [parity, ite_eq_right h1, hocc0 (fun i h => by rw [hr] at h; rwa [← Option.some.inj h])]
      exact ⟨0, rfl⟩
    · have h1 : e ∈ bg G (loc G a).1 (loc G a).2 := by
        refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨heG, hS⟩, fun h => ?_⟩
        obtain ⟨i, hi, hie⟩ := mem_rootEdges.1 h
        obtain ⟨B, hB, heB⟩ := mem_biUnion.1 hi
        have := (huniq i B hB heB).2
        rw [hr] at this
        exact hre (Option.some.inj this ▸ hie)
      have h2 : occE (loc G a).2 e = 1 := by
        refine card_eq_one.2 ⟨(r, M0), Finset.ext fun p => ?_⟩
        obtain ⟨i, B⟩ := p
        rw [mem_filter, mem_occ, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨hB, heB, _⟩
          obtain ⟨h3, h4⟩ := huniq i B hB heB
          rw [hr] at h4
          exact ⟨(Option.some.inj h4).symm, h3⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨hM0r, heM0, hre⟩
      rw [parity, ite_eq_left h1, h2]
      exact ⟨1, rfl⟩

end Local

/-! ### Gluing -/

def glue (κ l : Config n) : Config n := (κ.1 ∪ l.1, fun i => κ.2 i ∪ l.2 i)

/-- `κ` stays away from `C` and `l` stays inside `C`. -/
structure Sep (C : Finset (Fin n)) (κ l : Config n) : Prop where
  outS : ∀ e ∈ κ.1, ∀ v ∈ e, v ∉ C
  outB : ∀ i, ∀ B ∈ κ.2 i, Disjoint (verts B) C
  outi : ∀ i ∈ C, κ.2 i = ∅
  inS : ∀ e ∈ l.1, ∀ v ∈ e, v ∈ C
  inB : ∀ i, ∀ B ∈ l.2 i, verts B ⊆ C
  ini : ∀ i ∉ C, l.2 i = ∅

section Glue

variable {C : Finset (Fin n)} {κ l : Config n} (h : Sep C κ l)
include h

lemma Sep.glue_in {i : Fin n} (hi : i ∈ C) : (glue κ l).2 i = l.2 i := by
  change κ.2 i ∪ l.2 i = _
  rw [h.outi i hi, empty_union]

lemma Sep.glue_out {i : Fin n} (hi : i ∉ C) : (glue κ l).2 i = κ.2 i := by
  change κ.2 i ∪ l.2 i = _
  rw [h.ini i hi, union_empty]

lemma Sep.out_edge {i : Fin n} {e : Sym2 (Fin n)} (he : e ∈ uni (κ.2 i)) :
    ∀ v ∈ e, v ∉ C := by
  obtain ⟨B, hB, heB⟩ := mem_biUnion.1 he
  exact fun v hv => disjoint_left.1 (h.outB i B hB) (mem_verts.2 ⟨e, heB, hv⟩)

lemma Sep.in_edge {i : Fin n} {e : Sym2 (Fin n)} (he : e ∈ uni (l.2 i)) :
    ∀ v ∈ e, v ∈ C := by
  obtain ⟨B, hB, heB⟩ := mem_biUnion.1 he
  exact fun v hv => h.inB i B hB (mem_verts.2 ⟨e, heB, hv⟩)

lemma Sep.occ_disjoint : Disjoint (occ κ.2) (occ l.2) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨i, B⟩ := p
  rw [mem_occ] at hp hp'
  by_cases hi : i ∈ C
  · rw [h.outi i hi] at hp; exact notMem_empty _ hp
  · rw [h.ini i hi] at hp'; exact notMem_empty _ hp'

omit h in
lemma occ_glue : occ (glue κ l).2 = occ κ.2 ∪ occ l.2 := by
  ext ⟨i, B⟩
  rw [mem_union, mem_occ, mem_occ, mem_occ]
  exact mem_union

lemma Sep.parity_glue {F G : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ∀ v ∈ e, v ∉ C)
    (hG : ∀ e ∈ G, ∀ v ∈ e, v ∈ C) (e : Sym2 (Fin n)) :
    parity (G ∪ F) (glue κ l) e = parity F κ e + parity G l e := by
  have hocc : occE (glue κ l).2 e = occE κ.2 e + occE l.2 e := by
    unfold occE
    rw [occ_glue, filter_union, card_union_of_disjoint (disjoint_filter_filter h.occ_disjoint)]
  have hbg : bg (G ∪ F) (glue κ l).1 (glue κ l).2 = bg F κ.1 κ.2 ∪ bg G l.1 l.2 := by
    have hr : ∀ e, e ∈ rootEdges (glue κ l).2 ↔ e ∈ rootEdges κ.2 ∨ e ∈ rootEdges l.2 := by
      intro e
      simp only [mem_rootEdges, ← exists_or, ← or_and_right]
      refine exists_congr fun i => and_congr_left' ?_
      change e ∈ (κ.2 i ∪ l.2 i).biUnion id ↔ _
      rw [union_biUnion, mem_union]
      rfl
    have hdis : ∀ e : Sym2 (Fin n), (∀ v ∈ e, v ∈ C) → (∀ v ∈ e, v ∉ C) → False := by
      intro e h1 h2
      induction e using Sym2.ind with
      | _ a b => exact h2 a (Sym2.mem_mk_left _ _) (h1 a (Sym2.mem_mk_left _ _))
    have hrl : ∀ e, e ∈ rootEdges l.2 → ∀ v ∈ e, v ∈ C := by
      intro e he
      obtain ⟨i, hi, _⟩ := mem_rootEdges.1 he
      exact h.in_edge hi
    have hrk : ∀ e, e ∈ rootEdges κ.2 → ∀ v ∈ e, v ∉ C := by
      intro e he
      obtain ⟨i, hi, _⟩ := mem_rootEdges.1 he
      exact h.out_edge hi
    ext e
    simp only [bg, mem_union, mem_sdiff, hr, not_or]
    change ((e ∈ G ∨ e ∈ F) ∧ ¬ e ∈ κ.1 ∪ l.1) ∧ _ ↔ _
    rw [mem_union, not_or]
    have a1 : e ∈ F → e ∉ l.1 ∧ e ∉ rootEdges l.2 := fun he =>
      ⟨fun c => hdis e (h.inS e c) (hF e he), fun c => hdis e (hrl e c) (hF e he)⟩
    have a2 : e ∈ G → e ∉ κ.1 ∧ e ∉ rootEdges κ.2 := fun he =>
      ⟨fun c => hdis e (hG e he) (h.outS e c), fun c => hdis e (hG e he) (hrk e c)⟩
    tauto
  have hbd : ¬ (e ∈ bg F κ.1 κ.2 ∧ e ∈ bg G l.1 l.2) := by
    rintro ⟨h1, h2⟩
    have h3 := hF e (mem_sdiff.1 (mem_sdiff.1 h1).1).1
    have h4 := hG e (mem_sdiff.1 (mem_sdiff.1 h2).1).1
    induction e using Sym2.ind with
    | _ a b => exact h3 a (Sym2.mem_mk_left _ _) (h4 a (Sym2.mem_mk_left _ _))
  unfold parity
  rw [hocc, hbg]
  have : (if e ∈ bg F κ.1 κ.2 ∪ bg G l.1 l.2 then 1 else 0)
      = (if e ∈ bg F κ.1 κ.2 then 1 else 0) + (if e ∈ bg G l.1 l.2 then 1 else 0) := by
    by_cases h1 : e ∈ bg F κ.1 κ.2
    · have h2 : e ∉ bg G l.1 l.2 := fun h2 => hbd ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  rw [this]; ring

lemma Sep.wt_glue (hq : 0 < q) {F G : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ∀ v ∈ e, v ∉ C)
    (hG : ∀ e ∈ G, ∀ v ∈ e, v ∈ C) (hκ : κ.1 ⊆ F) (hl : l.1 ⊆ G) :
    wt q (G ∪ F) (glue κ l) = wt q G l * wt q F κ := by
  have hdis : ∀ e ∈ G, e ∉ F := by
    intro e he hc
    have h1 := hG e he
    have h2 := hF e hc
    clear he hc
    induction e using Sym2.ind with
    | _ a b => exact h2 a (Sym2.mem_mk_left _ _) (h1 a (Sym2.mem_mk_left _ _))
  have hGF : Disjoint G F := disjoint_left.2 hdis
  have hS : (glue κ l).1 = l.1 ∪ κ.1 := union_comm _ _
  have hSd : Disjoint l.1 κ.1 := hGF.mono hl hκ
  have hcard : ((G ∪ F) \ (l.1 ∪ κ.1)).card = (G \ l.1).card + (F \ κ.1).card := by
    have : (G ∪ F) \ (l.1 ∪ κ.1) = (G \ l.1) ∪ (F \ κ.1) := by
      ext e
      have a1 : e ∈ G → e ∉ κ.1 := fun he c => hdis e he (hκ c)
      have a2 : e ∈ F → e ∉ l.1 := fun he c => hdis e (hl c) he
      simp only [mem_sdiff, mem_union, not_or]
      tauto
    rw [this, card_union_of_disjoint (hGF.mono sdiff_subset sdiff_subset)]
  unfold wt
  rw [hS, card_union_of_disjoint hSd, prS_union hq C hG hF hl hκ hdis, hcard, occ_glue,
    prod_union h.occ_disjoint, pow_add, pow_add]
  ring

end Glue

end KVWXColorability
