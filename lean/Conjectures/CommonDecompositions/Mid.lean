import Conjectures.CommonDecompositions.Odd

/-!
# Extra edges beyond a spanning star (Section 6)

With `j = 2Q + 1 - n` and `m = n - 1 + s`, `s ≤ j - 2`, every graph with `m` edges splits into
`n - 1 - Q` paths with two edges, `s` pairs of disjoint edges and `j - s` single edges.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

lemma splits_sum {α β : Type*} {G A : Finset (Sym2 V)} {P : α → Finset (Sym2 V)}
    {Q : β → Finset (Sym2 V)} (hA : A ⊆ G) (hP : Splits A P) (hQ : Splits (G \ A) Q) :
    Splits G (Sum.elim P Q) := by
  have hPQ : ∀ i j, Disjoint (P i) (Q j) := fun i j =>
    disjoint_of_subset_left (hP.subset i) (disjoint_of_subset_right (hQ.subset j) disjoint_sdiff)
  refine ⟨?_, fun e => ?_⟩
  · rintro (i | i) (j | j) hij <;> simp only [Function.onFun, Sum.elim_inl, Sum.elim_inr]
    · exact hP.1 fun h => hij (congrArg _ h)
    · exact hPQ i j
    · exact (hPQ j i).symm
    · exact hQ.1 fun h => hij (congrArg _ h)
  · constructor
    · intro he
      by_cases h : e ∈ A
      · obtain ⟨i, hi⟩ := (hP.2 e).1 h
        exact ⟨Sum.inl i, hi⟩
      · obtain ⟨i, hi⟩ := (hQ.2 e).1 (mem_sdiff.2 ⟨he, h⟩)
        exact ⟨Sum.inr i, hi⟩
    · rintro ⟨i | i, hi⟩
      · exact hA (hP.subset i hi)
      · exact (mem_sdiff.1 (hQ.subset i hi)).1

/-- A family of `k` pairwise disjoint parts splits its union. -/
lemma exists_splits_of_finset {C : Finset (Finset (Sym2 V))}
    (hC : (C : Set (Finset (Sym2 V))).Pairwise Disjoint) {k : ℕ} (hk : C.card = k) :
    ∃ P : Fin k → Finset (Sym2 V), (∀ i, P i ∈ C) ∧ Splits (C.biUnion id) P := by
  let e := (C.equivFinOfCardEq hk).symm
  refine ⟨fun i => (e i).1, fun i => (e i).2, fun i j hij => ?_, fun x => ?_⟩
  · exact hC (e i).2 (e j).2 fun h => hij (e.injective (Subtype.ext h))
  · rw [mem_biUnion]
    exact ⟨fun ⟨c, hc, hx⟩ => ⟨e.symm ⟨c, hc⟩, by simpa using hx⟩,
      fun ⟨i, hi⟩ => ⟨_, (e i).2, hi⟩⟩

lemma exists_splits_singles {R : Finset (Sym2 V)} {k : ℕ} (hk : R.card = k) :
    ∃ P : Fin k → Finset (Sym2 V), (∀ i, ∃ e ∈ R, P i = {e}) ∧ Splits R P := by
  let e := (R.equivFinOfCardEq hk).symm
  refine ⟨fun i => {(e i).1}, fun i => ⟨_, (e i).2, rfl⟩, fun i j hij => ?_, fun x => ?_⟩
  · simp only [Function.onFun, disjoint_singleton]
    exact fun h => hij (e.injective (Subtype.ext h))
  · simp only [mem_singleton]
    exact ⟨fun hx => ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨i, hi⟩ => hi ▸ (e i).2⟩

lemma card_biUnion_two {C : Finset (Finset (Sym2 V))}
    (hC : (C : Set (Finset (Sym2 V))).Pairwise Disjoint) (h2 : ∀ c ∈ C, c.card = 2) :
    (C.biUnion id).card = 2 * C.card := by
  rw [card_biUnion (show (C : Set (Finset (Sym2 V))).PairwiseDisjoint id from hC), mul_comm]
  exact sum_const_nat h2

lemma single_isMatching {e : Sym2 V} (he : ¬ e.IsDiag) : IsMatching ({e} : Finset (Sym2 V)) := by
  refine ⟨fun z hz => ?_, fun a ha b hb _ _ _ => ?_⟩
  · rw [mem_singleton] at hz
    exact hz ▸ he
  · rw [mem_singleton] at ha hb
    rw [ha, hb]

/-- Pairwise intersecting edges, at least four of them, form a star. -/
lemma exists_common_vertex {U : Finset (Sym2 V)} (hU : Loopless U) (h4 : 4 ≤ U.card)
    (hint : ∀ e ∈ U, ∀ f ∈ U, ∃ v, v ∈ e ∧ v ∈ f) : ∃ v, ∀ e ∈ U, v ∈ e := by
  obtain ⟨e₁, h1, e₂, h2, h12⟩ := one_lt_card.1 (show 1 < U.card by omega)
  obtain ⟨a, ha1, ha2⟩ := hint e₁ h1 e₂ h2
  by_contra hcon
  push Not at hcon
  obtain ⟨e₃, h3, ha3⟩ := hcon a
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 ha1
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 ha2
  have hbc : b ≠ c := fun h => h12 (by rw [h])
  have hab : a ≠ b := fun h => hU _ h1 (by rw [h]; rfl)
  have hac : a ≠ c := fun h => hU _ h2 (by rw [h]; rfl)
  have hb3 : b ∈ e₃ := by
    obtain ⟨x, hx1, hx3⟩ := hint _ h1 e₃ h3
    rcases Sym2.mem_iff.1 hx1 with rfl | rfl
    exacts [absurd hx3 ha3, hx3]
  have hc3 : c ∈ e₃ := by
    obtain ⟨x, hx1, hx3⟩ := hint _ h2 e₃ h3
    rcases Sym2.mem_iff.1 hx1 with rfl | rfl
    exacts [absurd hx3 ha3, hx3]
  have he3 : e₃ = s(b, c) := (Sym2.mem_and_mem_iff hbc).1 ⟨hb3, hc3⟩
  have : U ⊆ {s(a, b), s(a, c), s(b, c)} := by
    intro f hf
    rw [mem_insert, mem_insert, mem_singleton]
    have two : ∀ x y : V, x ≠ y → x ∈ f → y ∈ f → f = s(x, y) :=
      fun x y hxy hx hy => (Sym2.mem_and_mem_iff hxy).1 ⟨hx, hy⟩
    obtain ⟨x, hx1, hxf⟩ := hint _ h1 f hf
    obtain ⟨y, hy1, hyf⟩ := hint _ h2 f hf
    obtain ⟨z, hz1, hzf⟩ := hint _ h3 f hf
    rw [he3] at hz1
    rw [Sym2.mem_iff] at hx1 hy1 hz1
    by_cases haf : a ∈ f
    · rcases hz1 with rfl | rfl
      exacts [Or.inl (two _ _ hab haf hzf), Or.inr (Or.inl (two _ _ hac haf hzf))]
    · rcases hx1 with rfl | rfl
      · exact absurd hxf haf
      rcases hy1 with rfl | rfl
      · exact absurd hyf haf
      exact Or.inr (Or.inr (two _ _ hbc hxf hyf))
  have := (card_le_card this).trans card_le_three
  omega

def IsPair (P : Finset (Sym2 V)) : Prop := P.card = 2 ∧ IsMatching P

lemma isPair_pair {e f : Sym2 V} (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
    (h : ∀ v, v ∈ e → v ∉ f) : IsPair ({e, f} : Finset (Sym2 V)) := by
  have hef : e ≠ f := by
    rintro rfl
    induction e with
    | _ a b => exact h a (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
  refine ⟨card_pair hef, fun z hz => ?_, fun x hx y hy v hvx hvy => ?_⟩
  · rcases mem_insert.1 hz with rfl | hz
    exacts [he, mem_singleton.1 hz ▸ hf]
  · rw [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy]
    · exact absurd (hy ▸ hvy) (h v (hx ▸ hvx))
    · exact absurd (hx ▸ hvx) (h v (hy ▸ hvy))
    · rw [hx, hy]

/-- Among `j + s` edges with all degrees at most `j` there are `s` pairs of disjoint edges, no
edge used twice, provided `s + 2 ≤ j`. -/
lemma exists_pairs {R : Finset (Sym2 V)} (hR : Loopless R) {j s : ℕ} (hRc : R.card = j + s)
    (hsj : s + 2 ≤ j) (hdeg : ∀ v, deg R v ≤ j) :
    ∃ M : Finset (Finset (Sym2 V)), (∀ c ∈ M, IsPair c ∧ c ⊆ R) ∧
      (M : Set (Finset (Sym2 V))).Pairwise Disjoint ∧ M.card = s := by
  classical
  set S := R.powerset.powerset.filter fun M : Finset (Finset (Sym2 V)) =>
    (∀ c ∈ M, IsPair c) ∧ (M : Set (Finset (Sym2 V))).Pairwise Disjoint with hS
  have hSne : S.Nonempty := ⟨∅, mem_filter.2 ⟨mem_powerset.2 (empty_subset _), by simp, by simp⟩⟩
  obtain ⟨M, hM, hmax⟩ := exists_max_image S card hSne
  obtain ⟨hMR, hMp, hMd⟩ := mem_filter.1 hM
  have hsub : ∀ c ∈ M, c ⊆ R := fun c hc => mem_powerset.1 (mem_powerset.1 hMR hc)
  suffices h : s ≤ M.card by
    obtain ⟨M', hM', hM'c⟩ := exists_subset_card_eq h
    exact ⟨M', fun c hc => ⟨hMp c (hM' hc), hsub c (hM' hc)⟩, hMd.mono (coe_subset.2 hM'), hM'c⟩
  by_contra hlt
  push Not at hlt
  set U := R \ M.biUnion id with hU
  have hUR : U ⊆ R := sdiff_subset
  have hUc : U.card + 2 * M.card = j + s := by
    rw [← card_biUnion_two hMd fun c hc => (hMp c hc).1, ← hRc]
    exact card_sdiff_add_card_eq_card (biUnion_subset.2 hsub)
  have hUM : ∀ e ∈ U, ∀ c ∈ M, e ∉ c := fun e he c hc h =>
    (mem_sdiff.1 he).2 (mem_biUnion.2 ⟨c, hc, h⟩)
  have hUl : Loopless U := hR.mono hUR
  have hint : ∀ e ∈ U, ∀ f ∈ U, ∃ v, v ∈ e ∧ v ∈ f := by
    intro e he f hf
    by_contra h
    push Not at h
    have hp := isPair_pair (hUl e he) (hUl f hf) h
    have hdis : ∀ c ∈ M, Disjoint ({e, f} : Finset (Sym2 V)) c := fun c hc => by
      rw [disjoint_insert_left, disjoint_singleton_left]
      exact ⟨hUM e he c hc, hUM f hf c hc⟩
    have hnew : ({e, f} : Finset (Sym2 V)) ∉ M := fun hmem =>
      hUM e he _ hmem (mem_insert_self _ _)
    have : insert {e, f} M ∈ S := by
      refine mem_filter.2 ⟨mem_powerset.2 ?_, ?_, ?_⟩
      · refine insert_subset (mem_powerset.2 ?_) (mem_powerset.1 hMR)
        exact insert_subset (hUR he) (singleton_subset_iff.2 (hUR hf))
      · exact (forall_mem_insert _ _ _).2 ⟨hp, hMp⟩
      · rw [coe_insert]
        exact hMd.insert fun c hc _ => ⟨hdis c hc, (hdis c hc).symm⟩
    have := hmax _ this
    rw [card_insert_of_notMem hnew] at this
    omega
  obtain ⟨v, hv⟩ := exists_common_vertex hUl (by omega) hint
  have hthrough : ∀ c ∈ M, ∃ e ∈ c, v ∈ e := by
    intro c hc
    by_contra h
    push Not at h
    obtain ⟨x, y, hxy, hcxy⟩ := card_eq_two.1 (hMp c hc).1
    have hxc : x ∈ c := by rw [hcxy]; exact mem_insert_self _ _
    have hyc : y ∈ c := by rw [hcxy]; exact mem_insert_of_mem (mem_singleton_self _)
    have hxR := hsub c hc hxc
    have hyR := hsub c hc hyc
    have few : ∀ z ∈ R, v ∉ z → 2 ≤ (U.filter fun u => ∀ w, w ∈ z → w ∉ u).card := by
      intro z hz hvz
      have h2 : (U.filter fun u => ¬ ∀ w, w ∈ z → w ∉ u).card ≤ 2 := by
        induction z with
        | _ a b =>
          have hav : a ≠ v := fun h => hvz (h ▸ Sym2.mem_mk_left _ _)
          have hbv : b ≠ v := fun h => hvz (h ▸ Sym2.mem_mk_right _ _)
          have : (U.filter fun u => ¬ ∀ w, w ∈ s(a, b) → w ∉ u) ⊆ {s(v, a), s(v, b)} := by
            intro u hu
            rw [mem_filter] at hu
            have huv := hv u hu.1
            rw [mem_insert, mem_singleton]
            have h' := hu.2
            push Not at h'
            obtain ⟨w, hw, hwu⟩ := h'
            rcases Sym2.mem_iff.1 hw with rfl | rfl
            · exact Or.inl ((Sym2.mem_and_mem_iff (Ne.symm hav)).1 ⟨huv, hwu⟩)
            · exact Or.inr ((Sym2.mem_and_mem_iff (Ne.symm hbv)).1 ⟨huv, hwu⟩)
          exact (card_le_card this).trans card_le_two
      have := card_filter_add_card_filter_not (s := U) (fun u => ∀ w, w ∈ z → w ∉ u)
      omega
    obtain ⟨g, hg⟩ := card_pos.1 (show 0 < (U.filter fun u => ∀ w, w ∈ x → w ∉ u).card by
      have := few x hxR (h x hxc); omega)
    have h2 := few y hyR (h y hyc)
    obtain ⟨d, hd, hdg⟩ := exists_mem_ne (show 1 < (U.filter fun u => ∀ w, w ∈ y → w ∉ u).card by
      omega) g
    rw [mem_filter] at hg hd
    have hp1 := isPair_pair (hR x hxR) (hUl g hg.1) hg.2
    have hp2 := isPair_pair (hR y hyR) (hUl d hd.1) hd.2
    have hxU : x ∉ U := fun h => hUM x h c hc hxc
    have hyU : y ∉ U := fun h => hUM y h c hc hyc
    have hxg : x ≠ g := fun h => hxU (h ▸ hg.1)
    have hxd : x ≠ d := fun h => hxU (h ▸ hd.1)
    have hyg : y ≠ g := fun h => hyU (h ▸ hg.1)
    have hyd : y ≠ d := fun h => hyU (h ▸ hd.1)
    have h12 : Disjoint ({x, g} : Finset (Sym2 V)) {y, d} := by
      simp only [disjoint_insert_left, disjoint_singleton_left, mem_insert, mem_singleton,
        not_or]
      exact ⟨⟨hxy, hxd⟩, hyg.symm, hdg.symm⟩
    set M₀ := M.erase c with hM₀
    have hdis : ∀ (z u : Sym2 V), z ∈ c → u ∈ U → ∀ c' ∈ M₀,
        Disjoint ({z, u} : Finset (Sym2 V)) c' := by
      intro z u hz hu c' hc'
      rw [mem_erase] at hc'
      rw [disjoint_insert_left, disjoint_singleton_left]
      exact ⟨fun h => disjoint_left.1 (hMd hc hc'.2 hc'.1.symm) hz h, hUM u hu c' hc'.2⟩
    have hnew1 : ({x, g} : Finset (Sym2 V)) ∉ M₀ := fun h =>
      hUM g hg.1 _ (mem_of_mem_erase h) (mem_insert_of_mem (mem_singleton_self _))
    have hnew2 : ({y, d} : Finset (Sym2 V)) ∉ M₀ := fun h =>
      hUM d hd.1 _ (mem_of_mem_erase h) (mem_insert_of_mem (mem_singleton_self _))
    have h12ne : ({x, g} : Finset (Sym2 V)) ≠ {y, d} := fun h => by
      have := disjoint_left.1 h12 (mem_insert_self x {g})
      exact this (h ▸ mem_insert_self x {g})
    have : insert {x, g} (insert {y, d} M₀) ∈ S := by
      refine mem_filter.2 ⟨mem_powerset.2 ?_, ?_, ?_⟩
      · refine insert_subset (mem_powerset.2 ?_)
          (insert_subset (mem_powerset.2 ?_) ((erase_subset _ _).trans (mem_powerset.1 hMR)))
        · exact insert_subset hxR (singleton_subset_iff.2 (hUR hg.1))
        · exact insert_subset hyR (singleton_subset_iff.2 (hUR hd.1))
      · exact (forall_mem_insert _ _ _).2 ⟨hp1, (forall_mem_insert _ _ _).2
          ⟨hp2, fun c' hc' => hMp c' (mem_of_mem_erase hc')⟩⟩
      · rw [coe_insert, coe_insert]
        have h0 : (M₀ : Set (Finset (Sym2 V))).Pairwise Disjoint :=
          hMd.mono (coe_subset.2 (erase_subset _ _))
        have hy' := h0.insert (a := {y, d}) fun c' hc' _ =>
          ⟨hdis y d hyc hd.1 c' hc', (hdis y d hyc hd.1 c' hc').symm⟩
        refine hy'.insert fun c' hc' _ => ?_
        rcases hc' with rfl | hc'
        · exact ⟨h12, h12.symm⟩
        · exact ⟨hdis x g hxc hg.1 c' hc', (hdis x g hxc hg.1 c' hc').symm⟩
    have h3 := hmax _ this
    rw [card_insert_of_notMem (by rw [mem_insert]; exact not_or.2 ⟨h12ne, hnew1⟩),
      card_insert_of_notMem hnew2, hM₀, card_erase_of_mem hc] at h3
    have := card_pos.2 ⟨c, hc⟩
    omega
  have h1 : M.card ≤ ((M.biUnion id).filter (v ∈ ·)).card := by
    rw [filter_biUnion, card_biUnion (show ((M : Set (Finset (Sym2 V)))).PairwiseDisjoint
        (fun a => (id a).filter (v ∈ ·)) from fun c hc d hd hcd =>
          disjoint_filter_filter (hMd hc hd hcd)), card_eq_sum_ones]
    refine sum_le_sum fun c hc => card_pos.2 ?_
    obtain ⟨e, he, hve⟩ := hthrough c hc
    exact ⟨e, mem_filter.2 ⟨he, hve⟩⟩
  have h2 : deg U v = U.card := by
    rw [deg, filter_true_of_mem hv]
  have h3 : deg U v + deg (M.biUnion id) v = deg R v :=
    deg_sdiff_add (biUnion_subset.2 hsub) v
  have := hdeg v
  unfold deg at h2 h3 this
  omega

lemma IsCherry.deg_le_two {c : Finset (Sym2 V)} (h : IsCherry c) (v : V) : deg c v ≤ 2 :=
  (deg_le_card _ _).trans h.1.le

/-- Choose the cherries so that the remaining degrees are at most `j`. -/
lemma exists_cherries_bounded {G : Finset (Sym2 V)} (hG : Loopless G) {p j s : ℕ}
    (hsj : s + 2 ≤ j) (hGc : G.card = 2 * p + j + s) (hdeg : ∀ v, deg G v ≤ 2 * p + j)
    (hex : ∃ C : Finset (Finset (Sym2 V)), (∀ c ∈ C, IsCherry c ∧ c ⊆ G) ∧
      (C : Set (Finset (Sym2 V))).Pairwise Disjoint ∧ C.card = p) :
    ∃ C : Finset (Finset (Sym2 V)), (∀ c ∈ C, IsCherry c ∧ c ⊆ G) ∧
      (C : Set (Finset (Sym2 V))).Pairwise Disjoint ∧ C.card = p ∧
      ∀ v, deg (G \ C.biUnion id) v ≤ j := by
  classical
  set S := G.powerset.powerset.filter fun C : Finset (Finset (Sym2 V)) =>
    (∀ c ∈ C, IsCherry c) ∧ (C : Set (Finset (Sym2 V))).Pairwise Disjoint ∧ C.card = p with hS
  have hSne : S.Nonempty := by
    obtain ⟨C, hC, hd, hc⟩ := hex
    exact ⟨C, mem_filter.2 ⟨mem_powerset.2 fun c h => mem_powerset.2 (hC c h).2,
      fun c h => (hC c h).1, hd, hc⟩⟩
  obtain ⟨C, hC, hmin⟩ := exists_min_image S
    (fun C => ∑ v, (deg (G \ C.biUnion id) v - j)) hSne
  obtain ⟨hCG, hCc, hCd, hCp⟩ := mem_filter.1 hC
  have hsub : ∀ c ∈ C, c ⊆ G := fun c hc => mem_powerset.1 (mem_powerset.1 hCG hc)
  refine ⟨C, fun c hc => ⟨hCc c hc, hsub c hc⟩, hCd, hCp, fun v => ?_⟩
  by_contra hv
  push Not at hv
  set R := G \ C.biUnion id with hR
  have hsubU : C.biUnion id ⊆ G := biUnion_subset.2 hsub
  have hRc : R.card = j + s := by
    have h1 := card_sdiff_add_card_eq_card hsubU
    rw [card_biUnion_two hCd fun c hc => (hCc c hc).1, hCp, ← hR] at h1
    omega
  have hRG : R ⊆ G := sdiff_subset
  -- some chosen path has at most one edge at `v`
  have : ∃ c ∈ C, deg c v ≤ 1 := by
    by_contra h
    push Not at h
    have h1 : 2 * p ≤ deg (C.biUnion id) v := by
      unfold deg
      rw [filter_biUnion, card_biUnion (show ((C : Set (Finset (Sym2 V)))).PairwiseDisjoint
        (fun a => (id a).filter (v ∈ ·)) from fun c hc d hd hcd =>
          disjoint_filter_filter (hCd hc hd hcd)), ← hCp, mul_comm, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun c hc => h c hc
    have h2 := deg_sdiff_add hsubU v
    have := hdeg v
    rw [← hR] at h2
    omega
  obtain ⟨c, hc, hcv⟩ := this
  obtain ⟨c', hc', hc'2⟩ := exists_subset_card_eq (show 2 ≤ deg R v by omega)
  have hc'R : c' ⊆ R := hc'.trans (filter_subset _ _)
  have hc'v : ∀ e ∈ c', v ∈ e := fun e he => (mem_filter.1 (hc' he)).2
  have hc'ch : IsCherry c' := ⟨hc'2, hG.mono (hc'R.trans hRG), v, hc'v⟩
  have hRC : ∀ d ∈ C, Disjoint c' d := fun d hd =>
    disjoint_of_subset_left hc'R (by
      rw [disjoint_left]
      exact fun e he h => (mem_sdiff.1 he).2 (mem_biUnion.2 ⟨d, hd, h⟩))
  have hnew : c' ∉ C.erase c := fun h => by
    obtain ⟨e, he⟩ := card_pos.1 (show 0 < c'.card by omega)
    exact disjoint_left.1 (hRC c' (mem_of_mem_erase h)) he he
  set C' := insert c' (C.erase c) with hC'
  have hC'S : C' ∈ S := by
    refine mem_filter.2 ⟨mem_powerset.2 ?_, ?_, ?_, ?_⟩
    · exact insert_subset (mem_powerset.2 (hc'R.trans hRG))
        ((erase_subset _ _).trans (mem_powerset.1 hCG))
    · exact (forall_mem_insert _ _ _).2 ⟨hc'ch, fun d hd => hCc d (mem_of_mem_erase hd)⟩
    · rw [hC', coe_insert]
      exact (hCd.mono (coe_subset.2 (erase_subset _ _))).insert fun d hd _ =>
        ⟨hRC d (mem_of_mem_erase hd), (hRC d (mem_of_mem_erase hd)).symm⟩
    · rw [hC', card_insert_of_notMem hnew, card_erase_of_mem hc, hCp]
      have := card_pos.2 ⟨c, hc⟩
      omega
  have hR' : G \ C'.biUnion id = (R \ c') ∪ c := by
    ext e
    have key : e ∈ C.biUnion id ↔ e ∈ c ∨ e ∈ (C.erase c).biUnion id := by
      conv_lhs => rw [← insert_erase hc, biUnion_insert, mem_union]
      rfl
    have hdc : e ∈ c → e ∉ (C.erase c).biUnion id := fun he h => by
      obtain ⟨d, hd, hed⟩ := mem_biUnion.1 h
      rw [mem_erase] at hd
      exact disjoint_left.1 (hCd hc hd.2 hd.1.symm) he hed
    have hcG : e ∈ c → e ∈ G := fun h => hsub c hc h
    have hc'n : e ∈ c' → e ∉ C.biUnion id := fun h => (mem_sdiff.1 (hc'R h)).2
    have hce : e ∈ c → e ∉ c' := fun h1 h => hc'n h (key.2 (Or.inl h1))
    have hsplit : e ∈ C'.biUnion id ↔ e ∈ c' ∨ e ∈ (C.erase c).biUnion id := by
      rw [hC', biUnion_insert, mem_union]
      rfl
    have hRm : e ∈ R ↔ e ∈ G ∧ e ∉ C.biUnion id := by rw [hR, mem_sdiff]
    rw [mem_sdiff, mem_union, mem_sdiff, hsplit, hRm, key]
    clear hsplit hRm key hc'n
    by_cases hb : e ∈ c
    · simp only [hb, hdc hb, hcG hb, hce hb, not_true_eq_false, not_false_eq_true, or_true,
        or_false, and_true, and_self]
    · simp only [hb, false_or, or_false]
      rw [not_or, and_assoc, and_comm (a := e ∉ (C.erase c).biUnion id)]
  have hdisj : Disjoint (R \ c') c := disjoint_of_subset_left sdiff_subset (by
    rw [disjoint_left]
    exact fun e he h => (mem_sdiff.1 he).2 (mem_biUnion.2 ⟨c, hc, h⟩))
  have hdeg' : ∀ u, deg (G \ C'.biUnion id) u + deg c' u = deg R u + deg c u := by
    intro u
    rw [hR', deg_union hdisj, add_right_comm, deg_sdiff_add hc'R]
  have hothers : ∀ u, u ≠ v → deg R u ≤ s ∧ deg (G \ C'.biUnion id) u ≤ j := by
    intro u huv
    have h1 : deg R u ≤ s := by
      have h2 : (R.filter (u ∈ ·)) ∩ (R.filter (v ∈ ·)) ⊆ {s(u, v)} := by
        intro e he
        rw [mem_inter, mem_filter, mem_filter] at he
        rw [mem_singleton]
        exact (Sym2.mem_and_mem_iff huv).1 ⟨he.1.2, he.2.2⟩
      have h3 := card_union_add_card_inter (R.filter (u ∈ ·)) (R.filter (v ∈ ·))
      have h4 := card_le_card
        (union_subset (filter_subset (u ∈ ·) R) (filter_subset (v ∈ ·) R))
      have h5 := card_le_card h2
      rw [card_singleton] at h5
      unfold deg at hv ⊢
      omega
    have := hdeg' u
    have := hCc c hc |>.deg_le_two u
    exact ⟨h1, by omega⟩
  have hlt : ∑ u, (deg (G \ C'.biUnion id) u - j) < ∑ u, (deg R u - j) := by
    have hvlt : deg (G \ C'.biUnion id) v < deg R v := by
      have h1 := hdeg' v
      have h2 : deg c' v = 2 := by rw [deg, filter_true_of_mem hc'v, hc'2]
      omega
    refine sum_lt_sum (fun u _ => ?_) ⟨v, mem_univ _, by omega⟩
    rcases eq_or_ne u v with rfl | huv
    · omega
    · have := (hothers u huv).2
      omega
  exact absurd (hmin C' hC'S) (not_le.2 hlt)

/-- The list (8): for `m = n - 1 + s` edges, `p` two-edge stars, `s` pairs of disjoint edges and
`j - s` single edges, where `j = 2Q + 1 - n` and `p = n - 1 - Q`. -/
lemma split_mid {n m : ℕ} (hn : 10 ^ 6 ≤ n) (hm : n - 1 ≤ m) (hm' : m + 2 ≤ 2 * Q n)
    {G : Finset (Sym2 (Fin n))} (hG : Loopless G) (hGm : G.card = m) :
    ∃ P : Fin (n - 1 - Q n) ⊕ (Fin (m - (n - 1)) ⊕ Fin (2 * Q n + 1 - n - (m - (n - 1)))) →
        Finset (Sym2 (Fin n)),
      Splits G P ∧ (∀ i, IsCherry (P (Sum.inl i))) ∧ (∀ i, IsPair (P (Sum.inr (Sum.inl i)))) ∧
        ∀ i, (P (Sum.inr (Sum.inr i))).card = 1 ∧ IsMatching (P (Sum.inr (Sum.inr i))) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hQ := Q_large hn
  have hQ1 := four_Q_le (n := n) (by omega)
  set s := m - (n - 1) with hs
  set j := 2 * Q n + 1 - n with hj
  set p := n - 1 - Q n with hp
  obtain ⟨G₀, hG₀, hG₀c⟩ := exists_subset_card_eq (show n - 1 ≤ G.card by omega)
  have ho := oddNum_le_Q hn (hG.mono hG₀) hG₀c
  obtain ⟨C₀, hC₀, hC₀d, hC₀c⟩ := (max_cherries (hG.mono hG₀)).1
  obtain ⟨C₁, hC₁, hC₁c⟩ := exists_subset_card_eq (show p ≤ C₀.card by omega)
  obtain ⟨C, hC, hCd, hCp, hdeg⟩ := exists_cherries_bounded hG (p := p) (j := j) (s := s)
    (by omega) (by omega) (fun v => by
      have := deg_le_pred hG v
      rw [Fintype.card_fin] at this
      omega)
    ⟨C₁, fun c hc => ⟨(hC₀ c (hC₁ hc)).1, (hC₀ c (hC₁ hc)).2.trans hG₀⟩,
      hC₀d.mono (coe_subset.2 hC₁), hC₁c⟩
  have hsub : C.biUnion id ⊆ G := biUnion_subset.2 fun c hc => (hC c hc).2
  set R := G \ C.biUnion id with hR
  have hRl : Loopless R := hG.mono sdiff_subset
  have hRc : R.card = j + s := by
    have h1 := card_sdiff_add_card_eq_card hsub
    rw [card_biUnion_two hCd fun c hc => (hC c hc).1.1, hCp, ← hR] at h1
    omega
  obtain ⟨M, hM, hMd, hMs⟩ := exists_pairs hRl hRc (by omega) hdeg
  have hMsub : M.biUnion id ⊆ R := biUnion_subset.2 fun c hc => (hM c hc).2
  have hSc : (R \ M.biUnion id).card = j - s := by
    have h1 := card_sdiff_add_card_eq_card hMsub
    rw [card_biUnion_two hMd fun c hc => (hM c hc).1.1, hMs] at h1
    omega
  obtain ⟨P1, hP1, hS1⟩ := exists_splits_of_finset hCd hCp
  obtain ⟨P2, hP2, hS2⟩ := exists_splits_of_finset hMd hMs
  obtain ⟨P3, hP3, hS3⟩ := exists_splits_singles hSc
  refine ⟨Sum.elim P1 (Sum.elim P2 P3), splits_sum hsub hS1 (splits_sum hMsub hS2 hS3),
    fun i => (hC _ (hP1 i)).1, fun i => (hM _ (hP2 i)).1, fun i => ?_⟩
  obtain ⟨e, he, h⟩ := hP3 i
  simp only [Sum.elim_inr]
  rw [h]
  exact ⟨card_singleton _, single_isMatching (hRl e (mem_sdiff.1 he).1)⟩

lemma can_mid {n m : ℕ} (hn : 10 ^ 6 ≤ n) (hm : n - 1 ≤ m) (hm' : m + 2 ≤ 2 * Q n) :
    Can {G : Finset (Sym2 (Fin n)) | Loopless G ∧ G.card = m} (Q n) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hQ := Q_large hn
  have hQ1 := four_Q_le (n := n) (by omega)
  set s := m - (n - 1) with hs
  set j := 2 * Q n + 1 - n with hj
  set p := n - 1 - Q n with hp
  have : Can {G : Finset (Sym2 (Fin n)) | Loopless G ∧ G.card = m}
      (Fintype.card (Fin p ⊕ (Fin s ⊕ Fin (j - s)))) := by
    refine Can.of_types (fun P => (∀ i, IsCherry (P (Sum.inl i))) ∧
      (∀ i, IsPair (P (Sum.inr (Sum.inl i)))) ∧
      ∀ i, (P (Sum.inr (Sum.inr i))).card = 1 ∧ IsMatching (P (Sum.inr (Sum.inr i)))) ?_ ?_
    · rintro G ⟨hG, hGm⟩
      exact split_mid hn hm hm' hG hGm
    · rintro P P' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩ (i | i | i)
      · obtain ⟨c, l, v, hv⟩ := h1 i
        obtain ⟨c', l', v', hv'⟩ := h1' i
        exact star_iso hv l hv' l' (c.trans c'.symm)
      · exact matching_iso (h2 i).2 (h2' i).2 ((h2 i).1.trans (h2' i).1.symm)
      · exact matching_iso (h3 i).2 (h3' i).2 ((h3 i).1.trans (h3' i).1.symm)
  refine this.mono ?_
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end CommonDecompositions
