/-
The upper bound up to `n − 1 + oddMax n − 2` edges: every graph with `m` edges splits
into the same list of paths, pairs of disjoint edges and single edges.
-/
import Conjectures.UlamDecompositions.Packing
import Conjectures.UlamDecompositions.Triple

namespace UlamDecompositions

open Finset

variable {n : ℕ}

/-- A splitting of `E` into `p` paths, `s` pairs of disjoint edges and `q` single edges. -/
def HasParts (E : Finset (Sym2 (Fin n))) (p s q : ℕ) : Prop :=
  ∃ K D : Finset (Finset (Sym2 (Fin n))), ∃ R : Finset (Sym2 (Fin n)),
    Packing IsCherry E K ∧ Packing IsTwo E D ∧ R ⊆ E ∧ K.card = p ∧ D.card = s ∧ R.card = q ∧
    (∀ c ∈ K, ∀ d ∈ D, Disjoint c d) ∧ (∀ c ∈ K, Disjoint c R) ∧ (∀ d ∈ D, Disjoint d R) ∧
    E = K.biUnion id ∪ D.biUnion id ∪ R

/-- Graphs which all have such a splitting have a common decomposition. -/
theorem mem_of_hasParts (hn : 4 ≤ n) {F : Set (SimpleGraph (Fin n))} {p s q : ℕ}
    (h : ∀ G ∈ F, HasParts (edges G) p s q) : p + (s + q) ∈ commonPieceCounts F := by
  classical
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  let c : Fin n := ⟨2, by omega⟩
  let d : Fin n := ⟨3, by omega⟩
  have hnd : [a, b, c, d].Nodup := by simp [a, b, c, d, Fin.ext_iff]
  have hab : a ≠ b := by simp [a, b, Fin.ext_iff]
  have hac : a ≠ c := by simp [a, c, Fin.ext_iff]
  have hbc : b ≠ c := by simp [b, c, Fin.ext_iff]
  let C : Finset (Sym2 (Fin n)) := {s(a, b), s(a, c)}
  let T : Finset (Sym2 (Fin n)) := {s(a, b), s(c, d)}
  let O : Finset (Sym2 (Fin n)) := {s(a, b)}
  have hC : IsCherry C := ⟨a, b, c, hab, hac, hbc, rfl⟩
  have hT : IsTwo T := ⟨a, b, c, d, hnd, rfl⟩
  have hO : IsSingle O := ⟨a, b, hab, rfl⟩
  let H : Fin p ⊕ Fin s ⊕ Fin q → Finset (Sym2 (Fin n)) :=
    Sum.elim (fun _ => C) (Sum.elim (fun _ => T) fun _ => O)
  let ι : Fin (p + (s + q)) ≃ Fin p ⊕ Fin s ⊕ Fin q :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  refine mem_commonPieceCounts.2 ⟨H ∘ ι, fun i => ?_, fun i e he => ?_, fun G hG => ?_⟩
  · simp only [Function.comp_apply]
    rcases ι i with x | x | x
    exacts [insert_nonempty _ _, insert_nonempty _ _, singleton_nonempty _]
  · simp only [Function.comp_apply] at he
    have nd : ∀ x y : Fin n, x ≠ y → ¬ (s(x, y)).IsDiag := fun x y h hd =>
      h (Sym2.mk_isDiag_iff.1 hd)
    have hcd : c ≠ d := by simp [c, d, Fin.ext_iff]
    rcases hi : ι i with x | x | x <;> rw [hi] at he <;>
      simp only [H, C, T, O, Sum.elim_inl, Sum.elim_inr, mem_insert, mem_singleton] at he
    · rcases he with rfl | rfl
      exacts [nd _ _ hab, nd _ _ hac]
    · rcases he with rfl | rfl
      exacts [nd _ _ hab, nd _ _ hcd]
    · exact he ▸ nd _ _ hab
  obtain ⟨K, D, R, hK, hD, hR, hKc, hDc, hRc, hKD, hKR, hDR, hE⟩ := h G hG
  let fK := K.equivFinOfCardEq hKc
  let fD := D.equivFinOfCardEq hDc
  let fR := R.equivFinOfCardEq hRc
  let P : Fin p ⊕ Fin s ⊕ Fin q → Finset (Sym2 (Fin n)) :=
    Sum.elim (fun i => (fK.symm i).1) (Sum.elim (fun i => (fD.symm i).1) fun i => {(fR.symm i).1})
  have hPd : Pairwise fun i j => Disjoint (P i) (P j) := by
    rintro (i | i | i) (j | j | j) hij <;> simp only [P, Sum.elim_inl, Sum.elim_inr]
    · exact hK.disj _ (fK.symm i).2 _ (fK.symm j).2 fun h =>
        hij (congrArg _ (fK.symm.injective (Subtype.ext h)))
    · exact hKD _ (fK.symm i).2 _ (fD.symm j).2
    · exact disjoint_singleton_right.2 (disjoint_right.1 (hKR _ (fK.symm i).2) (fR.symm j).2)
    · exact (hKD _ (fK.symm j).2 _ (fD.symm i).2).symm
    · exact hD.disj _ (fD.symm i).2 _ (fD.symm j).2 fun h =>
        hij (congrArg _ (congrArg _ (fD.symm.injective (Subtype.ext h))))
    · exact disjoint_singleton_right.2 (disjoint_right.1 (hDR _ (fD.symm i).2) (fR.symm j).2)
    · exact disjoint_singleton_left.2 (disjoint_right.1 (hKR _ (fK.symm j).2) (fR.symm i).2)
    · exact disjoint_singleton_left.2 (disjoint_right.1 (hDR _ (fD.symm j).2) (fR.symm i).2)
    · rw [disjoint_singleton]
      exact fun h => hij (congrArg _ (congrArg _ (fR.symm.injective (Subtype.ext h))))
  refine ⟨P ∘ ι, ?_, fun i j hij => hPd (ι.injective.ne hij), fun i => ?_⟩
  · ext e
    simp only [mem_biUnion, mem_univ, true_and, Function.comp_apply]
    rw [← ι.surjective.exists (p := fun x => e ∈ P x)]
    conv_rhs => rw [hE]
    simp only [mem_union, mem_biUnion, id, Sum.exists, P, Sum.elim_inl, Sum.elim_inr,
      mem_singleton, or_assoc]
    refine or_congr ?_ (or_congr ?_ ?_)
    · exact ⟨fun ⟨i, hi⟩ => ⟨_, (fK.symm i).2, hi⟩,
        fun ⟨x, hx, he⟩ => ⟨fK ⟨x, hx⟩, by simpa using he⟩⟩
    · exact ⟨fun ⟨i, hi⟩ => ⟨_, (fD.symm i).2, hi⟩,
        fun ⟨x, hx, he⟩ => ⟨fD ⟨x, hx⟩, by simpa using he⟩⟩
    · exact ⟨fun ⟨i, hi⟩ => hi ▸ (fR.symm i).2, fun he => ⟨fR ⟨e, he⟩, by simp⟩⟩
  · simp only [Function.comp_apply]
    rcases ι i with x | x | x <;> simp only [P, H, Sum.elim_inl, Sum.elim_inr]
    · exact (hK.shape _ (fK.symm x).2).iso hC
    · exact (hD.shape _ (fD.symm x).2).iso hT
    · have : IsSingle {(fR.symm x).1} := by
        have he : (fR.symm x).1 ∈ edges G := hR (fR.symm x).2
        generalize (fR.symm x).1 = e at he
        induction e using Sym2.ind with
        | _ u v => exact ⟨u, v, G.ne_of_adj (mem_edges.1 he), rfl⟩
      exact this.iso hO

/-- Paths and single edges alone. -/
theorem hasParts_of_packing {E : Finset (Sym2 (Fin n))} {K : Finset (Finset (Sym2 (Fin n)))}
    (hK : Packing IsCherry E K) {p : ℕ} (hp : p ≤ K.card) :
    HasParts E p 0 (E.card - 2 * p) := by
  obtain ⟨K', hsub, hc⟩ := exists_subset_card_eq hp
  have h := hK.mono hsub
  have e := h.card_left fun c hc => IsCherry.card hc
  refine ⟨K', ∅, left E K', h, Packing.empty, sdiff_subset, hc, card_empty, by omega, by simp,
    fun c hc => ?_, by simp, ?_⟩
  · exact disjoint_left.2 fun x hx hl => (mem_left.1 hl).2 c hc hx
  · rw [biUnion_empty, union_empty, left, union_sdiff_of_subset h.biUnion_sub]

/-- The number of edges at a vertex. -/
def deg (R : Finset (Sym2 (Fin n))) (v : Fin n) : ℕ := (R.filter (v ∈ ·)).card

/-- Two vertices share at most one edge. -/
theorem deg_le (R : Finset (Sym2 (Fin n))) {v x : Fin n} (hx : x ≠ v) :
    deg R x + deg R v ≤ R.card + 1 := by
  have h1 : (R.filter (x ∈ ·)) ∩ (R.filter (v ∈ ·)) ⊆ {s(x, v)} := by
    intro e he
    rw [mem_inter, mem_filter, mem_filter] at he
    exact mem_singleton.2 ((Sym2.mem_and_mem_iff hx).1 ⟨he.1.2, he.2.2⟩)
  have h2 := card_union_add_card_inter (R.filter (x ∈ ·)) (R.filter (v ∈ ·))
  have h3 := card_le_card h1
  have h4 := card_le_card (union_subset (filter_subset (x ∈ ·) R) (filter_subset (v ∈ ·) R))
  rw [card_singleton] at h3
  unfold deg
  omega

/-- A largest packing has at least `(n − 1 − oddMax n) / 2` paths when `n − 1 ≤ |E|`. -/
theorem exists_paths (hn : 20 ≤ n) {E : Finset (Sym2 (Fin n))} (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hm : n - 1 ≤ E.card) :
    ∃ K, Packing IsCherry E K ∧ K.card = (n - 1 - oddMax n) / 2 := by
  obtain ⟨E₀, h0, hc⟩ := exists_subset_card_eq hm
  obtain ⟨K, hK, hmax⟩ := exists_maxPacking IsCherry E₀
  have hl := card_left_le hn (fun e he => hE e (h0 he)) hc hK hmax
  have e := hK.card_left fun c hc => IsCherry.card hc
  obtain ⟨_, _, hodd, _⟩ := oddMax_spec hn
  obtain ⟨K', hsub, hc'⟩ := exists_subset_card_eq
    (show (n - 1 - oddMax n) / 2 ≤ K.card by omega)
  have h := hK.mono hsub
  exact ⟨K', ⟨fun c hc => (h.sub c hc).trans h0, h.shape, h.disj⟩, hc'⟩

/-- Choose the paths so that the edges outside them have small degrees. -/
theorem exists_paths_bounded (hn : 20 ≤ n) {E : Finset (Sym2 (Fin n))}
    (hE : ∀ e ∈ E, ¬ e.IsDiag) {s : ℕ} (hs : s + 2 ≤ oddMax n) (hm : E.card = n - 1 + s) :
    ∃ K, Packing IsCherry E K ∧ K.card = (n - 1 - oddMax n) / 2 ∧
      ∀ v, deg (left E K) v ≤ oddMax n := by
  classical
  obtain ⟨_, _, hodd, hjn⟩ := oddMax_spec hn
  set j := oddMax n with hj
  set p := (n - 1 - j) / 2 with hp
  obtain ⟨K₀, hK₀, hc₀⟩ := exists_paths hn hE (by omega)
  let exc (K : Finset (Finset (Sym2 (Fin n)))) : ℕ := ∑ v, (deg (left E K) v - j)
  obtain ⟨K, hKm, hmin⟩ := exists_min_image
    (E.powerset.powerset.filter fun K => Packing IsCherry E K ∧ K.card = p) exc
    ⟨K₀, mem_filter.2 ⟨mem_powerset.2 fun c hc => mem_powerset.2 (hK₀.sub c hc), hK₀, hc₀⟩⟩
  obtain ⟨hK, hKc⟩ := (mem_filter.1 hKm).2
  refine ⟨K, hK, hKc, fun v => ?_⟩
  by_contra hv
  rw [not_le] at hv
  set R := left E K with hR
  have hRc : R.card = j + s := by
    have := hK.card_left fun c hc => IsCherry.card hc
    rw [← hR] at this
    omega
  -- some path has at most one edge at `v`
  have hdegE : deg E v ≤ n - 1 := by
    rw [← card_star v]
    exact card_le_card fun e he => mem_star.2 ⟨(mem_filter.1 he).2, hE e (mem_filter.1 he).1⟩
  obtain ⟨c, hcK, hc1⟩ : ∃ c ∈ K, deg c v ≤ 1 := by
    by_contra hall
    have h2 : ∀ c ∈ K, 2 ≤ deg c v := fun c hc => by
      by_contra h
      exact hall ⟨c, hc, by omega⟩
    have hsum := card_nsmul_le_sum K (fun c => deg c v) 2 h2
    have hdisj : (K : Set (Finset (Sym2 (Fin n)))).PairwiseDisjoint
        fun c => c.filter (v ∈ ·) := fun a ha b hb hab =>
      (hK.disj a ha b hb hab).mono (filter_subset _ _) (filter_subset _ _)
    have hun : K.biUnion (fun c => c.filter (v ∈ ·)) ∪ R.filter (v ∈ ·) ⊆ E.filter (v ∈ ·) := by
      refine union_subset (biUnion_subset.2 fun c hc => filter_subset_filter _ (hK.sub c hc))
        (filter_subset_filter _ sdiff_subset)
    have hd : Disjoint (K.biUnion fun c => c.filter (v ∈ ·)) (R.filter (v ∈ ·)) := by
      rw [disjoint_biUnion_left]
      intro c hc
      exact disjoint_left.2 fun x hx hr =>
        (mem_left.1 (mem_filter.1 hr).1).2 c hc (mem_filter.1 hx).1
    have := card_le_card hun
    rw [card_union_of_disjoint hd, card_biUnion hdisj] at this
    unfold deg at hsum hv hdegE
    rw [smul_eq_mul] at hsum
    omega
  obtain ⟨f, hf, g, hg, hfg⟩ := one_lt_card.1 (show 1 < (R.filter (v ∈ ·)).card by
    unfold deg at hv; omega)
  rw [mem_filter] at hf hg
  have hfE := (mem_left.1 hf.1).1
  have hgE := (mem_left.1 hg.1).1
  have hd : IsCherry {f, g} := isCherry_pair (hE _ hfE) (hE _ hgE) hfg hf.2 hg.2
  obtain ⟨hK', hKc'⟩ := hK.exchange hcK (d := {f, g})
    (insert_subset hfE (singleton_subset_iff.2 hgE)) hd
    (fun a ha _ => by
      rw [disjoint_insert_left, disjoint_singleton_left]
      exact ⟨(mem_left.1 hf.1).2 a ha, (mem_left.1 hg.1).2 a ha⟩)
    (insert_nonempty _ _)
  set K' := insert {f, g} (K.erase c) with hK'def
  -- the new left over edges
  have hnew : left E K' ⊆ (R \ {f, g}) ∪ c := by
    intro x hx
    obtain ⟨hxE, hx'⟩ := mem_left.1 hx
    rw [mem_union, mem_sdiff]
    by_cases hxc : x ∈ c
    · exact Or.inr hxc
    refine Or.inl ⟨mem_left.2 ⟨hxE, fun a ha hxa => ?_⟩, hx' _ (mem_insert_self _ _)⟩
    exact hx' a (mem_insert_of_mem (mem_erase.2 ⟨fun h => hxc (h ▸ hxa), ha⟩)) hxa
  have hdeg : ∀ x, deg (left E K') x ≤ deg (R \ {f, g}) x + deg c x := by
    intro x
    refine (card_le_card (filter_subset_filter _ hnew)).trans ?_
    rw [filter_union]
    exact card_union_le _ _
  have hc2 : c.card = 2 := (hK.shape c hcK).card
  have hdv : deg (R \ {f, g}) v + 2 = deg R v := by
    have hsub : {f, g} ⊆ R.filter (v ∈ ·) := by
      refine insert_subset (mem_filter.2 hf) (singleton_subset_iff.2 (mem_filter.2 hg))
    have : (R \ {f, g}).filter (v ∈ ·) = R.filter (v ∈ ·) \ {f, g} := by
      ext x
      simp only [mem_filter, mem_sdiff]
      tauto
    unfold deg
    rw [this, ← card_pair hfg, card_sdiff_add_card_eq_card hsub]
  have hlt : exc K' < exc K := by
    refine sum_lt_sum (fun x _ => ?_) ⟨v, mem_univ _, ?_⟩
    · show deg (left E K') x - j ≤ deg R x - j
      by_cases hx : x = v
      · subst hx
        have := hdeg x
        omega
      · have h1 := deg_le R hx
        have h2 := hdeg x
        have h3 : deg (R \ {f, g}) x ≤ deg R x :=
          card_le_card (filter_subset_filter _ sdiff_subset)
        have h4 : deg c x ≤ 2 := hc2 ▸ card_filter_le _ _
        omega
    · show deg (left E K') v - j < deg R v - j
      have := hdeg v
      omega
  have := hmin K' (mem_filter.2 ⟨mem_powerset.2 fun a ha => mem_powerset.2 (hK'.sub a ha), hK',
    hKc'.trans hKc⟩)
  omega

/-- Two edges without a common vertex form a pair. -/
theorem isTwo_pair {e f : Sym2 (Fin n)} (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
    (h : ∀ v, v ∈ e → v ∉ f) : IsTwo {e, f} := by
  induction e using Sym2.ind with
  | _ a b =>
    induction f using Sym2.ind with
    | _ c d =>
      refine ⟨a, b, c, d, ?_, rfl⟩
      have h1 := h a (Sym2.mem_mk_left _ _)
      have h2 := h b (Sym2.mem_mk_right _ _)
      rw [Sym2.mem_iff, not_or] at h1 h2
      rw [Sym2.mk_isDiag_iff] at he hf
      simp [he, hf, h1.1, h1.2, h2.1, h2.2]

/-- Four or more edges which pairwise meet have a common vertex. -/
theorem exists_common_vertex {U : Finset (Sym2 (Fin n))} (hU : ∀ e ∈ U, ¬ e.IsDiag)
    (h4 : 4 ≤ U.card) (hmeet : ∀ e ∈ U, ∀ f ∈ U, ∃ v, v ∈ e ∧ v ∈ f) :
    ∃ v, ∀ e ∈ U, v ∈ e := by
  classical
  obtain ⟨e₁, h1, e₂, h2, h12⟩ := one_lt_card.1 (show 1 < U.card by omega)
  obtain ⟨a, ha1, ha2⟩ := hmeet e₁ h1 e₂ h2
  refine ⟨a, fun e3 h3 => ?_⟩
  by_contra ha3
  obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 ha1
  obtain ⟨c, rfl⟩ := Sym2.mem_iff_exists.1 ha2
  have hbc : b ≠ c := fun h => h12 (h ▸ rfl)
  have hab : a ≠ b := fun h => hU _ h1 (Sym2.mk_isDiag_iff.2 h)
  have hac : a ≠ c := fun h => hU _ h2 (Sym2.mk_isDiag_iff.2 h)
  -- an edge missing `a` and meeting both is `bc`
  have third : ∀ e ∈ U, a ∉ e → e = s(b, c) := by
    intro e he hae
    obtain ⟨x, hx, hx1⟩ := hmeet e he _ h1
    obtain ⟨y, hy, hy2⟩ := hmeet e he _ h2
    have hxb : x = b := (Sym2.mem_iff.1 hx1).resolve_left fun h => hae (h ▸ hx)
    have hyc : y = c := (Sym2.mem_iff.1 hy2).resolve_left fun h => hae (h ▸ hy)
    subst hxb hyc
    exact (Sym2.mem_and_mem_iff hbc).1 ⟨hx, hy⟩
  have e3eq := third e3 h3 ha3
  have : U ⊆ {s(a, b), s(a, c), s(b, c)} := by
    intro e he
    rw [mem_insert, mem_insert, mem_singleton]
    by_cases hae : a ∈ e
    · obtain ⟨x, hx, hx3⟩ := hmeet e he _ h3
      rw [e3eq, Sym2.mem_iff] at hx3
      rcases hx3 with rfl | rfl
      · exact Or.inl ((Sym2.mem_and_mem_iff hab).1 ⟨hae, hx⟩)
      · exact Or.inr (Or.inl ((Sym2.mem_and_mem_iff hac).1 ⟨hae, hx⟩))
    · exact Or.inr (Or.inr (third e he hae))
  have := (card_le_card this).trans card_le_three
  omega

/-- Edges with bounded degrees contain `s` disjoint pairs of disjoint edges. -/
theorem exists_pairs {R : Finset (Sym2 (Fin n))} (hR : ∀ e ∈ R, ¬ e.IsDiag) {j s : ℕ}
    (hs : s + 2 ≤ j) (hRc : R.card = j + s) (hdeg : ∀ v, deg R v ≤ j) :
    ∃ D, Packing IsTwo R D ∧ D.card = s := by
  classical
  obtain ⟨D, hD, hmax⟩ := exists_maxPacking IsTwo R
  by_cases hle : s ≤ D.card
  · obtain ⟨D', hsub, hc⟩ := exists_subset_card_eq hle
    exact ⟨D', hD.mono hsub, hc⟩
  exfalso
  rw [not_le] at hle
  set U := left R D with hU
  have hUc : U.card + 2 * D.card = j + s := by
    rw [hU, hD.card_left fun c hc => IsTwo.card hc, hRc]
  have hUR : ∀ e ∈ U, e ∈ R := fun e he => (mem_left.1 he).1
  have hUD : ∀ e ∈ U, ∀ d ∈ D, e ∉ d := fun e he => (mem_left.1 he).2
  have disjU : ∀ e ∈ U, ∀ d ∈ D, Disjoint {e} d := fun e he d hd =>
    disjoint_singleton_left.2 (hUD e he d hd)
  have hmeet : ∀ e ∈ U, ∀ f ∈ U, ∃ v, v ∈ e ∧ v ∈ f := by
    intro e he f hf
    by_contra h
    have h' : ∀ v, v ∈ e → v ∉ f := fun v h1 h2 => h ⟨v, h1, h2⟩
    have hpair := isTwo_pair (hR _ (hUR _ he)) (hR _ (hUR _ hf)) h'
    have hnew : {e, f} ∉ D := fun hm => hUD e he _ hm (mem_insert_self _ _)
    have := hmax _ (hD.insert (c := {e, f})
      (insert_subset (hUR _ he) (singleton_subset_iff.2 (hUR _ hf))) hpair
      fun d hd => by
        rw [disjoint_insert_left, disjoint_singleton_left]
        exact ⟨hUD e he d hd, hUD f hf d hd⟩)
    rw [card_insert_of_notMem hnew] at this
    omega
  obtain ⟨v, hv⟩ := exists_common_vertex (fun e he => hR _ (hUR e he)) (by omega) hmeet
  -- every pair has an edge through `v`
  have hthrough : ∀ d ∈ D, ∃ g ∈ d, v ∈ g := by
    intro d hd
    by_contra hnone
    have htwo := hD.shape d hd
    obtain ⟨g₁, g₂, hg, rfl⟩ := card_eq_two.1 htwo.card
    have hg1 : v ∉ g₁ := fun h => hnone ⟨g₁, mem_insert_self _ _, h⟩
    have hg2 : v ∉ g₂ := fun h =>
      hnone ⟨g₂, mem_insert_of_mem (mem_singleton_self _), h⟩
    have hg1R : g₁ ∈ R := hD.sub _ hd (mem_insert_self _ _)
    have hg2R : g₂ ∈ R := hD.sub _ hd (mem_insert_of_mem (mem_singleton_self _))
    have far : ∀ g : Sym2 (Fin n), v ∉ g →
        2 ≤ (U.filter fun f => ∀ x, x ∈ f → x ∉ g).card := by
      intro g hvg
      have hsmall : (U.filter fun f => ¬ ∀ x, x ∈ f → x ∉ g).card ≤ 2 := by
        induction g using Sym2.ind with
        | _ x y =>
          refine (card_le_card (t := {s(v, x), s(v, y)}) fun f hf => ?_).trans card_le_two
          obtain ⟨hfU, hf⟩ := mem_filter.1 hf
          obtain ⟨z, hz⟩ := not_forall.1 hf
          obtain ⟨hzf, hzg⟩ := Classical.not_imp.1 hz
          rw [not_not, Sym2.mem_iff] at hzg
          rw [Sym2.mem_iff, not_or] at hvg
          rw [mem_insert, mem_singleton]
          rcases hzg with rfl | rfl
          · exact Or.inl ((Sym2.mem_and_mem_iff hvg.1).1 ⟨hv f hfU, hzf⟩)
          · exact Or.inr ((Sym2.mem_and_mem_iff hvg.2).1 ⟨hv f hfU, hzf⟩)
      have := card_filter_add_card_filter_not (s := U) (p := fun f => ∀ x, x ∈ f → x ∉ g)
      omega
    obtain ⟨f₁, hf1⟩ := card_pos.1 (show 0 < (U.filter fun f => ∀ x, x ∈ f → x ∉ g₁).card by
      have := far g₁ hg1; omega)
    obtain ⟨f₂, hf2, hne⟩ := exists_mem_ne
      (show 1 < (U.filter fun f => ∀ x, x ∈ f → x ∉ g₂).card by have := far g₂ hg2; omega) f₁
    obtain ⟨hf1U, hf1g⟩ := mem_filter.1 hf1
    obtain ⟨hf2U, hf2g⟩ := mem_filter.1 hf2
    have p1 := isTwo_pair (hR _ (hUR _ hf1U)) (hR _ hg1R) hf1g
    have p2 := isTwo_pair (hR _ (hUR _ hf2U)) (hR _ hg2R) hf2g
    have hfg : ∀ f ∈ U, f ≠ g₁ ∧ f ≠ g₂ := fun f hf =>
      ⟨fun h => hUD f hf _ hd (h ▸ mem_insert_self _ _),
       fun h => hUD f hf _ hd (h ▸ mem_insert_of_mem (mem_singleton_self _))⟩
    set D₀ := D.erase {g₁, g₂} with hD₀
    have hg_free : ∀ a ∈ D₀, g₁ ∉ a ∧ g₂ ∉ a := by
      intro a ha
      have := hD.disj _ hd a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm
      exact ⟨disjoint_left.1 this (mem_insert_self _ _),
        disjoint_left.1 this (mem_insert_of_mem (mem_singleton_self _))⟩
    have step1 : Packing IsTwo R (insert {f₂, g₂} D₀) := by
      refine (hD.mono (erase_subset _ _)).insert
        (insert_subset (hUR _ hf2U) (singleton_subset_iff.2 hg2R)) p2 fun a ha => ?_
      rw [disjoint_insert_left, disjoint_singleton_left]
      exact ⟨hUD _ hf2U a (mem_of_mem_erase ha), (hg_free a ha).2⟩
    have step2 : Packing IsTwo R (insert {f₁, g₁} (insert {f₂, g₂} D₀)) := by
      refine step1.insert (insert_subset (hUR _ hf1U) (singleton_subset_iff.2 hg1R)) p1
        fun a ha => ?_
      rw [disjoint_insert_left, disjoint_singleton_left]
      rcases mem_insert.1 ha with rfl | ha
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨⟨hne.symm, (hfg f₁ hf1U).2⟩, (hfg f₂ hf2U).1.symm, hg⟩
      · exact ⟨hUD _ hf1U a (mem_of_mem_erase ha), (hg_free a ha).1⟩
    have n2 : {f₂, g₂} ∉ D₀ := fun hm =>
      hUD f₂ hf2U _ (mem_of_mem_erase hm) (mem_insert_self _ _)
    have n1 : {f₁, g₁} ∉ insert {f₂, g₂} D₀ := by
      rw [mem_insert, not_or]
      refine ⟨fun h => ?_, fun hm => hUD f₁ hf1U _ (mem_of_mem_erase hm) (mem_insert_self _ _)⟩
      have : f₁ ∈ ({f₂, g₂} : Finset _) := h ▸ mem_insert_self _ _
      rcases mem_insert.1 this with h' | h'
      · exact hne h'.symm
      · exact (hfg f₁ hf1U).2 (mem_singleton.1 h')
    have := hmax _ step2
    rw [card_insert_of_notMem n1, card_insert_of_notMem n2, hD₀, add_assoc,
      show (1 : ℕ) + 1 = 2 from rfl] at this
    have := card_erase_add_one hd
    omega
  -- count the edges at `v`
  have : Nonempty (Sym2 (Fin n)) := ⟨(card_pos.1 (by omega : 0 < U.card)).choose⟩
  choose! g hgd hgv using hthrough
  have himg : (D.image g).card = D.card := by
    refine card_image_of_injOn fun a ha b hb hab => ?_
    by_contra h
    exact disjoint_left.1 (hD.disj a ha b hb h) (hgd a ha) (hab ▸ hgd b hb)
  have hsub : U ∪ D.image g ⊆ R.filter (v ∈ ·) := by
    refine union_subset (fun e he => mem_filter.2 ⟨hUR e he, hv e he⟩) fun e he => ?_
    obtain ⟨d, hd, rfl⟩ := mem_image.1 he
    exact mem_filter.2 ⟨hD.sub d hd (hgd d hd), hgv d hd⟩
  have hdisj : Disjoint U (D.image g) := by
    rw [disjoint_left]
    intro e he hm
    obtain ⟨d, hd, rfl⟩ := mem_image.1 hm
    exact hUD _ he d hd (hgd d hd)
  have := card_le_card hsub
  rw [card_union_of_disjoint hdisj, himg] at this
  have := hdeg v
  unfold deg at this
  omega

/-- All graphs with `m ≤ n − 1` edges split into one list of at most `familyValue n` parts. -/
theorem upper_small (hn : 20 ≤ n) {m : ℕ} (hm : m ≤ n - 1) :
    ∃ r ∈ commonPieceCounts (graphsWithEdges n m), r ≤ familyValue n := by
  have hv := familyValue_eq hn
  set p := m - familyValue n with hp
  refine ⟨p + (0 + (m - 2 * p)), mem_of_hasParts (by omega) fun G hG => ?_, ?_⟩
  · have hc : (edges G).card = m := (card_edges G).trans hG
    obtain ⟨K, hK, hmax⟩ := exists_maxPacking IsCherry (edges G)
    have h := card_left_le_of_le hn (loopless G) (hc.le.trans hm) hK hmax
    have e := hK.card_left fun c hc => IsCherry.card hc
    exact hc ▸ hasParts_of_packing hK (p := p) (by omega)
  · have : m ≤ 2 * familyValue n := by
      obtain ⟨_, _, _, _⟩ := oddMax_spec hn
      omega
    omega

/-- The same for `n − 1 + s` edges with `s + 2 ≤ oddMax n`. -/
theorem upper_large (hn : 20 ≤ n) {s : ℕ} (hs : s + 2 ≤ oddMax n) :
    familyValue n ∈ commonPieceCounts (graphsWithEdges n (n - 1 + s)) := by
  have hv := familyValue_eq hn
  obtain ⟨_, _, hodd, hjn⟩ := oddMax_spec hn
  set p := (n - 1 - oddMax n) / 2 with hp
  have : p + (s + (oddMax n - s)) = familyValue n := by omega
  rw [← this]
  refine mem_of_hasParts (by omega) fun G hG => ?_
  have hc : (edges G).card = n - 1 + s := (card_edges G).trans hG
  obtain ⟨K, hK, hKc, hdeg⟩ := exists_paths_bounded hn (loopless G) hs hc
  set R := left (edges G) K with hR
  have hRc : R.card = oddMax n + s := by
    have := hK.card_left fun c hc => IsCherry.card hc
    rw [← hR] at this
    omega
  have hRE : R ⊆ edges G := sdiff_subset
  obtain ⟨D, hD, hDc⟩ := exists_pairs (fun e he => loopless G e (hRE he)) hs hRc hdeg
  have e := hD.card_left fun c hc => IsTwo.card hc
  refine ⟨K, D, left R D, hK, ⟨fun c hc => (hD.sub c hc).trans hRE, hD.shape, hD.disj⟩,
    sdiff_subset.trans hRE, hKc, hDc, by omega, fun c hc d hd => ?_, fun c hc => ?_,
    fun d hd => ?_, ?_⟩
  · exact disjoint_left.2 fun x hx hxd => (mem_left.1 (hD.sub d hd hxd)).2 c hc hx
  · exact disjoint_left.2 fun x hx hl => (mem_left.1 (mem_left.1 hl).1).2 c hc hx
  · exact disjoint_left.2 fun x hx hl => (mem_left.1 hl).2 d hd hx
  · rw [union_assoc, left, union_sdiff_of_subset hD.biUnion_sub, hR, left,
      union_sdiff_of_subset hK.biUnion_sub]

/-- For `m ≤ n − 1 + oddMax n − 2` edges the whole family needs at most `familyValue n`
parts. -/
theorem upper_bound (hn : 20 ≤ n) {m : ℕ} (hm : m + 2 ≤ n - 1 + oddMax n) :
    ∃ r ∈ commonPieceCounts (graphsWithEdges n m), r ≤ familyValue n := by
  rcases le_or_gt m (n - 1) with h | h
  · exact upper_small hn h
  · obtain ⟨s, rfl⟩ : ∃ s, m = n - 1 + s := ⟨m - (n - 1), by omega⟩
    exact ⟨_, upper_large hn (by omega), le_rfl⟩

end UlamDecompositions
