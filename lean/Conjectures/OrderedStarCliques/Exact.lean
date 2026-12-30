import Conjectures.OrderedStarCliques.Deficit

/-!
# The exact bound (Theorem 1)
-/

namespace OrderedStarCliques

open Finset

section defs
variable {V ι : Type*}

/-- The ordered pattern: a list `w` of `q + 1` vertices and distinct colors `c` such that the
`i`-th vertex is joined to all later ones in the graph of color `c i`. The layers may overlap. -/
def HasOrderedPattern (q : ℕ) (G : ι → SimpleGraph V) : Prop :=
  ∃ (w : Fin (q + 1) → V) (c : Fin q → ι), Function.Injective w ∧ Function.Injective c ∧
    ∀ (i : Fin q) (j : Fin (q + 1)), i.castSucc < j → (G (c i)).Adj (w i.castSucc) (w j)

/-- The source's forbidden configuration: a clique on `q + 1` vertices whose pairs are colored,
each by a layer containing it, with exactly `q` colors, so that the pairs of each color form a
star (all of them contain one vertex). -/
def HasStarColoredClique (q : ℕ) (G : ι → SimpleGraph V) : Prop :=
  ∃ (K : Finset V) (χ : Sym2 V → ι), K.card = q + 1 ∧
    (∀ x ∈ K, ∀ y ∈ K, x ≠ y → (G (χ s(x, y))).Adj x y) ∧
    {c | ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ χ s(x, y) = c}.ncard = q ∧
    ∀ c, (∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧ χ s(x, y) = c) →
      ∃ v ∈ K, ∀ x ∈ K, ∀ y ∈ K, x ≠ y → χ s(x, y) = c → v = x ∨ v = y

/-- The total number of edges of the layers. -/
noncomputable def totalEdges [Fintype ι] (G : ι → SimpleGraph V) : ℕ := ∑ i, (G i).edgeSet.ncard

open scoped Classical in
/-- The palette of a pair. -/
noncomputable def pal [Fintype ι] (G : ι → SimpleGraph V) (x y : V) : Finset ι :=
  univ.filter fun i => (G i).Adj x y

theorem mem_pal [Fintype ι] {G : ι → SimpleGraph V} {x y : V} {i : ι} :
    i ∈ pal G x y ↔ (G i).Adj x y := by simp [pal]

theorem pal_comm [Fintype ι] (G : ι → SimpleGraph V) (x y : V) : pal G x y = pal G y x := by
  ext i; simp [mem_pal, SimpleGraph.adj_comm]

theorem pal_self [Fintype ι] (G : ι → SimpleGraph V) (x : V) : pal G x x = ∅ := by
  ext i; simp [mem_pal]

/-- The inductive and the explicit forms of the pattern agree. -/
theorem hasOrderedPattern_iff [Fintype ι] [DecidableEq V] [DecidableEq ι] {q : ℕ}
    {G : ι → SimpleGraph V} : HasOrderedPattern q G ↔ ¬ PatFree q (pal G) := by
  unfold PatFree
  push Not
  constructor
  · rintro ⟨w, c, hw, hc, h⟩
    refine ⟨_, _, Realize.of_fun q w c hw hc (fun i j hij => mem_pal.2 (h i j hij)), ?_⟩
    rw [card_image_of_injective _ hw]; simp
  · rintro ⟨S, Γ, h, hS⟩
    obtain ⟨w, c, hw, hc, -, -, ha⟩ := h.exists_fun q (by have := h.card_eq; omega)
    exact ⟨w, c, hw, hc, fun i j hij => mem_pal.1 (ha i j hij)⟩

/-- Ordered stars are a coloring of the clique in which every color class is a star. -/
theorem HasOrderedPattern.hasStarColoredClique {q : ℕ} (hq : 1 ≤ q) {G : ι → SimpleGraph V}
    (h : HasOrderedPattern q G) : HasStarColoredClique q G := by
  classical
  obtain ⟨w, c, hw, hc, h⟩ := h
  let ix : V → Fin (q + 1) := Function.invFun w
  have hix : ∀ i, ix (w i) = i := Function.leftInverse_invFun hw
  let col : V → V → ι := fun x y =>
    if hh : (min (ix x) (ix y)).val < q then c ⟨_, hh⟩ else c ⟨0, hq⟩
  have hsymm : ∀ x y, col x y = col y x := fun x y => by simp only [col, min_comm]
  let χ : Sym2 V → ι := Sym2.lift ⟨col, hsymm⟩
  have hχ : ∀ i j : Fin (q + 1), (hij : i < j) →
      χ s(w i, w j) = c ⟨i, by have := j.2; have : i.val < j.val := hij; omega⟩ := by
    intro i j hij
    have h1 : i.val < q := by have := j.2; have : i.val < j.val := hij; omega
    simp only [χ, Sym2.lift_mk, col, hix, min_eq_left hij.le, h1, dite_eq_left]
  have hpair : ∀ x ∈ univ.image w, ∀ y ∈ univ.image w, x ≠ y → ∃ i j : Fin (q + 1), ∃ _ : i < j,
      s(x, y) = s(w i, w j) := by
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    rcases lt_trichotomy i j with h | h | h
    · exact ⟨i, j, h, rfl⟩
    · exact absurd (by rw [h]) hxy
    · exact ⟨j, i, h, Sym2.eq_swap⟩
  refine ⟨univ.image w, χ, by rw [card_image_of_injective _ hw]; simp, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, j, hij, he⟩ := hpair x hx y hy hxy
    rw [← SimpleGraph.mem_edgeSet, he, SimpleGraph.mem_edgeSet, hχ i j hij]
    exact h ⟨i, _⟩ j hij
  · have : {c' | ∃ x ∈ univ.image w, ∃ y ∈ univ.image w, x ≠ y ∧ χ s(x, y) = c'} = Set.range c := by
      ext c'
      constructor
      · rintro ⟨x, hx, y, hy, hxy, rfl⟩
        obtain ⟨i, j, hij, he⟩ := hpair x hx y hy hxy
        rw [he, hχ i j hij]; exact ⟨_, rfl⟩
      · rintro ⟨i, rfl⟩
        have hl : i.castSucc < Fin.last q := Fin.castSucc_lt_last i
        exact ⟨w i.castSucc, by simp, w (Fin.last q), by simp, fun h => hl.ne (hw h), hχ _ _ hl⟩
    rw [this, ← Set.image_univ, Set.ncard_image_of_injective _ hc, Set.ncard_univ]; simp
  · rintro c' ⟨x, hx, y, hy, hxy, hc'⟩
    obtain ⟨i, j, hij, he⟩ := hpair x hx y hy hxy
    refine ⟨w i, by simp, fun x' hx' y' hy' hxy' hc'' => ?_⟩
    obtain ⟨i', j', hij', he'⟩ := hpair x' hx' y' hy' hxy'
    rw [← hc', he, he', hχ i j hij, hχ i' j' hij'] at hc''
    have hii : i' = i := by
      have := congrArg Fin.val (hc hc''); exact Fin.ext this
    have : w i ∈ s(x', y') := by rw [he', hii]; simp
    simpa using this

/-- A layer system all of whose union is `K_{q+1}`-free has no star-colored clique. -/
theorem not_hasStarColoredClique_of_cliqueFree {q : ℕ} {G : ι → SimpleGraph V} {H : SimpleGraph V}
    (hG : ∀ i, G i ≤ H) (hH : H.CliqueFree (q + 1)) : ¬ HasStarColoredClique q G := by
  rintro ⟨K, χ, hK, h, -⟩
  exact hH K ⟨fun x hx y hy hxy => hG _ (h x hx y hy hxy), hK⟩

end defs

variable {V ι : Type*} [Fintype V] [Fintype ι]

open scoped Classical in
theorem two_mul_edges (G : SimpleGraph V) :
    2 * G.edgeSet.ncard = ∑ x, ∑ y, if G.Adj x y then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_congr rfl]
  rw [show (G.edgeSet.toFinset) = G.edgeFinset from rfl, ← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun x _ => ?_
  rw [← card_filter, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

theorem two_mul_turan {q : ℕ} (hq : 1 ≤ q) : ∀ n,
    2 * q * SimpleGraph.turanNumber n q + (n ^ 2 + phi q n) = q * n ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have h2 : 2 * q.choose 2 + q = q * q := by
    have := Nat.triangle_succ (q - 1)
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd]
    obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
    simp; ring
  by_cases h : n < q
  · have h3 : 2 * SimpleGraph.turanNumber n q + n = n * n := by
      have : 2 * n.choose 2 + n = n * n := by
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
        rcases n with _ | a
        · rfl
        · simp; ring
      rw [SimpleGraph.turanNumber_eq, Nat.mod_eq_of_lt h]; simpa using this
    rw [phi, Nat.mod_eq_of_lt h]
    obtain ⟨b, rfl⟩ : ∃ b, q = n + b := ⟨q - n, by omega⟩
    rw [show n + b - n = b by omega]
    nlinarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + q := ⟨n - q, by omega⟩
    have := ih m (by omega)
    rw [SimpleGraph.turanNumber_add, phi, Nat.add_mod_right, ← phi]
    obtain ⟨a, rfl⟩ : ∃ a, q = a + 1 := ⟨q - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith

theorem dsum_univ [DecidableEq V] [DecidableEq ι] (G : ι → SimpleGraph V) :
    dsum (pal G) univ + 2 * totalEdges G = Fintype.card ι * Fintype.card V ^ 2 := by
  classical
  have h1 : 2 * totalEdges G = ∑ x, ∑ y, (pal G x y).card := by
    rw [totalEdges, mul_sum]
    simp_rw [two_mul_edges]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [pal, card_filter]
  rw [h1, dsum, ← sum_add_distrib]
  simp_rw [← sum_add_distrib, dfc, card_compl_add_card]
  simp; ring

omit [Fintype V] [Fintype ι] in
theorem exists_injOn [Nonempty ι] (R : Finset V) (Γ : Finset ι) (h : R.card ≤ Γ.card) :
    ∃ g : V → ι, Set.InjOn g R ∧ ∀ r ∈ R, g r ∈ Γ := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := R) (β := Γ) (by simpa using h)
  refine ⟨fun v => if hv : v ∈ R then e ⟨v, hv⟩ else Classical.arbitrary ι, ?_, ?_⟩
  · intro a ha b hb hab
    have ha' : a ∈ R := ha
    have hb' : b ∈ R := hb
    simp only [ha', hb', dite_eq_left] at hab
    simpa using e.injective (Subtype.ext hab)
  · intro r hr; simp only [hr, dite_eq_left]; exact (e _).2

/-- In the equality case all layers lie in one `K_{q+1}`-free graph. -/
theorem exists_common_cliqueFree {q : ℕ} (hq : 1 ≤ q) (hqs : q ≤ Fintype.card ι)
    {G : ι → SimpleGraph V} (hG : ¬ HasOrderedPattern q G)
    (he : totalEdges G = Fintype.card ι * SimpleGraph.turanNumber (Fintype.card V) q) :
    ∃ H : SimpleGraph V, H.CliqueFree (q + 1) ∧ ∀ i, G i ≤ H := by
  classical
  by_cases hn : q ≤ Fintype.card V
  swap
  · exact ⟨⊤, SimpleGraph.cliqueFree_of_card_lt (by omega), fun i => le_top⟩
  have hfree : PatFree q (pal G) := by by_contra h; exact hG (hasOrderedPattern_iff.2 h)
  have hs := pal_comm G
  have hd := pal_self G
  have hU := dsum_univ G
  have hT := two_mul_turan hq (Fintype.card V)
  obtain ⟨h1, h2⟩ := dsum_bound hq hqs hfree hs hd _ univ card_univ
  set s := Fintype.card ι
  set n := Fintype.card V
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have h3 : s * (n ^ 2 + phi q n) = q * dsum (pal G) univ := by
    have e1 : q * dsum (pal G) univ + q * (2 * totalEdges G) = q * (s * n ^ 2) := by
      rw [← hU]; ring
    have e2 : s * (2 * q * SimpleGraph.turanNumber n q) + s * (n ^ 2 + phi q n) = s * (q * n ^ 2) := by
      rw [← hT]; ring
    rw [he] at e1
    have e3 : q * (2 * (s * SimpleGraph.turanNumber n q)) =
      s * (2 * q * SimpleGraph.turanNumber n q) := by ring
    have e4 : q * (s * n ^ 2) = s * (q * n ^ 2) := by ring
    omega
  obtain ⟨Q, -, hQ, hfull⟩ := h2 h3 hn
  have hsplit := dsum_split hs (subset_univ Q)
  have hc : (univ \ Q).card = n - q := by rw [card_sdiff_of_subset (subset_univ _), card_univ, hQ]
  obtain ⟨i1, -⟩ := dsum_bound hq hqs hfree hs hd _ (univ \ Q) hc
  have hQd := (dsum_ge hd Q).1
  have hrow : ∀ x ∈ univ \ Q, s ≤ ∑ u ∈ Q, dfc (pal G) x u := fun x hx =>
    (full_clique_deficit hq hqs hfree hs hQ hfull (mem_sdiff.1 hx).2).1
  change s * _ ≤ _ at i1
  change s * _ ≤ _ at hQd
  obtain ⟨m, hm⟩ : ∃ m, n = m + q := ⟨n - q, by omega⟩
  have hX : ∑ x ∈ univ \ Q, ∑ u ∈ Q, dfc (pal G) x u = ∑ x ∈ univ \ Q, s := by
    refine le_antisymm ?_ (sum_le_sum hrow)
    rw [sum_const, smul_eq_mul, hc]
    rw [hQ] at hQd
    rw [show n - q = m by omega] at i1 ⊢
    have hph : phi q n = phi q m := by rw [hm, phi, Nat.add_mod_right, ← phi]
    rw [hph, hm] at h3
    set X := ∑ x ∈ univ \ Q, ∑ u ∈ Q, dfc (pal G) x u
    refine Nat.le_of_mul_le_mul_left (c := 2 * q) ?_ (by omega)
    have e5 : q * (s * q) ≤ q * dsum (pal G) Q := Nat.mul_le_mul_left _ hQd
    have e6 : q * dsum (pal G) univ = q * dsum (pal G) (univ \ Q) + 2 * q * X +
      q * dsum (pal G) Q := by rw [hsplit]; ring
    have e7 : s * ((m + q) ^ 2 + phi q m) = s * (m ^ 2 + phi q m) + 2 * q * (m * s) + q * (s * q) := by
      ring
    omega
  have hstr : ∀ x, ∃ u ∈ Q, pal G x u = ∅ ∧ ∀ v ∈ Q, v ≠ u → pal G x v = univ := by
    intro x
    by_cases hx : x ∈ Q
    · exact ⟨x, hx, hd x, fun v hv hvx => hfull x hx v hv hvx.symm⟩
    · have hx' : x ∈ univ \ Q := by simp [hx]
      exact (full_clique_deficit hq hqs hfree hs hQ hfull hx).2
        ((sum_eq_sum_iff_of_le hrow).1 hX.symm x hx').symm
  choose m hmQ hm0 hm1 using hstr
  have huniv : (univ : Finset ι) ≠ ∅ := univ_nonempty.ne_empty
  have hmm : ∀ x y, x ≠ y → m x = m y → pal G x y = ∅ := by
    intro x y hxy hmxy
    by_contra hne'
    obtain ⟨c, hc⟩ := nonempty_iff_ne_empty.2 hne'
    have hnot : ∀ z, z ∉ Q.erase (m z) := by
      intro z hz
      have := hm1 z z (mem_of_mem_erase hz) (ne_of_mem_erase hz)
      rw [hd] at this; exact huniv this.symm
    obtain ⟨g, hg, hg'⟩ := exists_injOn (Q.erase (m x)) (univ.erase c) (by
      rw [card_erase_of_mem (hmQ x), card_erase_of_mem (mem_univ _), hQ, card_univ]; omega)
    have hR : Realize (pal G) {x, y} {c} := by
      have := Realize.cons (C := pal G) (x := x) (c := c) (S := {y}) (Γ := ∅) (by simpa using hxy)
        (by simp) (by simpa using hc) (.single y)
      simpa using this
    have hdis : Disjoint (Q.erase (m x)) {x, y} := by
      rw [disjoint_insert_right, disjoint_singleton_right]
      exact ⟨hnot x, hmxy ▸ hnot y⟩
    refine hfree _ _ (hR.union (Q.erase (m x)) g hg hdis ?_ ?_) ?_
    · intro r hr; simpa using (mem_erase.1 (hg' r hr)).1
    · intro r hr v hv hvr
      have hrQ := mem_of_mem_erase hr
      rcases mem_union.1 hv with h | h
      · rw [hfull r hrQ v (mem_of_mem_erase h) hvr.symm]; exact mem_univ _
      · rw [hs]
        rcases mem_insert.1 h with rfl | h
        · rw [hm1 v r hrQ (ne_of_mem_erase hr)]; exact mem_univ _
        · rw [mem_singleton.1 h, hm1 y r hrQ (hmxy ▸ ne_of_mem_erase hr)]; exact mem_univ _
    · rw [card_union_of_disjoint hdis, card_erase_of_mem (hmQ x), card_pair hxy]; omega
  let H : SimpleGraph V :=
    { Adj := fun x y => m x ≠ m y
      symm := ⟨fun x y h => h.symm⟩
      loopless := ⟨fun x h => h rfl⟩ }
  refine ⟨H, ?_, ?_⟩
  · intro K hK
    obtain ⟨x, hx, y, hy, hxy, he'⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (s := K) (t := Q) (by rw [hK.card_eq, hQ]; omega) (f := m) (fun x _ => hmQ x)
    exact hK.isClique hx hy hxy he'
  · intro i x y h hxy
    have := hmm x y h.ne hxy
    exact notMem_empty i (this ▸ mem_pal.2 h)

theorem ncard_edgeSet (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [Set.ncard_eq_toFinset_card', SimpleGraph.edgeFinset]

/-- **Theorem 1.** For `1 ≤ q ≤ s`, a system of `s` graphs without the ordered pattern has at most
`s t(n, q)` edges in total. Equality holds precisely when all layers are the same balanced
complete `q`-partite graph. -/
theorem ordered_star_bound {q : ℕ} (hq : 1 ≤ q) (hqs : q ≤ Fintype.card ι)
    {G : ι → SimpleGraph V} (hG : ¬ HasOrderedPattern q G) :
    totalEdges G ≤ Fintype.card ι * SimpleGraph.turanNumber (Fintype.card V) q ∧
    (totalEdges G = Fintype.card ι * SimpleGraph.turanNumber (Fintype.card V) q ↔
      ∃ H : SimpleGraph V, Nonempty (H ≃g SimpleGraph.turanGraph (Fintype.card V) q) ∧
        ∀ i, G i = H) := by
  classical
  have hfree : PatFree q (pal G) := by by_contra h; exact hG (hasOrderedPattern_iff.2 h)
  refine ⟨?_, fun he => ?_, ?_⟩
  · have hU := dsum_univ G
    have hT := two_mul_turan hq (Fintype.card V)
    obtain ⟨h1, -⟩ := dsum_bound hq hqs hfree (pal_comm G) (pal_self G) _ univ card_univ
    set s := Fintype.card ι
    set n := Fintype.card V
    refine Nat.le_of_mul_le_mul_left (c := 2 * q) ?_ (by omega)
    have e1 : q * dsum (pal G) univ + 2 * q * totalEdges G = q * (s * n ^ 2) := by
      rw [← hU]; ring
    have e2 : 2 * q * (s * SimpleGraph.turanNumber n q) + s * (n ^ 2 + phi q n) =
      q * (s * n ^ 2) := by
      calc _ = s * (2 * q * SimpleGraph.turanNumber n q + (n ^ 2 + phi q n)) := by ring
        _ = _ := by rw [hT]; ring
    omega
  · obtain ⟨H, hH, hGH⟩ := exists_common_cliqueFree hq hqs hG he
    have h1 := hH.card_edgeFinset_le
    have h2 : ∀ i ∈ (univ : Finset ι), (G i).edgeSet.ncard ≤
        SimpleGraph.turanNumber (Fintype.card V) q := fun i _ => by
      rw [ncard_edgeSet]
      exact (card_le_card (SimpleGraph.edgeFinset_mono (hGH i))).trans h1
    have h3 : ∑ i, (G i).edgeSet.ncard = ∑ _i : ι, SimpleGraph.turanNumber (Fintype.card V) q := by
      rw [sum_const, card_univ, smul_eq_mul]; exact he
    have h4 := (sum_eq_sum_iff_of_le h2).1 h3
    have h5 : ∀ i, G i = H := fun i => by
      have h6 := h4 i (mem_univ _)
      rw [ncard_edgeSet] at h6
      exact SimpleGraph.edgeFinset_inj.1
        (eq_of_subset_of_card_le (SimpleGraph.edgeFinset_mono (hGH i)) (by rw [h6]; exact h1))
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    refine ⟨H, ?_, h5⟩
    refine (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (by omega)).1 ⟨hH, ?_⟩
    intro H' _ hH'
    have h6 := h4 i (mem_univ _)
    rw [ncard_edgeSet] at h6
    have h7 : (G i).edgeFinset.card = H.edgeFinset.card := by
      rw [← ncard_edgeSet, ← ncard_edgeSet, h5 i]
    have h8 := hH'.card_edgeFinset_le
    rw [← h6, h7] at h8
    convert h8
  · rintro ⟨H, ⟨e⟩, hH⟩
    have : H.edgeSet.ncard = SimpleGraph.turanNumber (Fintype.card V) q := by
      rw [ncard_edgeSet, e.card_edgeFinset_eq]
    simp [totalEdges, hH, this]

omit [Fintype ι] in
/-- Copies of one Turán graph have no star-colored clique, and so no ordered pattern. -/
theorem not_hasStarColoredClique_turan {q : ℕ} (hq : 1 ≤ q) {G : ι → SimpleGraph V}
    {H : SimpleGraph V} (e : H ≃g SimpleGraph.turanGraph (Fintype.card V) q) (hG : ∀ i, G i = H) :
    ¬ HasStarColoredClique q G :=
  not_hasStarColoredClique_of_cliqueFree (fun i => (hG i).le)
    ((SimpleGraph.turanGraph_cliqueFree (by omega)).comap ⟨e.toCopy⟩)

end OrderedStarCliques
