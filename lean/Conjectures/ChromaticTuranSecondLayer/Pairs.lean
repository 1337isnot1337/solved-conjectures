import Conjectures.ChromaticTuranSecondLayer.Frame
import Conjectures.ChromaticTuranSecondLayer.Moves
import Conjectures.ChromaticTuranSecondLayer.Forest

/-!
# Minimum cost forces a forest of missing pairs

When the chromatic requirement is `r + k` and the cost has its smallest conceivable value, the
exceptional vertices form a `k`-clique and each misses exactly two members of the distinguished
clique. The missed pairs form a forest, and every adjacency of the graph obeys the rule.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

namespace Frame

variable {V : Type*} [Fintype V] {r k : ℕ} {G : SimpleGraph V} (F : Frame r G)

/-- A proper coloring by the parts and the exceptional vertices that omits a color is impossible
when `r + #exc` colors are required. -/
lemma no_short (hχ : ((r + #F.exc : ℕ) : ℕ∞) ≤ G.chromaticNumber) (col : V → Fin r ⊕ F.exc)
    (hcol : ∀ u v, G.Adj u v → col u ≠ col v) (a : Fin r ⊕ F.exc) (ha : ∀ v, col v ≠ a) :
    False := by
  let C : G.Coloring {b // b ≠ a} := SimpleGraph.Coloring.mk (fun v => ⟨col v, ha v⟩)
    fun {u v} h h' => hcol u v h (congrArg Subtype.val h')
  have h1 := C.colorable.chromaticNumber_le
  have h2 : Fintype.card {b : Fin r ⊕ F.exc // b ≠ a} = r + #F.exc - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]; simp
  rw [h2] at h1
  have h3 := hχ.trans h1
  have h4 : r + #F.exc ≤ r + #F.exc - 1 := by exact_mod_cast h3
  have h5 : 0 < Fintype.card (Fin r ⊕ F.exc) := Fintype.card_pos_iff.2 ⟨a⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at h5
  omega

lemma le_card_exc (hc : G.CliqueFree (r + 1)) (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) :
    k ≤ #F.exc := by
  let C : G.Coloring (Fin r ⊕ F.exc) := SimpleGraph.Coloring.mk
    (fun v => if h : v ∈ F.exc then Sum.inr ⟨v, h⟩ else Sum.inl (F.root v)) fun {u v} h h' => by
      by_cases hu : u ∈ F.exc <;> by_cases hv : v ∈ F.exc <;> simp [hu, hv] at h'
      · exact h.ne h'
      · exact F.indep hc hu hv h' h
  have h1 := hχ.trans C.colorable.chromaticNumber_le
  have h2 : r + k ≤ Fintype.card (Fin r ⊕ F.exc) := by exact_mod_cast h1
  simpa using h2

lemma card_exc_le_costL : #F.exc ≤ costL G F.c := by
  rw [F.costL_eq, card_eq_sum_ones]
  exact sum_le_sum fun v hv => by have := F.kdeg_exc hv; omega

lemma excess_costW {v : V} (hv : v ∈ F.exc) :
    2 * r - 3 + (r - 2 - kdeg G F.c v) ≤ (r - 1) ^ 2 - kdeg G F.c v ^ 2 := by
  have h0 := F.kdeg_exc hv
  generalize kdeg G F.c v = a at h0 ⊢
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h0
  have h1 : a + 2 + d - 1 = a + 1 + d := by omega
  have h2 : 2 * (a + 2 + d) - 3 + (a + 2 + d - 2 - a) = 2 * a + 1 + 3 * d := by omega
  rw [h1, h2, Nat.le_sub_iff_add_le (Nat.pow_le_pow_left (by omega) 2)]
  nlinarith [Nat.zero_le (d * a), Nat.le_self_pow (two_ne_zero) d]

lemma card_exc_le_costW : (2 * r - 3) * #F.exc ≤ costW G F.c := by
  rw [F.costW_eq, mul_comm, ← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun v hv => by have := F.excess_costW hv; omega

/-- There are exactly `k` exceptional vertices and each misses exactly two clique members. -/
structure Sharp (k : ℕ) : Prop where
  card_exc : #F.exc = k
  two : ∀ h ∈ F.exc, kdeg G F.c h + 2 = r

lemma sharp_of_costL (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) (h : costL G F.c ≤ k) : F.Sharp k := by
  have h1 := F.le_card_exc hc hχ
  have h2 := F.card_exc_le_costL
  refine ⟨by omega, fun v hv => ?_⟩
  by_contra hne
  have h3 := F.kdeg_exc hv
  have h4 : ∑ v ∈ F.exc, 1 < ∑ v ∈ F.exc, (r - 1 - kdeg G F.c v) :=
    sum_lt_sum (fun v hv => by have := F.kdeg_exc hv; omega) ⟨v, hv, by omega⟩
  rw [← F.costL_eq, ← card_eq_sum_ones] at h4
  omega

lemma sharp_of_costW (hr : 2 ≤ r) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) (h : costW G F.c ≤ k * (2 * r - 3)) :
    F.Sharp k := by
  have h1 := F.le_card_exc hc hχ
  have h2 := F.card_exc_le_costW.trans h
  rw [mul_comm] at h2
  have h3 := Nat.le_of_mul_le_mul_right h2 (by omega)
  refine ⟨by omega, fun v hv => ?_⟩
  by_contra hne
  have h4 := F.kdeg_exc hv
  have h5 : ∑ v ∈ F.exc, (2 * r - 3) < ∑ v ∈ F.exc, ((r - 1) ^ 2 - kdeg G F.c v ^ 2) :=
    sum_lt_sum (fun v hv => by have := F.excess_costW hv; omega)
      ⟨v, hv, by have := F.excess_costW hv; omega⟩
  rw [← F.costW_eq, sum_const, smul_eq_mul] at h5
  have h6 := Nat.mul_le_mul_right (2 * r - 3) h1
  omega

variable {F}

section Sharp

variable (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
  (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber)

include hF hc hχ

lemma exc_adj {h h' : V} (hh : h ∈ F.exc) (hh' : h' ∈ F.exc) (hne : h ≠ h') : G.Adj h h' := by
  by_contra hadj
  rw [← hF.card_exc] at hχ
  refine F.no_short hχ (fun v => if hv : v ∈ F.exc then
    (if v = h' then Sum.inr ⟨h, hh⟩ else Sum.inr ⟨v, hv⟩) else Sum.inl (F.root v)) ?_
    (Sum.inr ⟨h', hh'⟩) ?_
  · intro u v huv
    by_cases hu : u ∈ F.exc <;> by_cases hv : v ∈ F.exc
    · by_cases h1 : u = h' <;> by_cases h2 : v = h'
      · exact absurd (h1.trans h2.symm) huv.ne
      · simp only [hv, h1, h2, hh', dite_true, ite_true, ite_false, ne_eq, Sum.inr.injEq,
          Subtype.mk.injEq]
        rintro rfl; exact hadj (h1 ▸ huv).symm
      · simp only [hu, h1, h2, hh', dite_true, ite_true, ite_false, ne_eq, Sum.inr.injEq,
          Subtype.mk.injEq]
        rintro rfl; exact hadj (h2 ▸ huv)
      · simpa [hu, hv, h1, h2] using huv.ne
    · simp only [hu, hv, dite_true, dite_false]; split_ifs <;> simp
    · simp only [hu, hv, dite_true, dite_false]; split_ifs <;> simp
    · simpa [hu, hv] using fun h => F.indep hc hu hv h huv
  · intro v
    by_cases hv : v ∈ F.exc
    · by_cases h1 : v = h'
      · simpa [h1, hh'] using hne
      · simp [hv, h1]
    · simp [hv]

omit hc hχ in
lemma exists_pair {h : V} (hh : h ∈ F.exc) :
    ∃ j, j ≠ F.root h ∧ ∀ i, ¬ G.Adj h (F.c i) ↔ i = F.root h ∨ i = j := by
  obtain ⟨j, hj, hadj⟩ := F.mem_exc.1 hh
  refine ⟨j, hj, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    have h1 : univ.filter (fun i => G.Adj h (F.c i)) ⊆ ((univ.erase (F.root h)).erase j).erase i := by
      intro l hl
      have hl := (mem_filter.1 hl).2
      refine mem_erase.2 ⟨fun e => hi (e ▸ hl), mem_erase.2 ⟨fun e => hadj (e ▸ hl),
        mem_erase.2 ⟨fun e => F.root_spec h (e ▸ hl), mem_univ _⟩⟩⟩
    have h2 := card_le_card h1
    rw [card_erase_of_mem (mem_erase.2 ⟨hcon.2, mem_erase.2 ⟨hcon.1, mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.2 ⟨hj, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fin] at h2
    have h3 := hF.two h hh
    have h4 := F.kdeg_exc hh
    unfold kdeg at h3
    have h5 : 3 ≤ r := by
      have := card_le_univ ({F.root h, j, i} : Finset (Fin r))
      rw [Fintype.card_fin, card_insert_of_notMem (by simp [hj.symm, Ne.symm hcon.1]),
        card_pair (Ne.symm hcon.2)] at this
      exact this
    omega
  · rintro (rfl | rfl)
    · exact F.root_spec h
    · exact hadj

end Sharp

/-- The second clique member missed by an exceptional vertex. -/
noncomputable def oth (F : Frame r G) (h : V) : Fin r :=
  if hj : ∃ j, j ≠ F.root h ∧ ∀ i, ¬ G.Adj h (F.c i) ↔ i = F.root h ∨ i = j then hj.choose
  else F.root h

/-- The pair of parts missed by an exceptional vertex. -/
noncomputable def pr (F : Frame r G) (h : V) : Sym2 (Fin r) := s(F.root h, F.oth h)

/-- The graph of missing pairs. -/
noncomputable def pairs (F : Frame r G) : SimpleGraph (Fin r) :=
  SimpleGraph.fromEdgeSet (F.exc.image F.pr : Set (Sym2 (Fin r)))

lemma oth_spec (hF : F.Sharp k) {h : V} (hh : h ∈ F.exc) :
    F.oth h ≠ F.root h ∧ ∀ i, ¬ G.Adj h (F.c i) ↔ i ∈ F.pr h := by
  have h1 := exists_pair hF hh
  unfold pr oth
  rw [dite_eq_left h1]
  obtain ⟨h2, h3⟩ := h1.choose_spec
  exact ⟨h2, fun i => by rw [h3, Sym2.mem_iff]⟩

lemma adj_rep (hF : F.Sharp k) {h : V} (hh : h ∈ F.exc) (i : Fin r) :
    G.Adj h (F.c i) ↔ i ∉ F.pr h := by
  rw [← (F.oth_spec hF hh).2, not_not]

lemma mem_edgeSet (hF : F.Sharp k) (e : Sym2 (Fin r)) :
    e ∈ F.pairs.edgeSet ↔ ∃ h ∈ F.exc, F.pr h = e := by
  rw [pairs, SimpleGraph.edgeSet_fromEdgeSet]
  simp only [coe_image, Set.mem_sdiff, Set.mem_image, mem_coe]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  obtain ⟨a, ha, rfl⟩ := h
  simpa [pr] using (F.oth_spec hF ha).1.symm

/-- Exceptional vertices together with the representatives of the parts they do not miss. -/
lemma mixed_clique (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) {A : Finset V} (hA : A ⊆ F.exc)
    {X : Finset (Fin r)} (hX : ∀ h ∈ A, ∀ i ∈ F.pr h, i ∈ X) :
    G.IsNClique (#A + (r - #X)) (A ∪ Xᶜ.image F.c) := by
  have h1 : ∀ h ∈ A, ∀ i ∈ Xᶜ, G.Adj h (F.c i) := fun h hh i hi => by
    rw [adj_rep hF (hA hh)]; exact fun h' => mem_compl.1 hi (hX h hh i h')
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 hb with hb | hb
    · exact exc_adj hF hc hχ (hA ha) (hA hb) hab
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hb; exact h1 a ha i hi
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 ha; exact (h1 b hb i hi).symm
    · exact (F.frame.isNClique Xᶜ).1 ha hb hab
  · rw [card_union_of_disjoint, card_image_of_injective _ F.frame.injective, card_compl,
      Fintype.card_fin]
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i, -, rfl⟩ := mem_image.1 hb
    exact F.c_notMem i (hA ha)

/-- Every incident part has a vertex adjacent to all exceptional vertices. -/
lemma exists_common (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) {h : V} (hh : h ∈ F.exc) {i : Fin r}
    (_hi : i ∈ F.pr h) : ∃ x ∉ F.exc, F.root x = i ∧ ∀ h' ∈ F.exc, G.Adj x h' := by
  by_contra hcon
  push Not at hcon
  have hex : ∀ x : V, ∃ h' : F.exc, x ∉ F.exc → F.root x = i → ¬ G.Adj x h' := by
    intro x
    by_cases h1 : x ∉ F.exc ∧ F.root x = i
    · obtain ⟨h', h2, h3⟩ := hcon x h1.1 h1.2
      exact ⟨⟨h', h2⟩, fun _ _ => h3⟩
    · exact ⟨⟨h, hh⟩, fun h2 h3 => absurd ⟨h2, h3⟩ h1⟩
  choose g hg using hex
  rw [← hF.card_exc] at hχ
  set col : V → Fin r ⊕ F.exc := fun v => if hv : v ∈ F.exc then
    (if v = h then Sum.inl i else Sum.inr ⟨v, hv⟩) else
    (if F.root v = i ∧ G.Adj v h then Sum.inr (g v) else Sum.inl (F.root v)) with hcol
  have hA : ∀ v, v ∈ F.exc → v ≠ h → ∀ hv, col v = Sum.inr ⟨v, hv⟩ := fun v h1 h2 _ => by
    simp [hcol, h1, h2]
  have hB : col h = Sum.inl i := by simp [hcol, hh]
  have hC : ∀ v, v ∉ F.exc → F.root v = i → G.Adj v h → col v = Sum.inr (g v) :=
    fun v h1 h2 h3 => by simp [hcol, h1, h2, h3]
  have hD : ∀ v, v ∉ F.exc → ¬ (F.root v = i ∧ G.Adj v h) → col v = Sum.inl (F.root v) :=
    fun v h1 h2 => by simp only [hcol, h1, dite_false, h2, ite_false]
  have key : ∀ u v, G.Adj u v → u ∉ F.exc → col u ≠ col v := by
    intro u v huv hu h'
    by_cases hv : v ∈ F.exc
    · by_cases h1 : F.root u = i ∧ G.Adj u h
      · rw [hC u hu h1.1 h1.2] at h'
        by_cases h2 : v = h
        · rw [h2, hB] at h'; cases h'
        · rw [hA v hv h2 hv, Sum.inr.injEq] at h'
          have := hg u hu h1.1
          rw [h'] at this; exact this huv
      · rw [hD u hu h1] at h'
        by_cases h2 : v = h
        · rw [h2, hB, Sum.inl.injEq] at h'
          exact h1 ⟨h', h2 ▸ huv⟩
        · rw [hA v hv h2 hv] at h'; cases h'
    · refine F.indep hc hu hv ?_ huv
      by_cases h1 : F.root u = i ∧ G.Adj u h <;> by_cases h2 : F.root v = i ∧ G.Adj v h
      · rw [h1.1, h2.1]
      · rw [hC u hu h1.1 h1.2, hD v hv h2] at h'; cases h'
      · rw [hD u hu h1, hC v hv h2.1 h2.2] at h'; cases h'
      · rw [hD u hu h1, hD v hv h2, Sum.inl.injEq] at h'; exact h'
  refine F.no_short hχ col (fun u v huv => ?_) (Sum.inr ⟨h, hh⟩) fun v h' => ?_
  · by_cases hu : u ∈ F.exc
    · by_cases hv : v ∈ F.exc
      · intro h'
        by_cases h1 : u = h <;> by_cases h2 : v = h
        · exact huv.ne (h1.trans h2.symm)
        · rw [h1, hB, hA v hv h2 hv] at h'; cases h'
        · rw [h2, hB, hA u hu h1 hu] at h'; cases h'
        · rw [hA u hu h1 hu, hA v hv h2 hv, Sum.inr.injEq, Subtype.mk.injEq] at h'
          exact huv.ne h'
      · exact (key v u huv.symm hv).symm
    · exact key u v huv hu
  · by_cases hv : v ∈ F.exc
    · by_cases h1 : v = h
      · rw [h1, hB] at h'; cases h'
      · rw [hA v hv h1 hv, Sum.inr.injEq, Subtype.mk.injEq] at h'; exact h1 h'
    · by_cases h1 : F.root v = i ∧ G.Adj v h
      · rw [hC v hv h1.1 h1.2, Sum.inr.injEq] at h'
        have := hg v hv h1.1
        rw [h'] at this; exact this h1.2
      · rw [hD v hv h1] at h'; cases h'

/-- The regular set contributed by a clique: a regular vertex may be added when it sees the chosen
exceptional vertices and its root lies in the excluded set. -/
lemma adj_mixed (F : Frame r G) {A : Finset V} {X : Finset (Fin r)} {x : V} (hx : x ∉ F.exc)
    (hr : F.root x ∈ X) (hxA : ∀ h ∈ A, G.Adj x h) : ∀ b ∈ A ∪ Xᶜ.image F.c, G.Adj x b := by
  intro b hb
  rcases mem_union.1 hb with hb | hb
  · exact hxA b hb
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    exact (F.adj_c hx i).2 fun h => mem_compl.1 hi (h ▸ hr)

/-- **The missing pairs form a forest.** -/
theorem pairs_acyclic (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) : F.pairs.IsAcyclic := by
  intro v p hp
  have hnil : ¬ p.Nil := hp.1.not_nil
  set A := F.exc.filter fun h => F.pr h ∈ p.edges with hA
  set X := p.support.toFinset with hX
  have h1 : p.length ≤ #A := by
    rw [← p.length_edges, ← List.toFinset_card_of_nodup hp.1.1.edges_nodup]
    refine (card_le_card fun e he => ?_).trans (card_image_le (f := F.pr))
    obtain ⟨h, hh, rfl⟩ := (mem_edgeSet hF e).1 (p.edges_subset_edgeSet (List.mem_toFinset.1 he))
    exact mem_image_of_mem _ (mem_filter.2 ⟨hh, List.mem_toFinset.1 he⟩)
  have h2 : #X ≤ p.length := by
    have h3 : X ⊆ p.support.tail.toFinset := by
      intro i hi
      rw [hX, List.mem_toFinset] at hi
      rw [List.mem_toFinset]
      rcases SimpleGraph.Walk.mem_support_iff p |>.1 hi with h | h
      · rw [h]; exact SimpleGraph.Walk.end_mem_tail_support hnil
      · exact h
    refine (card_le_card h3).trans ((List.toFinset_card_le _).trans ?_)
    simp
  have h3 := mixed_clique hF hc hχ (A := A) (X := X) (filter_subset _ _) fun h hh i hi =>
    List.mem_toFinset.2 (p.mem_support_of_mem_edges (mem_filter.1 hh).2 hi)
  have hv : v ∈ p.support.tail := SimpleGraph.Walk.end_mem_tail_support hnil
  obtain ⟨e, he, hve⟩ : ∃ e ∈ p.edges, v ∈ e := by
    cases p with
    | nil => exact absurd SimpleGraph.Walk.Nil.nil hnil
    | @cons _ w _ h q => exact ⟨s(v, w), by simp, Sym2.mem_mk_left _ _⟩
  obtain ⟨h, hh, rfl⟩ := (mem_edgeSet hF e).1 (p.edges_subset_edgeSet he)
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_common hF hc hχ hh hve
  have h4 := h3.insert (a := x) (F.adj_mixed hx1
    (by rw [hx2]; exact List.mem_toFinset.2 p.start_mem_support)
    fun h hh => hx3 h (mem_filter.1 hh).1)
  refine hc.mono ?_ _ h4
  have h5 : #X ≤ r := by simpa using card_le_univ X
  omega

lemma pr_injOn (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) : Set.InjOn F.pr F.exc := by
  intro h hh h' hh' heq
  by_contra hne
  have h3 := mixed_clique hF hc hχ (A := {h, h'}) (X := {F.root h, F.oth h})
    (by intro a ha; rcases mem_insert.1 ha with rfl | ha
        · exact hh
        · rw [mem_singleton.1 ha]; exact hh') fun a ha i hi => by
      have : i ∈ F.pr h := by
        rcases mem_insert.1 ha with rfl | ha
        · exact hi
        · rw [mem_singleton.1 ha] at hi; rw [heq]; exact hi
      simpa [pr] using this
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_common hF hc hχ hh (i := F.root h) (Sym2.mem_mk_left _ _)
  have h4 := h3.insert (a := x) (F.adj_mixed hx1 (by rw [hx2]; simp) fun a ha => hx3 a (by
    rcases mem_insert.1 ha with rfl | ha
    · exact hh
    · rw [mem_singleton.1 ha]; exact hh'))
  refine hc.mono ?_ _ h4
  rw [card_pair hne, card_pair (oth_spec hF hh).1.symm]
  have := F.kdeg_exc hh
  omega

/-- The missed pairs of a regular vertex. -/
noncomputable def missed (F : Frame r G) (v : V) : Finset (Sym2 (Fin r)) :=
  (F.exc.filter fun h => ¬ G.Adj v h).image F.pr

lemma pr_mem_missed (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) {h : V} (hh : h ∈ F.exc) (v : V) :
    F.pr h ∈ F.missed v ↔ ¬ G.Adj v h := by
  constructor
  · intro h1
    obtain ⟨h', hh', h2⟩ := mem_image.1 h1
    obtain ⟨h3, h4⟩ := mem_filter.1 hh'
    rwa [pr_injOn hF hc hχ h3 hh h2] at h4
  · exact fun h1 => mem_image_of_mem _ (mem_filter.2 ⟨hh, h1⟩)

/-- **The adjacency rule is necessary.** -/
theorem rule_of_adj (hF : F.Sharp k) (hc : G.CliqueFree (r + 1))
    (hχ : ((r + k : ℕ) : ℕ∞) ≤ G.chromaticNumber) {u v : V} (hu : u ∉ F.exc) (hv : v ∉ F.exc)
    (huv : G.Adj u v) : ¬ Avoid F.pairs (F.missed u ∪ F.missed v) (F.root u) (F.root v) := by
  intro hav
  obtain ⟨p, hp⟩ := hav.reachable.exists_isPath
  rw [avoid_iff (pairs_acyclic hF hc hχ) hp] at hav
  set A := F.exc.filter fun h => F.pr h ∈ p.edges with hA
  set X := p.support.toFinset with hX
  have h1 : p.length ≤ #A := by
    rw [← p.length_edges, ← List.toFinset_card_of_nodup hp.1.edges_nodup]
    refine (card_le_card fun e he => ?_).trans (card_image_le (f := F.pr))
    obtain ⟨h, hh, rfl⟩ := (mem_edgeSet hF e).1 (p.edges_subset_edgeSet (List.mem_toFinset.1 he))
    exact mem_image_of_mem _ (mem_filter.2 ⟨hh, List.mem_toFinset.1 he⟩)
  have h2 : #X ≤ p.length + 1 := (List.toFinset_card_le _).trans (by simp)
  have h3 := mixed_clique hF hc hχ (A := A) (X := X) (filter_subset _ _) fun h hh i hi =>
    List.mem_toFinset.2 (p.mem_support_of_mem_edges (mem_filter.1 hh).2 hi)
  have hsee : ∀ w, F.missed w ⊆ F.missed u ∪ F.missed v → ∀ h ∈ A, G.Adj w h := by
    intro w hw h hh
    obtain ⟨h4, h5⟩ := mem_filter.1 hh
    by_contra h6
    exact hav _ h5 (hw ((pr_mem_missed hF hc hχ h4 w).2 h6))
  have h4 := h3.insert (a := v) (F.adj_mixed hv (List.mem_toFinset.2 p.end_mem_support)
    (hsee v subset_union_right))
  have h5 := h4.insert (a := u) fun b hb => by
    rcases mem_insert.1 hb with rfl | hb
    · exact huv
    · exact F.adj_mixed hu (List.mem_toFinset.2 p.start_mem_support)
        (hsee u subset_union_left) b hb
  refine hc.mono ?_ _ h5
  have h6 : #X ≤ r := by simpa using card_le_univ X
  omega

end Frame

end ChromaticTuranSecondLayer
