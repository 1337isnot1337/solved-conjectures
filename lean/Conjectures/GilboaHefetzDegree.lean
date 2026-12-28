import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Tactic

/-!
# Rainbow bicliques and the Gilboa–Hefetz comparison

A formalization of `results/gilboa-hefetz-degree/PROOF.md`.

* `exists_rainbow_of_card`: for every `t ≥ 3`, every proper edge-colouring of the complete graph
  on `3t - 2` vertices contains a rainbow `K_{2,t}`.
* `isLeast_localForcing` (`t = 3 ^ r + 1`, `r ≥ 1`): `AR(K_{2,t}) = 3t - 2`.
* `isLeast_balancedForcing` (`t = 3 ^ r + 1`, every `r`): `f(2,t) = 3t - 2`.
* `comparison` (`t = 3 ^ r + 1`, `r ≥ 1`):
  `AR_d(K_{2,t}) ≤ 3t - 3 < 3t - 2 = AR(K_{2,t}) = f(2,t)`.
* `infinite_strict`, `example_K24`: infinitely many strict cases, and `K_10` against `K_{9,9}`.

The exact value of `AR_d(K_{2,t})` is not determined.

The argument follows the written proof with two shortcuts. The two-row test is an induction on
digraphs with in- and out-degree at most one (`exists_indep`) rather than a list of components.
In the upper count of long paths, one reverse five-cycle is assigned to each long path by an
injection (`Latin.reverse`), so the case of two reversed three-cycles needs no separate argument.
-/

namespace GilboaHefetzDegree

open Finset Equiv Equiv.Perm SimpleGraph

/-! ## Rainbow copies and the three thresholds -/

/-- An edge-colouring of `G` is proper when distinct edges at a vertex get distinct colours.
Values of `c` outside the edges of `G` are irrelevant. -/
def IsProperColoring {V C : Type*} (G : SimpleGraph V) (c : Sym2 V → C) : Prop :=
  ∀ u v w, G.Adj u v → G.Adj u w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- `G`, coloured by `c`, contains a copy of `H` (as a subgraph, not necessarily induced) whose
edges all have different colours. -/
def HasRainbowCopy {V W C : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (c : Sym2 V → C) :
    Prop :=
  ∃ φ : H →g G, Function.Injective φ ∧ Set.InjOn (fun e => c (e.map φ)) H.edgeSet

/-- Every proper edge-colouring of `G` with natural-number colours contains a rainbow `H`.
For finite `G` this covers colours of any type, see `Forces.hasRainbowCopy`. -/
def Forces {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  ∀ c : Sym2 V → ℕ, IsProperColoring G c → HasRainbowCopy G H c

/-- The biclique `K_{s,t}`. -/
abbrev biclique (s t : ℕ) : SimpleGraph (Fin s ⊕ Fin t) := completeBipartiteGraph (Fin s) (Fin t)

/-- The orders of complete graphs forcing a rainbow `H`. -/
def localForcing {W : Type*} (H : SimpleGraph W) : Set ℕ :=
  {n | Forces (⊤ : SimpleGraph (Fin n)) H}

/-- The part sizes of balanced complete bipartite graphs forcing a rainbow `H`. -/
def balancedForcing {W : Type*} (H : SimpleGraph W) : Set ℕ :=
  {n | Forces (completeBipartiteGraph (Fin n) (Fin n)) H}

/-- The maximum degrees of finite simple graphs forcing a rainbow `H`. -/
def degreeForcing {W : Type*} (H : SimpleGraph W) : Set ℕ :=
  {d | ∃ (m : ℕ) (G : SimpleGraph (Fin m)) (_ : DecidableRel G.Adj), G.maxDegree = d ∧ Forces G H}

/-- The local anti-Ramsey number `AR(H)`. -/
noncomputable def AR {W : Type*} (H : SimpleGraph W) : ℕ := sInf (localForcing H)

/-- The degree anti-Ramsey number `AR_d(H)`. -/
noncomputable def ARd {W : Type*} (H : SimpleGraph W) : ℕ := sInf (degreeForcing H)

/-- The balanced bipartite threshold `f(s,t)`. -/
noncomputable def f (s t : ℕ) : ℕ := sInf (balancedForcing (biclique s t))

theorem Forces.hasRainbowCopy {V W C : Type*} [Finite V] {G : SimpleGraph V}
    {H : SimpleGraph W} (h : Forces G H) (c : Sym2 V → C) (hc : IsProperColoring G c) :
    HasRainbowCopy G H c := by
  classical
  have : Finite (Set.range c) := (Set.finite_range c).to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set.range c)
  let d : Sym2 V → ℕ := fun x => e ⟨c x, x, rfl⟩
  have hd : ∀ x y, d x = d y ↔ c x = c y := by
    intro x y
    constructor
    · intro hxy
      exact congrArg Subtype.val (e.injective (Fin.val_injective hxy))
    · intro hxy
      have : (⟨c x, x, rfl⟩ : Set.range c) = ⟨c y, y, rfl⟩ := Subtype.ext hxy
      simp [d, this]
  obtain ⟨φ, hφ, hr⟩ := h d (fun u v w huv huw hvw h' =>
    hc u v w huv huw hvw ((hd _ _).1 h'))
  exact ⟨φ, hφ, fun x hx y hy hxy => hr hx hy ((hd _ _).2 hxy)⟩

/-- Two rows and `t` columns with `2t` distinct colours give a rainbow `K_{2,t}`. -/
theorem hasRainbowCopy_of_rows {V C : Type*} {G : SimpleGraph V} {c : Sym2 V → C} {t : ℕ}
    (x : Fin 2 → V) (y : Fin t → V) (hx : Function.Injective x) (hy : Function.Injective y)
    (hadj : ∀ i j, G.Adj (x i) (y j))
    (hc : Function.Injective fun p : Fin 2 × Fin t => c s(x p.1, y p.2)) :
    HasRainbowCopy G (biclique 2 t) c := by
  refine ⟨⟨Sum.elim x y, ?_⟩, ?_, ?_⟩
  · rintro (i | i) (j | j) h
    · simp [completeBipartiteGraph_adj] at h
    · exact hadj i j
    · exact (hadj j i).symm
    · simp [completeBipartiteGraph_adj] at h
  · refine Function.Injective.sumElim hx hy fun i j h => ?_
    exact (hadj i j).ne h
  · have key : ∀ e ∈ (biclique 2 t).edgeSet, ∃ p : Fin 2 × Fin t,
        e = s(Sum.inl p.1, Sum.inr p.2) := by
      intro e
      induction e using Sym2.ind with
      | h u v =>
        intro h
        rcases u with i | i <;> rcases v with j | j <;>
          simp [completeBipartiteGraph_adj] at h
        · exact ⟨(i, j), rfl⟩
        · exact ⟨(j, i), Sym2.eq_swap⟩
    intro e he e' he' h
    obtain ⟨p, rfl⟩ := key e he
    obtain ⟨p', rfl⟩ := key e' he'
    have : p = p' := hc (by simpa using h)
    rw [this]

/-- A rainbow copy of `K_{2,t}` consists of two rows and `t` columns with distinct colours. -/
theorem rows_of_hasRainbowCopy {V C : Type*} {G : SimpleGraph V} {c : Sym2 V → C} {t : ℕ}
    (h : HasRainbowCopy G (biclique 2 t) c) :
    ∃ (x : Fin 2 → V) (y : Fin t → V), Function.Injective x ∧ Function.Injective y ∧
      (∀ i j, G.Adj (x i) (y j)) ∧
      Function.Injective fun p : Fin 2 × Fin t => c s(x p.1, y p.2) := by
  obtain ⟨φ, hφ, hr⟩ := h
  have hadj : ∀ (i : Fin 2) (j : Fin t), (biclique 2 t).Adj (Sum.inl i) (Sum.inr j) := by
    simp [completeBipartiteGraph_adj]
  refine ⟨fun i => φ (Sum.inl i), fun j => φ (Sum.inr j),
    hφ.comp Sum.inl_injective, hφ.comp Sum.inr_injective, fun i j => φ.map_adj (hadj i j), ?_⟩
  intro p p' hpp
  have := @hr s(Sum.inl p.1, Sum.inr p.2) (hadj _ _) s(Sum.inl p'.1, Sum.inr p'.2) (hadj _ _)
    (by simpa using hpp)
  simpa [Prod.ext_iff] using this

/-! ## The two-row test -/

/-- A digraph with all in- and out-degrees at most one and no loops has an independent set
whose size is at least a third of the number of vertices plus the number of sources. -/
theorem exists_indep {V : Type*} [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (hout : ∀ x y z, R x y → R x z → y = z) (hin : ∀ x y z, R x z → R y z → x = y)
    (hirr : ∀ x, ¬ R x x) (S : Finset V) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) ∧
      #S + #{y ∈ S | ∀ x ∈ S, ¬ R x y} ≤ 3 * #I := by
  induction S using Finset.strongInduction with
  | _ S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, by simp⟩
  have step : ∀ x ∈ S, ∀ T ⊆ S, x ∉ T → (∀ y ∈ T, ¬ R x y ∧ ¬ R y x) →
      ∃ I ⊆ S, (∀ a ∈ I, ∀ b ∈ I, ¬ R a b) ∧
        #T + #{y ∈ T | ∀ z ∈ T, ¬ R z y} + 3 ≤ 3 * #I := by
    intro x hx T hT hxT hxy
    obtain ⟨I, hI, hind, hcard⟩ := ih T (Finset.ssubset_iff_of_subset hT |>.2 ⟨x, hx, hxT⟩)
    have hxI : x ∉ I := fun h => hxT (hI h)
    refine ⟨insert x I, insert_subset hx (hI.trans hT), ?_, ?_⟩
    · intro a ha b hb
      rcases mem_insert.1 ha with h | h <;> rcases mem_insert.1 hb with h' | h'
      · rw [h, h']; exact hirr _
      · rw [h]; exact (hxy b (hI h')).1
      · rw [h']; exact (hxy a (hI h)).2
      · exact hind a h b h'
    · rw [card_insert_of_notMem hxI]; omega
  set src := {y ∈ S | ∀ x ∈ S, ¬ R x y} with hsrc
  rcases src.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · obtain ⟨x, hx⟩ := hne
    set N := {y ∈ S | R x y ∨ R y x} with hN
    set T := S \ insert x N with hT
    have hN2 : #N ≤ 2 := by
      have : N = {y ∈ S | R x y} ∪ {y ∈ S | R y x} := by rw [hN, filter_or]
      rw [this]
      refine (card_union_le _ _).trans ?_
      have h1 : #{y ∈ S | R x y} ≤ 1 := card_le_one.2 fun a ha b hb =>
        hout x a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
      have h2 : #{y ∈ S | R y x} ≤ 1 := card_le_one.2 fun a ha b hb =>
        hin a b x (mem_filter.1 ha).2 (mem_filter.1 hb).2
      omega
    obtain ⟨I, hI, hind, hcard⟩ := step x hx T sdiff_subset (by simp [hT]) (by
      intro y hy
      simp only [hT, hN, mem_sdiff, mem_insert, mem_filter, not_or] at hy
      exact ⟨fun h => hy.2.2 ⟨hy.1, Or.inl h⟩, fun h => hy.2.2 ⟨hy.1, Or.inr h⟩⟩)
    refine ⟨I, hI, hind, ?_⟩
    have hST : #S ≤ #T + 3 := by
      have := card_le_card_sdiff_add_card (s := S) (t := insert x N)
      have := card_insert_le x N
      rw [← hT] at *
      omega
    rw [h0, card_empty]
    omega
  · obtain ⟨hxS, hxsrc⟩ := mem_filter.1 hx
    set N := {y ∈ S | R x y} with hN
    set T := S \ insert x N with hT
    have hN1 : #N ≤ 1 := card_le_one.2 fun a ha b hb =>
      hout x a b (mem_filter.1 ha).2 (mem_filter.1 hb).2
    have hxN : x ∉ N := fun h => hirr x (mem_filter.1 h).2
    have hTcard : #T + 1 + #N = #S := by
      have hsub : insert x N ⊆ S := insert_subset hxS (filter_subset _ _)
      have := card_sdiff_add_card_eq_card hsub
      rw [card_insert_of_notMem hxN] at this
      rw [hT]; omega
    obtain ⟨I, hI, hind, hcard⟩ := step x hxS T sdiff_subset (by simp [hT]) (by
      intro y hy
      simp only [hT, hN, mem_sdiff, mem_insert, mem_filter, not_or] at hy
      exact ⟨fun h => hy.2.2 ⟨hy.1, h⟩, hxsrc y hy.1⟩)
    refine ⟨I, hI, hind, ?_⟩
    set src' := {y ∈ T | ∀ z ∈ T, ¬ R z y} with hsrc'
    have hsub : src.erase x ⊆ src' := by
      intro y hy
      obtain ⟨hyx, hy⟩ := mem_erase.1 hy
      obtain ⟨hyS, hyR⟩ := mem_filter.1 hy
      refine mem_filter.2 ⟨?_, fun z hz => hyR z (mem_sdiff.1 hz).1⟩
      refine mem_sdiff.2 ⟨hyS, fun h => ?_⟩
      rcases mem_insert.1 h with h | h
      · exact hyx h
      · exact hyR x hxS (mem_filter.1 h).2
    have herase : #(src.erase x) + 1 = #src := card_erase_add_one hx
    have hsrcle := card_le_card hsub
    rcases N.eq_empty_or_nonempty with hN0 | ⟨y, hy⟩
    · rw [hN0, card_empty] at hTcard; omega
    · obtain ⟨hyS, hxy⟩ := mem_filter.1 hy
      have hN1' : #N = 1 := le_antisymm hN1 (card_pos.2 ⟨y, hy⟩)
      by_cases hz : ∃ z ∈ S, R y z
      · obtain ⟨z, hzS, hyz⟩ := hz
        have hzx : z ≠ x := fun h => hxsrc y hyS (h ▸ hyz)
        have hzN : z ∉ N := fun h => by
          have := hin x y z (mem_filter.1 h).2 hyz
          exact hirr x (this ▸ hxy)
        have hzT : z ∈ T := mem_sdiff.2 ⟨hzS, by simp [hzx, hzN]⟩
        have hznew : z ∈ src' := by
          refine mem_filter.2 ⟨hzT, fun w hw h => ?_⟩
          obtain rfl := hin w y z h hyz
          exact (mem_sdiff.1 hw).2 (mem_insert_of_mem hy)
        have hznot : z ∉ src.erase x := fun h =>
          (mem_filter.1 (mem_erase.1 h).2).2 y hyS hyz
        have := card_le_card (insert_subset hznew hsub)
        rw [card_insert_of_notMem hznot] at this
        omega
      · have : #T + 1 + 1 = #S := by omega
        omega

/-! ## Colourings of the complete graph as symmetric tables -/

/-- Symmetric table whose off-diagonal entries are the colours of a proper colouring. -/
structure Table {V C : Type*} (c : V → V → C) : Prop where
  symm : ∀ a b, c a b = c b a
  proper : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → c u v ≠ c u w

/-- No two rows `a`, `b` admit more than `q` columns, outside `{a, b}`, with distinct colours. -/
def NoRainbow {V C : Type*} (c : V → V → C) (q : ℕ) : Prop :=
  ∀ a b, a ≠ b → ∀ I : Finset V, a ∉ I → b ∉ I → (∀ x ∈ I, ∀ y ∈ I, c b x ≠ c a y) → #I ≤ q

section Palette

variable {V C : Type*} [Fintype V] [DecidableEq V] [DecidableEq C] {c : V → V → C} {q : ℕ}

/-- The colours at a vertex. -/
def colorsAt (c : V → V → C) (a : V) : Finset C := (univ.erase a).image (c a)

omit [DecidableEq C] in
private lemma injOn_row (h : Table c) (a : V) : Set.InjOn (c a) (univ.erase a : Finset V) := by
  intro v hv w hw hvw
  by_contra hne
  exact h.proper a v w (ne_of_mem_erase hv).symm (ne_of_mem_erase hw).symm hne hvw

private lemma card_colorsAt (h : Table c) (hV : Fintype.card V = 3 * q + 1) (a : V) :
    #(colorsAt c a) = 3 * q := by
  rw [colorsAt, card_image_of_injOn (injOn_row h a), card_erase_of_mem (mem_univ a), card_univ, hV]
  omega

private lemma card_inter_colorsAt (h : Table c) (hV : Fintype.card V = 3 * q + 1)
    (hr : NoRainbow c q) {a b : V} (hab : a ≠ b) :
    3 * q - 1 ≤ #(colorsAt c a ∩ colorsAt c b) := by
  set U : Finset V := (univ.erase a).erase b with hU
  have hUmem : ∀ x, x ∈ U ↔ x ≠ b ∧ x ≠ a := by simp [hU]
  have hUcard : #U = 3 * q - 1 := by
    rw [hU, card_erase_of_mem (by simp [hab.symm]), card_erase_of_mem (mem_univ a), card_univ, hV]
    omega
  let R : V → V → Prop := fun x y => x ∈ U ∧ y ∈ U ∧ c b x = c a y
  have hrow : ∀ (z : V) (x y : V), x ≠ z → y ≠ z → c z x = c z y → x = y := by
    intro z x y hx hy hxy
    exact injOn_row h z (by simp [hx]) (by simp [hy]) hxy
  obtain ⟨I, hI, hind, hcard⟩ := exists_indep R
    (fun x y z h1 h2 => hrow a y z ((hUmem _).1 h1.2.1).2 ((hUmem _).1 h2.2.1).2
      (h1.2.2.symm.trans h2.2.2))
    (fun x y z h1 h2 => hrow b x y ((hUmem _).1 h1.1).1 ((hUmem _).1 h2.1).1
      (h1.2.2.trans h2.2.2.symm))
    (fun x hx => by
      have hx' := (hUmem _).1 hx.1
      exact h.proper x b a hx'.1 hx'.2 hab.symm
        (by rw [h.symm x b, h.symm x a]; exact hx.2.2)) U
  have hIq : #I ≤ q := by
    refine hr a b hab I (fun ha => ?_) (fun hb => ?_) fun x hx y hy hxy => ?_
    · exact ((hUmem _).1 (hI ha)).2 rfl
    · exact ((hUmem _).1 (hI hb)).1 rfl
    · exact hind x hx y hy ⟨hI hx, hI hy, hxy⟩
  set src := {y ∈ U | ∀ x ∈ U, ¬ R x y} with hsrc
  have hsrc1 : #src ≤ 1 := by
    have hcard' : #U + #src ≤ 3 * #I := by convert hcard
    omega
  have hsub : insert (c a b) ((U \ src).image (c a)) ⊆ colorsAt c a ∩ colorsAt c b := by
    refine insert_subset ?_ ?_
    · refine mem_inter.2 ⟨mem_image.2 ⟨b, by simp [hab.symm], rfl⟩,
        mem_image.2 ⟨a, by simp [hab], h.symm _ _⟩⟩
    · intro col hcol
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hcol
      obtain ⟨hyU, hys⟩ := mem_sdiff.1 hy
      have : ∃ x ∈ U, R x y := by
        by_contra hcon
        exact hys (mem_filter.2 ⟨hyU, fun x hx hR => hcon ⟨x, hx, hR⟩⟩)
      obtain ⟨x, hx, hR⟩ := this
      refine mem_inter.2 ⟨mem_image.2 ⟨y, by simp [((hUmem _).1 hyU).2], rfl⟩,
        mem_image.2 ⟨x, by simp [((hUmem _).1 hx).1], hR.2.2⟩⟩
  have hnot : c a b ∉ (U \ src).image (c a) := by
    intro hm
    obtain ⟨y, hy, hyc⟩ := mem_image.1 hm
    have hy' := (hUmem _).1 (mem_sdiff.1 hy).1
    exact hy'.1 (hrow a y b hy'.2 hab.symm hyc)
  have hinj : Set.InjOn (c a) (U \ src : Finset V) := by
    intro x hx y hy hxy
    exact hrow a x y ((hUmem _).1 (mem_sdiff.1 hx).1).2 ((hUmem _).1 (mem_sdiff.1 hy).1).2 hxy
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot, card_image_of_injOn hinj] at this
  have := card_le_card_sdiff_add_card (s := U) (t := src)
  omega

/-- A family of `(m+2)`-sets, pairwise meeting in at least `m+1` elements, lies in an
`(m+3)`-set or has a common `(m+1)`-subset. -/
private lemma sunflower {ι : Type*} {m : ℕ} (N : ι → Finset C) (hN : ∀ i, #(N i) = m + 2)
    (hI : ∀ i j, m + 1 ≤ #(N i ∩ N j)) :
    (∃ U : Finset C, #U ≤ m + 3 ∧ ∀ i, N i ⊆ U) ∨
      ∃ K : Finset C, #K = m + 1 ∧ ∀ i, K ⊆ N i := by
  by_cases hall : ∀ i j, N i = N j
  · refine Or.inl ?_
    rcases isEmpty_or_nonempty ι with h | ⟨⟨i⟩⟩
    · exact ⟨∅, by simp, fun i => (h.false i).elim⟩
    · exact ⟨N i, by rw [hN]; omega, fun j => (hall j i).subset⟩
  · push Not at hall
    obtain ⟨i, j, hij⟩ := hall
    set K := N i ∩ N j with hK
    have hKi : K ⊆ N i := inter_subset_left
    have hKj : K ⊆ N j := inter_subset_right
    have hKcard : #K = m + 1 := by
      refine le_antisymm ?_ (hI i j)
      by_contra hc
      have h1 : K = N i := eq_of_subset_of_card_le hKi (by rw [hN]; omega)
      exact hij (eq_of_subset_of_card_le (h1 ▸ hKj) (by rw [hN, hN]))
    have hU : #(N i ∪ N j) = m + 3 := by
      have := card_union_add_card_inter (N i) (N j)
      rw [← hK, hKcard, hN, hN] at this
      omega
    by_cases hsub : ∀ z, N z ⊆ N i ∪ N j
    · exact Or.inl ⟨_, hU.le, hsub⟩
    refine Or.inr ⟨K, hKcard, fun y => ?_⟩
    push Not at hsub
    obtain ⟨z, hz⟩ := hsub
    obtain ⟨e, hez, heU⟩ := not_subset.1 hz
    rw [mem_union, not_or] at heU
    have hzrest : ∀ w, e ∉ N w → N z ∩ N w = (N z).erase e := by
      intro w hw
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · exact mem_erase.2 ⟨fun h => hw (h ▸ (mem_inter.1 hx).2), (mem_inter.1 hx).1⟩
      · rw [card_erase_of_mem hez, hN]; exact hI z w
    have hzK : (N z).erase e = K := by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · refine mem_inter.2 ⟨?_, ?_⟩
        · rw [← hzrest i heU.1] at hx; exact (mem_inter.1 hx).2
        · rw [← hzrest j heU.2] at hx; exact (mem_inter.1 hx).2
      · rw [card_erase_of_mem hez, hN, hKcard]; omega
    by_contra hKy
    obtain ⟨k, hkK, hky⟩ := not_subset.1 hKy
    have hzy : N y ∩ N z ⊆ insert e (K.erase k) := by
      intro x hx
      obtain ⟨hxy, hxz⟩ := mem_inter.1 hx
      by_cases hxe : x = e
      · exact mem_insert.2 (Or.inl hxe)
      · refine mem_insert_of_mem (mem_erase.2 ⟨fun h => hky (h ▸ hxy), ?_⟩)
        rw [← hzK]; exact mem_erase.2 ⟨hxe, hxz⟩
    have hcard : #(insert e (K.erase k)) ≤ m + 1 := by
      refine (card_insert_le _ _).trans ?_
      rw [card_erase_of_mem hkK, hKcard]; omega
    have heq : N y ∩ N z = insert e (K.erase k) :=
      eq_of_subset_of_card_le hzy (hcard.trans (hI y z))
    have hey : e ∈ N y := (mem_inter.1 (heq ▸ mem_insert_self e _)).1
    have hKy' : K.erase k ⊆ N y := fun x hx =>
      (mem_inter.1 (heq ▸ mem_insert_of_mem hx)).1
    -- the remaining element of `N y` lies in both `N i` and `N j`
    have hone : #(N y \ insert e (K.erase k)) = 1 := by
      have hs : insert e (K.erase k) ⊆ N y := insert_subset hey hKy'
      have he' : e ∉ K.erase k := fun h => heU.1 (hKi (mem_of_mem_erase h))
      have := card_sdiff_add_card_eq_card hs
      rw [card_insert_of_notMem he', card_erase_of_mem hkK, hKcard, hN] at this
      omega
    obtain ⟨x, hx⟩ := card_eq_one.1 hone
    have hxy : x ∈ N y ∧ x ∉ insert e (K.erase k) :=
      mem_sdiff.1 (hx ▸ mem_singleton_self x)
    have hmem : ∀ w, K ⊆ N w → e ∉ N w → x ∈ N w := by
      intro w hKw hew
      by_contra hxw
      have : N y ∩ N w ⊆ K.erase k := by
        intro v hv
        obtain ⟨hvy, hvw⟩ := mem_inter.1 hv
        by_contra hvk
        have : v ∈ N y \ insert e (K.erase k) :=
          mem_sdiff.2 ⟨hvy, fun h => by
            rcases mem_insert.1 h with rfl | h
            exacts [hew hvw, hvk h]⟩
        rw [hx, mem_singleton] at this
        exact hxw (this ▸ hvw)
      have := (hI y w).trans (card_le_card this)
      rw [card_erase_of_mem hkK, hKcard] at this
      omega
    have hxK : x ∈ K := mem_inter.2 ⟨hmem i hKi heU.1, hmem j hKj heU.2⟩
    have hxk : x = k := by
      by_contra h
      exact hxy.2 (mem_insert_of_mem (mem_erase.2 ⟨h, hxK⟩))
    exact hky (hxk ▸ hxy.1)

/-- Merging colours reduces the palette to at most as many colours as there are vertices. -/
private lemma exists_small_palette (h : Table c) (hV : Fintype.card V = 3 * q + 1)
    (hr : NoRainbow c q) (hq : 2 ≤ q) :
    ∃ d : V → V → Option C, Table d ∧ NoRainbow d q ∧
      ∃ U : Finset (Option C), #U ≤ 3 * q + 1 ∧ ∀ a b, a ≠ b → d a b ∈ U := by
  have hmem : ∀ a b, a ≠ b → c a b ∈ colorsAt c a := fun a b hab =>
    mem_image.2 ⟨b, by simp [hab.symm], rfl⟩
  rcases sunflower (m := 3 * q - 2) (colorsAt c)
    (fun a => by rw [card_colorsAt h hV]; omega)
    (fun a b => by
      rcases eq_or_ne a b with rfl | hab
      · rw [inter_self, card_colorsAt h hV]; omega
      · have := card_inter_colorsAt h hV hr hab; omega) with ⟨U, hU, hsub⟩ | ⟨K, hK, hsub⟩
  · refine ⟨fun a b => some (c a b), ⟨fun a b => by rw [h.symm], ?_⟩, ?_, U.image some, ?_, ?_⟩
    · exact fun u v w h1 h2 h3 e => h.proper u v w h1 h2 h3 (Option.some_injective _ e)
    · intro a b hab I ha hb hI
      exact hr a b hab I ha hb fun x hx y hy e => hI x hx y hy (congrArg some e)
    · exact card_image_le.trans (by omega)
    · exact fun a b hab => mem_image_of_mem _ (hsub a (hmem a b hab))
  · let d : V → V → Option C := fun a b => if c a b ∈ K then some (c a b) else none
    have hd : ∀ a b a' b', c a b ∈ K → d a b = d a' b' → c a b = c a' b' := by
      intro a b a' b' hk e
      simp only [d, ite_eq_left hk] at e
      split_ifs at e
      exact Option.some_injective _ e
    have hd' : ∀ a b a' b', c a b = c a' b' → d a b = d a' b' := fun a b a' b' e => by
      simp only [d, e]
    refine ⟨d, ⟨fun a b => hd' _ _ _ _ (h.symm a b), ?_⟩, ?_, insert none (K.image some), ?_, ?_⟩
    · intro u v w h1 h2 h3 e
      by_cases hk : c u v ∈ K
      · exact h.proper u v w h1 h2 h3 (hd _ _ _ _ hk e)
      by_cases hk' : c u w ∈ K
      · exact h.proper u v w h1 h2 h3 (hd _ _ _ _ hk' e.symm).symm
      have hone : #(colorsAt c u \ K) ≤ 1 := by
        have := card_sdiff_add_card_eq_card (hsub u)
        rw [card_colorsAt h hV] at this
        omega
      exact h.proper u v w h1 h2 h3 (card_le_one.1 hone _
        (mem_sdiff.2 ⟨hmem u v h1, hk⟩) _ (mem_sdiff.2 ⟨hmem u w h2, hk'⟩))
    · intro a b hab I ha hb hI
      exact hr a b hab I ha hb fun x hx y hy e => hI x hx y hy (hd' _ _ _ _ e)
    · refine (card_insert_le _ _).trans ?_
      have := card_image_le (s := K) (f := some)
      omega
    · intro a b _
      simp only [d]
      split_ifs with hk
      · exact mem_insert_of_mem (mem_image_of_mem _ hk)
      · exact mem_insert_self _ _

/-- A rainbow-free table can be completed to a symmetric Latin square on the vertex set. -/
private lemma exists_latin (h : Table c) (hV : Fintype.card V = 3 * q + 1)
    (hr : NoRainbow c q) (hq : 2 ≤ q) :
    ∃ L : V → V → V, (∀ a b, L a b = L b a) ∧ (∀ a, Function.Injective (L a)) ∧
      NoRainbow L q := by
  obtain ⟨d, hd, hdr, U, hU, hdU⟩ := exists_small_palette h hV hr hq
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨e⟩ : Nonempty (U ↪ V) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_coe]; omega)
  let φ : Option C → V := fun x => if hx : x ∈ U then e ⟨x, hx⟩ else Classical.arbitrary V
  have hφ : ∀ x ∈ U, ∀ y ∈ U, φ x = φ y → x = y := by
    intro x hx y hy hxy
    simp only [φ, dite_eq_left hx, dite_eq_left hy] at hxy
    exact congrArg Subtype.val (e.injective hxy)
  let g : V → V → V := fun a b => φ (d a b)
  have hg : ∀ u v w, u ≠ v → u ≠ w → v ≠ w → g u v ≠ g u w := fun u v w h1 h2 h3 he =>
    hd.proper u v w h1 h2 h3 (hφ _ (hdU _ _ h1) _ (hdU _ _ h2) he)
  have hmiss : ∀ a, ∃ x, x ∉ (univ.erase a).image (g a) := by
    intro a
    have : #((univ.erase a).image (g a)) < #(univ : Finset V) :=
      card_image_le.trans_lt (card_erase_lt_of_mem (mem_univ a))
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card this
    exact ⟨x, hx⟩
  choose m hm using hmiss
  let L : V → V → V := fun a b => if a = b then m a else g a b
  have hoff : ∀ a b, a ≠ b → L a b = g a b := fun a b hab => ite_eq_right hab
  have hdiag : ∀ a, L a a = m a := fun a => ite_eq_left rfl
  refine ⟨L, fun a b => ?_, fun a x y hxy => ?_, ?_⟩
  · rcases eq_or_ne a b with rfl | hab
    · rfl
    · rw [hoff a b hab, hoff b a hab.symm]
      exact congrArg φ (hd.symm a b)
  · by_contra hne
    have key : ∀ z, a ≠ z → L a z ≠ L a a := by
      intro z hz e
      rw [hoff a z hz, hdiag] at e
      exact hm a (mem_image.2 ⟨z, by simp [hz.symm], e⟩)
    rcases eq_or_ne a x with rfl | hx
    · exact key y hne hxy.symm
    rcases eq_or_ne a y with rfl | hy
    · exact key x hx hxy
    rw [hoff a x hx, hoff a y hy] at hxy
    exact hg a x y hx hy hne hxy
  · intro a b hab I ha hb hI
    refine hdr a b hab I ha hb fun x hx y hy e => hI x hx y hy ?_
    rw [hoff b x (fun h => hb (h ▸ hx)), hoff a y (fun h => ha (h ▸ hy))]
    exact congrArg φ e

end Palette

/-! ## Cycles of the row permutations -/

section Cycles

variable {V : Type*} [Fintype V] [DecidableEq V] {τ k : Perm V}

private lemma pow_eq_of_mem (hk : k ∈ τ.cycleFactorsFinset) {x : V} (hx : x ∈ k.support) (n : ℕ) :
    (τ ^ n) x = (k ^ n) x ∧ (k ^ n) x ∈ k.support := by
  obtain ⟨-, hag⟩ := mem_cycleFactorsFinset_iff.1 hk
  induction n with
  | zero => simpa using mem_support.1 hx
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply, mul_apply, ih.1]
    exact ⟨(hag _ ih.2).symm, apply_mem_support.2 ih.2⟩

/-- The period of a point is the length of its cycle. -/
private lemma pow_apply_eq_self_iff_dvd (hk : k ∈ τ.cycleFactorsFinset) {x : V}
    (hx : x ∈ k.support) (n : ℕ) : (τ ^ n) x = x ↔ #k.support ∣ n := by
  have hc := (mem_cycleFactorsFinset_iff.1 hk).1
  rw [(pow_eq_of_mem hk hx n).1, ← hc.orderOf, orderOf_dvd_iff_pow_eq_one,
    hc.pow_eq_one_iff' (mem_support.1 hx)]

private lemma pow_apply_eq_pow_apply_iff (hk : k ∈ τ.cycleFactorsFinset) {x : V}
    (hx : x ∈ k.support) (m n : ℕ) :
    (τ ^ m) x = (τ ^ n) x ↔ m ≡ n [MOD #k.support] := by
  wlog hmn : m ≤ n generalizing m n
  · rw [eq_comm, this n m (le_of_not_ge hmn)]
    exact ⟨Nat.ModEq.symm, Nat.ModEq.symm⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add, mul_apply]
  have : (τ ^ m) x = (τ ^ m) ((τ ^ j) x) ↔ (τ ^ j) x = x :=
    ⟨fun h => ((τ ^ m).injective h).symm, fun h => by rw [h]⟩
  rw [this, pow_apply_eq_self_iff_dvd hk hx, Nat.modEq_iff_dvd' hmn, Nat.add_sub_cancel_left]

/-- Every other point of a cycle, starting at any offset. -/
private lemma exists_indep_cycle (hk : k ∈ τ.cycleFactorsFinset) {z : V} (hz : z ∈ k.support)
    (s m : ℕ) (hm : 2 * m ≤ #k.support) :
    ∃ I : Finset V, I ⊆ k.support ∧ #I = m ∧ (∀ x ∈ I, τ x ∉ I) ∧
      ∀ x ∈ I, ∃ i < m, x = (τ ^ (s + 2 * i)) z := by
  refine ⟨(range m).image fun i => (τ ^ (s + 2 * i)) z, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_image.1 hx
    rw [(pow_eq_of_mem hk hz _).1]
    exact (pow_eq_of_mem hk hz _).2
  · rw [card_image_of_injOn, card_range]
    intro i hi j hj hij
    rw [coe_range, Set.mem_Iio] at hi hj
    have := (pow_apply_eq_pow_apply_iff hk hz _ _).1 hij
    have := Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' s this) (by omega) (by omega)
    omega
  · intro x hx hτx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    obtain ⟨j, hj, hij⟩ := mem_image.1 hτx
    rw [mem_range] at hi hj
    rw [← mul_apply, ← pow_succ', pow_apply_eq_pow_apply_iff hk hz] at hij
    have hij' : 2 * j ≡ 2 * i + 1 [MOD #k.support] := Nat.ModEq.add_left_cancel' s hij
    have := Nat.ModEq.eq_of_lt_of_lt hij' (by omega) (by omega)
    omega
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact ⟨i, mem_range.1 hi, rfl⟩

private lemma sum_card_cycles (hfix : ∀ x, τ x ≠ x) :
    ∑ k ∈ τ.cycleFactorsFinset, #k.support = Fintype.card V := by
  have h := sum_cycleType τ
  rw [cycleType_def] at h
  have hs : τ.support = univ := eq_univ_of_forall fun x => mem_support.2 (hfix x)
  rw [hs, card_univ] at h
  exact h

private lemma sign_eq_of_cycles (hfix : ∀ x, τ x ≠ x) :
    sign τ = (-1) ^ (Fintype.card V + #τ.cycleFactorsFinset) := by
  have hs : τ.support = univ := eq_univ_of_forall fun x => mem_support.2 (hfix x)
  rw [sign_of_cycleType, sum_cycleType, hs, card_univ, cycleType_def, Multiset.card_map]
  rfl

private lemma eq_of_mem_supports {k' : Perm V} (hk : k ∈ τ.cycleFactorsFinset)
    (hk' : k' ∈ τ.cycleFactorsFinset) {x : V} (hx : x ∈ k.support) (hx' : x ∈ k'.support) :
    k = k' := by
  by_contra hne
  exact Finset.disjoint_left.1 (cycleFactorsFinset_pairwise_disjoint τ hk hk' hne).disjoint_support
    hx hx'

end Cycles

/-! ## The row permutations of a rainbow-free symmetric Latin square -/

/-- A symmetric Latin square with no rainbow pair of rows, of the critical order. -/
structure Latin (V : Type*) [Fintype V] [DecidableEq V] (q : ℕ) where
  L : V → V → V
  symm : ∀ a b, L a b = L b a
  inj : ∀ a, Function.Injective (L a)
  norainbow : NoRainbow L q
  card : Fintype.card V = 3 * q + 1
  two_le : 2 ≤ q

namespace Latin

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (M : Latin V q)

/-- Row `a` as a permutation. -/
noncomputable def row (a : V) : Perm V :=
  Equiv.ofBijective (M.L a) (Finite.injective_iff_bijective.1 (M.inj a))

@[simp] lemma row_apply (a x : V) : M.row a x = M.L a x := rfl

@[simp] lemma L_row_symm (a x : V) : M.L a ((M.row a).symm x) = x := (M.row a).apply_symm_apply x

/-- The permutation `L_a⁻¹ L_b`. -/
noncomputable def p (a b : V) : Perm V := (M.row a)⁻¹ * M.row b

@[simp] lemma L_p (a b x : V) : M.L a (M.p a b x) = M.L b x := by
  simp [p, Perm.inv_def]

lemma p_eq_iff (a b x y : V) : M.p a b x = y ↔ M.L a y = M.L b x := by
  constructor
  · rintro rfl; simp
  · intro h; exact M.inj a (by rw [L_p, h])

lemma p_fixfree {a b : V} (hab : a ≠ b) (x : V) : M.p a b x ≠ x := by
  intro h
  rw [p_eq_iff, M.symm a, M.symm b] at h
  exact hab (M.inj x h)

lemma p_a (a b : V) : M.p a b a = b := (M.p_eq_iff _ _ _ _).2 (M.symm _ _)

lemma sign_p (a b : V) : sign (M.p a b) = sign (M.row a) * sign (M.row b) := by
  rw [p, map_mul, map_inv, Int.units_inv_eq_self]

/-- The cycle structure of `p a b`: the cycle through `a` has length `2` or `4`; the others
have length `3`, except that in the first case exactly one has length `2` or `5`. -/
lemma structure_p {a b : V} (hab : a ≠ b) :
    ∃ ka ∈ (M.p a b).cycleFactorsFinset, a ∈ ka.support ∧
      ((#ka.support = 4 ∧ (∀ k ∈ (M.p a b).cycleFactorsFinset, k ≠ ka → #k.support = 3) ∧
          sign (M.p a b) = -1) ∨
       (#ka.support = 2 ∧ ∃ k0 ∈ (M.p a b).cycleFactorsFinset, k0 ≠ ka ∧
          (∀ k ∈ (M.p a b).cycleFactorsFinset, k ≠ ka → k ≠ k0 → #k.support = 3) ∧
          (#k0.support = 2 ∧ sign (M.p a b) = 1 ∨
            #k0.support = 5 ∧ sign (M.p a b) = -1))) := by
  have hfix := M.p_fixfree hab
  have hsum := sum_card_cycles hfix
  have hsign := sign_eq_of_cycles hfix
  have hmem := fun (k : Perm V) (hk : k ∈ (M.p a b).cycleFactorsFinset) =>
    (mem_cycleFactorsFinset_iff.1 hk).1.two_le_card_support
  have haτ : a ∈ (M.p a b).support := mem_support.2 (hfix a)
  have ha : (M.p a b).cycleOf a ∈ (M.p a b).cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.2 haτ
  set ka := (M.p a b).cycleOf a with hka
  have haka : a ∈ ka.support := mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, haτ⟩
  refine ⟨ka, ha, haka, ?_⟩
  set F := (M.p a b).cycleFactorsFinset with hF
  -- an independent set in every cycle
  have hind : ∀ k ∈ F, ∃ I : Finset V, I ⊆ k.support ∧
      #I = (if k = ka then (#k.support - 1) / 2 else #k.support / 2) ∧
      (∀ x ∈ I, M.p a b x ∉ I) ∧ a ∉ I ∧ b ∉ I := by
    intro k hk
    have h2 := hmem k hk
    by_cases hkk : k = ka
    · subst hkk
      obtain ⟨I, hI, hc, hn, hform⟩ := exists_indep_cycle hk haka 2 ((#ka.support - 1) / 2)
        (by omega)
      refine ⟨I, hI, by rw [ite_eq_left rfl, hc], hn, fun h => ?_, fun h => ?_⟩
      · obtain ⟨i, hi, e⟩ := hform a h
        have e' : (M.p a b ^ 0) a = (M.p a b ^ (2 + 2 * i)) a := by simpa using e
        rw [pow_apply_eq_pow_apply_iff hk haka] at e'
        have := Nat.ModEq.eq_of_lt_of_lt e' (by omega) (by omega)
        omega
      · obtain ⟨i, hi, e⟩ := hform b h
        have e' : (M.p a b ^ 1) a = (M.p a b ^ (2 + 2 * i)) a := by
          rw [pow_one, p_a]; exact e
        rw [pow_apply_eq_pow_apply_iff hk haka] at e'
        have := Nat.ModEq.eq_of_lt_of_lt e' (by omega) (by omega)
        omega
    · have hz : k.support.Nonempty := card_pos.1 (by omega)
      obtain ⟨z, hz⟩ := hz
      obtain ⟨I, hI, hc, hn, -⟩ := exists_indep_cycle hk hz 0 (#k.support / 2)
        (by omega)
      have hak : a ∉ k.support := fun h => hkk (eq_of_mem_supports hk ha h haka)
      have hbk : b ∉ k.support := fun h => by
        refine hkk (eq_of_mem_supports hk ha h ?_)
        have := (pow_eq_of_mem ha haka 1)
        rw [pow_one, p_a, pow_one] at this
        exact this.1 ▸ this.2
      exact ⟨I, hI, by rw [ite_eq_right hkk, hc], hn, fun h => hak (hI h), fun h => hbk (hI h)⟩
  choose! I hIsub hIcard hIind hIa hIb using hind
  set J := F.biUnion I with hJ
  have hJcard : #J = ∑ k ∈ F, #(I k) := by
    refine card_biUnion fun k hk k' hk' hne => ?_
    exact disjoint_of_subset_left (hIsub k hk) (disjoint_of_subset_right (hIsub k' hk')
      (cycleFactorsFinset_pairwise_disjoint _ hk hk' hne).disjoint_support)
  have hJq : #J ≤ q := by
    refine M.norainbow a b hab J (fun h => ?_) (fun h => ?_) fun x hx y hy e => ?_
    · obtain ⟨k, hk, h⟩ := mem_biUnion.1 h; exact hIa k hk h
    · obtain ⟨k, hk, h⟩ := mem_biUnion.1 h; exact hIb k hk h
    · obtain ⟨k, hk, hxk⟩ := mem_biUnion.1 hx
      obtain ⟨k', hk', hyk⟩ := mem_biUnion.1 hy
      have hxy : M.p a b x = y := (M.p_eq_iff _ _ _ _).2 e.symm
      have hxs := hIsub k hk hxk
      have : y ∈ k.support := by
        have := pow_eq_of_mem hk hxs 1
        rw [pow_one, pow_one, hxy] at this
        exact this.1 ▸ this.2
      obtain rfl := eq_of_mem_supports hk hk' this (hIsub k' hk' hyk)
      exact hIind k hk x hxk (hxy ▸ hyk)
  -- excess bookkeeping
  set E := F.erase ka with hE
  have hEmem : ∀ k, k ∈ E ↔ k ≠ ka ∧ k ∈ F := fun k => mem_erase
  have hsumE : ∑ k ∈ E, #k.support + #ka.support = 3 * q + 1 := by
    rw [hE, sum_erase_add _ _ ha, hsum, M.card]
  have hJE : ∑ k ∈ E, #k.support / 2 + (#ka.support - 1) / 2 = #J := by
    rw [hJcard, ← sum_erase_add _ _ ha, ← hE, hIcard ka ha, ite_eq_left rfl]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    rw [hIcard k ((hEmem k).1 hk).2, ite_eq_right ((hEmem k).1 hk).1]
  set x : Perm V → ℕ := fun k => 3 * (#k.support / 2) - #k.support with hx
  have hxadd : ∀ k ∈ E, x k + #k.support = 3 * (#k.support / 2) := by
    intro k hk
    have := hmem k ((hEmem k).1 hk).2
    simp only [hx]; omega
  have htot : ∑ k ∈ E, x k + ∑ k ∈ E, #k.support = 3 * ∑ k ∈ E, #k.support / 2 := by
    rw [← sum_add_distrib, sum_congr rfl hxadd, mul_sum]
  have h2ka := hmem ka ha
  have hx3 : ∀ k ∈ E, x k = 0 → #k.support = 3 := by
    intro k hk h0
    have := hmem k ((hEmem k).1 hk).2
    have := hxadd k hk
    omega
  have hn3 : ∀ G : Finset (Perm V), (∀ k ∈ G, #k.support = 3) →
      ∑ k ∈ G, #k.support = 3 * #G := by
    intro G hG
    rw [sum_congr rfl hG, sum_const, smul_eq_mul, mul_comm]
  have hFE : #E + 1 = #F := card_erase_add_one ha
  have hcases : #ka.support = 4 ∧ ∑ k ∈ E, x k = 0 ∨ #ka.support = 2 ∧ ∑ k ∈ E, x k = 1 := by
    omega
  rcases hcases with ⟨h4, h0⟩ | ⟨h2, h1⟩
  · left
    have hall : ∀ k ∈ E, #k.support = 3 := fun k hk => hx3 k hk (sum_eq_zero_iff.1 h0 k hk)
    refine ⟨h4, fun k hk hne => hall k ((hEmem k).2 ⟨hne, hk⟩), ?_⟩
    rw [hsign, M.card]
    refine Odd.neg_one_pow ?_
    have := hn3 E hall
    exact ⟨2 * q, by omega⟩
  · right
    refine ⟨h2, ?_⟩
    obtain ⟨k0, hk0, hk0x⟩ : ∃ k0 ∈ E, x k0 ≠ 0 := by
      by_contra h
      push Not at h
      rw [sum_eq_zero h] at h1
      exact absurd h1 (by norm_num)
    have hsplit := sum_erase_add E x hk0
    have hrest : ∀ k ∈ E.erase k0, #k.support = 3 := fun k hk =>
      hx3 k (mem_of_mem_erase hk) (sum_eq_zero_iff.1 (by omega) k hk)
    have hk0card : #k0.support = 2 ∨ #k0.support = 5 := by
      have := hmem k0 ((hEmem k0).1 hk0).2
      have := hxadd k0 hk0
      omega
    have h3 := hn3 _ hrest
    have hs := sum_erase_add E (fun k => #k.support) hk0
    have hc := card_erase_add_one hk0
    refine ⟨k0, ((hEmem k0).1 hk0).2, ((hEmem k0).1 hk0).1, fun k hk hne hne0 =>
      hrest k (mem_erase.2 ⟨hne0, (hEmem k).2 ⟨hne, hk⟩⟩), ?_⟩
    rcases hk0card with h | h
    · refine Or.inl ⟨h, ?_⟩
      rw [hsign, M.card]
      exact Even.neg_one_pow ⟨2 * q + 1, by omega⟩
    · refine Or.inr ⟨h, ?_⟩
      rw [hsign, M.card]
      exact Odd.neg_one_pow ⟨2 * q, by omega⟩

/-- Rows with different diagonal entries have opposite signs. -/
lemma sign_ne_of_diag_ne {a b : V} (h : M.L a a ≠ M.L b b) : sign (M.row a) ≠ sign (M.row b) := by
  have hab : a ≠ b := fun e => h (e ▸ rfl)
  obtain ⟨ka, hka, haka, h4 | h2⟩ := M.structure_p hab
  · intro e
    have := M.sign_p a b
    rw [h4.2.2, e, Int.units_mul_self] at this
    exact absurd this (by decide)
  · refine (h ?_).elim
    have h' := (pow_apply_eq_self_iff_dvd hka haka 2).2 (by rw [h2.1])
    rw [pow_two, mul_apply, p_a, p_eq_iff] at h'
    exact h'

/-- If the diagonal entries of two distinct rows agree, `p a b` swaps them, and on the remaining
points there is one cycle of length `2` or `5` and otherwise only `3`-cycles. -/
lemma outer {a b : V} (hab : a ≠ b) (hd : M.L a a = M.L b b) :
    M.p a b b = a ∧ ∃ k0 ∈ (M.p a b).cycleFactorsFinset, a ∉ k0.support ∧ b ∉ k0.support ∧
      (∀ x, x ≠ a → x ≠ b → x ∉ k0.support →
        ∃ k ∈ (M.p a b).cycleFactorsFinset, x ∈ k.support ∧ #k.support = 3) ∧
      (#k0.support = 2 ∧ sign (M.row a) = sign (M.row b) ∨
        #k0.support = 5 ∧ sign (M.row a) ≠ sign (M.row b)) := by
  have hb : M.p a b b = a := (M.p_eq_iff _ _ _ _).2 hd
  refine ⟨hb, ?_⟩
  obtain ⟨ka, hka, haka, h4 | h2⟩ := M.structure_p hab
  · have h' : (M.p a b ^ 2) a = a := by rw [pow_two, mul_apply, p_a, hb]
    rw [pow_apply_eq_self_iff_dvd hka haka, h4.1] at h'
    omega
  · obtain ⟨h2, k0, hk0, hne, hrest, hk0c⟩ := h2
    have hbka : b ∈ ka.support := by
      have := pow_eq_of_mem hka haka 1
      rw [pow_one, pow_one, p_a] at this
      exact this.1 ▸ this.2
    have hak0 : a ∉ k0.support := fun h => hne (eq_of_mem_supports hk0 hka h haka)
    have hbk0 : b ∉ k0.support := fun h => hne (eq_of_mem_supports hk0 hka h hbka)
    have hka2 : ka.support = {a, b} := by
      refine (eq_of_subset_of_card_le ?_ (by rw [h2, card_pair hab])).symm
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      exacts [haka, mem_singleton.1 hx ▸ hbka]
    refine ⟨k0, hk0, hak0, hbk0, fun x hxa hxb hx0 => ?_, ?_⟩
    · have hxτ : x ∈ (M.p a b).support := mem_support.2 (M.p_fixfree hab x)
      have hk : (M.p a b).cycleOf x ∈ (M.p a b).cycleFactorsFinset :=
        cycleOf_mem_cycleFactorsFinset_iff.2 hxτ
      have hxk : x ∈ ((M.p a b).cycleOf x).support :=
        mem_support_cycleOf_iff.2 ⟨SameCycle.refl _ _, hxτ⟩
      refine ⟨_, hk, hxk, hrest _ hk (fun e => ?_) (fun e => hx0 (e ▸ hxk))⟩
      rw [e, hka2] at hxk
      rcases mem_insert.1 hxk with h | h
      exacts [hxa h, hxb (mem_singleton.1 h)]
    · have hs := M.sign_p a b
      rcases hk0c with ⟨hc, h1⟩ | ⟨hc, h1⟩
      · refine Or.inl ⟨hc, ?_⟩
        rw [h1] at hs
        rcases Int.units_eq_one_or (sign (M.row a)) with e | e <;>
          rcases Int.units_eq_one_or (sign (M.row b)) with e' | e' <;>
          rw [e, e'] at hs ⊢ <;> exact absurd hs (by decide)
      · refine Or.inr ⟨hc, fun e => ?_⟩
        rw [h1, e, Int.units_mul_self] at hs
        exact absurd hs (by decide)

/-- The diagonal of the square is constant. -/
lemma diag_const (a b : V) : M.L a a = M.L b b := by
  by_contra hAB
  have htwo : ∀ z, M.L z z = M.L a a ∨ M.L z z = M.L b b := by
    intro z
    by_contra h
    rw [not_or] at h
    have h1 := M.sign_ne_of_diag_ne hAB
    have h2 := M.sign_ne_of_diag_ne h.1
    have h3 := M.sign_ne_of_diag_ne h.2
    rcases Int.units_eq_one_or (sign (M.row a)) with e1 | e1 <;>
      rcases Int.units_eq_one_or (sign (M.row b)) with e2 | e2 <;>
      rcases Int.units_eq_one_or (sign (M.row z)) with e3 | e3 <;>
      simp_all
  -- each of the two diagonal classes has at most two elements
  have key : ∀ A B : V, A ≠ B → (∀ z, M.L z z = A ∨ M.L z z = B) → ∀ a b : V,
      M.L a a = A → M.L b b = B → #{z | M.L z z = B} ≤ 2 := by
    intro A B hne htwo a b ha hb
    let mate : V → V → V := fun col x => (M.row x).symm col
    have hmate : ∀ col x, M.L x (mate col x) = col := fun col x => M.L_row_symm _ _
    have hstay : ∀ col col' x, col ≠ col' → (∀ z, M.L z z = col ∨ M.L z z = col') →
        M.L x x = col → M.L (mate col' x) (mate col' x) = col ∧ mate col' x ≠ x := by
      intro col col' x hcc h2 hx
      have hne' : mate col' x ≠ x := fun e => by
        have := hmate col' x
        rw [e, hx] at this
        exact hcc this
      refine ⟨(h2 _).resolve_right fun h => hne' ?_, hne'⟩
      refine M.inj (mate col' x) ?_
      rw [h, M.symm, hmate]
    have hinv : ∀ col x, mate col (mate col x) = x := by
      intro col x
      refine M.inj (mate col x) ?_
      rw [hmate, M.symm, hmate]
    set a' := mate B a with ha'
    obtain ⟨ha'd, ha'ne⟩ := hstay A B a hne htwo ha
    rw [← ha'] at ha'd ha'ne
    have haa' : M.L a a = M.L a' a' := ha.trans ha'd.symm
    have hsquare : ∀ y, M.L y y = B → M.L a (mate A y) = M.L y a' := by
      intro y hy
      set y' := mate A y with hy'
      have hay : a ≠ y := fun e => hne (by rw [← ha, ← hy, e])
      have h1 : M.p a y a = y := M.p_a a y
      have h2 : M.p a y y = a' := (M.p_eq_iff _ _ _ _).2 (by rw [ha', hmate, hy])
      have h3 : M.p a y y' = a := (M.p_eq_iff _ _ _ _).2 (by rw [hy', hmate, ha])
      have h4 : (M.p a y ^ 4) a = a := by
        obtain ⟨ka, hka, haka, h4 | h2'⟩ := M.structure_p hay
        · exact (pow_apply_eq_self_iff_dvd hka haka 4).2 (by rw [h4.1])
        · exact (pow_apply_eq_self_iff_dvd hka haka 4).2 (by rw [h2'.1]; decide)
      simp only [pow_succ, pow_zero, one_mul, mul_apply, h1, h2] at h4
      have h5 : M.p a y a' = y' := (M.p a y).injective (h4.trans h3.symm)
      exact (M.p_eq_iff _ _ _ _).1 h5
    have hswap : ∀ y, M.L y y = B → M.p a a' y = mate A y ∧ M.p a a' (mate A y) = y := by
      intro y hy
      have hy' := (hstay B A y hne.symm (fun z => (htwo z).symm) hy).1
      constructor
      · rw [p_eq_iff, hsquare y hy, M.symm]
      · have := hsquare _ hy'
        rw [hinv] at this
        rw [p_eq_iff, this, M.symm]
    by_contra hcard
    rw [not_le] at hcard
    have hbY : b ∈ ({z | M.L z z = B} : Finset V) := by simp [hb]
    obtain ⟨y, hyY, hy⟩ := exists_mem_notMem_of_card_lt_card
      (s := {b, mate A b}) (t := {z | M.L z z = B}) (card_le_two.trans_lt hcard)
    rw [mem_filter] at hyY
    simp only [mem_insert, mem_singleton, not_or] at hy
    obtain ⟨-, k0, hk0, -, -, h3, -⟩ := M.outer (Ne.symm ha'ne) haa'
    -- both transpositions must be the exceptional cycle
    have hin : ∀ z, M.L z z = B → z ∈ k0.support ∧ mate A z ∈ k0.support := by
      intro z hz
      have hz' := (hstay B A z hne.symm (fun w => (htwo w).symm) hz).1
      have hza : ∀ w, M.L w w = B → w ≠ a ∧ w ≠ a' := fun w hw =>
        ⟨fun e => hne (by rw [← ha, ← e, hw]), fun e => hne (by rw [← ha'd, ← e, hw])⟩
      have hzk : z ∈ k0.support := by
        by_contra hz0
        obtain ⟨k, hk, hzk, hk3⟩ := h3 z (hza z hz).1 (hza z hz).2 hz0
        have h' : (M.p a a' ^ 2) z = z := by
          rw [pow_two, mul_apply, (hswap z hz).1, (hswap z hz).2]
        rw [pow_apply_eq_self_iff_dvd hk hzk, hk3] at h'
        omega
      refine ⟨hzk, ?_⟩
      have := pow_eq_of_mem hk0 hzk 1
      rw [pow_one, pow_one, (hswap z hz).1] at this
      exact this.1 ▸ this.2
    have hbk := hin b hb
    have hyk := hin y hyY.2
    have hb2 : (M.p a a' ^ 2) b = b := by
      rw [pow_two, mul_apply, (hswap b hb).1, (hswap b hb).2]
    rw [pow_apply_eq_self_iff_dvd hk0 hbk.1] at hb2
    have hk2 : #k0.support ≤ 2 := Nat.le_of_dvd (by norm_num) hb2
    have hbb : b ≠ mate A b :=
      (hstay B A b hne.symm (fun w => (htwo w).symm) hb).2.symm
    have hsub : {y, b, mate A b} ⊆ k0.support := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [hyk.1, hbk.1, hbk.2]
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hy.1, hy.2]), card_pair hbb] at this
    omega
  have h1 := key _ _ hAB htwo a b rfl rfl
  have h2 := key _ _ (Ne.symm hAB) (fun z => (htwo z).symm) b a rfl rfl
  have hcover : (univ : Finset V) ⊆
      (univ.filter fun z => M.L z z = M.L a a) ∪ univ.filter fun z => M.L z z = M.L b b := by
    intro z _
    rw [mem_union, mem_filter, mem_filter]
    exact (htwo z).imp (fun h => ⟨mem_univ _, h⟩) fun h => ⟨mem_univ _, h⟩
  have := (card_le_card hcover).trans (card_union_le _ _)
  rw [card_univ, M.card] at this
  have := M.two_le
  omega

/-! ## Counting paths of length two -/

private lemma card_mod_eq_zero {α : Type*} [Fintype α] [DecidableEq α] {σ : Perm α} {p : ℕ}
    [Fact p.Prime] (h : σ ^ p = 1) (hf : ∀ x, σ x ≠ x) : Fintype.card α % p = 0 := by
  have := card_compl_support_modEq (p := p) (n := 1) (σ := σ) (by rwa [pow_one])
  have hs : σ.support = univ := eq_univ_of_forall fun x => mem_support.2 (hf x)
  rw [hs, compl_univ, card_empty] at this
  unfold Nat.ModEq at this
  rw [Nat.zero_mod] at this
  exact this.symm

/-- The neighbour of `u` along colour `α` (`u` itself for the diagonal colour). -/
noncomputable def nbr (α u : V) : V := (M.row u).symm α

@[simp] lemma L_nbr (α u : V) : M.L u (M.nbr α u) = α := M.L_row_symm _ _

lemma nbr_eq_iff (α u v : V) : M.nbr α u = v ↔ M.L u v = α := by
  constructor
  · rintro rfl; simp
  · intro h; exact M.inj u (by rw [L_nbr, h])

lemma nbr_nbr (α u : V) : M.nbr α (M.nbr α u) = u := by
  rw [nbr_eq_iff, M.symm, L_nbr]

/-- The path `a, u, b` lies on a two-coloured cycle of length neither four nor six. -/
def Long (α β u : V) : Prop :=
  M.nbr α (M.nbr β (M.nbr α (M.nbr β u))) ≠ u ∧
  M.nbr α (M.nbr β (M.nbr α (M.nbr β (M.nbr α (M.nbr β u))))) ≠ u

/-- Ordered endpoints and a centre of a path of length two. -/
def triples (V : Type*) [Fintype V] [DecidableEq V] : Finset (V × V × V) :=
  {t | t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1}

/-- `p a b` has an outside cycle of length five. -/
def Five (a b : V) : Prop := ∃ u, u ≠ a ∧ u ≠ b ∧ (M.p a b ^ 5) u = u

/-- The facts about the outside cycles used in the count. -/
lemma outside {a b : V} (hab : a ≠ b) :
    (∀ u, u ≠ a → u ≠ b →
      (M.p a b ^ 2) u = u ∨ (M.p a b ^ 3) u = u ∨ (M.p a b ^ 5) u = u) ∧
    (M.Five a b → sign (M.row a) ≠ sign (M.row b) ∧
      #{u | (u ≠ a ∧ u ≠ b) ∧ (M.p a b ^ 2) u = u} = 0 ∧
      #{u | (u ≠ a ∧ u ≠ b) ∧ (M.p a b ^ 5) u = u} ≤ 5) ∧
    (¬ M.Five a b → #{u | (u ≠ a ∧ u ≠ b) ∧ (M.p a b ^ 2) u = u} = 2) := by
  obtain ⟨-, k0, hk0, ha0, hb0, h3, hc⟩ := M.outer hab (M.diag_const a b)
  have hne : ∀ x ∈ k0.support, x ≠ a ∧ x ≠ b := fun x hx =>
    ⟨fun e => ha0 (e ▸ hx), fun e => hb0 (e ▸ hx)⟩
  have hper : ∀ x, x ≠ a → x ≠ b → ∀ n, (M.p a b ^ n) x = x ↔
      (x ∈ k0.support ∧ #k0.support ∣ n) ∨ (x ∉ k0.support ∧ 3 ∣ n) := by
    intro x hxa hxb n
    by_cases hx : x ∈ k0.support
    · rw [pow_apply_eq_self_iff_dvd hk0 hx]; simp [hx]
    · obtain ⟨k, hk, hxk, hk3⟩ := h3 x hxa hxb hx
      rw [pow_apply_eq_self_iff_dvd hk hxk, hk3]; simp [hx]
  have hk0ne : k0.support.Nonempty := card_pos.1 (by omega)
  have hset : ∀ n, ¬ 3 ∣ n → #k0.support ∣ n →
      ({u | (u ≠ a ∧ u ≠ b) ∧ (M.p a b ^ n) u = u} : Finset V) = k0.support := by
    intro n h3n hkn
    ext u
    rw [mem_filter]
    constructor
    · rintro ⟨-, ⟨hua, hub⟩, hu⟩
      exact ((hper u hua hub n).1 hu).elim (·.1) fun h => absurd h.2 h3n
    · exact fun hu => ⟨mem_univ _, hne u hu, (hper u (hne u hu).1 (hne u hu).2 n).2
        (Or.inl ⟨hu, hkn⟩)⟩
  have hfive : M.Five a b ↔ #k0.support = 5 := by
    constructor
    · rintro ⟨u, hua, hub, hu⟩
      rcases (hper u hua hub 5).1 hu with ⟨-, h⟩ | ⟨-, h⟩
      · rcases hc with ⟨h2, -⟩ | ⟨h5, -⟩
        · rw [h2] at h; omega
        · exact h5
      · omega
    · intro h
      obtain ⟨u, hu⟩ := hk0ne
      exact ⟨u, (hne u hu).1, (hne u hu).2,
        (hper u (hne u hu).1 (hne u hu).2 5).2 (Or.inl ⟨hu, by rw [h]⟩)⟩
  refine ⟨fun u hua hub => ?_, fun h5 => ?_, fun h5 => ?_⟩
  · rw [hper u hua hub, hper u hua hub, hper u hua hub]
    by_cases hu : u ∈ k0.support
    · rcases hc with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl (Or.inl ⟨hu, by rw [h]⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hu, by rw [h]⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨hu, dvd_rfl⟩))
  · rw [hfive] at h5
    refine ⟨?_, ?_, ?_⟩
    · rcases hc with ⟨h, -⟩ | ⟨-, h⟩
      · omega
      · exact h
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro u - ⟨⟨hua, hub⟩, hu⟩
      rcases (hper u hua hub 2).1 hu with ⟨-, h⟩ | ⟨-, h⟩
      · rw [h5] at h; omega
      · omega
    · rw [hset 5 (by omega) (by rw [h5]), h5]
  · rw [hfive] at h5
    have h2 : #k0.support = 2 := by
      rcases hc with ⟨h, -⟩ | ⟨h, -⟩
      exacts [h, absurd h h5]
    rw [hset 2 (by omega) (by rw [h2]), h2]

/-- A path of length two lies on a four-cycle exactly when its centre lies on a two-cycle. -/
lemma four_iff (a b u : V) :
    M.nbr (M.L u a) (M.nbr (M.L u b) (M.nbr (M.L u a) (M.nbr (M.L u b) u))) = u ↔
      (M.p a b ^ 2) u = u := by
  have hb : M.nbr (M.L u b) u = b := (M.nbr_eq_iff _ _ _).2 rfl
  have ha : M.nbr (M.L u a) u = a := (M.nbr_eq_iff _ _ _).2 rfl
  rw [hb]
  set v := M.nbr (M.L u a) b with hv
  have hpv : M.p a b v = u := by rw [p_eq_iff, hv, L_nbr, M.symm]
  have h2 : (M.p a b ^ 2) u = u ↔ M.p a b u = v := by
    rw [pow_two, mul_apply]
    exact ⟨fun h => (M.p a b).injective (h.trans hpv.symm), fun h => by rw [h, hpv]⟩
  have h3 : M.nbr (M.L u a) (M.nbr (M.L u b) v) = u ↔ M.nbr (M.L u b) v = a := by
    constructor
    · intro h
      have := congrArg (M.nbr (M.L u a)) h
      rwa [nbr_nbr, ha] at this
    · intro h
      have := M.nbr_nbr (M.L u a) u
      rw [ha] at this
      rw [h]; exact this
  rw [h2, h3, nbr_eq_iff, p_eq_iff, M.symm v a, M.symm b u]

/-- Suppose a long path `a, w, b` has its centre on an outside three-cycle of `p a b`, and let
`s = p a b w`, `t = (p a b)² w` be the next two columns. Then `s`, `t`, `a` are suitably distinct
and the cycle of `p s t` through `a` is not a three-cycle. -/
lemma reverse {a b w : V} (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (h3 : (M.p a b ^ 3) w = w) (hlong : M.Long (M.L w a) (M.L w b) w) :
    M.p a b w ≠ (M.p a b ^ 2) w ∧ M.p a b w ≠ a ∧ (M.p a b ^ 2) w ≠ a ∧
      (M.p (M.p a b w) ((M.p a b ^ 2) w) ^ 3) a ≠ a := by
  have hba : M.p a b b = a := (M.outer hab (M.diag_const a b)).1
  set s := M.p a b w with hs
  set t := (M.p a b ^ 2) w with ht
  have hts : M.p a b s = t := by rw [ht, hs, pow_two, mul_apply]
  have htw : M.p a b t = w := by
    rw [ht, ← mul_apply, ← pow_succ']; exact h3
  have hsa : s ≠ a := fun h => hwb ((M.p a b).injective (by rw [← hs, h, hba]))
  have hsb : s ≠ b := fun h => hwa ((M.p a b).injective (by rw [← hs, h, M.p_a]))
  have hta : t ≠ a := fun h => hsb ((M.p a b).injective (by rw [hts, h, hba]))
  have hst : s ≠ t := fun h => M.p_fixfree hab s (by rw [hts, ← h])
  refine ⟨hst, hsa, hta, fun hx => hlong.2 ?_⟩
  have e1 : M.L a s = M.L b w := (M.p_eq_iff _ _ _ _).1 hs.symm
  have e2 : M.L a t = M.L b s := (M.p_eq_iff _ _ _ _).1 hts
  have e3 : M.L a w = M.L b t := (M.p_eq_iff _ _ _ _).1 htw
  have f1 : M.p s t a = b := by rw [p_eq_iff, M.symm s, M.symm t, ← e2]
  set x := M.p s t b with hxdef
  have f3 : M.p s t x = a := by
    have : (M.p s t ^ 3) a = M.p s t x := by
      simp only [pow_succ, pow_zero, one_mul, mul_apply, f1, ← hxdef]
    rw [← this, hx]
  have g1 : M.L s x = M.L b t := by rw [M.symm b]; exact (M.p_eq_iff _ _ _ _).1 hxdef.symm
  have g2 : M.L s a = M.L t x := (M.p_eq_iff _ _ _ _).1 f3
  have h1 : M.nbr (M.L w b) w = b := (M.nbr_eq_iff _ _ _).2 rfl
  have h2 : M.nbr (M.L w a) b = t := (M.nbr_eq_iff _ _ _).2 (by rw [← e3, M.symm])
  have h3' : M.nbr (M.L w b) t = x := (M.nbr_eq_iff _ _ _).2 (by
    rw [← g2, M.symm, e1, M.symm])
  have h4 : M.nbr (M.L w a) x = s := (M.nbr_eq_iff _ _ _).2 (by
    rw [M.symm, g1, ← e3, M.symm])
  have h5 : M.nbr (M.L w b) s = a := (M.nbr_eq_iff _ _ _).2 (by rw [M.symm, e1, M.symm])
  have h6 : M.nbr (M.L w a) a = w := (M.nbr_eq_iff _ _ _).2 (M.symm _ _)
  rw [h1, h2, h3', h4, h5, h6]

open Classical in
/-- There is no rainbow-free symmetric Latin square of this order. -/
theorem impossible (M : Latin V q) : False := by
  have hq := M.two_le
  have hVne : Nonempty V := Fintype.card_pos_iff.1 (by rw [M.card]; omega)
  obtain ⟨a0⟩ := hVne
  set d := M.L a0 a0 with hd
  have hdiag : ∀ u, M.L u u = d := fun u => M.diag_const u a0
  set n := Fintype.card V with hn
  -- a colour used on edges is a perfect matching
  have hfix : ∀ α, α ≠ d → ∀ u, M.nbr α u ≠ u := by
    intro α hα u h
    rw [nbr_eq_iff, hdiag] at h
    exact hα h.symm
  have hn4 : n % 6 = 4 := by
    have hcard := M.card
    obtain ⟨α, hα⟩ : ∃ α, α ≠ d := by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
      exact exists_ne d
    let σ : Perm V := Function.Involutive.toPerm (M.nbr α) (M.nbr_nbr α)
    have h := card_mod_eq_zero (p := 2) (σ := σ) (by
        ext u
        rw [pow_two, mul_apply, one_apply]
        exact M.nbr_nbr α u)
      (fun u => hfix α hα u)
    omega
  set T := triples V with hT
  set P := T.filter fun t => M.Long (M.L t.2.2 t.1) (M.L t.2.2 t.2.1) t.2.2 with hP
  set O : Finset (V × V) := univ.offDiag with hO
  set D := O.filter fun r => M.Five r.1 r.2 with hD
  have hTmem : ∀ t : V × V × V, t ∈ T ↔ t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 := by
    simp [hT, triples]
  have hOmem : ∀ r : V × V, r ∈ O ↔ r.1 ≠ r.2 := by simp [hO, mem_offDiag]
  have hDmem : ∀ r : V × V, r ∈ D ↔ r.1 ≠ r.2 ∧ M.Five r.1 r.2 := by
    intro r; rw [hD, mem_filter, hOmem]
  -- fibres of triples over the ordered pair of endpoints
  have hfib : ∀ (Q : V × V → V → Prop) [∀ r u, Decidable (Q r u)],
      #(T.filter fun t => Q (t.1, t.2.1) t.2.2) =
        ∑ r ∈ O, #{u | (u ≠ r.1 ∧ u ≠ r.2) ∧ Q r u} := by
    intro Q _
    rw [card_eq_sum_card_fiberwise (f := fun t => (t.1, t.2.1)) (t := O)]
    · refine sum_congr rfl fun r hr => ?_
      refine card_bij' (fun t _ => t.2.2) (fun u _ => (r.1, r.2, u)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [mem_filter, hTmem] at ht
        obtain ⟨⟨⟨-, h1, h2⟩, hQ⟩, rfl⟩ := ht
        exact mem_filter.2 ⟨mem_univ _, ⟨h1, h2⟩, hQ⟩
      · intro u hu
        simp only [mem_filter, mem_univ, true_and] at hu
        simp only [mem_filter, hTmem, and_true]
        exact ⟨⟨(hOmem r).1 hr, hu.1⟩, hu.2⟩
      · intro t ht
        simp only [mem_filter] at ht
        obtain ⟨-, rfl⟩ := ht
        rfl
      · intros; rfl
    · intro t ht
      have ht' := (mem_filter.1 ht).1
      exact (hOmem _).2 ((hTmem t).1 ht').1
  have hsumD : ∀ (F : V × V → ℕ) (c : ℕ), (∀ r ∈ O, M.Five r.1 r.2 → F r ≤ c) →
      (∀ r ∈ O, ¬ M.Five r.1 r.2 → F r = 0) → ∑ r ∈ O, F r ≤ c * #D := by
    intro F c h1 h2
    rw [← sum_filter_add_sum_filter_not O (fun r => M.Five r.1 r.2), ← hD,
      sum_eq_zero (s := O.filter fun r => ¬ M.Five r.1 r.2) (fun r hr => h2 r
        (mem_filter.1 hr).1 (mem_filter.1 hr).2), add_zero, mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun r hr => h1 r (mem_filter.1 hr).1 (mem_filter.1 hr).2
  -- the upper bound for long paths
  set Q5 := T.filter fun t => M.Five t.1 t.2.1 ∧ (M.p t.1 t.2.1 ^ 5) t.2.2 = t.2.2 with hQ5
  have hQ5card : #Q5 ≤ 5 * #D := by
    rw [hQ5, hfib (fun r u => M.Five r.1 r.2 ∧ (M.p r.1 r.2 ^ 5) u = u)]
    refine hsumD _ 5 (fun r hr h5 => ?_) fun r _ h5 => ?_
    · refine le_trans (card_le_card fun u hu => ?_) ((M.outside ((hOmem r).1 hr)).2.1 h5).2.2
      rw [mem_filter] at hu ⊢
      exact ⟨hu.1, hu.2.1, hu.2.2.2⟩
    · rw [card_eq_zero, filter_eq_empty_iff]
      exact fun u _ h => h5 h.2.1
  set P5 := P.filter fun t => (M.p t.1 t.2.1 ^ 5) t.2.2 = t.2.2 with hP5
  set P3 := P.filter fun t => (M.p t.1 t.2.1 ^ 3) t.2.2 = t.2.2 with hP3
  have hPcover : P ⊆ P5 ∪ P3 := by
    intro t ht
    have ht' := mem_filter.1 ht
    obtain ⟨hab, hua, hub⟩ := (hTmem t).1 ht'.1
    simp only [hP5, hP3]
    rw [mem_union, mem_filter (s := P), mem_filter (s := P)]
    rcases (M.outside hab).1 _ hua hub with h | h | h
    · exact absurd ((M.four_iff _ _ _).2 h) ht'.2.1
    · exact Or.inr ⟨ht, h⟩
    · exact Or.inl ⟨ht, h⟩
  have hP5card : #P5 ≤ 5 * #D := by
    refine le_trans (card_le_card fun t ht => ?_) hQ5card
    rw [hP5, mem_filter] at ht
    have ht' := (mem_filter.1 ht.1).1
    obtain ⟨hab, hua, hub⟩ := (hTmem t).1 ht'
    exact mem_filter.2 ⟨ht', ⟨_, hua, hub, ht.2⟩, ht.2⟩
  have hP3card : #P3 ≤ 5 * #D := by
    refine le_trans (card_le_card_of_injOn (fun t : V × V × V =>
      (M.p t.1 t.2.1 t.2.2, (M.p t.1 t.2.1 ^ 2) t.2.2, t.1)) ?_ ?_) hQ5card
    · intro t ht
      rw [mem_coe, hP3, mem_filter] at ht
      have ht' := mem_filter.1 ht.1
      obtain ⟨hab, hua, hub⟩ := (hTmem t).1 ht'.1
      obtain ⟨hst, hsa, hta, h3⟩ := M.reverse hab hua hub ht.2 ht'.2
      set s := M.p t.1 t.2.1 t.2.2 with hs
      set s' := (M.p t.1 t.2.1 ^ 2) t.2.2 with hs'
      have hb : M.p s s' t.1 = t.2.1 := by
        have : M.L t.1 s' = M.L t.2.1 s := by
          rw [hs', pow_two, mul_apply, ← hs, L_p]
        rw [p_eq_iff, M.symm s, M.symm s', this]
      have h2 : (M.p s s' ^ 2) t.1 ≠ t.1 := by
        intro h
        rw [pow_two, mul_apply, hb, p_eq_iff] at h
        -- both equalities would make the centre lie on a two-cycle
        have h' : s' = t.2.2 := by
          refine M.inj t.2.1 ?_
          rw [M.symm t.2.1 s', ← h, M.symm s]
          exact (M.p_eq_iff _ _ _ _).1 hs.symm
        have : (M.p t.1 t.2.1 ^ 2) t.2.2 = t.2.2 := by rw [← hs', h']
        exact ht'.2.1 ((M.four_iff _ _ _).2 this)
      have h5 : (M.p s s' ^ 5) t.1 = t.1 :=
        (((M.outside hst).1 t.1 hsa.symm hta.symm).resolve_left h2).resolve_left h3
      exact mem_filter.2 ⟨(hTmem _).2 ⟨hst, hsa.symm, hta.symm⟩,
        ⟨t.1, hsa.symm, hta.symm, h5⟩, h5⟩
    · intro t ht t' ht' e
      rw [mem_coe, hP3, mem_filter] at ht ht'
      obtain ⟨a, b, u⟩ := t
      obtain ⟨a', b', u'⟩ := t'
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, rfl⟩ := e
      have key : ∀ b u : V, M.p (M.p a b u) ((M.p a b ^ 2) u) a = b := by
        intro b u
        rw [p_eq_iff, M.symm (M.p a b u), M.symm ((M.p a b ^ 2) u), pow_two, mul_apply, L_p]
      have hb : b = b' := by rw [← key b u, ← key b' u', e1, e2]
      subst hb
      rw [(M.p a b).injective e1]
  have hupper : #P ≤ 10 * #D := by
    have := (card_le_card hPcover).trans (card_union_le _ _)
    omega
  -- signs
  have hDsq : 2 * #D ≤ n ^ 2 := by
    set X : Finset V := univ.filter (fun a => sign (M.row a) = 1) with hX
    set Y : Finset V := univ.filter (fun a => ¬ sign (M.row a) = 1) with hY
    have hsub : D ⊆ X ×ˢ Y ∪ Y ×ˢ X := by
      intro r hr
      obtain ⟨hab, h5⟩ := (hDmem r).1 hr
      have := ((M.outside hab).2.1 h5).1
      rcases Int.units_eq_one_or (sign (M.row r.1)) with e1 | e1 <;>
        rcases Int.units_eq_one_or (sign (M.row r.2)) with e2 | e2 <;>
        rw [e1, e2] at this <;>
        first
          | exact absurd rfl this
          | (simp only [hX, hY, mem_union, mem_product, mem_filter, mem_univ, true_and, e1, e2]
             decide)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product, card_product, mul_comm #Y] at h
    have hXY : #X + #Y = n := by
      rw [hX, hY, card_filter_add_card_filter_not, card_univ]
    have : 4 * (#X * #Y) ≤ (#X + #Y) ^ 2 := by
      have := two_mul_le_add_sq (#X : ℤ) (#Y : ℤ)
      have h' : 4 * ((#X : ℤ) * #Y) ≤ ((#X : ℤ) + #Y) ^ 2 := by nlinarith
      exact_mod_cast h'
    rw [hXY] at this
    omega
  -- the lower bound for long paths
  set K : Finset (V × V) := (univ.erase d).offDiag with hK
  have hKmem : ∀ c : V × V, c ∈ K ↔ c.1 ≠ d ∧ c.2 ≠ d ∧ c.1 ≠ c.2 := by
    intro c; simp [hK, mem_offDiag]
  have hKcard : #K + (n - 1) = (n - 1) * (n - 1) := by
    have hcard := M.card
    rw [hK, offDiag_card, card_erase_of_mem (mem_univ d), card_univ, ← hn]
    have : n - 1 ≤ (n - 1) * (n - 1) := Nat.le_mul_self _
    omega
  set F : V × V → Finset V := fun c => univ.filter fun u =>
    M.nbr c.1 (M.nbr c.2 (M.nbr c.1 (M.nbr c.2 u))) = u with hF
  set G : V × V → Finset V := fun c => univ.filter fun u => M.Long c.1 c.2 u with hG
  -- reindex paths by the centre and the two colours
  have hreindex : ∀ (R : V → V → V → Prop) [∀ α β u, Decidable (R α β u)],
      #(T.filter fun t => R (M.L t.2.2 t.1) (M.L t.2.2 t.2.1) t.2.2) =
        ∑ c ∈ K, #{u | R c.1 c.2 u} := by
    intro R _
    rw [card_eq_sum_card_fiberwise
      (f := fun t => (M.L t.2.2 t.1, M.L t.2.2 t.2.1)) (t := K)]
    · refine sum_congr rfl fun c hc => ?_
      obtain ⟨hc1, hc2, hc12⟩ := (hKmem c).1 hc
      refine card_bij' (fun t _ => t.2.2) (fun u _ => (M.nbr c.1 u, M.nbr c.2 u, u)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [mem_filter] at ht
        obtain ⟨⟨-, hR⟩, rfl⟩ := ht
        exact mem_filter.2 ⟨mem_univ _, hR⟩
      · intro u hu
        rw [mem_filter] at hu
        simp only [mem_filter, hTmem, L_nbr, Prod.mk.eta, and_true]
        refine ⟨⟨fun h => hc12 ?_, fun e => hfix _ hc1 u e.symm, fun e => hfix _ hc2 u e.symm⟩,
          hu.2⟩
        simpa using congrArg (M.L u) h
      · intro t ht
        simp only [mem_filter] at ht
        obtain ⟨-, rfl⟩ := ht
        obtain ⟨x, y, u⟩ := t
        exact Prod.ext ((M.nbr_eq_iff _ _ _).2 rfl)
          (Prod.ext ((M.nbr_eq_iff _ _ _).2 rfl) rfl)
      · intros; rfl
    · intro t ht
      obtain ⟨hab, hua, hub⟩ := (hTmem t).1 (mem_filter.1 ht).1
      have hcol : ∀ x, t.2.2 ≠ x → M.L t.2.2 x ≠ d := fun x hx e =>
        hx (M.inj _ (e.trans (hdiag _).symm)).symm
      exact (hKmem _).2 ⟨hcol _ hua, hcol _ hub, fun e => hab (M.inj _ e)⟩
  have hPsum : #P = ∑ c ∈ K, #(G c) := hreindex (fun α β u => M.Long α β u)
  have hFsum : ∑ c ∈ K, #(F c) + 2 * #D = 2 * (n * n - n) := by
    rw [← hreindex (fun α β u => M.nbr α (M.nbr β (M.nbr α (M.nbr β u))) = u)]
    have h1 : (T.filter fun t => M.nbr (M.L t.2.2 t.1) (M.nbr (M.L t.2.2 t.2.1)
          (M.nbr (M.L t.2.2 t.1) (M.nbr (M.L t.2.2 t.2.1) t.2.2))) = t.2.2) =
        T.filter fun t => (M.p t.1 t.2.1 ^ 2) t.2.2 = t.2.2 :=
      filter_congr fun t _ => M.four_iff _ _ _
    rw [h1, hfib (fun r u => (M.p r.1 r.2 ^ 2) u = u)]
    have hOcard : #O = n * n - n := by rw [hO, offDiag_card, card_univ]
    have hDO : D ⊆ O := filter_subset _ _
    have hzero : ∑ r ∈ D, #{u | (u ≠ r.1 ∧ u ≠ r.2) ∧ (M.p r.1 r.2 ^ 2) u = u} = 0 :=
      sum_eq_zero fun r hr =>
        ((M.outside ((hDmem r).1 hr).1).2.1 ((hDmem r).1 hr).2).2.1
    have htwo : ∑ r ∈ O \ D, #{u | (u ≠ r.1 ∧ u ≠ r.2) ∧ (M.p r.1 r.2 ^ 2) u = u} =
        #(O \ D) * 2 := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨hrO, hrD⟩ := mem_sdiff.1 hr
      have hab := (hOmem r).1 hrO
      exact (M.outside hab).2.2 fun h => hrD ((hDmem r).2 ⟨hab, h⟩)
    rw [← sum_sdiff hDO, hzero, htwo]
    have := card_sdiff_add_card_eq_card hDO
    omega
  set K1 := K.filter fun c => (F c).Nonempty with hK1
  have hF4 : ∀ c ∈ K1, 4 ≤ #(F c) := by
    intro c hc
    obtain ⟨hcK, u, hu⟩ := mem_filter.1 hc
    obtain ⟨hc1, hc2, hc12⟩ := (hKmem c).1 hcK
    have hu' := (mem_filter.1 hu).2
    set x := M.nbr c.2 u with hx
    set y := M.nbr c.1 x with hy
    set z := M.nbr c.2 y with hz
    have hzu : M.nbr c.1 z = u := hu'
    have hz' : z = M.nbr c.1 u := by rw [← hzu, nbr_nbr]
    have hux : u ≠ x := fun e => hfix _ hc2 u e.symm
    have hxy : x ≠ y := fun e => hfix _ hc1 x e.symm
    have hyz : y ≠ z := fun e => hfix _ hc2 y e.symm
    have hzu' : z ≠ u := fun e => hfix _ hc1 u (hz' ▸ e)
    have huy : u ≠ y := fun e => by
      have : M.nbr c.1 u = x := by rw [e, hy, nbr_nbr]
      have h1 := congrArg (M.L u) this
      rw [hx, L_nbr, L_nbr] at h1
      exact hc12 h1
    have hxz : x ≠ z := fun e => by
      have h1 : M.nbr c.1 u = M.nbr c.2 u := by rw [← hz', ← e]
      have h2 := congrArg (M.L u) h1
      rw [L_nbr, L_nbr] at h2
      exact hc12 h2
    have hxu : M.nbr c.2 x = u := by rw [hx, nbr_nbr]
    have hyx : M.nbr c.1 y = x := by rw [hy, nbr_nbr]
    have hzy : M.nbr c.2 z = y := by rw [hz, nbr_nbr]
    have huz : M.nbr c.1 u = z := hz'.symm
    have hsub : {u, x, y, z} ⊆ F c := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rw [hF, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases hw with rfl | rfl | rfl | rfl
      · exact hu'
      · rw [hxu, huz, hzy, hyx]
      · rw [← hz, hzu, ← hx, ← hy]
      · rw [hzy, hyx, hxu, huz]
    refine le_trans ?_ (card_le_card hsub)
    rw [card_insert_of_notMem (by simp [hux, huy, hzu'.symm]),
      card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
  have hG10 : ∀ c ∈ K \ K1, 10 ≤ #(G c) := by
    intro c hc
    obtain ⟨hcK, hcK1⟩ := mem_sdiff.1 hc
    obtain ⟨hc1, hc2, -⟩ := (hKmem c).1 hcK
    have hFe : ∀ u, M.nbr c.1 (M.nbr c.2 (M.nbr c.1 (M.nbr c.2 u))) ≠ u := by
      intro u hu
      exact hcK1 (mem_filter.2 ⟨hcK, u, mem_filter.2 ⟨mem_univ _, hu⟩⟩)
    let A : Perm V := Function.Involutive.toPerm (M.nbr c.1) (M.nbr_nbr c.1)
    let B : Perm V := Function.Involutive.toPerm (M.nbr c.2) (M.nbr_nbr c.2)
    have hA : ∀ u, A u = M.nbr c.1 u := fun u => rfl
    have hB : ∀ u, B u = M.nbr c.2 u := fun u => rfl
    have hAA : A * A = 1 := Equiv.ext fun u => M.nbr_nbr c.1 u
    have hBB : B * B = 1 := Equiv.ext fun u => M.nbr_nbr c.2 u
    have hAfix : ∀ u, A u ≠ u := fun u => hfix _ hc1 u
    have hBfix : ∀ u, B u ≠ u := fun u => hfix _ hc2 u
    set ρ := A * B with hρ
    have hρ2 : ∀ u, (ρ ^ 2) u ≠ u := fun u => hFe u
    have hρ1 : ∀ u, ρ u ≠ u := fun u h => hρ2 u (by rw [pow_two, mul_apply, h, h])
    have hGiff : ∀ u, u ∈ G c ↔ (ρ ^ 3) u ≠ u := by
      intro u
      rw [hG, mem_filter]
      exact ⟨fun h => h.2.2, fun h => ⟨mem_univ _, hFe u, h⟩⟩
    -- the vertices on six-cycles
    set S := univ.filter fun u => (ρ ^ 3) u = u with hS
    have hSG : #S + #(G c) = n := by
      have : G c = univ.filter fun u => ¬ (ρ ^ 3) u = u := by
        ext u; rw [hGiff, mem_filter]; simp
      rw [hS, this, card_filter_add_card_filter_not, card_univ]
    have hρS : ∀ u, (ρ ^ 3) (ρ u) = ρ u ↔ (ρ ^ 3) u = u := by
      intro u
      rw [← mul_apply, ← pow_succ, pow_succ', mul_apply]
      exact ρ.injective.eq_iff
    have hconj : A * ρ * A = ρ⁻¹ := by
      rw [hρ, mul_inv_rev, inv_eq_of_mul_eq_one_right hAA, inv_eq_of_mul_eq_one_right hBB,
        ← mul_assoc A A, hAA, one_mul]
    have hAρ : ∀ i : ℕ, A * ρ ^ i = (ρ ^ i)⁻¹ * A := by
      intro i
      have hAinv : A⁻¹ = A := inv_eq_of_mul_eq_one_right hAA
      have h := conj_pow (i := i) (a := A) (b := ρ)
      rw [hAinv, hconj, inv_pow] at h
      rw [h, mul_assoc, hAA, mul_one]
    have hAρ' : ∀ (i : ℕ) (w : V), (ρ ^ i) (A ((ρ ^ i) w)) = A w := by
      intro i w
      have := Equiv.ext_iff.1 (hAρ i) w
      rw [mul_apply, mul_apply] at this
      rw [this]; simp
    have hAS : ∀ u, (ρ ^ 3) u = u → (ρ ^ 3) (A u) = A u := by
      intro u hu
      have := hAρ' 3 u
      rwa [hu] at this
    have hS3 : #S % 3 = 0 := by
      have hmem : ∀ u, u ∈ S ↔ ρ u ∈ S := by
        intro u; simp only [hS, mem_filter, mem_univ, true_and, hρS]
      have h := card_mod_eq_zero (p := 3)
        (σ := ρ.subtypePerm (p := fun u => u ∈ S) (fun u => (hmem u).symm)) (by
          ext ⟨u, hu⟩
          rw [subtypePerm_pow]
          simpa [hS] using hu)
        (fun ⟨u, _⟩ h => hρ1 u (congrArg Subtype.val h))
      rwa [Fintype.card_coe] at h
    have hS2 : #S % 2 = 0 := by
      have hmem : ∀ u, u ∈ S ↔ A u ∈ S := by
        intro u
        simp only [hS, mem_filter, mem_univ, true_and]
        refine ⟨hAS u, fun h => ?_⟩
        have := hAS _ h
        rwa [← mul_apply A, hAA, one_apply] at this
      have h := card_mod_eq_zero (p := 2)
        (σ := A.subtypePerm (p := fun u => u ∈ S) (fun u => (hmem u).symm)) (by
          ext ⟨u, hu⟩
          simp [pow_two, hA, nbr_nbr])
        (fun ⟨u, _⟩ h => hAfix u (congrArg Subtype.val h))
      rwa [Fintype.card_coe] at h
    -- a long cycle has at least eight vertices
    have h8 : 8 ≤ #(G c) := by
      obtain ⟨u, hu⟩ : (G c).Nonempty := card_pos.1 (by omega)
      rw [hGiff] at hu
      set O4 := (range 4).image fun i => (ρ ^ i) u with hO4
      have hinj : Set.InjOn (fun i => (ρ ^ i) u) (range 4 : Finset ℕ) := by
        have key : ∀ i j : ℕ, i < j → j < 4 → (ρ ^ i) u ≠ (ρ ^ j) u := by
          intro i j hij hj e
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij.le
          rw [pow_add, mul_apply] at e
          have e' : (ρ ^ m) u = u := ((ρ ^ i).injective e).symm
          have : m = 1 ∨ m = 2 ∨ m = 3 := by omega
          rcases this with rfl | rfl | rfl
          · exact hρ1 u (by simpa using e')
          · exact hρ2 u e'
          · exact hu e'
        intro i hi j hj e
        rw [coe_range, Set.mem_Iio] at hi hj
        rcases lt_trichotomy i j with h | h | h
        exacts [absurd e (key i j h hj), h, absurd e.symm (key j i h hi)]
      have hO4card : #O4 = 4 := by rw [hO4, card_image_of_injOn hinj, card_range]
      have hdisj : Disjoint O4 (O4.image A) := by
        rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨j, -, rfl⟩ := mem_image.1 hv
        obtain ⟨w, hw, e⟩ := mem_image.1 hv'
        obtain ⟨i, -, rfl⟩ := mem_image.1 hw
        -- no point is carried by `A` into its own `ρ`-orbit
        have noA : ∀ (z : V) (m : ℕ), A z ≠ (ρ ^ (2 * m)) z := by
          intro z m h
          refine hAfix ((ρ ^ m) z) ((ρ ^ m).injective ?_)
          rw [hAρ' m z, h, two_mul, pow_add, mul_apply]
        have noB : ∀ (z : V) (m : ℕ), A z ≠ (ρ ^ (2 * m + 1)) z := by
          intro z m h
          refine hBfix ((ρ ^ m) z) ?_
          have h2 : A ((ρ ^ m) z) = ρ ((ρ ^ m) z) := by
            refine (ρ ^ m).injective ?_
            rw [hAρ' m z, h, show 2 * m + 1 = m + (1 + m) by omega, pow_add, mul_apply,
              pow_add, pow_one, mul_apply]
          rw [hρ, mul_apply] at h2
          exact (A.injective h2).symm
        have noO : ∀ (z : V) (m : ℕ), A z ≠ (ρ ^ m) z := by
          intro z m
          rcases Nat.even_or_odd' m with ⟨l, rfl | rfl⟩
          exacts [noA z l, noB z l]
        rcases le_total i j with hij | hij
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
          rw [add_comm, pow_add, mul_apply] at e
          exact noO _ _ e
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij
          rw [add_comm, pow_add, mul_apply] at e
          have := congrArg A e
          rw [← mul_apply A A, hAA, one_apply] at this
          exact noO ((ρ ^ j) u) m this.symm
      have hsub : O4 ∪ O4.image A ⊆ G c := by
        have hρG : ∀ i : ℕ, (ρ ^ i) u ∈ G c := by
          intro i
          rw [hGiff]
          intro h
          rw [← mul_apply, ← pow_add, add_comm, pow_add, mul_apply] at h
          exact hu ((ρ ^ i).injective h)
        intro v hv
        rcases mem_union.1 hv with hv | hv
        · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
          exact hρG i
        · obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
          obtain ⟨i, -, rfl⟩ := mem_image.1 hw
          have := (hGiff _).1 (hρG i)
          rw [hGiff]
          intro h
          have h' := hAS _ h
          rw [← mul_apply A A, hAA, one_apply] at h'
          exact this h'
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_image_of_injective _ A.injective, hO4card] at this
      exact this
    omega
  have hlower : 10 * #(K \ K1) ≤ #P := by
    rw [hPsum, mul_comm, ← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hG10).trans (sum_le_sum_of_subset sdiff_subset)
  have hK1card : 4 * #K1 ≤ ∑ c ∈ K, #(F c) := by
    rw [mul_comm, ← smul_eq_mul]
    exact (card_nsmul_le_sum _ _ _ hF4).trans (sum_le_sum_of_subset (filter_subset _ _))
  have hsplit : #(K \ K1) + #K1 = #K := card_sdiff_add_card_eq_card (filter_subset _ _)
  have hn10 : 10 ≤ n := by
    have := M.card
    omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn10
  have e1 : n - 1 = m + 9 := by omega
  have e2 : n * n - n = m * m + 19 * m + 90 := by
    have : n * n = m * m + 19 * m + 90 + n := by rw [hm]; ring
    omega
  have e3 : (n - 1) * (n - 1) = m * m + 18 * m + 81 := by rw [e1]; ring
  have e4 : n ^ 2 = m * m + 20 * m + 100 := by rw [hm]; ring
  rw [e3, e1] at hKcard
  rw [e2] at hFsum
  rw [e4] at hDsq
  omega

end Latin

/-! ## The main theorem -/

/-- Rows `a`, `b` of a proper colouring of order `3q + 1`, with `q ≥ 2`, always admit `q + 1`
columns outside `{a, b}` with distinct colours. -/
theorem not_noRainbow {V C : Type*} [Fintype V] [DecidableEq V] {c : V → V → C} {q : ℕ}
    (h : Table c) (hV : Fintype.card V = 3 * q + 1) (hq : 2 ≤ q) : ¬ NoRainbow c q := by
  classical
  intro hr
  obtain ⟨L, hs, hi, hn⟩ := exists_latin h hV hr hq
  exact (⟨L, hs, hi, hn, hV, hq⟩ : Latin V q).impossible

/-- **Main theorem.** For `t ≥ 3`, every proper edge-colouring of the complete graph on
`3t - 2` vertices, with colours of any type, contains a rainbow `K_{2,t}`. -/
theorem exists_rainbow_of_card {V C : Type*} [Fintype V] {t : ℕ} (ht : 3 ≤ t)
    (hV : Fintype.card V = 3 * t - 2) (c : Sym2 V → C)
    (hc : IsProperColoring (⊤ : SimpleGraph V) c) :
    HasRainbowCopy ⊤ (biclique 2 t) c := by
  classical
  have htab : Table fun a b => c s(a, b) :=
    ⟨fun a b => by rw [Sym2.eq_swap], fun u v w h1 h2 h3 => hc u v w h1 h2 h3⟩
  have h := not_noRainbow (q := t - 1) htab (by omega) (by omega)
  simp only [NoRainbow, not_forall, not_le] at h
  obtain ⟨a, b, hab, I, ha, hb, hI, hcard⟩ := h
  obtain ⟨y⟩ : Nonempty (Fin t ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin, Fintype.card_coe]; omega)
  set x : Fin 2 → V := ![a, b] with hx
  have hxI : ∀ i j, x i ≠ (y j : V) := by
    intro i j e
    fin_cases i
    · have h' : (y j : V) = a := by simpa [hx] using e.symm
      exact ha (h' ▸ (y j).2)
    · have h' : (y j : V) = b := by simpa [hx] using e.symm
      exact hb (h' ▸ (y j).2)
  refine hasRainbowCopy_of_rows x (fun j => (y j : V)) ?_
    (Subtype.val_injective.comp y.injective) (fun i j => hxI i j) ?_
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp_all
  · rintro ⟨i, j⟩ ⟨i', j'⟩ e
    have hrow : ∀ (i : Fin 2) (j j' : Fin t), c s(x i, y j) = c s(x i, y j') → j = j' := by
      intro i j j' e
      by_contra hne
      exact hc _ _ _ (hxI i j) (hxI i j') (fun h => hne (y.injective (Subtype.ext h))) e
    have hcol : ∀ j j' : Fin t, c s(a, y j) ≠ c s(b, y j') := by
      intro j j' e
      exact hI _ (y j').2 _ (y j).2 e.symm
    have hii : i = i' := by
      fin_cases i <;> fin_cases i'
      · rfl
      · exact absurd (by simpa [hx] using e) (hcol j j')
      · exact absurd (by simpa [hx] using e.symm) (hcol j' j)
      · rfl
    subst hii
    exact Prod.ext rfl (hrow i j j' e)

theorem forces_complete {t : ℕ} (ht : 3 ≤ t) :
    Forces (⊤ : SimpleGraph (Fin (3 * t - 2))) (biclique 2 t) :=
  fun c hc => exists_rainbow_of_card ht (Fintype.card_fin _) c hc

private lemma maxDegree_top_fin (n : ℕ) (hn : 0 < n)
    [DecidableRel (⊤ : SimpleGraph (Fin n)).Adj] :
    (⊤ : SimpleGraph (Fin n)).maxDegree = n - 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h : (⊤ : SimpleGraph (Fin n)).IsRegularOfDegree (n - 1) := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    have : (⊤ : SimpleGraph (Fin n)).neighborFinset v = univ.erase v := by
      ext w; simp [eq_comm]
    rw [this, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
  exact h.maxDegree_eq

/-- `AR_d(K_{2,t}) ≤ 3t - 3`, witnessed by the complete graph on `3t - 2` vertices. -/
theorem mem_degreeForcing {t : ℕ} (ht : 3 ≤ t) : 3 * t - 3 ∈ degreeForcing (biclique 2 t) := by
  refine ⟨3 * t - 2, ⊤, inferInstance, ?_, forces_complete ht⟩
  rw [maxDegree_top_fin _ (by omega)]
  omega

theorem ARd_le {t : ℕ} (ht : 3 ≤ t) : ARd (biclique 2 t) ≤ 3 * t - 3 :=
  Nat.sInf_le (mem_degreeForcing ht)

theorem AR_le {t : ℕ} (ht : 3 ≤ t) : AR (biclique 2 t) ≤ 3 * t - 2 :=
  Nat.sInf_le (forces_complete ht)

/-- The maximum degree of any finite forcing graph, on any vertex type, is counted by `AR_d`:
`degreeForcing` loses nothing by using the vertex types `Fin m`. -/
theorem maxDegree_mem_degreeForcing {V W : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (h : Forces G H) :
    G.maxDegree ∈ degreeForcing H := by
  classical
  let e := (Fintype.equivFin V).symm
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.comap e
  let i : G' ≃g G := Iso.comap e G
  refine ⟨_, G', inferInstance, i.maxDegree_eq, fun c hc => ?_⟩
  obtain ⟨φ, hφ, hr⟩ := h (fun x => c (x.map i.symm)) fun u v w huv huw hvw =>
    hc (i.symm u) (i.symm v) (i.symm w) (i.symm.map_adj_iff.2 huv) (i.symm.map_adj_iff.2 huw)
      (i.symm.injective.ne hvw)
  refine ⟨i.symm.toHom.comp φ, i.symm.injective.comp hφ, fun a ha b hb hab => hr ha hb ?_⟩
  change c ((a.map φ).map i.symm) = c ((b.map φ).map i.symm)
  rw [Sym2.map_map, Sym2.map_map]
  exact hab

/-! ## The balanced bipartite host -/

/-- `K_{3t-2,3t-2}` forces a rainbow `K_{2,t}` for every `t ≥ 2`. -/
theorem forces_balanced {t : ℕ} (ht : 2 ≤ t) :
    Forces (completeBipartiteGraph (Fin (3 * t - 2)) (Fin (3 * t - 2))) (biclique 2 t) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 3 * t - 2 := ⟨_, rfl⟩
  rw [← hn]
  intro c hc
  set a : Fin n := ⟨0, by omega⟩ with ha
  set b : Fin n := ⟨1, by omega⟩ with hb
  have hab : a ≠ b := by simp [ha, hb, Fin.ext_iff]
  let col : Fin n → Fin n → ℕ := fun x y => c s(Sum.inl x, Sum.inr y)
  have hrow : ∀ x y y', col x y = col x y' → y = y' := by
    intro x y y' e
    by_contra h
    exact hc (Sum.inl x) (Sum.inr y) (Sum.inr y') (by simp) (by simp) (by simpa using h) e
  have hcolm : ∀ y x x', col x y = col x' y → x = x' := by
    intro y x x' e
    by_contra h
    refine hc (Sum.inr y) (Sum.inl x) (Sum.inl x') (by simp) (by simp) (by simpa using h) ?_
    rw [Sym2.eq_swap, Sym2.eq_swap (a := Sum.inr y)]
    exact e
  obtain ⟨I, -, hind, hcard⟩ := exists_indep (fun x y => col b x = col a y)
    (fun x y z h1 h2 => hrow a y z (h1.symm.trans h2))
    (fun x y z h1 h2 => hrow b x y (h1.trans h2.symm))
    (fun x h => hab (hcolm x _ _ h).symm) univ
  have hIcard : t ≤ #I := by
    rw [card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨y⟩ : Nonempty (Fin t ↪ I) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, Fintype.card_coe])
  set x : Fin 2 → Fin n := ![a, b] with hx
  refine hasRainbowCopy_of_rows (fun i => Sum.inl (x i)) (fun j => Sum.inr (y j : Fin n)) ?_
    (Sum.inr_injective.comp (Subtype.val_injective.comp y.injective)) (fun i j => by simp) ?_
  · intro i j e
    have e' := Sum.inl_injective e
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (show a = b by simpa [hx] using e') hab
    · exact absurd (show b = a by simpa [hx] using e') hab.symm
    · rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ e
    have e' : col (x i) (y j) = col (x i') (y j') := e
    have hcross : ∀ j j' : Fin t, col a (y j) ≠ col b (y j') := fun j j' h =>
      hind _ (y j').2 _ (y j).2 h.symm
    have hii : i = i' := by
      fin_cases i <;> fin_cases i'
      · rfl
      · exact absurd (by simpa [hx] using e') (hcross j j')
      · exact absurd (by simpa [hx] using e'.symm) (hcross j' j)
      · rfl
    subst hii
    exact Prod.ext rfl (y.injective (Subtype.ext (hrow _ _ _ e')))

theorem f_le {t : ℕ} (ht : 2 ≤ t) : f 2 t ≤ 3 * t - 2 :=
  Nat.sInf_le (forces_balanced ht)

/-! ## The ternary sum colouring and sharpness -/

/-- `𝔽₃^{r+1}`, of order `3 · 3^r`. -/
abbrev Ternary (r : ℕ) := Fin (r + 1) → ZMod 3

private lemma card_ternary (r : ℕ) : Fintype.card (Ternary r) = 3 * 3 ^ r := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, pow_succ, mul_comm]

private lemma three_smul_ternary {r : ℕ} (d : Ternary r) : d + d + d = 0 := by
  funext i
  have : ∀ x : ZMod 3, x + x + x = 0 := by decide
  exact this (d i)

/-- In the sum table on `𝔽₃^{r+1}` no two rows see `3^r + 1` columns with distinct sums. -/
theorem ternary_no_rainbow {r : ℕ} (x : Fin 2 → Ternary r) (y : Fin (3 ^ r + 1) → Ternary r)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    ¬ Function.Injective fun p : Fin 2 × Fin (3 ^ r + 1) => x p.1 + y p.2 := by
  intro h
  set d := x 1 - x 0 with hd
  have hd0 : d ≠ 0 := by
    rw [hd, sub_ne_zero]
    exact fun e => absurd (hx e) (by decide)
  have hcross : ∀ i j, y i ≠ y j + d := by
    intro i j e
    have : x 0 + y i = x 1 + y j := by rw [e, hd]; abel
    have := h (a₁ := (0, i)) (a₂ := (1, j)) this
    simp at this
  have hdd : d + d = -d := eq_neg_of_add_eq_zero_left (three_smul_ternary d)
  let g : Fin 3 × Fin (3 ^ r + 1) → Ternary r := fun p => y p.2 + ![0, d, -d] p.1
  have hg : Function.Injective g := by
    rintro ⟨k, i⟩ ⟨l, j⟩ e
    simp only [g] at e
    have h1 : ∀ i j, y i + d ≠ y j := fun i j e => hcross j i e.symm
    have h2 : ∀ i j, y i + -d ≠ y j := fun i j e => hcross i j (by rw [← e]; abel)
    have h3 : ∀ i j, y i + d ≠ y j + -d := by
      intro i j e
      refine hcross i j ?_
      have : y j = y i + d + d := by rw [e]; abel
      rw [this, add_assoc (y i), hdd]
      abel
    fin_cases k <;> fin_cases l <;> simp at e
    · rw [hy e]
    · exact (h1 j i e.symm).elim
    · exact (h2 j i e.symm).elim
    · exact (h1 i j e).elim
    · rw [hy e]
    · exact (h3 i j e).elim
    · exact (h2 i j e).elim
    · exact (h3 j i e.symm).elim
    · rw [hy e]
  have := Fintype.card_le_of_injective g hg
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_ternary] at this
  omega

/-- The sum colouring, on any vertex set labelled by `𝔽₃^{r+1}`. -/
private lemma not_forces_of_labelling {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ}
    (g : V → Ternary r) (hg : ∀ u v w, G.Adj u v → G.Adj u w → g v = g w → v = w)
    (hside : ∀ (x : Fin 2 → V) (y : Fin (3 ^ r + 1) → V), Function.Injective x →
      Function.Injective y → (∀ i j, G.Adj (x i) (y j)) →
      Function.Injective (g ∘ x) ∧ Function.Injective (g ∘ y)) :
    ¬ Forces G (biclique 2 (3 ^ r + 1)) := by
  intro h
  let c : Sym2 V → Ternary r :=
    Sym2.lift ⟨fun u v => g u + g v, fun u v => add_comm _ _⟩
  have hc : IsProperColoring G c := by
    intro u v w huv huw hvw e
    exact hvw (hg u v w huv huw (add_left_cancel e))
  obtain ⟨x, y, hx, hy, hadj, hinj⟩ := rows_of_hasRainbowCopy (h.hasRainbowCopy c hc)
  obtain ⟨h1, h2⟩ := hside x y hx hy hadj
  exact ternary_no_rainbow (g ∘ x) (g ∘ y) h1 h2 hinj

/-- No complete graph of order at most `3 · 3^r` forces a rainbow `K_{2,3^r+1}`. -/
theorem not_forces_complete {r n : ℕ} (hn : n ≤ 3 * 3 ^ r) :
    ¬ Forces (⊤ : SimpleGraph (Fin n)) (biclique 2 (3 ^ r + 1)) := by
  obtain ⟨g⟩ : Nonempty (Fin n ↪ Ternary r) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, card_ternary])
  exact not_forces_of_labelling g (fun _ _ _ _ _ e => g.injective e)
    (fun x y hx hy _ => ⟨g.injective.comp hx, g.injective.comp hy⟩)

/-- No `K_{n,n}` with `n ≤ 3 · 3^r` forces a rainbow `K_{2,3^r+1}`, in either orientation. -/
theorem not_forces_balanced {r n : ℕ} (hn : n ≤ 3 * 3 ^ r) :
    ¬ Forces (completeBipartiteGraph (Fin n) (Fin n)) (biclique 2 (3 ^ r + 1)) := by
  obtain ⟨g⟩ : Nonempty (Fin n ↪ Ternary r) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin, card_ternary])
  have hside : ∀ u v w : Fin n ⊕ Fin n, (completeBipartiteGraph (Fin n) (Fin n)).Adj u v →
      (completeBipartiteGraph (Fin n) (Fin n)).Adj u w →
      Sum.elim g g v = Sum.elim g g w → v = w := by
    intro u v w huv huw e
    rcases u with u | u <;> rcases v with v | v <;> rcases w with w | w <;>
      simp [completeBipartiteGraph_adj] at huv huw <;> exact congrArg _ (g.injective e)
  refine not_forces_of_labelling (Sum.elim g g) hside fun x y hx hy hadj => ⟨?_, ?_⟩
  · intro i j e
    exact hx (hside (y 0) (x i) (x j) (hadj i 0).symm (hadj j 0).symm e)
  · intro i j e
    exact hy (hside (x 0) (y i) (y j) (hadj 0 i) (hadj 0 j) e)

/-- **Exact local threshold.** For `t = 3^r + 1` with `r ≥ 1`, `AR(K_{2,t}) = 3t - 2`: the
orders forcing a rainbow `K_{2,t}` have least element `3t - 2`. -/
theorem isLeast_localForcing {r : ℕ} (hr : 1 ≤ r) :
    IsLeast (localForcing (biclique 2 (3 ^ r + 1))) (3 * (3 ^ r + 1) - 2) := by
  have h3 : 3 ≤ 3 ^ r := le_self_pow₀ (by norm_num) (by omega)
  refine ⟨forces_complete (by omega), fun n hn => ?_⟩
  by_contra h
  exact not_forces_complete (r := r) (n := n) (by omega) hn

/-- **Exact balanced threshold.** For `t = 3^r + 1`, `f(2,t) = 3t - 2`. -/
theorem isLeast_balancedForcing (r : ℕ) :
    IsLeast (balancedForcing (biclique 2 (3 ^ r + 1))) (3 * (3 ^ r + 1) - 2) := by
  have h1 : 1 ≤ 3 ^ r := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨forces_balanced (by omega), fun n hn => ?_⟩
  by_contra h
  exact not_forces_balanced (r := r) (n := n) (by omega) hn

/-- **The strict comparison.** For `t = 3^r + 1` with `r ≥ 1`,
`AR_d(K_{2,t}) ≤ 3t - 3 < 3t - 2 = AR(K_{2,t}) = f(2,t)`. -/
theorem comparison {r : ℕ} (hr : 1 ≤ r) :
    let t := 3 ^ r + 1
    ARd (biclique 2 t) ≤ 3 * t - 3 ∧ 3 * t - 3 < 3 * t - 2 ∧
      3 * t - 2 = AR (biclique 2 t) ∧ AR (biclique 2 t) = f 2 t := by
  intro t
  have h3 : 3 ≤ 3 ^ r := le_self_pow₀ (by norm_num) (by omega)
  have ht : 3 ≤ t := by omega
  have h1 : AR (biclique 2 t) = 3 * t - 2 := (isLeast_localForcing hr).csInf_eq
  have h2 : f 2 t = 3 * t - 2 := (isLeast_balancedForcing r).csInf_eq
  exact ⟨ARd_le ht, by omega, h1.symm, h1.trans h2.symm⟩

/-- The first inequality `AR_d(K_{2,t}) ≤ f(2,t)` is strict for infinitely many `t`. -/
theorem infinite_strict : {t : ℕ | ARd (biclique 2 t) < f 2 t}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun r : ℕ => 3 ^ (r + 1) + 1) ?_ ?_
  · intro a b h
    simpa using Nat.pow_right_injective (by norm_num : 2 ≤ 3) (Nat.add_right_cancel h)
  · intro r
    obtain ⟨h1, h2, h3, h4⟩ := comparison (r := r + 1) (by omega)
    exact h1.trans_lt (h2.trans_eq (h3.trans h4))

open Classical in
/-- The first example: `K_10` forces a rainbow `K_{2,4}` and `K_{9,9}` does not, although both
have maximum degree nine. -/
theorem example_K24 :
    Forces (⊤ : SimpleGraph (Fin 10)) (biclique 2 4) ∧
      ¬ Forces (completeBipartiteGraph (Fin 9) (Fin 9)) (biclique 2 4) ∧
      (⊤ : SimpleGraph (Fin 10)).maxDegree = 9 ∧
      (completeBipartiteGraph (Fin 9) (Fin 9)).maxDegree = 9 := by
  refine ⟨forces_complete (t := 4) (by norm_num), not_forces_balanced (r := 1) (n := 9)
    (by norm_num), maxDegree_top_fin 10 (by norm_num), ?_⟩
  have h : (completeBipartiteGraph (Fin 9) (Fin 9)).IsRegularOfDegree 9 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    rcases v with i | i
    · have : (completeBipartiteGraph (Fin 9) (Fin 9)).neighborFinset (Sum.inl i) =
          univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext w; rcases w with w | w <;> simp [completeBipartiteGraph_adj]
      rw [this, card_map, card_univ, Fintype.card_fin]
    · have : (completeBipartiteGraph (Fin 9) (Fin 9)).neighborFinset (Sum.inr i) =
          univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
        ext w; rcases w with w | w <;> simp [completeBipartiteGraph_adj]
      rw [this, card_map, card_univ, Fintype.card_fin]
  exact h.maxDegree_eq

/-! ### Further written statements -/

section Further

/-- Inequality (1) of Gilboa and Hefetz, `AR_d(H) ≤ AR(H) - 1`, whenever some complete graph
forces `H` (otherwise `AR` is the junk value `sInf ∅ = 0`). -/
theorem ARd_le_AR_sub_one {W : Type*} (H : SimpleGraph W) (h : (localForcing H).Nonempty) :
    ARd H ≤ AR H - 1 := by
  classical
  have hF : Forces (⊤ : SimpleGraph (Fin (AR H))) H := Nat.sInf_mem h
  refine (Nat.sInf_le (maxDegree_mem_degreeForcing hF)).trans ?_
  refine maxDegree_le_of_forall_degree_le _ _ fun v => ?_
  have := (⊤ : SimpleGraph (Fin (AR H))).degree_lt_card_verts v
  rw [Fintype.card_fin] at this
  omega

/-- The `K_{3,3}` step of the written proof, for any symmetric table with injective rows.
The columns `u`, `v`, `w` carry the rows `a : A B C` and `b : B C A`.  If `p u v` and `p v w`
have the three-cycles `(a b x)` and `(a b y)`, then `x = y` and row `x` reads `C A B` on the
three columns, completing the `3 × 3` pattern (the six-cycles of the written proof are read off
from that pattern). The letter `K` stands for the colour `C` of the written proof. -/
theorem reversed_pair_k33 {V C : Type*} {L : V → V → C} (hs : ∀ i j, L i j = L j i)
    (hinj : ∀ i, Function.Injective (L i)) {u v w x y : V} {A B K : C}
    (hux : L u x = K) (hvx : L v x = A) (hvy : L v y = A) (hwy : L w y = B) :
    x = y ∧ L x u = K ∧ L x v = A ∧ L x w = B := by
  have hxy : x = y := hinj v (hvx.trans hvy.symm)
  subst hxy
  exact ⟨rfl, (hs _ _).trans hux, (hs _ _).trans hvx, (hs _ _).trans hwy⟩

namespace Latin

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ} (M : Latin V q)

/-- The pointwise form of the claim of the written proof: if the path `a, w, b` is long and its
centre lies on an outside three-cycle of `p a b`, then the consecutive pair `a, b` lies on an
outside five-cycle for the other two columns of that three-cycle. -/
theorem reverse_five {a b w : V} (hab : a ≠ b) (hwa : w ≠ a) (hwb : w ≠ b)
    (h3 : (M.p a b ^ 3) w = w) (hlong : M.Long (M.L w a) (M.L w b) w) :
    (M.p (M.p a b w) ((M.p a b ^ 2) w) ^ 5) a = a ∧
      M.p (M.p a b w) ((M.p a b ^ 2) w) a = b := by
  obtain ⟨hst, hsa, hta, h3'⟩ := M.reverse hab hwa hwb h3 hlong
  set s := M.p a b w with hs
  set t := (M.p a b ^ 2) w with ht
  have hb : M.p s t a = b := by
    have : M.L a t = M.L b s := by rw [ht, pow_two, mul_apply, ← hs, L_p]
    rw [p_eq_iff, M.symm s, M.symm t, this]
  refine ⟨?_, hb⟩
  have h2 : (M.p s t ^ 2) a ≠ a := by
    intro h
    rw [pow_two, mul_apply, hb, p_eq_iff] at h
    have h' : t = w := by
      refine M.inj b ?_
      rw [M.symm b t, ← h, M.symm s]
      exact (M.p_eq_iff _ _ _ _).1 hs.symm
    have : (M.p a b ^ 2) w = w := by rw [← ht, h']
    exact hlong.1 ((M.four_iff _ _ _).2 this)
  exact (((M.outside hst).1 a hsa.symm hta.symm).resolve_left h2).resolve_left h3'

end Latin

end Further

end GilboaHefetzDegree
