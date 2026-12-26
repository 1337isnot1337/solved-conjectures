import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic

/-!
# The smallest connected residually complete graphs

A graph is `m`-`K_n`-residual if every sequence of fewer than `m` closed-neighbourhood deletions
leaves a nonempty graph and every sequence of `m` deletions leaves `K_n`.

Main results:

* `connected_residual_minimum`: for `m, n > 0` and `n > 2m(m+1)` the graph `K_{m+1} □ K_{n+m}`
  is connected `m`-`K_n`-residual, every finite connected `m`-`K_n`-residual graph has at least
  `(m+1)(n+m)` vertices, and equality holds exactly for graphs isomorphic to the product. This
  answers Conjecture 2 of Erdős, Harary and Klawe on eventual uniqueness.
* `cutoff_bounds`: for `m > 0` there is a least `P` such that the product is the unique connected
  minimizer for all `n ≥ P`, and `1 + max (2(m+1)) ⌊(m²+1)/2⌋ ≤ P ≤ 2m(m+1) + 1`.
  `cutoff_one` gives `P = 5` for `m = 1`.
* `tie`, `quadratic`: the two families of graphs behind the lower bound. `example3_res` proves
  that Example 3 of Erdős, Harary and Klawe is `m`-`K_2`-residual.
* `marked_cliques`: the weaker property "a clique with at least `n` vertices" allows fewer
  vertices.

The classification follows the written proof in
`results/erdos-harary-klawe-residual-graphs/PROOF.md`; its averaging step is deterministic here.
-/

namespace HararyKlaweResidualGraphs

open Finset

/-! ## Definitions -/

/-- After any sequence of `k` further moves inside `S` the graph is `K_n`, and every shorter
sequence leaves a nonempty graph. A move at `v ∈ S` keeps the non-neighbours of `v` other than
`v`. -/
def ResidualOn {V : Type*} (G : SimpleGraph V) (n : ℕ) : ℕ → Set V → Prop
  | 0, S => Nonempty (SimpleGraph.Iso (G.induce S) (SimpleGraph.completeGraph (Fin n)))
  | k + 1, S =>
      S.Nonempty ∧ ∀ v ∈ S, ResidualOn G n k {w ∈ S | w ≠ v ∧ ¬ G.Adj v w}

/-- A connected `m`-`K_n`-residual graph. -/
def IsConnectedResidual (m n : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧ ResidualOn G n m Set.univ

/-- The Cartesian product `K_{m+1} □ K_{n+m}`. -/
def productGraph (m n : ℕ) : SimpleGraph (Fin (m + 1) × Fin (n + m)) :=
  SimpleGraph.boxProd (SimpleGraph.completeGraph (Fin (m + 1)))
    (SimpleGraph.completeGraph (Fin (n + m)))

lemma productGraph_adj {m n : ℕ} (a b : Fin (m + 1) × Fin (n + m)) :
    (productGraph m n).Adj a b ↔ a.1 ≠ b.1 ∧ a.2 = b.2 ∨ a.2 ≠ b.2 ∧ a.1 = b.1 := by
  simp [productGraph, SimpleGraph.completeGraph]

/-! ## Independent sets -/

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Independent finite sets. -/
def Indep (I : Finset V) : Prop := ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b

/-- The vertices surviving the moves made at the members of `I`. -/
def rem (I : Finset V) : Finset V := univ.filter fun w => ∀ v ∈ I, w ≠ v ∧ ¬ G.Adj v w

/-- The residual property in terms of independent sets. -/
structure Res (m n : ℕ) : Prop where
  ne : ∀ I, Indep G I → I.card < m → (rem G I).Nonempty
  last : ∀ I, Indep G I → I.card = m → (rem G I).card = n ∧ G.IsClique (rem G I : Set V)

variable {G}

lemma mem_rem {I : Finset V} {w : V} : w ∈ rem G I ↔ ∀ v ∈ I, w ≠ v ∧ ¬ G.Adj v w := by
  simp [rem]

@[simp] lemma rem_empty : rem G ∅ = univ := by ext; simp [mem_rem]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
@[simp] lemma indep_empty : Indep G ∅ := by simp [Indep]

lemma rem_insert (a : V) (I : Finset V) :
    rem G (insert a I) = (rem G I).filter fun w => w ≠ a ∧ ¬ G.Adj a w := by
  ext w
  simp only [mem_rem, mem_filter, forall_mem_insert]
  tauto

lemma indep_insert {a : V} {I : Finset V} (hI : Indep G I) (ha : a ∈ rem G I) :
    Indep G (insert a I) := by
  rw [mem_rem] at ha
  intro x hx y hy h
  rcases mem_insert.1 hx with hxa | hx' <;> rcases mem_insert.1 hy with hya | hy'
  · rw [hxa, hya] at h
    exact G.irrefl h
  · rw [hxa] at h
    exact (ha y hy').2 h.symm
  · rw [hya] at h
    exact (ha x hx').2 h
  · exact hI x hx' y hy' h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Indep.mono {I J : Finset V} (hI : Indep G I) (h : J ⊆ I) : Indep G J :=
  fun a ha b hb => hI a (h ha) b (h hb)

lemma notMem_of_mem_rem {a : V} {I : Finset V} (ha : a ∈ rem G I) : a ∉ I :=
  fun h => (mem_rem.1 ha a h).1 rfl

lemma mem_rem_of_indep {a : V} {I : Finset V} (hI : Indep G I) (ha : a ∈ I) :
    a ∈ rem G (I.erase a) :=
  mem_rem.2 fun v hv => ⟨(ne_of_mem_erase hv).symm, hI v (mem_of_mem_erase hv) a ha⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma induce_iso_iff (n : ℕ) (S : Set V) (s : Finset V) (hs : ∀ x, x ∈ S ↔ x ∈ s) :
    Nonempty (SimpleGraph.Iso (G.induce S) (SimpleGraph.completeGraph (Fin n))) ↔
      s.card = n ∧ G.IsClique (s : Set V) := by
  have e : S ≃ s := Equiv.subtypeEquivRight hs
  constructor
  · rintro ⟨f⟩
    refine ⟨?_, ?_⟩
    · have h := Fintype.card_congr (e.symm.trans f.toEquiv)
      simpa using h
    · intro x hx y hy hxy
      have hx' : x ∈ S := (hs x).2 hx
      have hy' : y ∈ S := (hs y).2 hy
      have hne : f ⟨x, hx'⟩ ≠ f ⟨y, hy'⟩ :=
        fun h => hxy (congrArg Subtype.val (f.injective h))
      have h2 : (SimpleGraph.completeGraph (Fin n)).Adj (f ⟨x, hx'⟩) (f ⟨y, hy'⟩) := hne
      exact f.map_adj_iff.1 h2
  · rintro ⟨hc, hcl⟩
    refine ⟨⟨e.trans (s.equivFinOfCardEq hc), ?_⟩⟩
    intro x y
    constructor
    · intro h
      have hne : x.1 ≠ y.1 := fun h' => h (by rw [Subtype.ext h'])
      exact hcl ((hs x.1).1 x.2) ((hs y.1).1 y.2) hne
    · intro h h'
      exact G.irrefl (show G.Adj x.1 x.1 by
        have : x = y := (e.trans (s.equivFinOfCardEq hc)).injective h'
        subst this; exact h)

lemma res_of_residualOn {m n : ℕ} (h : ResidualOn G n m Set.univ) : Res G m n := by
  have key : ∀ I : Finset V, Indep G I → I.card ≤ m →
      ResidualOn G n (m - I.card) (rem G I : Set V) := by
    intro I
    induction I using Finset.induction with
    | empty => intro _ _; simpa using h
    | insert a I ha ih =>
      intro hI hc
      rw [card_insert_of_notMem ha] at hc ⊢
      have hI' : Indep G I := hI.mono (subset_insert _ _)
      have hr := ih hI' (by omega)
      rw [show m - I.card = (m - (I.card + 1)) + 1 by omega] at hr
      have hamem : a ∈ rem G I := mem_rem.2 fun v hv =>
        ⟨fun h => ha (h ▸ hv), hI v (mem_insert_of_mem hv) a (mem_insert_self _ _)⟩
      have := hr.2 a hamem
      convert this using 1
      ext w
      rw [rem_insert]
      simp
  constructor
  · intro I hI hc
    have := key I hI hc.le
    rw [show m - I.card = (m - I.card - 1) + 1 by omega] at this
    exact this.1
  · intro I hI hc
    have := key I hI hc.le
    rw [show m - I.card = 0 by omega] at this
    exact (induce_iso_iff n _ (rem G I) (by simp)).1 this

lemma residualOn_of_res {m n : ℕ} (h : Res G m n) : ResidualOn G n m Set.univ := by
  have key : ∀ (k : ℕ) (I : Finset V), Indep G I → I.card + k = m →
      ResidualOn G n k (rem G I : Set V) := by
    intro k
    induction k with
    | zero =>
      intro I hI hc
      exact (induce_iso_iff n _ (rem G I) (by simp)).2 (h.last I hI (by omega))
    | succ k ih =>
      intro I hI hc
      refine ⟨h.ne I hI (by omega), fun v hv => ?_⟩
      have hv' : v ∈ rem G I := hv
      have := ih (insert v I) (indep_insert hI hv')
        (by rw [card_insert_of_notMem (notMem_of_mem_rem hv')]; omega)
      convert this using 1
      ext w
      rw [rem_insert]
      simp
  simpa using key m ∅ indep_empty (by simp)

/-! ## Recovering the rows -/

section Rows

variable {m n : ℕ}

/-- Every independent set of size at most `m` extends to one of size `m + 1`. -/
lemma extend_full (h : Res G m n) (hn : 0 < n) (I : Finset V) (hI : Indep G I)
    (hc : I.card ≤ m + 1) : ∃ T, I ⊆ T ∧ Indep G T ∧ T.card = m + 1 := by
  induction hk : m + 1 - I.card generalizing I with
  | zero => exact ⟨I, Subset.rfl, hI, by omega⟩
  | succ k ih =>
    have hne : (rem G I).Nonempty := by
      rcases lt_or_eq_of_le (show I.card ≤ m by omega) with hl | he
      · exact h.ne I hI hl
      · exact card_pos.1 (by rw [(h.last I hI he).1]; exact hn)
    obtain ⟨a, ha⟩ := hne
    have hcard := card_insert_of_notMem (notMem_of_mem_rem ha)
    obtain ⟨T, hT, hTI, hTc⟩ := ih (insert a I) (indep_insert hI ha) (by omega) (by omega)
    exact ⟨T, (subset_insert _ _).trans hT, hTI, hTc⟩

lemma indep_card_le (h : Res G m n) (I : Finset V) (hI : Indep G I) : I.card ≤ m + 1 := by
  by_contra hc
  obtain ⟨J, hJI, hJ⟩ := exists_subset_card_eq (s := I) (n := m) (by omega)
  have hcl := (h.last J (hI.mono hJI) hJ).2
  have h2 : 1 < (I \ J).card := by rw [card_sdiff_of_subset hJI]; omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 h2
  rw [mem_sdiff] at hx hy
  have hmem : ∀ z, z ∈ I → z ∉ J → z ∈ (rem G J : Set V) := fun z hz hzJ =>
    mem_rem.2 fun v hv => ⟨fun e => hzJ (e ▸ hv), hI v (hJI hv) z hz⟩
  exact hI x hx.1 y hy.1 (hcl (hmem x hx.1 hx.2) (hmem y hy.1 hy.2) hxy)

/-- The rows: a partition into `m + 1` cliques, each with at least `n` vertices, together with
the degree bound `deg v ≤ n - 1 + m(m+1)`. -/
lemma exists_rows (h : Res G m n) (hm : 0 < m) (hn : 2 * m * (m + 1) < n)
    (hcard : Fintype.card V ≤ (m + 1) * (n + m)) :
    (∀ v, (univ.filter (G.Adj v)).card + 1 ≤ n + m * (m + 1)) ∧
    ∃ row : V → Fin (m + 1), (∀ u v, u ≠ v → row u = row v → G.Adj u v) ∧
      ∀ k, n ≤ (univ.filter fun v => row v = k).card := by
  set s := m * (m + 1) with hs
  have hsn : 2 * s < n := by rw [hs, ← mul_assoc]; exact hn
  have hn0 : 0 < n := by omega
  have htot : (m + 1) * (n + m) = (m + 1) * n + s := by rw [hs]; ring
  -- the cliques attached to an independent set of full size
  have hB : ∀ A : Finset V, Indep G A → A.card = m + 1 →
      (∀ a ∈ A, (rem G (A.erase a)).card = n ∧ G.IsClique (rem G (A.erase a) : Set V)) ∧
      (univ \ A.biUnion fun a => rem G (A.erase a)).card ≤ s := by
    intro A hA hAc
    have h1 : ∀ a ∈ A, (rem G (A.erase a)).card = n ∧
        G.IsClique (rem G (A.erase a) : Set V) := fun a ha =>
      h.last _ (hA.mono (erase_subset _ _)) (by rw [card_erase_of_mem ha]; omega)
    refine ⟨h1, ?_⟩
    have hd : (A : Set V).PairwiseDisjoint fun a => rem G (A.erase a) := by
      intro a ha b hb hab
      change Disjoint (rem G (A.erase a)) (rem G (A.erase b))
      rw [disjoint_left]
      intro w hwa hwb
      have hw : w ∈ rem G A := by
        refine mem_rem.2 fun v hv => ?_
        by_cases hva : v = a
        · exact mem_rem.1 hwb v (mem_erase.2 ⟨hva ▸ hab, hv⟩)
        · exact mem_rem.1 hwa v (mem_erase.2 ⟨hva, hv⟩)
      have := indep_card_le h _ (indep_insert hA hw)
      rw [card_insert_of_notMem (notMem_of_mem_rem hw)] at this
      omega
    rw [card_sdiff_of_subset (subset_univ _), card_biUnion hd,
      sum_congr rfl fun a ha => (h1 a ha).1,
      sum_const, smul_eq_mul, hAc, card_univ]
    omega
  have hfull : ∀ v : V, ∃ A : Finset V, v ∈ A ∧ Indep G A ∧ A.card = m + 1 := by
    intro v
    obtain ⟨A, h1, h2, h3⟩ := extend_full h hn0 {v} (by simp [Indep]) (by simp)
    exact ⟨A, singleton_subset_iff.1 h1, h2, h3⟩
  have hdeg : ∀ v, (univ.filter (G.Adj v)).card + 1 ≤ n + s := by
    intro v
    obtain ⟨A, hvA, hA, hAc⟩ := hfull v
    obtain ⟨h1, h2⟩ := hB A hA hAc
    have hsub : univ.filter (G.Adj v) ⊆
        (rem G (A.erase v)).erase v ∪ (univ \ A.biUnion fun a => rem G (A.erase a)) := by
      intro w hw
      rw [mem_filter] at hw
      rw [mem_union, mem_sdiff, mem_biUnion]
      by_cases hwB : ∃ a ∈ A, w ∈ rem G (A.erase a)
      · obtain ⟨a, ha, hwa⟩ := hwB
        left
        have hav : a = v := by
          by_contra hav
          exact (mem_rem.1 hwa v (mem_erase.2 ⟨Ne.symm hav, hvA⟩)).2 hw.2
        subst hav
        exact mem_erase.2 ⟨fun e => G.irrefl (e ▸ hw.2), hwa⟩
      · exact Or.inr ⟨mem_univ _, hwB⟩
    have := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_erase_of_mem (mem_rem_of_indep hA hvA), (h1 v hvA).1] at this
    omega
  have hclq : ∀ v : V, ∃ C : Finset V, G.IsClique (C : Set V) ∧ n ≤ C.card ∧ v ∈ C := by
    intro v
    obtain ⟨A, hvA, hA, hAc⟩ := hfull v
    have h1 := (hB A hA hAc).1 v hvA
    exact ⟨_, h1.2, h1.1.ge, mem_rem_of_indep hA hvA⟩
  have hcommon : ∀ x y : V, x ≠ y → ¬ G.Adj x y →
      ∀ U : Finset V, (∀ w ∈ U, G.Adj x w ∧ G.Adj y w) → U.card ≤ s := by
    intro x y hxy hadj U hU
    have hI : Indep G {x, y} := by
      intro a ha b hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl
      · exact hadj
      · exact fun h => hadj h.symm
      · exact G.irrefl
    obtain ⟨A, h1, hA, hAc⟩ := extend_full h hn0 {x, y} hI (by rw [card_pair hxy]; omega)
    refine le_trans (card_le_card fun w hw => ?_) (hB A hA hAc).2
    rw [mem_sdiff, mem_biUnion]
    refine ⟨mem_univ _, ?_⟩
    rintro ⟨a, -, hwa⟩
    have hxA : x ∈ A := h1 (mem_insert_self _ _)
    have hyA : y ∈ A := h1 (mem_insert_of_mem (mem_singleton_self _))
    by_cases hax : x = a
    · exact (mem_rem.1 hwa y (mem_erase.2 ⟨hax ▸ hxy.symm, hyA⟩)).2 (hU w hw).2
    · exact (mem_rem.1 hwa x (mem_erase.2 ⟨hax, hxA⟩)).2 (hU w hw).1
  have hunion : ∀ C D : Finset V, G.IsClique (C : Set V) → n ≤ C.card →
      G.IsClique (D : Set V) → n ≤ D.card → ∀ w ∈ C, w ∈ D →
      G.IsClique ((C ∪ D : Finset V) : Set V) := by
    intro C D hC hCn hD hDn w hwC hwD
    have hUw : (C ∪ D).card ≤ n + s := by
      have hsub : (C ∪ D).erase w ⊆ univ.filter (G.Adj w) := by
        intro z hz
        rw [mem_erase, mem_union] at hz
        rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rcases hz.2 with hz' | hz'
        · exact hC hwC hz' hz.1.symm
        · exact hD hwD hz' hz.1.symm
      have := card_le_card hsub
      rw [card_erase_of_mem (mem_union_left _ hwC)] at this
      have := hdeg w
      omega
    have hint : s < (C ∩ D).card := by
      have := card_union_add_card_inter C D
      omega
    have cross : ∀ x y : V, x ∈ C → x ∉ D → y ∈ D → y ∉ C → G.Adj x y := by
      intro x y hxC hxD hyD hyC
      by_contra hadj
      have := hcommon x y (fun e => hyC (e ▸ hxC)) hadj (C ∩ D) fun z hz => by
        rw [mem_inter] at hz
        exact ⟨hC hxC hz.1 fun e => hxD (e ▸ hz.2), hD hyD hz.2 fun e => hyC (e ▸ hz.1)⟩
      omega
    intro x hx y hy hxy
    rw [coe_union, Set.mem_union, mem_coe, mem_coe] at hx hy
    by_cases h1 : x ∈ C ∧ y ∈ C
    · exact hC h1.1 h1.2 hxy
    by_cases h2 : x ∈ D ∧ y ∈ D
    · exact hD h2.1 h2.2 hxy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd ⟨hx, hy⟩ h1
    · exact cross x y hx (fun h => h2 ⟨h, hy⟩) hy fun h => h1 ⟨hx, h⟩
    · exact (cross y x hy (fun h => h2 ⟨hx, h⟩) hx fun h => h1 ⟨h, hy⟩).symm
    · exact absurd ⟨hx, hy⟩ h2
  refine ⟨hdeg, ?_⟩
  obtain ⟨A, -, hA, hAc⟩ := extend_full h hn0 ∅ indep_empty (by simp)
  let a : Fin (m + 1) → V := fun i => (A.equivFinOfCardEq hAc).symm i
  have haA : ∀ i, a i ∈ A := fun i => ((A.equivFinOfCardEq hAc).symm i).2
  have hainj : Function.Injective a :=
    fun i j e => (A.equivFinOfCardEq hAc).symm.injective (Subtype.ext e)
  let R : V → V → Prop := fun u v =>
    ∃ C : Finset V, G.IsClique (C : Set V) ∧ n ≤ C.card ∧ u ∈ C ∧ v ∈ C
  have Rsymm : ∀ u v, R u v → R v u := fun u v ⟨C, h1, h2, h3, h4⟩ => ⟨C, h1, h2, h4, h3⟩
  have Rtrans : ∀ u v w, R u v → R v w → R u w := by
    rintro u v w ⟨C, h1, h2, h3, h4⟩ ⟨D, d1, d2, d3, d4⟩
    exact ⟨C ∪ D, hunion C D h1 h2 d1 d2 v h4 d3, h2.trans (card_le_card subset_union_left),
      mem_union_left _ h3, mem_union_right _ d4⟩
  have Radj : ∀ u v, R u v → u ≠ v → G.Adj u v := fun u v ⟨C, h1, _, h3, h4⟩ huv => h1 h3 h4 huv
  have aR : ∀ i j, R (a i) (a j) → i = j := by
    intro i j hij
    by_contra hne
    exact hA _ (haA i) _ (haA j) (Radj _ _ hij (hainj.ne hne))
  choose C hC hCn haC using fun i => hclq (a i)
  have cover : ∀ v, ∃ i, R (a i) v := by
    intro v
    by_contra hv
    obtain ⟨D, hD, hDn, hvD⟩ := hclq v
    have d1 : ((univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))).PairwiseDisjoint C := by
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [disjoint_left]
      intro w hwi hwj
      exact hij (aR i j (Rtrans _ w _ ⟨_, hC i, hCn i, haC i, hwi⟩
        ⟨_, hC j, hCn j, hwj, haC j⟩))
    have d2 : Disjoint D (univ.biUnion C) := by
      rw [disjoint_left]
      intro w hwD hw
      obtain ⟨i, -, hwi⟩ := mem_biUnion.1 hw
      exact hv ⟨i, Rtrans _ w _ ⟨_, hC i, hCn i, haC i, hwi⟩ ⟨_, hD, hDn, hwD, hvD⟩⟩
    have h1 := card_le_univ (D ∪ univ.biUnion C)
    rw [card_union_of_disjoint d2, card_biUnion d1] at h1
    have h2 : ∑ _i : Fin (m + 1), n ≤ ∑ i, (C i).card := sum_le_sum fun i _ => hCn i
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  choose row hrow using cover
  refine ⟨row, fun u v huv e => ?_, fun k => ?_⟩
  · exact Radj u v (Rtrans u (a (row u)) v (Rsymm _ _ (hrow u)) (e ▸ hrow v)) huv
  · refine (hCn k).trans (card_le_card fun w hw => ?_)
    rw [mem_filter]
    exact ⟨mem_univ _, aR _ _ (Rtrans _ w _ (hrow w) ⟨_, hC k, hCn k, hw, haC k⟩)⟩

end Rows

/-! ## The classification -/

section Classification

variable {m n : ℕ} {row : V → Fin (m + 1)}

/-- The row with index `k`. -/
def P (row : V → Fin (m + 1)) (k : Fin (m + 1)) : Finset V := univ.filter fun v => row v = k

omit [DecidableEq V] in
lemma mem_P {v : V} {k : Fin (m + 1)} : v ∈ P row k ↔ row v = k := by simp [P]

/-- The data produced by `exists_rows`. -/
structure Rowed (G : SimpleGraph V) [DecidableRel G.Adj] (m n : ℕ) (row : V → Fin (m + 1)) :
    Prop where
  res : Res G m n
  clique : ∀ u v, u ≠ v → row u = row v → G.Adj u v
  big : ∀ k, n ≤ (P row k).card
  pos : 0 < m
  large : 2 * m * (m + 1) < n
  deg : ∀ v, (univ.filter (G.Adj v)).card + 1 ≤ n + m * (m + 1)
  total : ∑ k, (P row k).card ≤ (m + 1) * n + m * (m + 1)

/-- The excess of a row over `n`. -/
def d (row : V → Fin (m + 1)) (n : ℕ) (k : Fin (m + 1)) : ℕ := (P row k).card - n

/-- The neighbours of `x` in row `i`. -/
def F (G : SimpleGraph V) [DecidableRel G.Adj] (row : V → Fin (m + 1)) (i : Fin (m + 1)) (x : V) :
    Finset V := (P row i).filter (G.Adj x)

variable (hR : Rowed G m n row)
include hR

lemma card_P (k : Fin (m + 1)) : (P row k).card = n + d row n k := by
  have := hR.big k
  unfold d
  omega

lemma n_pos : 0 < n := by have := hR.large; omega

lemma sum_d : ∑ k, d row n k ≤ m * (m + 1) := by
  have h := hR.total
  rw [sum_congr rfl fun k _ => card_P hR k, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, smul_eq_mul] at h
  omega

lemma d_le (k : Fin (m + 1)) : d row n k ≤ m * (m + 1) :=
  le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ k)) (sum_d hR)

/-- Vertices of row `k` have few neighbours outside it. -/
lemma outside_deg (v : V) :
    (univ.filter fun w => G.Adj v w ∧ row w ≠ row v).card + d row n (row v) ≤ m * (m + 1) := by
  have h1 := hR.deg v
  have h2 := card_P hR (row v)
  have hv : v ∈ P row (row v) := mem_P.2 rfl
  have hsub : (univ.filter fun w => G.Adj v w ∧ row w ≠ row v) ∪ (P row (row v)).erase v ⊆
      univ.filter (G.Adj v) := by
    intro w hw
    rw [mem_union, mem_filter, mem_erase, mem_P] at hw
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hw with hw | hw
    · exact hw.2.1
    · exact hR.clique v w hw.1.symm hw.2.symm
  have hd : Disjoint (univ.filter fun w => G.Adj v w ∧ row w ≠ row v)
      ((P row (row v)).erase v) := by
    rw [disjoint_left]
    intro w hw hw'
    rw [mem_filter] at hw
    exact hw.2.2 (mem_P.1 (mem_of_mem_erase hw'))
  have := card_le_card hsub
  rw [card_union_of_disjoint hd, card_erase_of_mem hv] at this
  have := card_pos.2 ⟨v, hv⟩
  omega

lemma injOn_row {I : Finset V} (hI : Indep G I) : Set.InjOn row I := fun a ha b hb e => by
  by_contra hne
  exact hI a ha b hb (hR.clique a b hne e)

lemma card_rows {I : Finset V} (hI : Indep G I) : (I.image row).card = I.card :=
  card_image_of_injOn (injOn_row hR hI)

lemma image_eq {I : Finset V} (hI : Indep G I) {K : Finset (Fin (m + 1))}
    (h : I.image row ⊆ K) (hc : K.card ≤ I.card) : I.image row = K :=
  eq_of_subset_of_card_le h (by rw [card_rows hR hI]; exact hc)

/-- A transversal of all rows but `k` leaves exactly an `n`-clique inside row `k`. -/
lemma rem_full {T : Finset V} (hT : Indep G T) (hc : T.card = m) {k : Fin (m + 1)}
    (hk : k ∉ T.image row) : rem G T ⊆ P row k ∧ (rem G T).card = n := by
  refine ⟨fun w hw => mem_P.2 ?_, (hR.res.last T hT hc).1⟩
  by_contra hne
  have himg : T.image row = univ.erase k :=
    image_eq hR hT (fun j hj => mem_erase.2 ⟨fun e => hk (e ▸ hj), mem_univ _⟩)
      (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
  have : row w ∈ T.image row := himg ▸ mem_erase.2 ⟨hne, mem_univ _⟩
  obtain ⟨t, ht, e⟩ := mem_image.1 this
  have := mem_rem.1 hw t ht
  exact this.2 (hR.clique t w (Ne.symm this.1) e)

lemma indep_le {I : Finset V} (hI : Indep G I) {k : Fin (m + 1)} (hk : k ∉ I.image row) :
    I.card ≤ m := by
  have h1 : I.image row ⊆ univ.erase k := fun j hj => mem_erase.2 ⟨fun e => hk (e ▸ hj), mem_univ _⟩
  have := card_le_card h1
  rwa [card_rows hR hI, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at this

omit hR in
/-- Independent choices of rows can be added one at a time. -/
lemma extend_rows (K : Finset (Fin (m + 1))) (S₀ : Finset V) (Φ : Finset V → Prop)
    (h0 : Indep G S₀) (hΦ : Φ S₀) (hK : ∀ k ∈ K, k ∉ S₀.image row)
    (step : ∀ S, Indep G S → Φ S → ∀ k ∈ K, k ∉ S.image row →
      S.image row ⊆ S₀.image row ∪ K → ∃ v ∈ P row k ∩ rem G S, Φ (insert v S)) :
    ∃ T, S₀ ⊆ T ∧ Indep G T ∧ T.image row = S₀.image row ∪ K ∧ Φ T := by
  induction K using Finset.induction with
  | empty => exact ⟨S₀, Subset.rfl, h0, by simp, hΦ⟩
  | insert k K hk ih =>
    obtain ⟨T, h1, h2, h3, h4⟩ := ih (fun j hj => hK j (mem_insert_of_mem hj))
      (fun S hS hS' j hj hj' hsub => step S hS hS' j (mem_insert_of_mem hj) hj'
        (hsub.trans (union_subset_union Subset.rfl (subset_insert _ _))))
    have hkT : k ∉ T.image row := by
      rw [h3, mem_union]
      rintro (h | h)
      · exact hK k (mem_insert_self _ _) h
      · exact hk h
    obtain ⟨v, hv, hv'⟩ := step T h2 h4 k (mem_insert_self _ _) hkT
      (h3 ▸ union_subset_union Subset.rfl (subset_insert _ _))
    rw [mem_inter, mem_P] at hv
    refine ⟨insert v T, h1.trans (subset_insert _ _), indep_insert h2 hv.2, ?_, hv'⟩
    rw [image_insert, h3, hv.1, union_insert]

/-- A row missed by `S` keeps at least `n` vertices. -/
lemma le_surv {S : Finset V} (hS : Indep G S) {k : Fin (m + 1)} (hk : k ∉ S.image row) :
    n ≤ (P row k ∩ rem G S).card := by
  obtain ⟨T, h1, h2, h3⟩ := extend_full hR.res (n_pos hR) S hS
    ((indep_le hR hS hk).trans (Nat.le_succ _))
  have himg : T.image row = univ :=
    image_eq hR h2 (subset_univ _) (by rw [card_univ, Fintype.card_fin, h3])
  obtain ⟨t, ht, htk⟩ := mem_image.1 (himg.symm ▸ mem_univ k)
  have htS : t ∉ S := fun h => hk (mem_image.2 ⟨t, h, htk⟩)
  have hc : (T.erase t).card = m := by rw [card_erase_of_mem ht]; omega
  have hk' : k ∉ (T.erase t).image row := by
    intro h
    obtain ⟨u, hu, huk⟩ := mem_image.1 h
    exact ne_of_mem_erase hu
      (injOn_row hR h2 (mem_of_mem_erase hu) ht (huk.trans htk.symm))
  obtain ⟨hsub, hcard⟩ := rem_full hR (h2.mono (erase_subset _ _)) hc hk'
  rw [← hcard]
  refine card_le_card fun w hw => mem_inter.2 ⟨hsub hw, mem_rem.2 fun v hv => ?_⟩
  exact mem_rem.1 hw v (mem_erase.2 ⟨fun e => htS (e ▸ hv), h1 hv⟩)

lemma surv_le (S : Finset V) (k : Fin (m + 1)) : (P row k ∩ rem G S).card ≤ n + d row n k :=
  (card_le_card inter_subset_left).trans (card_P hR k).le

/-- A survivor outside row `k` has at most `e_k(S)` neighbours among the survivors of row `k`. -/
lemma surv_deg {S : Finset V} (hS : Indep G S) {k : Fin (m + 1)} (hk : k ∉ S.image row) {u : V}
    (hu : u ∈ rem G S) (huk : row u ≠ k) :
    ((P row k ∩ rem G S).filter (G.Adj u)).card + n ≤ (P row k ∩ rem G S).card := by
  have hk' : k ∉ (insert u S).image row := by
    rw [image_insert, mem_insert, not_or]
    exact ⟨Ne.symm huk, hk⟩
  have h1 := le_surv hR (indep_insert hS hu) hk'
  have h2 : P row k ∩ rem G (insert u S) ⊆ (P row k ∩ rem G S).filter fun w => ¬ G.Adj u w := by
    intro w hw
    rw [rem_insert, mem_inter, mem_filter] at hw
    rw [mem_filter, mem_inter]
    exact ⟨⟨hw.1, hw.2.1⟩, hw.2.2.2⟩
  have h3 := h1.trans (card_le_card h2)
  have := card_filter_add_card_filter_not (s := P row k ∩ rem G S) (G.Adj u)
  omega

lemma card_F_le (i : Fin (m + 1)) (x : V) (hx : row x ≠ i) : (F G row i x).card ≤ d row n i := by
  have := surv_deg hR (S := ∅) indep_empty (k := i) (by simp) (u := x) (by simp) hx
  rw [rem_empty, inter_univ, card_P hR] at this
  unfold F
  omega

/-- A transversal of all rows but `i` deletes exactly `d_i` vertices of row `i`. -/
lemma card_biUnion_F {T : Finset V} (hT : Indep G T) (hc : T.card = m) {i : Fin (m + 1)}
    (hi : i ∉ T.image row) : (T.biUnion (F G row i)).card = d row n i := by
  obtain ⟨hsub, hcard⟩ := rem_full hR hT hc hi
  have h1 : rem G T = P row i \ T.biUnion (F G row i) := by
    ext w
    rw [mem_sdiff, mem_biUnion]
    constructor
    · intro hw
      refine ⟨hsub hw, ?_⟩
      rintro ⟨t, ht, h⟩
      exact (mem_rem.1 hw t ht).2 (mem_filter.1 h).2
    · rintro ⟨hw, h⟩
      refine mem_rem.2 fun v hv => ⟨fun e => ?_, fun hadj => ?_⟩
      · exact hi (mem_image.2 ⟨v, hv, e ▸ mem_P.1 hw⟩)
      · exact h ⟨v, hv, mem_filter.2 ⟨hw, hadj⟩⟩
  have h2 : T.biUnion (F G row i) ⊆ P row i := biUnion_subset.2 fun t _ => filter_subset _ _
  rw [h1, card_sdiff_of_subset h2, card_P hR] at hcard
  have := card_le_card h2
  rw [card_P hR] at this
  omega

/-- With two rows left, their survivors have equal size and each misses exactly `n` across. -/
lemma two_rows {S : Finset V} (hS : Indep G S) (hc : S.card + 1 = m) {a b : Fin (m + 1)}
    (hab : a ≠ b) (ha : a ∉ S.image row) (hb : b ∉ S.image row) :
    (P row a ∩ rem G S).card = (P row b ∩ rem G S).card ∧
    (∀ v ∈ P row a ∩ rem G S,
      ((P row b ∩ rem G S).filter (G.Adj v)).card + n = (P row b ∩ rem G S).card) ∧
    (∀ v ∈ P row b ∩ rem G S,
      ((P row a ∩ rem G S).filter (G.Adj v)).card + n = (P row a ∩ rem G S).card) := by
  have half : ∀ a b : Fin (m + 1), a ≠ b → a ∉ S.image row → b ∉ S.image row →
      ∀ v ∈ P row a ∩ rem G S,
        ((P row b ∩ rem G S).filter fun w => ¬ G.Adj v w).card = n := by
    intro a b hab ha hb v hv
    rw [mem_inter, mem_P] at hv
    have hT := indep_insert hS hv.2
    have hTc : (insert v S).card = m := by
      rw [card_insert_of_notMem (notMem_of_mem_rem hv.2), hc]
    have hbT : b ∉ (insert v S).image row := by
      rw [image_insert, mem_insert, not_or, hv.1]
      exact ⟨hab.symm, hb⟩
    obtain ⟨hsub, hcard⟩ := rem_full hR hT hTc hbT
    have : (P row b ∩ rem G S).filter (fun w => ¬ G.Adj v w) = rem G (insert v S) := by
      ext w
      rw [mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨hw1, hw2⟩, hw3⟩
        rw [rem_insert, mem_filter]
        refine ⟨hw2, fun e => hab ?_, hw3⟩
        rw [← hv.1, ← mem_P.1 hw1, e]
      · intro hw
        refine ⟨⟨hsub hw, ?_⟩, ?_⟩
        · rw [rem_insert, mem_filter] at hw
          exact hw.1
        · rw [rem_insert, mem_filter] at hw
          exact hw.2.2
    rw [this, hcard]
  have hcount : (P row a ∩ rem G S).card * n = (P row b ∩ rem G S).card * n := by
    have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v w => ¬ G.Adj v w)
      (s := P row a ∩ rem G S) (t := P row b ∩ rem G S)
    have e1 : ∀ v ∈ P row a ∩ rem G S,
        (bipartiteAbove (fun v w => ¬ G.Adj v w) (P row b ∩ rem G S) v).card = n :=
      fun v hv => half a b hab ha hb v hv
    have e2 : ∀ w ∈ P row b ∩ rem G S,
        (bipartiteBelow (fun v w => ¬ G.Adj v w) (P row a ∩ rem G S) w).card = n := by
      intro w hw
      have := half b a hab.symm hb ha w hw
      unfold bipartiteBelow
      simpa only [G.adj_comm] using this
    rwa [sum_congr rfl e1, sum_congr rfl e2, sum_const, sum_const, smul_eq_mul,
      smul_eq_mul] at this
  have heq := Nat.eq_of_mul_eq_mul_right (n_pos hR) hcount
  refine ⟨heq, fun v hv => ?_, fun v hv => ?_⟩
  · have := card_filter_add_card_filter_not (s := P row b ∩ rem G S) (G.Adj v)
    rw [half a b hab ha hb v hv] at this
    exact this
  · have := card_filter_add_card_filter_not (s := P row a ∩ rem G S) (G.Adj v)
    rw [half b a hab.symm hb ha v hv] at this
    exact this

/-- At most three vertices can be kept alive while choosing further rows. -/
lemma preserve {S₀ X : Finset V} (h0 : Indep G S₀) (hX : X ⊆ rem G S₀) (hX3 : X.card ≤ 3)
    (K : Finset (Fin (m + 1))) (hK : ∀ k ∈ K, k ∉ S₀.image row)
    (hKX : ∀ k ∈ K, ∀ x ∈ X, row x ≠ k) :
    ∃ T, S₀ ⊆ T ∧ Indep G T ∧ T.image row = S₀.image row ∪ K ∧ X ⊆ rem G T := by
  refine extend_rows K S₀ (fun S => X ⊆ rem G S) h0 hX hK fun S hS hXS k hk hkS _ => ?_
  set C := P row k ∩ rem G S with hC
  have hn := le_surv hR hS hkS
  have hd := surv_le (G := G) hR S k
  have hdk := d_le hR k
  have hlarge := hR.large
  rw [mul_assoc] at hlarge
  have hx : ∀ x ∈ X, (C.filter (G.Adj x)).card ≤ C.card - n := fun x hx => by
    have := surv_deg hR hS hkS (hXS hx) (hKX k hk x hx)
    rw [← hC] at this
    omega
  have hbad : (X.biUnion fun x => C.filter (G.Adj x)).card < C.card := by
    refine lt_of_le_of_lt (card_biUnion_le_card_mul _ _ _ hx) ?_
    have := Nat.mul_le_mul_right (C.card - n) hX3
    rw [← hC] at hn hd
    omega
  obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨v, hv, fun x hxX => ?_⟩
  have hvP := (mem_inter.1 hv).1
  rw [rem_insert, mem_filter]
  refine ⟨hXS hxX, fun e => hKX k hk x hxX (e ▸ mem_P.1 hvP), fun hadj => hv' ?_⟩
  exact mem_biUnion.2 ⟨x, hxX, mem_filter.2 ⟨hv, hadj.symm⟩⟩

omit hR in
lemma card_compl_two {a b : Fin (m + 1)} (hab : a ≠ b) : ((univ.erase a).erase b).card + 1 = m := by
  have h1 : b ∈ univ.erase a := mem_erase.2 ⟨hab.symm, mem_univ _⟩
  have h2 := card_erase_add_one h1
  have h3 := card_erase_add_one (mem_univ a)
  rw [card_univ, Fintype.card_fin] at h3
  omega

/-- If two rows are joined by an edge, every vertex of one has a neighbour in the other. -/
lemma has_nbr {u v w : V} (huv : G.Adj u v) (hij : row u ≠ row v) (hw : row w = row u) :
    ∃ z, row z = row v ∧ G.Adj w z := by
  by_contra hno
  have hK : ∀ k ∈ (univ.erase (row u)).erase (row v), ∀ x ∈ ({u, v, w} : Finset V), row x ≠ k := by
    intro k hk x hx
    simp only [mem_erase] at hk
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hk.2.1.symm
    · exact hk.1.symm
    · exact hw ▸ hk.2.1.symm
  obtain ⟨T, -, hT, himg, hXT⟩ := preserve hR (S₀ := ∅) (X := {u, v, w}) indep_empty (by simp)
    card_le_three _ (by simp) hK
  rw [image_empty, empty_union] at himg
  have hTc : T.card + 1 = m := by
    rw [← card_rows hR hT, himg, card_compl_two hij]
  obtain ⟨-, h1, -⟩ := two_rows hR hT hTc hij (by rw [himg]; simp) (by rw [himg]; simp)
  have hu : u ∈ P row (row u) ∩ rem G T := mem_inter.2 ⟨mem_P.2 rfl, hXT (by simp)⟩
  have hv : v ∈ P row (row v) ∩ rem G T := mem_inter.2 ⟨mem_P.2 rfl, hXT (by simp)⟩
  have hw' : w ∈ P row (row u) ∩ rem G T := mem_inter.2 ⟨mem_P.2 hw, hXT (by simp)⟩
  have e1 := h1 u hu
  have e2 := h1 w hw'
  have p1 : 0 < ((P row (row v) ∩ rem G T).filter (G.Adj u)).card :=
    card_pos.2 ⟨v, mem_filter.2 ⟨hv, huv⟩⟩
  have p2 : ((P row (row v) ∩ rem G T).filter (G.Adj w)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun z hz h => hno ⟨z, mem_P.1 (mem_inter.1 hz).1, h⟩
  omega

/-- The neighbours of `u` in rows other than its own number at most `m(m+1) - d`. -/
lemma sum_F_le (u : V) (L : Finset (Fin (m + 1))) (hu : row u ∉ L) :
    ∑ l ∈ L, (F G row l u).card + d row n (row u) ≤ m * (m + 1) := by
  refine le_trans (Nat.add_le_add_right ?_ _) (outside_deg hR u)
  rw [← card_biUnion]
  · refine card_le_card fun w hw => ?_
    obtain ⟨l, hl, hw⟩ := mem_biUnion.1 hw
    rw [F, mem_filter, mem_P] at hw
    refine mem_filter.2 ⟨mem_univ _, hw.2, fun e => hu ?_⟩
    rwa [← e, hw.1]
  · intro a _ b _ hab
    change Disjoint (F G row a u) (F G row b u)
    rw [disjoint_left]
    intro w ha hb
    exact hab ((mem_P.1 (mem_filter.1 ha).1).symm.trans (mem_P.1 (mem_filter.1 hb).1))

/-- The random-choice bound on the degrees into a small row, in deterministic (averaging) form. -/
lemma average (z : V) (k : Fin (m + 1)) (U : Finset V) (hU : ∀ u ∈ U, row u = k)
    (L : Finset (Fin (m + 1))) (hkL : k ∉ L) (hzL : row z ∉ L) (S : Finset V) (hS : Indep G S)
    (hz : z ∈ rem G S) (hL : ∀ l ∈ L, l ∉ S.image row) :
    ∃ T, S ⊆ T ∧ Indep G T ∧ T.image row = S.image row ∪ L ∧ z ∈ rem G T ∧
      ∑ u ∈ U ∩ rem G S, ((n : ℤ) - ∑ l ∈ L, ((F G row l u).card : ℤ))
        ≤ n * ((U ∩ rem G T).card : ℤ) := by
  induction L using Finset.induction generalizing S with
  | empty =>
    refine ⟨S, Subset.rfl, hS, by simp, hz, ?_⟩
    simp [mul_comm]
  | insert l L hl ih =>
    rw [mem_insert, not_or] at hkL hzL
    have hzS := indep_insert hS hz
    have hlS : l ∉ (insert z S).image row := by
      rw [image_insert, mem_insert, not_or]
      exact ⟨Ne.symm hzL.1, hL l (mem_insert_self _ _)⟩
    set C := P row l ∩ rem G (insert z S) with hC
    have hCn : n ≤ C.card := le_surv hR hzS hlS
    set w : V → ℤ := fun u => (n : ℤ) - ∑ l' ∈ L, ((F G row l' u).card : ℤ) with hw
    have hw0 : ∀ u ∈ U, 0 ≤ w u := by
      intro u hu
      have h1 := sum_F_le hR u L (hU u hu ▸ hkL.2)
      have h2 := hR.large
      rw [mul_assoc] at h2
      have h3 : ∑ l' ∈ L, (F G row l' u).card ≤ n := by omega
      simp only [hw, sub_nonneg]
      exact_mod_cast h3
    set Φ : V → ℤ := fun v => ∑ u ∈ U ∩ rem G (insert v S), w u with hΦ
    have havg : ∃ v ∈ C, ∑ u ∈ U ∩ rem G S, (w u - (F G row l u).card) ≤ Φ v := by
      refine exists_le_of_sum_le (card_pos.1 ((n_pos hR).trans_le hCn)) ?_
      have hΦ' : ∀ v ∈ C, Φ v = ∑ u ∈ U ∩ rem G S, if ¬ G.Adj v u then w u else 0 := by
        intro v hv
        have hvl : row v = l := mem_P.1 (mem_inter.1 hv).1
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext u
        rw [mem_filter, mem_inter, mem_inter, rem_insert, mem_filter]
        constructor
        · rintro ⟨h1, h2, -, h3⟩
          exact ⟨⟨h1, h2⟩, h3⟩
        · rintro ⟨⟨h1, h2⟩, h3⟩
          refine ⟨h1, h2, fun e => hkL.1 ?_, h3⟩
          rw [← hvl, ← e, hU u h1]
      rw [sum_congr rfl hΦ', sum_comm]
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun u hu => ?_
      simp only [← sum_filter, sum_const, nsmul_eq_mul]
      have huU := (mem_inter.1 hu).1
      have h1 : C.card ≤ (C.filter fun v => ¬ G.Adj v u).card + (F G row l u).card := by
        have h2 := card_filter_add_card_filter_not (s := C) fun v => G.Adj v u
        have h3 : (C.filter fun v => G.Adj v u).card ≤ (F G row l u).card := by
          refine card_le_card fun v hv => ?_
          rw [mem_filter] at hv
          exact mem_filter.2 ⟨(mem_inter.1 hv.1).1, hv.2.symm⟩
        omega
      have h4 : w u ≤ n := by
        have : (0 : ℤ) ≤ ∑ l' ∈ L, ((F G row l' u).card : ℤ) :=
          sum_nonneg fun _ _ => by positivity
        simp only [hw]
        omega
      have h5 : (C.card : ℤ) ≤ (C.filter fun v => ¬ G.Adj v u).card + (F G row l u).card := by
        exact_mod_cast h1
      have h6 : (n : ℤ) ≤ C.card := by exact_mod_cast hCn
      have h7 : (0 : ℤ) ≤ (F G row l u).card := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h5 (hw0 u huU),
        mul_le_mul_of_nonneg_left (h4.trans h6) h7]
    obtain ⟨v, hv, hv'⟩ := havg
    have hvl : row v = l := mem_P.1 (mem_inter.1 hv).1
    have hvr := (mem_inter.1 hv).2
    rw [rem_insert, mem_filter] at hvr
    have hzv : z ∈ rem G (insert v S) := by
      rw [rem_insert, mem_filter]
      exact ⟨hz, Ne.symm hvr.2.1, fun h => hvr.2.2 h.symm⟩
    obtain ⟨T, h1, h2, h3, h4, h5⟩ := ih hkL.2 hzL.2 (insert v S) (indep_insert hS hvr.1) hzv
      (fun j hj => by
        rw [image_insert, mem_insert, not_or, hvl]
        exact ⟨fun e => hl (e ▸ hj), hL j (mem_insert_of_mem hj)⟩)
    refine ⟨T, (subset_insert _ _).trans h1, h2, ?_, h4, le_trans (le_of_eq ?_) (hv'.trans h5)⟩
    · rw [h3, image_insert, hvl, insert_union, union_insert]
    · refine sum_congr rfl fun u _ => ?_
      rw [sum_insert hl, hw]
      ring

/-- Bound (2): the number of neighbours of `z` in another row. The written proof applies it to `z`
in a small row. -/
lemma degree_from_small (z : V) (k : Fin (m + 1)) (hzk : row z ≠ k) :
    (F G row k z).card * (n + d row n k - m * (m + 1)) ≤ d row n (row z) * n := by
  have hlarge := hR.large
  rw [mul_assoc] at hlarge
  set U := F G row k z with hUdef
  have hU : ∀ u ∈ U, row u = k := fun u hu => mem_P.1 (mem_filter.1 hu).1
  set L := (univ.erase (row z)).erase k with hLdef
  obtain ⟨T, -, hT, himg, hzT, hsum⟩ := average hR z k U hU L (by simp [hLdef])
    (by simp [hLdef]) ∅ indep_empty (by simp) (by simp)
  rw [image_empty, empty_union] at himg
  rw [rem_empty, inter_univ] at hsum
  have hTc : T.card + 1 = m := by rw [← card_rows hR hT, himg, card_compl_two hzk]
  obtain ⟨heq, h1, -⟩ := two_rows hR hT hTc hzk (by rw [himg]; simp [hLdef])
    (by rw [himg]; simp [hLdef])
  have hzm : z ∈ P row (row z) ∩ rem G T := mem_inter.2 ⟨mem_P.2 rfl, hzT⟩
  have e := h1 z hzm
  have hsurv : (U ∩ rem G T).card ≤ d row n (row z) := by
    have h2 : U ∩ rem G T ⊆ (P row k ∩ rem G T).filter (G.Adj z) := by
      intro w hw
      rw [mem_inter] at hw
      rw [mem_filter, mem_inter]
      exact ⟨⟨(mem_filter.1 hw.1).1, hw.2⟩, (mem_filter.1 hw.1).2⟩
    have := card_le_card h2
    have := surv_le (G := G) hR T (row z)
    omega
  have hterm : ∀ u ∈ U, ((n + d row n k - m * (m + 1) : ℕ) : ℤ)
      ≤ (n : ℤ) - ∑ l ∈ L, ((F G row l u).card : ℤ) := by
    intro u hu
    have h3 := sum_F_le hR u L (by rw [hU u hu]; simp [hLdef])
    rw [hU u hu] at h3
    rw [← Nat.cast_sum]
    have := d_le hR k
    omega
  have h5 := (sum_le_sum hterm).trans hsum
  rw [sum_const, nsmul_eq_mul] at h5
  have h6 : U.card * (n + d row n k - m * (m + 1)) ≤ n * (U ∩ rem G T).card := by
    exact_mod_cast h5
  exact h6.trans (by rw [Nat.mul_comm (d row n _)]; exact Nat.mul_le_mul_left _ hsurv)

/-- The total number of neighbours in row `k` of at most `d_i` vertices of a small row `i`. -/
lemma sum_from_small {i k : Fin (m + 1)} (hik : i ≠ k) (W : Finset V)
    (hW : ∀ w ∈ W, row w = i) (hWc : W.card ≤ d row n i) :
    (∑ w ∈ W, (F G row k w).card) * (n + d row n k - m * (m + 1))
      ≤ d row n i * d row n i * n := by
  rw [sum_mul]
  have h1 : ∀ w ∈ W, (F G row k w).card * (n + d row n k - m * (m + 1)) ≤ d row n i * n := by
    intro w hw
    have := degree_from_small hR w k (by rw [hW w hw]; exact hik)
    rwa [hW w hw] at this
  refine (sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [smul_eq_mul, Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ hWc

/-- In a small row, the degrees from another row are constant. -/
lemma const_deg {i j : Fin (m + 1)} (hi : d row n i ≤ m) (hij : i ≠ j) {x y : V}
    (hx : row x = j) (hy : row y = j) : (F G row i x).card ≤ (F G row i y).card := by
  have hlarge := hR.large
  rw [mul_assoc] at hlarge
  set K := (univ.erase i).erase j with hKdef
  obtain ⟨T, -, hT, himg, hΦ⟩ := extend_rows K ∅
    (fun S => insert x (insert y (F G row i x)) ⊆ rem G S) indep_empty (by simp) (by simp)
    (fun S hS hSX k hk hkS _ => by
      rw [hKdef, mem_erase, mem_erase] at hk
      set C := P row k ∩ rem G S with hC
      have hn := le_surv hR hS hkS
      have hd := surv_le (G := G) hR S k
      rw [← hC] at hn hd
      have hxS : x ∈ rem G S := hSX (mem_insert_self _ _)
      have hyS : y ∈ rem G S := hSX (mem_insert_of_mem (mem_insert_self _ _))
      have ex := surv_deg hR hS hkS hxS (by rw [hx]; exact Ne.symm hk.1)
      have ey := surv_deg hR hS hkS hyS (by rw [hy]; exact Ne.symm hk.1)
      rw [← hC] at ex ey
      set t := d row n i with ht
      set D := d row n k with hD
      have hsum := sum_from_small hR (Ne.symm hk.2.1) (F G row i x)
        (fun w hw => mem_P.1 (mem_filter.1 hw).1) (card_F_le hR i x (by rw [hx]; exact hij.symm))
      rw [← hD, ← ht] at hsum
      set A := ∑ w ∈ F G row i x, (F G row k w).card with hA
      have hDs : D ≤ m * (m + 1) := d_le hR k
      have htt : t * t ≤ m * (m + 1) := Nat.mul_le_mul hi (hi.trans (Nat.le_succ _))
      have hAlt : A + D < n := by
        by_contra hcon
        have h1 : (n - D) * (n + D - m * (m + 1)) ≤ t * t * n :=
          (Nat.mul_le_mul_right _ (by omega)).trans hsum
        have h2 : t * t * n < (n - D) * (n + D - m * (m + 1)) := by
          have e1 : ((n - D : ℕ) : ℤ) = n - D := by omega
          have e2 : ((n + D - m * (m + 1) : ℕ) : ℤ) = n + D - (m * (m + 1) : ℕ) := by omega
          rw [← Int.ofNat_lt]
          push_cast [e1, e2]
          have a1 : ((t : ℤ) * t) ≤ (m * (m + 1) : ℕ) := by exact_mod_cast htt
          have a2 : (D : ℤ) ≤ (m * (m + 1) : ℕ) := by exact_mod_cast hDs
          have a3 : 2 * ((m * (m + 1) : ℕ) : ℤ) < n := by exact_mod_cast hlarge
          have a4 : ((m * (m + 1) : ℕ) : ℤ) = m * (m + 1) := by push_cast; ring
          rw [a4] at a1 a2 a3
          have a5 : (0 : ℤ) ≤ D := by positivity
          have a6 : (0 : ℤ) ≤ (t : ℤ) * t := by positivity
          have a7 : (0 : ℤ) < n := by linarith
          nlinarith [mul_nonneg a5 (sub_nonneg.2 a2),
            mul_lt_mul_of_pos_left (show (t : ℤ) * t < n - m * (m + 1) by linarith) a7]
        omega
      set bad := (C.filter (G.Adj x) ∪ C.filter (G.Adj y)) ∪
        (F G row i x).biUnion (fun w => F G row k w) with hbad
      have hlt : bad.card < C.card := by
        have h1 := card_union_le (C.filter (G.Adj x) ∪ C.filter (G.Adj y))
          ((F G row i x).biUnion fun w => F G row k w)
        have h2 := card_union_le (C.filter (G.Adj x)) (C.filter (G.Adj y))
        have h3 : ((F G row i x).biUnion fun w => F G row k w).card ≤ A := card_biUnion_le
        rw [← hbad] at h1
        omega
      obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨v, hv, fun w hw => ?_⟩
      have hvk : row v = k := mem_P.1 (mem_inter.1 hv).1
      rw [rem_insert, mem_filter]
      refine ⟨hSX hw, fun e => ?_, fun hadj => hv' ?_⟩
      · have : row w = k := e ▸ hvk
        rcases mem_insert.1 hw with rfl | hw
        · exact hk.1 (this.symm.trans hx)
        rcases mem_insert.1 hw with rfl | hw
        · exact hk.1 (this.symm.trans hy)
        exact hk.2.1 (this.symm.trans (mem_P.1 (mem_filter.1 hw).1))
      · rw [hbad, mem_union, mem_union]
        rcases mem_insert.1 hw with rfl | hw
        · exact Or.inl (Or.inl (mem_filter.2 ⟨hv, hadj.symm⟩))
        rcases mem_insert.1 hw with rfl | hw
        · exact Or.inl (Or.inr (mem_filter.2 ⟨hv, hadj.symm⟩))
        exact Or.inr (mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨(mem_inter.1 hv).1, hadj.symm⟩⟩))
  rw [image_empty, empty_union] at himg
  have hTc : T.card + 1 = m := by rw [← card_rows hR hT, himg, card_compl_two hij]
  obtain ⟨-, -, h2⟩ := two_rows hR hT hTc hij (by rw [himg]; simp [hKdef])
    (by rw [himg]; simp [hKdef])
  have hxm : x ∈ P row j ∩ rem G T := mem_inter.2 ⟨mem_P.2 hx, hΦ (mem_insert_self _ _)⟩
  have hym : y ∈ P row j ∩ rem G T :=
    mem_inter.2 ⟨mem_P.2 hy, hΦ (mem_insert_of_mem (mem_insert_self _ _))⟩
  have h3 : F G row i x ⊆ (P row i ∩ rem G T).filter (G.Adj x) := by
    intro w hw
    have hw' := mem_filter.1 hw
    rw [mem_filter, mem_inter]
    exact ⟨⟨hw'.1, hΦ (mem_insert_of_mem (mem_insert_of_mem hw))⟩, hw'.2⟩
  have h4 : (P row i ∩ rem G T).filter (G.Adj y) ⊆ F G row i y :=
    filter_subset_filter _ inter_subset_left
  have := card_le_card h3
  have := card_le_card h4
  have := h2 x hxm
  have := h2 y hym
  omega

/-- A transversal of all rows but a small row `i` can have pairwise disjoint neighbourhoods. -/
lemma exists_disjoint {i : Fin (m + 1)} (hi : d row n i ≤ m) :
    ∃ T, Indep G T ∧ T.image row = univ.erase i ∧
      ∀ a ∈ T, ∀ b ∈ T, a ≠ b → Disjoint (F G row i a) (F G row i b) := by
  have hlarge := hR.large
  rw [mul_assoc] at hlarge
  obtain ⟨T, -, hT, himg, hΦ⟩ := extend_rows (univ.erase i) ∅
    (fun S => ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (F G row i a) (F G row i b)) indep_empty
    (by simp) (by simp) (fun S hS hSd k hk hkS hsub => by
      rw [image_empty, empty_union] at hsub
      set C := P row k ∩ rem G S with hC
      have hn := le_surv hR hS hkS
      rw [← hC] at hn
      have hiS : i ∉ S.image row := fun h => (mem_erase.1 (hsub h)).1 rfl
      set t := d row n i with ht
      set D := d row n k with hD
      set U := S.biUnion (F G row i) with hUdef
      have hUc : U.card ≤ t := by
        obtain ⟨T, h1, h2, h3⟩ := extend_full hR.res (n_pos hR) S hS
          ((indep_le hR hS hiS).trans (Nat.le_succ _))
        have himg : T.image row = univ :=
          image_eq hR h2 (subset_univ _) (by rw [card_univ, Fintype.card_fin, h3])
        obtain ⟨z, hz, hzi⟩ := mem_image.1 (himg.symm ▸ mem_univ i)
        have hi' : i ∉ (T.erase z).image row := by
          intro h
          obtain ⟨u, hu, hui⟩ := mem_image.1 h
          exact ne_of_mem_erase hu
            (injOn_row hR h2 (mem_of_mem_erase hu) hz (hui.trans hzi.symm))
        rw [ht, ← card_biUnion_F hR (h2.mono (erase_subset _ _))
          (by rw [card_erase_of_mem hz]; omega) hi']
        exact card_le_card (biUnion_subset_biUnion_of_subset_left _ fun a ha =>
          mem_erase.2 ⟨fun e => hiS (mem_image.2 ⟨a, ha, e ▸ hzi⟩), h1 ha⟩)
      have hUi : ∀ u ∈ U, row u = i := by
        intro u hu
        obtain ⟨a, -, ha⟩ := mem_biUnion.1 hu
        exact mem_P.1 (mem_filter.1 ha).1
      have hsum := sum_from_small hR (Ne.symm (mem_erase.1 hk).1) U hUi hUc
      rw [← hD, ← ht] at hsum
      set A := ∑ w ∈ U, (F G row k w).card with hA
      have htt : t * t ≤ m * (m + 1) := Nat.mul_le_mul hi (hi.trans (Nat.le_succ _))
      have hAlt : A < n := by
        by_contra hcon
        have h1 : n * (n + D - m * (m + 1)) ≤ t * t * n :=
          (Nat.mul_le_mul_right _ (by omega)).trans hsum
        rw [Nat.mul_comm (t * t)] at h1
        have := Nat.le_of_mul_le_mul_left h1 (n_pos hR)
        omega
      have hlt : (U.biUnion fun w => F G row k w).card < C.card :=
        lt_of_le_of_lt card_biUnion_le (by omega)
      obtain ⟨v, hv, hv'⟩ := exists_mem_notMem_of_card_lt_card hlt
      refine ⟨v, hv, ?_⟩
      have hdis : ∀ a ∈ S, Disjoint (F G row i v) (F G row i a) := by
        intro a ha
        rw [disjoint_left]
        intro w hwv hwa
        refine hv' (mem_biUnion.2 ⟨w, mem_biUnion.2 ⟨a, ha, hwa⟩, ?_⟩)
        exact mem_filter.2 ⟨(mem_inter.1 hv).1, (mem_filter.1 hwv).2.symm⟩
      intro a ha b hb hab
      rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
      · exact absurd rfl hab
      · exact hdis b hb'
      · exact (hdis a ha').symm
      · exact hSd a ha' b hb' hab)
  rw [image_empty, empty_union] at himg
  exact ⟨T, hT, himg, hΦ⟩

/-- The common degree `c j i` from row `j` into the small row `i`. -/
noncomputable def c (G : SimpleGraph V) [DecidableRel G.Adj] (row : V → Fin (m + 1))
    (j i : Fin (m + 1)) : ℕ :=
  if h : ∃ x, row x = j then (F G row i h.choose).card else 0

omit hR in
lemma row_nonempty (hR : Rowed G m n row) (k : Fin (m + 1)) : ∃ v, row v = k := by
  obtain ⟨v, hv⟩ := card_pos.1 ((n_pos hR).trans_le (hR.big k))
  exact ⟨v, mem_P.1 hv⟩

lemma card_F_eq {i j : Fin (m + 1)} (hi : d row n i ≤ m) (hij : i ≠ j) {x : V} (hx : row x = j) :
    (F G row i x).card = c G row j i := by
  have h : ∃ x, row x = j := ⟨x, hx⟩
  rw [c, dite_eq_left h]
  exact le_antisymm (const_deg hR hi hij hx h.choose_spec) (const_deg hR hi hij h.choose_spec hx)

/-- Identity (3). -/
lemma sum_c {i : Fin (m + 1)} (hi : d row n i ≤ m) :
    ∑ j ∈ univ.erase i, c G row j i = d row n i := by
  obtain ⟨T, hT, himg, hdis⟩ := exists_disjoint hR hi
  have hTc : T.card = m := by
    rw [← card_rows hR hT, himg, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  have hiT : i ∉ T.image row := by rw [himg]; simp
  rw [← card_biUnion_F hR hT hTc hiT, card_biUnion fun a ha b hb => hdis a ha b hb, ← himg,
    sum_image (injOn_row hR hT)]
  exact sum_congr rfl fun a ha =>
    (card_F_eq hR hi (fun e => hiT (mem_image.2 ⟨a, ha, e.symm⟩)) rfl).symm

/-- Contributions to a small row are always disjoint. -/
lemma disjoint_F {i : Fin (m + 1)} (hi : d row n i ≤ m) {S : Finset V} (hS : Indep G S)
    (hiS : i ∉ S.image row) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    Disjoint (F G row i a) (F G row i b) := by
  obtain ⟨T, h1, h2, h3⟩ := extend_full hR.res (n_pos hR) S hS
    ((indep_le hR hS hiS).trans (Nat.le_succ _))
  have himg : T.image row = univ :=
    image_eq hR h2 (subset_univ _) (by rw [card_univ, Fintype.card_fin, h3])
  obtain ⟨z, hz, hzi⟩ := mem_image.1 (himg.symm ▸ mem_univ i)
  set T' := T.erase z with hT'
  have hi' : i ∉ T'.image row := by
    intro h
    obtain ⟨u, hu, hui⟩ := mem_image.1 h
    exact ne_of_mem_erase hu (injOn_row hR h2 (mem_of_mem_erase hu) hz (hui.trans hzi.symm))
  have hSsub : S ⊆ T' := fun s hs =>
    mem_erase.2 ⟨fun e => hiS (mem_image.2 ⟨s, hs, e ▸ hzi⟩), h1 hs⟩
  have hT'i : Indep G T' := h2.mono (erase_subset _ _)
  have hT'c : T'.card = m := by rw [hT', card_erase_of_mem hz]; omega
  have hsum : ∑ t ∈ T', (F G row i t).card = d row n i := by
    rw [← sum_c hR hi]
    have himg' : T'.image row = univ.erase i :=
      image_eq hR hT'i (fun j hj => mem_erase.2 ⟨fun e => hi' (e ▸ hj), mem_univ _⟩)
        (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
    rw [← himg', sum_image (injOn_row hR hT'i)]
    exact sum_congr rfl fun t ht =>
      card_F_eq hR hi (fun e => hi' (mem_image.2 ⟨t, ht, e.symm⟩)) rfl
  rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
  have haT := hSsub ha
  have hbT : b ∈ T'.erase a := mem_erase.2 ⟨hab.symm, hSsub hb⟩
  have hU := card_biUnion_F hR hT'i hT'c hi'
  rw [← insert_erase haT, biUnion_insert] at hU
  rw [← add_sum_erase _ _ haT] at hsum
  have h4 := card_union_add_card_inter (F G row i a) ((T'.erase a).biUnion (F G row i))
  have h5 : ((T'.erase a).biUnion (F G row i)).card ≤ ∑ t ∈ T'.erase a, (F G row i t).card :=
    card_biUnion_le
  have h6 : (F G row i a ∩ F G row i b).card ≤
      (F G row i a ∩ (T'.erase a).biUnion (F G row i)).card :=
    card_le_card (inter_subset_inter Subset.rfl (subset_biUnion_of_mem (F G row i) hbT))
  omega

/-- Two neighbours, in different rows, of a vertex in a small row are adjacent. -/
lemma adj_of_common {w u v : V} (hw : d row n (row w) ≤ m) (hu : G.Adj u w) (hv : G.Adj v w)
    (huw : row u ≠ row w) (hvw : row v ≠ row w) (huv : row u ≠ row v) : G.Adj u v := by
  by_contra h
  have hI : Indep G {u, v} := by
    intro a ha b hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact G.irrefl
    · exact h
    · exact fun h' => h h'.symm
    · exact G.irrefl
  have hiS : row w ∉ ({u, v} : Finset V).image row := by
    simp only [image_insert, image_singleton, mem_insert, mem_singleton, not_or]
    exact ⟨huw.symm, hvw.symm⟩
  have := disjoint_F hR hw hI hiS (a := u) (b := v) (by simp) (by simp) fun e => huv (e ▸ rfl)
  exact disjoint_left.1 this (mem_filter.2 ⟨mem_P.2 rfl, hu⟩) (mem_filter.2 ⟨mem_P.2 rfl, hv⟩)

omit hR in
/-- Two rows joined by an edge. -/
def Q (G : SimpleGraph V) (row : V → Fin (m + 1)) (i j : Fin (m + 1)) : Prop :=
  i ≠ j ∧ ∃ u v, row u = i ∧ row v = j ∧ G.Adj u v

omit hR [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Q_symm {i j : Fin (m + 1)} (h : Q G row i j) : Q G row j i := by
  obtain ⟨h1, u, v, h2, h3, h4⟩ := h
  exact ⟨h1.symm, v, u, h3, h2, h4.symm⟩

lemma Q_nbr {i j : Fin (m + 1)} (h : Q G row i j) {w : V} (hw : row w = i) :
    ∃ z, row z = j ∧ G.Adj w z := by
  obtain ⟨h1, u, v, h2, h3, h4⟩ := h
  subst h2 h3
  exact has_nbr hR h4 h1 hw

lemma Q_clique {i j h : Fin (m + 1)} (hi : d row n i ≤ m) (hj : Q G row i j) (hh : Q G row i h)
    (hjh : j ≠ h) : Q G row j h := by
  obtain ⟨w, hw⟩ := row_nonempty hR i
  obtain ⟨u, hu, hwu⟩ := Q_nbr hR hj hw
  obtain ⟨v, hv, hwv⟩ := Q_nbr hR hh hw
  refine ⟨hjh, u, v, hu, hv, ?_⟩
  exact adj_of_common hR (w := w) (hw ▸ hi) hwu.symm hwv.symm (by rw [hu, hw]; exact hj.1.symm)
    (by rw [hv, hw]; exact hh.1.symm) (by rw [hu, hv]; exact hjh)

lemma c_pos {i j : Fin (m + 1)} (hi : d row n i ≤ m) (h : Q G row j i) : 0 < c G row j i := by
  obtain ⟨x, hx⟩ := row_nonempty hR j
  obtain ⟨z, hz, hxz⟩ := Q_nbr hR h hx
  rw [← card_F_eq hR hi h.1.symm hx]
  exact card_pos.2 ⟨z, mem_filter.2 ⟨mem_P.2 hz, hxz⟩⟩

lemma c_le {i j : Fin (m + 1)} (hi : d row n i ≤ m) (h : j ≠ i) : c G row j i ≤ d row n i := by
  have := single_le_sum (f := fun j => c G row j i) (s := univ.erase i)
    (fun _ _ => Nat.zero_le _) (mem_erase.2 ⟨h, mem_univ _⟩)
  rwa [sum_c hR hi] at this

lemma Q_of_c {i j : Fin (m + 1)} (hi : d row n i ≤ m) (h : j ≠ i) (hc : 0 < c G row j i) :
    Q G row j i := by
  obtain ⟨x, hx⟩ := row_nonempty hR j
  rw [← card_F_eq hR hi h.symm hx] at hc
  obtain ⟨z, hz⟩ := card_pos.1 hc
  have := mem_filter.1 hz
  exact ⟨h, x, z, hx, mem_P.1 this.1, this.2⟩

/-- Size of the survivors of a small row after a partial transversal. -/
lemma surv_small {i : Fin (m + 1)} (hi : d row n i ≤ m) {S : Finset V} (hS : Indep G S)
    (hiS : i ∉ S.image row) :
    (P row i ∩ rem G S).card + ∑ a ∈ S, c G row (row a) i = n + d row n i := by
  have h1 : P row i ∩ rem G S = P row i \ S.biUnion (F G row i) := by
    ext w
    rw [mem_inter, mem_sdiff, mem_biUnion]
    refine and_congr_right fun hw => ?_
    constructor
    · rintro h ⟨a, ha, haw⟩
      exact (mem_rem.1 h a ha).2 (mem_filter.1 haw).2
    · intro h
      refine mem_rem.2 fun v hv => ⟨fun e => ?_, fun hadj => h ⟨v, hv, mem_filter.2 ⟨hw, hadj⟩⟩⟩
      exact hiS (mem_image.2 ⟨v, hv, e ▸ mem_P.1 hw⟩)
  have h2 : S.biUnion (F G row i) ⊆ P row i := biUnion_subset.2 fun t _ => filter_subset _ _
  have h3 : (S.biUnion (F G row i)).card = ∑ a ∈ S, c G row (row a) i := by
    rw [card_biUnion fun a ha b hb hab => disjoint_F hR hi hS hiS ha hb hab]
    exact sum_congr rfl fun a ha =>
      card_F_eq hR hi (fun e => hiS (mem_image.2 ⟨a, ha, e.symm⟩)) rfl
  rw [h1, card_sdiff_of_subset h2, ← h3, ← card_P hR]
  have := card_le_card h2
  omega

/-- A small row and a survivor outside it: all neighbours in that row survive. -/
lemma F_subset_rem {i : Fin (m + 1)} (hi : d row n i ≤ m) {S : Finset V} (hS : Indep G S)
    (hiS : i ∉ S.image row) {v : V} (hv : v ∈ rem G S) (hvi : row v ≠ i) :
    F G row i v ⊆ P row i ∩ rem G S := by
  intro w hw
  have hw' := mem_filter.1 hw
  refine mem_inter.2 ⟨hw'.1, mem_rem.2 fun a ha => ⟨fun e => ?_, fun hadj => ?_⟩⟩
  · exact hiS (mem_image.2 ⟨a, ha, e ▸ mem_P.1 hw'.1⟩)
  · have hiS' : i ∉ (insert v S).image row := by
      rw [image_insert, mem_insert, not_or]
      exact ⟨Ne.symm hvi, hiS⟩
    have := disjoint_F hR hi (indep_insert hS hv) hiS' (a := v) (b := a) (mem_insert_self _ _)
      (mem_insert_of_mem ha) fun e => notMem_of_mem_rem hv (e ▸ ha)
    exact disjoint_left.1 this hw (mem_filter.2 ⟨hw'.1, hadj⟩)

lemma four_half {i h j : Fin (m + 1)} (hi : d row n i ≤ m) (hh : d row n h ≤ m) (hih : i ≠ h)
    (hji : Q G row j i) (hjh : Q G row j h) :
    c G row h i = c G row i h ∧ c G row j h = c G row h i := by
  have hij := hji.1.symm
  have hhj := hjh.1.symm
  set K := ((univ.erase i).erase h).erase j with hKdef
  obtain ⟨T, -, hT, himg, -⟩ := extend_rows K ∅ (fun _ => True) indep_empty trivial (by simp)
    (fun S hS _ k _ hkS _ => by
      obtain ⟨v, hv⟩ := card_pos.1 ((n_pos hR).trans_le (le_surv hR hS hkS))
      exact ⟨v, hv, trivial⟩)
  rw [image_empty, empty_union] at himg
  have hiT : i ∉ T.image row := by rw [himg]; simp [hKdef]
  have hhT : h ∉ T.image row := by rw [himg]; simp [hKdef]
  have hjT : j ∉ T.image row := by rw [himg]; simp [hKdef]
  have hTc : T.card + 2 = m := by
    rw [← card_rows hR hT, himg, hKdef]
    have h1 := card_compl_two hih
    have h2 := card_erase_add_one (s := (univ.erase i).erase h) (a := j)
      (mem_erase.2 ⟨hhj.symm, mem_erase.2 ⟨hij.symm, mem_univ _⟩⟩)
    omega
  have hmem : ∀ a b : Fin (m + 1), a ∉ T.image row → a ≠ b → ∀ v, row v = b →
      a ∉ (insert v T).image row := by
    intro a b ha hab v hv
    rw [image_insert, mem_insert, not_or, hv]
    exact ⟨hab, ha⟩
  have hins : ∀ v ∈ rem G T, (insert v T).card + 1 = m := by
    intro v hv
    rw [card_insert_of_notMem (notMem_of_mem_rem hv)]
    omega
  have step : ∀ a, d row n a ≤ m → ∀ v ∈ rem G T, a ∉ (insert v T).image row →
      (P row a ∩ rem G (insert v T)).card + c G row (row v) a
        = (P row a ∩ rem G T).card := by
    intro a ha v hv haT
    have h1 := surv_small hR ha (indep_insert hT hv) haT
    have h2 := surv_small hR ha hT (fun h => haT (image_subset_image (subset_insert _ _) h))
    rw [sum_insert (notMem_of_mem_rem hv)] at h1
    omega
  -- choose a survivor of row `j`
  obtain ⟨v, hv⟩ := card_pos.1 ((n_pos hR).trans_le (le_surv hR hT hjT))
  rw [mem_inter, mem_P] at hv
  have hNi := surv_small hR hi hT hiT
  have hNh := surv_small hR hh hT hhT
  -- the total deleted so far
  have hsplit : ∀ a b : Fin (m + 1), a ≠ b → a ≠ j → b ≠ j → d row n a ≤ m →
      (∀ k, k ∈ T.image row ↔ k ≠ a ∧ k ≠ b ∧ k ≠ j) →
      (P row a ∩ rem G T).card = n + c G row b a + c G row j a := by
    intro a b hab haj hbj ha himgab
    have haT : a ∉ T.image row := fun h => ((himgab a).1 h).1 rfl
    have h1 := surv_small hR ha hT haT
    have h2 := sum_c hR (i := a) ha
    have h3 : univ.erase a = insert b (insert j (T.image row)) := by
      ext k
      simp only [mem_erase, mem_univ, and_true, mem_insert, himgab]
      constructor
      · intro hk
        by_cases hkb : k = b
        · exact Or.inl hkb
        by_cases hkj : k = j
        · exact Or.inr (Or.inl hkj)
        exact Or.inr (Or.inr ⟨hk, hkb, hkj⟩)
      · rintro (rfl | rfl | hk)
        · exact hab.symm
        · exact haj.symm
        · exact hk.1
    rw [h3, sum_insert, sum_insert, sum_image (injOn_row hR hT)] at h2
    · omega
    · exact fun h => ((himgab j).1 h).2.2 rfl
    · rw [mem_insert, not_or]
      exact ⟨hbj, fun h => ((himgab b).1 h).2.1 rfl⟩
  have himgk : ∀ k, k ∈ T.image row ↔ k ≠ i ∧ k ≠ h ∧ k ≠ j := by
    intro k
    rw [himg, hKdef]
    simp only [mem_erase, mem_univ, and_true]
    tauto
  have Ni := hsplit i h hih hij hhj hi himgk
  have Nh := hsplit h i hih.symm hhj hij hh (fun k => (himgk k).trans (by tauto))
  -- choosing in row `j` gives `a = a'`
  have haa : c G row h i = c G row i h := by
    have h1 := step i hi v hv.2 (hmem i j hiT hij v hv.1)
    have h2 := step h hh v hv.2 (hmem h j hhT hhj v hv.1)
    have h3 := (two_rows hR (indep_insert hT hv.2) (hins v hv.2) hih (hmem i j hiT hij v hv.1)
      (hmem h j hhT hhj v hv.1)).1
    rw [hv.1] at h1 h2
    omega
  have hrow_of : ∀ a, ∀ v ∈ P row a ∩ rem G T, row v = a ∧ v ∈ rem G T := by
    intro a v hv
    rw [mem_inter, mem_P] at hv
    exact hv
  -- choosing in row `i`
  have hdeg : ∀ u ∈ P row i ∩ rem G T,
      ((P row j ∩ rem G T).filter (G.Adj u)).card + (n + c G row j h)
        = (P row j ∩ rem G T).card := by
    intro u hu
    obtain ⟨hui, hur⟩ := hrow_of i u hu
    have hhT' := hmem h i hhT hih.symm u hui
    have hjT' := hmem j i hjT hij.symm u hui
    have h1 := step h hh u hur hhT'
    rw [hui] at h1
    have h2 := (two_rows hR (indep_insert hT hur) (hins u hur) hhj hhT' hjT').1
    have h3 : P row j ∩ rem G (insert u T)
        = (P row j ∩ rem G T).filter fun w => ¬ G.Adj u w := by
      ext w
      rw [mem_inter, rem_insert, mem_filter, mem_filter, mem_inter]
      constructor
      · rintro ⟨h1, h2, -, h3⟩
        exact ⟨⟨h1, h2⟩, h3⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, h2, fun e => hij ?_, h3⟩
        rw [← hui, ← e, mem_P.1 h1]
    have h4 := card_filter_add_card_filter_not (s := P row j ∩ rem G T) (G.Adj u)
    rw [← h3] at h4
    omega
  have hback : ∀ w ∈ P row j ∩ rem G T,
      (bipartiteBelow G.Adj (P row i ∩ rem G T) w).card = c G row j i := by
    intro w hw
    obtain ⟨hwj, hwr⟩ := hrow_of j w hw
    have h1 : bipartiteBelow G.Adj (P row i ∩ rem G T) w = F G row i w := by
      refine Finset.Subset.antisymm (fun z hz => ?_) (fun z hz => ?_)
      · rw [bipartiteBelow, mem_filter, mem_inter] at hz
        exact mem_filter.2 ⟨hz.1.1, hz.2.symm⟩
      · exact mem_filter.2 ⟨F_subset_rem hR hi hT hiT hwr (hwj ▸ hij.symm) hz,
          (mem_filter.1 hz).2.symm⟩
    rw [h1, card_F_eq hR hi hij hwj]
  have hcount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    (s := P row i ∩ rem G T) (t := P row j ∩ rem G T)
  rw [sum_congr rfl hback, sum_const, smul_eq_mul] at hcount
  have hNj : n + c G row j h ≤ (P row j ∩ rem G T).card := by
    obtain ⟨u, hu⟩ := card_pos.1 ((n_pos hR).trans_le (le_surv hR hT hiT))
    have := hdeg u hu
    omega
  set a := c G row h i with ha
  set b := c G row j i with hb
  set b' := c G row j h with hb'
  set Nj := (P row j ∩ rem G T).card with hNjd
  have habove : ∀ u ∈ P row i ∩ rem G T,
      (bipartiteAbove G.Adj (P row j ∩ rem G T) u).card = Nj - (n + b') := by
    intro u hu
    exact Nat.eq_sub_of_add_eq (hdeg u hu)
  rw [sum_congr rfl habove, sum_const, smul_eq_mul, Ni] at hcount
  have hb0 : 0 < b := c_pos hR hi hji
  have hbm : b ≤ m := (c_le hR hi hij.symm).trans hi
  have ham : a ≤ m := (c_le hR hi hih.symm).trans hi
  have hb'm : b' ≤ m := (c_le hR hh hhj.symm).trans hh
  have hb'a : b' = a := by
    have hlarge := hR.large
    obtain ⟨δ, hδ⟩ : ∃ δ, Nj = n + b' + δ := ⟨Nj - (n + b'), by omega⟩
    rw [hδ, Nat.add_sub_cancel_left] at hcount
    have key : ((n : ℤ) + a) * ((δ : ℤ) - b) = b * ((b' : ℤ) - a) := by
      have : ((n : ℤ) + a + b) * δ = ((n : ℤ) + b' + δ) * b := by exact_mod_cast hcount
      linear_combination this
    have hm2 : m * m < n := by nlinarith
    have h1 : (b : ℤ) * ((b' : ℤ) - a) < n + a := by
      have : (b : ℤ) * b' ≤ m * m := by exact_mod_cast Nat.mul_le_mul hbm hb'm
      have h2 : ((m : ℤ) * m) < n := by exact_mod_cast hm2
      nlinarith [mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg a)]
    have h2 : -((n : ℤ) + a) < b * ((b' : ℤ) - a) := by
      have : (b : ℤ) * a ≤ m * m := by exact_mod_cast Nat.mul_le_mul hbm ham
      have h2 : ((m : ℤ) * m) < n := by exact_mod_cast hm2
      nlinarith [mul_nonneg (Int.natCast_nonneg b) (Int.natCast_nonneg b')]
    have h3 : (b : ℤ) * ((b' : ℤ) - a) = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := (n : ℤ) + a) ⟨_, key.symm⟩ (abs_lt.2 ⟨h2, h1⟩)
    rcases mul_eq_zero.1 h3 with h4 | h4 <;> omega
  exact ⟨haa, hb'a⟩

/-- Equation (4): two small rows with a common neighbour. -/
lemma four_eq {i h j : Fin (m + 1)} (hi : d row n i ≤ m) (hh : d row n h ≤ m) (hih : i ≠ h)
    (hji : Q G row j i) (hjh : Q G row j h) :
    c G row h i = c G row j i ∧ c G row i h = c G row j i := by
  obtain ⟨h1, h2⟩ := four_half hR hi hh hih hji hjh
  obtain ⟨h3, h4⟩ := four_half hR hh hi hih.symm hjh hji
  omega

/-- A set of rows closed under adjacency and containing a row is everything. -/
lemma closed_eq_univ (hconn : G.Connected) (N : Finset (Fin (m + 1))) (hne : N.Nonempty)
    (hcl : ∀ a b, a ∈ N → Q G row a b → b ∈ N) : N = univ := by
  have walk : ∀ u v : V, G.Walk u v → row u ∈ N → row v ∈ N := by
    intro u v p
    induction p with
    | nil => exact id
    | @cons a b c hab p ih =>
      intro ha
      apply ih
      by_cases e : row a = row b
      · exact e ▸ ha
      · exact hcl _ _ ha ⟨e, a, b, rfl, rfl, hab⟩
  refine eq_univ_of_forall fun k => ?_
  obtain ⟨i, hi⟩ := hne
  obtain ⟨u, hu⟩ := row_nonempty hR i
  obtain ⟨v, hv⟩ := row_nonempty hR k
  obtain ⟨p⟩ := hconn.preconnected u v
  exact hv ▸ walk u v p (hu ▸ hi)

/-- A row that is not adjacent to every other row starts an induced path of length two. -/
lemma exists_path (hconn : G.Connected) {i k₀ : Fin (m + 1)} (hk₀ : i ≠ k₀)
    (h : ¬ Q G row i k₀) : ∃ j k, Q G row i j ∧ Q G row j k ∧ i ≠ k ∧ ¬ Q G row i k := by
  classical
  by_contra hno
  have huniv := closed_eq_univ hR hconn (univ.filter fun k => k = i ∨ Q G row i k)
    ⟨i, by simp⟩ (fun a b ha hab => by
      rw [mem_filter] at ha ⊢
      refine ⟨mem_univ _, ?_⟩
      rcases ha.2 with rfl | ha
      · exact Or.inr hab
      by_cases hbi : b = i
      · exact Or.inl hbi
      by_contra hb
      rw [not_or] at hb
      exact hno ⟨a, b, ha, hab, Ne.symm hbi, hb.2⟩)
  have : k₀ ∈ univ.filter fun k => k = i ∨ Q G row i k := by
    rw [huniv]; exact mem_univ _
  rcases (mem_filter.1 this).2 with h1 | h1
  · exact hk₀ h1.symm
  · exact h h1

/-- Around a deficient row there is a row whose excess pays for the whole component. -/
lemma exists_payer (hconn : G.Connected) (C : Finset (Fin (m + 1))) {i : Fin (m + 1)}
    (hi : d row n i < m) (hC : ∀ h, h ∈ C ↔ d row n h < m ∧ (h = i ∨ Q G row i h)) :
    ∃ j, m ≤ d row n j ∧ (∀ h ∈ C, Q G row h j) ∧
      ∑ h ∈ C, (m - d row n h) < d row n j - m := by
  classical
  have hi' : d row n i ≤ m := hi.le
  have hiC : i ∈ C := (hC i).2 ⟨hi, Or.inl rfl⟩
  have hlarge := hR.large
  -- the row `i` misses some other row
  have hmiss : ∃ k₀, i ≠ k₀ ∧ ¬ Q G row i k₀ := by
    by_contra hno
    have hall : ∀ k ∈ univ.erase i, 1 ≤ c G row k i := fun k hk =>
      c_pos hR hi' (Q_symm (by
        by_contra h
        exact hno ⟨k, (mem_erase.1 hk).1.symm, h⟩))
    have := card_nsmul_le_sum _ _ 1 hall
    rw [sum_c hR hi', card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at this
    omega
  obtain ⟨k₀, hk₀, hnq⟩ := hmiss
  obtain ⟨j, k, hij, hjk, hik, hnik⟩ := exists_path hR hconn hk₀ hnq
  have hj : m < d row n j := by
    by_contra hcon
    exact hnik (Q_clique hR (i := j) (by omega) (Q_symm hij) hjk hik)
  set b := c G row j i with hb
  have hb0 : 0 < b := c_pos hR hi' (Q_symm hij)
  have hCne : ∀ h ∈ C, h ≠ j := by
    intro h hh e
    have := ((hC h).1 hh).1
    rw [e] at this
    omega
  have hCj : ∀ h ∈ C, Q G row h j := by
    intro h hh
    rcases ((hC h).1 hh).2 with rfl | hq
    · exact hij
    · exact Q_clique hR hi' hq hij (hCne h hh)
  have hCc : ∀ h ∈ C.erase i, c G row h i = b := by
    intro h hh
    rw [mem_erase] at hh
    exact (four_eq hR hi' ((hC h).1 hh.2).1.le hh.1.symm (Q_symm hij)
      (Q_symm (hCj h hh.2))).1
  have hpb : C.card * b ≤ d row n i := by
    have hsub : insert j (C.erase i) ⊆ univ.erase i := by
      intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact mem_erase.2 ⟨hij.1.symm, mem_univ _⟩
      · exact mem_erase.2 ⟨(mem_erase.1 hx).1, mem_univ _⟩
    have h1 := sum_le_sum_of_subset (f := fun l => c G row l i) hsub
    rw [sum_c hR hi', sum_insert (fun h => hCne j (mem_of_mem_erase h) rfl),
      sum_congr rfl hCc, sum_const, smul_eq_mul, ← hb] at h1
    have h2 := card_erase_add_one hiC
    rw [← h2, Nat.add_mul, one_mul, Nat.add_comm]
    exact h1
  -- every vertex of row `i` has at least `b + 1` neighbours in row `j`
  have hmore : ∀ x ∈ P row i, b + 1 ≤ (F G row j x).card := by
    intro x hx
    have hxi := mem_P.1 hx
    obtain ⟨y, hyj, hxy⟩ := Q_nbr hR hij hxi
    obtain ⟨z, hzk, hyz⟩ := Q_nbr hR hjk hyj
    have hzx : z ≠ x := fun e => hik (by rw [← hxi, ← e, hzk])
    have hxz : x ∈ rem G {z} := by
      refine mem_rem.2 fun v hv => ?_
      rw [mem_singleton.1 hv]
      exact ⟨hzx.symm, fun h => hnik ⟨hik, x, z, hxi, hzk, h.symm⟩⟩
    have hjk' : j ≠ k := hjk.1
    set K := ((univ.erase i).erase j).erase k with hKdef
    have hz1 : Indep G {z} := by simp [Indep]
    obtain ⟨T, hzT, hT, himg, hxT⟩ := preserve hR (S₀ := {z}) (X := {x}) hz1
      (singleton_subset_iff.2 hxz) (by simp) K
      (fun l hl => by
        rw [image_singleton, mem_singleton, hzk]
        exact (mem_erase.1 hl).1)
      (fun l hl v hv => by
        rw [mem_singleton.1 hv, hxi]
        simp only [hKdef, mem_erase] at hl
        exact hl.2.2.1.symm)
    have himg' : T.image row = (univ.erase i).erase j := by
      rw [himg, image_singleton, hzk, hKdef, ← insert_eq,
        insert_erase (mem_erase.2 ⟨hjk'.symm, mem_erase.2 ⟨hik.symm, mem_univ _⟩⟩)]
    have hTc : T.card + 1 = m := by rw [← card_rows hR hT, himg', card_compl_two hij.1]
    have hiT : i ∉ T.image row := by rw [himg']; simp
    have hjT : j ∉ T.image row := by rw [himg']; simp
    have hxr : x ∈ rem G T := hxT (mem_singleton_self _)
    obtain ⟨heq, h1, h2⟩ := two_rows hR hT hTc hij.1 hiT hjT
    have hback : ∀ v ∈ P row j ∩ rem G T,
        (P row i ∩ rem G T).filter (G.Adj v) = F G row i v := by
      intro v hv
      rw [mem_inter, mem_P] at hv
      refine Finset.Subset.antisymm (filter_subset_filter _ inter_subset_left) fun w hw => ?_
      exact mem_filter.2 ⟨F_subset_rem hR hi' hT hiT hv.2 (hv.1 ▸ hij.1.symm) hw,
        (mem_filter.1 hw).2⟩
    obtain ⟨v, hv⟩ := card_pos.1 ((n_pos hR).trans_le (le_surv hR hT hjT))
    have he := h2 v hv
    rw [hback v hv, card_F_eq hR hi' hij.1 (mem_P.1 (mem_inter.1 hv).1), ← hb] at he
    have hx' : x ∈ P row i ∩ rem G T := mem_inter.2 ⟨hx, hxr⟩
    have hex := h1 x hx'
    have hyr : y ∉ (P row j ∩ rem G T).filter (G.Adj x) := by
      intro h
      have := (mem_rem.1 (mem_inter.1 (mem_filter.1 h).1).2 z (hzT (mem_singleton_self _))).2
      exact this hyz.symm
    have hsub : insert y ((P row j ∩ rem G T).filter (G.Adj x)) ⊆ F G row j x := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · exact mem_filter.2 ⟨mem_P.2 hyj, hxy⟩
      · exact filter_subset_filter _ inter_subset_left hw
    have := card_le_card hsub
    rw [card_insert_of_notMem hyr] at this
    omega
  refine ⟨j, hj.le, hCj, ?_⟩
  have hcount := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
    (s := P row i) (t := P row j)
  have e1 : ∀ x ∈ P row i, b + 1 ≤ (bipartiteAbove G.Adj (P row j) x).card := hmore
  have e2 : ∀ v ∈ P row j, (bipartiteBelow G.Adj (P row i) v).card = b := by
    intro v hv
    have : bipartiteBelow G.Adj (P row i) v = F G row i v := by
      ext w
      simp [bipartiteBelow, F, G.adj_comm]
    rw [this, card_F_eq hR hi' hij.1 (mem_P.1 hv)]
  have h1 := card_nsmul_le_sum _ _ (b + 1) e1
  rw [hcount, sum_congr rfl e2, sum_const, smul_eq_mul, smul_eq_mul, card_P hR,
    card_P hR] at h1
  have h2 : ∑ h ∈ C, (m - d row n h) ≤ C.card * m := by
    refine (sum_le_card_nsmul _ _ m fun h _ => Nat.sub_le _ _).trans ?_
    rw [smul_eq_mul]
  have htm : d row n i ≤ m := hi'
  have hbm : b ≤ m := (c_le hR hi' hij.1.symm).trans htm
  have h3 : C.card * m * b ≤ m * m := by
    calc C.card * m * b = (C.card * b) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right _ (hpb.trans htm)
  have h4 : m * b ≤ m * m := Nat.mul_le_mul_left _ hbm
  have h5 : (C.card * m + m) * b < d row n j * b := by
    have : n ≤ d row n j * b := by nlinarith
    rw [Nat.add_mul]
    nlinarith
  have h6 := Nat.lt_of_mul_lt_mul_right h5
  omega

/-- No row is deficient. -/
lemma d_eq (hconn : G.Connected) (i : Fin (m + 1)) : d row n i = m := by
  classical
  have hge : ∀ i, m ≤ d row n i := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i₀, hi₀⟩ := hcon
    set D := univ.filter fun h => d row n h < m with hD
    let comp : Fin (m + 1) → Finset (Fin (m + 1)) := fun i =>
      univ.filter fun h => d row n h < m ∧ (h = i ∨ Q G row i h)
    let Good : Finset (Fin (m + 1)) → Fin (m + 1) → Prop := fun C j =>
      m ≤ d row n j ∧ (∀ h ∈ C, Q G row h j) ∧ ∑ h ∈ C, (m - d row n h) < d row n j - m
    let pay : Fin (m + 1) → Fin (m + 1) := fun i => Classical.epsilon (Good (comp i))
    have hpay : ∀ i ∈ D, Good (comp i) (pay i) := fun i hi =>
      Classical.epsilon_spec
        (exists_payer hR hconn (comp i) (mem_filter.1 hi).2 fun h => by simp [comp])
    have hfib : ∀ j ∈ univ \ D, ∑ h ∈ D with pay h = j, (m - d row n h) ≤ d row n j - m := by
      intro j _
      rcases (D.filter fun h => pay h = j).eq_empty_or_nonempty with h | ⟨h₀, hh₀⟩
      · simp [h]
      rw [mem_filter] at hh₀
      have g₀ := hpay h₀ hh₀.1
      have hsub : (D.filter fun h => pay h = j) ⊆ comp h₀ := by
        intro h hh
        rw [mem_filter] at hh
        have g := hpay h hh.1
        have hh1 := (mem_filter.1 hh.1).2
        have hh2 := (mem_filter.1 hh₀.1).2
        refine mem_filter.2 ⟨mem_univ _, hh1, ?_⟩
        by_cases e : h = h₀
        · exact Or.inl e
        right
        have q : Q G row h j := hh.2 ▸ g.2.1 h (mem_filter.2 ⟨mem_univ _, hh1, Or.inl rfl⟩)
        have q₀ : Q G row h₀ j :=
          hh₀.2 ▸ g₀.2.1 h₀ (mem_filter.2 ⟨mem_univ _, hh2, Or.inl rfl⟩)
        have h4 := (four_eq hR hh2.le hh1.le (Ne.symm e) (Q_symm q₀) (Q_symm q)).1
        have hpos := c_pos hR hh2.le (Q_symm q₀)
        rw [← h4] at hpos
        exact Q_symm (Q_of_c hR hh2.le e hpos)
      have := sum_le_sum_of_subset (f := fun h => m - d row n h) hsub
      have := g₀.2.2
      rw [hh₀.2] at this
      omega
    have hmaps : ∀ h ∈ D, pay h ∈ univ \ D := fun h hh => by
      have := (hpay h hh).1
      simp [hD, this]
    have htot : ∑ h ∈ D, (m - d row n h) < ∑ j ∈ univ \ D, (d row n j - m) := by
      rw [← sum_fiberwise_of_maps_to hmaps]
      have hi₀D : i₀ ∈ D := mem_filter.2 ⟨mem_univ _, hi₀⟩
      refine sum_lt_sum hfib ⟨pay i₀, hmaps _ hi₀D, ?_⟩
      have g := hpay i₀ hi₀D
      refine lt_of_le_of_lt (sum_le_sum_of_subset (f := fun h => m - d row n h) ?_) g.2.2
      intro h hh
      rw [mem_filter] at hh
      have g' := hpay h hh.1
      have hh1 := (mem_filter.1 hh.1).2
      refine mem_filter.2 ⟨mem_univ _, hh1, ?_⟩
      by_cases e : h = i₀
      · exact Or.inl e
      right
      have q : Q G row h (pay i₀) :=
        hh.2 ▸ g'.2.1 h (mem_filter.2 ⟨mem_univ _, hh1, Or.inl rfl⟩)
      have q₀ : Q G row i₀ (pay i₀) := g.2.1 i₀ (mem_filter.2 ⟨mem_univ _, hi₀, Or.inl rfl⟩)
      have h4 := (four_eq hR hi₀.le hh1.le (Ne.symm e) (Q_symm q₀) (Q_symm q)).1
      have hpos := c_pos hR hi₀.le (Q_symm q₀)
      rw [← h4] at hpos
      exact Q_symm (Q_of_c hR hi₀.le e hpos)
    have hA : ∑ j ∈ univ \ D, d row n j
        = ∑ j ∈ univ \ D, (d row n j - m) + (univ \ D).card * m := by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      have : m ≤ d row n j := by simpa [hD] using hj
      omega
    have hB : ∑ h ∈ D, d row n h + ∑ h ∈ D, (m - d row n h) = D.card * m := by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun h hh => ?_
      have := (mem_filter.1 hh).2
      omega
    have h1 := sum_sdiff (f := d row n) (subset_univ D)
    have h2 := sum_d hR
    have h3 := card_sdiff_add_card_eq_card (subset_univ D)
    rw [card_univ, Fintype.card_fin] at h3
    have h4 : (univ \ D).card * m + D.card * m = m * (m + 1) := by
      rw [← Nat.add_mul, h3, Nat.mul_comm]
    omega
  have h1 := sum_d hR
  have h2 := sum_erase_add univ (fun j => d row n j) (mem_univ i)
  beta_reduce at h2
  have h3 := card_nsmul_le_sum (univ.erase i) (fun j => d row n j) m fun j _ => hge j
  beta_reduce at h3
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.add_sub_cancel] at h3
  have h4 := hge i
  rw [Nat.mul_add, Nat.mul_one] at h1
  omega

/-- All rows have size `n + m` and the edges between them form compatible perfect matchings. -/
theorem iso_product (hconn : G.Connected) : Nonempty (G ≃g productGraph m n) := by
  classical
  have hd := d_eq hR hconn
  have hsm : ∀ i, d row n i ≤ m := fun i => (hd i).le
  have hQ : ∀ i k : Fin (m + 1), i ≠ k → Q G row i k := by
    intro i k hik
    by_contra h
    obtain ⟨j, k', hij, hjk, hik', hnik⟩ := exists_path hR hconn hik h
    exact hnik (Q_clique hR (hsm j) (Q_symm hij) hjk hik')
  have hc : ∀ i j : Fin (m + 1), j ≠ i → c G row j i = 1 := by
    intro i j hji
    have h1 : ∀ k ∈ univ.erase i, 1 ≤ c G row k i := fun k hk =>
      c_pos hR (hsm i) (hQ _ _ (mem_erase.1 hk).1)
    have hj : j ∈ univ.erase i := mem_erase.2 ⟨hji, mem_univ _⟩
    have h2 := sum_c hR (hsm i)
    rw [← add_sum_erase _ _ hj, hd] at h2
    have h3 := card_nsmul_le_sum ((univ.erase i).erase j) (fun k => c G row k i) 1
      fun k hk => h1 k (mem_of_mem_erase hk)
    rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      smul_eq_mul, mul_one] at h3
    have := h1 j hj
    omega
  have hF : ∀ (i : Fin (m + 1)) (v : V), row v ≠ i → (F G row i v).card = 1 := fun i v hv => by
    rw [card_F_eq hR (hsm i) hv.symm rfl, hc i _ hv]
  have huniq : ∀ v a b : V, row a = row b → row v ≠ row a → G.Adj v a → G.Adj v b → a = b := by
    intro v a b hab hv ha hb
    have h1 := hF (row a) v hv
    exact card_le_one.1 h1.le a (mem_filter.2 ⟨mem_P.2 rfl, ha⟩) b
      (mem_filter.2 ⟨mem_P.2 hab.symm, hb⟩)
  -- the column of `v` is its partner in row `0`
  have hcol : ∀ v : V, ∃ w, row w = 0 ∧ (row v = 0 → w = v) ∧ (row v ≠ 0 → G.Adj v w) := by
    intro v
    by_cases hv : row v = 0
    · exact ⟨v, hv, fun _ => rfl, fun h => absurd hv h⟩
    · obtain ⟨w, hw⟩ := card_pos.1 (by rw [hF 0 v hv]; exact Nat.one_pos)
      have := mem_filter.1 hw
      exact ⟨w, mem_P.1 this.1, fun h => absurd h hv, fun _ => this.2⟩
  choose col hcol0 hzero hadjc using hcol
  have hinj : ∀ u v, row u = row v → col u = col v → u = v := by
    intro u v hr hcc
    by_cases hv : row v = 0
    · rw [← hzero u (hr.trans hv), ← hzero v hv, hcc]
    have hu : row u ≠ 0 := hr ▸ hv
    have au : G.Adj (col u) u := (hadjc u hu).symm
    have av : G.Adj (col u) v := hcc ▸ (hadjc v hv).symm
    exact huniq (col u) u v hr (by rw [hcol0]; exact Ne.symm hu) au av
  have hsize : (P row 0).card = n + m := by rw [card_P hR, hd]
  let e := (P row 0).equivFinOfCardEq hsize
  let f : V → Fin (m + 1) × Fin (n + m) := fun v => (row v, e ⟨col v, mem_P.2 (hcol0 v)⟩)
  have hfinj : Function.Injective f := by
    intro u v h
    simp only [f, Prod.mk.injEq, e.injective.eq_iff, Subtype.mk.injEq] at h
    exact hinj u v h.1 h.2
  have hcard : Fintype.card V = Fintype.card (Fin (m + 1) × Fin (n + m)) := by
    have h1 : Fintype.card V = ∑ k, (P row k).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f := row) fun _ _ => mem_univ _
    rw [h1, sum_congr rfl fun k _ => show (P row k).card = n + m by rw [card_P hR, hd]]
    simp
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, hcard⟩
  refine ⟨⟨Equiv.ofBijective f hbij, fun {u v} => ?_⟩⟩
  change (productGraph m n).Adj (f u) (f v) ↔ G.Adj u v
  rw [productGraph_adj]
  simp only [f, ne_eq, e.injective.eq_iff, Subtype.mk.injEq]
  constructor
  · rintro (⟨hr, hcc⟩ | ⟨hcc, hr⟩)
    · by_cases hu : row u = 0
      · have huv : col v = u := hcc ▸ hzero u hu
        have hv : row v ≠ 0 := fun h => hr (hu.trans h.symm)
        exact (huv ▸ hadjc v hv).symm
      by_cases hv : row v = 0
      · have hvu : col u = v := hcc.trans (hzero v hv)
        exact hvu ▸ hadjc u hu
      have au : G.Adj u (col u) := hadjc u hu
      have av : G.Adj v (col u) := hcc ▸ hadjc v hv
      exact adj_of_common hR (hsm _) au av (by rw [hcol0]; exact hu) (by rw [hcol0]; exact hv) hr
    · exact hR.clique u v (fun h => hcc (h ▸ rfl)) hr
  · intro hadj
    by_cases hr : row u = row v
    · exact Or.inr ⟨fun hcc => G.irrefl (hinj u v hr hcc ▸ hadj), hr⟩
    refine Or.inl ⟨hr, ?_⟩
    by_cases hu : row u = 0
    · rw [hzero u hu]
      have av : G.Adj v (col v) := hadjc v fun h => hr (hu.trans h.symm)
      exact huniq v u (col v) (by rw [hu, hcol0]) (Ne.symm hr) hadj.symm av
    by_cases hv : row v = 0
    · rw [hzero v hv]
      have au : G.Adj u (col u) := hadjc u hu
      exact huniq u (col u) v (by rw [hv, hcol0]) (by rw [hcol0]; exact hu) au hadj
    have au : G.Adj u (col u) := hadjc u hu
    have av : G.Adj v (col u) :=
      adj_of_common hR (w := u) (hsm _) hadj.symm au.symm (Ne.symm hr)
        (by rw [hcol0]; exact Ne.symm hu) (by rw [hcol0]; exact hv)
    have bv : G.Adj v (col v) := hadjc v hv
    exact huniq v (col u) (col v) (by rw [hcol0, hcol0]) (by rw [hcol0]; exact hv) av bv

end Classification

end Finite

/-! ## The product is residual, and the main theorem -/

lemma productGraph_residual (m n : ℕ) (hn : 0 < n) :
    IsConnectedResidual m n (productGraph m n) := by
  classical
  have : Nonempty (Fin (n + m)) := ⟨⟨0, by omega⟩⟩
  refine ⟨SimpleGraph.connected_top.boxProd SimpleGraph.connected_top,
    residualOn_of_res (G := productGraph m n) ?_⟩
  have key : ∀ I : Finset (Fin (m + 1) × Fin (n + m)), Indep (productGraph m n) I →
      rem (productGraph m n) I = (univ \ I.image Prod.fst) ×ˢ (univ \ I.image Prod.snd) ∧
      (univ \ I.image Prod.fst).card = m + 1 - I.card ∧
      (univ \ I.image Prod.snd).card = n + m - I.card := by
    intro I hI
    have hne : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → a.1 ≠ b.1 ∧ a.2 ≠ b.2 := by
      intro a ha b hb hab
      have h := hI a ha b hb
      rw [productGraph_adj] at h
      exact ⟨fun e => h (Or.inr ⟨fun e' => hab (Prod.ext e e'), e⟩),
        fun e => h (Or.inl ⟨fun e' => hab (Prod.ext e' e), e⟩)⟩
    have h1 : (I.image Prod.fst).card = I.card :=
      card_image_of_injOn fun a ha b hb e => by_contra fun h => (hne a ha b hb h).1 e
    have h2 : (I.image Prod.snd).card = I.card :=
      card_image_of_injOn fun a ha b hb e => by_contra fun h => (hne a ha b hb h).2 e
    refine ⟨?_, by rw [card_sdiff_of_subset (subset_univ _), h1, card_univ, Fintype.card_fin],
      by rw [card_sdiff_of_subset (subset_univ _), h2, card_univ, Fintype.card_fin]⟩
    ext w
    simp only [mem_rem, mem_product, mem_sdiff, mem_univ, true_and, mem_image, not_exists,
      not_and, productGraph_adj]
    constructor
    · intro h
      refine ⟨fun v hv e => ?_, fun v hv e => ?_⟩
      · exact (h v hv).2 (Or.inr ⟨fun e' => (h v hv).1 (Prod.ext e e').symm, e⟩)
      · exact (h v hv).2 (Or.inl ⟨fun e' => (h v hv).1 (Prod.ext e' e).symm, e⟩)
    · rintro ⟨h3, h4⟩ v hv
      refine ⟨fun e => h3 v hv (e ▸ rfl), ?_⟩
      rintro (⟨-, e⟩ | ⟨-, e⟩)
      · exact h4 v hv e
      · exact h3 v hv e
  constructor
  · intro I hI hc
    obtain ⟨h1, h2, h3⟩ := key I hI
    rw [h1, ← card_pos, card_product, h2, h3]
    exact Nat.mul_pos (by omega) (by omega)
  · intro I hI hc
    obtain ⟨h1, h2, h3⟩ := key I hI
    rw [h1]
    refine ⟨by rw [card_product, h2, h3, hc, Nat.add_sub_cancel_left, one_mul,
      Nat.add_sub_cancel], ?_⟩
    intro a ha b hb hab
    rw [coe_product, Set.mem_prod, mem_coe, mem_coe] at ha hb
    have : a.1 = b.1 := card_le_one.1 (by omega : (univ \ I.image Prod.fst).card ≤ 1)
      _ ha.1 _ hb.1
    rw [productGraph_adj]
    exact Or.inr ⟨fun e => hab (Prod.ext this e), this⟩

/-- Every connected `m`-`K_n`-residual graph of order at most `(m+1)(n+m)` is the product, when
`n > 2m(m+1)`. -/
theorem classification (m n : ℕ) (hm : 0 < m) (hlarge : 2 * m * (m + 1) < n) {V : Type*}
    [Finite V] (G : SimpleGraph V) (h : IsConnectedResidual m n G)
    (hcard : Nat.card V ≤ (m + 1) * (n + m)) : Nonempty (SimpleGraph.Iso G (productGraph m n)) := by
  classical
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  have hres := res_of_residualOn h.2
  obtain ⟨hdeg, row, hclique, hbig⟩ := exists_rows hres hm hlarge hcard
  have hR : Rowed G m n row := by
    refine ⟨hres, hclique, hbig, hm, hlarge, hdeg, ?_⟩
    have h1 : Fintype.card V = ∑ k, (P row k).card := by
      rw [← card_univ]
      exact card_eq_sum_card_fiberwise (f := row) fun _ _ => mem_univ _
    rw [← h1]
    refine hcard.trans (le_of_eq ?_)
    ring
  exact iso_product hR h.1

/-- **The conjecture of Erdős, Harary and Klawe**: for `n > 2m(m+1)` the minimum order of a
connected `m`-`K_n`-residual graph is `(m+1)(n+m)`, and `K_{m+1} □ K_{n+m}` is the only graph of
that order, up to isomorphism. -/
theorem connected_residual_minimum (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hlarge : 2 * m * (m + 1) < n) :
    IsConnectedResidual m n (productGraph m n) ∧
    Nat.card (Fin (m + 1) × Fin (n + m)) = (m + 1) * (n + m) ∧
    ∀ (V : Type*) (G : SimpleGraph V), Finite V → IsConnectedResidual m n G →
      (m + 1) * (n + m) ≤ Nat.card V ∧
      (Nat.card V = (m + 1) * (n + m) ↔
        Nonempty (SimpleGraph.Iso G (productGraph m n))) := by
  have hcardP : Nat.card (Fin (m + 1) × Fin (n + m)) = (m + 1) * (n + m) := by simp
  refine ⟨productGraph_residual m n hn, hcardP, fun V G hV h => ?_⟩
  have key : Nat.card V ≤ (m + 1) * (n + m) → Nat.card V = (m + 1) * (n + m) := fun hle => by
    obtain ⟨f⟩ := classification m n hm hlarge G h hle
    rw [Nat.card_congr f.toEquiv, hcardP]
  refine ⟨?_, fun e => classification m n hm hlarge G h e.le, fun ⟨f⟩ => ?_⟩
  · by_contra hc
    have := key (by omega)
    omega
  · rw [Nat.card_congr f.toEquiv, hcardP]

/-! ## Lower bounds for the cutoff -/

/-- A graph with two adjacent vertices having the same neighbours is not the product. -/
lemma not_iso_of_twins {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {V : Type*} (G : SimpleGraph V)
    {a b : V} (hab : G.Adj a b) (htw : ∀ w, w ≠ a → w ≠ b → (G.Adj a w ↔ G.Adj b w)) :
    ¬ Nonempty (SimpleGraph.Iso G (productGraph m n)) := by
  rintro ⟨f⟩
  have hxy := f.map_adj_iff.2 hab
  have main : ∀ w, w ≠ f a → w ≠ f b →
      ((productGraph m n).Adj (f a) w ↔ (productGraph m n).Adj (f b) w) := by
    intro w h1 h2
    obtain ⟨z, rfl⟩ := f.surjective w
    rw [f.map_adj_iff, f.map_adj_iff]
    exact htw z (fun e => h1 (e ▸ rfl)) (fun e => h2 (e ▸ rfl))
  have other : ∀ {k : ℕ}, 2 ≤ k → ∀ i : Fin k, ∃ j : Fin k, j ≠ i := fun hk i => by
    have : Nontrivial (Fin _) := Fin.nontrivial_iff_two_le.2 hk
    exact exists_ne i
  generalize f a = x at hxy main
  generalize f b = y at hxy main
  rw [productGraph_adj] at hxy
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨c, hc⟩ := other (show 2 ≤ n + m by omega) x.2
    have := main (x.1, c) (fun e => hc (by rw [← e])) (fun e => h1 (by rw [← e]))
    rw [productGraph_adj, productGraph_adj] at this
    rcases this.1 (Or.inr ⟨hc.symm, rfl⟩) with ⟨-, h⟩ | ⟨-, h⟩
    · exact hc (h.symm.trans h2.symm)
    · exact h1 h.symm
  · obtain ⟨c, hc⟩ := other (show 2 ≤ m + 1 by omega) x.1
    have := main (c, x.2) (fun e => hc (by rw [← e])) (fun e => h1 (by rw [← e]))
    rw [productGraph_adj, productGraph_adj] at this
    rcases this.1 (Or.inl ⟨hc.symm, rfl⟩) with ⟨-, h⟩ | ⟨-, h⟩
    · exact h1 h.symm
    · exact hc (h.symm.trans h2.symm)

/-! ### Clique substitution in Example 3 of Erdős, Harary and Klawe -/

/-- Replace every vertex by a clique of order `t`. -/
def blow {W : Type*} (H : SimpleGraph W) (t : ℕ) : SimpleGraph (W × Fin t) where
  Adj p q := H.Adj p.1 q.1 ∨ p.1 = q.1 ∧ p.2 ≠ q.2
  symm := ⟨fun _ _ h => h.imp (fun h => h.symm) fun h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (H.irrefl) fun h => h.2 rfl⟩

lemma blow_res {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    {m : ℕ} (hH : Res H m 2) (t : ℕ) (ht : 0 < t) [DecidableRel (blow H t).Adj] :
    Res (blow H t) m (2 * t) := by
  have key : ∀ I : Finset (W × Fin t), Indep (blow H t) I →
      Indep H (I.image Prod.fst) ∧ (I.image Prod.fst).card = I.card ∧
      rem (blow H t) I = rem H (I.image Prod.fst) ×ˢ univ := by
    intro I hI
    refine ⟨?_, card_image_of_injOn fun a ha b hb e => ?_, ?_⟩
    · intro a ha b hb h
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      exact hI x hx y hy (Or.inl h)
    · by_contra h
      exact hI a ha b hb (Or.inr ⟨e, fun e' => h (Prod.ext e e')⟩)
    · ext w
      rw [mem_product, mem_rem, mem_rem]
      simp only [mem_univ, and_true, mem_image, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]
      refine forall₂_congr fun v _ => ?_
      change w ≠ v ∧ ¬(H.Adj v.1 w.1 ∨ v.1 = w.1 ∧ v.2 ≠ w.2) ↔ w.1 ≠ v.1 ∧ ¬H.Adj v.1 w.1
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun e => h2 (Or.inr ⟨e.symm, fun e' => h1 (Prod.ext e e'.symm)⟩),
          fun h => h2 (Or.inl h)⟩
      · rintro ⟨h1, h2⟩
        refine ⟨fun e => h1 (e ▸ rfl), ?_⟩
        rintro (h | h)
        · exact h2 h
        · exact h1 h.1.symm
  constructor
  · intro I hI hc
    obtain ⟨h1, h2, h3⟩ := key I hI
    rw [h3]
    have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
    exact (hH.ne _ h1 (h2 ▸ hc)).product univ_nonempty
  · intro I hI hc
    obtain ⟨h1, h2, h3⟩ := key I hI
    obtain ⟨h4, h5⟩ := hH.last _ h1 (h2.trans hc)
    rw [h3]
    refine ⟨by rw [card_product, h4, card_univ, Fintype.card_fin], fun a ha b hb hab => ?_⟩
    rw [coe_product, Set.mem_prod] at ha hb
    by_cases e : a.1 = b.1
    · exact Or.inr ⟨e, fun e' => hab (Prod.ext e e')⟩
    · exact Or.inl (h5 ha.1 hb.1 e)

lemma blow_connected {W : Type*} (H : SimpleGraph W) (hH : H.Connected) (t : ℕ) (ht : 0 < t) :
    (blow H t).Connected := by
  have : Nonempty W := hH.nonempty
  have : Nonempty (Fin t) := ⟨⟨0, ht⟩⟩
  refine ⟨fun p q => ?_⟩
  have h1 : (blow H t).Reachable (p.1, p.2) (q.1, p.2) :=
    (hH.preconnected p.1 q.1).map
      (⟨fun w => (w, p.2), fun h => Or.inl h⟩ : H →g blow H t)
  refine h1.trans ?_
  by_cases e : p.2 = q.2
  · rw [e]
  · exact SimpleGraph.Adj.reachable (show (blow H t).Adj (q.1, p.2) q from Or.inr ⟨rfl, e⟩)

/-! The vertices `u_{i}`, `v_{i}`, `w_{i}` of Example 3 are coded by natural numbers as follows:
`u_i = 3 i` (`0 ≤ i ≤ m+1`), `v_i = 3 i + 4` (`1 ≤ i ≤ m`) and `w_i = 3 i + 8`
(`0 ≤ i ≤ m-1`). -/

/-- The edges of Example 3, each listed once. -/
def E₀ (a b : ℕ) : Prop :=
  a % 3 = 0 ∧ 3 ≤ a ∧ b + 3 = a ∨ a % 3 = 0 ∧ 6 ≤ a ∧ b = a + 1 ∨
  a % 3 = 1 ∧ 7 ≤ a ∧ b = a + 1 ∨ a % 3 = 2 ∧ 8 ≤ a ∧ b + 4 = a ∨
  a % 3 = 2 ∧ 8 ≤ a ∧ b + 8 = a

/-- Adjacency in Example 3. -/
def E (a b : ℕ) : Prop := E₀ a b ∨ E₀ b a

instance : DecidableRel E := fun a b => by unfold E E₀; infer_instance

/-! Neighbourhoods by the type of the vertex, which keeps the arithmetic case splits small. -/

lemma E_X {a : ℕ} (z : ℕ) (h : a % 3 = 0) :
    E a z ↔ z + 3 = a ∨ z = a + 3 ∨ (6 ≤ a ∧ z = a + 1) ∨ z = a + 8 := by
  constructor
  · unfold E E₀
    rintro ((e | e | e | e | e) | (e | e | e | e | e)) <;> omega
  · unfold E
    rintro (e | e | e | e)
    · exact Or.inl (show E₀ a z from (Or.inl (by omega)))
    · exact Or.inr (show E₀ z a from (Or.inl (by omega)))
    · exact Or.inl (show E₀ a z from (Or.inr (Or.inl (by omega))))
    · exact Or.inr (show E₀ z a from (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

lemma E_Y {a : ℕ} (z : ℕ) (h : a % 3 = 1) (h7 : 7 ≤ a) :
    E a z ↔ z + 1 = a ∨ z = a + 1 ∨ z = a + 4 := by
  constructor
  · unfold E E₀
    rintro ((e | e | e | e | e) | (e | e | e | e | e)) <;> omega
  · unfold E
    rintro (e | e | e)
    · exact Or.inr (show E₀ z a from (Or.inr (Or.inl (by omega))))
    · exact Or.inl (show E₀ a z from (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (show E₀ z a from (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))

lemma E_Z {a : ℕ} (z : ℕ) (h : a % 3 = 2) (h8 : 8 ≤ a) :
    E a z ↔ z + 1 = a ∨ z + 4 = a ∨ z + 8 = a := by
  constructor
  · unfold E E₀
    rintro ((e | e | e | e | e) | (e | e | e | e | e)) <;> omega
  · unfold E
    rintro (e | e | e)
    · exact Or.inr (show E₀ z a from (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inl (show E₀ a z from (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
    · exact Or.inl (show E₀ a z from (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))

lemma E_X' {a : ℕ} (z : ℕ) (h : a % 3 = 0) :
    E z a ↔ z + 3 = a ∨ z = a + 3 ∨ (6 ≤ a ∧ z = a + 1) ∨ z = a + 8 :=
  (show E z a ↔ E a z from ⟨Or.symm, Or.symm⟩).trans (E_X z h)

lemma E_Y' {a : ℕ} (z : ℕ) (h : a % 3 = 1) (h7 : 7 ≤ a) :
    E z a ↔ z + 1 = a ∨ z = a + 1 ∨ z = a + 4 :=
  (show E z a ↔ E a z from ⟨Or.symm, Or.symm⟩).trans (E_Y z h h7)

lemma E_Z' {a : ℕ} (z : ℕ) (h : a % 3 = 2) (h8 : 8 ≤ a) :
    E z a ↔ z + 1 = a ∨ z + 4 = a ∨ z + 8 = a :=
  (show E z a ↔ E a z from ⟨Or.symm, Or.symm⟩).trans (E_Z z h h8)

/-- Expand the edges in the listed hypotheses and the goal, then call `omega`. -/
syntax "nbr" (ppSpace colGt ident)* : tactic

macro_rules
  | `(tactic| nbr $hs*) => `(tactic|
      ((try simp (disch := omega) only [E_X, E_Y, E_Z, E_X', E_Y', E_Z', and_true, true_and,
        and_false, false_and, or_true, true_or, or_false, false_or] at $[$hs:ident]* ⊢);
       try omega))

/-- The vertex set of `G_m`. -/
def verts (m : ℕ) : Finset ℕ := (range (3 * m + 6)).filter fun a => a % 3 = 0 ∨ 6 ≤ a

lemma mem_verts {m a : ℕ} : a ∈ verts m ↔ a < 3 * m + 6 ∧ (a % 3 = 0 ∨ 6 ≤ a) := by
  simp [verts]

lemma E_symm {a b : ℕ} (h : E a b) : E b a := Or.symm h

lemma E_irrefl (a : ℕ) : ¬ E a a := by unfold E E₀; omega

/-- Maximal independent sets of `G_m`. -/
structure MaxInd (m : ℕ) (M : Finset ℕ) : Prop where
  sub : M ⊆ verts m
  ind : ∀ a ∈ M, ∀ b ∈ M, ¬ E a b
  dom : ∀ v ∈ verts m, v ∉ M → ∃ a ∈ M, E a v

/-- `G_m` is well covered with independence number `m + 1`, and every member of a maximal
independent set has a private neighbour. -/
def Good (m : ℕ) (M : Finset ℕ) : Prop :=
  M.card = m + 1 ∧ ∀ x ∈ M, ∃ y ∈ verts m, E x y ∧ ∀ z ∈ M, E y z → z = x

lemma good_zero {M : Finset ℕ} (h : MaxInd 0 M) : Good 0 M := by
  have h0 : verts 0 = {0, 3} := by decide
  have hE : E 0 3 := by decide
  have hsub := h.sub
  rw [h0] at hsub
  have hne : M.Nonempty := by
    by_cases h3 : 0 ∈ M
    · exact ⟨0, h3⟩
    obtain ⟨a, ha, -⟩ := h.dom 0 (by decide) h3
    exact ⟨a, ha⟩
  have h1 : M = {0} ∨ M = {3} := by
    have : ¬ (0 ∈ M ∧ 3 ∈ M) := fun hh => h.ind 0 hh.1 3 hh.2 hE
    obtain ⟨a, ha⟩ := hne
    have ha' := hsub ha
    rw [mem_insert, mem_singleton] at ha'
    rcases ha' with rfl | rfl
    · left
      refine eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩
      have hb' := hsub hb
      rw [mem_insert, mem_singleton] at hb'
      rcases hb' with rfl | rfl
      · rfl
      · exact absurd ⟨ha, hb⟩ this
    · right
      refine eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => ?_⟩
      have hb' := hsub hb
      rw [mem_insert, mem_singleton] at hb'
      rcases hb' with rfl | rfl
      · exact absurd ⟨hb, ha⟩ this
      · rfl
  rcases h1 with rfl | rfl
  · refine ⟨rfl, fun x hx => ?_⟩
    rw [mem_singleton] at hx
    subst hx
    exact ⟨3, by decide, hE, fun z hz _ => mem_singleton.1 hz⟩
  · refine ⟨rfl, fun x hx => ?_⟩
    rw [mem_singleton] at hx
    subst hx
    exact ⟨0, by decide, E_symm hE, fun z hz _ => mem_singleton.1 hz⟩

/-- The induction step: `G_{k+1}` is `G_k` with a path `3k+6, 3k+7, 3k+8` attached. -/
lemma good_succ (k : ℕ) (ih : ∀ j ≤ k, ∀ M, MaxInd j M → Good j M) (M : Finset ℕ)
    (h : MaxInd (k + 1) M) : Good (k + 1) M := by
  set M' := M.filter fun a => a < 3 * k + 6 with hM'
  have memM' : ∀ a, a ∈ M' ↔ a ∈ M ∧ a < 3 * k + 6 := fun a => mem_filter
  have vk : ∀ a, a ∈ verts k → a ∈ verts (k + 1) := by
    intro a ha
    rw [mem_verts] at ha ⊢
    omega
  have low : ∀ a ∈ M, a < 3 * k + 6 → a ∈ verts k := by
    intro a ha hlt
    have := h.sub ha
    rw [mem_verts] at this ⊢
    omega
  have top : ∀ a ∈ M, ¬ a < 3 * k + 6 → a = 3 * k + 6 ∨ a = 3 * k + 7 ∨ a = 3 * k + 8 := by
    intro a ha hlt
    have := h.sub ha
    rw [mem_verts] at this
    omega
  have hX : 3 * k + 6 ∈ verts (k + 1) := by rw [mem_verts]; omega
  have hY : 3 * k + 7 ∈ verts (k + 1) := by rw [mem_verts]; omega
  have hZ : 3 * k + 8 ∈ verts (k + 1) := by rw [mem_verts]; omega
  have indM' : ∀ a ∈ M', ∀ b ∈ M', ¬ E a b := fun a ha b hb =>
    h.ind a ((memM' a).1 ha).1 b ((memM' b).1 hb).1
  have subM' : M' ⊆ verts k := fun a ha => low a ((memM' a).1 ha).1 ((memM' a).1 ha).2
  -- when at most one of the new vertices is used, `M'` is maximal in `G_k`
  have one : ∀ t, t ∈ M → ¬ t < 3 * k + 6 → (∀ a ∈ M, ¬ a < 3 * k + 6 → a = t) →
      (∀ v ∈ verts k, v ∉ M → E t v → ∃ a ∈ M', E a v) →
      MaxInd k M' ∧ M = insert t M' ∧ M.card = k + 2 := by
    intro t ht htl huniq hdom
    have hmax : MaxInd k M' := by
      refine ⟨subM', indM', fun v hv hvM => ?_⟩
      have hvlt := (mem_verts.1 hv).1
      have hvM : v ∉ M := fun hh => hvM ((memM' v).2 ⟨hh, hvlt⟩)
      obtain ⟨a, ha, hav⟩ := h.dom v (vk v hv) hvM
      by_cases hal : a < 3 * k + 6
      · exact ⟨a, (memM' a).2 ⟨ha, hal⟩, hav⟩
      · rw [huniq a ha hal] at hav
        exact hdom v hv hvM hav
    have hM : M = insert t M' := by
      ext a
      rw [mem_insert, memM']
      constructor
      · intro ha
        by_cases hal : a < 3 * k + 6
        · exact Or.inr ⟨ha, hal⟩
        · exact Or.inl (huniq a ha hal)
      · rintro (rfl | ha)
        · exact ht
        · exact ha.1
    refine ⟨hmax, hM, ?_⟩
    have htM' : t ∉ M' := fun hh => htl ((memM' t).1 hh).2
    rw [hM, card_insert_of_notMem htM', (ih k le_rfl M' hmax).1]
  by_cases hYM : 3 * k + 7 ∈ M
  · have hXM : 3 * k + 6 ∉ M := fun hh => h.ind _ hh _ hYM (by nbr)
    have hZM : 3 * k + 8 ∉ M := fun hh => h.ind _ hYM _ hh (by nbr)
    obtain ⟨hmax, hM, hc⟩ := one _ hYM (by omega)
      (fun a ha hal => by
        rcases top a ha hal with rfl | rfl | rfl
        · exact absurd ha hXM
        · rfl
        · exact absurd ha hZM)
      (fun v hv _ hE => by
        rw [mem_verts] at hv
        nbr hE)
    refine ⟨hc, fun x hx => ?_⟩
    rw [hM, mem_insert] at hx
    rcases hx with rfl | hx
    · by_cases h3 : 3 * k + 3 ∈ M
      · refine ⟨3 * k + 8, hZ, by nbr, fun z hz hE => ?_⟩
        have zv := mem_verts.1 (h.sub hz)
        have h4 := h.ind z hz _ h3
        have h5 : z ≠ 3 * k + 8 := fun e => hZM (e ▸ hz)
        nbr hE h4
      · refine ⟨3 * k + 6, hX, by nbr, fun z hz hE => ?_⟩
        have zv := mem_verts.1 (h.sub hz)
        have h5 : z ≠ 3 * k + 3 := fun e => h3 (e ▸ hz)
        nbr hE
    · obtain ⟨y, hy, hxy, hpriv⟩ := (ih k le_rfl M' hmax).2 x hx
      refine ⟨y, vk y hy, hxy, fun z hz hE => ?_⟩
      have zv := mem_verts.1 (h.sub hz)
      rw [hM, mem_insert] at hz
      rcases hz with rfl | hz
      · rw [mem_verts] at hy
        nbr hE
      · exact hpriv z hz hE
  by_cases hXM : 3 * k + 6 ∈ M
  · by_cases hZM : 3 * k + 8 ∈ M
    · -- both ends of the new path
      have n3 : 3 * k + 3 ∉ M := fun hh => h.ind _ hXM _ hh (by nbr)
      have n0 : 3 * k ∉ M := fun hh => h.ind _ hZM _ hh (by nbr)
      have n4 : 3 * k + 4 ∈ M → 3 * k + 4 < 6 := fun hh => by
        by_contra hc
        exact h.ind _ hZM _ hh (by nbr)
      have split : M = insert (3 * k + 6) (insert (3 * k + 8) M') := by
        ext a
        rw [mem_insert, mem_insert, memM']
        constructor
        · intro ha
          by_cases hal : a < 3 * k + 6
          · exact Or.inr (Or.inr ⟨ha, hal⟩)
          rcases top a ha hal with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd ha hYM
          · exact Or.inr (Or.inl rfl)
        · rintro (rfl | rfl | ha)
          · exact hXM
          · exact hZM
          · exact ha.1
      have hcard : M.card = M'.card + 2 := by
        have h1 : 3 * k + 8 ∉ M' := fun hh => by have := ((memM' _).1 hh).2; omega
        have h2 : 3 * k + 6 ∉ insert (3 * k + 8) M' := by
          rw [mem_insert, not_or]
          exact ⟨by omega, fun hh => by have := ((memM' _).1 hh).2; omega⟩
        conv_lhs => rw [split]
        rw [card_insert_of_notMem h2, card_insert_of_notMem h1]
      rcases Nat.eq_zero_or_pos k with hk | hk
      · subst hk
        have empty : M' = ∅ := by
          refine eq_empty_of_forall_notMem fun a ha => ?_
          have h1 := mem_verts.1 (subM' ha)
          have h2 := ((memM' a).1 ha).1
          have : a = 0 ∨ a = 3 := by omega
          rcases this with rfl | rfl
          · exact n0 h2
          · exact n3 h2
        refine ⟨by rw [hcard, empty]; rfl, fun x hx => ?_⟩
        have mem : ∀ z ∈ M, z = 6 ∨ z = 8 := fun z hz => by
          rw [split, empty] at hz
          simpa using hz
        rcases mem x hx with rfl | rfl
        · refine ⟨3, by rw [mem_verts]; omega, by nbr, fun z hz hE => ?_⟩
          have zv := mem_verts.1 (h.sub hz)
          rcases mem z hz with rfl | rfl
          · rfl
          · nbr hE
        · refine ⟨0, by rw [mem_verts]; omega, by nbr, fun z hz hE => ?_⟩
          have zv := mem_verts.1 (h.sub hz)
          rcases mem z hz with rfl | rfl
          · nbr hE
          · rfl
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        -- `G_{m-2}` embeds in `G_m` by moving its last `u` vertex
        set f : ℕ → ℕ := fun a => if a = 3 * j + 3 then 3 * j + 8 else a with hf
        have fdom : ∀ a ∈ verts j, f a ∈ verts (j + 1) ∧ f a ≠ 3 * j + 3 ∧ f a ≠ 3 * j + 6 ∧
            f a ≠ 3 * j + 7 := by
          intro a ha
          rw [mem_verts] at ha
          rw [mem_verts]
          simp only [hf]
          split <;> omega
        have finj : ∀ a ∈ verts j, ∀ b ∈ verts j, f a = f b → a = b := by
          intro a ha b hb e
          rw [mem_verts] at ha hb
          simp only [hf] at e
          split at e <;> split at e <;> omega
        have fE : ∀ a ∈ verts j, ∀ b ∈ verts j, (E (f a) (f b) ↔ E a b) := by
          have special : ∀ b ∈ verts j, b ≠ 3 * j + 3 →
              (E (3 * j + 8) b ↔ E (3 * j + 3) b) := by
            intro b hb hne
            rw [mem_verts] at hb
            rw [E_Z b (by omega) (by omega), E_X b (by omega)]
            omega
          intro a ha b hb
          simp only [hf]
          split_ifs with h1 h2 h2
          · subst h1 h2
            exact iff_of_false (E_irrefl _) (E_irrefl _)
          · subst h1
            exact special b hb h2
          · subst h2
            exact (show E a (3 * j + 8) ↔ E (3 * j + 8) a from ⟨Or.symm, Or.symm⟩).trans
              ((special a ha h1).trans ⟨Or.symm, Or.symm⟩)
          · exact Iff.rfl
        have fsurj : ∀ a ∈ M', ∃ a₀ ∈ verts j, f a₀ = a := by
          intro a ha
          have h1 := mem_verts.1 (subM' ha)
          have h2 := ((memM' a).1 ha).1
          have c1 : a ≠ 3 * j + 3 := fun e => n0 (by rwa [show 3 * (j + 1) = 3 * j + 3 by ring, ← e])
          have c2 : a ≠ 3 * j + 6 := fun e => n3 (by
            rwa [show 3 * (j + 1) + 3 = 3 * j + 6 by ring, ← e])
          have c3 : a ≠ 3 * j + 7 := fun e => by
            have := n4 (by rwa [show 3 * (j + 1) + 4 = 3 * j + 7 by ring, ← e])
            omega
          by_cases c5 : a = 3 * j + 8
          · exact ⟨3 * j + 3, by rw [mem_verts]; omega, by simp only [hf, ite_true]; omega⟩
          · refine ⟨a, by rw [mem_verts]; omega, ?_⟩
            simp only [hf, ite_eq_right c1]
        set N := (verts j).filter fun a => f a ∈ M with hN
        have memN : ∀ a, a ∈ N ↔ a ∈ verts j ∧ f a ∈ M := fun a => mem_filter
        have fM' : ∀ a ∈ N, f a ∈ M' := by
          intro a ha
          rw [memN] at ha
          exact (memM' _).2 ⟨ha.2, (mem_verts.1 (fdom a ha.1).1).1⟩
        have hNmax : MaxInd j N := by
          refine ⟨filter_subset _ _, fun a ha b hb hE => ?_, fun v hv hvN => ?_⟩
          · rw [memN] at ha hb
            exact h.ind _ ha.2 _ hb.2 ((fE a ha.1 b hb.1).2 hE)
          · have hvM : f v ∉ M := fun hh => hvN ((memN v).2 ⟨hv, hh⟩)
            have hfv := fdom v hv
            obtain ⟨a, ha, haf⟩ := h.dom (f v) (vk _ hfv.1) hvM
            have hal : a < 3 * (j + 1) + 6 := by
              by_contra hal
              have hfvlt := (mem_verts.1 hfv.1).1
              rcases top a ha hal with rfl | rfl | rfl
              · nbr haf
              · exact hYM ha
              · have := (mem_verts.1 hfv.1).2
                nbr haf
            obtain ⟨a₀, ha₀, e⟩ := fsurj a ((memM' a).2 ⟨ha, hal⟩)
            refine ⟨a₀, (memN _).2 ⟨ha₀, e ▸ ha⟩, (fE a₀ ha₀ v hv).1 (e ▸ haf)⟩
        have himg : M' = N.image f := by
          ext a
          rw [mem_image]
          constructor
          · intro ha
            obtain ⟨a₀, ha₀, e⟩ := fsurj a ha
            exact ⟨a₀, (memN _).2 ⟨ha₀, e ▸ ((memM' a).1 ha).1⟩, e⟩
          · rintro ⟨a₀, ha₀, rfl⟩
            exact fM' a₀ ha₀
        have hNgood := ih j (by omega) N hNmax
        have hM'c : M'.card = j + 1 := by
          rw [himg, card_image_of_injOn fun a ha b hb e =>
            finj a ((memN a).1 ha).1 b ((memN b).1 hb).1 e, hNgood.1]
        refine ⟨by rw [hcard, hM'c], fun x hx => ?_⟩
        rw [split, mem_insert, mem_insert] at hx
        rcases hx with rfl | rfl | hx
        · refine ⟨3 * j + 6, by rw [mem_verts]; omega, by nbr, fun z hz hE => ?_⟩
          have zv := mem_verts.1 (h.sub hz)
          have z1 : z ≠ 3 * j + 3 := fun e => n0 (by
            rwa [show 3 * (j + 1) = 3 * j + 3 by ring, ← e])
          have z2 : z ≠ 3 * j + 7 := fun e => by
            have := n4 (by rwa [show 3 * (j + 1) + 4 = 3 * j + 7 by ring, ← e])
            omega
          have z3 := mem_verts.1 (h.sub hz)
          nbr hE
        · by_cases h5 : 3 * j + 8 ∈ M
          · refine ⟨3 * j + 3, by rw [mem_verts]; omega, by nbr,
              fun z hz hE => ?_⟩
            have zv := mem_verts.1 (h.sub hz)
            have z1 : z ≠ 3 * j + 6 := fun e => n3 (by
              rwa [show 3 * (j + 1) + 3 = 3 * j + 6 by ring, ← e])
            have z2 := h.ind z hz _ h5
            have z3 := mem_verts.1 (h.sub hz)
            nbr hE z2
          · refine ⟨3 * j + 7, by rw [mem_verts]; omega, by nbr,
              fun z hz hE => ?_⟩
            have zv := mem_verts.1 (h.sub hz)
            have z1 : z ≠ 3 * j + 6 := fun e => n3 (by
              rwa [show 3 * (j + 1) + 3 = 3 * j + 6 by ring, ← e])
            have z2 : z ≠ 3 * j + 8 := fun e => h5 (e ▸ hz)
            have z3 := mem_verts.1 (h.sub hz)
            nbr hE
        · rw [himg] at hx
          obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hx
          obtain ⟨y, hy, hxy, hpriv⟩ := hNgood.2 x₀ hx₀
          have hx₀v := ((memN _).1 hx₀).1
          refine ⟨f y, vk _ (fdom y hy).1, (fE x₀ hx₀v y hy).2 hxy, fun z hz hE => ?_⟩
          have zv := mem_verts.1 (h.sub hz)
          have hfy := fdom y hy
          have hfylt := (mem_verts.1 hfy.1).1
          have hzl : z < 3 * (j + 1) + 6 := by
            by_contra hzl
            rcases top z hz hzl with rfl | rfl | rfl
            · nbr hE
            · exact hYM hz
            · have := (mem_verts.1 hfy.1).2
              nbr hE
          obtain ⟨z₀, hz₀, e⟩ := fsurj z ((memM' z).2 ⟨hz, hzl⟩)
          have := hpriv z₀ ((memN _).2 ⟨hz₀, e ▸ hz⟩) ((fE y hy z₀ hz₀).1 (e ▸ hE))
          rw [← e, this]
    · obtain ⟨hmax, hM, hc⟩ := one _ hXM (by omega)
        (fun a ha hal => by
          rcases top a ha hal with rfl | rfl | rfl
          · rfl
          · exact absurd ha hYM
          · exact absurd ha hZM)
        (fun v hv _ hE => by
          have hv3 : v = 3 * k + 3 := by
            rw [mem_verts] at hv
            nbr hE
          subst hv3
          obtain ⟨a, ha, haZ⟩ := h.dom _ hZ hZM
          have h1 : a ≠ 3 * k + 7 := fun e => hYM (e ▸ ha)
          have h2 : a ≠ 3 * k + 8 := fun e => hZM (e ▸ ha)
          have h3 := mem_verts.1 (h.sub ha)
          refine ⟨a, (memM' a).2 ⟨ha, ?_⟩, ?_⟩
          · nbr haZ
          · nbr haZ)
      refine ⟨hc, fun x hx => ?_⟩
      rw [hM, mem_insert] at hx
      rcases hx with rfl | hx
      · refine ⟨3 * k + 7, hY, by nbr, fun z hz hE => ?_⟩
        have zv := mem_verts.1 (h.sub hz)
        have h5 : z ≠ 3 * k + 8 := fun e => hZM (e ▸ hz)
        nbr hE
      · obtain ⟨y, hy, hxy, hpriv⟩ := (ih k le_rfl M' hmax).2 x hx
        have hylt := (mem_verts.1 hy).1
        by_cases hy3 : y = 3 * k + 3
        · have hxlt := (mem_verts.1 (subM' hx)).1
          refine ⟨3 * k + 8, hZ, ?_, fun z hz hE => ?_⟩
          · rw [hy3] at hxy
            nbr hxy
          have zv := mem_verts.1 (h.sub hz)
          have h5 : z ≠ 3 * k + 8 := fun e => E_irrefl _ (e ▸ hE)
          have h6 : z ≠ 3 * k + 7 := fun e => hYM (e ▸ hz)
          have hzlt : z < 3 * k + 6 := by
            have := mem_verts.1 (h.sub hz)
            nbr hE
          refine hpriv z ((memM' z).2 ⟨hz, hzlt⟩) ?_
          rw [hy3]
          nbr hE
        · refine ⟨y, vk y hy, hxy, fun z hz hE => ?_⟩
          have zv := mem_verts.1 (h.sub hz)
          rw [hM, mem_insert] at hz
          rcases hz with rfl | hz
          · exact absurd hE (by nbr)
          · exact hpriv z hz hE
  · have hZM : 3 * k + 8 ∈ M := by
      obtain ⟨a, ha, haY⟩ := h.dom _ hY hYM
      have h3 := mem_verts.1 (h.sub ha)
      have h1 : a ≠ 3 * k + 6 := fun e => hXM (e ▸ ha)
      have : a = 3 * k + 8 := by nbr haY
      exact this ▸ ha
    have h3M : 3 * k + 3 ∈ M := by
      obtain ⟨a, ha, haX⟩ := h.dom _ hX hXM
      have h3 := mem_verts.1 (h.sub ha)
      have h1 : a ≠ 3 * k + 7 := fun e => hYM (e ▸ ha)
      have : a = 3 * k + 3 := by nbr haX
      exact this ▸ ha
    have h3M' : 3 * k + 3 ∈ M' := (memM' _).2 ⟨h3M, by omega⟩
    obtain ⟨hmax, hM, hc⟩ := one _ hZM (by omega)
      (fun a ha hal => by
        rcases top a ha hal with rfl | rfl | rfl
        · exact absurd ha hXM
        · exact absurd ha hYM
        · rfl)
      (fun v hv _ hE => by
        refine ⟨_, h3M', ?_⟩
        rw [mem_verts] at hv
        nbr hE)
    refine ⟨hc, fun x hx => ?_⟩
    rw [hM, mem_insert] at hx
    rcases hx with rfl | hx
    · refine ⟨3 * k + 7, hY, by nbr, fun z hz hE => ?_⟩
      have zv := mem_verts.1 (h.sub hz)
      have h5 : z ≠ 3 * k + 6 := fun e => hXM (e ▸ hz)
      nbr hE
    · obtain ⟨y, hy, hxy, hpriv⟩ := (ih k le_rfl M' hmax).2 x hx
      have yv := mem_verts.1 hy
      by_cases hyZ : E y (3 * k + 8)
      · have hx3 : 3 * k + 3 = x := hpriv _ h3M' (by
          nbr hyZ)
        refine ⟨3 * k + 6, hX, by rw [← hx3]; nbr, fun z hz hE => ?_⟩
        have zv := mem_verts.1 (h.sub hz)
        have h5 : z ≠ 3 * k + 7 := fun e => hYM (e ▸ hz)
        have := mem_verts.1 (h.sub hz)
        rw [← hx3]
        nbr hE
      · refine ⟨y, vk y hy, hxy, fun z hz hE => ?_⟩
        have zv := mem_verts.1 (h.sub hz)
        rw [hM, mem_insert] at hz
        rcases hz with rfl | hz
        · exact absurd hE hyZ
        · exact hpriv z hz hE

lemma good (m : ℕ) : ∀ M, MaxInd m M → Good m M := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact fun M h => good_zero h
    | k + 1 => exact fun M h => good_succ k (fun j hj => ih j (by omega)) M h

/-- The graph `G_m` of Example 3. -/
def example3 (m : ℕ) : SimpleGraph (verts m) where
  Adj a b := E a b
  symm := ⟨fun _ _ h => E_symm h⟩
  loopless := ⟨fun a h => E_irrefl a h⟩

instance (m : ℕ) : DecidableRel (example3 m).Adj := fun a b =>
  inferInstanceAs (Decidable (E a b))

lemma card_verts (m : ℕ) : (verts m).card = 3 * m + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have : verts (m + 1)
        = insert (3 * m + 6) (insert (3 * m + 7) (insert (3 * m + 8) (verts m))) := by
      ext a
      simp only [mem_insert, mem_verts]
      omega
    rw [this, card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, ih]
    · ring
    all_goals simp only [mem_insert, mem_verts]; omega

lemma example3_connected (m : ℕ) : (example3 m).Connected := by
  have h0 : 0 ∈ verts m := by rw [mem_verts]; omega
  have key : ∀ a (ha : a ∈ verts m), (example3 m).Reachable ⟨a, ha⟩ ⟨0, h0⟩ := by
    intro a
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro ha
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h
        exact SimpleGraph.Reachable.refl _
      have ha' := mem_verts.1 ha
      obtain ⟨b, hb, hlt, hE⟩ : ∃ b ∈ verts m, b < a ∧ E a b := by
        by_cases h3 : a % 3 = 0
        · refine ⟨a - 3, by rw [mem_verts]; omega, by omega, Or.inl (Or.inl ?_)⟩
          omega
        by_cases h4 : a % 3 = 1
        · refine ⟨a - 1, by rw [mem_verts]; omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
          omega
        · refine ⟨a - 1, by rw [mem_verts]; omega, by omega,
            Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
          omega
      exact (SimpleGraph.Adj.reachable
        (show (example3 m).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hE)).trans (ih b hlt hb)
  have : Nonempty (verts m) := ⟨⟨0, h0⟩⟩
  exact ⟨fun p q => (key _ p.2).trans (key _ q.2).symm⟩

lemma triangle_free {a b c : ℕ} (hab : E a b) (hbc : E b c) (hac : E a c) : False := by
  have small : ∀ a c, a < c → E c a →
      a + 1 = c ∧ c % 3 ≠ 0 ∨ a + 3 = c ∧ c % 3 = 0 ∨ a + 4 = c ∧ c % 3 = 2 ∨
        a + 8 = c ∧ c % 3 = 2 := by
    intro a c h h1
    unfold E E₀ at h1
    omega
  have key : ∀ a b c, a < c → b < c → E c a → E c b → ¬ E a b := by
    intro a b c ha hb h1 h2 h3
    have h1' := small a c ha h1
    have h2' := small b c hb h2
    clear h1 h2
    unfold E E₀ at h3
    omega
  have nab : a ≠ b := fun e => E_irrefl _ (e ▸ hab)
  have nbc : b ≠ c := fun e => E_irrefl _ (e ▸ hbc)
  have nac : a ≠ c := fun e => E_irrefl _ (e ▸ hac)
  rcases lt_or_gt_of_ne nac with h | h
  · rcases lt_or_gt_of_ne nbc with h' | h'
    · exact key a b c h h' (E_symm hac) (E_symm hbc) hab
    · exact key a c b (by omega) h' (E_symm hab) hbc hac
  · rcases lt_or_gt_of_ne nab with h' | h'
    · exact key a c b h' (by omega) (E_symm hab) hbc hac
    · exact key b c a h' h hab hac hbc

/-- `G_m` is `m`-`K_2`-residual (Example 3 of Erdős, Harary and Klawe, stated there without
proof). -/
lemma example3_res (m : ℕ) : Res (example3 m) m 2 := by
  -- every independent set extends to a maximal one
  have ext : ∀ I : Finset (verts m), Indep (example3 m) I →
      ∃ M : Finset (verts m), I ⊆ M ∧ Indep (example3 m) M ∧ M.card = m + 1 ∧
        ∀ x ∈ M, ∃ y : verts m, E x y ∧ ∀ z ∈ M, E y z → z = x := by
    intro I hI
    classical
    obtain ⟨M, hM, hmax⟩ := exists_max_image
      (univ.filter fun M : Finset (verts m) => I ⊆ M ∧ Indep (example3 m) M) card
      ⟨I, by simp [hI]⟩
    rw [mem_filter] at hM
    obtain ⟨-, hIM, hMi⟩ := hM
    set N := M.map (Function.Embedding.subtype fun a => a ∈ verts m) with hN
    have memN : ∀ a, a ∈ N ↔ ∃ h : a ∈ verts m, ⟨a, h⟩ ∈ M := by
      intro a
      simp [hN]
    have hMax : MaxInd m N := by
      refine ⟨fun a ha => ((memN a).1 ha).1, fun a ha b hb => ?_, fun v hv hvN => ?_⟩
      · obtain ⟨h1, h2⟩ := (memN a).1 ha
        obtain ⟨h3, h4⟩ := (memN b).1 hb
        exact hMi _ h2 _ h4
      · by_contra hno
        have hvM : (⟨v, hv⟩ : verts m) ∉ M := fun h => hvN ((memN v).2 ⟨hv, h⟩)
        have hins : Indep (example3 m) (insert ⟨v, hv⟩ M) := by
          refine indep_insert hMi (mem_rem.2 fun a ha => ⟨fun e => hvM (e ▸ ha), fun h => ?_⟩)
          exact hno ⟨a, (memN _).2 ⟨a.2, ha⟩, h⟩
        have := hmax (insert ⟨v, hv⟩ M)
          (mem_filter.2 ⟨mem_univ _, hIM.trans (subset_insert _ _), hins⟩)
        rw [card_insert_of_notMem hvM] at this
        omega
    obtain ⟨hc, hpriv⟩ := good m N hMax
    refine ⟨M, hIM, hMi, by simpa [hN] using hc, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy, hu⟩ := hpriv x ((memN _).2 ⟨x.2, hx⟩)
    exact ⟨⟨y, hy⟩, hxy, fun z hz hE => Subtype.ext (hu z ((memN _).2 ⟨z.2, hz⟩) hE)⟩
  constructor
  · intro I hI hc
    obtain ⟨M, hIM, hMi, hMc, -⟩ := ext I hI
    obtain ⟨x, hxM, hxI⟩ := exists_mem_notMem_of_card_lt_card (show I.card < M.card by omega)
    exact ⟨x, mem_rem.2 fun v hv => ⟨fun e => hxI (e ▸ hv), hMi v (hIM hv) x hxM⟩⟩
  · intro I hI hc
    have hclique : (example3 m).IsClique (rem (example3 m) I : Set (verts m)) := by
      intro a ha b hb hab
      by_contra hadj
      have hI' := indep_insert hI ha
      have hb' : b ∈ rem (example3 m) (insert a I) := by
        rw [rem_insert, mem_filter]
        exact ⟨hb, hab.symm, hadj⟩
      obtain ⟨M, hIM, -, hMc, -⟩ := ext _ (indep_insert hI' hb')
      have := card_le_card hIM
      rw [card_insert_of_notMem (notMem_of_mem_rem hb'),
        card_insert_of_notMem (notMem_of_mem_rem ha)] at this
      omega
    refine ⟨?_, hclique⟩
    obtain ⟨M, hIM, hMi, hMc, hpriv⟩ := ext I hI
    obtain ⟨x, hxM, hxI⟩ := exists_mem_notMem_of_card_lt_card (show I.card < M.card by omega)
    have hM : M = insert x I := by
      symm
      refine eq_of_subset_of_card_le (insert_subset hxM hIM) ?_
      rw [card_insert_of_notMem hxI]
      omega
    have hx : x ∈ rem (example3 m) I :=
      mem_rem.2 fun v hv => ⟨fun e => hxI (e ▸ hv), hMi v (hIM hv) x hxM⟩
    obtain ⟨y, hxy, hu⟩ := hpriv x hxM
    have hy : y ∈ rem (example3 m) I := by
      refine mem_rem.2 fun v hv => ⟨fun e => ?_, fun h => ?_⟩
      · exact hMi x hxM v (hIM hv) (e ▸ hxy)
      · exact hxI (hu v (hIM hv) (E_symm h) ▸ hv)
    have hxyne : x ≠ y := fun e => E_irrefl _ (e ▸ hxy)
    have : rem (example3 m) I = {x, y} := by
      refine Finset.Subset.antisymm (fun z hz => ?_) (by simp [insert_subset_iff, hx, hy])
      rw [mem_insert, mem_singleton]
      by_contra hcon
      rw [not_or] at hcon
      exact triangle_free hxy (hclique hy hz (Ne.symm hcon.2)) (hclique hx hz (Ne.symm hcon.1))
    rw [this, card_pair hxyne]

/-- **A tie at `n = 2(m+1)`**: a connected `m`-`K_{2(m+1)}`-residual graph with as many vertices
as the product, not isomorphic to it. -/
theorem tie (m : ℕ) (hm : 0 < m) : ∃ (V : Type) (G : SimpleGraph V), Finite V ∧
    IsConnectedResidual m (2 * (m + 1)) G ∧ Nat.card V = (m + 1) * (2 * (m + 1) + m) ∧
    ¬ Nonempty (SimpleGraph.Iso G (productGraph m (2 * (m + 1)))) := by
  classical
  refine ⟨_, blow (example3 m) (m + 1), inferInstance,
    ⟨blow_connected _ (example3_connected m) _ (by omega),
      residualOn_of_res (blow_res _ (example3_res m) _ (by omega))⟩, ?_, ?_⟩
  · rw [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_coe, card_verts, Nat.card_fin]
    ring
  · have h0 : 0 ∈ verts m := by rw [mem_verts]; omega
    refine not_iso_of_twins hm (by omega) _ (a := (⟨0, h0⟩, ⟨0, by omega⟩))
      (b := (⟨0, h0⟩, ⟨1, by omega⟩)) (Or.inr ⟨rfl, by simp [Fin.ext_iff]⟩) fun w h1 h2 => ?_
    have key : ∀ i : Fin (m + 1), w ≠ (⟨0, h0⟩, i) →
        ((blow (example3 m) (m + 1)).Adj (⟨0, h0⟩, i) w ↔
          (example3 m).Adj ⟨0, h0⟩ w.1 ∨ ⟨0, h0⟩ = w.1) := by
      intro i hi
      change (_ ∨ _) ↔ _
      constructor
      · rintro (h | h)
        exacts [Or.inl h, Or.inr h.1]
      · rintro (h | h)
        exacts [Or.inl h, Or.inr ⟨h, fun e => hi (Prod.ext h.symm e.symm)⟩]
    rw [key _ h1, key _ h2]

/-! ### The quadratic obstruction -/

section Quadratic

variable (m n : ℕ)

/-- Four cliques `A₀, A₁, B₀, B₁` of order `n` and `m - 1` cliques `C_i` of order `n + 1`. -/
abbrev QV := (Fin 4 × Fin n) ⊕ (Fin (m - 1) × Fin (n + 1))

/-- The clique containing a vertex. -/
def cl : QV m n → Fin 4 ⊕ Fin (m - 1) := Sum.map Prod.fst Prod.fst

/-- `false` on `A₀ ∪ A₁ ∪ {a_i}`, `true` on `B₀ ∪ B₁ ∪ {b_i}`, `none` elsewhere. -/
def side : QV m n → Option Bool
  | Sum.inl p => some (decide (2 ≤ p.1.val))
  | Sum.inr p => if p.2.val = 0 then some false else if p.2.val = 1 then some true else none

/-- The `t = 1` case of the family (2.2) of Xu, Duan and Yang. -/
def quad : SimpleGraph (QV m n) where
  Adj u v := u ≠ v ∧ (cl m n u = cl m n v ∨
    ∃ s, side m n u = some s ∧ side m n v = some (!s))
  symm := ⟨fun u v h => ⟨h.1.symm, h.2.imp Eq.symm fun ⟨s, h1, h2⟩ =>
    ⟨!s, h2, by rw [Bool.not_not]; exact h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

lemma quad_res (hm : 2 ≤ m) (hn : 2 ≤ n) [DecidableRel (quad m n).Adj] :
    Res (quad m n) m n := by
  have memrem : ∀ (I : Finset (QV m n)) w, w ∈ rem (quad m n) I ↔
      ∀ v ∈ I, cl m n v ≠ cl m n w ∧ ∀ s, side m n v = some s → side m n w ≠ some (!s) := by
    intro I w
    rw [mem_rem]
    refine forall₂_congr fun v _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h2 ⟨h1.symm, Or.inl e⟩,
        fun s hs hw => h2 ⟨h1.symm, Or.inr ⟨s, hs, hw⟩⟩⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun e => h1 (e ▸ rfl), fun h => ?_⟩
      rcases h.2 with e | ⟨s, hs, hw⟩
      · exact h1 e
      · exact h2 s hs hw
  -- the cliques compatible with side `σ`
  let S : Bool → Finset (Fin 4 ⊕ Fin (m - 1)) := fun σ =>
    (univ.filter fun k : Fin 4 => decide (2 ≤ k.val) = σ).disjSum univ
  have hS : ∀ σ, (S σ).card = m + 1 := by
    intro σ
    have : (univ.filter fun k : Fin 4 => decide (2 ≤ k.val) = σ).card = 2 := by
      cases σ <;> decide
    rw [card_disjSum, this, card_univ, Fintype.card_fin]
    omega
  have inj : ∀ I, Indep (quad m n) I → (I.image (cl m n)).card = I.card := fun I hI =>
    card_image_of_injOn fun a ha b hb e => by_contra fun h => hI a ha b hb ⟨h, Or.inl e⟩
  have one_side : ∀ I, Indep (quad m n) I → ∀ a ∈ I, ∀ b ∈ I, ∀ s t,
      side m n a = some s → side m n b = some t → s = t := by
    intro I hI a ha b hb s t hs ht
    by_contra hst
    have htn : t = !s := by cases s <;> cases t <;> simp_all
    refine hI a ha b hb ⟨fun e => hst ?_, Or.inr ⟨s, hs, htn ▸ ht⟩⟩
    rw [e, ht] at hs
    exact (Option.some.inj hs).symm
  have sideB : ∀ (σ : Bool) (i : Fin (m - 1)) (x : Fin (n + 1)),
      side m n (Sum.inr (i, x)) ≠ some (!σ) ↔ x ≠ if σ then 0 else 1 := by
    intro σ i x
    have h0 : ((0 : Fin (n + 1)) : ℕ) = 0 := rfl
    have h1 : ((1 : Fin (n + 1)) : ℕ) = 1 := by
      rw [Fin.val_one']
      exact Nat.mod_eq_of_lt (by omega)
    change (if x.val = 0 then some false else if x.val = 1 then some true else none)
      ≠ some (!σ) ↔ _
    rw [ne_eq x, Fin.ext_iff]
    cases σ
    · change _ ↔ ¬x.val = ((1 : Fin (n + 1)) : ℕ)
      rw [h1]
      split_ifs <;> simp <;> omega
    · change _ ↔ ¬x.val = ((0 : Fin (n + 1)) : ℕ)
      rw [h0]
      split_ifs <;> simp <;> omega
  constructor
  · intro I hI hc
    obtain ⟨σ, hσ⟩ : ∃ σ : Bool, ∀ v ∈ I, ∀ s, side m n v = some s → s = σ := by
      by_cases h : ∃ v ∈ I, ∃ s, side m n v = some s
      · obtain ⟨v, hv, s, hs⟩ := h
        exact ⟨s, fun w hw t ht => one_side I hI w hw v hv t s ht hs⟩
      · exact ⟨false, fun w hw t ht => absurd ⟨w, hw, t, ht⟩ h⟩
    obtain ⟨k, hkS, hkI⟩ := exists_mem_notMem_of_card_lt_card
      (show (I.image (cl m n)).card < (S σ).card by rw [inj I hI, hS]; omega)
    obtain ⟨w, hwk, hws⟩ : ∃ w, cl m n w = k ∧ side m n w ≠ some (!σ) := by
      rcases k with k | i
      · simp only [S, inl_mem_disjSum, mem_filter, mem_univ, true_and] at hkS
        refine ⟨Sum.inl (k, ⟨0, by omega⟩), rfl, ?_⟩
        simp only [side, hkS]
        cases σ <;> simp
      · refine ⟨Sum.inr (i, ⟨2, by omega⟩), rfl, ?_⟩
        simp [side]
    refine ⟨w, (memrem I w).2 fun v hv => ⟨fun e => hkI ?_, fun s hs => ?_⟩⟩
    · exact mem_image.2 ⟨v, hv, e.trans hwk⟩
    · rw [hσ v hv s hs]
      exact hws
  · intro I hI hc
    obtain ⟨v₀, hv₀, σ, hσ₀, k₀, hk₀⟩ : ∃ v ∈ I, ∃ σ, side m n v = some σ ∧
        ∃ k, cl m n v = Sum.inl k := by
      by_contra hno
      have hsub : I.image (cl m n) ⊆ univ.image Sum.inr := by
        intro c hc'
        obtain ⟨v, hv, rfl⟩ := mem_image.1 hc'
        rcases v with p | p
        · exact absurd ⟨_, hv, _, rfl, p.1, rfl⟩ hno
        · exact mem_image.2 ⟨p.1, mem_univ _, rfl⟩
      have := (card_le_card hsub).trans card_image_le
      rw [inj I hI, card_univ, Fintype.card_fin] at this
      omega
    have hσ : ∀ v ∈ I, ∀ s, side m n v = some s → s = σ := fun w hw t ht =>
      one_side I hI w hw v₀ hv₀ t σ ht hσ₀
    have hsub : I.image (cl m n) ⊆ S σ := by
      intro c hc'
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hc'
      rcases v with p | p
      · have := hσ _ hv _ rfl
        simp [S, cl, this]
      · simp [S, cl]
    have h1 : (S σ \ I.image (cl m n)).card = 1 := by
      rw [card_sdiff_of_subset hsub, inj I hI, hS]
      omega
    obtain ⟨k, hk⟩ := card_eq_one.1 h1
    have hrem : ∀ w, w ∈ rem (quad m n) I ↔ cl m n w = k ∧ side m n w ≠ some (!σ) := by
      intro w
      rw [memrem]
      constructor
      · intro h
        have h2 : side m n w ≠ some (!σ) := (h v₀ hv₀).2 σ hσ₀
        refine ⟨?_, h2⟩
        have : cl m n w ∈ S σ \ I.image (cl m n) := by
          rw [mem_sdiff]
          refine ⟨?_, fun hh => ?_⟩
          · rcases w with p | p
            · simp only [S, cl, Sum.map_inl, inl_mem_disjSum, mem_filter, mem_univ, true_and]
              simp only [side, ne_eq, Option.some.injEq] at h2
              revert h2
              cases σ <;> simp
              omega
            · simp [S, cl]
          · obtain ⟨v, hv, e⟩ := mem_image.1 hh
            exact (h v hv).1 e
        rwa [hk, mem_singleton] at this
      · rintro ⟨h2, h3⟩ v hv
        refine ⟨fun e => ?_, fun s hs => by rw [hσ v hv s hs]; exact h3⟩
        have : k ∈ S σ \ I.image (cl m n) := by rw [hk]; exact mem_singleton_self _
        exact (mem_sdiff.1 this).2 (mem_image.2 ⟨v, hv, e.trans h2⟩)
    have hkS : k ∈ S σ := by
      have : k ∈ S σ \ I.image (cl m n) := by rw [hk]; exact mem_singleton_self _
      exact (mem_sdiff.1 this).1
    refine ⟨?_, fun a ha b hb hab => ⟨hab, Or.inl (((hrem a).1 ha).1.trans ((hrem b).1 hb).1.symm)⟩⟩
    rcases k with k | i
    · have hkσ : decide (2 ≤ k.val) = σ := by simpa [S] using hkS
      have : rem (quad m n) I = univ.image fun x : Fin n => Sum.inl (k, x) := by
        ext w
        rw [hrem, mem_image]
        rcases w with ⟨j, x⟩ | ⟨j, x⟩
        · simp only [cl, Sum.map_inl, Sum.inl.injEq, mem_univ, true_and, Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, -⟩
            exact ⟨x, rfl, rfl⟩
          · rintro ⟨y, rfl, -⟩
            refine ⟨rfl, ?_⟩
            simp only [side, hkσ]
            cases σ <;> simp
        · simp [cl]
      rw [this, card_image_of_injective _ fun x y e => by simpa using e, card_univ,
        Fintype.card_fin]
    · have : rem (quad m n) I = (univ.erase (if σ then 0 else 1)).image
          fun x : Fin (n + 1) => Sum.inr (i, x) := by
        ext w
        rw [hrem, mem_image]
        rcases w with ⟨j, x⟩ | ⟨j, x⟩
        · simp [cl]
        · rw [sideB]
          simp only [cl, Sum.map_inr, Sum.inr.injEq, mem_erase, mem_univ, and_true,
            Prod.mk.injEq]
          constructor
          · rintro ⟨rfl, h⟩
            exact ⟨x, h, rfl, rfl⟩
          · rintro ⟨y, h, rfl, rfl⟩
            exact ⟨rfl, h⟩
      rw [this, card_image_of_injective _ fun x y e => by simpa using e,
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]

lemma quad_connected (hn : 0 < n) : (quad m n).Connected := by
  set r : QV m n := Sum.inl (0, ⟨0, hn⟩) with hr
  set b : QV m n := Sum.inl (2, ⟨0, hn⟩) with hb
  have opp : ∀ u v : QV m n, u ≠ v → side m n u = some false → side m n v = some true →
      (quad m n).Adj u v := fun u v h h1 h2 => ⟨h, Or.inr ⟨false, h1, h2⟩⟩
  have hbr : (quad m n).Reachable b r :=
    (opp r b (by simp [hr, hb]) rfl rfl).symm.reachable
  have key : ∀ v, (quad m n).Reachable v r := by
    rintro (⟨k, x⟩ | ⟨i, x⟩)
    · by_cases hk : 2 ≤ k.val
      · refine (SimpleGraph.Adj.reachable (opp r (Sum.inl (k, x)) (fun e => ?_) rfl
          (by simp [side, hk])).symm)
        simp only [hr, Sum.inl.injEq, Prod.mk.injEq] at e
        rw [← e.1] at hk
        simp at hk
      · refine (SimpleGraph.Adj.reachable (opp (Sum.inl (k, x)) b (fun e => ?_)
          (by simp [side, hk]) rfl)).trans hbr
        simp only [hb, Sum.inl.injEq, Prod.mk.injEq] at e
        rw [e.1] at hk
        exact hk (by decide)
    · have h0 : (quad m n).Reachable (Sum.inr (i, 0)) r :=
        (SimpleGraph.Adj.reachable (opp (Sum.inr (i, 0)) b (by simp [hb]) (by simp [side])
          rfl)).trans hbr
      by_cases hx : x = 0
      · exact hx ▸ h0
      · exact (SimpleGraph.Adj.reachable (show (quad m n).Adj (Sum.inr (i, x)) (Sum.inr (i, 0))
          from ⟨by simp [hx], Or.inl rfl⟩)).trans h0
  have : Nonempty (QV m n) := ⟨r⟩
  exact ⟨fun p q => (key p).trans (key q).symm⟩

/-- **The quadratic obstruction**: whenever `2 ≤ m`, `2 ≤ n` there is a connected
`m`-`K_n`-residual graph of order `4n + (m-1)(n+1)` that is not the product. -/
theorem quadratic (hm : 2 ≤ m) (hn : 2 ≤ n) : IsConnectedResidual m n (quad m n) ∧
    Nat.card (QV m n) = 4 * n + (m - 1) * (n + 1) ∧
    ¬ Nonempty (SimpleGraph.Iso (quad m n) (productGraph m n)) := by
  classical
  refine ⟨⟨quad_connected m n (by omega), residualOn_of_res (quad_res m n hm hn)⟩, by simp, ?_⟩
  refine not_iso_of_twins (by omega) (by omega) _ (a := Sum.inl (0, ⟨0, by omega⟩))
    (b := Sum.inl (0, ⟨1, by omega⟩)) ⟨by simp, Or.inl rfl⟩ fun w h1 h2 => ?_
  exact ⟨fun h => ⟨h2.symm, h.2⟩, fun h => ⟨h1.symm, h.2⟩⟩

end Quadratic

/-! ### The cutoff -/

/-- The product is the unique connected `m`-`K_n`-residual graph of minimum order: every such
graph with at most `(m+1)(n+m)` vertices is isomorphic to it. -/
def UniqueMinimizer (m n : ℕ) : Prop :=
  ∀ (V : Type) (G : SimpleGraph V), Finite V → IsConnectedResidual m n G →
    Nat.card V ≤ (m + 1) * (n + m) → Nonempty (SimpleGraph.Iso G (productGraph m n))

/-- The set of valid cutoffs. -/
def cutoffs (m : ℕ) : Set ℕ := {N | ∀ n ≥ N, UniqueMinimizer m n}

lemma upper_cutoff (m : ℕ) (hm : 0 < m) : 2 * m * (m + 1) + 1 ∈ cutoffs m := by
  intro n hn V G hV h hcard
  exact classification m n hm (by omega) G h hcard

lemma lower_cutoff (m : ℕ) (hm : 0 < m) (N : ℕ) (hN : N ∈ cutoffs m) :
    1 + max (2 * (m + 1)) ((m ^ 2 + 1) / 2) ≤ N := by
  by_contra hcon
  rcases le_or_gt ((m ^ 2 + 1) / 2) (2 * (m + 1)) with hq | hq
  · rw [max_eq_left hq] at hcon
    obtain ⟨V, G, hV, hres, hcard, hne⟩ := tie m hm
    exact hne (hN _ (by omega) V G hV hres hcard.le)
  · rw [max_eq_right hq.le] at hcon
    set n := (m ^ 2 + 1) / 2 with hn
    have hm2 : 2 ≤ m := by
      by_contra h
      have : m = 1 := by omega
      subst this
      omega
    obtain ⟨hres, hcard, hne⟩ := quadratic m n hm2 (by omega)
    refine hne (hN n (by omega) _ _ inferInstance hres ?_)
    rw [hcard]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h2 : 2 * n ≤ (j + 1) ^ 2 + 1 := by omega
    rw [Nat.add_sub_cancel]
    nlinarith

/-- **Bounds for the least cutoff** `P(m)`:
`1 + max (2(m+1)) ⌊(m²+1)/2⌋ ≤ P(m) ≤ 2m(m+1) + 1`. -/
theorem cutoff_bounds (m : ℕ) (hm : 0 < m) :
    ∃ P, IsLeast (cutoffs m) P ∧ 1 + max (2 * (m + 1)) ((m ^ 2 + 1) / 2) ≤ P ∧
      P ≤ 2 * m * (m + 1) + 1 := by
  classical
  have hne : ∃ N, N ∈ cutoffs m := ⟨_, upper_cutoff m hm⟩
  refine ⟨Nat.find hne, ⟨Nat.find_spec hne, fun N hN => Nat.find_min' hne hN⟩,
    lower_cutoff m hm _ (Nat.find_spec hne), Nat.find_min' hne (upper_cutoff m hm)⟩

/-- `P(1) = 5`: the strict inequality `n > 2m(m+1)` cannot be relaxed for all `m`. -/
theorem cutoff_one : IsLeast (cutoffs 1) 5 :=
  ⟨upper_cutoff 1 one_pos, fun N hN => by simpa using lower_cutoff 1 one_pos N hN⟩

/-! ## Why exact residual sizes are needed -/

/-- Cliques of order `n + 1`, with one marked vertex each and the marked vertices joined. -/
def marked (m n : ℕ) : SimpleGraph (Fin (m + 1) × Fin (n + 1)) where
  Adj p q := p ≠ q ∧ (p.1 = q.1 ∨ p.2 = 0 ∧ q.2 = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- If `K_n` is weakened to "a clique with at least `n` vertices", the marked cliques qualify with
their `(m+1)(n+1)` vertices, fewer than `(m+1)(n+m)` when `m ≥ 2`. -/
theorem marked_cliques (m n : ℕ) (hn : 0 < n) [DecidableRel (marked m n).Adj] :
    (marked m n).Connected ∧
    (∀ I, Indep (marked m n) I → I.card < m → (rem (marked m n) I).Nonempty) ∧
    ∀ I, Indep (marked m n) I → I.card = m →
      n ≤ (rem (marked m n) I).card ∧ (marked m n).IsClique (rem (marked m n) I : Set _) := by
  have memrem : ∀ I w, w ∈ rem (marked m n) I ↔
      ∀ v ∈ I, v.1 ≠ w.1 ∧ ¬ (v.2 = 0 ∧ w.2 = 0) := by
    intro I w
    rw [mem_rem]
    refine forall₂_congr fun v _ => ?_
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h2 ⟨h1.symm, Or.inl e⟩, fun e => h2 ⟨h1.symm, Or.inr e⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun e => h1 (e ▸ rfl), fun h => h.2.elim h1 h2⟩
  have row : ∀ I, Indep (marked m n) I → (univ \ I.image Prod.fst).card = m + 1 - I.card := by
    intro I hI
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injOn fun a ha b hb e => by_contra fun h => hI a ha b hb ⟨h, Or.inl e⟩]
  have sub : ∀ I, Indep (marked m n) I → ∀ k ∈ univ \ I.image Prod.fst, ∀ x : Fin (n + 1),
      x ≠ 0 → (k, x) ∈ rem (marked m n) I := by
    intro I _ k hk x hx
    refine (memrem I _).2 fun v hv => ⟨fun e => ?_, fun h => hx h.2⟩
    exact (mem_sdiff.1 hk).2 (mem_image.2 ⟨v, hv, e⟩)
  have h1 : (1 : Fin (n + 1)) ≠ 0 := by
    have : NeZero n := ⟨by omega⟩
    exact Fin.one_eq_zero_iff.not.2 (by omega)
  refine ⟨?_, fun I hI hc => ?_, fun I hI hc => ?_⟩
  · have key : ∀ p, (marked m n).Reachable p (0, 0) := by
      intro p
      have h2 : (marked m n).Reachable (p.1, 0) (0, 0) := by
        by_cases h : p.1 = 0
        · rw [h]
        · exact SimpleGraph.Adj.reachable
            ⟨fun e => h (Prod.mk.inj e).1, Or.inr ⟨rfl, rfl⟩⟩
      by_cases h : p.2 = 0
      · rwa [show p = (p.1, 0) from Prod.ext rfl h]
      · exact (SimpleGraph.Adj.reachable (show (marked m n).Adj p (p.1, 0) from
          ⟨fun e => h (by rw [e]), Or.inl rfl⟩)).trans h2
    exact ⟨fun p q => (key p).trans (key q).symm⟩
  · obtain ⟨k, hk⟩ := card_pos.1 (show 0 < (univ \ I.image Prod.fst).card by
      rw [row I hI]; omega)
    exact ⟨_, sub I hI k hk 1 h1⟩
  · obtain ⟨k, hk⟩ := card_eq_one.1
      (show (univ \ I.image Prod.fst).card = 1 by rw [row I hI]; omega)
    have hrow : ∀ w ∈ rem (marked m n) I, w.1 = k := by
      intro w hw
      have : w.1 ∈ univ \ I.image Prod.fst := by
        rw [mem_sdiff]
        refine ⟨mem_univ _, fun h => ?_⟩
        obtain ⟨v, hv, e⟩ := mem_image.1 h
        exact ((memrem I w).1 hw v hv).1 e
      rwa [hk, mem_singleton] at this
    refine ⟨?_, fun a ha b hb hab =>
      ⟨hab, Or.inl ((hrow a ha).trans (hrow b hb).symm)⟩⟩
    have h2 : (univ.erase (0 : Fin (n + 1))).image (fun x => (k, x)) ⊆ rem (marked m n) I := by
      intro w hw
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hw
      exact sub I hI k (hk ▸ mem_singleton_self _) x (ne_of_mem_erase hx)
    have := card_le_card h2
    rwa [card_image_of_injective _ fun x y e => (Prod.mk.inj e).2,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this

/-- Review: the product is regular of degree `n + 2m - 1`. -/
theorem productGraph_degree (m n : ℕ) (hn : 0 < n) (a : Fin (m + 1) × Fin (n + m))
    [DecidableRel (productGraph m n).Adj] :
    (productGraph m n).degree a = n + 2 * m - 1 := by
  have h : (productGraph m n).neighborFinset a =
      (univ.erase a.1).image (fun i => (i, a.2)) ∪ (univ.erase a.2).image (fun j => (a.1, j)) := by
    ext ⟨i, j⟩
    simp only [SimpleGraph.mem_neighborFinset, productGraph_adj, mem_union, mem_image, mem_erase,
      mem_univ, and_true, Prod.mk.injEq]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨i, Ne.symm h1, rfl, h2⟩
      · exact Or.inr ⟨j, Ne.symm h1, h2, rfl⟩
    · rintro (⟨x, hx, rfl, h⟩ | ⟨x, hx, h, rfl⟩)
      · exact Or.inl ⟨Ne.symm hx, h⟩
      · exact Or.inr ⟨Ne.symm hx, h⟩
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, card_union_of_disjoint,
    card_image_of_injective _ fun x y e => (Prod.mk.inj e).1,
    card_image_of_injective _ fun x y e => (Prod.mk.inj e).2]
  · simp; omega
  · rw [disjoint_left]
    intro p hp hq
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hp
    obtain ⟨y, hy, e⟩ := mem_image.1 hq
    exact ne_of_mem_erase hx (Prod.mk.inj e).1.symm

/-- The universe restriction in `UniqueMinimizer` is harmless. -/
theorem UniqueMinimizer.all_universes {m n : ℕ} (h : UniqueMinimizer m n)
    (V : Type*) (G : SimpleGraph V) [Finite V] (hG : IsConnectedResidual m n G)
    (hc : Nat.card V ≤ (m + 1) * (n + m)) :
    Nonempty (SimpleGraph.Iso G (productGraph m n)) := by
  classical
  have := Fintype.ofFinite V
  let e := (Fintype.equivFin V).symm
  let f : G.comap e ≃g G := SimpleGraph.Iso.comap e G
  have hres : Res G m n := res_of_residualOn hG.2
  have key : ∀ I : Finset (Fin (Fintype.card V)), Indep (G.comap e) I →
      Indep G (I.map e.toEmbedding) ∧ rem G (I.map e.toEmbedding) = (rem (G.comap e) I).map e.toEmbedding := by
    intro I hI
    refine ⟨fun a ha b hb => ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_map.1 hb
      exact hI x hx y hy
    · ext w
      obtain ⟨z, rfl⟩ := e.surjective w
      rw [show e z = e.toEmbedding z from rfl, mem_map', mem_rem, mem_rem, forall_mem_map]
      exact forall₂_congr fun v _ => and_congr e.injective.ne_iff Iff.rfl
  have hres' : Res (G.comap e) m n := by
    constructor
    · intro I hI hc
      obtain ⟨h1, h2⟩ := key I hI
      have := hres.ne _ h1 (by rwa [card_map])
      rwa [h2, map_nonempty] at this
    · intro I hI hc
      obtain ⟨h1, h2⟩ := key I hI
      obtain ⟨h3, h4⟩ := hres.last _ h1 (by rwa [card_map])
      rw [h2, card_map] at h3
      refine ⟨h3, fun a ha b hb hab => ?_⟩
      exact h4 (h2 ▸ mem_map_of_mem _ ha) (h2 ▸ mem_map_of_mem _ hb) (e.injective.ne hab)
  obtain ⟨g⟩ := h _ (G.comap e) inferInstance
    ⟨f.connected_iff.2 hG.1, residualOn_of_res hres'⟩ (by rwa [Nat.card_fin, ← Nat.card_eq_fintype_card])
  exact ⟨f.symm.trans g⟩

/-- Uniqueness alone among connected residual graphs of minimum order (no product named). -/
def UniqueAlone (m n : ℕ) : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), Finite V ∧ IsConnectedResidual m n G ∧
    (∀ (W : Type) (H : SimpleGraph W), Finite W → IsConnectedResidual m n H →
      Nat.card V ≤ Nat.card W) ∧
    ∀ (W : Type) (H : SimpleGraph W), Finite W → IsConnectedResidual m n H →
      Nat.card W = Nat.card V → Nonempty (H ≃g G)

/-- Conjecture 2 as stated: for `n` large there is a unique smallest graph. -/
theorem conjecture_two (m : ℕ) (hm : 0 < m) : ∀ n ≥ 2 * m * (m + 1) + 1, UniqueAlone m n := by
  intro n hn
  have h := connected_residual_minimum m n hm (by omega) (by omega)
  refine ⟨_, productGraph m n, inferInstance, h.1, fun W H hW hH => ?_, fun W H hW hH e => ?_⟩
  · rw [h.2.1]; exact (h.2.2 W H hW hH).1
  · exact (h.2.2 W H hW hH).2.1 (e.trans h.2.1)

/-- Review: the least cutoff for uniqueness alone is at most `P(m)`. -/
theorem uniqueAlone_le (m : ℕ) (hm : 0 < m) (P : ℕ) (hP : IsLeast (cutoffs m) P) :
    ∃ Q, IsLeast {N | ∀ n ≥ N, UniqueAlone m n} Q ∧ Q ≤ P := by
  classical
  have key : P ∈ {N | ∀ n ≥ N, UniqueAlone m n} := by
    intro n hn
    have hu : UniqueMinimizer m n := hP.1 n hn
    have hn0 : 0 < n := by
      have := lower_cutoff m hm P hP.1; omega
    have hp := productGraph_residual m n hn0
    have hmin : ∀ (W : Type) (H : SimpleGraph W), Finite W → IsConnectedResidual m n H →
        (m + 1) * (n + m) ≤ Nat.card W := by
      intro W H hW hH
      by_contra hc
      obtain ⟨g⟩ := hu W H hW hH (by omega)
      have := Nat.card_congr g.toEquiv
      simp at this; omega
    refine ⟨_, productGraph m n, inferInstance, hp, fun W H hW hH => by simpa using hmin W H hW hH,
      fun W H hW hH e => hu W H hW hH (by simpa using e.le)⟩
  have hne : ∃ N, N ∈ {N | ∀ n ≥ N, UniqueAlone m n} := ⟨P, key⟩
  exact ⟨Nat.find hne, ⟨Nat.find_spec hne, fun N hN => Nat.find_min' hne hN⟩, Nat.find_min' hne key⟩

/-- Review: `P(m) = Θ(m²)`. -/
theorem cutoff_quadratic (m : ℕ) (hm : 0 < m) (P : ℕ) (hP : IsLeast (cutoffs m) P) :
    m ^ 2 ≤ 2 * P ∧ P ≤ 5 * m ^ 2 := by
  obtain ⟨Q, hQ, h1, h2⟩ := cutoff_bounds m hm
  rw [hP.unique hQ]
  have : m ≤ m ^ 2 := Nat.le_self_pow two_ne_zero m
  have : 0 < m ^ 2 := pow_pos hm 2
  have h3 : 2 * m * (m + 1) = 2 * m ^ 2 + 2 * m := by ring
  omega

/-- Review: exact completion counts for the marked cliques. -/
theorem marked_exact (m n : ℕ) (_hn : 0 < n) [DecidableRel (marked m n).Adj]
    (I : Finset (Fin (m + 1) × Fin (n + 1))) (hI : Indep (marked m n) I) (hc : I.card = m) :
    (rem (marked m n) I).card = if ∃ v ∈ I, v.2 = 0 then n else n + 1 := by
  have row : (univ \ I.image Prod.fst).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_image_of_injOn fun a ha b hb e => by_contra fun h => hI a ha b hb ⟨h, Or.inl e⟩]
    omega
  obtain ⟨k, hk⟩ := card_eq_one.1 row
  have hk' : ∀ x, x ∉ I.image Prod.fst ↔ x = k := fun x => by
    rw [← mem_singleton, ← hk, mem_sdiff]; simp
  have h : rem (marked m n) I =
      (if ∃ v ∈ I, v.2 = 0 then univ.erase (0 : Fin (n + 1)) else univ).image (fun x => (k, x)) := by
    ext ⟨i, x⟩
    have e : (i, x) ∈ rem (marked m n) I ↔ i ∉ I.image Prod.fst ∧ ∀ v ∈ I, ¬ (v.2 = 0 ∧ x = 0) := by
      rw [mem_rem]
      constructor
      · intro h
        refine ⟨fun hi => ?_, fun v hv hz => ?_⟩
        · obtain ⟨v, hv, e⟩ := mem_image.1 hi
          exact (h v hv).2 ⟨fun e' => (h v hv).1 e'.symm, Or.inl e⟩
        · refine (h v hv).2 ⟨fun e' => (h v hv).1 e'.symm, Or.inr hz⟩
      · rintro ⟨h1, h2⟩ v hv
        refine ⟨fun e => h1 (mem_image.2 ⟨v, hv, by rw [← e]⟩), fun a => ?_⟩
        rcases a.2 with e | e
        · exact h1 (mem_image.2 ⟨v, hv, e⟩)
        · exact h2 v hv e
    rw [e, hk', mem_image]
    split_ifs with hz
    · obtain ⟨v, hv, h0⟩ := hz
      constructor
      · rintro ⟨rfl, h2⟩
        exact ⟨x, mem_erase.2 ⟨fun hx => h2 v hv ⟨h0, hx⟩, mem_univ _⟩, rfl⟩
      · rintro ⟨y, hy, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨rfl, fun _ _ hh => ne_of_mem_erase hy hh.2⟩
    · constructor
      · rintro ⟨rfl, -⟩
        exact ⟨x, mem_univ _, rfl⟩
      · rintro ⟨y, -, e⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
        exact ⟨rfl, fun v hv hh => hz ⟨v, hv, hh.1⟩⟩
  rw [h, card_image_of_injective _ fun x y e => (Prod.mk.inj e).2]
  split_ifs <;> simp

theorem marked_small (m n : ℕ) (hm : 2 ≤ m) :
    Nat.card (Fin (m + 1) × Fin (n + 1)) < (m + 1) * (n + m) := by
  simp only [Nat.card_prod, Nat.card_fin]
  exact Nat.mul_lt_mul_of_pos_left (show n + 1 < n + m by omega) (show 0 < m + 1 by omega)

end HararyKlaweResidualGraphs
