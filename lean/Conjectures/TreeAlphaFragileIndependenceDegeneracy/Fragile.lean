import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Rooted
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fractionally tree-`α`-fragile classes have bounded independence degeneracy

* `indepDegeneracy_le`: the theorem of the written proof.
* `indepDegeneracy_le_of_fragile`, `conjecture_1_4`: the corollary and the conjecture.
* `half_cover_completeBipartite`, `indepDegeneracy_completeBipartite`: no bound for `β = 1/2`.
* `indepDegeneracy_le_treeAlpha`, `treeAlpha_completeBipartite`: the best bound for `β = 1`.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

open SimpleGraph NearestNeighbourProducts
open scoped Classical

universe u

variable {V : Type u}

/-! ## The parameters -/

lemma hasTreeAlphaAtMost_card [Finite V] (G : SimpleGraph V) : HasTreeAlphaAtMost G (Nat.card V) := by
  have := Fintype.ofFinite V
  refine ⟨Unit, inferInstance, ⟨⊥, IsTree.of_subsingleton, fun _ => Finset.univ, fun v => ?_,
    fun u v _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩⟩, fun _ => ?_⟩
  · have : Nonempty {i : Unit | v ∈ (Finset.univ : Finset V)} := ⟨⟨(), Finset.mem_univ v⟩⟩
    exact (IsTree.of_subsingleton).connected
  · obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := G.induce ((Finset.univ : Finset V) : Set V))
    rw [← hs.card_eq, ← Nat.card_eq_finsetCard]
    exact (Nat.card_le_card_of_injective (fun x : s => (x.1 : V)) fun a b h =>
      Subtype.ext (Subtype.ext h))

lemma HasTreeAlphaAtMost.mono {G : SimpleGraph V} {k l : ℕ} (h : HasTreeAlphaAtMost G k)
    (hkl : k ≤ l) : HasTreeAlphaAtMost G l := by
  obtain ⟨ι, hι, D, hD⟩ := h
  exact ⟨ι, hι, D, fun i => (hD i).trans hkl⟩

lemma treeAlpha_le_iff [Finite V] {G : SimpleGraph V} {k : ℕ} :
    treeAlpha G ≤ k ↔ HasTreeAlphaAtMost G k :=
  ⟨fun h => (Nat.sInf_mem (s := {k | HasTreeAlphaAtMost G k})
    ⟨_, hasTreeAlphaAtMost_card G⟩ : HasTreeAlphaAtMost G (treeAlpha G)).mono h,
    fun h => Nat.sInf_le h⟩

/-- A tree-decomposition for the tree-independence number, with a root. -/
lemma exists_rooted_of_treeAlpha_le [Finite V] {G : SimpleGraph V} {k : ℕ} (h : treeAlpha G ≤ k) :
    ∃ (ι : Type) (_ : Fintype ι) (R : Rooted G ι),
      ∀ b, ∀ J ⊆ R.bag b, G.IsIndepSet (J : Set V) → J.card ≤ k := by
  obtain ⟨ι, hι, D, hD⟩ := treeAlpha_le_iff.1 h
  obtain ⟨R, hR⟩ := exists_rooted D
  refine ⟨ι, Fintype.ofFinite ι, R, fun b J hJ hi => ?_⟩
  rw [hR] at hJ
  refine le_trans ?_ (hD b)
  have h1 : (G.induce (D.bag b : Set V)).IsIndepSet
      (J.subtype (· ∈ (D.bag b : Set V)) : Set (D.bag b : Set V)) := by
    intro x hx y hy hxy
    have hx' : (x : V) ∈ J := by simpa using hx
    have hy' : (y : V) ∈ J := by simpa using hy
    exact hi hx' hy' fun h => hxy (Subtype.ext h)
  refine le_trans (le_of_eq ?_) h1.card_le_indepNum
  rw [Finset.card_subtype, Finset.filter_true_of_mem fun x hx => Finset.mem_coe.2 (hJ hx)]

/-- The largest `d` in the definition of a degeneracy is bounded by the number of vertices, if the
parameter is. -/
lemma HasDenseSubgraph.le_card [Finite V] {μ : ∀ {W : Type u}, SimpleGraph W → ℕ}
    (hμ : ∀ {W : Type u} [Finite W] (H : SimpleGraph W), μ H ≤ Nat.card W) {G : SimpleGraph V}
    {d : ℕ} (h : HasDenseSubgraph μ G d) : d ≤ Nat.card V := by
  obtain ⟨X, ⟨x, hx⟩, h⟩ := h
  refine (h ⟨x, hx⟩).trans ((hμ _).trans ?_)
  exact Nat.card_le_card_of_injective (fun y => (y.1.1 : V)) fun a b h =>
    Subtype.ext (Subtype.ext h)

lemma indepNum_le_card {W : Type u} [Finite W] (H : SimpleGraph W) : H.indepNum ≤ Nat.card W := by
  have := Fintype.ofFinite W
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := H)
  rw [← hs.card_eq, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ s

lemma HasDenseSubgraph.le_indepDegeneracy [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : HasDenseSubgraph (fun {_} H => H.indepNum) G d) : d ≤ indepDegeneracy G :=
  le_csSup ⟨Nat.card V, fun _ h => h.le_card fun H => indepNum_le_card H⟩ h

/-- The independent sets of neighbours in the definition of the independence degeneracy, as sets of
vertices of `G`. -/
lemma HasDenseSubgraph.exists_sets [Finite V] {G : SimpleGraph V} {d : ℕ}
    (h : HasDenseSubgraph (fun {_} H => H.indepNum) G d) :
    ∃ (X : Finset V) (N : V → Finset V), X.Nonempty ∧ ∀ v ∈ X, N v ⊆ X ∧ (N v).card = d ∧
      G.IsIndepSet (N v : Set V) ∧ ∀ u ∈ N v, G.Adj v u := by
  have := Fintype.ofFinite V
  obtain ⟨X, ⟨x, hx⟩, h⟩ := h
  have key : ∀ v, ∃ N : Finset V, v ∈ X → N ⊆ X.toFinset ∧ N.card = d ∧
      G.IsIndepSet (N : Set V) ∧ ∀ u ∈ N, G.Adj v u := by
    intro v
    by_cases hv : v ∈ X
    · obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum
        (G := (G.induce X).induce ((G.induce X).neighborSet ⟨v, hv⟩))
      obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq ((h ⟨v, hv⟩).trans hs.card_eq.ge)
      refine ⟨t.map ⟨fun y => (y.1.1 : V), fun a b h => Subtype.ext (Subtype.ext h)⟩,
        fun _ => ⟨?_, by rw [Finset.card_map, ht], ?_, ?_⟩⟩
      · intro u hu
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hu
        exact Set.mem_toFinset.2 y.1.2
      · intro a ha b hb hab
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hb
        exact hs.isIndepSet (hts hy) (hts hz) fun h => hab (by rw [h])
      · intro u hu
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hu
        exact y.2
    · exact ⟨∅, fun h => absurd h hv⟩
  choose N hN using key
  exact ⟨X.toFinset, N, ⟨x, Set.mem_toFinset.2 hx⟩, fun v hv => hN v (Set.mem_toFinset.1 hv)⟩

/-! ## The theorem -/

lemma sum_map_card (𝒞 : Multiset (Finset V)) {κ : Type*} (s : Finset κ) (q : κ → Finset V → Prop)
    [∀ p, DecidablePred (q p)] :
    (𝒞.map fun C => ∑ p ∈ s, if q p C then 1 else 0).sum = ∑ p ∈ s, (𝒞.filter (q p)).card := by
  induction 𝒞 using Multiset.induction with
  | empty => simp
  | cons C 𝒞 ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h : q p C
    · rw [ite_eq_left h, Multiset.filter_cons_of_pos _ h, Multiset.card_cons, add_comm]
    · rw [ite_eq_right h, Multiset.filter_cons_of_neg _ h, zero_add]

lemma card_filter_and (𝒞 : Multiset (Finset V)) (u v : V) :
    (𝒞.filter (u ∈ ·)).card + (𝒞.filter (v ∈ ·)).card ≤
      𝒞.card + (𝒞.filter fun C => u ∈ C ∧ v ∈ C).card := by
  induction 𝒞 using Multiset.induction with
  | empty => simp
  | cons C 𝒞 ih =>
    simp only [Multiset.filter_cons, Multiset.card_add, Multiset.card_cons]
    by_cases h : u ∈ C <;> by_cases h' : v ∈ C <;> simp [h, h'] <;> omega

/-- The bound for a single dense subgraph. -/
lemma dense_le [Finite V] {G : SimpleGraph V} {β : ℝ} {k : ℕ} (hβ : 1 / 2 < β)
    {𝒞 : Multiset (Finset V)} (h𝒞 : IsGeneralCover β 𝒞)
    (hk : ∀ C ∈ 𝒞, treeAlpha (G.induce (C : Set V)) ≤ k) {d : ℕ}
    (h : HasDenseSubgraph (fun {_} H => H.indepNum) G d) :
    (d : ℝ) ≤ 2 * k * (k + 1) / (2 * β - 1) := by
  have := Fintype.ofFinite V
  have hβ' : 0 < 2 * β - 1 := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Nat.cast_zero]; positivity
  obtain ⟨X, N, ⟨x, hx⟩, hN⟩ := h.exists_sets
  -- a largest independent set `I` in `X`
  obtain ⟨I, hI, hmax⟩ := (X.powerset.filter fun I : Finset V => G.IsIndepSet (I : Set V)).exists_max_image
    Finset.card ⟨∅, by simp⟩
  obtain ⟨hIX, hIi⟩ := Finset.mem_filter.1 hI
  rw [Finset.mem_powerset] at hIX
  have hmax' : ∀ K ⊆ X, G.IsIndepSet (K : Set V) → K.card ≤ I.card := fun K h1 h2 =>
    hmax K (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 h1, h2⟩)
  have hIpos : 0 < I.card :=
    lt_of_lt_of_le (by simp) (hmax' {x} (Finset.singleton_subset_iff.2 hx) (by simp))
  -- averaging over the cover
  let f : Finset V → ℕ := fun C =>
    ∑ p ∈ I.sigma N, if p.1 ∈ C ∧ p.2 ∈ C then 1 else 0
  have hcard : (I.sigma N).card = I.card * d := by
    rw [Finset.card_sigma, Finset.sum_congr rfl fun v hv => (hN v (hIX hv)).2.1, Finset.sum_const,
      smul_eq_mul]
  have h𝒞0 : 0 < 𝒞.card := Multiset.card_pos.2 h𝒞.1
  have havg : ∃ C ∈ 𝒞, (2 * β - 1) * (I.card * d) ≤ (f C : ℝ) := by
    by_contra hcon
    push Not at hcon
    have h1 : (((𝒞.map f).sum : ℕ) : ℝ) < 𝒞.card * ((2 * β - 1) * (I.card * d)) := by
      have h2 := Multiset.sum_lt_sum_of_nonempty (s := 𝒞) (f := fun C => (f C : ℝ))
        (g := fun _ => (2 * β - 1) * (I.card * d)) h𝒞.1 hcon
      rwa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul,
        show (𝒞.map fun C => (f C : ℝ)).sum = (((𝒞.map f).sum : ℕ) : ℝ) by
          rw [Nat.cast_multiset_sum, Multiset.map_map]; rfl] at h2
    have h3 : (𝒞.map f).sum =
        ∑ p ∈ I.sigma N, (𝒞.filter fun C => p.1 ∈ C ∧ p.2 ∈ C).card :=
      sum_map_card 𝒞 (I.sigma N) fun p C => p.1 ∈ C ∧ p.2 ∈ C
    rw [h3, Nat.cast_sum] at h1
    refine absurd h1 (not_lt.2 ?_)
    calc (𝒞.card : ℝ) * ((2 * β - 1) * (I.card * d))
        = ∑ p ∈ I.sigma N, (2 * β - 1) * (𝒞.card : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun p _ => ?_
          have h4 : ((𝒞.filter (p.1 ∈ ·)).card : ℝ) + (𝒞.filter (p.2 ∈ ·)).card ≤
              𝒞.card + (𝒞.filter fun C => p.1 ∈ C ∧ p.2 ∈ C).card := by
            exact_mod_cast card_filter_and 𝒞 p.1 p.2
          have h5 := h𝒞.2 p.1
          have h6 := h𝒞.2 p.2
          linarith
  obtain ⟨C, hC, hCf⟩ := havg
  obtain ⟨ι, _, R, hR⟩ := exists_rooted_of_treeAlpha_le (hk C hC)
  let q : V → Prop := fun x => x ∈ (C : Set V)
  let I' : Finset (C : Set V) := I.subtype q
  let N' : ↥(C : Set V) → Finset (C : Set V) := fun v => (N v).subtype q
  have hf : f C = ∑ v ∈ I', (N' v).card := by
    have h1 : ∑ v ∈ I', (N' v).card = ∑ v ∈ I with q v, ((N v).filter q).card := by
      rw [← Finset.sum_subtype_eq_sum_filter]
      exact Finset.sum_congr rfl fun v _ => Finset.card_subtype _ _
    rw [h1, Finset.sum_filter]
    show ∑ p ∈ I.sigma N, _ = _
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases hv : v ∈ C
    · rw [ite_eq_left (show q v from hv), Finset.card_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [hv]
    · rw [ite_eq_right (show ¬ q v from hv)]
      simp [hv]
  have hpos : 0 < (2 * β - 1) * ((I.card : ℝ) * d) := by positivity
  have hI'ne : I'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    rw [hf, h0, Finset.sum_empty, Nat.cast_zero] at hCf
    linarith
  have hmemI : ∀ v ∈ I', (v : V) ∈ I := fun v hv => Finset.mem_subtype.1 hv
  obtain ⟨K, hK, hKi, hle⟩ := R.main_lemma hR hI'ne
    (fun a ha b hb hab => hIi (hmemI a ha) (hmemI b hb) fun h => hab (Subtype.ext h)) N'
    (fun v hv a ha b hb hab => (hN v (hIX (hmemI v hv))).2.2.1 (Finset.mem_subtype.1 ha)
      (Finset.mem_subtype.1 hb) fun h => hab (Subtype.ext h))
    (fun v hv u hu => (hN v (hIX (hmemI v hv))).2.2.2 u (Finset.mem_subtype.1 hu))
  have hKI : K.card ≤ I.card := by
    rw [← Finset.card_map (Function.Embedding.subtype _)]
    refine hmax' _ (fun u hu => ?_) ?_
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨v, hv, hy⟩ := hK y hy
      exact (hN v (hIX (hmemI v hv))).1 (Finset.mem_subtype.1 hy)
    · intro a ha b hb hab
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 ha
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.1 hb
      exact hKi hy hz fun h => hab (by rw [h])
  have hI'I : I'.card ≤ I.card := by
    rw [Finset.card_subtype]; exact Finset.card_filter_le _ _
  have h1 : f C ≤ (2 * k * (k + 1)) * I.card := by
    rw [hf]
    calc _ ≤ _ := hle
      _ ≤ k ^ 2 * I.card + (k ^ 2 + 2 * k) * I.card := by gcongr
      _ = _ := by ring
  have h2 : (f C : ℝ) ≤ (2 * k * (k + 1)) * I.card := by exact_mod_cast h1
  have h3 : (0 : ℝ) < I.card := by exact_mod_cast hIpos
  rw [le_div_iff₀ hβ']
  refine le_of_mul_le_mul_right ?_ h3
  linarith

/-- **Theorem.** Let `1/2 < β`. If a finite graph `G` has a `β`-general cover whose members induce
graphs of tree-independence number at most `k`, then the independence degeneracy of `G` is at most
`2k(k+1)/(2β-1)`. (For a graph with a vertex such a cover exists only for `β ≤ 1`.) -/
theorem indepDegeneracy_le [Finite V] {G : SimpleGraph V} {β : ℝ} {k : ℕ} (hβ : 1 / 2 < β)
    {𝒞 : Multiset (Finset V)} (h𝒞 : IsGeneralCover β 𝒞)
    (hk : ∀ C ∈ 𝒞, treeAlpha (G.induce (C : Set V)) ≤ k) :
    (indepDegeneracy G : ℝ) ≤ 2 * k * (k + 1) / (2 * β - 1) := by
  have hβ' : 0 < 2 * β - 1 := by linarith
  have h0 : (0 : ℝ) ≤ 2 * k * (k + 1) / (2 * β - 1) := by positivity
  have h1 : indepDegeneracy G ≤ ⌊(2 * k * (k + 1) / (2 * β - 1) : ℝ)⌋₊ :=
    csSup_le' fun d hd => Nat.le_floor (dense_le hβ h𝒞 hk hd)
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le h0)

/-- **Corollary.** In a fractionally tree-`α`-fragile class with function `f` every graph has
independence degeneracy at most `6k(k+1)`, where `k = max(1, f(3))`. -/
theorem indepDegeneracy_le_of_fragile {𝒢 : ∀ V : Type u, SimpleGraph V → Prop} {f : ℕ → ℕ}
    (h : FragileWith 𝒢 f) [Finite V] {G : SimpleGraph V} (hG : 𝒢 V G) :
    indepDegeneracy G ≤ 6 * max 1 (f 3) * (max 1 (f 3) + 1) := by
  obtain ⟨𝒞, h1, h2⟩ := h 3 (by norm_num) V G hG
  have h3 := indepDegeneracy_le (by norm_num) h1 fun C hC => (h2 C hC).trans (le_max_right 1 (f 3))
  have h4 : (indepDegeneracy G : ℝ) ≤ (6 * max 1 (f 3) * (max 1 (f 3) + 1) : ℕ) := by
    refine h3.trans (le_of_eq ?_)
    push_cast
    norm_num
    ring
  exact_mod_cast h4

/-- **Conjecture 1.4** of Dallard, Milanič, Munaro and Yang is true: every fractionally
tree-`α`-fragile graph class has bounded independence degeneracy. -/
theorem conjecture_1_4 {𝒢 : ∀ V : Type u, SimpleGraph V → Prop}
    (h : FractionallyTreeAlphaFragile 𝒢) :
    ∃ D : ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V), 𝒢 V G → indepDegeneracy G ≤ D := by
  obtain ⟨f, hf⟩ := h
  exact ⟨_, fun V _ G hG => indepDegeneracy_le_of_fragile hf hG⟩

/-! ## The case `β = 1` -/

/-- A graph with tree-independence number at most `k` has a vertex whose neighbourhood lies in one bag.
So the independence degeneracy is at most the tree-independence number. -/
theorem indepDegeneracy_le_treeAlpha [Finite V] (G : SimpleGraph V) :
    indepDegeneracy G ≤ treeAlpha G := by
  refine csSup_le' fun d hd => ?_
  obtain ⟨X, N, hX, hN⟩ := hd.exists_sets
  obtain ⟨ι, _, R, hR⟩ := exists_rooted_of_treeAlpha_le (le_refl (treeAlpha G))
  obtain ⟨u, hu, hmax⟩ := X.exists_max_image (fun u => R.depth (R.top u)) hX
  obtain ⟨h1, h2, h3, h4⟩ := hN u hu
  rw [← h2]
  refine hR (R.top u) _ (fun v hv => ?_) h3
  rcases Rooted.adj_cases (R := R) (h4 v hv) with h | h
  · exact h.1
  · rw [h.2.eq_of_depth (hmax v (h1 hv))]; exact R.top_mem v

/-! ## Complete bipartite graphs -/

/-- A finite nonempty type carries a tree. -/
lemma exists_tree (ι : Type) [Nonempty ι] : ∃ T : SimpleGraph ι, T.IsTree := by
  obtain ⟨T, -, hT⟩ := (connected_top : (⊤ : SimpleGraph ι).Connected).exists_isTree_le
  exact ⟨T, hT⟩

lemma hasTreeAlphaAtMost_one_of_edgeless {W : Type} [Finite W] {G : SimpleGraph W}
    (h : ∀ x y, ¬ G.Adj x y) : HasTreeAlphaAtMost G 1 := by
  cases isEmpty_or_nonempty W with
  | inl hW => exact (hasTreeAlphaAtMost_card G).mono (by simp)
  | inr hW =>
    obtain ⟨T, hT⟩ := exists_tree W
    refine ⟨W, inferInstance, ⟨T, hT, fun w => {w}, fun v => ?_, fun u v hv => absurd hv (h u v)⟩,
      fun w => ?_⟩
    · have : {i | v ∈ ({i} : Finset W)} = {v} := by ext i; simp [eq_comm]
      rw [this]
      exact ((IsTree.of_subsingleton (G := T.induce {v}))).connected
    · refine (indepNum_le_card _).trans ?_
      simp

lemma indepDegeneracy_completeBipartite (n : ℕ) :
    indepDegeneracy (completeBipartiteGraph (Fin n) (Fin n)) = n := by
  refine le_antisymm (csSup_le' fun d hd => ?_) ?_
  · obtain ⟨X, N, ⟨x, hx⟩, hN⟩ := hd.exists_sets
    obtain ⟨-, h2, -, h4⟩ := hN x hx
    rw [← h2]
    rcases x with x | x
    · refine (Finset.card_le_card_of_surjOn (s := Finset.univ) (Sum.inr : Fin n → Fin n ⊕ Fin n)
        fun y hy => ?_).trans (by simp)
      rcases y with y | y
      · simpa using h4 _ hy
      · exact ⟨y, by simp, rfl⟩
    · refine (Finset.card_le_card_of_surjOn (s := Finset.univ) (Sum.inl : Fin n → Fin n ⊕ Fin n)
        fun y hy => ?_).trans (by simp)
      rcases y with y | y
      · exact ⟨y, by simp, rfl⟩
      · simpa using h4 _ hy
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact Nat.zero_le _
    refine HasDenseSubgraph.le_indepDegeneracy
      ⟨Set.univ, ⟨Sum.inl ⟨0, hn⟩, trivial⟩, ?_⟩
    rintro ⟨x, hx⟩
    rcases x with x | x
    · let g : Fin n → ((completeBipartiteGraph (Fin n) (Fin n)).induce Set.univ).neighborSet
          ⟨Sum.inl x, hx⟩ := fun y => ⟨⟨Sum.inr y, trivial⟩, by simp⟩
      have hg : Function.Injective g := fun a b h =>
        Sum.inr_injective (congrArg (fun z => (z.1.1 : Fin n ⊕ Fin n)) h)
      refine le_trans (le_of_eq ?_) (IsIndepSet.card_le_indepNum
        (t := Finset.univ.map ⟨g, hg⟩) ?_)
      · simp
      · intro a ha b hb _
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
        simp [g]
    · let g : Fin n → ((completeBipartiteGraph (Fin n) (Fin n)).induce Set.univ).neighborSet
          ⟨Sum.inr x, hx⟩ := fun y => ⟨⟨Sum.inl y, trivial⟩, by simp⟩
      have hg : Function.Injective g := fun a b h =>
        Sum.inl_injective (congrArg (fun z => (z.1.1 : Fin n ⊕ Fin n)) h)
      refine le_trans (le_of_eq ?_) (IsIndepSet.card_le_indepNum
        (t := Finset.univ.map ⟨g, hg⟩) ?_)
      · simp
      · intro a ha b hb _
        obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
        simp [g]

/-- The hypothesis `1/2 < β` cannot be weakened to `β = 1/2`: the two sides of `K_{n,n}` form a
`1/2`-general cover by graphs of tree-independence number at most `1`, and the independence degeneracy
of `K_{n,n}` is `n`. -/
theorem half_cover_completeBipartite (n : ℕ) :
    ∃ 𝒞 : Multiset (Finset (Fin n ⊕ Fin n)), IsGeneralCover (1 / 2) 𝒞 ∧
      (∀ C ∈ 𝒞, treeAlpha ((completeBipartiteGraph (Fin n) (Fin n)).induce (C : Set _)) ≤ 1) ∧
      indepDegeneracy (completeBipartiteGraph (Fin n) (Fin n)) = n := by
  refine ⟨{Finset.univ.map .inl, Finset.univ.map .inr}, ⟨by simp, ?_⟩, ?_,
    indepDegeneracy_completeBipartite n⟩
  · rintro (v | v) <;> simp [Multiset.filter_singleton]
  · intro C hC
    refine treeAlpha_le_iff.2 (hasTreeAlphaAtMost_one_of_edgeless ?_)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hC
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases hC with rfl | rfl <;> rcases x with x | x <;> rcases y with y | y <;> simp at hx hy ⊢

/-- The bound `indepDegeneracy_le_treeAlpha` is best possible for every value `n ≥ 1`. -/
theorem treeAlpha_completeBipartite {n : ℕ} (hn : 1 ≤ n) :
    treeAlpha (completeBipartiteGraph (Fin n) (Fin n)) = n := by
  refine le_antisymm (treeAlpha_le_iff.2 ?_)
    ((indepDegeneracy_completeBipartite n).symm.le.trans (indepDegeneracy_le_treeAlpha _))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨T, hT⟩ := exists_tree (Fin n)
  refine ⟨Fin n, inferInstance, ⟨T, hT, fun i => insert (.inr i) (Finset.univ.map .inl), ?_, ?_⟩, ?_⟩
  · rintro (v | v)
    · have : {i : Fin n | (Sum.inl v : Fin n ⊕ Fin n) ∈
          insert (.inr i) (Finset.univ.map .inl)} = Set.univ := by ext i; simp
      rw [this]
      exact (Iso.connected_iff (induceUnivIso T)).2 hT.connected
    · have : {i : Fin n | (Sum.inr v : Fin n ⊕ Fin n) ∈
          insert (.inr i) (Finset.univ.map .inl)} = {v} := by ext i; simp [eq_comm]
      rw [this]
      exact ((IsTree.of_subsingleton (G := T.induce {v}))).connected
  · rintro (u | u) (v | v) h
    · simp at h
    · exact ⟨v, by simp⟩
    · exact ⟨u, by simp⟩
    · simp at h
  · intro i
    obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum (G := (completeBipartiteGraph (Fin n) (Fin n)).induce
      ((insert (.inr i) (Finset.univ.map .inl) : Finset (Fin n ⊕ Fin n)) : Set (Fin n ⊕ Fin n)))
    rw [← hs.card_eq]
    by_cases hi : ∃ x ∈ s, (x : Fin n ⊕ Fin n) = .inr i
    · obtain ⟨x, hx, hxi⟩ := hi
      refine (Finset.card_le_one.2 fun a ha b hb => ?_).trans hn
      have key : ∀ a ∈ s, a = x := by
        intro a ha
        by_contra hne
        obtain ⟨a, ha'⟩ := a
        refine hs.isIndepSet ha hx hne ?_
        rcases a with a | a
        · simp [hxi]
        · refine absurd ?_ hne
          apply Subtype.ext
          rw [hxi]
          simpa using ha'
      rw [key a ha, key b hb]
    · push Not at hi
      rw [← Finset.card_map (Function.Embedding.subtype _)]
      refine (Finset.card_le_card (t := Finset.univ.map .inl) fun y hy => ?_).trans (by simp)
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact (Finset.mem_insert.1 (Finset.mem_coe.1 x.2)).resolve_left (hi x hx)

end TreeAlphaFragileIndependenceDegeneracy
