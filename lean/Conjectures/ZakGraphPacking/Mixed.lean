import Conjectures.ZakGraphPacking.SizeMain
import Conjectures.ZakGraphPacking.Near
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The size theorem and the mixed theorem

* `size_theorem`: the sharp size bound for maximum degree at most `(1 - γ) n`.
* `size_theorem_sharp`: examples attaining it for `γ ≤ 1/3`.
* `mixed_theorem`: the large-order form of Żak's conjecture with its exceptional pair.
* `not_packs_starCliques`: Żak's examples do not pack.
* `bollobas_eldridge_large`: the Bollobás–Eldridge size bound for large orders.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

universe u v

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-! ## The size theorem -/

lemma exists_fin_iso {α : Type*} [Fintype α] (G : SimpleGraph α) {n : ℕ}
    (h : Fintype.card α = n) : ∃ G' : SimpleGraph (Fin n), Nonempty (G ≃g G') := by
  let e := Fintype.equivFinOfCardEq h
  obtain ⟨F', hF'⟩ : ∃ F', F' = G.comap e.symm := ⟨_, rfl⟩
  let i : F' ≃g G := ⟨e.symm, by rw [hF']; exact Iff.rfl⟩
  exact ⟨F', ⟨i.symm⟩⟩

lemma card_edges_iso {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α}
    {G' : SimpleGraph β} (e : G ≃g G') : G'.edgeFinset.card = G.edgeFinset.card := by
  have h := G.sum_degrees_eq_twice_card_edges
  have h2 := G'.sum_degrees_eq_twice_card_edges
  rw [← e.toEquiv.sum_comp] at h2
  have h3 : ∑ x, G'.degree (e.toEquiv x) = ∑ x, G.degree x :=
    sum_congr rfl fun x _ => e.degree_eq x
  omega

variable {α β : Type*} [Fintype α] [Fintype β] {G : SimpleGraph α} {H : SimpleGraph β}

lemma IsHub.card_edges {C : Finset α} {c j : ℕ} (h : IsHub G C c j) :
    G.edgeFinset.card + c * j = Fintype.card α * j := by
  have h1 := two_mul_edges G C
  have h2 : ∑ a ∈ C, (C.filter fun b => G.Adj a b).card = 0 := sum_eq_zero fun a ha =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb => h.indep a ha b hb)
  have h3 : ∑ x ∈ univ.filter (· ∉ C),
      ((univ.filter (· ∉ C)).filter fun y => G.Adj x y).card = 0 := sum_eq_zero fun a ha =>
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb =>
      h.out a (mem_filter.mp ha).2 b (mem_filter.mp hb).2)
  have h4 : cross G C = (univ.filter (· ∉ C)).card * j := by
    unfold cross
    rw [sum_congr rfl fun x hx => h.reg x (mem_filter.mp hx).2, sum_const, smul_eq_mul]
  have h5 : C.card + (univ.filter (· ∉ C)).card = Fintype.card α := by
    have := card_filter_add_card_filter_not (s := (univ : Finset α)) (· ∈ C)
    rw [card_univ] at this
    rw [← this]; congr 2; ext; simp
  rw [h.card] at h5
  rw [← h5, add_mul]
  omega

/-- The exceptional pairs have exactly `3n - 8` edges. -/
lemma SizeExc.card_edges (hc : Fintype.card α = Fintype.card β) (h : SizeExc G H) :
    G.edgeFinset.card + H.edgeFinset.card + 8 = 3 * Fintype.card α := by
  obtain ⟨A, B, hA, hB, -⟩ := h
  have h1 := hA.card_edges
  have h2 := hB.card_edges
  omega

/-- **Size theorem.** For fixed `γ` and all large `n`, two graphs of order `n` with maximum degrees
at most `(1 - γ) n` and at most `3n - 8` edges in total fail to pack exactly when they form one of
the pairs of `SizeExc`, up to exchanging the sides. -/
theorem size_theorem {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      ((max G.maxDegree H.maxDegree : ℕ) : ℝ) ≤ (1 - γ) * n →
      G.edgeFinset.card + H.edgeFinset.card + 8 ≤ 3 * n →
      (¬ Packs G H ↔ SizeExc G H ∨ SizeExc H G) := by
  obtain ⟨N, hN⟩ := size_fin h0 h1.le
  refine ⟨N, fun α β _ _ G H n hn cα cβ hM he => ⟨fun hno => ?_, ?_⟩⟩
  · by_contra hc
    push Not at hc
    obtain ⟨G', ⟨e⟩⟩ := exists_fin_iso G cα
    obtain ⟨H', ⟨e'⟩⟩ := exists_fin_iso H cβ
    refine hN n hn G' H' ⟨fun x => ?_, fun x => ?_, ?_, fun h => hno (h.of_iso e e'),
      fun h => hc.1 (h.of_iso e.symm e'.symm), fun h => hc.2 (h.of_iso e'.symm e.symm)⟩
    · rw [← e.symm.degree_eq x]
      exact (Nat.cast_le.mpr ((G.degree_le_maxDegree _).trans (le_max_left _ _))).trans hM
    · rw [← e'.symm.degree_eq x]
      exact (Nat.cast_le.mpr ((H.degree_le_maxDegree _).trans (le_max_right _ _))).trans hM
    · rw [card_edges_iso e, card_edges_iso e']; exact he
  · rintro (h | h)
    · exact not_packs_of_sizeExc h
    · exact fun h' => not_packs_of_sizeExc h h'.symm

/-- In particular `3n - 9` edges suffice. -/
theorem size_theorem_suffices {γ : ℝ} (h0 : 0 < γ) (h1 : γ < 1) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      ((max G.maxDegree H.maxDegree : ℕ) : ℝ) ≤ (1 - γ) * n →
      G.edgeFinset.card + H.edgeFinset.card + 9 ≤ 3 * n → Packs G H := by
  obtain ⟨N, hN⟩ := size_theorem.{u, v} h0 h1
  refine ⟨N, fun α β _ _ G H n hn cα cβ hM he => ?_⟩
  by_contra hno
  rcases (hN α β G H n hn cα cβ hM (by omega)).mp hno with h | h
  · have := h.card_edges (by omega); omega
  · have := h.card_edges (by omega); omega

/-! ### Sharpness -/

/-- Three centers `0, 1, 2`; each other vertex `i` is joined to the two centers other than
`i % 3`. -/
def sharpG (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a i => a.val < 3 ∧ 3 ≤ i.val ∧ i.val % 3 ≠ a.val

/-- Two centers `0, 1`; each other vertex `i` is joined to the center `i % 2`. -/
def sharpH (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a i => a.val < 2 ∧ 2 ≤ i.val ∧ i.val % 2 = a.val

lemma card_fin_eq {n : ℕ} {S : Finset (Fin n)} {T : Finset ℕ} (hT : ∀ i ∈ T, i < n)
    (h : ∀ i : Fin n, i ∈ S ↔ i.val ∈ T) : S.card = T.card :=
  card_bij (fun i _ => i.val) (fun i hi => (h i).mp hi) (fun _ _ _ _ e => Fin.ext e) fun i hi =>
    ⟨⟨i, hT i hi⟩, (h ⟨i, hT i hi⟩).mpr hi, rfl⟩

lemma card_mod (n r a : ℕ) (ha : a < r) :
    ((range n).filter fun i => i % r = a).card = n / r + if a < n % r then 1 else 0 := by
  have h := Nat.count_modEq_card n (by omega : 0 < r) a
  rw [Nat.mod_eq_of_lt ha, Nat.count_eq_card_filter_range] at h
  rw [← h]
  congr 1
  refine filter_congr fun i _ => ?_
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha]

lemma isHub_sharpG {n : ℕ} (hn : 3 ≤ n) :
    IsHub (sharpG n) (univ.filter fun i => i.val < 3) 3 2 := by
  refine ⟨?_, fun x hx y hy h => ?_, fun x hx => ?_, fun x hx y hy h => ?_⟩
  · rw [card_fin_eq (T := range 3) (fun i hi => by rw [mem_range] at hi; omega) (by simp),
      card_range]
  · simp only [mem_filter, mem_univ, true_and, sharpG, fromRel_adj] at hx hy h; omega
  · simp only [mem_filter, mem_univ, true_and, not_lt] at hx
    rw [filter_filter]
    rw [card_fin_eq (T := (range 3).erase (x.val % 3)) (fun i hi => by
        rw [mem_erase, mem_range] at hi; omega) (fun a => by
        simp only [mem_filter, mem_univ, true_and, mem_erase, mem_range, sharpG, fromRel_adj, Ne,
          Fin.ext_iff]
        omega), card_erase_of_mem (mem_range.mpr (Nat.mod_lt _ (by norm_num))), card_range]
  · simp only [mem_filter, mem_univ, true_and, sharpG, fromRel_adj] at hx hy h; omega

lemma isHub_sharpH {n : ℕ} (hn : 2 ≤ n) :
    IsHub (sharpH n) (univ.filter fun i => i.val < 2) 2 1 := by
  refine ⟨?_, fun x hx y hy h => ?_, fun x hx => ?_, fun x hx y hy h => ?_⟩
  · rw [card_fin_eq (T := range 2) (fun i hi => by rw [mem_range] at hi; omega) (by simp),
      card_range]
  · simp only [mem_filter, mem_univ, true_and, sharpH, fromRel_adj] at hx hy h; omega
  · simp only [mem_filter, mem_univ, true_and, not_lt] at hx
    rw [filter_filter]
    rw [card_fin_eq (T := {x.val % 2}) (fun i hi => by
        rw [mem_singleton] at hi; omega) (fun a => by
        simp only [mem_filter, mem_univ, true_and, mem_singleton, sharpH, fromRel_adj, Ne,
          Fin.ext_iff]
        omega), card_singleton]
  · simp only [mem_filter, mem_univ, true_and, sharpH, fromRel_adj] at hx hy h; omega

lemma degree_sharpG {n : ℕ} (hn : 3 ≤ n) (a : Fin n) (ha : a.val < 3) :
    (sharpG n).degree a + 2 + (n / 3 + if a.val < n % 3 then 1 else 0) = n := by
  have h1 : (sharpG n).degree a = ((range n).filter fun i => 3 ≤ i ∧ i % 3 ≠ a.val).card := by
    rw [← card_neighborFinset_eq_degree]
    refine card_fin_eq (fun i hi => mem_range.mp (mem_filter.mp hi).1) fun i => ?_
    rw [mem_neighborFinset]
    simp only [sharpG, fromRel_adj, mem_filter, mem_range, Ne, Fin.ext_iff]
    omega
  have h2 := card_mod n 3 a.val ha
  have h3 := card_filter_add_card_filter_not (s := range n) fun i => i % 3 = a.val
  have h4 : (range n).filter (fun i => ¬ i % 3 = a.val) =
      ((range n).filter fun i => 3 ≤ i ∧ i % 3 ≠ a.val) ∪ (range 3).erase a.val := by
    ext i; simp only [mem_filter, mem_range, mem_union, mem_erase]; omega
  have h5 : Disjoint ((range n).filter fun i => 3 ≤ i ∧ i % 3 ≠ a.val) ((range 3).erase a.val) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [mem_filter, mem_range, mem_erase] at hi hi'
    omega
  rw [h4, card_union_of_disjoint h5, card_erase_of_mem (mem_range.mpr ha), card_range, card_range]
    at h3
  omega

lemma degree_sharpH {n : ℕ} (a : Fin n) (ha : a.val < 2) :
    (sharpH n).degree a + 1 = n / 2 + if a.val < n % 2 then 1 else 0 := by
  have h1 : (sharpH n).degree a = (((range n).filter fun i => i % 2 = a.val).erase a.val).card := by
    rw [← card_neighborFinset_eq_degree]
    refine card_fin_eq (fun i hi => mem_range.mp (mem_filter.mp (mem_of_mem_erase hi)).1)
      fun i => ?_
    rw [mem_neighborFinset]
    simp only [sharpH, fromRel_adj, mem_erase, mem_filter, mem_range, Ne,
      Fin.ext_iff]
    omega
  have h2 : a.val ∈ (range n).filter fun i => i % 2 = a.val :=
    mem_filter.mpr ⟨mem_range.mpr a.2, Nat.mod_eq_of_lt ha⟩
  rw [h1, card_erase_add_one h2, card_mod n 2 a.val ha]

/-- Outside the centers the degrees are at most the number of centers. -/
lemma IsHub.degree_out {C : Finset α} {c j : ℕ} (h : IsHub G C c j) {x : α} (hx : x ∉ C) :
    G.degree x = j := by
  rw [← h.reg x hx, ← card_neighborFinset_eq_degree]
  congr 1; ext y
  simp only [mem_neighborFinset, mem_filter]
  exact ⟨fun h' => ⟨by_contra fun hy => h.out x hx y hy h', h'⟩, fun h' => h'.2⟩

/-- **Sharpness of the size theorem.** For `γ ≤ 1/3` and all large `n`, some pair with maximum
degrees at most `(1 - γ) n` and exactly `3n - 8` edges in total does not pack. -/
theorem size_theorem_sharp {γ : ℝ} (h1 : γ ≤ 1 / 3) (n : ℕ) (hn : 30 ≤ n) :
    ∃ G H : SimpleGraph (Fin n), ((max G.maxDegree H.maxDegree : ℕ) : ℝ) ≤ (1 - γ) * n ∧
      G.edgeFinset.card + H.edgeFinset.card + 8 = 3 * n ∧ SizeExc G H ∧ ¬ Packs G H := by
  have hE : SizeExc (sharpG n) (sharpH n) := by
    refine ⟨_, _, isHub_sharpG (by omega), isHub_sharpH (by omega), fun a ha b hb => ?_⟩
    have ha' := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp hb).2
    have h1 := degree_sharpG (by omega) a ha'
    have h2 := degree_sharpH b hb'
    rw [Fintype.card_fin]
    split_ifs at h1 h2 <;> omega
  refine ⟨sharpG n, sharpH n, ?_, ?_, hE, not_packs_of_sizeExc hE⟩
  · have hle : 3 * max (sharpG n).maxDegree (sharpH n).maxDegree ≤ 2 * n := by
      have h2 : (sharpG n).maxDegree ≤ 2 * n / 3 := maxDegree_le_of_forall_degree_le _ _ fun x => by
        by_cases hx : x.val < 3
        · have h1 := degree_sharpG (by omega) x hx
          split_ifs at h1 <;> omega
        · have := (isHub_sharpG (n := n) (by omega)).degree_out (x := x) (by simpa using hx)
          omega
      have h3 : (sharpH n).maxDegree ≤ 2 * n / 3 := maxDegree_le_of_forall_degree_le _ _ fun x => by
        by_cases hx : x.val < 2
        · have h1 := degree_sharpH x hx
          split_ifs at h1 <;> omega
        · have := (isHub_sharpH (n := n) (by omega)).degree_out (x := x) (by simpa using hx)
          omega
      omega
    have h4 : (3 * (max (sharpG n).maxDegree (sharpH n).maxDegree : ℕ) : ℝ) ≤ 2 * n := by
      exact_mod_cast hle
    have h5 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  · have := hE.card_edges rfl
    rwa [Fintype.card_fin] at this

/-! ## Stars with cliques -/

/-- `G` is the disjoint union of a star with `n - s` leaves and of cliques of order `q` on the
other `s - 1` vertices, where `n` is the order of `G`. -/
def StarCliques {α : Type*} [Fintype α] (G : SimpleGraph α) (s q : ℕ) : Prop :=
  ∃ v, G.degree v + s = Fintype.card α ∧ StarCl G v q

/-- An independent set in a union of cliques of order `q` meets each clique at most once. -/
lemma CliqueUnion.card_indep {T I : Finset α} {q : ℕ} (h : CliqueUnion G T q) (hI : I ⊆ T)
    (hi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : I.card * q ≤ T.card := by
  have h1 : (I.biUnion fun x => insert x (T.filter fun y => G.Adj x y)).card = I.card * q := by
    rw [card_biUnion, sum_congr rfl fun x hx => (by
      rw [card_insert_of_notMem (by simp)]; exact h.deg x (hI hx) :
        (insert x (T.filter fun y => G.Adj x y)).card = q), sum_const, smul_eq_mul]
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw hw'
    rcases mem_insert.mp hw with rfl | hw <;> rcases mem_insert.mp hw' with e | hw'
    · exact hxy e
    · exact hi _ hy _ hx (mem_filter.mp hw').2
    · rw [e] at hw; exact hi _ hx _ hy (mem_filter.mp hw).2
    · obtain ⟨w1, w2⟩ := mem_filter.mp hw
      exact hi _ hx _ hy (h.trans x (hI hx) w w1 y (hI hy) w2 (mem_filter.mp hw').2.symm hxy)
  rw [← h1]
  refine card_le_card (biUnion_subset.mpr fun x hx => insert_subset (hI hx) (filter_subset _ _))

/-- In a packing of two such graphs a center is not matched into a clique. -/
lemma center_not_clique {s m : ℕ} (hs : s = m ^ 2) (hm : 1 ≤ m) {v : α} {w : β} (f : α ≃ β)
    (hf : ∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y)) (hv : G.degree v + s = Fintype.card α)
    (gv : StarCl G v (m + 1)) (gw : StarCl H w (m + 1)) : f v ∉ nonN H w := by
  intro hmem
  set J := (nonN H w).filter fun y => H.Adj (f v) y with hJ
  have cJ : J.card = m := Nat.succ_injective (gw.cliques.deg _ hmem)
  set I := J.map f.symm.toEmbedding with hI
  have memI : ∀ x ∈ I, f x ∈ nonN H w ∧ H.Adj (f v) (f x) := fun x hx => by
    rw [hI, mem_map_equiv, Equiv.symm_symm] at hx
    exact mem_filter.mp hx
  have h1 : I ⊆ nonN G v := fun x hx => by
    obtain ⟨-, h2⟩ := memI x hx
    exact mem_nonN.mpr ⟨fun e => H.irrefl (e ▸ h2), fun h => hf _ _ h h2⟩
  have h2 : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy hxy => by
    obtain ⟨a1, a2⟩ := memI x hx
    obtain ⟨b1, b2⟩ := memI y hy
    exact hf _ _ hxy (gw.cliques.trans _ a1 _ hmem _ b1 a2.symm b2 (f.injective.ne hxy.ne))
  have h3 := gv.cliques.card_indep h1 h2
  have h4 := card_nonN G v
  rw [hI, card_map, cJ] at h3
  have : (nonN G v).card + 1 = m * m := by rw [← pow_two, ← hs]; omega
  nlinarith

/-- **Żak's examples do not pack.** -/
theorem not_packs_starCliques {s m : ℕ} (hs : s = m ^ 2) (hm : 1 ≤ m)
    (hn : 2 * s ≤ Fintype.card α) (hG : StarCliques G s (m + 1)) (hH : StarCliques H s (m + 1)) :
    ¬ Packs G H := by
  rintro ⟨f, hf⟩
  obtain ⟨v, hv, gv⟩ := hG
  obtain ⟨w, hw, gw⟩ := hH
  have hc : Fintype.card α = Fintype.card β := Fintype.card_congr f
  have k1 := center_not_clique hs hm f hf hv gv gw
  have k2 := center_not_clique hs hm f.symm
    (fun x y h h' => hf _ _ h' (by simpa using h)) hw gw gv
  have hvw : f v ≠ w := fun e => by
    have h1 := degree_add_le_of_match hf v
    rw [e] at h1
    omega
  have hs1 : 1 ≤ s := by rw [hs]; exact Nat.pos_of_ne_zero (by positivity)
  have a1 : H.Adj w (f v) := by
    by_contra h; exact k1 (mem_nonN.mpr ⟨hvw, h⟩)
  have a2 : G.Adj v (f.symm w) := by
    by_contra h
    exact k2 (mem_nonN.mpr ⟨fun e => hvw (by rw [← e, f.apply_symm_apply]), h⟩)
  exact hf _ _ a2 (by rw [f.apply_symm_apply]; exact a1.symm)

/-- The number of edges of a star with cliques. -/
lemma StarCliques.card_edges {s q : ℕ} (h : StarCliques G s q) (hq : 1 ≤ q) (hs : 1 ≤ s) :
    2 * G.edgeFinset.card + 2 * s = 2 * Fintype.card α + (s - 1) * (q - 1) := by
  obtain ⟨v, hv, h1, h2⟩ := h
  have h3 := sum_split G v fun x => G.degree x
  have h4 : ∑ x ∈ G.neighborFinset v, G.degree x = G.degree v := by
    rw [← card_neighborFinset_eq_degree G v, card_eq_sum_ones]
    refine sum_congr rfl fun x hx => ?_
    rw [mem_neighborFinset] at hx
    rw [← card_neighborFinset_eq_degree]
    exact card_eq_one.mpr ⟨v, by
      ext y; rw [mem_neighborFinset, mem_singleton]
      exact ⟨h1 x hx y, fun e => e ▸ hx.symm⟩⟩
  have h5 : ∑ x ∈ nonN G v, G.degree x = (s - 1) * (q - 1) := by
    have h6 := card_nonN G v
    rw [sum_congr rfl fun x hx => (by
      have := h2.deg x hx; rw [dIn_nonN h1 hx] at this; omega : G.degree x = q - 1), sum_const,
      smul_eq_mul]
    congr 1; omega
  rw [G.sum_degrees_eq_twice_card_edges, h4, h5] at h3
  omega

/-- Such graphs exist: `k` cliques of order `q` beside a star, on `n ≥ k q + 1` vertices. -/
lemma exists_starCliques {k q n : ℕ} (hq : 0 < q) (hn : k * q + 1 ≤ n) :
    ∃ G : SimpleGraph (Fin n), StarCliques G (k * q + 1) q := by
  obtain ⟨G, hadj⟩ : ∃ G : SimpleGraph (Fin n), ∀ a b : Fin n, G.Adj a b ↔ a.val ≠ b.val ∧
      ((a.val = 0 ∧ k * q < b.val) ∨ (b.val = 0 ∧ k * q < a.val) ∨
        (0 < a.val ∧ a.val ≤ k * q ∧ 0 < b.val ∧ b.val ≤ k * q ∧
          (a.val - 1) / q = (b.val - 1) / q)) := by
    refine ⟨SimpleGraph.fromRel fun a b => (a.val = 0 ∧ k * q < b.val) ∨
      (0 < a.val ∧ a.val ≤ k * q ∧ 0 < b.val ∧ b.val ≤ k * q ∧
        (a.val - 1) / q = (b.val - 1) / q), fun a b => ?_⟩
    simp only [fromRel_adj, Ne, Fin.ext_iff]
    constructor
    · rintro ⟨h1, (h2 | h2) | (h2 | h2)⟩
      exacts [⟨h1, Or.inl h2⟩, ⟨h1, Or.inr (Or.inr h2)⟩, ⟨h1, Or.inr (Or.inl h2)⟩,
        ⟨h1, Or.inr (Or.inr ⟨h2.2.2.1, h2.2.2.2.1, h2.1, h2.2.1, h2.2.2.2.2.symm⟩)⟩]
    · rintro ⟨h1, h2 | h2 | h2⟩
      exacts [⟨h1, Or.inl (Or.inl h2)⟩, ⟨h1, Or.inr (Or.inl h2)⟩, ⟨h1, Or.inl (Or.inr h2)⟩]
  have hv : ∀ b, G.Adj ⟨0, by omega⟩ b ↔ k * q < b.val := fun b => by
    rw [hadj]
    constructor
    · rintro ⟨-, h | h | h⟩
      exacts [h.2, absurd h.2 (Nat.not_lt_zero _), absurd h.1 (lt_irrefl _)]
    · intro h
      exact ⟨(Nat.zero_lt_of_lt h).ne, Or.inl ⟨rfl, h⟩⟩
  have hS : ∀ b, b ∈ nonN G ⟨0, by omega⟩ ↔ 0 < b.val ∧ b.val ≤ k * q := fun b => by
    rw [mem_nonN, hv, Ne, Fin.ext_iff]; simp only; omega
  refine ⟨G, ⟨0, by omega⟩, ?_, fun x hx y hy => ?_, fun x hx => ?_, ?_⟩
  · have h1 : G.degree ⟨0, by omega⟩ = (Ioo (k * q) n).card := by
      rw [← card_neighborFinset_eq_degree]
      refine card_fin_eq (fun i hi => (mem_Ioo.mp hi).2) fun i => ?_
      rw [mem_neighborFinset, hv, mem_Ioo]
      exact ⟨fun h => ⟨h, i.2⟩, fun h => h.1⟩
    rw [h1, Nat.card_Ioo, Fintype.card_fin]; omega
  · rw [hv] at hx
    rw [hadj] at hy
    rw [Fin.ext_iff]; simp only; omega
  · rw [hS] at hx
    set c := (x.val - 1) / q with hc
    have hck : c < k := (Nat.div_lt_iff_lt_mul hq).mpr (by omega)
    have hc1 : (c + 1) * q ≤ k * q := Nat.mul_le_mul_right _ hck
    have mem : ∀ i, 0 < i → ((i - 1) / q = c ↔ c * q < i ∧ i ≤ (c + 1) * q) := fun i hi => by
      rw [Nat.div_eq_iff hq, add_mul]; omega
    have hx' := (mem x.val hx.1).mp rfl
    have h1 : dIn G (nonN G ⟨0, by omega⟩) x = ((Ioc (c * q) ((c + 1) * q)).erase x.val).card := by
      refine card_fin_eq (fun i hi => ?_) fun i => ?_
      · have := (mem_Ioc.mp (mem_of_mem_erase hi)).2; omega
      · rw [mem_filter, hS, hadj, mem_erase, mem_Ioc]
        constructor
        · rintro ⟨h1, h2, h3 | h3 | h3⟩
          · omega
          · omega
          · exact ⟨h2.symm, (mem i.val h1.1).mp h3.2.2.2.2.symm⟩
        · rintro ⟨h1, h2⟩
          have h3 : 0 < i.val := by omega
          exact ⟨⟨h3, by omega⟩, h1.symm, Or.inr (Or.inr ⟨hx.1, hx.2, h3, by omega,
            ((mem i.val h3).mpr h2).symm⟩)⟩
    rw [h1, card_erase_add_one (mem_Ioc.mpr hx'), Nat.card_Ioc, add_mul, one_mul,
      Nat.add_sub_cancel_left]
  · intro x hx y hy z hz hxy hyz hxz
    rw [hS] at hx hy hz
    rw [hadj] at hxy hyz ⊢
    refine ⟨fun e => hxz (Fin.ext e), Or.inr (Or.inr ⟨hx.1, hx.2, hz.1, hz.2, ?_⟩)⟩
    rcases hxy with ⟨-, h | h | h⟩
    · omega
    · omega
    · rcases hyz with ⟨-, h' | h' | h'⟩
      · omega
      · omega
      · exact h.2.2.2.2.trans h'.2.2.2.2

/-! ## The mixed theorem -/

lemma exists_max {α : Type*} [Fintype α] (G : SimpleGraph α) (h : 0 < Fintype.card α) :
    ∃ v, G.degree v = G.maxDegree := by
  have : Nonempty α := Fintype.card_pos_iff.mp h
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  exact ⟨v, hv.symm⟩

/-- `near` in terms of the maximum degree, with the sides in either order. -/
lemma near_max {n s : ℕ} (cα : Fintype.card α = n) (cβ : Fintype.card β = n) (hs2 : 2 ≤ s)
    (hsn : 5000 * s ≤ n) (hM : max G.maxDegree H.maxDegree + s = n)
    (he : G.edgeFinset.card + H.edgeFinset.card + 6 ≤ 2 * n + s ∨
      (s = 2 ∧ G.edgeFinset.card + H.edgeFinset.card + 3 ≤ 2 * n))
    (hno : ¬ Packs G H) : StarCliques G 4 3 ∧ StarCliques H 4 3 := by
  have dG := G.degree_le_maxDegree
  have dH := H.degree_le_maxDegree
  rcases le_total H.maxDegree G.maxDegree with h | h
  · rw [max_eq_left h] at hM
    obtain ⟨v, hv⟩ := exists_max G (by omega)
    obtain ⟨rfl, h1, y, h2, h3⟩ := near (G := G) (H := H) (v := v) (s := s) (by omega) hs2
      (by omega) (by omega) (fun y => by have := dH y; omega) (by rw [cα]; exact he) hno
    exact ⟨⟨v, by omega, h1⟩, y, by omega, h3⟩
  · rw [max_eq_right h] at hM
    obtain ⟨v, hv⟩ := exists_max H (by omega)
    obtain ⟨rfl, h1, y, h2, h3⟩ := near (G := H) (H := G) (v := v) (s := s) (by omega) hs2
      (by omega) (by omega) (fun y => by have := dG y; omega)
      (by rw [cβ, add_comm H.edgeFinset.card]; exact he) (fun h => hno h.symm)
    exact ⟨⟨y, by omega, h3⟩, v, by omega, h1⟩

lemma edges_le_max (G : SimpleGraph α) : 2 * G.edgeFinset.card ≤ Fintype.card α * G.maxDegree := by
  rw [← G.sum_degrees_eq_twice_card_edges, ← card_univ, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun x _ => G.degree_le_maxDegree x

/-- **Mixed theorem.** For all large `n`, two graphs of order `n` whose larger maximum degree `M`
satisfies `M ≤ n - 2` and `e(G) + e(H) + M ≤ 3n - 6` fail to pack exactly when each of them is the
disjoint union of a triangle and a star on `n - 3` vertices. -/
theorem mixed_theorem :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      max G.maxDegree H.maxDegree + 2 ≤ n →
      G.edgeFinset.card + H.edgeFinset.card + max G.maxDegree H.maxDegree + 6 ≤ 3 * n →
      (¬ Packs G H ↔ StarCliques G 4 3 ∧ StarCliques H 4 3) := by
  obtain ⟨N, hN⟩ := size_theorem_suffices.{u, v} (γ := 1 / 5000) (by norm_num) (by norm_num)
  refine ⟨max N 20, fun α β _ _ G H n hn cα cβ hM he => ⟨fun hno => ?_, fun h => ?_⟩⟩
  · have hn1 := (le_max_left _ _).trans hn
    have hn2 := (le_max_right _ _).trans hn
    by_cases hs : 5000 * (n - max G.maxDegree H.maxDegree) ≤ n
    · exact near_max cα cβ (s := n - max G.maxDegree H.maxDegree) (by omega) hs (by omega)
        (Or.inl (by omega)) hno
    · refine absurd (hN α β G H n hn1 cα cβ ?_ ?_) hno
      · have h1 : 5000 * max G.maxDegree H.maxDegree ≤ 4999 * n := by omega
        have h2 := (Nat.cast_le (α := ℝ)).mpr h1
        push_cast at h2 ⊢
        linarith
      · by_cases h3 : 3 ≤ max G.maxDegree H.maxDegree
        · omega
        · have h4 : max G.maxDegree H.maxDegree ≤ 2 := by omega
          have a1 := edges_le_max G
          have a2 := edges_le_max H
          have b1 : Fintype.card α * G.maxDegree ≤ n * 2 := by
            rw [cα]; exact Nat.mul_le_mul_left _ ((le_max_left _ _).trans h4)
          have b2 : Fintype.card β * H.maxDegree ≤ n * 2 := by
            rw [cβ]; exact Nat.mul_le_mul_left _ ((le_max_right _ _).trans h4)
          omega
  · have hn2 := (le_max_right _ _).trans hn
    exact not_packs_starCliques (s := 4) (m := 2) (by norm_num) (by norm_num) (by omega) h.1 h.2

lemma triangle_star_card {n : ℕ} (hn : 8 ≤ n) (cα : Fintype.card α = n)
    (hG : StarCliques G 4 3) : G.edgeFinset.card + 1 = n ∧ G.maxDegree + 4 = n := by
  have h1 := hG.card_edges (by norm_num) (by norm_num)
  obtain ⟨v, hv, h2, h3⟩ := hG
  refine ⟨by omega, ?_⟩
  have h4 : G.maxDegree ≤ n - 4 := maxDegree_le_of_forall_degree_le _ _ fun x => by
    by_cases hx : x = v
    · subst hx; omega
    · by_cases hx' : G.Adj v x
      · have : G.degree x ≤ 1 := by
          rw [← card_neighborFinset_eq_degree]
          exact card_le_one.mpr fun a ha b hb => by
            rw [mem_neighborFinset] at ha hb
            rw [h2 x hx' a ha, h2 x hx' b hb]
        omega
      · have hm : x ∈ nonN G v := mem_nonN.mpr ⟨hx, hx'⟩
        have := h3.deg x hm
        rw [dIn_nonN h2 hm] at this
        omega
  have := G.degree_le_maxDegree v
  omega

/-- The exceptional pairs of the mixed theorem have `n - 1` edges and maximum degree `n - 4` on
each side, so `e(G) + e(H) + M = 3n - 6`. -/
lemma mixed_exception_card {n : ℕ} (hn : 8 ≤ n) (cα : Fintype.card α = n)
    (cβ : Fintype.card β = n) (hG : StarCliques G 4 3) (hH : StarCliques H 4 3) :
    G.edgeFinset.card + 1 = n ∧ H.edgeFinset.card + 1 = n ∧
      max G.maxDegree H.maxDegree + 4 = n := by
  have h1 := triangle_star_card hn cα hG
  have h2 := triangle_star_card hn cβ hH
  exact ⟨h1.1, h2.1, by omega⟩

/-- **The large-order form of Żak's conjecture.** For all large `n` the bound `3n - 7` suffices. -/
theorem zak_large_order :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      max G.maxDegree H.maxDegree + 2 ≤ n →
      G.edgeFinset.card + H.edgeFinset.card + max G.maxDegree H.maxDegree + 7 ≤ 3 * n →
      Packs G H := by
  obtain ⟨N, hN⟩ := mixed_theorem.{u, v}
  refine ⟨max N 8, fun α β _ _ G H n hn cα cβ hM he => ?_⟩
  by_contra hno
  obtain ⟨h1, h2⟩ := (hN α β G H n ((le_max_left _ _).trans hn) cα cβ hM (by omega)).mp hno
  have := mixed_exception_card ((le_max_right _ _).trans hn) cα cβ h1 h2
  omega

/-- The bound `3n - 7` cannot be raised at any order `n ≥ 8`. -/
theorem mixed_sharp {n : ℕ} (hn : 8 ≤ n) :
    ∃ G H : SimpleGraph (Fin n), max G.maxDegree H.maxDegree + 2 ≤ n ∧
      G.edgeFinset.card + H.edgeFinset.card + max G.maxDegree H.maxDegree + 6 = 3 * n ∧
      ¬ Packs G H := by
  obtain ⟨G, hG⟩ := exists_starCliques (k := 1) (q := 3) (n := n) (by norm_num) (by omega)
  have h := mixed_exception_card hn (Fintype.card_fin n) (Fintype.card_fin n) hG hG
  refine ⟨G, G, by omega, by omega, not_packs_starCliques (s := 4) (m := 2) (by norm_num)
    (by norm_num) (by rw [Fintype.card_fin]; omega) hG hG⟩

/-- The Bollobás–Eldridge size bound for large orders: maximum degrees at most `n - 2` and at most
`2n - 3` edges in total suffice. -/
theorem bollobas_eldridge_large :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      max G.maxDegree H.maxDegree + 2 ≤ n →
      G.edgeFinset.card + H.edgeFinset.card + 3 ≤ 2 * n → Packs G H := by
  obtain ⟨N, hN⟩ := size_theorem_suffices.{u, v} (γ := 1 / 5000) (by norm_num) (by norm_num)
  refine ⟨max N 20, fun α β _ _ G H n hn cα cβ hM he => ?_⟩
  have hn1 := (le_max_left _ _).trans hn
  have hn2 := (le_max_right _ _).trans hn
  by_contra hno
  by_cases hs : 5000 * (n - max G.maxDegree H.maxDegree) ≤ n
  · obtain ⟨h1, h2⟩ := near_max cα cβ (s := n - max G.maxDegree H.maxDegree) (by omega) hs
      (by omega) (by omega) hno
    have := mixed_exception_card (by omega) cα cβ h1 h2
    omega
  · refine hno (hN α β G H n hn1 cα cβ ?_ (by omega))
    have h1 : 5000 * max G.maxDegree H.maxDegree ≤ 4999 * n := by omega
    have h2 := (Nat.cast_le (α := ℝ)).mpr h1
    push_cast at h2 ⊢
    linarith

end

end ZakGraphPacking
