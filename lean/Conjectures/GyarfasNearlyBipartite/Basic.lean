import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Nearly bipartite graphs: definitions and the two forbidden configurations

A graph is nearly bipartite when every set of `2 t` vertices contains `t` pairwise nonadjacent
vertices. This file proves that such a graph has neither two vertex-disjoint odd cycles nor a
totally odd subdivision of the complete graph on four vertices.
-/

namespace GyarfasNearlyBipartite

open SimpleGraph Finset

variable {V : Type*} {G : SimpleGraph V}

/-- Every set of `2 t` vertices contains an independent set of `t` vertices, for every `t`. -/
def NearlyBipartite (G : SimpleGraph V) : Prop :=
  ∀ t : ℕ, ∀ S : Finset V, S.card = 2 * t →
    ∃ I : Finset V, I ⊆ S ∧ I.card = t ∧ G.IsIndepSet (I : Set V)

/-- Deleting the vertex set `D` leaves a bipartite graph. -/
def BipartiteOff (G : SimpleGraph V) (D : Finset V) : Prop :=
  (G.induce {v | v ∉ D}).IsBipartite

/-- At most `k` vertices can be deleted so that the remaining graph is bipartite. -/
def DeletableTo (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ D : Finset V, D.card ≤ k ∧ BipartiteOff G D

/-- A subdivision of the complete graph on four vertices all six of whose branch paths have odd
length. Here `b` lists the branch vertices and `p i j`, for `i < j`, are the branch paths. Two
different paths meet only in branch vertices, and a path contains no branch vertex except its
two ends. -/
def HasTotallyOddK4 (G : SimpleGraph V) : Prop :=
  ∃ (b : Fin 4 → V) (p : ∀ i j : Fin 4, G.Walk (b i) (b j)), Function.Injective b ∧
    ∀ i j, i < j → (p i j).IsPath ∧ Odd (p i j).length ∧
      (∀ m, b m ∈ (p i j).support → m = i ∨ m = j) ∧
      ∀ k l, k < l → (i, j) ≠ (k, l) →
        ∀ x, x ∈ (p i j).support → x ∈ (p k l).support → ∃ m, x = b m

/-- The same property in terms of a colouring by bits. -/
theorem bipartiteOff_iff {D : Finset V} :
    BipartiteOff G D ↔ ∃ c : V → ZMod 2, ∀ u v, u ∉ D → v ∉ D → G.Adj u v → c u ≠ c v := by
  classical
  constructor
  · rintro ⟨c⟩
    refine ⟨fun v => if h : v ∉ D then ((c ⟨v, h⟩).val : ZMod 2) else 0, fun u v hu hv huv => ?_⟩
    have h1 := c.valid (show (G.induce {v | v ∉ D}).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
    have h2 : ∀ a b : Fin 2, a ≠ b → ((a.val : ZMod 2) ≠ b.val) := by decide
    beta_reduce
    split_ifs
    exact h2 _ _ h1
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun v => c v.1) fun {u v} huv => hc _ _ u.2 v.2 (by simpa using huv)⟩

/-- The condition on sets of even size is the floor-half condition on all sets. -/
theorem nearlyBipartite_iff : NearlyBipartite G ↔
    ∀ S : Finset V, ∃ I : Finset V, I ⊆ S ∧ S.card / 2 ≤ I.card ∧ G.IsIndepSet (I : Set V) := by
  constructor
  · intro h S
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (s := S) (n := 2 * (S.card / 2)) (by omega)
    obtain ⟨I, h1, h2, h3⟩ := h _ T hc
    exact ⟨I, h1.trans hT, h2.ge, h3⟩
  · intro h t S hS
    obtain ⟨I, h1, h2, h3⟩ := h S
    obtain ⟨T, hT, hc⟩ := Finset.exists_subset_card_eq (s := I) (n := t) (by omega)
    exact ⟨T, hT.trans h1, hc, h3.mono (by exact_mod_cast hT)⟩

section Lists

variable [DecidableEq V]

theorem count_even {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ∀ (k : ℕ) (l : List V), l.length = 2 * k → l.IsChain G.Adj → l.countP (· ∈ I) ≤ k := by
  intro k
  induction k with
  | zero => intro l hl _; simp [List.length_eq_zero_iff.1 hl]
  | succ k ih =>
    intro l hl hc
    match l, hl, hc with
    | x :: y :: l, hl, hc =>
      have h1 := ih l (by simp at hl; omega) (hc.tail.tail)
      have hxy : G.Adj x y := by
        rw [List.isChain_cons_cons] at hc; exact hc.1
      have : ¬ (x ∈ I ∧ y ∈ I) := fun h => hI (by exact_mod_cast h.1) (by exact_mod_cast h.2)
        hxy.ne hxy
      simp only [List.countP_cons, decide_eq_true_eq]
      split_ifs <;> first | omega | tauto

theorem count_eq {I : Finset V} {l : List V} (h : l.Nodup) :
    (I ∩ l.toFinset).card = l.countP (· ∈ I) := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (h.filter _)]
  congr 1
  ext x
  simp [and_comm]

end Lists

/-- An odd closed walk contains an odd cycle on some of its vertices. -/
theorem exists_odd_cycle {u : V} (w : G.Walk u u) (hw : Odd w.length) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ Odd c.length ∧ ∀ x ∈ c.support, x ∈ w.support := by
  induction hn : w.length using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    have hodd : Odd n := hn ▸ hw
    have h1 : n ≠ 1 := by
      rintro rfl
      exact G.loopless.irrefl _ (Walk.adj_of_length_eq_one hn)
    have h0 : n ≠ 0 := by rintro rfl; exact Nat.not_odd_zero hodd
    have h2 : n ≠ 2 := by rintro rfl; exact Nat.not_odd_iff_even.2 even_two hodd
    by_cases hinj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → w.getVert i = w.getVert j → i = j
    · refine ⟨u, w, ?_, hw, fun _ h => h⟩
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨?_, by omega⟩
      rw [Walk.isPath_iff_injective_get_support]
      have hnn : ¬w.Nil := by
        rw [← Walk.length_eq_zero_iff]
        omega
      intro a b hab
      have hlen : w.tail.length + 1 = n := by rw [Walk.length_tail_add_one hnn, hn]
      have ha : a.val < w.tail.length + 1 := a.isLt.trans_eq (Walk.length_support _)
      have hb : b.val < w.tail.length + 1 := b.isLt.trans_eq (Walk.length_support _)
      simp only [List.get_eq_getElem, Walk.support_getElem_eq_getVert, Walk.getVert_tail] at hab
      have := hinj (a.val + 1) (b.val + 1) (by omega) (by omega) (by omega) (by omega) hab
      exact Fin.ext (by omega)
    · have : ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ w.getVert i = w.getVert j := by
        push Not at hinj
        obtain ⟨i, j, hi, hin, hj, hjn, hij, hne⟩ := hinj
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact ⟨i, j, hi, hlt, hjn, hij⟩
        · exact ⟨j, i, hj, hlt, hin, hij.symm⟩
      obtain ⟨i, j, hi, hij, hjn, he⟩ := this
      have hend : (w.drop i).getVert (j - i) = w.getVert i := by
        rw [Walk.drop_getVert, he]
        congr 1
        omega
      let w1 : G.Walk (w.getVert i) (w.getVert i) := ((w.drop i).take (j - i)).copy rfl hend
      let w2 : G.Walk u u := (w.take i).append ((w.drop j).copy he.symm rfl)
      have l1 : w1.length = j - i := by
        simp only [w1, Walk.length_copy, Walk.take_length, Walk.drop_length]
        omega
      have l2 : w2.length = n - (j - i) := by
        simp only [w2, Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length]
        omega
      have s1 : ∀ x ∈ w1.support, x ∈ w.support := by
        intro x hx
        simp only [w1, Walk.support_copy] at hx
        exact (Walk.isSubwalk_drop w i).support_subset
          ((Walk.isSubwalk_take (w.drop i) (j - i)).support_subset hx)
      have s2 : ∀ x ∈ w2.support, x ∈ w.support := by
        intro x hx
        simp only [w2, Walk.mem_support_append_iff, Walk.support_copy] at hx
        rcases hx with hx | hx
        · exact (Walk.isSubwalk_take w i).support_subset hx
        · exact (Walk.isSubwalk_drop w j).support_subset hx
      rcases Nat.even_or_odd (j - i) with heven | hodd'
      · have hodd2 : Odd (n - (j - i)) := Nat.Odd.sub_even (by omega) hodd heven
        obtain ⟨v, c, hc, hco, hcl⟩ := ih _ (by omega) w2 (l2 ▸ hodd2) l2
        exact ⟨v, c, hc, hco, fun x hx => s2 x (hcl x hx)⟩
      · obtain ⟨v, c, hc, hco, hcl⟩ := ih _ (by omega) w1 (l1 ▸ hodd') l1
        exact ⟨v, c, hc, hco, fun x hx => s1 x (hcl x hx)⟩

section Cycles

variable [DecidableEq V]

theorem cycle_count {u : V} {c : G.Walk u u} (hc : c.IsCycle) (ho : Odd c.length) :
    c.support.toFinset.card = c.length ∧
    ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      2 * (I ∩ c.support.toFinset).card + 1 ≤ c.length := by
  have hs : c.support.toFinset = c.support.tail.toFinset := by
    ext x
    rw [List.mem_toFinset, List.mem_toFinset, Walk.mem_support_iff]
    constructor
    · rintro (rfl | h)
      · exact Walk.end_mem_tail_support hc.not_nil
      · exact h
    · exact Or.inr
  have hl : c.support.tail.length = c.length := by simp
  have hnd := hc.support_nodup
  have hch : c.support.tail.IsChain G.Adj := c.isChain_adj_support.tail
  have hlast : c.support.tail.getLast? = some u := by
    have h1 : c.support.getLast? = some u := by
      rw [List.getLast?_eq_some_getLast c.support_ne_nil, c.getLast_support]
    rw [← Walk.cons_tail_support] at h1
    cases h : c.support.tail with
    | nil => simp [h] at hl; have := hc.three_le_length; omega
    | cons a t => rw [h] at h1; simpa using h1
  have hhead : ∀ x ∈ c.support.tail.head?, G.Adj u x := by
    intro x hx
    have := c.isChain_adj_support
    rw [← Walk.cons_tail_support] at this
    exact (List.isChain_cons.1 this).1 x hx
  rw [hs]
  refine ⟨by rw [List.toFinset_card_of_nodup hnd, hl], fun I hI => ?_⟩
  rw [count_eq hnd, ← hl]
  rw [← hl] at ho
  generalize c.support.tail = l at *
  obtain ⟨a, ha⟩ := ho
  obtain ⟨m, rfl⟩ : ∃ m, l = m ++ [u] := by
    have hne : l ≠ [] := by rintro rfl; simp at ha
    refine ⟨l.dropLast, ?_⟩
    rw [List.getLast?_eq_some_getLast hne] at hlast
    have := List.dropLast_append_getLast hne
    rw [← this]; simp_all
  simp only [List.length_append, List.length_singleton] at ha ⊢
  have hm := count_even hI a m (by omega) (List.isChain_append.1 hch).1
  rw [List.countP_append]
  by_cases hu : u ∈ I
  · match m, ha, hm, hhead, hch with
    | [], _, _, h, _ => exact absurd (h u (by simp)) (G.loopless.irrefl u)
    | x :: m', ha, _, hhead, hch =>
      have hxu : G.Adj u x := hhead x (by simp)
      have hx : x ∉ I := fun h => hI (by exact_mod_cast hu) (by exact_mod_cast h) hxu.ne hxu
      have h2 := count_even hI a (m' ++ [u]) (by simp at ha ⊢; omega) (by
        have := hch.tail; simpa using this)
      rw [List.countP_append] at h2
      simp only [List.countP_cons, hx, List.length_cons] at *
      simp at *
      omega
  · simp [hu]; omega

/-- A nearly bipartite graph has no two vertex-disjoint odd cycles. -/
theorem NearlyBipartite.not_disjoint_odd_cycles (h : NearlyBipartite G) {u v : V}
    {c : G.Walk u u} {d : G.Walk v v} (hc : c.IsCycle) (hco : Odd c.length)
    (hd : d.IsCycle) (hdo : Odd d.length) : ∃ x, x ∈ c.support ∧ x ∈ d.support := by
  by_contra hcon
  push Not at hcon
  obtain ⟨c1, c2⟩ := cycle_count hc hco
  obtain ⟨d1, d2⟩ := cycle_count hd hdo
  have hdis : Disjoint c.support.toFinset d.support.toFinset := by
    rw [Finset.disjoint_left]; simpa using hcon
  obtain ⟨a, ha⟩ := hco
  obtain ⟨b, hb⟩ := hdo
  obtain ⟨I, hI, hIc, hInd⟩ := h (a + b + 1) (c.support.toFinset ∪ d.support.toFinset)
    (by rw [card_union_of_disjoint hdis]; omega)
  have h1 := c2 I hInd
  have h2 := d2 I hInd
  have h3 : I.card ≤ (I ∩ c.support.toFinset).card + (I ∩ d.support.toFinset).card := by
    calc I.card = (I ∩ (c.support.toFinset ∪ d.support.toFinset)).card := by
          rw [inter_eq_left.2 hI]
      _ ≤ _ := by rw [inter_union_distrib_left]; exact card_union_le _ _
  omega

/-- The vertices off one odd closed walk of a nearly bipartite graph span a bipartite graph. -/
theorem NearlyBipartite.bipartiteOff_support (h : NearlyBipartite G) {u : V}
    (w : G.Walk u u) (hw : Odd w.length) : BipartiteOff G w.support.toFinset := by
  unfold BipartiteOff IsBipartite
  rw [two_colorable_iff_forall_loop_even]
  intro v d
  by_contra hd
  rw [Nat.not_even_iff_odd] at hd
  obtain ⟨a, c, hc, hco, hcs⟩ := exists_odd_cycle w hw
  let f := (Embedding.induce (G := G) {v | v ∉ w.support.toFinset}).toHom
  obtain ⟨b, e, he, heo, hes⟩ := exists_odd_cycle (d.map f) (by rwa [Walk.length_map])
  obtain ⟨x, hx, hx'⟩ := h.not_disjoint_odd_cycles hc hco he heo
  have := hes x hx'
  rw [Walk.support_map, List.mem_map] at this
  obtain ⟨y, -, rfl⟩ := this
  exact y.2 (List.mem_toFinset.2 (hcs _ hx))

theorem path_count {u v : V} {p : G.Walk u v} (hp : p.IsPath) (ho : Odd p.length) :
    (p.support.toFinset \ {u, v}).card + 1 = p.length ∧
    ∀ I : Finset V, G.IsIndepSet (I : Set V) →
      2 * (I ∩ (p.support.toFinset \ {u, v})).card + 1 ≤ p.length ∧
      (u ∈ I → v ∈ I → 2 * (I ∩ (p.support.toFinset \ {u, v})).card + 3 ≤ p.length) := by
  obtain ⟨m, hm⟩ : ∃ m, p.support = u :: (m ++ [v]) := by
    have hne : p.support.tail ≠ [] := by
      intro h
      have : p.support.tail.length = p.length := by simp
      rw [h] at this
      simp at this
      rw [← this] at ho
      exact Nat.not_odd_zero ho
    refine ⟨p.support.tail.dropLast, ?_⟩
    have h1 : p.support.tail.getLast hne = v := by
      rw [List.getLast_tail]; exact p.getLast_support
    conv_lhs => rw [← Walk.cons_tail_support, ← List.dropLast_append_getLast hne, h1]
  have hnd := hp.support_nodup
  have hl : p.support.length = p.length + 1 := p.length_support
  have hch := p.isChain_adj_support
  rw [hm] at hnd hl hch
  have hset : p.support.toFinset \ {u, v} = m.toFinset := by
    ext x
    rw [hm]
    simp only [List.nodup_cons, List.nodup_append, List.mem_append, List.mem_singleton] at hnd
    simp only [mem_sdiff, List.mem_toFinset, List.mem_cons, List.mem_append, mem_insert,
      mem_singleton, List.not_mem_nil, or_false]
    constructor
    · tauto
    · intro hx
      refine ⟨by tauto, ?_⟩
      rintro (rfl | rfl)
      · exact hnd.1 (Or.inl hx)
      · exact hnd.2.2.2 _ hx _ rfl rfl
  simp only [List.length_cons, List.length_append, List.length_nil] at hl
  have hndm : m.Nodup := (List.nodup_append.1 (List.nodup_cons.1 hnd).2).1
  obtain ⟨a, ha⟩ := ho
  rw [hset]
  refine ⟨by rw [List.toFinset_card_of_nodup hndm]; omega, fun I hI => ?_⟩
  rw [count_eq hndm]
  have h1 := count_even hI a m (by omega) (List.isChain_append.1 hch.tail).1
  refine ⟨by omega, fun hu hv => ?_⟩
  have h2 := count_even hI (a + 1) _ (by simp; omega) hch
  simp [List.countP_append, hu, hv] at h2
  omega

theorem branch_bound : ∀ s : Fin 4 → Bool,
    (univ.filter fun i => s i = true).card ≤
      1 + ((univ.filter fun e : Fin 4 × Fin 4 => e.1 < e.2).filter
        fun e => s e.1 = true ∧ s e.2 = true).card := by decide

/-- A nearly bipartite graph has no totally odd subdivision of `K₄`. -/
theorem NearlyBipartite.not_hasTotallyOddK4 (h : NearlyBipartite G) : ¬HasTotallyOddK4 G := by
  rintro ⟨b, p, hb, hp⟩
  let E : Finset (Fin 4 × Fin 4) := univ.filter fun e => e.1 < e.2
  let F : Fin 4 × Fin 4 → Finset V := fun e => (p e.1 e.2).support.toFinset \ {b e.1, b e.2}
  have hE : ∀ e ∈ E, e.1 < e.2 := fun e he => (mem_filter.1 he).2
  have hFb : ∀ e ∈ E, ∀ m, b m ∉ F e := by
    intro e he m hm
    simp only [F, mem_sdiff, List.mem_toFinset, mem_insert, mem_singleton] at hm
    rcases (hp _ _ (hE e he)).2.2.1 m hm.1 with rfl | rfl <;> simp at hm
  have hdis : (E : Set (Fin 4 × Fin 4)).PairwiseDisjoint F := by
    intro e he f hf hef
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    have h1 := (mem_sdiff.1 hx).1
    have h2 := (mem_sdiff.1 hx').1
    rw [List.mem_toFinset] at h1 h2
    obtain ⟨m, rfl⟩ := (hp _ _ (hE e he)).2.2.2 _ _ (hE f hf) hef x h1 h2
    exact hFb e he m hx
  have hBdis : Disjoint (univ.image b) (E.biUnion F) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨m, -, rfl⟩ := mem_image.1 hx
    obtain ⟨e, he, h⟩ := mem_biUnion.1 hx'
    exact hFb e he m h
  have hodd : ∀ e ∈ E, ∃ k, (p e.1 e.2).length = 2 * k + 1 := fun e he => (hp _ _ (hE e he)).2.1
  have hcard : ∀ e ∈ E, (F e).card = 2 * ((F e).card / 2) := by
    intro e he
    obtain ⟨k, hk⟩ := hodd e he
    have := (path_count (hp _ _ (hE e he)).1 (hp _ _ (hE e he)).2.1).1
    change (F e).card + 1 = _ at this
    omega
  obtain ⟨I, hI, hIc, hInd⟩ := h (2 + ∑ e ∈ E, (F e).card / 2) (univ.image b ∪ E.biUnion F) (by
    rw [card_union_of_disjoint hBdis, card_image_of_injective _ hb, card_biUnion hdis,
      sum_congr rfl hcard, ← mul_sum]
    simp only [card_univ, Fintype.card_fin]
    ring)
  let s : Fin 4 → Bool := fun i => decide (b i ∈ I)
  have h1 : (I ∩ univ.image b).card = (univ.filter fun i => s i = true).card := by
    rw [← card_image_of_injective _ hb]
    congr 1
    ext x
    simp only [mem_inter, mem_image, mem_filter, mem_univ, true_and, s, decide_eq_true_eq]
    constructor
    · rintro ⟨hx, a, rfl⟩; exact ⟨a, hx, rfl⟩
    · rintro ⟨a, hx, rfl⟩; exact ⟨hx, a, rfl⟩
  have h2 : ∑ e ∈ E, (I ∩ F e).card + (E.filter fun e => s e.1 = true ∧ s e.2 = true).card ≤
      ∑ e ∈ E, (F e).card / 2 := by
    rw [card_filter, ← sum_add_distrib]
    refine sum_le_sum fun e he => ?_
    obtain ⟨k, hk⟩ := hodd e he
    obtain ⟨q1, q2⟩ := path_count (hp _ _ (hE e he)).1 (hp _ _ (hE e he)).2.1
    obtain ⟨q3, q4⟩ := q2 I hInd
    change (F e).card + 1 = _ at q1
    change 2 * (I ∩ F e).card + 1 ≤ _ at q3
    change _ → _ → 2 * (I ∩ F e).card + 3 ≤ _ at q4
    split_ifs with hs
    · have := q4 (by simpa [s] using hs.1) (by simpa [s] using hs.2)
      omega
    · omega
  have h3 : I.card ≤ (I ∩ univ.image b).card + ∑ e ∈ E, (I ∩ F e).card := by
    calc I.card = (I ∩ (univ.image b ∪ E.biUnion F)).card := by rw [inter_eq_left.2 hI]
      _ ≤ (I ∩ univ.image b).card + (I ∩ E.biUnion F).card := by
        rw [inter_union_distrib_left]; exact card_union_le _ _
      _ ≤ _ := by rw [inter_biUnion]; exact Nat.add_le_add_left card_biUnion_le _
  have h4 := branch_bound s
  change _ ≤ 1 + (E.filter fun e => s e.1 = true ∧ s e.2 = true).card at h4
  omega

end Cycles

end GyarfasNearlyBipartite
