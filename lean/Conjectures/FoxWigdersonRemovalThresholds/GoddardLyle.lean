import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dense graphs with small clique number

A theorem of Goddard and Lyle: a `K_r`-free graph on `n` vertices with minimum degree greater than
`(2r - 5) n / (2r - 3)` is homomorphic to the join of `K_{r-3}` and a triangle-free graph. Here
`r = p + 3`. The proof below works with a maximal `K_r`-free graph and counts non-neighbours with
weights around a five-cycle that is joined to a clique with `p` vertices.
-/

namespace FoxWigdersonRemovalThresholds.GoddardLyle

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {p : ℕ}

/-- The indicator function of nonadjacency; in particular `miss G x x = 1`. -/
def miss (G : SimpleGraph V) [DecidableRel G.Adj] (x z : V) : ℕ := if G.Adj x z then 0 else 1

omit [Fintype V] [DecidableEq V] in
theorem miss_eq_zero {x z : V} : miss G x z = 0 ↔ G.Adj x z := by
  unfold miss; split_ifs with h <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem miss_eq_one {x z : V} : miss G x z = 1 ↔ ¬ G.Adj x z := by
  unfold miss; split_ifs with h <;> simp [h]

omit [Fintype V] [DecidableEq V] in
theorem miss_le (x z : V) : miss G x z ≤ 1 := by
  unfold miss; split_ifs <;> simp

omit [DecidableEq V] in
theorem sum_miss_add_degree (x : V) :
    ∑ z, miss G x z + G.degree x = Fintype.card V := by
  classical
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter, ← sum_add_distrib,
    ← card_univ, card_eq_sum_ones]
  refine sum_congr rfl fun z _ => ?_
  unfold miss
  split_ifs <;> rfl

/-- Every vertex has fewer than `2 n / (2 p + 3)` non-neighbours. -/
def Dense (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℕ) : Prop :=
  ∀ x, (2 * p + 3) * ∑ z, miss G x z < 2 * Fintype.card V

omit [DecidableEq V] in
theorem sum_le (hM : Dense G p) (S : Finset V) :
    (2 * p + 3) * ∑ z, ∑ x ∈ S, miss G x z ≤ S.card * (2 * Fintype.card V) := by
  rw [sum_comm, mul_sum]
  exact (sum_le_sum fun x _ => (hM x).le).trans_eq (by rw [sum_const, smul_eq_mul])

omit [DecidableEq V] in
theorem sum_lt (hM : Dense G p) {S : Finset V} (hS : S.Nonempty) :
    (2 * p + 3) * ∑ z, ∑ x ∈ S, miss G x z < S.card * (2 * Fintype.card V) := by
  rw [sum_comm, mul_sum]
  exact (sum_lt_sum_of_nonempty hS fun x _ => hM x).trans_eq (by rw [sum_const, smul_eq_mul])

omit [Fintype V] in
/-- A clique with `p + 2` vertices is missed by every vertex. -/
theorem one_le_sum (hG : G.CliqueFree (p + 3)) {K : Finset V} (hK : G.IsNClique (p + 2) K) (z : V) :
    1 ≤ ∑ x ∈ K, miss G x z := by
  by_contra! h
  have h1 : ∀ x ∈ K, miss G x z = 0 := fun x hx => by
    have := single_le_sum (f := fun x => miss G x z) (fun _ _ => Nat.zero_le _) hx
    omega
  exact hG _ (hK.insert fun x hx => (miss_eq_zero.1 (h1 x hx)).symm)

/-- The number of vertices adjacent to neither `x` nor `y`. -/
def common (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℕ := ∑ z, miss G x z * miss G y z

theorem le_common (hG : Maximal (fun H : SimpleGraph V => H.CliqueFree (p + 3)) G) (hM : Dense G p)
    {x y : V} (hne : x ≠ y) (h : ¬ G.Adj x y) : Fintype.card V ≤ (2 * p + 3) * common G x y := by
  obtain ⟨s, hx, hy, h1, h2⟩ := exists_of_maximal_cliqueFree_not_adj hG hne h
  have hs : s.card = p + 1 := by
    have := h1.card_eq
    rw [card_insert_of_notMem hx] at this
    omega
  have h3 : Fintype.card V ≤ ∑ z, ∑ q ∈ s, miss G q z + common G x y := by
    rw [common, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
    refine sum_le_sum fun z _ => ?_
    have a1 := one_le_sum hG.prop h1 z
    have a2 := one_le_sum hG.prop h2 z
    rw [sum_insert hx] at a1
    rw [sum_insert hy] at a2
    rcases Nat.eq_zero_or_pos (∑ q ∈ s, miss G q z) with h0 | h0
    · have : 1 ≤ miss G x z * miss G y z := Nat.mul_pos (by omega) (by omega)
      omega
    · omega
  have h4 := sum_le hM s
  rw [hs] at h4
  nlinarith

omit [DecidableEq V] in
/-- Few vertices have a common neighbour. -/
theorem exists_common_neighbor {S : Finset V} (h : ∑ z, ∑ x ∈ S, miss G x z < Fintype.card V) :
    ∃ z, ∀ x ∈ S, G.Adj x z := by
  by_contra! h'
  refine absurd h (not_lt.2 ?_)
  rw [← card_univ, card_eq_sum_ones]
  refine sum_le_sum fun z _ => ?_
  obtain ⟨x, hx, h1⟩ := h' z
  exact (miss_eq_one.2 h1).symm.le.trans
    (single_le_sum (f := fun x => miss G x z) (fun _ _ => Nat.zero_le _) hx)

theorem exists_clique_extension (hM : Dense G p) {k : ℕ} {S : Finset V} (hS : G.IsNClique k S)
    (hk : k ≤ p + 2) (hn : 0 < Fintype.card V) : ∃ K, S ⊆ K ∧ G.IsNClique (p + 2) K := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  induction j generalizing k S with
  | zero => exact ⟨S, Subset.rfl, by rw [hj]; exact hS⟩
  | succ j ih =>
    obtain ⟨z, hz⟩ : ∃ z, ∀ x ∈ S, G.Adj x z := exists_common_neighbor (by
      have h1 := sum_le hM S
      rw [hS.card_eq] at h1
      by_contra! h2
      have h3 : (2 * p + 3) * Fintype.card V ≤ k * (2 * Fintype.card V) :=
        (Nat.mul_le_mul_left _ h2).trans h1
      have h4 : (k + (j + 1)) * Fintype.card V = (p + 2) * Fintype.card V := by rw [hj]
      nlinarith)
    obtain ⟨K, h1, h2⟩ := ih (hS.insert fun x hx => (hz x hx).symm) (by omega) (by omega)
    exact ⟨K, (subset_insert _ _).trans h1, h2⟩

theorem common_lt (hG : G.CliqueFree (p + 3)) (hM : Dense G p) {x y : V} (h : G.Adj x y) :
    (2 * p + 3) * common G x y < Fintype.card V := by
  obtain ⟨K, h1, h2⟩ := exists_clique_extension hM (k := 2) (S := {x, y})
    ⟨by simpa [isClique_insert] using fun _ => h, card_pair h.ne⟩ (by omega) (Fintype.card_pos_iff.2 ⟨x⟩)
  have h3 : Fintype.card V + common G x y ≤ ∑ z, ∑ q ∈ K, miss G q z := by
    rw [common, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have a1 := one_le_sum hG h2 z
    have a2 := sum_le_sum_of_subset (f := fun q => miss G q z) h1
    rw [sum_pair h.ne] at a2
    have a3 := miss_le (G := G) x z
    have a4 := miss_le (G := G) y z
    interval_cases miss G x z <;> interval_cases miss G y z <;> omega
  have h4 := sum_lt hM (card_pos.1 (by rw [h2.card_eq]; omega : 0 < K.card))
  rw [h2.card_eq] at h4
  nlinarith

/-- A vertex misses at most two vertices of a clique with `p + 2` vertices. -/
theorem sum_le_two (hG : Maximal (fun H : SimpleGraph V => H.CliqueFree (p + 3)) G)
    (hM : Dense G p) {K : Finset V} (hK : G.IsNClique (p + 2) K) (v : V) :
    ∑ x ∈ K, miss G x v ≤ 2 := by
  by_contra! h
  have h0 : ∑ x ∈ K, miss G x v = (K.filter fun x => ¬ G.Adj x v).card := by
    rw [card_filter]
    exact sum_congr rfl fun x _ => by unfold miss; split_ifs <;> simp_all
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := two_lt_card_iff.1 (h0 ▸ h)
  rw [mem_filter] at ha hb hc
  have hne : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → ¬ G.Adj y v → v ≠ x := by
    rintro x hx y hy hxy h1 rfl
    exact h1 (hK.isClique hy hx hxy.symm)
  have ca := le_common hG hM (hne a ha.1 b hb.1 hab hb.2) fun h => ha.2 h.symm
  have cb := le_common hG hM (hne b hb.1 a ha.1 hab.symm ha.2) fun h => hb.2 h.symm
  have cc := le_common hG hM (hne c hc.1 a ha.1 hac.symm ha.2) fun h => hc.2 h.symm
  have hsub : ({a, b, c} : Finset V) ⊆ K := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    exacts [ha.1, hb.1, hc.1]
  have h1 : Fintype.card V + (common G v a + common G v b + common G v c) ≤
      ∑ z, ∑ q ∈ K, miss G q z + ∑ z, miss G v z := by
    simp only [common]
    rw [← card_univ, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have a1 := one_le_sum hG.prop hK z
    have a2 := sum_le_sum_of_subset (f := fun q => miss G q z) hsub
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc] at a2
    have a3 := miss_le (G := G) v z
    interval_cases miss G v z <;> omega
  have h4 := sum_le hM K
  rw [hK.card_eq] at h4
  have h5 := hM v
  nlinarith

/-! ## The five-wheel -/

omit [Fintype V] in
/-- `T` is a clique with `p` vertices that is completely joined to the cycle `c`. -/
def Hub (G : SimpleGraph V) (c : Fin 5 → V) (p : ℕ) (T : Finset V) : Prop :=
  G.IsNClique p T ∧ ∀ x ∈ T, ∀ i, G.Adj (c i) x

section

variable {c : Fin 5 → V} {T : Finset V}

omit [Fintype V] [DecidableRel G.Adj] in
theorem Hub.isNClique (hc : ∀ i, G.Adj (c i) (c (i + 1))) (hT : Hub G c p T) (i : Fin 5) :
    c (i + 1) ∉ T ∧ c i ∉ insert (c (i + 1)) T ∧
      G.IsNClique (p + 2) (insert (c i) (insert (c (i + 1)) T)) := by
  have h1 : c (i + 1) ∉ T := fun h => (hT.2 _ h (i + 1)).ne rfl
  have h2 : c i ∉ insert (c (i + 1)) T := by
    rw [mem_insert]
    rintro (h | h)
    · exact (hc i).ne h
    · exact (hT.2 _ h i).ne rfl
  refine ⟨h1, h2, (hT.1.insert fun x hx => hT.2 x hx _).insert fun x hx => ?_⟩
  rcases mem_insert.1 hx with rfl | hx
  · exact hc i
  · exact hT.2 x hx i

/-- The number of vertices of the cycle that `z` misses. -/
def rim (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 5 → V) (z : V) : ℕ := ∑ i, miss G (c i) z

omit [Fintype V] in
theorem Hub.three_le (hG : G.CliqueFree (p + 3)) (hc : ∀ i, G.Adj (c i) (c (i + 1)))
    (hT : Hub G c p T) (z : V) (h : ∑ x ∈ T, miss G x z = 0) : 3 ≤ rim G c z := by
  have h1 : ∀ i, 1 ≤ miss G (c i) z + miss G (c (i + 1)) z := fun i => by
    obtain ⟨a1, a2, a3⟩ := hT.isNClique hc i
    have := one_le_sum hG a3 z
    rw [sum_insert a2, sum_insert a1] at this
    omega
  have h0 := h1 0
  have h2 := h1 1
  have h3 := h1 2
  have h4 := h1 3
  have h5 := h1 4
  rw [rim, Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.reduceAdd, zero_add] at h0 h2 h3 h4 h5
  omega

theorem Hub.le_two (hG : Maximal (fun H : SimpleGraph V => H.CliqueFree (p + 3)) G)
    (hM : Dense G p) (hc : ∀ i, G.Adj (c i) (c (i + 1))) (hT : Hub G c p T) (z : V) (i : Fin 5) :
    miss G (c i) z + miss G (c (i + 1)) z + ∑ x ∈ T, miss G x z ≤ 2 := by
  obtain ⟨a1, a2, a3⟩ := hT.isNClique hc i
  have := sum_le_two hG hM a3 z
  rw [sum_insert a2, sum_insert a1] at this
  omega

/-- The vertices that can replace the remaining vertex of a hub. -/
def spare (G : SimpleGraph V) [DecidableRel G.Adj] (c : Fin 5 → V) (T : Finset V) : Finset V :=
  univ.filter fun z => (∀ i, G.Adj (c i) z) ∧ ∀ x ∈ T, G.Adj x z

theorem mem_spare {z : V} : z ∈ spare G c T ↔ (∀ i, G.Adj (c i) z) ∧ ∀ x ∈ T, G.Adj x z := by
  simp [spare]

omit [Fintype V] [DecidableEq V] in
theorem sum_miss_eq_zero {z : V} : ∑ x ∈ T, miss G x z = 0 ↔ ∀ x ∈ T, G.Adj x z := by
  rw [sum_eq_zero_iff]
  exact forall₂_congr fun x _ => miss_eq_zero

omit [Fintype V] [DecidableEq V] in
theorem rim_eq_zero {z : V} : rim G c z = 0 ↔ ∀ i, G.Adj (c i) z := by
  rw [rim, sum_eq_zero_iff]
  exact ⟨fun h i => miss_eq_zero.1 (h i (mem_univ _)), fun h i _ => miss_eq_zero.2 (h i)⟩

omit [DecidableEq V] in
theorem sum_rim_le (hM : Dense G p) :
    (2 * p + 3) * ∑ z, rim G c z ≤ 5 * (2 * Fintype.card V) := by
  simp only [rim]
  rw [sum_comm, mul_sum]
  refine (sum_le_sum fun i _ => (hM (c i)).le).trans ?_
  simp

theorem le_card_spare (hG : G.CliqueFree (p + 3)) (hM : Dense G p)
    (hc : ∀ i, G.Adj (c i) (c (i + 1))) {d : V} (hd : d ∉ T) (hT : Hub G c p (insert d T)) :
    Fintype.card V ≤ (2 * p + 3) * (spare G c T).card := by
  have h1 : 3 * Fintype.card V ≤ ∑ z, rim G c z + 2 * ∑ z, miss G d z +
      3 * ∑ z, ∑ x ∈ T, miss G x z + (spare G c T).card := by
    rw [mul_sum, mul_sum, spare, card_filter, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_add_distrib, ← card_univ, card_eq_sum_ones, mul_sum]
    refine sum_le_sum fun z _ => ?_
    rcases Nat.eq_zero_or_pos (∑ x ∈ T, miss G x z) with h0 | h0
    swap
    · omega
    rcases Nat.eq_zero_or_pos (miss G d z) with h2 | h2
    · have := hT.three_le hG hc z (by rw [sum_insert hd, h0, h2])
      omega
    · rcases Nat.eq_zero_or_pos (rim G c z) with h3 | h3
      · rw [ite_eq_left ⟨rim_eq_zero.1 h3, sum_miss_eq_zero.1 h0⟩]
        omega
      · omega
  have h2 := sum_rim_le (c := c) hM
  have h3 := hM d
  have h4 := sum_le hM T
  have h5 := hT.1.card_eq
  rw [card_insert_of_notMem hd] at h5
  subst h5
  nlinarith

theorem not_adj_spare (hG : Maximal (fun H : SimpleGraph V => H.CliqueFree (p + 3)) G)
    (hM : Dense G p) (hc : ∀ i, G.Adj (c i) (c (i + 1))) {d : V} (hd : d ∉ T)
    (hT : Hub G c p (insert d T)) {b q : V} (hb : ¬ G.Adj d b) (hq : q ∈ spare G c T) :
    ¬ G.Adj b q := by
  intro hbq
  rw [mem_spare] at hq
  have hqT : q ∉ T := fun h => (hq.2 q h).ne rfl
  have hcard : T.card + 1 = p := by
    have := hT.1.card_eq
    rwa [card_insert_of_notMem hd] at this
  have hT' : G.IsNClique T.card T := ⟨hT.1.isClique.subset (by simp), rfl⟩
  have hTq : Hub G c p (insert q T) := by
    refine ⟨hcard ▸ hT'.insert fun x hx => (hq.2 x hx).symm, fun x hx i => ?_⟩
    rcases mem_insert.1 hx with rfl | hx
    · exact hq.1 i
    · exact hT.2 x (mem_insert_of_mem hx) i
  have hdb := miss_eq_one.2 hb
  have hqb := miss_eq_zero.2 hbq.symm
  have h2 := fun i => hT.le_two hG hM hc b i
  simp only [sum_insert hd, hdb] at h2
  by_cases hall : ∀ x ∈ T, G.Adj x b
  · have h0 := sum_miss_eq_zero.2 hall
    have h3 := hTq.three_le hG.prop hc b (by rw [sum_insert hqT, h0, hqb])
    rw [rim, Fin.sum_univ_five] at h3
    have e0 := h2 0
    have e1 := h2 1
    have e2 := h2 2
    have e3 := h2 3
    have e4 := h2 4
    simp only [Fin.isValue, Fin.reduceAdd, zero_add] at e0 e1 e2 e3 e4
    omega
  push Not at hall
  obtain ⟨e, he, heb⟩ := hall
  have hem := miss_eq_one.2 heb
  have hTe : insert e (T.erase e) = T := insert_erase he
  have hne : e ∉ T.erase e := notMem_erase _ _
  have hsum : ∀ z, ∑ x ∈ T, miss G x z = miss G e z + ∑ x ∈ T.erase e, miss G x z := fun z => by
    rw [← sum_insert (f := fun x => miss G x z) hne, hTe]
  simp only [hsum, hem] at h2
  have hde : G.Adj d e := hT.1.isClique (by simp) (by simp [he]) (by rintro rfl; exact hd he)
  have hbd : d ≠ b := by rintro rfl; exact heb hde.symm
  have hrb : ∀ i, G.Adj (c i) b := fun i => miss_eq_zero.1 (by have := h2 i; omega)
  have hTb : ∀ x ∈ T.erase e, G.Adj x b := sum_miss_eq_zero.1 (by have := h2 0; omega)
  have hbT : b ∉ T.erase e := fun h => (hTb b h).ne rfl
  have hqT' : q ∉ T.erase e := fun h => hqT (mem_of_mem_erase h)
  have hbq' : b ∉ insert q (T.erase e) := by
    rw [mem_insert]
    rintro (h | h)
    · exact hbq.ne h
    · exact hbT h
  have hcard' : (T.erase e).card + 2 = p := by
    have := card_erase_add_one he
    omega
  have hT'' : G.IsNClique (T.erase e).card (T.erase e) :=
    ⟨hT'.isClique.subset (by exact_mod_cast erase_subset _ _), rfl⟩
  have hTbq : Hub G c p (insert b (insert q (T.erase e))) := by
    refine ⟨hcard' ▸ (hT''.insert fun x hx => (hq.2 x (mem_of_mem_erase hx)).symm).insert
      fun x hx => ?_, fun x hx i => ?_⟩
    · rcases mem_insert.1 hx with rfl | hx
      · exact hbq
      · exact (hTb x hx).symm
    · rcases mem_insert.1 hx with rfl | hx
      · exact hrb i
      rcases mem_insert.1 hx with rfl | hx
      · exact hq.1 i
      · exact hT.2 x (mem_insert_of_mem (mem_of_mem_erase hx)) i
  have h3 : 6 * Fintype.card V + 3 * common G d b ≤ 2 * ∑ z, rim G c z +
      3 * (∑ z, miss G d z + ∑ z, miss G q z + ∑ z, miss G b z + ∑ z, miss G e z) +
        6 * ∑ z, ∑ x ∈ T.erase e, miss G x z := by
    rw [common, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, mul_sum,
      mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← card_univ, card_eq_sum_ones, mul_sum,
      ← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    have a1 := fun h => hT.three_le hG.prop hc z h
    have a2 := fun h => hTq.three_le hG.prop hc z h
    have a3 := fun h => hTbq.three_le hG.prop hc z h
    rw [sum_insert hd, hsum] at a1
    rw [sum_insert hqT, hsum] at a2
    rw [sum_insert hbq', sum_insert hqT'] at a3
    have b1 := miss_le (G := G) d z
    have b2 := miss_le (G := G) b z
    interval_cases miss G d z <;> interval_cases miss G b z <;> omega
  have h4 := le_common hG hM hbd hb
  have h5 := sum_rim_le (c := c) hM
  have h6 := hM d
  have h7 := hM q
  have h8 := hM b
  have h9 := hM e
  have h10 := sum_le hM (T.erase e)
  have h11 : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨d⟩
  generalize (T.erase e).card = k at *
  subst hcard'
  nlinarith

/-- The non-neighbours of a vertex of a hub form an independent set. -/
theorem not_adj_of_miss (hG : Maximal (fun H : SimpleGraph V => H.CliqueFree (p + 3)) G)
    (hM : Dense G p) (hc : ∀ i, G.Adj (c i) (c (i + 1))) (hT : Hub G c p T) {d x y : V}
    (hd : d ∈ T) (hx : ¬ G.Adj d x) (hy : ¬ G.Adj d y) : ¬ G.Adj x y := by
  intro h
  rw [← insert_erase hd] at hT
  have h1 := common_lt hG.prop hM h
  have h2 := le_card_spare hG.prop hM hc (notMem_erase _ _) hT
  have h3 : (spare G c (T.erase d)).card ≤ common G x y := by
    rw [card_eq_sum_ones, common]
    refine (sum_le_sum fun z hz => ?_).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
    rw [miss_eq_one.2 (not_adj_spare hG hM hc (notMem_erase _ _) hT hx hz),
      miss_eq_one.2 (not_adj_spare hG hM hc (notMem_erase _ _) hT hy hz)]
  have := Nat.mul_le_mul_left (2 * p + 3) h3
  omega

end

/-- A maximal graph that is not complete multipartite contains a five-cycle joined to a clique. -/
theorem exists_hub (hG : Maximal (fun H : SimpleGraph V => H.CliqueFree (p + 3)) G)
    (hM : Dense G p) (h : ¬ G.IsCompleteMultipartite) :
    ∃ (c : Fin 5 → V) (T : Finset V), (∀ i, G.Adj (c i) (c (i + 1))) ∧ Hub G c p T := by
  obtain ⟨v, w₁, w₂, hP⟩ := exists_isPathGraph3Compl_of_not_isCompleteMultipartite h
  obtain ⟨t, hvt, hwt, h1, h2⟩ :=
    exists_of_maximal_cliqueFree_not_adj hG hP.ne_snd hP.not_adj_snd
  have hw : ¬ G.Adj v w₁ := hP.not_adj_fst
  have h12 : G.Adj w₁ w₂ := hP.adj
  have hwv : miss G v w₁ = 1 := miss_eq_one.2 hw
  have hle := sum_le_two hG hM h1 w₁
  rw [sum_insert hvt, hwv] at hle
  obtain ⟨t₀, ht₀, hm⟩ : ∃ t₀ ∈ t, ¬ G.Adj t₀ w₁ := by
    by_contra! hall
    refine hG.prop _ (h2.insert (a := w₁) fun x hx => ?_)
    rcases mem_insert.1 hx with rfl | hx
    · exact h12
    · exact (hall x hx).symm
  have hsum : ∑ x ∈ t.erase t₀, miss G x w₁ = 0 := by
    rw [← insert_erase ht₀, sum_insert (notMem_erase _ _), miss_eq_one.2 hm] at hle
    omega
  have hw1 := sum_miss_eq_zero.1 hsum
  have htc : t.card = p + 1 := by
    have := h1.card_eq
    rw [card_insert_of_notMem hvt] at this
    omega
  have hTc : (t.erase t₀).card = p := by rw [card_erase_of_mem ht₀, htc]; rfl
  have hvT : ∀ x ∈ t, G.Adj v x := fun x hx =>
    h1.isClique (by simp) (by simp [hx]) (by rintro rfl; exact hvt hx)
  have hwT : ∀ x ∈ t, G.Adj w₂ x := fun x hx =>
    h2.isClique (by simp) (by simp [hx]) (by rintro rfl; exact hwt hx)
  have htt : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y := fun x hx y hy hxy =>
    h1.isClique (by simp [hx]) (by simp [hy]) hxy
  have hTN : G.IsNClique p (t.erase t₀) :=
    ⟨fun x hx y hy hxy => htt x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy, hTc⟩
  have hv' : v ∉ insert w₁ (t.erase t₀) := by
    rw [mem_insert]
    rintro (h | h)
    · exact hP.ne_fst h
    · exact hvt (mem_of_mem_erase h)
  have hw' : w₁ ∉ t.erase t₀ := fun h => (hw1 w₁ h).ne rfl
  obtain ⟨x, hx⟩ : ∃ x, ∀ y ∈ insert v (insert w₁ (t.erase t₀)), G.Adj y x := by
    by_contra! hall
    have e1 : Fintype.card V + common G v w₁ ≤
        ∑ z, miss G v z + ∑ z, miss G w₁ z + ∑ z, ∑ x ∈ t.erase t₀, miss G x z := by
      rw [common, ← card_univ, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib,
        ← sum_add_distrib]
      refine sum_le_sum fun z _ => ?_
      obtain ⟨y, hy, hyz⟩ := hall z
      have e2 := single_le_sum (f := fun x => miss G x z) (fun _ _ => Nat.zero_le _) hy
      rw [sum_insert hv', sum_insert hw'] at e2
      have e3 := miss_eq_one.2 hyz
      have b1 := miss_le (G := G) v z
      have b2 := miss_le (G := G) w₁ z
      interval_cases miss G v z <;> interval_cases miss G w₁ z <;> omega
    have e2 := le_common hG hM hP.ne_fst hw
    have e3 := hM v
    have e4 := hM w₁
    have e5 := sum_le hM (t.erase t₀)
    rw [hTc] at e5
    nlinarith
  have hvx : G.Adj v x := hx v (by simp)
  have hwx : G.Adj w₁ x := hx w₁ (by simp)
  have hTx : ∀ y ∈ t.erase t₀, G.Adj y x := fun y hy => hx y (by simp [hy])
  refine ⟨![v, x, w₁, w₂, t₀], t.erase t₀, fun i => ?_, hTN, fun y hy i => ?_⟩
  · fin_cases i
    exacts [hvx, hwx.symm, h12, hwT _ ht₀, (hvT _ ht₀).symm]
  · have hy' := mem_of_mem_erase hy
    fin_cases i
    exacts [hvT _ hy', (hTx _ hy).symm, (hw1 _ hy).symm, hwT _ hy',
      htt _ ht₀ _ hy' (ne_of_mem_erase hy).symm]

/-- The theorem for a maximal graph. -/
theorem exists_partition_of_maximal (hG : Maximal (fun H : SimpleGraph V => H.CliqueFree (p + 3)) G)
    (hM : Dense G p) : ∃ f : V → Option (Fin p),
      (∀ x y i, f x = some i → f y = some i → ¬ G.Adj x y) ∧
        (G.induce {v | f v = none}).CliqueFree 3 := by
  by_cases h : G.IsCompleteMultipartite
  · obtain ⟨c⟩ := h.colorable_of_cliqueFree hG.prop
    refine ⟨fun v => if h : (c v).1 < p then some ⟨(c v).1, h⟩ else none, fun x y i hx hy hxy => ?_,
      ?_⟩
    · dsimp only at hx hy
      split_ifs at hx hy with h1 h2
      rw [Option.some.injEq] at hx hy
      exact c.valid hxy (Fin.ext (Fin.mk.inj_iff.1 (hx.trans hy.symm)))
    · have hlt : ∀ v : {v | (if h : (c v).1 < p then some (⟨(c v).1, h⟩ : Fin p) else none) = none},
          (c v).1 - p < 2 := fun v => by have := (c v).2; omega
      refine Colorable.cliqueFree (n := 2) ⟨Coloring.mk (fun v => ⟨(c v).1 - p, hlt v⟩) ?_⟩ (by omega)
      rintro ⟨u, hu⟩ ⟨v, hv⟩ huv he
      simp only [Set.mem_ofPred_eq, dite_eq_right_iff, reduceCtorEq, imp_false] at hu hv
      rw [Fin.mk.injEq] at he
      exact c.valid (v := u) (w := v) huv (Fin.ext (by dsimp only at he; omega))
  obtain ⟨c, T, hc, hT⟩ := exists_hub hG hM h
  let e := T.equivFinOfCardEq hT.1.card_eq
  refine ⟨fun v => if h : ∃ d : T, ¬ G.Adj d v then some (e h.choose) else none,
    fun x y i hx hy => ?_, ?_⟩
  · dsimp only at hx hy
    split_ifs at hx hy with h1 h2
    rw [Option.some.injEq] at hx hy
    have h3 := e.injective (hx.trans hy.symm)
    have h4 := h1.choose_spec
    rw [h3] at h4
    exact not_adj_of_miss hG hM hc hT h2.choose.2 h4 h2.choose_spec
  · intro s hs
    have h1 : ∀ v ∈ s.map (Function.Embedding.subtype _), ∀ d ∈ T, G.Adj v d := by
      intro v hv d hd
      obtain ⟨⟨v, hv'⟩, -, rfl⟩ := mem_map.1 hv
      simp only [Set.mem_ofPred_eq, dite_eq_right_iff, reduceCtorEq, imp_false, not_exists,
        not_not] at hv'
      exact (hv' ⟨d, hd⟩).symm
    have h2 : G.IsNClique 3 (s.map (Function.Embedding.subtype _)) := by
      refine ⟨?_, by rw [card_map, hs.card_eq]⟩
      intro x hx y hy hxy
      obtain ⟨x, hx', rfl⟩ := mem_map.1 (mem_coe.1 hx)
      obtain ⟨y, hy', rfl⟩ := mem_map.1 (mem_coe.1 hy)
      exact hs.isClique hx' hy' fun h => hxy (by rw [h])
    refine hG.prop (s.map (Function.Embedding.subtype _) ∪ T) ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hy with hy | hy
      · exact h2.isClique hx hy hxy
      · exact h1 x hx y hy
      · exact (h1 y hy x hx).symm
      · exact hT.1.isClique hx hy hxy
    · rw [card_union_of_disjoint (disjoint_left.2 fun x hx hx' => (h1 x hx x hx').ne rfl),
        h2.card_eq, hT.1.card_eq, add_comm]

omit [DecidableEq V] [DecidableRel G.Adj] in
/-- **Theorem B** (Goddard and Lyle), with `r = p + 3`. The vertices of a `K_r`-free graph with
minimum degree greater than `(2 r - 5) n / (2 r - 3)` split into `r - 3` independent sets and a set
that induces a triangle-free graph. -/
theorem exists_partition [DecidableRel G.Adj] (hG : G.CliqueFree (p + 3))
    (hd : (2 * p + 1) * Fintype.card V < (2 * p + 3) * G.minDegree) :
    ∃ f : V → Option (Fin p), (∀ x y i, f x = some i → f y = some i → ¬ G.Adj x y) ∧
      (G.induce {v | f v = none}).CliqueFree 3 := by
  classical
  obtain ⟨G', hle, hG'⟩ := Finite.exists_le_maximal (p := fun H : SimpleGraph V =>
    H.CliqueFree (p + 3)) hG
  obtain ⟨f, h1, h2⟩ := exists_partition_of_maximal hG' fun x => by
    have h1 : ∑ z, miss G' x z + G.degree x ≤ Fintype.card V := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter,
        ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
      refine sum_le_sum fun z _ => ?_
      by_cases h : G.Adj x z
      · rw [miss_eq_zero.2 (hle h), ite_eq_left h]
      · rw [ite_eq_right h]
        exact miss_le x z
    have h2 := G.minDegree_le_degree x
    nlinarith
  exact ⟨f, fun x y i hx hy h => h1 x y i hx hy (hle h), h2.anti fun _ _ h => hle h⟩

end FoxWigdersonRemovalThresholds.GoddardLyle
