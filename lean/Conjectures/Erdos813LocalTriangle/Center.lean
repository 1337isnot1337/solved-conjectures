import Conjectures.Erdos813LocalTriangle.Basic

/-!
# Extenders of a center and the assignment of labels

An extender of `v` is a vertex `z ≠ v` such that the common neighborhood of `v` and `z` has an edge.
`iso G v` is the set of extenders with no neighbor among the extenders. The supporting edges of any
other extender all meet one pair of vertices. This replaces the partition of the written proof into
extenders with few supports, isolated extenders and stars.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

/-- The edge `uw` lies in the common neighborhood of `v` and `z`. -/
def Supp (G : SimpleGraph V) (v z u w : V) : Prop :=
  G.Adj u w ∧ G.Adj v u ∧ G.Adj v w ∧ G.Adj z u ∧ G.Adj z w

/-- Extenders of `v`. -/
def Ext (G : SimpleGraph V) (v z : V) : Prop := z ≠ v ∧ ∃ u w, Supp G v z u w

/-- Extenders of `v` without a neighbor among the extenders of `v`. -/
def iso (G : SimpleGraph V) (v : V) : Finset V :=
  univ.filter fun z => Ext G v z ∧ ∀ z', Ext G v z' → ¬ G.Adj z z'

omit [Fintype V] in
/-- Supporting edges of adjacent extenders meet. -/
theorem Good.meet (h : Good G A) {v z z' u w u' w' : V} (hz : z ≠ v) (hz' : z' ≠ v)
    (h1 : Supp G v z u w) (h2 : Supp G v z' u' w') (ha : G.Adj z z') :
    u = u' ∨ u = w' ∨ w = u' ∨ w = w' := by
  by_contra hc
  simp only [not_or] at hc
  exact h.spindle v z z' u w u' w' h1.1 h1.2.1 h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2 h2.1 h2.2.1 h2.2.2.1
    h2.2.2.2.1 h2.2.2.2.2 ha hz hz' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2

theorem iso_ind (G : SimpleGraph V) (v : V) : Ind G (iso G v) := by
  intro x hx y hy
  simp only [iso, mem_filter, mem_univ, true_and] at hx hy
  exact hx.2 y hy.1

theorem Good.cover (h : Good G A) {v z : V} (hz : z ≠ v) (hi : z ∉ iso G v) :
    ∃ x y, ∀ u w, Supp G v z u w → x = u ∨ x = w ∨ y = u ∨ y = w := by
  by_cases he : Ext G v z
  · simp only [iso, mem_filter, mem_univ, true_and, not_and, not_forall, not_not] at hi
    obtain ⟨z', ⟨hz', x, y, hxy⟩, ha⟩ := hi he
    exact ⟨x, y, fun u w huw => h.meet hz' hz hxy huw ha.symm⟩
  · exact ⟨v, v, fun u w huw => absurd ⟨hz, u, w, huw⟩ he⟩

/-- The labels `c u w` assigned at the center `v` to the column `w ∈ W u` of the row `u ∈ S`. -/
structure Cells (G : SimpleGraph V) (X : V → Finset V) (v : V) (p : ℕ) (S : Finset V)
    (W : V → Finset V) (c : V → V → Finset V) : Prop where
  row : S ⊆ nb G v
  col : ∀ u ∈ S, W u ⊆ nb G v ∩ nb G u
  mem : ∀ u ∈ S, ∀ w ∈ W u, ∀ z ∈ c u w, z ∈ X u ∧ z ≠ v ∧ Supp G v z u w
  card : ∀ u ∈ S, ∀ w ∈ W u, #(c u w) = p
  disj : ∀ u ∈ S, ∀ w ∈ W u, ∀ w' ∈ W u, w ≠ w' → Disjoint (c u w) (c u w')

theorem Good.exists_cells (h : Good G A) {X : V → Finset V} {p : ℕ} (hX : ∀ u, X u ⊆ nb G u)
    (hp : ∀ u, Expands G p (X u)) (v : V) (S : Finset V) (hS : S ⊆ nb G v) (W : V → Finset V)
    (hW : ∀ u ∈ S, W u ⊆ X u ∩ nb G v) : ∃ c, Cells G X v p S W c := by
  have key : ∀ u, ∃ c : V → Finset V, u ∈ S →
      (∀ w ∈ W u, c w ⊆ (X u ∩ nb G w).erase v ∧ #(c w) = p) ∧
      ∀ w ∈ W u, ∀ w' ∈ W u, w ≠ w' → Disjoint (c w) (c w') := by
    intro u
    by_cases hu : u ∈ S
    · have hi : Ind G (W u) := (h.common_ind (mem_nb.1 (hS hu))).mono fun w hw => by
        have := mem_inter.1 (hW u hu hw)
        exact mem_inter.2 ⟨this.2, hX u this.1⟩
      obtain ⟨c, hc⟩ := Erdos813LocalTriangle.exists_cells (hp u)
        ((hW u hu).trans inter_subset_left) hi v
      exact ⟨c, fun _ => hc⟩
    · exact ⟨fun _ => ∅, fun h => absurd h hu⟩
  choose c hc using key
  refine ⟨c, hS, ?_, ?_, fun u hu w hw => ((hc u hu).1 w hw).2, fun u hu => (hc u hu).2⟩
  · intro u hu w hw
    have := mem_inter.1 (hW u hu hw)
    exact mem_inter.2 ⟨this.2, hX u this.1⟩
  · intro u hu w hw z hz
    have h1 := ((hc u hu).1 w hw).1 hz
    simp only [mem_erase, mem_inter, mem_nb] at h1
    have h2 := mem_inter.1 (hW u hu hw)
    have h3 := mem_nb.1 (hX u h2.1)
    have h4 := mem_nb.1 (hX u h1.2.1)
    exact ⟨h1.2.1, h1.1, h3, mem_nb.1 (hS hu), mem_nb.1 h2.2, h4.symm, h1.2.2.symm⟩

variable {X : V → Finset V} {v : V} {p : ℕ} {S : Finset V} {W : V → Finset V}
  {c : V → V → Finset V}

/-- Two ordered pairs share a vertex. -/
def Touch (q q' : V × V) : Prop := q.1 = q'.1 ∨ q.1 = q'.2 ∨ q.2 = q'.1 ∨ q.2 = q'.2

/-- At most `O(A^2)` assignments lie outside the isolated class. -/
theorem Good.outside (h : Good G A) (hc : Cells G X v p S W c) :
    ∑ u ∈ S, ∑ w ∈ W u, #(c u w \ iso G v) ≤ 10 * A ^ 2 := by
  set Q : Finset (V × V) := (S ×ˢ univ).filter fun q => q.2 ∈ W q.1 with hQ
  have hmQ : ∀ q, q ∈ Q ↔ q.1 ∈ S ∧ q.2 ∈ W q.1 := by simp [hQ]
  have e : ∑ u ∈ S, ∑ w ∈ W u, #(c u w \ iso G v) = ∑ q ∈ Q, #(c q.1 q.2 \ iso G v) := by
    rw [hQ, sum_filter, sum_product]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_filter]
    exact sum_congr (by ext; simp) fun _ _ => rfl
  have hadj : ∀ q ∈ Q, G.Adj v q.1 ∧ G.Adj v q.2 ∧ G.Adj q.1 q.2 := by
    intro q hq
    obtain ⟨h1, h2⟩ := (hmQ q).1 hq
    have h3 := mem_inter.1 (hc.col _ h1 h2)
    exact ⟨mem_nb.1 (hc.row h1), mem_nb.1 h3.1, mem_nb.1 h3.2⟩
  have hside : ∀ x, G.Adj v x → #(Q.filter fun q => x = q.1) ≤ A ∧
      #(Q.filter fun q => x = q.2) ≤ A := by
    intro x hx
    constructor
    · refine le_trans (card_le_card_of_injOn Prod.snd (t := nb G v ∩ nb G x) ?_ ?_) (h.common hx)
      · intro q hq
        obtain ⟨hq1, rfl⟩ := mem_filter.1 hq
        have := hadj q hq1
        simp [this.2.1, this.2.2]
      · intro q hq q' hq' heq
        exact Prod.ext ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hq').2) heq
    · refine le_trans (card_le_card_of_injOn Prod.fst (t := nb G v ∩ nb G x) ?_ ?_) (h.common hx)
      · intro q hq
        obtain ⟨hq1, rfl⟩ := mem_filter.1 hq
        have := hadj q hq1
        simp [this.1, this.2.2.symm]
      · intro q hq q' hq' heq
        exact Prod.ext heq ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hq').2)
  obtain ⟨M, hM, hind, hsum⟩ := greedy Touch (fun x y hxy => by
      rcases hxy with e | e | e | e <;> simp [Touch, e]) (fun q => #(c q.1 q.2 \ iso G v)) (4 * A) Q (by
    intro q hq
    have h1 := hadj q hq
    have : Q.filter (Touch q) ⊆ ((Q.filter fun q' => q.1 = q'.1) ∪ (Q.filter fun q' => q.1 = q'.2)) ∪
        ((Q.filter fun q' => q.2 = q'.1) ∪ (Q.filter fun q' => q.2 = q'.2)) := by
      intro q' hq'
      simp only [mem_filter, mem_union, Touch] at hq' ⊢
      tauto
    refine (card_le_card this).trans ?_
    refine (card_union_le _ _).trans ?_
    have a1 := card_union_le (Q.filter fun q' => q.1 = q'.1) (Q.filter fun q' => q.1 = q'.2)
    have a2 := card_union_le (Q.filter fun q' => q.2 = q'.1) (Q.filter fun q' => q.2 = q'.2)
    have b1 := hside q.1 h1.1
    have b2 := hside q.2 h1.2.1
    omega)
  set U := M.biUnion fun q => c q.1 q.2 \ iso G v with hU
  have hUi : Ind G U := by
    intro z hz z' hz' hzz
    obtain ⟨q, hq, hzq⟩ := mem_biUnion.1 hz
    obtain ⟨q', hq', hzq'⟩ := mem_biUnion.1 hz'
    have m1 := (hmQ q).1 (hM hq)
    have m2 := (hmQ q').1 (hM hq')
    have s1 := hc.mem _ m1.1 _ m1.2 z (mem_sdiff.1 hzq).1
    have s2 := hc.mem _ m2.1 _ m2.2 z' (mem_sdiff.1 hzq').1
    by_cases hqq : q = q'
    · subst hqq
      obtain ⟨-, -, t1, -, -, t2, t3⟩ := s1
      obtain ⟨-, -, -, -, -, t4, t5⟩ := s2
      exact h.four q.1 q.2 z z' t1 t2.symm t4.symm t3.symm t5.symm hzz
    · exact hind q hq q' hq' hqq (h.meet s1.2.1 s2.2.1 s1.2.2 s2.2.2 hzz)
  have hcount : ∑ q ∈ M, #(c q.1 q.2 \ iso G v) ≤ #U * 2 := by
    have e1 : ∀ q ∈ M, #(c q.1 q.2 \ iso G v) = ∑ z ∈ U, if z ∈ c q.1 q.2 \ iso G v then 1 else 0 := by
      intro q hq
      rw [← card_filter]
      congr 1
      ext z
      simp only [mem_filter]
      exact ⟨fun hz => ⟨mem_biUnion.2 ⟨q, hq, hz⟩, hz⟩, fun hz => hz.2⟩
    rw [sum_congr rfl e1, sum_comm, ← smul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun z hz => ?_
    rw [← card_filter]
    obtain ⟨q₀, hq₀, hzq₀⟩ := mem_biUnion.1 hz
    have m0 := (hmQ q₀).1 (hM hq₀)
    have hzv := (hc.mem _ m0.1 _ m0.2 z (mem_sdiff.1 hzq₀).1).2.1
    obtain ⟨x, y, hxy⟩ := h.cover hzv (mem_sdiff.1 hzq₀).2
    have hone : ∀ x, #(M.filter fun q => x = q.1 ∨ x = q.2) ≤ 1 := by
      intro x
      refine card_le_one.2 fun q hq q' hq' => ?_
      by_contra hne
      obtain ⟨hq, h1⟩ := mem_filter.1 hq
      obtain ⟨hq', h2⟩ := mem_filter.1 hq'
      refine hind q hq q' hq' hne ?_
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [Touch, ← h1, ← h2]
    refine le_trans (card_le_card (t := (M.filter fun q => x = q.1 ∨ x = q.2) ∪
      (M.filter fun q => y = q.1 ∨ y = q.2)) ?_) ((card_union_le _ _).trans
        (Nat.add_le_add (hone x) (hone y)))
    intro q hq
    obtain ⟨hq, hzq⟩ := mem_filter.1 hq
    have m := (hmQ q).1 (hM hq)
    have := hxy _ _ (hc.mem _ m.1 _ m.2 z (mem_sdiff.1 hzq).1).2.2
    simp only [mem_union, mem_filter]
    tauto
  rw [e]
  have hUA := h.ind U hUi
  calc _ ≤ _ := hsum
    _ ≤ (4 * A + 1) * (A * 2) := by gcongr; exact hcount.trans (by gcongr)
    _ ≤ _ := by nlinarith [Nat.le_self_pow two_ne_zero A]

/-- Splitting a row into labels inside and outside the isolated class. -/
theorem Cells.row_split (hc : Cells G X v p S W c) {u : V} (hu : u ∈ S) :
    p * #(W u) ≤ ∑ w ∈ W u, #(c u w \ iso G v) + #(iso G v ∩ X u) ∧
      ∑ w ∈ W u, #(c u w \ iso G v) ≤ p * #(W u) := by
  have e : p * #(W u) = ∑ w ∈ W u, #(c u w) := by
    rw [sum_congr rfl (hc.card u hu), sum_const, smul_eq_mul, mul_comm]
  rw [e]
  constructor
  · have : ∑ w ∈ W u, #(c u w ∩ iso G v) ≤ #(iso G v ∩ X u) := by
      rw [← card_biUnion fun w hw w' hw' hne =>
        (hc.disj u hu w hw w' hw' hne).mono inter_subset_left inter_subset_left]
      refine card_le_card fun z hz => ?_
      obtain ⟨w, hw, hz⟩ := mem_biUnion.1 hz
      obtain ⟨h1, h2⟩ := mem_inter.1 hz
      exact mem_inter.2 ⟨h2, (hc.mem u hu w hw z h1).1⟩
    calc ∑ w ∈ W u, #(c u w) = ∑ w ∈ W u, #(c u w \ iso G v) + ∑ w ∈ W u, #(c u w ∩ iso G v) := by
          rw [← sum_add_distrib]
          exact sum_congr rfl fun w _ => by rw [add_comm]; exact (card_inter_add_card_sdiff _ _).symm
      _ ≤ _ := by gcongr
  · exact sum_le_sum fun w _ => card_le_card sdiff_subset

/-- The summary of this file used in the counting estimates. -/
theorem Good.rows (h : Good G A) {X : V → Finset V} {p : ℕ} (hX : ∀ u, X u ⊆ nb G u)
    (hp : ∀ u, Expands G p (X u)) (v : V) (S : Finset V) (hS : S ⊆ nb G v) (W : V → Finset V)
    (hW : ∀ u ∈ S, W u ⊆ X u ∩ nb G v) : ∃ a : V → ℕ, ∑ u ∈ S, a u ≤ 10 * A ^ 2 ∧
      ∀ u ∈ S, p * #(W u) ≤ a u + #(iso G v ∩ X u) ∧ a u ≤ p * #(W u) := by
  obtain ⟨c, hc⟩ := h.exists_cells hX hp v S hS W hW
  exact ⟨_, h.outside hc, fun u hu => hc.row_split hu⟩

end Erdos813LocalTriangle
