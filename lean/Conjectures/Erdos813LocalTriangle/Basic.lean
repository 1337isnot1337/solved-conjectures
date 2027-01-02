import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Graph inequalities and the structure used for Erdős problem 813

`Good G A` records what is used about a graph with neither a four-clique nor a Moser spindle whose
independent sets have at most `A` vertices. This file proves the bound on a vertex set by its
number of edges, the greedy selection with weights, the deletion rule that makes a set expand, and
the assignment of distinct labels by Hall's theorem.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V]

/-- The open neighborhood as a finite set. -/
def nb (G : SimpleGraph V) (v : V) : Finset V := univ.filter (G.Adj v)

@[simp] lemma mem_nb {G : SimpleGraph V} {v w : V} : w ∈ nb G v ↔ G.Adj v w := by simp [nb]

/-- The finite set `S` is independent in `G`. -/
def Ind (G : SimpleGraph V) (S : Finset V) : Prop := ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

omit [Fintype V] in
lemma Ind.mono {G : SimpleGraph V} {S T : Finset V} (h : Ind G T) (hs : S ⊆ T) : Ind G S :=
  fun x hx y hy => h x (hs hx) y (hs hy)

/-- `G` has no four-clique, no Moser spindle, and no independent set with more than `A` vertices.
In `spindle` the shared tip is `v`, the two cores are `uw` and `u'w'`, and the remaining tips are
`z` and `z'`. -/
structure Good (G : SimpleGraph V) (A : ℕ) : Prop where
  four : ∀ a b c d, G.Adj a b → G.Adj a c → G.Adj a d → G.Adj b c → G.Adj b d → G.Adj c d → False
  spindle : ∀ v z z' u w u' w', G.Adj u w → G.Adj v u → G.Adj v w → G.Adj z u → G.Adj z w →
    G.Adj u' w' → G.Adj v u' → G.Adj v w' → G.Adj z' u' → G.Adj z' w' → G.Adj z z' →
    z ≠ v → z' ≠ v → u ≠ u' → u ≠ w' → w ≠ u' → w ≠ w' → False
  ind : ∀ S, Ind G S → #S ≤ A

/-- The bound on the size of a set by its independence number and its edges (Turán). -/
theorem turan (G : SimpleGraph V) (S : Finset V) : ∀ a : ℕ, (∀ T ⊆ S, Ind G T → #T ≤ a) →
    #S ^ 2 ≤ a * (#S + ∑ u ∈ S, #(nb G u ∩ S)) := by
  induction S using Finset.strongInduction with
  | H S ih =>
  intro a ha
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨v, hv, hmin⟩ := exists_min_image S (fun u => #(nb G u ∩ S)) hS
  set d := #(nb G v ∩ S) with hd
  set C := insert v (nb G v ∩ S) with hC
  have hCS : C ⊆ S := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hv
    · exact (mem_inter.1 hx).2
  have hCc : #C = d + 1 := by
    rw [hC, card_insert_of_notMem]
    simp
  set S' := S \ C with hS'
  have hss : S' ⊂ S := by
    refine ⟨sdiff_subset, fun h => ?_⟩
    have := h hv
    simp [hS', hC] at this
  have hvS' : ∀ x ∈ S', x ≠ v ∧ ¬ G.Adj v x := by
    intro x hx
    simp only [hS', hC, mem_sdiff, mem_insert, mem_inter, mem_nb, not_or, not_and] at hx
    exact ⟨hx.2.1, fun h => hx.2.2 h hx.1⟩
  have hins : ∀ T ⊆ S', Ind G T → #T + 1 ≤ a := by
    intro T hT hTi
    have hvT : v ∉ T := fun h => (hvS' v (hT h)).1 rfl
    rw [← card_insert_of_notMem hvT]
    apply ha
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hv
      · exact hss.1 (hT hx)
    · intro x hx y hy
      rcases mem_insert.1 hx with h | h <;> rcases mem_insert.1 hy with h' | h'
      · subst h; subst h'; exact G.loopless.irrefl _
      · subst h; exact (hvS' y (hT h')).2
      · subst h'; exact fun e => (hvS' x (hT h)).2 e.symm
      · exact hTi x h y h'
  have ha1 : 1 ≤ a := by simpa using hins ∅ (empty_subset _) (by simp [Ind])
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have h1 := ih S' hss b (fun T hT hTi => by have := hins T hT hTi; omega)
  have hcard : #S = #S' + (d + 1) := by
    rw [hS', card_sdiff_of_subset hCS, hCc]
    have := card_le_card hCS
    omega
  have hsum : (d + 1) * d + ∑ u ∈ S', #(nb G u ∩ S') ≤ ∑ u ∈ S, #(nb G u ∩ S) := by
    rw [← sum_sdiff hCS, add_comm]
    refine Nat.add_le_add (sum_le_sum fun x _ => card_le_card (inter_subset_inter_left hss.1)) ?_
    rw [← hCc, ← smul_eq_mul]
    exact card_nsmul_le_sum _ _ _ fun x hx => hmin x (hCS hx)
  rw [hcard]
  set m := #S'
  set W := ∑ u ∈ S', #(nb G u ∩ S')
  refine le_trans ?_ (Nat.mul_le_mul_left (b + 1) (Nat.add_le_add_left hsum (m + (d + 1))))
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have : m = 0 := by
      have := h1
      simp only [zero_mul, nonpos_iff_eq_zero] at this
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    rw [this]; nlinarith
  · have key : b * (m + (d + 1)) ^ 2 ≤ b * ((b + 1) * (m + (d + 1) + ((d + 1) * d + W))) := by
      have h2 : (b + 1) * m ^ 2 ≤ (b + 1) * (b * (m + W)) := Nat.mul_le_mul_left _ h1
      zify at h2 ⊢
      nlinarith [sq_nonneg ((m : ℤ) - b * (d + 1))]
    exact Nat.le_of_mul_le_mul_left key hb

/-- The case of bounded degrees. -/
theorem card_le_of_degree (G : SimpleGraph V) (S : Finset V) (a D : ℕ)
    (ha : ∀ T ⊆ S, Ind G T → #T ≤ a) (hD : ∀ u ∈ S, #(nb G u ∩ S) ≤ D) : #S ≤ a * (D + 1) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have h := turan G S a ha
  have h2 : ∑ u ∈ S, #(nb G u ∩ S) ≤ #S * D := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hD
  have h3 : #S * #S ≤ #S * (a * (D + 1)) := by
    calc #S * #S = #S ^ 2 := by ring
      _ ≤ _ := h
      _ ≤ a * (#S + #S * D) := by gcongr
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_left h3 hS.card_pos

/-- A set without a triangle has an independent subset of about the square root of its size. -/
theorem exists_ind_of_triangleFree (G : SimpleGraph V) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → G.Adj y z → False) :
    ∃ J ⊆ S, Ind G J ∧ #S ≤ #J * (#J + 1) := by
  obtain ⟨J, hJ, hmax⟩ := exists_max_image (S.powerset.filter (Ind G)) card
    ⟨∅, by simp [Ind]⟩
  simp only [mem_filter, mem_powerset] at hJ hmax
  refine ⟨J, hJ.1, hJ.2, card_le_of_degree G S _ _ (fun T hT hi => hmax T ⟨hT, hi⟩) ?_⟩
  intro u hu
  refine hmax _ ⟨inter_subset_right, ?_⟩
  intro x hx y hy hxy
  simp only [mem_inter, mem_nb] at hx hy
  exact hS u hu x hx.2 y hy.2 hx.1 hy.1 hxy

/-- Greedy choice with weights, for an arbitrary symmetric conflict relation. -/
theorem greedy {P : Type*} (R : P → P → Prop) (hR : ∀ x y, R x y → R y x) (f : P → ℕ) (d : ℕ)
    (S : Finset P) (hd : ∀ x ∈ S, #(S.filter (R x)) ≤ d) :
    ∃ M ⊆ S, (∀ x ∈ M, ∀ y ∈ M, x ≠ y → ¬ R x y) ∧ ∑ x ∈ S, f x ≤ (d + 1) * ∑ x ∈ M, f x := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, by simp⟩
  obtain ⟨v, hv, hmax⟩ := exists_max_image S f hS
  set C := insert v (S.filter (R v)) with hC
  have hCS : C ⊆ S := by
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hv
    · exact (mem_filter.1 hx).1
  have hss : S \ C ⊂ S := ⟨sdiff_subset, fun h => by simpa [hC] using h hv⟩
  obtain ⟨M, hM, hi, hsum⟩ := ih (S \ C) hss fun x hx =>
    (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hd x (hss.1 hx))
  have hvM : v ∉ M := fun h => by simpa [hC] using hM h
  have hnR : ∀ x ∈ M, ¬ R v x := fun x hx h => by
    have := hM hx
    simp only [hC, mem_sdiff, mem_insert, mem_filter, not_or, not_and] at this
    exact this.2.2 this.1 h
  refine ⟨insert v M, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hv
    · exact hss.1 (hM hx)
  · intro x hx y hy hxy
    rcases mem_insert.1 hx with h | h <;> rcases mem_insert.1 hy with h' | h'
    · exact absurd (h.trans h'.symm) hxy
    · subst h; exact hnR y h'
    · subst h'; exact fun e => hnR x h (hR _ _ e)
    · exact hi x h y h' hxy
  · rw [sum_insert hvM, ← sum_sdiff hCS, mul_add, add_comm]
    gcongr
    calc ∑ x ∈ C, f x ≤ #C * f v := by
          rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun x hx => hmax x (hCS hx)
      _ ≤ (d + 1) * f v := by
          gcongr
          exact (card_insert_le _ _).trans (Nat.succ_le_succ (hd v hv))

/-! ### Neighborhoods in a good graph -/

variable {G : SimpleGraph V} {A : ℕ}

theorem Good.common_ind (h : Good G A) {u w : V} (huw : G.Adj u w) : Ind G (nb G u ∩ nb G w) := by
  intro x hx y hy hxy
  simp only [mem_inter, mem_nb] at hx hy
  exact h.four u w x y huw hx.1 hy.1 hx.2 hy.2 hxy

theorem Good.common (h : Good G A) {u w : V} (huw : G.Adj u w) : #(nb G u ∩ nb G w) ≤ A :=
  h.ind _ (h.common_ind huw)

theorem Good.card_nb (h : Good G A) (v : V) : #(nb G v) ≤ A * (A + 1) :=
  card_le_of_degree G _ _ _ (fun T _ hT => h.ind T hT) fun u hu => by
    rw [inter_comm]; exact h.common (mem_nb.1 hu)

theorem Good.exists_ind (h : Good G A) (w : V) {S : Finset V} (hS : S ⊆ nb G w) :
    ∃ J ⊆ S, Ind G J ∧ #S ≤ #J * (#J + 1) :=
  exists_ind_of_triangleFree G S fun x hx y hy z hz hxy hxz hyz =>
    h.four w x y z (mem_nb.1 (hS hx)) (mem_nb.1 (hS hy)) (mem_nb.1 (hS hz)) hxy hxz hyz

/-! ### Expansion -/

/-- Every nonempty independent subset of `X` has more than `p` times its size in neighbors within
`X`. -/
def Expands (G : SimpleGraph V) (p : ℕ) (X : Finset V) : Prop :=
  ∀ J ⊆ X, Ind G J → J.Nonempty → p * #J < #(X.filter fun z => ∃ x ∈ J, G.Adj x z)

omit [Fintype V] in
/-- The deletion rule of Section 1. -/
theorem exists_expands (G : SimpleGraph V) (p a : ℕ) (X : Finset V) (ha : ∀ T, Ind G T → #T ≤ a) :
    ∃ Y ⊆ X, Expands G p Y ∧ #(X \ Y) ≤ (p + 1) * a := by
  let N : Finset V → Finset V → Finset V := fun X J => X.filter fun z => ∃ x ∈ J, G.Adj x z
  obtain ⟨J, hJ, hmax⟩ := exists_max_image
    (X.powerset.filter fun J => Ind G J ∧ #(N X J) ≤ p * #J) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp [Ind], by simp [N]⟩⟩
  simp only [mem_filter, mem_powerset] at hJ hmax
  obtain ⟨hJX, hJi, hJn⟩ := hJ
  refine ⟨X \ (J ∪ N X J), sdiff_subset, ?_, ?_⟩
  · intro K hK hKi hKn
    by_contra hcon
    have hKX : K ⊆ X := hK.trans sdiff_subset
    have hKJ : ∀ y ∈ K, y ∉ J ∧ ∀ x ∈ J, ¬ G.Adj x y := by
      intro y hy
      have := hK hy
      simp only [N, mem_sdiff, mem_union, mem_filter, not_or, not_and, not_exists] at this
      exact ⟨this.2.1, fun x hx => this.2.2 this.1 x hx⟩
    have hdis : Disjoint J K := disjoint_right.2 fun y hy => (hKJ y hy).1
    have h1 := hmax (J ∪ K) ⟨union_subset hJX hKX, ?_, ?_⟩
    · rw [card_union_of_disjoint hdis] at h1
      have := hKn.card_pos
      omega
    · intro x hx y hy
      rcases mem_union.1 hx with h | h <;> rcases mem_union.1 hy with h' | h'
      · exact hJi x h y h'
      · exact (hKJ y h').2 x h
      · exact fun e => (hKJ x h).2 y h' e.symm
      · exact hKi x h y h'
    · have hsub : N X (J ∪ K) ⊆ N X J ∪ N (X \ (J ∪ N X J)) K := by
        intro z hz
        obtain ⟨hzX, x, hx, hxz⟩ := mem_filter.1 hz
        by_cases hzJ : z ∈ N X J
        · exact mem_union_left _ hzJ
        have hxK : x ∈ K := by
          rcases mem_union.1 hx with h | h
          · exact absurd (mem_filter.2 ⟨hzX, x, h, hxz⟩) hzJ
          · exact h
        refine mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨hzX, ?_⟩, x, hxK, hxz⟩)
        rw [mem_union, not_or]
        exact ⟨fun h => (hKJ x hxK).2 z h hxz.symm, hzJ⟩
      calc #(N X (J ∪ K)) ≤ _ := (card_le_card hsub).trans (card_union_le _ _)
        _ ≤ p * #J + p * #K := Nat.add_le_add hJn (not_lt.1 hcon)
        _ = p * #(J ∪ K) := by rw [card_union_of_disjoint hdis, mul_add]
  · calc #(X \ (X \ (J ∪ N X J))) ≤ #(J ∪ N X J) := by
          apply card_le_card
          intro x hx
          simp only [mem_sdiff, not_and, not_not] at hx
          exact hx.2 hx.1
      _ ≤ #J + p * #J := (card_union_le _ _).trans (Nat.add_le_add_left hJn _)
      _ = (p + 1) * #J := by ring
      _ ≤ _ := by gcongr; exact ha J hJi

/-- Expansion of single vertices bounds the size of the set by its edges. -/
theorem Expands.card_le {p : ℕ} {X : Finset V} (h : Expands G p X) :
    p * #X ≤ ∑ x ∈ X, #(X ∩ nb G x) := by
  rw [mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun x hx => ?_
  have := h {x} (by simpa using hx) (by simp [Ind]) (by simp)
  have e : (X.filter fun z => ∃ y ∈ ({x} : Finset V), G.Adj y z) = X ∩ nb G x := by
    ext; simp
  rw [e] at this
  simpa using this.le

/-- Hall's theorem gives every column its own `p` labels, none equal to `v`. -/
theorem exists_cells {p : ℕ} {X W : Finset V} (h : Expands G p X) (hW : W ⊆ X) (hi : Ind G W)
    (v : V) : ∃ cell : V → Finset V, (∀ w ∈ W, cell w ⊆ (X ∩ nb G w).erase v ∧ #(cell w) = p) ∧
      ∀ w ∈ W, ∀ w' ∈ W, w ≠ w' → Disjoint (cell w) (cell w') := by
  have hall := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun i : W × Fin p => (X ∩ nb G i.1).erase v)).1 ?_
  · obtain ⟨f, hf, hfm⟩ := hall
    refine ⟨fun w => if hw : w ∈ W then univ.image fun i : Fin p => f (⟨w, hw⟩, i) else ∅, ?_, ?_⟩
    · intro w hw
      simp only [hw, dite_true]
      refine ⟨?_, ?_⟩
      · intro z hz
        obtain ⟨i, -, rfl⟩ := mem_image.1 hz
        exact hfm (⟨w, hw⟩, i)
      · rw [card_image_of_injective _ fun i j hij => by simpa using hf hij]; simp
    · intro w hw w' hw' hne
      simp only [hw, hw', dite_true]
      rw [disjoint_left]
      intro z hz hz'
      obtain ⟨i, -, rfl⟩ := mem_image.1 hz
      obtain ⟨j, -, hj⟩ := mem_image.1 hz'
      have := hf hj
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at this
      exact hne this.1.symm
  · intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    set J : Finset V := s.image fun i => (i.1 : V) with hJ
    have hJW : J ⊆ W := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      exact i.1.2
    have h1 := h J (hJW.trans hW) (hi.mono hJW) (hs.image _)
    have h2 : #s ≤ p * #J := by
      have : s ⊆ (s.image Prod.fst) ×ˢ (univ : Finset (Fin p)) := by
        intro i his
        simp only [mem_product, mem_univ, and_true]
        exact mem_image_of_mem _ his
      calc #s ≤ _ := card_le_card this
        _ = #(s.image Prod.fst) * p := by simp [card_product]
        _ = #J * p := by
            rw [hJ, ← card_image_of_injective (s.image Prod.fst) Subtype.val_injective, image_image]
            rfl
        _ = _ := mul_comm _ _
    have h3 : (X.filter fun z => ∃ x ∈ J, G.Adj x z).erase v ⊆
        s.biUnion fun i => (X ∩ nb G i.1).erase v := by
      intro z hz
      simp only [mem_erase, mem_filter] at hz
      obtain ⟨hzv, hzX, x, hx, hxz⟩ := hz
      obtain ⟨i, his, rfl⟩ := mem_image.1 hx
      exact mem_biUnion.2 ⟨i, his, by simp [hzv, hzX, hxz]⟩
    have h4 := card_le_card h3
    have h5 := pred_card_le_card_erase (s := X.filter fun z => ∃ x ∈ J, G.Adj x z) (a := v)
    omega

end Erdos813LocalTriangle
