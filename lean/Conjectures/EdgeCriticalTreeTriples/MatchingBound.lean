import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Graphs of maximum degree five without five disjoint edges
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {α : Type*} [DecidableEq α] {G : SimpleGraph α}

/-- `S` is the vertex set of a matching of `G`. -/
inductive Matchable (G : SimpleGraph α) : Finset α → Prop
  | empty : Matchable G ∅
  | pair {S : Finset α} {x y : α} : Matchable G S → x ∉ S → y ∉ S → G.Adj x y →
      Matchable G (insert x (insert y S))

/-- A pairing of the vertices of `S` along edges. -/
def IsMate (G : SimpleGraph α) (S : Finset α) (μ : α → α) : Prop :=
  ∀ x ∈ S, μ x ∈ S ∧ μ (μ x) = x ∧ G.Adj x (μ x)

lemma Matchable.exists_mate {S : Finset α} (h : Matchable G S) : ∃ μ, IsMate G S μ := by
  induction h with
  | empty => exact ⟨id, by simp [IsMate]⟩
  | @pair S x y _ hx hy hxy ih =>
    obtain ⟨μ, hμ⟩ := ih
    refine ⟨fun v => if v = x then y else if v = y then x else μ v, fun v hv => ?_⟩
    have hne := hxy.ne
    by_cases h1 : v = x
    · subst h1; simp [hne.symm, hxy]
    by_cases h2 : v = y
    · subst h2; simp [h1, hxy.symm]
    have hvS : v ∈ S := by simpa [h1, h2] using hv
    obtain ⟨a1, a2, a3⟩ := hμ v hvS
    have h3 : μ v ≠ x := fun h => hx (h ▸ a1)
    have h4 : μ v ≠ y := fun h => hy (h ▸ a1)
    simp [h1, h2, h3, h4, a1, a2, a3]

lemma IsMate.matchable {μ : α → α} (n : ℕ) :
    ∀ S : Finset α, #S = n → IsMate G S μ → Matchable G S := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hS h
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact .empty
    obtain ⟨a1, a2, a3⟩ := h x hx
    have hm : μ x ∈ S.erase x := mem_erase.2 ⟨a3.ne.symm, a1⟩
    have h1 : insert x (insert (μ x) ((S.erase x).erase (μ x))) = S := by
      rw [insert_erase hm, insert_erase hx]
    rw [← h1]
    refine .pair (ih _ ?_ _ rfl ?_) (by simp) (by simp) a3
    · rw [card_erase_of_mem hm, card_erase_of_mem hx, ← hS]
      have := card_pos.2 ⟨x, hx⟩; omega
    · intro v hv
      simp only [mem_erase] at hv ⊢
      obtain ⟨b1, b2, b3⟩ := h v hv.2.2
      refine ⟨⟨fun h => hv.2.1 ?_, fun h => hv.1 ?_, b1⟩, b2, b3⟩
      · rw [← b2, h, a2]
      · rw [← b2, h]

lemma IsMate.erase {S : Finset α} {μ : α → α} (h : IsMate G S μ) {x : α} (hx : x ∈ S) :
    IsMate G ((S.erase x).erase (μ x)) μ := by
  obtain ⟨-, a2, -⟩ := h x hx
  intro v hv
  simp only [mem_erase] at hv ⊢
  obtain ⟨b1, b2, b3⟩ := h v hv.2.2
  refine ⟨⟨fun h => hv.2.1 ?_, fun h => hv.1 ?_, b1⟩, b2, b3⟩
  · rw [← b2, h, a2]
  · rw [← b2, h]

lemma IsMate.card_erase {S : Finset α} {μ : α → α} (h : IsMate G S μ) {x : α} (hx : x ∈ S) :
    #((S.erase x).erase (μ x)) + 2 = #S := by
  obtain ⟨a1, -, a3⟩ := h x hx
  rw [card_erase_of_mem (mem_erase.2 ⟨a3.ne.symm, a1⟩), card_erase_of_mem hx]
  have := one_lt_card.2 ⟨x, hx, μ x, a1, a3.ne⟩
  omega

/-- A matching of the largest size has no augmenting path with three edges. -/
lemma IsMate.aug_three {S : Finset α} {μ : α → α} (h : IsMate G S μ)
    (hmax : ∀ S', Matchable G S' → #S' ≤ #S) {x o o' : α} (hx : x ∈ S) (ho : o ∉ S) (ho' : o' ∉ S)
    (h1 : G.Adj x o) (h2 : G.Adj (μ x) o') : o = o' := by
  by_contra hne
  obtain ⟨a1, a2, a3⟩ := h x hx
  have m1 := IsMate.matchable _ _ rfl (h.erase hx)
  have hc := h.card_erase hx
  set S₀ := (S.erase x).erase (μ x)
  have e1 : x ∉ S₀ := by simp [S₀]
  have e2 : μ x ∉ S₀ := by simp [S₀]
  have e3 : o ∉ S₀ := by simp [S₀, ho]
  have e4 : o' ∉ S₀ := by simp [S₀, ho']
  have n1 : x ≠ o := fun h => ho (h ▸ hx)
  have n2 : x ≠ o' := fun h => ho' (h ▸ hx)
  have n3 : μ x ≠ o := fun h => ho (h ▸ a1)
  have n4 : μ x ≠ o' := fun h => ho' (h ▸ a1)
  have m2 := (m1.pair e1 e3 h1).pair (x := μ x) (y := o') (by simp [a3.ne.symm, n3, e2])
    (by simp [n2.symm, Ne.symm hne, e4]) h2
  have := hmax _ m2
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem] at this
  · omega
  all_goals simp [a3.ne.symm, n1, n2.symm, n3, n4, Ne.symm hne, e1, e2, e3, e4]

/-- A matching of the largest size has no augmenting path with five edges. -/
lemma IsMate.aug_five {S : Finset α} {μ : α → α} (h : IsMate G S μ)
    (hmax : ∀ S', Matchable G S' → #S' ≤ #S) {x y o o' : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : y ≠ x) (hxy' : y ≠ μ x) (ho : o ∉ S) (ho' : o' ∉ S)
    (h1 : G.Adj x o) (h2 : G.Adj (μ x) y) (h3 : G.Adj (μ y) o') : o = o' := by
  by_contra hne
  obtain ⟨a1, a2, a3⟩ := h x hx
  obtain ⟨b1, b2, b3⟩ := h y hy
  have hy' : y ∈ (S.erase x).erase (μ x) := by simp [hxy, hxy', hy]
  have hm := (h.erase hx).erase hy'
  have m1 := IsMate.matchable _ _ rfl hm
  have hc := h.card_erase hx
  have hc' := (h.erase hx).card_erase hy'
  set S₀ := (((S.erase x).erase (μ x)).erase y).erase (μ y) with hS₀
  have n5 : μ y ≠ x := fun h => hxy' (by rw [← b2, h])
  have n6 : μ y ≠ μ x := fun h => hxy (by rw [← b2, h, a2])
  have e1 : x ∉ S₀ := by simp [S₀]
  have e2 : μ x ∉ S₀ := by simp [S₀]
  have e5 : y ∉ S₀ := by simp [S₀]
  have e6 : μ y ∉ S₀ := by simp [S₀]
  have e3 : o ∉ S₀ := by simp [S₀, ho]
  have e4 : o' ∉ S₀ := by simp [S₀, ho']
  have n1 : ∀ v ∈ S, v ≠ o ∧ v ≠ o' := fun v hv =>
    ⟨fun h => ho (h ▸ hv), fun h => ho' (h ▸ hv)⟩
  have p1 := n1 x hx
  have p2 := n1 _ a1
  have p3 := n1 y hy
  have p4 := n1 _ b1
  have m2 := (m1.pair e1 e3 h1).pair (x := μ x) (y := y) (by simp [a3.ne.symm, p2.1, e2])
    (by simp [hxy, p3.1, e5]) h2
  have m3 := m2.pair (x := μ y) (y := o') (by simp [n6, b3.ne.symm, n5, p4.1, e6])
    (by simp [p2.2.symm, p3.2.symm, p1.2.symm, Ne.symm hne, e4]) h3
  have := hmax _ m3
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
    card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem] at this
  · omega
  all_goals simp [a3.ne.symm, b3.ne.symm, n5, n6, hxy, hxy'.symm, p1.1, p2, p3, p4, p2.2.symm,
    p3.2.symm, p1.2.symm, Ne.symm hne, e1, e2, e3, e4, e5, e6]

/-- The number of neighbours in a set. -/
def nbIn (G : SimpleGraph α) [DecidableRel G.Adj] (x : α) (A : Finset α) : ℕ := #{y ∈ A | G.Adj x y}

omit [DecidableEq α] in
lemma sum_nbIn_comm [DecidableRel G.Adj] (A B : Finset α) :
    ∑ x ∈ A, nbIn G x B = ∑ y ∈ B, nbIn G y A := by
  simp only [nbIn, card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp only [G.adj_comm]

lemma nbIn_union [DecidableRel G.Adj] (x : α) {A B : Finset α} (h : Disjoint A B) :
    nbIn G x (A ∪ B) = nbIn G x A + nbIn G x B := by
  rw [nbIn, filter_union, card_union_of_disjoint (disjoint_filter_filter h)]; rfl

omit [DecidableEq α] in
lemma nbIn_eq_zero [DecidableRel G.Adj] {x : α} {A : Finset α} (h : ∀ y ∈ A, ¬ G.Adj x y) :
    nbIn G x A = 0 := by
  rw [nbIn, card_eq_zero, filter_eq_empty_iff]; exact fun y hy => h y hy

omit [DecidableEq α] in
lemma nbIn_pos [DecidableRel G.Adj] {x : α} {A : Finset α} (h : 0 < nbIn G x A) :
    ∃ y ∈ A, G.Adj x y := by
  obtain ⟨y, hy⟩ := card_pos.1 h; exact ⟨y, (mem_filter.1 hy).1, (mem_filter.1 hy).2⟩

omit [DecidableEq α] in
lemma nbIn_le [DecidableRel G.Adj] (x : α) (A : Finset α) : nbIn G x A ≤ #A :=
  card_le_card (filter_subset _ _)

/-- **The edge bound.** On at least ten vertices, a graph with all degrees at most five and no
five disjoint edges has degree sum below `4 z + 8`. -/
theorem degree_sum_bound [Fintype α] [DecidableRel G.Adj] (hz : 10 ≤ Fintype.card α)
    (hdeg : ∀ x, nbIn G x univ ≤ 5) (hM : ∀ S, Matchable G S → #S ≤ 8) :
    ∑ x, nbIn G x univ < 4 * Fintype.card α + 8 := by
  classical
  obtain ⟨S, hS, hmax⟩ := exists_max_image ({S | Matchable G S} : Finset (Finset α)) card
    ⟨∅, by simpa using Matchable.empty⟩
  simp only [mem_filter, mem_univ, true_and] at hS hmax
  obtain ⟨μ, hμ⟩ := hS.exists_mate
  have hS8 := hM S hS
  let O := Sᶜ
  have hO : ∀ v, v ∈ O ↔ v ∉ S := fun v => mem_compl
  have hOO : ∀ v ∈ O, ∀ w ∈ O, ¬ G.Adj v w := by
    intro v hv w hw h
    rw [hO] at hv hw
    have := hmax _ (hS.pair hv hw h)
    rw [card_insert_of_notMem (by simp [h.ne, hv]), card_insert_of_notMem hw] at this
    omega
  let U := {x ∈ S | 2 ≤ nbIn G x O}
  have hU : ∀ x ∈ U, x ∈ S ∧ ∀ o', ∃ o, o ∉ S ∧ o ≠ o' ∧ G.Adj x o := by
    intro x hx
    obtain ⟨hx, h2⟩ := mem_filter.1 hx
    refine ⟨hx, fun o' => ?_⟩
    obtain ⟨o, ho, hne⟩ := exists_mem_ne (lt_of_lt_of_le one_lt_two h2) o'
    exact ⟨o, (hO o).1 (mem_filter.1 ho).1, hne, (mem_filter.1 ho).2⟩
  let Q := U.image μ
  have hQ : ∀ v ∈ Q, μ v ∈ U ∧ v ∈ S ∧ μ (μ v) = v := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    have := hμ u (hU u hu).1
    exact ⟨by rwa [this.2.1], this.1, by rw [this.2.1]⟩
  have hQO : ∀ v ∈ Q, ∀ o ∈ O, ¬ G.Adj v o := by
    intro v hv o' ho' h
    obtain ⟨h1, h2, h3⟩ := hQ v hv
    obtain ⟨o, ho, hne, hadj⟩ := (hU _ h1).2 o'
    exact hne (hμ.aug_three hmax (hU _ h1).1 ho ((hO _).1 ho') hadj (by rwa [h3]))
  have hUQ : Disjoint U Q := by
    rw [disjoint_left]
    intro v hv hv'
    obtain ⟨o, ho, -, h⟩ := (hU v hv).2 v
    exact hQO v hv' o ((hO o).2 ho) h
  -- a pair next to a partner of `U` has no outside neighbour at its other end
  have hxQ : ∀ x ∈ S, x ∉ U → ∀ v ∈ Q, G.Adj v x → nbIn G (μ x) O = 0 := by
    intro x hx hxU v hv h
    obtain ⟨h1, h2, h3⟩ := hQ v hv
    refine nbIn_eq_zero fun o' ho' h' => ?_
    obtain ⟨o, ho, hne, hadj⟩ := (hU _ h1).2 o'
    refine hne (hμ.aug_five hmax (hU _ h1).1 hx ?_ ?_ ho ((hO _).1 ho') hadj (by rwa [h3]) h')
    · rintro rfl; exact hxU h1
    · rw [h3]; exact h.ne.symm
  have hQQ : ∀ v ∈ Q, ∀ w ∈ Q, ¬ G.Adj v w := by
    intro v hv w hw h
    have h1 := hxQ w (hQ w hw).2.1 (disjoint_right.1 hUQ hw) v hv h
    have h2 := (mem_filter.1 (hQ w hw).1).2
    omega
  let I := O ∪ Q
  have hOQ : Disjoint O Q := by
    rw [disjoint_left]; exact fun v hv hv' => (hO v).1 hv (hQ v hv').2.1
  have hII : ∀ v ∈ I, ∀ w ∈ I, ¬ G.Adj v w := by
    intro v hv w hw
    rcases mem_union.1 hv with hv | hv <;> rcases mem_union.1 hw with hw | hw
    exacts [hOO v hv w hw, fun h => hQO w hw v hv h.symm, hQO v hv w hw, hQQ v hv w hw]
  let R := S \ (U ∪ Q)
  have hR : ∀ v, v ∈ R ↔ v ∈ S ∧ v ∉ U ∧ v ∉ Q := by
    intro v; simp only [R, mem_sdiff, mem_union, not_or]
  have hUS : U ⊆ S := filter_subset _ _
  have hQS : Q ⊆ S := fun v hv => (hQ v hv).2.1
  have hcQ : #Q = #U := card_image_of_injOn fun a ha b hb h => by
    rw [← (hμ a (hU a ha).1).2.1, h, (hμ b (hU b hb).1).2.1]
  have hcS : 2 * #U + #R = #S := by
    have := card_sdiff_add_card_eq_card (union_subset hUS hQS)
    rw [card_union_of_disjoint hUQ, hcQ] at this
    change #R + _ = _ at this; omega
  have hcO : #O + #S = Fintype.card α := card_compl_add_card S
  have hRμ : ∀ x ∈ R, μ x ∈ R := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (hR x).1 hx
    obtain ⟨a1, a2, a3⟩ := hμ x h1
    refine (hR _).2 ⟨a1, fun h => h3 (mem_image.2 ⟨_, h, a2⟩), fun h => h2 ?_⟩
    have := (hQ _ h).1; rwa [a2] at this
  have hco : ∀ x ∈ R, nbIn G x O ≤ 1 := by
    intro x hx
    obtain ⟨h1, h2, h3⟩ := (hR x).1 hx
    by_contra! h; exact h2 (mem_filter.2 ⟨h1, h⟩)
  have hcI : ∀ x, nbIn G x I = nbIn G x O + nbIn G x Q := fun x => nbIn_union x hOQ
  have hsum2 : 2 * ∑ x ∈ R, nbIn G x I = ∑ x ∈ R, (nbIn G x I + nbIn G (μ x) I) := by
    rw [sum_add_distrib, two_mul]; congr 1
    refine sum_nbij' μ μ hRμ hRμ (fun x hx => (hμ x ((hR x).1 hx).1).2.1)
      (fun x hx => (hμ x ((hR x).1 hx).1).2.1) fun x hx => ?_
    rw [(hμ x ((hR x).1 hx).1).2.1]
  have hv0 : ∀ x ∈ R, 0 < nbIn G x Q → nbIn G (μ x) O = 0 := by
    intro x hx h
    obtain ⟨v, hv, h⟩ := nbIn_pos h
    exact hxQ x ((hR x).1 hx).1 ((hR x).1 hx).2.1 v hv h.symm
  have hpair : ∀ x ∈ R, nbIn G x I + nbIn G (μ x) I ≤ max 2 (2 * #U) ∧
      (#U = 2 → 0 < nbIn G x O → nbIn G x I + nbIn G (μ x) I ≤ 3) := by
    intro x hx
    have h1 := hv0 x hx
    have h2 := hv0 (μ x) (hRμ x hx)
    rw [(hμ x ((hR x).1 hx).1).2.1] at h2
    have h3 := hco x hx
    have h4 := hco _ (hRμ x hx)
    have h5 := nbIn_le (G := G) x Q
    have h6 := nbIn_le (G := G) (μ x) Q
    rw [hcQ] at h5 h6
    rw [hcI, hcI]
    constructor <;> omega
  have hall : ∀ A : Finset α, ∀ x, nbIn G x univ = nbIn G x A + nbIn G x Aᶜ := by
    intro A x; rw [← nbIn_union x disjoint_compl_right, union_compl]
  -- the degree sum over the independent set
  have hIc : Iᶜ = U ∪ R := by
    ext v
    have := hO v; have := hR v
    have h1 : v ∈ U → v ∈ S := fun h => hUS h
    have h2 : v ∈ U → v ∉ Q := fun h => disjoint_left.1 hUQ h
    simp only [mem_compl, mem_union, I]; tauto
  have hUR : Disjoint U R := by
    rw [disjoint_left]; exact fun v hv hv' => ((hR v).1 hv').2.1 hv
  have hsI : ∑ x ∈ I, nbIn G x univ = ∑ x ∈ U, nbIn G x I + ∑ x ∈ R, nbIn G x I := by
    rw [← sum_union hUR, ← hIc, ← sum_nbIn_comm I Iᶜ]
    refine sum_congr rfl fun x hx => ?_
    rw [hall I x, nbIn_eq_zero (hII x hx), zero_add]
  have hsU : ∑ x ∈ U, nbIn G x I ≤ 5 * #U := by
    rw [mul_comm]
    refine sum_le_card_nsmul _ _ _ fun x _ => le_trans ?_ (hdeg x)
    rw [hall I x]; exact Nat.le_add_right _ _
  have hsIc : ∑ x ∈ Iᶜ, nbIn G x univ ≤ 5 * (#U + #R) := by
    rw [hIc, ← card_union_of_disjoint hUR, mul_comm]
    exact sum_le_card_nsmul _ _ _ fun x _ => hdeg x
  have htot : ∑ x, nbIn G x univ = ∑ x ∈ I, nbIn G x univ + ∑ x ∈ Iᶜ, nbIn G x univ :=
    (sum_add_sum_compl I _).symm
  have hsR : 2 * ∑ x ∈ R, nbIn G x I ≤ #R * max 2 (2 * #U) := by
    rw [hsum2]; exact sum_le_card_nsmul _ _ _ fun x hx => (hpair x hx).1
  by_contra! hcon
  have hmain : #S = 8 ∧ Fintype.card α = 10 ∧ (#U = 0 ∨ #U = 2) ∧ 8 ≤ ∑ x ∈ R, nbIn G x I := by
    generalize ∑ x ∈ R, nbIn G x I = r at *
    generalize ∑ x ∈ U, nbIn G x I = r' at *
    have hu : #U ≤ 4 := by omega
    generalize #U = a at *
    interval_cases a <;> simp at hsR <;> omega
  obtain ⟨h8, h10, hU02, hR8⟩ := hmain
  rcases hU02 with hU0 | hU2
  · -- every matched vertex sees exactly one of the two remaining vertices
    have hQ0 : Q = ∅ := card_eq_zero.1 (hcQ.trans hU0)
    have hU0' : U = ∅ := card_eq_zero.1 hU0
    have hRS : R = S := by simp [R, hU0', hQ0]
    have hIO : I = O := by simp [I, hQ0]
    rw [hRS, hIO] at hR8
    rw [hRS] at hco
    have hone : ∀ x ∈ S, nbIn G x O = 1 := by
      intro x hx
      by_contra hne
      have : ∑ x ∈ S, nbIn G x O < ∑ x ∈ S, 1 :=
        sum_lt_sum hco ⟨x, hx, lt_of_le_of_ne (hco x hx) hne⟩
      simp at this; omega
    obtain ⟨o₁, o₂, hne, hO2⟩ := card_eq_two.1 (by omega : #O = 2)
    have ho₁ : o₁ ∉ S := (hO _).1 (by simp [hO2])
    have ho₂ : o₂ ∉ S := (hO _).1 (by simp [hO2])
    have hbound : ∀ o o', o ∉ S → o' ∉ S → O = {o, o'} → o ≠ o' →
        ∑ x ∈ S with G.Adj x o, nbIn G x univ ≤ nbIn G o univ * nbIn G o univ := by
      intro o o' ho ho' hOo hoo
      have e0 : ∀ x ∈ S, G.Adj x o ∨ G.Adj x o' := by
        intro x hx
        obtain ⟨p, hp, h⟩ := nbIn_pos (by rw [hone x hx]; norm_num : 0 < nbIn G x O)
        rw [hOo] at hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [h]
      have e1 : ({x ∈ S | G.Adj x o} : Finset α) = ({x | G.Adj o x} : Finset α) := by
        ext x
        simp only [mem_filter, mem_univ, true_and, G.adj_comm o x, and_iff_right_iff_imp]
        intro h
        by_contra hx
        exact hOO x ((hO x).2 hx) o ((hO o).2 ho) h
      have e2 : ∀ x ∈ ({x ∈ S | G.Adj x o} : Finset α), nbIn G x univ ≤ nbIn G o univ := by
        intro x hx
        obtain ⟨hxS, hxo⟩ := mem_filter.1 hx
        have hsub : ({y | G.Adj x y} : Finset α) ⊆ insert o (({y | G.Adj o y} : Finset α).erase x) := by
          intro y hy
          have hxy : G.Adj x y := by simpa using hy
          simp only [mem_insert, mem_erase, mem_filter, mem_univ, true_and]
          by_cases hyo : y = o
          · exact .inl hyo
          refine .inr ⟨hxy.ne.symm, ?_⟩
          have hyo' : y ≠ o' := by
            rintro rfl
            have : #({o, y} : Finset α) ≤ nbIn G x O := by
              refine card_le_card fun v hv => mem_filter.2 ⟨by rwa [hOo], ?_⟩
              simp only [mem_insert, mem_singleton] at hv
              rcases hv with rfl | rfl <;> assumption
            rw [card_pair hoo, hone x hxS] at this; omega
          have hyS : y ∈ S := by
            by_contra h
            have := (hO y).2 h
            rw [hOo] at this; simp [hyo, hyo'] at this
          -- the partner of `x` sees `o`
          obtain ⟨b1, b2, b3⟩ := hμ x hxS
          have h1 : G.Adj (μ x) o := by
            rcases e0 _ b1 with h | h
            · exact h
            · exact absurd (hμ.aug_three hmax hxS ho ho' hxo h) hoo
          by_cases hym : y = μ x
          · rw [hym]; exact h1.symm
          rcases e0 y hyS with h | h
          · exact h.symm
          obtain ⟨c1, c2, c3⟩ := hμ y hyS
          have h2 : G.Adj (μ y) o' := by
            rcases e0 _ c1 with h' | h'
            · exact absurd (hμ.aug_three hmax hyS ho' ho h h').symm hoo
            · exact h'
          exact absurd (hμ.aug_five hmax b1 hyS hym (by rw [b2]; exact hxy.ne.symm) ho ho' h1
            (by rw [b2]; exact hxy) h2) hoo
        refine (card_le_card hsub).trans ((card_insert_le _ _).trans ?_)
        have hx' : x ∈ ({y | G.Adj o y} : Finset α) := by simpa using hxo.symm
        rw [card_erase_of_mem hx']
        have := card_pos.2 ⟨x, hx'⟩
        change _ ≤ #{y | G.Adj o y}; omega
      refine (sum_le_card_nsmul _ _ _ e2).trans ?_
      exact Nat.mul_le_mul_right _ (card_le_card e1.subset)
    have b1 := hbound o₁ o₂ ho₁ ho₂ hO2 hne
    have b2 := hbound o₂ o₁ ho₂ ho₁ (by rw [hO2, Finset.pair_comm]) hne.symm
    have hS : ∑ x ∈ S, nbIn G x univ ≤ ∑ x ∈ S with G.Adj x o₁, nbIn G x univ +
        ∑ x ∈ S with G.Adj x o₂, nbIn G x univ := by
      rw [sum_filter, sum_filter, ← sum_add_distrib]
      refine sum_le_sum fun x hx => ?_
      obtain ⟨p, hp, h⟩ := nbIn_pos (by rw [hone x hx]; norm_num : 0 < nbIn G x O)
      rw [hO2] at hp; simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl <;> simp [h]
    have hOs : ∑ x ∈ O, nbIn G x univ = 8 := by
      have h1 : ∑ x ∈ O, nbIn G x univ = ∑ x ∈ O, nbIn G x S := by
        refine sum_congr rfl fun x hx => ?_
        rw [hall O x, nbIn_eq_zero (hOO x hx), zero_add, compl_compl]
      rw [h1, sum_nbIn_comm, sum_congr rfl hone]; simp [h8]
    have htot' : ∑ x, nbIn G x univ = ∑ x ∈ S, nbIn G x univ + ∑ x ∈ O, nbIn G x univ :=
      (sum_add_sum_compl S _).symm
    rw [hO2, sum_pair hne] at hOs
    have d1 := hdeg o₁
    have d2 := hdeg o₂
    have hOs' : ∑ x ∈ O, nbIn G x univ = 8 := by rw [hO2, sum_pair hne, hOs]
    generalize nbIn G o₁ univ = p₁ at *
    generalize nbIn G o₂ univ = p₂ at *
    interval_cases p₁ <;> interval_cases p₂ <;> omega
  · -- the two remaining vertices only see `U`
    have h1 : ∀ x ∈ R, nbIn G x O = 0 := by
      intro x hx
      by_contra hne
      have h2 : ∑ x ∈ R, (nbIn G x I + nbIn G (μ x) I) < ∑ x ∈ R, 4 := by
        refine sum_lt_sum (fun y hy => ?_) ⟨x, hx, ?_⟩
        · have := (hpair y hy).1; rw [hU2] at this; simpa using this
        · have := (hpair x hx).2 hU2 (Nat.pos_of_ne_zero hne); omega
      rw [← hsum2, sum_const, smul_eq_mul] at h2
      omega
    have h2 : ∑ x ∈ O, nbIn G x univ ≤ 4 := by
      have h3 : ∀ x ∈ O, nbIn G x univ ≤ 2 := by
        intro x hx
        rw [← hU2]
        refine card_le_card fun y hy => ?_
        have hxy : G.Adj x y := by simpa using hy
        by_contra hyU
        have hyS : y ∈ S := by
          by_contra h; exact hOO x hx y ((hO y).2 h) hxy
        by_cases hyQ : y ∈ Q
        · exact hQO y hyQ x hx hxy.symm
        · have := h1 y ((hR y).2 ⟨hyS, hyU, hyQ⟩)
          exact filter_eq_empty_iff.1 (card_eq_zero.1 this) hx hxy.symm
      refine (sum_le_card_nsmul _ _ _ h3).trans ?_
      rw [show #O = 2 by omega]; simp
    have htot' : ∑ x, nbIn G x univ = ∑ x ∈ S, nbIn G x univ + ∑ x ∈ O, nbIn G x univ :=
      (sum_add_sum_compl S _).symm
    have h3 : ∑ x ∈ S, nbIn G x univ ≤ #S * 5 := sum_le_card_nsmul _ _ _ fun x _ => hdeg x
    omega

end EdgeCriticalTreeTriples
