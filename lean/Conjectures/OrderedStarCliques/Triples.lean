import Conjectures.OrderedStarCliques.Exact
import Conjectures.FullStarMatching.Cover

/-!
# Triple systems without an ordered star clique

`ContainsFP t H` says that `H` contains the triple system `F_{P,t}`. `lk H A X` is the system of
the links of the vertices of `A` on the vertex set `X`.
-/

namespace OrderedStarCliques

open Finset FullStarMatching

variable {V : Type*} [DecidableEq V]

/-- `H` contains a copy of `F_{P,t}`: distinct vertices `w₁, …, w_t, b₁, …, b_{t-1}` such that
`{b_i, w_i, w_j}` is in `H` for all `i < j`. -/
def ContainsFP (t : ℕ) (H : Finset (Finset V)) : Prop :=
  ∃ (w : Fin t → V) (b : Fin (t - 1) → V), Function.Injective w ∧ Function.Injective b ∧
    (∀ i j, b i ≠ w j) ∧ ∀ (i : Fin (t - 1)) (j : Fin t), i.val < j.val →
      ({b i, w ⟨i.val, by omega⟩, w j} : Finset V) ∈ H

/-- Third vertices of the triples on a pair. -/
def tl [Fintype V] (H : Finset (Finset V)) (x y : V) : Finset V :=
  univ.filter fun c => ({c, x, y} : Finset V) ∈ H

section
variable [Fintype V] {H : Finset (Finset V)}

@[simp] theorem mem_tl {x y c : V} : c ∈ tl H x y ↔ ({c, x, y} : Finset V) ∈ H := by simp [tl]

theorem tl_comm (x y : V) : tl H x y = tl H y x := by
  ext c; rw [mem_tl, mem_tl, pair_comm]

theorem containsFP_of_realize {k : ℕ} {S Γ : Finset V} (h : Realize (tl H) S Γ)
    (hd : Disjoint S Γ) (hk : S.card = k + 1) : ContainsFP (k + 1) H := by
  obtain ⟨w, c, hw, hc, hwS, hcΓ, ha⟩ := h.exists_fun k (by have := h.card_eq; omega)
  refine ⟨w, c, hw, hc, fun i j hij => disjoint_left.1 hd (hwS j) (hij ▸ hcΓ i), fun i j hij => ?_⟩
  exact mem_tl.1 (ha i j hij)

theorem realize_of_containsFP {k : ℕ} (h : ContainsFP (k + 1) H) :
    ∃ S Γ, Realize (tl H) S Γ ∧ Disjoint S Γ ∧ S.card = k + 1 ∧ ∀ v ∈ S ∪ Γ, 1 ≤ k → ∃ e ∈ H, v ∈ e := by
  obtain ⟨w, b, hw, hb, hd, ha⟩ := h
  refine ⟨univ.image w, univ.image b, Realize.of_fun k w b hw hb fun i j hij => mem_tl.2 (ha i j hij),
    ?_, ?_, ?_⟩
  · rw [disjoint_left]
    rintro v hv hv'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hv
    obtain ⟨j, -, hj⟩ := mem_image.1 hv'
    exact hd j i hj
  · rw [card_image_of_injective _ hw]; simp
  · intro v hv hk
    rcases mem_union.1 hv with hv | hv
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      rcases Nat.lt_or_ge i.val k with hi | hi
      · exact ⟨_, ha ⟨i, hi⟩ ⟨i + 1, by omega⟩ (Nat.lt_succ_self _), by simp⟩
      · refine ⟨_, ha ⟨0, by omega⟩ i (show 0 < i.val by omega), by simp⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hv
      exact ⟨_, ha i ⟨i + 1, by omega⟩ (Nat.lt_succ_self _), by simp⟩

end

theorem ContainsFP.mono {t : ℕ} {H H' : Finset (Finset V)} (h : ContainsFP t H) (hH : H ⊆ H') :
    ContainsFP t H' := by
  obtain ⟨w, b, h1, h2, h3, h4⟩ := h
  exact ⟨w, b, h1, h2, h3, fun i j hij => hH (h4 i j hij)⟩

/-- The link of `c ∈ A` on `X`. -/
def lk (H : Finset (Finset V)) (A X : Finset V) (c : A) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ({c.1, x.1, y.1} : Finset V) ∈ H
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem lk_free {q : ℕ} {H : Finset (Finset V)} (hH : ¬ ContainsFP (q + 1) H) {A X : Finset V}
    (hd : Disjoint A X) : ¬ HasOrderedPattern q (lk H A X) := by
  rintro ⟨w, c, hw, hc, h⟩
  refine hH ⟨fun i => (w i).1, fun i => (c i).1, Subtype.val_injective.comp hw,
    Subtype.val_injective.comp hc, fun i j hij => ?_, fun i j hij => (h i j hij).2⟩
  exact disjoint_left.1 hd (c i).2 (by
    have h1 : (c i).1 = (w j).1 := hij
    rw [h1]; exact (w j).2)

/-- Triple systems with no `F_{P,q+1}` and no `s + 1` pairwise disjoint triples. -/
def PAdmissible (s q : ℕ) (H : Finset (Finset V)) : Prop :=
  IsTripleSystem H ∧ ¬ ContainsFP (q + 1) H ∧ MatchingLE s H

/-! ### Counting triples by their trace on `A` -/

/-- Number of triples made of a pair in `A` and a vertex of `X`. -/
def two (H : Finset (Finset V)) (A X : Finset V) : ℕ :=
  ∑ P ∈ A.powersetCard 2, (X.filter fun x => insert x P ∈ H).card

/-- Triples contained in `A`. -/
def ins (H : Finset (Finset V)) (A : Finset V) : Finset (Finset V) := H.filter (· ⊆ A)

theorem two_le (H : Finset (Finset V)) (A X : Finset V) : two H A X ≤ A.card.choose 2 * X.card := by
  rw [← card_powersetCard, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun P _ => card_filter_le _ _

theorem two_split (H : Finset (Finset V)) (A : Finset V) {X Y : Finset V} (h : X ⊆ Y) :
    two H A Y ≤ two H A X + A.card.choose 2 * (Y \ X).card := by
  refine le_trans ?_ (Nat.add_le_add_left (two_le H A (Y \ X)) _)
  rw [two, two, two, ← sum_add_distrib]
  refine sum_le_sum fun P _ => ?_
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_sdiff), ← filter_union,
    union_sdiff_of_subset h]

theorem ins_le {H : Finset (Finset V)} (hH : IsTripleSystem H) (A : Finset V) :
    (ins H A).card ≤ A.card.choose 3 := by
  rw [← card_powersetCard]
  refine card_le_card fun e he => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 he
  exact mem_powersetCard.2 ⟨h2, hH e h1⟩

variable [Fintype V]

theorem card_one_le {H : Finset (Finset V)} (hH : IsTripleSystem H) (A : Finset V) :
    (H.filter fun e => (e ∩ A).card = 1).card ≤ totalEdges (lk H A Aᶜ) := by
  classical
  have h1 : (H.filter fun e => (e ∩ A).card = 1) ⊆ (univ : Finset A).biUnion fun c =>
      ((lk H A Aᶜ c).edgeFinset).image fun z : Sym2 (Aᶜ : Finset V) =>
        insert c.1 (univ.filter fun x : V => ∃ y ∈ z, y.1 = x) := by
    intro e he
    obtain ⟨he, hc⟩ := mem_filter.1 he
    obtain ⟨c, hc⟩ := card_eq_one.1 hc
    have hce : c ∈ e ∩ A := by rw [hc]; simp
    obtain ⟨hc1, hc2⟩ := mem_inter.1 hce
    obtain ⟨x, y, hxy, hxye⟩ := card_eq_two.1 (show (e.erase c).card = 2 by
      rw [card_erase_of_mem hc1, hH e he])
    have hout : ∀ z ∈ e.erase c, z ∈ Aᶜ := by
      intro z hz
      rw [mem_compl]; intro hzA
      have : z ∈ e ∩ A := mem_inter.2 ⟨mem_of_mem_erase hz, hzA⟩
      rw [hc, mem_singleton] at this
      exact ne_of_mem_erase hz this
    have hx := hout x (by rw [hxye]; simp)
    have hy := hout y (by rw [hxye]; simp)
    have hee : e = {c, x, y} := by rw [← hxye, insert_erase hc1]
    refine mem_biUnion.2 ⟨⟨c, hc2⟩, mem_univ _, mem_image.2 ⟨s(⟨x, hx⟩, ⟨y, hy⟩), ?_, ?_⟩⟩
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact ⟨fun h => hxy (congrArg Subtype.val h), hee ▸ he⟩
    · rw [hee]; congr 1
      ext z; simp [eq_comm]
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  unfold totalEdges
  refine sum_le_sum fun c _ => card_image_le.trans ?_
  rw [ncard_edgeSet]

theorem card_two_le {H : Finset (Finset V)} (hH : IsTripleSystem H) (A : Finset V) :
    (H.filter fun e => (e ∩ A).card = 2).card ≤ two H A Aᶜ := by
  have h1 : (H.filter fun e => (e ∩ A).card = 2) ⊆ (A.powersetCard 2).biUnion fun P =>
      ((Aᶜ).filter fun x => insert x P ∈ H).image fun x => insert x P := by
    intro e he
    obtain ⟨he, hc⟩ := mem_filter.1 he
    obtain ⟨x, hx⟩ := card_eq_one.1 (show (e \ A).card = 1 by
      have := card_inter_add_card_sdiff e A; rw [hH e he] at this; omega)
    have hee : e = insert x (e ∩ A) := by
      have h2 := sdiff_union_inter e A
      rw [hx, singleton_union] at h2; exact h2.symm
    have hxA : x ∈ e \ A := by rw [hx]; simp
    refine mem_biUnion.2 ⟨e ∩ A, mem_powersetCard.2 ⟨inter_subset_right, hc⟩, mem_image.2 ⟨x, ?_, hee.symm⟩⟩
    exact mem_filter.2 ⟨mem_compl.2 (mem_sdiff.1 hxA).2, hee ▸ he⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  exact sum_le_sum fun P _ => card_image_le

/-- Every triple meets `A` in `0`, `1`, `2` or `3` vertices. -/
theorem card_le_split {H : Finset (Finset V)} (hH : IsTripleSystem H) (A : Finset V) :
    H.card ≤ (H.filter fun e => Disjoint e A).card + totalEdges (lk H A Aᶜ) + two H A Aᶜ +
      (ins H A).card := by
  have h1 : H ⊆ (H.filter fun e => Disjoint e A) ∪ (H.filter fun e => (e ∩ A).card = 1) ∪
      (H.filter fun e => (e ∩ A).card = 2) ∪ ins H A := by
    intro e he
    have h3 := hH e he
    have h4 : (e ∩ A).card ≤ 3 := h3 ▸ card_le_card inter_subset_left
    simp only [mem_union, mem_filter, he, true_and, ins]
    have h5 : (e ∩ A).card = 0 → Disjoint e A := fun h => disjoint_iff_inter_eq_empty.2 (card_eq_zero.1 h)
    have h6 : (e ∩ A).card = 3 → e ⊆ A := fun h =>
      inter_eq_left.1 (eq_of_subset_of_card_le inter_subset_left (by omega))
    rcases (show (e ∩ A).card = 0 ∨ (e ∩ A).card = 1 ∨ (e ∩ A).card = 2 ∨ (e ∩ A).card = 3 by omega)
      with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl (h5 h)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr (h6 h)
  refine (card_le_card h1).trans ?_
  have a1 := card_union_le ((H.filter fun e => Disjoint e A) ∪ (H.filter fun e => (e ∩ A).card = 1) ∪
      (H.filter fun e => (e ∩ A).card = 2)) (ins H A)
  have a2 := card_union_le ((H.filter fun e => Disjoint e A) ∪ (H.filter fun e => (e ∩ A).card = 1))
      (H.filter fun e => (e ∩ A).card = 2)
  have a3 := card_union_le (H.filter fun e => Disjoint e A) (H.filter fun e => (e ∩ A).card = 1)
  have a4 := card_one_le hH A
  have a5 := card_two_le hH A
  omega

end OrderedStarCliques
