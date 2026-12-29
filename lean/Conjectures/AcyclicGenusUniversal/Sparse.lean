import Conjectures.AcyclicGenusUniversal.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Counting edges

* `card_edgeSet_le`: a graph with `n` vertices and Euler genus at most `g` has at most `3 n + 3 g` edges.
* `exists_weight`: a discharging argument for a set `U` of vertices such that every vertex outside `U` has
  at most six neighbours in `U`.
* `card_le_good`: the count for the last vertex of an ordering. If the vertices outside a set `U` have at
  most six neighbours in `U`, then at least `(|U| - 6 g) / 7` vertices of `U` are `Good`.
-/

namespace AcyclicGenusUniversal

open SimpleGraph Relation TreeAlphaFragileIndependenceDegeneracy
open scoped Classical

variable {V : Type*} {g : ℕ}

/-- If every vertex with a neighbour has a second one, then every face has at least six flags. -/
lemma six_le_face {H : SimpleGraph V} [Fintype (Flag H)] {r : Setoid (Flag H)}
    (h1 : ∀ f, r f (otherEnd f))
    (h2 : ∀ f : Flag H, (∃ z, z ≠ f.1.snd ∧ H.Adj f.1.fst z) →
      ∃ f', r f f' ∧ f'.1.fst = f.1.fst ∧ f'.1.snd ≠ f.1.snd)
    (hd : ∀ x y, H.Adj x y → ∃ z, z ≠ y ∧ H.Adj x z) (c : Quotient r) :
    6 ≤ (Finset.univ.filter fun f => Quotient.mk r f = c).card := by
  obtain ⟨f, rfl⟩ := Quotient.exists_rep c
  obtain ⟨f', h3, h4, h5⟩ := h2 f (hd _ _ f.1.adj)
  obtain ⟨f'', h6, h7, h8⟩ := h2 (otherEnd f') (hd _ _ (otherEnd f').1.adj)
  have h7 : f''.1.fst = f'.1.snd := h7
  have h8 : f''.1.snd ≠ f.1.fst := fun h => h8 (h.trans h4.symm)
  have a1 := f.1.adj.ne
  have a2 := f'.1.adj.ne
  have a3 := f''.1.adj.ne
  rw [h4] at a2
  rw [h7] at a3
  have r1 : r f (otherEnd f') := r.trans' h3 (h1 _)
  have r2 : r f f'' := r.trans' r1 h6
  let m : Flag H → V × V := fun f => (f.1.fst, f.1.snd)
  let y := f.1.fst
  let x := f.1.snd
  let z := f'.1.snd
  let w := f''.1.snd
  have hsub : ({(y, x), (x, y), (y, z), (z, y), (z, w), (w, z)} : Finset (V × V)) ⊆
      (Finset.univ.filter fun f' => Quotient.mk r f' = Quotient.mk r f).image m := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    have key : ∀ a, r f a → m a = p → p ∈
        (Finset.univ.filter fun f' => Quotient.mk r f' = Quotient.mk r f).image m := fun a ha hp =>
      Finset.mem_image.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, Quotient.sound (r.symm' ha)⟩, hp⟩
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact key f (r.refl' _) rfl
    · exact key _ (h1 f) rfl
    · exact key f' h3 (Prod.ext h4 rfl)
    · exact key _ r1 (Prod.ext rfl h4)
    · exact key f'' r2 (Prod.ext h7 rfl)
    · exact key _ (r.trans' r2 (h1 f'')) (Prod.ext rfl h7)
  refine le_trans ?_ ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have b1 : x ≠ y := a1.symm
  have b2 : z ≠ y := a2.symm
  have b3 : z ≠ x := h5
  have b4 : w ≠ z := a3.symm
  have b5 : w ≠ y := h8
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_pair]
  all_goals simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, ne_eq, not_or, not_and]
  all_goals grind

lemma card_edgeSet_le_support [Finite V] (n : ℕ) : ∀ {H : SimpleGraph V}, EulerGenusAtMost H g →
    Nat.card H.edgeSet = n → Nat.card H.edgeSet ≤ 3 * Nat.card H.support + 3 * g := by
  induction n with
  | zero => intro H _ h; omega
  | succ n ih =>
  intro H hH hn
  by_cases hd : ∀ x y, H.Adj x y → ∃ z, z ≠ y ∧ H.Adj x z
  · have hne : ∃ x y, H.Adj x y := by
      by_contra h
      push Not at h
      have : H.edgeSet = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun e => ?_
        induction e using Sym2.ind with | _ x y
        exact h x y
      rw [this] at hn
      simp at hn
    obtain ⟨r, h1, h2, h3⟩ := exists_faces hH hne
    have : Fintype V := Fintype.ofFinite _
    have : Fintype (Flag H) := Fintype.ofFinite _
    have : Finite (Quotient r) := Quotient.finite r
    have : Fintype (Quotient r) := Fintype.ofFinite _
    have h4 : 6 * classes r ≤ Fintype.card (Flag H) := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := Quotient.mk r) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)), classes, Nat.card_eq_fintype_card, mul_comm,
        ← smul_eq_mul, Fintype.card]
      exact Finset.card_nsmul_le_sum _ _ _ fun c _ => six_le_face h1 h2 hd c
    have h5 : Fintype.card (Flag H) = 4 * Nat.card H.edgeSet := by
      have h6 := H.dart_card_eq_twice_card_edges
      have h7 : Nat.card (Flag H) = Nat.card H.Dart * 2 := by
        rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card (α := H.Dart), h6] at h7
      rw [h7, Nat.card_eq_fintype_card, ← edgeFinset_card]
      omega
    omega
  · push Not at hd
    obtain ⟨x, y, hxy, h⟩ := hd
    let H' := H.deleteEdges {s(x, y)}
    have h1 : Nat.card H'.edgeSet + 1 = Nat.card H.edgeSet := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, edgeSet_deleteEdges]
      exact Set.ncard_sdiff_singleton_add_one hxy (Set.toFinite _)
    have h2 := ih (hH.mono (IsContained.of_le (deleteEdges_le _))) (show Nat.card H'.edgeSet = n by omega)
    have h3 : H'.support ⊆ H.support \ {x} := by
      rintro a ⟨b, hb⟩
      have hb' := deleteEdges_adj.1 hb
      refine ⟨⟨b, hb'.1⟩, ?_⟩
      rintro rfl
      by_cases hby : b = y
      · subst hby; exact hb'.2 rfl
      · exact h b hby hb'.1
    have h4 := Set.ncard_le_ncard h3 (Set.toFinite _)
    have h5 := Set.ncard_sdiff_singleton_add_one (s := H.support) (a := x) ⟨y, hxy⟩ (Set.toFinite _)
    have h6 : Nat.card H'.support = H'.support.ncard := Nat.card_coe_set_eq _
    have h7 : Nat.card H.support = H.support.ncard := Nat.card_coe_set_eq _
    have h8 : Nat.card H'.edgeSet ≤ 3 * Nat.card H'.support + 3 * g := h2
    omega

/-- Euler's formula: a graph with `n` vertices and Euler genus at most `g` has at most `3 n + 3 g`
edges. -/
theorem card_edgeSet_le [Finite V] {H : SimpleGraph V} (hH : EulerGenusAtMost H g) :
    Nat.card H.edgeSet ≤ 3 * Nat.card V + 3 * g := by
  have h1 := card_edgeSet_le_support _ hH rfl
  have h2 : Nat.card H.support ≤ Nat.card V := Finite.card_subtype_le _
  omega

/-! ## The last vertex -/

variable (G : SimpleGraph V) (U : Finset V)

/-- The neighbours of `v` in `U`. -/
noncomputable def nbr (v : V) : Finset V := U.filter fun u => G.Adj v u

/-- The vertices of `U` that must get a colour different from `w`: the neighbours of `w`, and the vertices
that have a common neighbour with `w` outside `U`. -/
noncomputable def conflict (w : V) : Finset V :=
  U.filter fun u => u ≠ w ∧ (G.Adj w u ∨ ∃ r ∉ U, G.Adj r w ∧ G.Adj r u)

/-- `w` can be the last vertex of `U`: it has at most six neighbours in `U` and at most twenty
conflicts. -/
def Good (w : V) : Prop := (nbr G U w).card ≤ 6 ∧ (conflict G U w).card ≤ 20

variable {G U}

lemma mem_nbr {v u : V} : u ∈ nbr G U v ↔ u ∈ U ∧ G.Adj v u := Finset.mem_filter

lemma mem_conflict {w u : V} : u ∈ conflict G U w ↔
    u ∈ U ∧ u ≠ w ∧ (G.Adj w u ∨ ∃ r ∉ U, G.Adj r w ∧ G.Adj r u) := Finset.mem_filter

/-- The edges with an end in `U`. -/
def edgesAt (G : SimpleGraph V) (U : Finset V) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ (a ∈ U ∨ b ∈ U)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma edgesAt_iff {r u : V} (hr : r ∉ U) : (edgesAt G U).Adj r u ↔ u ∈ nbr G U r := by
  rw [mem_nbr]
  exact ⟨fun h => ⟨h.2.resolve_left hr, h.1⟩, fun h => ⟨h.2, .inr h.1⟩⟩

/-- Weights of the vertices of `U` with a small sum. The weight of a vertex is at least the number of its
conflicts, and it is at least 21 if the vertex is not good. -/
theorem exists_weight [Fintype V] (hG : EulerGenusAtMost G g) (hU : ∀ r ∉ U, (nbr G U r).card ≤ 6) :
    ∃ h : V → ℕ, (∀ w ∈ U, (conflict G U w).card ≤ h w) ∧ (∀ w ∈ U, ¬ Good G U w → 21 ≤ h w) ∧
      ∑ w ∈ U, h w ≤ 18 * U.card + 18 * g := by
  obtain ⟨A', hA, hA', hring⟩ := exists_ring (A := edgesAt G U)
    (hG.mono (IsContained.of_le fun _ _ h => h.1)) {r | r ∉ U}
    (fun r hr r' hr' h => h.2.elim hr hr')
  -- the vertices outside `U` with at least four neighbours in `U`
  let R := Finset.univ.filter fun r => r ∉ U ∧ 4 ≤ (nbr G U r).card
  have hRU : ∀ r ∈ R, r ∉ U := fun r hr => (Finset.mem_filter.1 hr).2.1
  have hR4 : ∀ r ∈ R, 4 ≤ (nbr G U r).card := fun r hr => (Finset.mem_filter.1 hr).2.2
  let a : V → Finset V := fun w => U.filter fun u => A'.Adj w u
  let ρ : V → Finset V := fun w => R.filter fun r => G.Adj r w
  let d : V → ℕ := fun r => (nbr G U r).card
  -- the number of edges
  let T := U ∪ R
  let J : SimpleGraph V :=
    { Adj := fun p q => A'.Adj p q ∧ p ∈ T ∧ q ∈ T
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun p h => h.1.ne rfl⟩ }
  have hdisj : Disjoint U R := Finset.disjoint_right.2 hRU
  have hGA : ∀ {r w}, r ∉ U → w ∈ U → G.Adj r w → A'.Adj r w := fun _ hw h => hA ⟨h, .inr hw⟩
  have h1 : Nat.card J.edgeSet ≤ 3 * (U.card + R.card) + 3 * g := by
    refine (card_edgeSet_le_support _
      (hA'.mono (IsContained.of_le (show J ≤ A' from fun _ _ h => h.1))) rfl).trans ?_
    have h2 : J.support ⊆ (T : Set V) := fun p ⟨q, h⟩ => Finset.mem_coe.2 h.2.1
    have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
    rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj] at h3
    rw [Nat.card_coe_set_eq]
    omega
  have h2 : ∑ w ∈ U, ((a w).card + (ρ w).card) + ∑ r ∈ R, d r ≤ 2 * Nat.card J.edgeSet := by
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, ← J.sum_degrees_eq_twice_card_edges]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
    rw [Finset.sum_union hdisj]
    refine Nat.add_le_add (Finset.sum_le_sum fun w hw => ?_) (Finset.sum_le_sum fun r hr => ?_)
    · rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        ← card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun u hu => (mem_neighborFinset _ _ _).2 ?_
      rcases Finset.mem_union.1 hu with hu | hu
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hu
        exact ⟨h4, Finset.mem_union_left _ hw, Finset.mem_union_left _ h3⟩
      · obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hu
        exact ⟨(hGA (hRU _ h3) hw h4).symm, Finset.mem_union_left _ hw, Finset.mem_union_right _ h3⟩
    · rw [← card_neighborFinset_eq_degree]
      refine Finset.card_le_card fun u hu => (mem_neighborFinset _ _ _).2 ?_
      obtain ⟨h3, h4⟩ := mem_nbr.1 hu
      exact ⟨hGA (hRU _ hr) h3 h4, Finset.mem_union_right _ hr, Finset.mem_union_left _ h3⟩
  -- double counting of the edges between `U` and `R`
  have hswap : ∀ c : V → ℕ, ∑ w ∈ U, ∑ r ∈ ρ w, c r = ∑ r ∈ R, d r * c r := by
    intro c
    simp only [ρ, d, nbr, Finset.sum_filter, Finset.card_filter, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> simp
  have h3 : ∑ w ∈ U, (ρ w).card = ∑ r ∈ R, d r := by
    have := hswap fun _ => 1
    simpa using this
  -- the conflicts of a vertex
  have h4 : ∀ w ∈ U, (conflict G U w).card ≤ (a w).card + ∑ r ∈ ρ w, (d r - 3) := by
    intro w hw
    have hpair : ∀ r ∉ U, G.Adj r w → ∀ u ∈ nbr G U r, u ≠ w → ¬ A'.Adj w u →
        ((nbr G U r).filter fun u => u ≠ w ∧ ¬ A'.Adj w u).card + 3 ≤ (nbr G U r).card := by
      intro r hr hrw u hu huw hwu
      have hrw' : w ∈ nbr G U r := mem_nbr.2 ⟨hw, hrw⟩
      obtain ⟨x, k1, k2, k3, k4⟩ := hring r hr w ((edgesAt_iff hr).2 hrw') u ((edgesAt_iff hr).2 hu) huw
      obtain ⟨y, l1, l2, l3, l4⟩ := k4 u ((edgesAt_iff hr).2 hu) huw (by rintro rfl; exact hwu k3)
      rw [edgesAt_iff hr] at k1 l1
      have h5 : ({w, x, y} : Finset V).card = 3 :=
        Finset.card_eq_three.2 ⟨w, x, y, k2.symm, l2.symm, l3.symm, rfl⟩
      rw [← h5, ← Finset.card_union_of_disjoint]
      · refine Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) ?_)
        simp [Finset.insert_subset_iff, hrw', k1, l1]
      · rw [Finset.disjoint_left]
        intro v hv hv'
        obtain ⟨-, m1, m2⟩ := Finset.mem_filter.1 hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
        rcases hv' with rfl | rfl | rfl
        · exact m1 rfl
        · exact m2 k3
        · exact m2 l4
    have hsub : conflict G U w ⊆ a w ∪ (ρ w).biUnion fun r =>
        (nbr G U r).filter fun u => u ≠ w ∧ ¬ A'.Adj w u := by
      intro u hu
      obtain ⟨huU, huw, hu⟩ := mem_conflict.1 hu
      by_cases hwu : A'.Adj w u
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨huU, hwu⟩)
      rcases hu with hu | ⟨r, hr, hrw, hru⟩
      · exact absurd (hA ⟨hu, .inl hw⟩) hwu
      · have hu' : u ∈ nbr G U r := mem_nbr.2 ⟨huU, hru⟩
        have h5 := hpair r hr hrw u hu' huw hwu
        have hu2 : u ∈ (nbr G U r).filter fun u => u ≠ w ∧ ¬ A'.Adj w u :=
          Finset.mem_filter.2 ⟨hu', huw, hwu⟩
        have h6 := Finset.card_pos.2 ⟨u, hu2⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, Finset.mem_filter.2
          ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hr, by omega⟩, hrw⟩, hu2⟩)
    refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
    refine Nat.add_le_add_left (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r hr => ?_)) _
    obtain ⟨hr, hrw⟩ := Finset.mem_filter.1 hr
    rcases ((nbr G U r).filter fun u => u ≠ w ∧ ¬ A'.Adj w u).eq_empty_or_nonempty with h5 | ⟨u, hu⟩
    · rw [h5]; exact Nat.zero_le _
    · obtain ⟨h6, h7, h8⟩ := Finset.mem_filter.1 hu
      have := hpair r (hRU r hr) hrw u h6 h7 h8
      show _ ≤ (nbr G U r).card - 3
      omega
  -- a vertex that is not good has weight at least 21
  let h : V → ℕ := fun w => 3 * (a w).card + ∑ r ∈ ρ w, (d r - 3)
  have h5 : ∀ w ∈ U, ¬ Good G U w → 21 ≤ h w := by
    intro w hw hbad
    by_contra hlt
    refine hbad ⟨?_, ?_⟩
    · have h6 : nbr G U w ⊆ a w := fun u hu => by
        obtain ⟨k1, k2⟩ := mem_nbr.1 hu
        exact Finset.mem_filter.2 ⟨k1, hA ⟨k2, .inl hw⟩⟩
      have := Finset.card_le_card h6
      simp only [h] at hlt
      omega
    · have := h4 w hw
      simp only [h] at hlt
      omega
  have h7 : ∑ w ∈ U, h w = 3 * ∑ w ∈ U, (a w).card + ∑ r ∈ R, d r * (d r - 3) := by
    simp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hswap fun r => d r - 3]
  have h8 : ∑ r ∈ R, d r * (d r - 3) + 18 * R.card ≤ 6 * ∑ r ∈ R, d r := by
    rw [Finset.card_eq_sum_ones, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r hr => ?_
    have k1 : 4 ≤ d r := hR4 r hr
    have k2 : d r ≤ 6 := hU r (hRU r hr)
    generalize d r = n at k1 k2
    interval_cases n <;> norm_num
  rw [Finset.sum_add_distrib, h3] at h2
  refine ⟨h, fun w hw => (h4 w hw).trans ?_, h5, by omega⟩
  simp only [h]
  omega

/-- At least `(|U| - 6 g) / 7` vertices of `U` are good. -/
theorem card_le_good [Fintype V] (hG : EulerGenusAtMost G g) (hU : ∀ r ∉ U, (nbr G U r).card ≤ 6) :
    U.card ≤ 7 * (U.filter (Good G U)).card + 6 * g := by
  obtain ⟨h, -, h5, h7⟩ := exists_weight hG hU
  have h6 : 21 * (U.filter fun w => ¬ Good G U w).card ≤ ∑ w ∈ U, h w := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.filter_subset (fun w => ¬ Good G U w) U))
    rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun w hw =>
      h5 w (Finset.mem_filter.1 hw).1 (Finset.mem_filter.1 hw).2
  have h9 := Finset.card_filter_add_card_filter_not (s := U) (Good G U)
  omega

/-- The sum of the numbers of conflicts. -/
theorem sum_card_conflict_le [Fintype V] (hG : EulerGenusAtMost G g)
    (hU : ∀ r ∉ U, (nbr G U r).card ≤ 6) :
    ∑ w ∈ U, (conflict G U w).card ≤ 18 * U.card + 18 * g := by
  obtain ⟨h, h4, -, h7⟩ := exists_weight hG hU
  exact (Finset.sum_le_sum h4).trans h7

end AcyclicGenusUniversal
