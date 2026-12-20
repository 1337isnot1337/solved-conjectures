import Conjectures.GeneralPositionNordhausGaddum.Coloring
import Conjectures.GeneralPositionNordhausGaddum.TutteBerge
import Mathlib.Tactic.Linarith

/-!
# The matching lemma, given Gallai's order bound

**Lemma.** If `L = J[C]` is vertex-critical with chromatic number `k`, its complement is
connected and `|C| ≥ 2k - 1`, then for every `x ∈ C`, `L - x` has a matching with `k - 1` edges.

The order bound `|C| ≥ 2k - 1` is Gallai's theorem, proved in a later file.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

variable {J : SimpleGraph V}

lemma Critical.chiOn_erase {C : Finset V} (hcrit : Critical J C) {v : V} (hv : v ∈ C) :
    chiOn J (C.erase v) + 1 = chiOn J C := by
  have h1 := hcrit v hv
  have h2 := chiOn_insert_le (J := J) v (C.erase v)
  rw [insert_erase hv] at h2
  omega

/-- Minimum degree in a vertex-critical graph. -/
lemma Critical.degree {C : Finset V} (hcrit : Critical J C) {v : V} (hv : v ∈ C) :
    chiOn J C - 1 ≤ ((C.erase v).filter (J.Adj v)).card := by
  by_contra hlt
  push Not at hlt
  have he := hcrit.chiOn_erase hv
  obtain ⟨f, hf, hfc⟩ := exists_optimal J (C.erase v)
  set N := (C.erase v).filter (J.Adj v)
  have hNsub : N ⊆ C.erase v := filter_subset _ _
  have hlt' : (N.image f).card < ((C.erase v).image f).card := by
    have := card_image_le (s := N) (f := f); omega
  obtain ⟨c, hc, hcN⟩ := exists_of_ssubset (ssubset_of_subset_of_ne
    (image_subset_image hNsub) (fun h => by rw [h] at hlt'; exact lt_irrefl _ hlt'))
  let g := Function.update f v c
  have hg : Proper J C g := by
    intro a ha b hb hab
    by_cases hav : a = v
    · subst hav
      have hbv : b ≠ a := (J.ne_of_adj hab).symm
      simp only [g, Function.update_self, Function.update_of_ne hbv]
      intro h
      apply hcN
      exact mem_image.mpr ⟨b, mem_filter.mpr ⟨mem_erase.mpr ⟨hbv, hb⟩, hab⟩, h.symm⟩
    · by_cases hbv : b = v
      · subst hbv
        simp only [g, Function.update_self, Function.update_of_ne hav]
        intro h
        apply hcN
        exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_erase.mpr ⟨hav, ha⟩, hab.symm⟩, h⟩
      · simp only [g, Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hf a (mem_erase.mpr ⟨hav, ha⟩) b (mem_erase.mpr ⟨hbv, hb⟩) hab
  have himg : C.image g ⊆ (C.erase v).image f := by
    intro y hy
    simp only [mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    by_cases hav : a = v
    · subst hav; simp only [g, Function.update_self]; exact hc
    · simp only [g, Function.update_of_ne hav]
      exact mem_image_of_mem f (mem_erase.mpr ⟨hav, ha⟩)
  have := (chiOn_le_card_image g hg).trans (card_le_card himg)
  omega

/-- A vertex-critical graph has no nonadjacent pair `u ≠ v` with `N(u) ⊆ N(v)`. -/
lemma Critical.no_twins {C : Finset V} (hcrit : Critical J C) {u v : V} (hu : u ∈ C)
    (hv : v ∈ C) (huv : u ≠ v) (hnadj : ¬ J.Adj u v)
    (hN : ∀ w ∈ C, J.Adj u w → J.Adj v w) : False := by
  have he := hcrit.chiOn_erase hu
  obtain ⟨f, hf, hfc⟩ := exists_optimal J (C.erase u)
  let g := Function.update f u (f v)
  have hvu : v ∈ C.erase u := mem_erase.mpr ⟨huv.symm, hv⟩
  have hg : Proper J C g := by
    intro a ha b hb hab
    by_cases hau : a = u
    · subst hau
      have hbu : b ≠ a := (J.ne_of_adj hab).symm
      have hbv : b ≠ v := fun h => hnadj (h ▸ hab)
      simp only [g, Function.update_self, Function.update_of_ne hbu]
      exact hf v hvu b (mem_erase.mpr ⟨hbu, hb⟩) (hN b hb hab)
    · by_cases hbu : b = u
      · subst hbu
        have hav : a ≠ v := fun h => hnadj (h ▸ hab.symm)
        simp only [g, Function.update_self, Function.update_of_ne hau]
        exact hf a (mem_erase.mpr ⟨hau, ha⟩) v hvu (hN a ha hab.symm).symm
      · simp only [g, Function.update_of_ne hau, Function.update_of_ne hbu]
        exact hf a (mem_erase.mpr ⟨hau, ha⟩) b (mem_erase.mpr ⟨hbu, hb⟩) hab
  have himg : C.image g ⊆ (C.erase u).image f := by
    intro y hy
    simp only [mem_image] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    by_cases hau : a = u
    · subst hau; simp only [g, Function.update_self]; exact mem_image_of_mem f hvu
    · simp only [g, Function.update_of_ne hau]
      exact mem_image_of_mem f (mem_erase.mpr ⟨hau, ha⟩)
  have := (chiOn_le_card_image g hg).trans (card_le_card himg)
  omega

lemma ReachIn.exists_first {K : SimpleGraph V} {C : Finset V} {x y : V} (h : ReachIn K C x y)
    (hxy : x ≠ y) : ∃ z ∈ C, K.Adj x z := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, hz, _⟩
  · exact absurd h hxy
  · exact ⟨z, hz.2.1, hz.2.2⟩

/-- **Matching lemma** (given Gallai's bound). -/
theorem matchingProperty_of_order [Fintype V] {C : Finset V} (hcrit : Critical J C) (hcoc : CoConnected J C)
    (hgal : 2 * chiOn J C ≤ C.card + 1) : MatchingProperty J C := by
  intro x hx
  set k := chiOn J C with hk
  by_cases hk1 : k ≤ 1
  · refine ⟨⊥, ⟨bot_le, fun u v h => h.elim, fun u v w h => h.elim⟩, ?_⟩
    omega
  set r := k - 1 with hr
  set S := C.erase x with hS
  have hScard : S.card + 1 = C.card := card_erase_add_one hx
  by_contra hno
  push Not at hno
  obtain ⟨A, hAS, hbar⟩ := exists_barrier (J := J) S r (by omega) hno
  set T := S \ A with hT
  set s := A.card with hs
  have hTcard : T.card + s = S.card := card_sdiff_add_card_eq_card hAS
  have hxA : x ∉ A := fun h => by have := hAS h; simp [hS] at this
  have hTC : ∀ v ∈ T, v ∈ C := fun v hv => (mem_erase.mp (mem_sdiff.mp hv).1).2
  have hTx : ∀ v ∈ T, v ≠ x := fun v hv => (mem_erase.mp (mem_sdiff.mp hv).1).1
  -- neighbourhoods of vertices of `T`
  have hnbr : ∀ v ∈ T, ∀ w ∈ (C.erase v).filter (J.Adj v), w = x ∨ w ∈ A ∨
      (w ∈ compOf J T v ∧ w ≠ v) := by
    intro v hv w hw
    simp only [mem_filter, mem_erase] at hw
    obtain ⟨⟨hwv, hwC⟩, hadj⟩ := hw
    by_cases hwx : w = x
    · exact Or.inl hwx
    by_cases hwA : w ∈ A
    · exact Or.inr (Or.inl hwA)
    · have hwT : w ∈ T := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hwx, hwC⟩, hwA⟩
      exact Or.inr (Or.inr ⟨comps_closed (compOf_mem_comps hv) (self_mem_compOf hv) hwT hadj, hwv⟩)
  have hnbr' : ∀ v ∈ T, (C.erase v).filter (J.Adj v) ⊆ insert x (A ∪ (compOf J T v).erase v) := by
    intro v hv w hw
    rcases hnbr v hv w hw with h | h | ⟨h1, h2⟩
    · simp [h]
    · simp [h]
    · simp [h1, h2]
  have hdeg : ∀ v ∈ T, r ≤ (compOf J T v).card + s := by
    intro v hv
    have h1 := hcrit.degree (hTC v hv)
    have h2 := card_le_card (hnbr' v hv)
    have h3 := card_insert_le x (A ∪ (compOf J T v).erase v)
    have h4 := card_union_le A ((compOf J T v).erase v)
    have h5 := card_erase_of_mem (self_mem_compOf (J := J) hv)
    have h6 := card_pos.mpr ⟨v, self_mem_compOf (J := J) hv⟩
    omega
  have hcompsize : ∀ K ∈ comps J T, r ≤ K.card + s := by
    intro K hK; obtain ⟨v, hv, rfl⟩ := mem_comps.mp hK; exact hdeg v hv
  set O := oddComps J T with hO
  have hsumO : ∑ K ∈ O, K.card ≤ T.card :=
    (sum_le_sum_of_subset (filter_subset _ _)).trans (sum_card_comps (J := J) T).le
  have hOcomps : O.card ≤ (comps J T).card := card_le_card (filter_subset _ _)
  have hcompsT : (comps J T).card ≤ T.card := by
    calc (comps J T).card = ∑ K ∈ comps J T, 1 := by simp
    _ ≤ ∑ K ∈ comps J T, K.card := sum_le_sum fun K hK => card_pos.mpr (comps_nonempty hK)
    _ = T.card := sum_card_comps T
  have hs1 : s + 1 ≤ r := by omega
  by_cases hsr : s + 1 = r
  · -- every component of `J[T]` is a single vertex
    have hone : ∀ K ∈ comps J T, K.card = 1 := by
      have heq : ∑ K ∈ comps J T, 1 = ∑ K ∈ comps J T, K.card := by
        rw [sum_card_comps]; simp; omega
      intro K hK
      exact ((sum_eq_sum_iff_of_le (fun K hK => card_pos.mpr (comps_nonempty hK))).mp heq K
        hK).symm
    have hiso : ∀ v ∈ T, ∀ w ∈ T, ¬ J.Adj v w := by
      intro v hv w hw hadj
      have hwK : w ∈ compOf J T v := comps_closed (compOf_mem_comps hv) (self_mem_compOf hv) hw hadj
      have h1 := hone _ (compOf_mem_comps (J := J) hv)
      have := card_le_one.mp h1.le v (self_mem_compOf hv) w hwK
      exact J.ne_of_adj hadj this
    have hN : ∀ u ∈ T, (C.erase u).filter (J.Adj u) = insert x A := by
      intro u hu
      apply eq_of_subset_of_card_le
      · intro w hw
        rcases hnbr u hu w hw with h | h | ⟨h1, _⟩
        · simp [h]
        · simp [h]
        · exact absurd (mem_filter.mp hw).2 (hiso u hu w (compOf_subset T u h1))
      · rw [card_insert_of_notMem hxA]
        have := hcrit.degree (hTC u hu); omega
    have hT2 : 1 < T.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp hT2
    apply hcrit.no_twins (hTC u hu) (hTC v hv) huv (hiso u hu v hv)
    intro w hw hadj
    have hwu : w ∈ (C.erase u).filter (J.Adj u) :=
      mem_filter.mpr ⟨mem_erase.mpr ⟨(J.ne_of_adj hadj).symm, hw⟩, hadj⟩
    rw [hN u hu, ← hN v hv] at hwu
    exact (mem_filter.mp hwu).2
  · -- `A = ∅`, `|S| = 2r`, and `x` is adjacent to every other vertex
    have key : O.card * (r - s) ≤ T.card := by
      calc O.card * (r - s) = ∑ K ∈ O, (r - s) := by simp
      _ ≤ ∑ K ∈ O, K.card := sum_le_sum fun K hK => by
          have := hcompsize K (mem_filter.mp hK).1; omega
      _ ≤ T.card := hsumO
    obtain ⟨q, hq⟩ : ∃ q, r = s + q := ⟨r - s, by omega⟩
    obtain ⟨t, ht⟩ : ∃ t, S.card = 2 * r + t := ⟨S.card - 2 * r, by omega⟩
    have hq2 : 2 ≤ q := by omega
    have hrs : r - s = q := by omega
    rw [hrs] at key
    have hOge : s + t + 2 ≤ O.card := by omega
    have h1 : (s + t + 2) * q ≤ O.card * q := Nat.mul_le_mul_right q hOge
    have e : (s + t + 2) * q = s * q + t * q + 2 * q := by ring
    have e1 : s * 2 ≤ s * q := Nat.mul_le_mul_left s hq2
    have e2 : t * 2 ≤ t * q := Nat.mul_le_mul_left t hq2
    have hst : s + t = 0 := by omega
    have hs0 : s = 0 := by omega
    have ht0 : t = 0 := by omega
    have hA0 : A = ∅ := card_eq_zero.mp hs0
    have hO2 : 2 ≤ O.card := by omega
    have hxadj : ∀ v ∈ T, J.Adj v x := by
      intro v hv
      by_contra hvx
      obtain ⟨K', hK'O, hK'ne⟩ : ∃ K' ∈ O, K' ≠ compOf J T v := by
        by_contra h
        push Not at h
        have : O ⊆ {compOf J T v} := fun K hK => mem_singleton.mpr (h K hK)
        have := card_le_card this
        simp at this; omega
      have hK' := (mem_filter.mp hK'O).1
      have hdisj := comps_disjoint (compOf_mem_comps hv) hK' hK'ne.symm
      have hcu := card_union_of_disjoint hdisj
      have hsub := card_le_card (union_subset (compOf_subset (J := J) T v) (comps_subset hK'))
      have h1 := hcompsize K' hK'
      have hNsub : (C.erase v).filter (J.Adj v) ⊆ (compOf J T v).erase v := by
        intro w hw
        rcases hnbr v hv w hw with h | h | ⟨h1, h2⟩
        · exact absurd (h ▸ (mem_filter.mp hw).2) hvx
        · rw [hA0] at h; simp at h
        · exact mem_erase.mpr ⟨h2, h1⟩
      have h2 := card_le_card hNsub
      have h3 := card_erase_of_mem (self_mem_compOf (J := J) hv)
      have h4 := hcrit.degree (hTC v hv)
      omega
    have hC3 : 1 < C.card := by omega
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ C, y ≠ x := by
      obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp hC3
      by_cases hax : a = x
      · exact ⟨b, hb, fun h => hab (hax.trans h.symm)⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨z, hz, hxz⟩ := (hcoc x hx y hy).exists_first hyx.symm
    rw [compl_adj] at hxz
    have hzT : z ∈ T := by
      rw [hT, hA0, sdiff_empty]; exact mem_erase.mpr ⟨hxz.1.symm, hz⟩
    exact hxz.2 (hxadj z hzT).symm

end

end GeneralPositionNordhausGaddum
