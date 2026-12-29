import Conjectures.EdgeCriticalTreeTriples.FiniteCase
import Mathlib.Data.Fin.VecNotation

/-!
# The unique optimum on nine points
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- The graph on nine points: the complete bipartite graph between `{0,1,2,3,4}` and `{5,6,7,8}`
with the two further edges `12` and `34`. -/
def rim (i j : Fin 9) : Bool :=
  (decide (i.val ≤ 4) != decide (j.val ≤ 4)) || (i == 1 && j == 2) || (i == 2 && j == 1) ||
    (i == 3 && j == 4) || (i == 4 && j == 3)

/-- The triples inside the nine points: those with at least two edges of `rim`, and `{0,1,2}`. -/
def core (i j k : Fin 9) : Bool :=
  (i != j && i != k && j != k) &&
    ((rim i j && rim i k) || (rim i j && rim j k) || (rim i k && rim j k) ||
      decide (({i, j, k} : Finset (Fin 9)) = {0, 1, 2}))

variable {β : Type*} [Fintype β] [DecidableEq β] {Q : SimpleGraph β} [DecidableRel Q.Adj]
  {h : β} {T : Finset (Finset β)}

section structure_
variable {K : Finset β}

/-- A neighbour of `h` has two neighbours among the other neighbours of `h`, so exactly one
non-neighbour there. -/
lemma partner_unique (hc : Fintype.card β = 9) (hh : #(Q.neighborFinset h) = 4)
    (hd : ∀ x, x ≠ h → #(Q.neighborFinset x) = 3) (hK4 : #K = 4) (hhK : h ∉ K)
    (hK : ClosedClique Q K) :
    (univ = insert h (Q.neighborFinset h ∪ K) ∧ Disjoint (Q.neighborFinset h) K) ∧
    ∀ u ∈ Q.neighborFinset h, #((Q.neighborFinset h).erase u \ Q.neighborFinset u) = 1 := by
  have hdis : Disjoint (Q.neighborFinset h) K := by
    rw [disjoint_left]
    intro v hv hvK
    exact hK.not_adj hvK hhK (by simpa using hv)
  have huniv : univ = insert h (Q.neighborFinset h ∪ K) := by
    refine (eq_of_subset_of_card_le (subset_univ _) ?_).symm
    rw [card_insert_of_notMem (by simp [hhK]), card_union_of_disjoint hdis, hh, hK4, card_univ, hc]
  refine ⟨⟨huniv, hdis⟩, fun u hu => ?_⟩
  have huh : Q.Adj h u := by simpa using hu
  have h1 : (Q.neighborFinset u).erase h ⊆ (Q.neighborFinset h).erase u := by
    intro v hv
    obtain ⟨hvh, hv⟩ := mem_erase.1 hv
    have huv : Q.Adj u v := by simpa using hv
    refine mem_erase.2 ⟨huv.ne.symm, ?_⟩
    have h2 := mem_univ v
    rw [huniv] at h2
    simp only [mem_insert, mem_union] at h2
    rcases h2 with h2 | h2 | h2
    · exact absurd h2 hvh
    · exact h2
    · exact absurd huv (hK.not_adj h2 (disjoint_left.1 hdis hu))
  have h2 : (Q.neighborFinset h).erase u \ Q.neighborFinset u =
      (Q.neighborFinset h).erase u \ (Q.neighborFinset u).erase h := by
    ext v
    simp only [mem_sdiff, mem_erase, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, fun h' => b h'.2⟩
    · rintro ⟨a, b⟩; exact ⟨a, fun h' => b ⟨a.2.ne.symm, h'⟩⟩
  rw [h2, card_sdiff_of_subset h1, card_erase_of_mem hu, hh,
    card_erase_of_mem (by simpa using huh.symm), hd u huh.ne.symm]

lemma partner_eq (hP : ∀ u ∈ Q.neighborFinset h,
      #((Q.neighborFinset h).erase u \ Q.neighborFinset u) = 1) {u v v' : β} (hu : Q.Adj h u)
    (hv : Q.Adj h v) (hv' : Q.Adj h v') (h1 : u ≠ v) (h2 : u ≠ v') (h3 : ¬ Q.Adj u v)
    (h4 : ¬ Q.Adj u v') : v = v' := by
  obtain ⟨w, hw⟩ := card_eq_one.1 (hP u (by simpa using hu))
  have a1 : v ∈ (Q.neighborFinset h).erase u \ Q.neighborFinset u := by simp [hv, h1.symm, h3]
  have a2 : v' ∈ (Q.neighborFinset h).erase u \ Q.neighborFinset u := by simp [hv', h2.symm, h4]
  rw [hw, mem_singleton] at a1 a2
  rw [a1, a2]

end structure_

lemma sum_deg_nine (hc : Fintype.card β = 9) (hh : #(Q.neighborFinset h) = 4)
    (hd : ∀ x, x ≠ h → #(Q.neighborFinset x) = 3) :
    ∑ x, #(Q.neighborFinset x) * (#(Q.neighborFinset x) - 1) = 60 := by
  rw [← add_sum_erase _ _ (mem_univ h), sum_congr rfl fun x hx => by rw [hd x (mem_erase.1 hx).1],
    hh, sum_const, card_erase_of_mem (mem_univ _), card_univ, hc]
  rfl

/-- The rules satisfied by the triples on the nine points. -/
structure NineRules (Q : SimpleGraph β) (h : β) (T : Finset (Finset β)) : Prop where
  triple : IsTripleSystem T
  one : ∀ x u v, x ≠ h → {x, u, v} ∈ T → u ≠ v → Q.Adj x u → ¬ Q.Adj x v
  two : ∀ u v u' v', {h, u, v} ∈ T → {h, u', v'} ∈ T → Q.Adj h u → Q.Adj h v → Q.Adj h u' →
    Q.Adj h v' → ¬ [u, v, u', v'].Nodup

/-- In the presence of the complete component there is at most one exceptional triple. -/
lemma bad_unique (hR : NineRules Q h T) (hP : ∀ u ∈ Q.neighborFinset h,
      #((Q.neighborFinset h).erase u \ Q.neighborFinset u) = 1) {t t' : Finset β}
    (ht : t ∈ badTriples Q T) (ht' : t' ∈ badTriples Q T) : t = t' := by
  obtain ⟨u, v, rfl, n1, a1, a2, a3⟩ := bad_cases hR.triple hR.one ht
  obtain ⟨u', v', rfl, n2, b1, b2, b3⟩ := bad_cases hR.triple hR.one ht'
  have a3' : ¬ Q.Adj v u := fun h' => a3 h'.symm
  have b3' : ¬ Q.Adj v' u' := fun h' => b3 h'.symm
  by_contra hne
  refine hR.two u v u' v' (mem_filter.1 ht).1 (mem_filter.1 ht').1 a1 a2 b1 b2 ?_
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    List.nodup_nil, and_true]
  refine ⟨⟨n1, ?_, ?_⟩, ⟨?_, ?_⟩, n2⟩
  · rintro rfl; exact hne (by rw [partner_eq hP a1 a2 b2 n1 n2 a3 b3])
  · rintro rfl
    exact hne (by rw [partner_eq hP a1 a2 b1 n1 n2.symm a3 b3', Finset.pair_comm])
  · rintro rfl
    exact hne (by rw [partner_eq hP a2 a1 b2 n1.symm n2 a3' b3, Finset.pair_comm])
  · rintro rfl
    exact hne (by rw [partner_eq hP a2 a1 b1 n1.symm n2.symm a3' b3'])

/-- **Nine points, the bound.** With equality `Q` has the complete component and there is an
exceptional triple. -/
theorem internal_nine (hc : Fintype.card β = 9) (hh : #(Q.neighborFinset h) = 4)
    (hd : ∀ x, x ≠ h → #(Q.neighborFinset x) = 3) (hR : NineRules Q h T) :
    #T ≤ 71 ∧ (#T = 71 → (∃ K : Finset β, #K = 4 ∧ h ∉ K ∧ ClosedClique Q K) ∧
      (badTriples Q T).Nonempty) := by
  have h1 := six_mul_card_le (Q := Q) T hR.triple
  rw [sum_deg_nine hc hh hd, hc] at h1
  rcases triangles_nine hc hh hd with ⟨K, hK4, hhK, hK⟩ | h40
  · obtain ⟨⟨huniv, hdis⟩, hP⟩ := partner_unique hc hh hd hK4 hhK hK
    have hb : #(badTriples Q T) ≤ 1 := card_le_one.2 fun t ht t' ht' => bad_unique hR hP ht ht'
    have hadj : ∀ u, u ∈ Q.neighborFinset h ↔ Q.Adj h u := fun u => by simp
    have h48 : ∑ x, triAt Q x ≤ 48 := by
      rw [huniv, sum_insert (by simp [hhK]), sum_union hdis]
      have t1 : triAt Q h ≤ 8 := by
        rw [triAt, show 8 = #(Q.neighborFinset h) • 2 by rw [hh]; rfl]
        refine sum_le_card_nsmul _ _ _ fun y hy => ?_
        have hyh := (hadj y).1 hy
        have h5 : Q.neighborFinset h ∩ Q.neighborFinset y ⊆ (Q.neighborFinset y).erase h := by
          rw [inter_comm]; exact inter_subset_erase h
        have := card_le_card h5
        rwa [card_erase_of_mem (by simpa using hyh.symm), hd y hyh.ne.symm] at this
      have t2 : ∑ x ∈ K, triAt Q x ≤ 24 := by
        have := sum_le_card_nsmul K (fun x => triAt Q x) 6 fun x hx =>
          triAt_le 3 (hd x fun h' => hhK (h' ▸ hx))
        rwa [hK4] at this
      have t3 : ∑ x ∈ Q.neighborFinset h, triAt Q x ≤ 16 := by
        have := sum_le_card_nsmul (Q.neighborFinset h) (fun x => triAt Q x) 4 fun u hu => by
          have hu' := (hadj u).1 hu
          by_contra! h5
          -- otherwise `u` lies in a clique, whose fourth companion has too few neighbours
          have hall : ∀ y ∈ Q.neighborFinset u, ∀ z ∈ Q.neighborFinset u, y ≠ z → Q.Adj y z := by
            intro y hy z hz hne
            by_contra hyz
            exact absurd (triAt_le_four (hd u hu'.ne.symm) (by simpa using hy) (by simpa using hz)
              hne hyz) (not_le.2 h5)
          obtain ⟨w, hw⟩ := card_eq_one.1 (hP u hu)
          have hw' : w ∈ (Q.neighborFinset h).erase u \ Q.neighborFinset u := by rw [hw]; simp
          simp only [mem_sdiff, mem_erase, hadj, SimpleGraph.mem_neighborFinset] at hw'
          -- `w` has a neighbour `b` in `N(h)` other than `u`
          obtain ⟨b, hb⟩ := card_pos.1 (show 0 < #(((Q.neighborFinset w).erase h).erase u) by
            have := pred_card_le_card_erase (s := (Q.neighborFinset w).erase h) (a := u)
            rw [card_erase_of_mem (by simpa using hw'.1.2.symm), hd w hw'.1.2.ne.symm] at this
            omega)
          simp only [mem_erase, SimpleGraph.mem_neighborFinset] at hb
          have hbh : Q.Adj h b := by
            have h2 := mem_univ b
            rw [huniv] at h2
            simp only [mem_insert, mem_union] at h2
            rcases h2 with h2 | h2 | h2
            · exact absurd h2 hb.2.1
            · exact (hadj b).1 h2
            · exact absurd hb.2.2 (hK.not_adj h2 (disjoint_left.1 hdis ((hadj w).2 hw'.1.2)))
          have hub : Q.Adj u b := by
            by_contra hn
            exact hb.2.2.ne (partner_eq hP hu' hw'.1.2 hbh (Ne.symm hw'.1.1) (Ne.symm hb.1) hw'.2 hn)
          -- `b` is adjacent to `w`, `u`, `h` and to the third neighbour of `u`
          obtain ⟨c, hc'⟩ := card_pos.1 (show 0 < #(((Q.neighborFinset u).erase h).erase b) by
            have := pred_card_le_card_erase (s := (Q.neighborFinset u).erase h) (a := b)
            rw [card_erase_of_mem (by simpa using hu'.symm), hd u hu'.ne.symm] at this
            omega)
          simp only [mem_erase, SimpleGraph.mem_neighborFinset] at hc'
          have hbc : Q.Adj b c := hall b (by simpa using hub) c (by simpa using hc'.2.2) hc'.1.symm
          have hs : ({w, u, h, c} : Finset β) ⊆ Q.neighborFinset b := by
            simp [insert_subset_iff, hb.2.2.symm, hub.symm, hbh.symm, hbc]
          have := card_le_card hs
          have hwc : w ≠ c := fun h' => hw'.2 (h' ▸ hc'.2.2)
          rw [hd b hb.2.1, card_insert_of_notMem (by simp [hw'.1.1, hw'.1.2.ne.symm, hwc]),
            card_insert_of_notMem (by simp [hu'.ne.symm, hc'.2.2.ne]),
            card_pair (Ne.symm hc'.2.1)] at this
          omega
        rwa [hh] at this
      omega
    refine ⟨by omega, fun h71 => ⟨⟨K, hK4, hhK, hK⟩, card_pos.1 (by omega)⟩⟩
  · have := card_bad_le_three hh hR.triple hR.one hR.two
    exact ⟨by omega, fun h71 => by omega⟩

/-- With equality every triple without two pairs of `Q` at a point is present. -/
theorem saturated_nine (hc : Fintype.card β = 9) (hh : #(Q.neighborFinset h) = 4)
    (hd : ∀ x, x ≠ h → #(Q.neighborFinset x) = 3) (hR : NineRules Q h T) (h71 : #T = 71)
    {x y z : β} (n1 : x ≠ y) (n2 : x ≠ z) (n3 : y ≠ z) (a1 : ¬ (Q.Adj x y ∧ Q.Adj x z))
    (a2 : ¬ (Q.Adj x y ∧ Q.Adj y z)) (a3 : ¬ (Q.Adj x z ∧ Q.Adj y z)) : {x, y, z} ∈ T := by
  have hgood : ∀ u v w, ({u, v, w} : Finset β) = {x, y, z} → v ≠ w → Q.Adj u v → ¬ Q.Adj u w := by
    intro u v w he hvw h1 h2
    have m1 : u ∈ ({x, y, z} : Finset β) := by rw [← he]; simp
    have m2 : v ∈ ({x, y, z} : Finset β) := by rw [← he]; simp
    have m3 : w ∈ ({x, y, z} : Finset β) := by rw [← he]; simp
    simp only [mem_insert, mem_singleton] at m1 m2 m3
    have := h1.ne
    have := h2.ne
    have s1 := Q.adj_comm x y
    have s2 := Q.adj_comm x z
    have s3 := Q.adj_comm y z
    rcases m1 with rfl | rfl | rfl <;> rcases m2 with rfl | rfl | rfl <;>
      rcases m3 with rfl | rfl | rfl <;> simp_all
  have hR' : NineRules Q h (insert {x, y, z} T) := by
    refine ⟨fun t ht => ?_, fun u v w hu ht hvw h1 => ?_, fun u v u' v' ht ht' h1 h2 h3 h4 hnd => ?_⟩
    · rcases mem_insert.1 ht with rfl | ht
      · rw [card_insert_of_notMem (by simp [n1, n2]), card_pair n3]
      · exact hR.triple t ht
    · rcases mem_insert.1 ht with he | ht
      · exact hgood u v w he hvw h1
      · exact hR.one u v w hu ht hvw h1
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      rcases mem_insert.1 ht with he | ht
      · exact hgood h u v he hnd.1.1 h1 h2
      rcases mem_insert.1 ht' with he | ht'
      · exact hgood h u' v' he hnd.2.2.1 h3 h4
      exact hR.two u v u' v' ht ht' h1 h2 h3 h4 (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; exact hnd)
  by_contra hn
  have := (internal_nine hc hh hd hR').1
  rw [card_insert_of_notMem hn] at this
  omega

set_option maxHeartbeats 1000000 in
/-- **Nine points, uniqueness.** -/
theorem unique_nine (hc : Fintype.card β = 9) (hh : #(Q.neighborFinset h) = 4)
    (hd : ∀ x, x ≠ h → #(Q.neighborFinset x) = 3) (hR : NineRules Q h T) (h71 : #T = 71) :
    ∃ g : Fin 9 → β, Function.Injective g ∧
      (∀ i j, i ≠ j → (¬ Q.Adj (g i) (g j) ↔ rim i j = true)) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ({g i, g j, g k} ∈ T ↔ core i j k = true) := by
  obtain ⟨⟨K, hK4, hhK, hK⟩, t, ht⟩ := (internal_nine hc hh hd hR).2 h71
  obtain ⟨⟨huniv, hdis⟩, hP⟩ := partner_unique hc hh hd hK4 hhK hK
  have hadj : ∀ u, u ∈ Q.neighborFinset h ↔ Q.Adj h u := fun u => by simp
  obtain ⟨u, v, rfl, huv, a1, a2, a3⟩ := bad_cases hR.triple hR.one ht
  obtain ⟨u', v', huv', he⟩ := card_eq_two.1 (show #(Q.neighborFinset h \ {u, v}) = 2 by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff, a1, a2]), hh, card_pair huv])
  have m1 : u' ∈ Q.neighborFinset h \ {u, v} := by rw [he]; simp
  have m2 : v' ∈ Q.neighborFinset h \ {u, v} := by rw [he]; simp
  simp only [mem_sdiff, hadj, mem_insert, mem_singleton, not_or] at m1 m2
  have b1 : Q.Adj u u' := by
    by_contra h'; exact m1.2.2 (partner_eq hP a1 m1.1 a2 (Ne.symm m1.2.1) huv h' a3)
  have b2 : Q.Adj u v' := by
    by_contra h'; exact m2.2.2 (partner_eq hP a1 m2.1 a2 (Ne.symm m2.2.1) huv h' a3)
  have a3' : ¬ Q.Adj v u := fun h' => a3 h'.symm
  have b3 : Q.Adj v u' := by
    by_contra h'; exact m1.2.1 (partner_eq hP a2 m1.1 a1 (Ne.symm m1.2.2) huv.symm h' a3')
  have b4 : Q.Adj v v' := by
    by_contra h'; exact m2.2.1 (partner_eq hP a2 m2.1 a1 (Ne.symm m2.2.2) huv.symm h' a3')
  have b5 : ¬ Q.Adj u' v' := by
    intro h'
    have hs : ({h, u, v, v'} : Finset β) ⊆ Q.neighborFinset u' := by
      simp [insert_subset_iff, m1.1.symm, b1.symm, b3.symm, h']
    have := card_le_card hs
    rw [hd u' m1.1.ne.symm, card_insert_of_notMem (by simp [a1.ne, a2.ne, m2.1.ne]),
      card_insert_of_notMem (by simp [huv, Ne.symm m2.2.1]), card_pair (Ne.symm m2.2.2)] at this
    omega
  obtain ⟨k₁, k₂, k₃, k₄, c12, c13, c14, c23, c24, c34, rfl⟩ :
      ∃ a b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K = {a, b, c, d} := by
    obtain ⟨a, s, ha, rfl, hs⟩ := card_eq_succ.1 hK4
    obtain ⟨b, c, d, h1, h2, h3, rfl⟩ := card_eq_three.1 hs
    simp only [mem_insert, mem_singleton, not_or] at ha
    exact ⟨a, b, c, d, ha.1, ha.2.1, ha.2.2, h1, h2, h3, rfl⟩
  have hKK : ∀ a ∈ ({k₁, k₂, k₃, k₄} : Finset β), ∀ b ∈ ({k₁, k₂, k₃, k₄} : Finset β), a ≠ b →
      Q.Adj a b := by
    intro a ha b hb hab
    have : b ∈ Q.neighborFinset a := by rw [hK a ha]; exact mem_erase.2 ⟨hab.symm, hb⟩
    simpa using this
  have hKo : ∀ a ∈ ({k₁, k₂, k₃, k₄} : Finset β), ∀ b, b = h ∨ Q.Adj h b → ¬ Q.Adj b a ∧ b ≠ a := by
    intro a ha b hb
    have hbK : b ∉ ({k₁, k₂, k₃, k₄} : Finset β) := by
      rcases hb with rfl | hb
      exacts [hhK, disjoint_left.1 hdis ((hadj b).2 hb)]
    exact ⟨hK.not_adj ha hbK, fun h' => hbK (h' ▸ ha)⟩
  let g : Fin 9 → β := ![h, u, v, u', v', k₁, k₂, k₃, k₄]
  have hsym : ∀ i j, rim i j = rim j i := by decide
  -- adjacency for `i < j`
  have hlt : ∀ i j, i < j → g i ≠ g j ∧ (¬ Q.Adj (g i) (g j) ↔ rim i j = true) := by
    have o1 := fun a ha => hKo a ha h (.inl rfl)
    have o2 := fun a ha => hKo a ha u (.inr a1)
    have o3 := fun a ha => hKo a ha v (.inr a2)
    have o4 := fun a ha => hKo a ha u' (.inr m1.1)
    have o5 := fun a ha => hKo a ha v' (.inr m2.1)
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at o1 o2 o3 o4 o5
    have q1 := hKK k₁ (by simp) k₂ (by simp) c12
    have q2 := hKK k₁ (by simp) k₃ (by simp) c13
    have q3 := hKK k₁ (by simp) k₄ (by simp) c14
    have q4 := hKK k₂ (by simp) k₃ (by simp) c23
    have q5 := hKK k₂ (by simp) k₄ (by simp) c24
    have q6 := hKK k₃ (by simp) k₄ (by simp) c34
    have t : ∀ {a b : β} {i j : Fin 9}, Q.Adj a b → rim i j = false →
        a ≠ b ∧ (¬ Q.Adj a b ↔ rim i j = true) := fun h1 h2 => ⟨h1.ne, by simp [h1, h2]⟩
    have f : ∀ {a b : β} {i j : Fin 9}, ¬ Q.Adj a b ∧ a ≠ b → rim i j = true →
        a ≠ b ∧ (¬ Q.Adj a b ↔ rim i j = true) := fun h1 h2 => ⟨h1.2, by simp [h1.1, h2]⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact t a1 (by decide) | exact t a2 (by decide) | exact t m1.1 (by decide)
      | exact t m2.1 (by decide) | exact t b1 (by decide) | exact t b2 (by decide)
      | exact t b3 (by decide) | exact t b4 (by decide) | exact t q1 (by decide)
      | exact t q2 (by decide) | exact t q3 (by decide) | exact t q4 (by decide)
      | exact t q5 (by decide) | exact t q6 (by decide)
      | exact f ⟨a3, huv⟩ (by decide) | exact f ⟨b5, huv'⟩ (by decide)
      | exact f o1.1 (by decide) | exact f o1.2.1 (by decide) | exact f o1.2.2.1 (by decide)
      | exact f o1.2.2.2 (by decide)
      | exact f o2.1 (by decide) | exact f o2.2.1 (by decide) | exact f o2.2.2.1 (by decide)
      | exact f o2.2.2.2 (by decide)
      | exact f o3.1 (by decide) | exact f o3.2.1 (by decide) | exact f o3.2.2.1 (by decide)
      | exact f o3.2.2.2 (by decide)
      | exact f o4.1 (by decide) | exact f o4.2.1 (by decide) | exact f o4.2.2.1 (by decide)
      | exact f o4.2.2.2 (by decide)
      | exact f o5.1 (by decide) | exact f o5.2.1 (by decide) | exact f o5.2.2.1 (by decide)
      | exact f o5.2.2.2 (by decide)
  have hinj : Function.Injective g := by
    intro i j hij
    rcases lt_trichotomy i j with h' | h' | h'
    exacts [absurd hij (hlt i j h').1, h', absurd hij.symm (hlt j i h').1]
  have hrim : ∀ i j, i ≠ j → (¬ Q.Adj (g i) (g j) ↔ rim i j = true) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h' | h'
    · exact (hlt i j h').2
    · rw [Q.adj_comm, hsym]; exact (hlt j i h').2
  refine ⟨g, hinj, hrim, fun i j k n1 n2 n3 => ?_⟩
  have himg : ∀ i j k, ({g i, g j, g k} : Finset β) = ({i, j, k} : Finset (Fin 9)).image g := by
    intro i j k; simp
  have r1 := hrim i j n1
  have r2 := hrim i k n2
  have r3 := hrim j k n3
  constructor
  · intro hT
    simp only [core, n1, n2, n3, bne_iff_ne, ne_eq, not_false_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, and_self, true_and, ← r1, ← r2, ← r3]
    by_cases hb : {g i, g j, g k} ∈ badTriples Q T
    · right
      have h2 := bad_unique hR hP hb ht
      have h3 : ({h, u, v} : Finset β) = ({0, 1, 2} : Finset (Fin 9)).image g := himg 0 1 2
      rw [himg, h3] at h2
      exact image_injective hinj h2
    · left
      have c1 : ¬ (Q.Adj (g i) (g j) ∧ Q.Adj (g i) (g k)) := fun h' =>
        hb (mem_badTriples hT (hinj.ne n3) h'.1 h'.2)
      have c2 : ¬ (Q.Adj (g i) (g j) ∧ Q.Adj (g j) (g k)) := fun h' => by
        have e : ({g i, g j, g k} : Finset β) = {g j, g i, g k} := Finset.insert_comm _ _ _
        rw [e] at hb hT
        exact hb (mem_badTriples hT (hinj.ne n2) h'.1.symm h'.2)
      have c3 : ¬ (Q.Adj (g i) (g k) ∧ Q.Adj (g j) (g k)) := fun h' => by
        have e : ({g i, g j, g k} : Finset β) = {g k, g i, g j} := by
          rw [Finset.pair_comm, Finset.insert_comm]
        rw [e] at hb hT
        exact hb (mem_badTriples hT (hinj.ne n1) h'.1.symm h'.2.symm)
      tauto
  · intro hcore
    simp only [core, n1, n2, n3, bne_iff_ne, ne_eq, not_false_eq_true, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, and_self, true_and, ← r1, ← r2, ← r3] at hcore
    rcases hcore with hcore | hcore
    · exact saturated_nine hc hh hd hR h71 (hinj.ne n1) (hinj.ne n2) (hinj.ne n3) (by tauto)
        (by tauto) (by tauto)
    · rw [himg, hcore, ← himg]; exact (mem_filter.1 ht).1

end EdgeCriticalTreeTriples
