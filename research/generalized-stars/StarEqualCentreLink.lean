import StarEqualOverlapDefs
import StarEqualCentreDefs

/-!
# Recovering the two middle pairs from a tight link

Let D be the two neighbours outside W. Eleven incidences on D in the
seven opposite triples force four triples using all of D and three using
just one of its points. The pair count leaves room for at most two pairs
within W, so one of them occurs with both points of D.
-/

namespace Stars.Eleven.Centre
open Finset

variable {A : Type*} [DecidableEq A] {F G S : Finset (Finset A)} {D W : Finset A}

private theorem split_link (u : Uniform F 3) (inside : ∀ T ∈ F, T ⊆ D ∪ W)
    (two : D.card = 2) (four : W.card = 4)
    (seven : F.card = 7) (total : (∑ T ∈ F, (T ∩ D).card) = 11) :
    (∀ w ∈ W, insert w D ∈ F) ∧
      ∃ S ⊆ F, S.card = 3 ∧ ∀ T ∈ S, (T ∩ D).card = 1 := by
  let B := F.filter (D ⊆ ·)
  have sub : B ⊆ W.image (fun w => insert w D) := by
    intro T ht
    obtain ⟨mem, dt⟩ := mem_filter.mp ht
    obtain ⟨w, hw⟩ := card_eq_one.mp (show (T \ D).card = 1 by
      rw [card_sdiff_of_subset dt, u T mem, two])
    have wt : w ∈ T \ D := hw.symm ▸ mem_singleton_self _
    obtain ⟨tin, out⟩ := mem_sdiff.mp wt
    refine mem_image.mpr ⟨w, (mem_union.mp (inside T mem tin)).resolve_left out, ?_⟩
    rw [← union_singleton, ← hw, union_sdiff_of_subset dt]
  have le : B.card ≤ 4 := (card_le_card sub).trans (card_image_le.trans_eq four)
  have cost (T) (_ : T ∈ F) :
      (T ∩ D).card ≤ 1 + (if D ⊆ T then 1 else 0) := by
    by_cases dt : D ⊆ T
    · rw [ite_eq_left dt, inter_eq_right.mpr dt, two]
    rw [ite_eq_right dt]
    have lt : (T ∩ D).card < D.card :=
      card_lt_card ⟨inter_subset_right, fun h => dt (h.trans inter_subset_left)⟩
    omega
  have sum : (∑ T ∈ F, (1 + if D ⊆ T then 1 else 0 : ℕ)) = F.card + B.card := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← card_filter]
  have lower := sum_le_sum cost
  rw [total, sum] at lower
  have size : B.card = 4 := by omega
  have exactCost := (sum_eq_sum_iff_of_le cost).mp (by rw [sum, total]; omega)
  have all := eq_of_subset_of_card_le sub (card_image_le.trans (by omega))
  refine ⟨fun w hw => (filter_subset _ _) (all.symm ▸ mem_image.mpr ⟨w, hw, rfl⟩),
    F.filter (fun T => ¬ D ⊆ T), filter_subset _ _, ?_, ?_⟩
  · have count := card_filter_add_card_filter_not (s := F) (D ⊆ ·)
    unfold B at size
    omega
  intro T ht
  obtain ⟨mem, out⟩ := mem_filter.mp ht
  rw [exactCost T mem, ite_eq_right out]

private theorem two_pairs (u : Uniform G 2) (two : D.card = 2) (apart : Disjoint D W)
    (eleven : G.card = 11) (total : (∑ e ∈ G, (e ∩ D).card) = 10) :
    (G.filter (· ⊆ W)).card ≤ 2 := by
  have cost (e) (he : e ∈ G) :
      (e ∩ D).card + (if e ⊆ W then 1 else 0) ≤ 1 + (if e = D then 1 else 0) := by
    by_cases ew : e ⊆ W
    · rw [disjoint_iff_inter_eq_empty.mp (apart.symm.mono_left ew), card_empty, ite_eq_left ew]
      omega
    rw [ite_eq_right ew]
    by_cases same : e = D
    · rw [ite_eq_left same, same, inter_self, two]
    rw [ite_eq_right same]
    have lt : (e ∩ D).card < e.card := by
      refine card_lt_card ⟨inter_subset_left, fun h => same ?_⟩
      exact eq_of_subset_of_card_le (h.trans inter_subset_right) (by rw [two, u e he])
    rw [u e he] at lt
    omega
  have excess : (G.filter (· = D)).card ≤ 1 :=
    card_le_one.mpr fun _ he _ hf => (mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm
  have count := sum_le_sum cost
  rw [sum_add_distrib, sum_add_distrib, total, sum_const, smul_eq_mul, mul_one,
    ← card_filter, ← card_filter] at count
  omega

private theorem repeated_pair (u : Uniform S 3) (inside : ∀ T ∈ S, T ⊆ D ∪ W)
    (two : D.card = 2) (apart : Disjoint D W) (three : S.card = 3)
    (one : ∀ T ∈ S, (T ∩ D).card = 1)
    (few : (S.image (· ∩ W)).card ≤ 2) :
    ∃ P Q : Finset A, P ⊆ W ∧ P.card = 2 ∧ Q ⊆ W ∧ Q.card = 2 ∧ P ≠ Q ∧
      (∀ y ∈ D, insert y P ∈ S) ∧ ∃ m ∈ D, insert m Q ∈ S := by
  have shape (T) (ht : T ∈ S) :
      (T ∩ W).card = 2 ∧ ∃ y ∈ D, T = insert y (T ∩ W) := by
    have cut : T ∩ D ∪ T ∩ W = T := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr (inside T ht)]
    have count := card_union_of_disjoint (apart.mono
      (inter_subset_right (s₁ := T)) (inter_subset_right (s₁ := T)))
    rw [cut, u T ht, one T ht] at count
    obtain ⟨y, hy⟩ := card_eq_one.mp (one T ht)
    have yd : y ∈ D := (mem_inter.mp (show y ∈ T ∩ D by rw [hy]; simp)).2
    rw [hy, singleton_union] at cut
    exact ⟨by omega, y, yd, cut.symm⟩
  obtain ⟨T, ht, U, hu, same, ne⟩ :
      ∃ T ∈ S, ∃ U ∈ S, T ∩ W = U ∩ W ∧ T ≠ U := by
    by_contra! bad
    have inj : Set.InjOn (· ∩ W) (↑S : Set (Finset A)) := bad
    rw [card_image_of_injOn inj] at few
    omega
  obtain ⟨pt, a, ad, ta⟩ := shape T ht
  obtain ⟨_, b, bd, ub⟩ := shape U hu
  rw [← same] at ub
  have ab : a ≠ b := fun e => ne (ta.trans ((congrArg (fun y => insert y (T ∩ W)) e).trans ub.symm))
  have all : ({a,b} : Finset A) = D := eq_of_subset_of_card_le
    (insert_subset ad (singleton_subset_iff.mpr bd)) (by rw [card_pair ab, two])
  let P := T ∩ W
  have both (y) (hy : y ∈ D) : insert y P ∈ S := by
    rw [← all, mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact ta ▸ ht
    · exact ub ▸ hu
  obtain ⟨R, hr, extra⟩ := exists_mem_notMem_of_card_lt_card
    (show (D.image (fun y => insert y P)).card < S.card from
      card_image_le.trans_lt (by omega))
  obtain ⟨qr, m, md, rm⟩ := shape R hr
  refine ⟨P, R ∩ W, inter_subset_right, pt, inter_subset_right, qr, ?_,
    both, m, md, rm ▸ hr⟩
  intro eq
  rw [← eq] at rm
  exact extra (mem_image.mpr ⟨m, md, rm.symm⟩)

/-- The seven triples in the link at x include all four extensions of D,
both extensions of P by one point of D, and one extension of Q. -/
theorem tight_link {E H : Finset (Finset A)} {V : Finset A} {x : A}
    (s : Setup E H V) (t : Light.Tight E H x W) :
    let D := nbr E x \ W
    D.card = 2 ∧ Disjoint D W ∧
      (∀ w ∈ W, insert w D ∈ linkFamily E {x}) ∧
      ∃ P Q : Finset A, P ⊆ W ∧ P.card = 2 ∧ Q ⊆ W ∧ Q.card = 2 ∧ P ≠ Q ∧
        (∀ y ∈ D, insert y P ∈ linkFamily E {x}) ∧
        ∃ m ∈ D, insert m Q ∈ linkFamily E {x} := by
  intro D
  let F := linkFamily E {x}
  let G := linkFamily H {x}
  obtain ⟨u, graph⟩ := setup_graph s x
  have two : D.card = 2 := by
    unfold D
    rw [card_sdiff_of_subset t.sub, t.six, t.four]
  have apart : Disjoint D W := disjoint_sdiff.symm
  have on (T) (ht : T ∈ F) : T ⊆ D ∪ W := by
    unfold D
    rw [sdiff_union_of_subset t.sub]
    exact subset_biUnion_of_mem id ht
  have seven : F.card = 7 := (linkFamily_card E {x}).trans t.dx
  have eleven : G.card = 11 := (linkFamily_card H {x}).trans t.ex
  obtain ⟨all, S, sub, three, one⟩ := split_link u on two t.four seven t.triples
  have unif : Uniform G 2 := KK.link_uniform s.host_uniform x
  have middle : S.image (· ∩ W) ⊆ G.filter (· ⊆ W) := by
    intro R hr
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hr
    have cut : T \ W = T ∩ D := by
      ext a
      constructor
      · intro h
        obtain ⟨at', aw⟩ := mem_sdiff.mp h
        exact mem_inter.mpr ⟨at', (mem_union.mp (on T (sub ht) at')).resolve_right aw⟩
      intro h
      obtain ⟨at', ad⟩ := mem_inter.mp h
      exact mem_sdiff.mpr ⟨at', disjoint_left.mp apart ad⟩
    have size := card_sdiff_add_card_inter T W
    rw [cut, one T ht, u T (sub ht)] at size
    refine mem_filter.mpr ⟨?_, inter_subset_right⟩
    unfold G
    rw [← graph]
    exact mem_biUnion.mpr ⟨T, sub ht, mem_powersetCard.mpr ⟨inter_subset_left, by omega⟩⟩
  have few := (card_le_card middle).trans (two_pairs unif two apart eleven t.pairs)
  obtain ⟨P, Q, pw, pp, qw, qq, ne, both, m, md, use⟩ := repeated_pair
    (fun T h => u T (sub h)) (fun T h => on T (sub h)) two apart three one few
  exact ⟨two, apart, all, P, Q, pw, pp, qw, qq, ne,
    fun y hy => sub (both y hy), m, md, sub use⟩

end Stars.Eleven.Centre
