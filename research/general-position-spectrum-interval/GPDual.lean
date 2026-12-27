import GPEndpointUpper

/-!
# Two induced paths separated by a vertex

A single order loses one vertex on each side, simultaneously against
ordinary capacity without q and anchored capacity with q. The endpoint
assignment inequality then gives a loss of two on the whole set.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {A B S : Finset V} {q : V} {t : ℕ}

/-- If q contributes to anchored capacity, prepend q to an ordinary
excluding order. Otherwise the prescribed-first order suffices even for
the subsets that omit q. -/
theorem dual_side_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (qa : q ∉ A) (left : ContainsP3 U A) :
    ∃ k : V → ℕ, (∀ u ∈ insert q A, ∀ v ∈ insert q A, k u = k v → u = v) ∧
      (∀ v ∈ A, k q < k v) ∧
      ∀ S ⊆ insert q A, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → k u < k v) →
        (S ∩ A).card < cap U A ∧ S.card < anchoredCap U q (insert q A) := by
  rcases le_or_gt (anchoredCap U q (insert q A)) (cap U A) with low | high
  · obtain ⟨k, inj, first, small⟩ := (prescribed_order_iff sym loopless qa).mpr (.inl left)
    refine ⟨k, inj, first, ?_⟩
    intro S sub D o tr fwd
    have h := small S sub D o tr fwd
    exact ⟨(card_le_card inter_subset_left).trans_lt (h.trans_le low), h⟩
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩ := left
  obtain ⟨j, inj, small⟩ := excluding_order U sym loopless A ha hb hc ab bc ac gap
  let k (v : V) := if v = q then 0 else j v + 1
  have onA {v : V} (hv : v ∈ A) : k v = j v + 1 :=
    ite_eq_right (show v ≠ q from fun e => qa (e ▸ hv))
  have first (v : V) (hv : v ∈ A) : k q < k v := by simp [onA hv, show k q = 0 by simp [k]]
  refine ⟨k, ?_, first, ?_⟩
  · intro u hu v hv eq
    rcases mem_insert.mp hu with rfl | ha <;> rcases mem_insert.mp hv with rfl | hb
    · rfl
    · exact ((first _ hb).ne eq).elim
    · exact ((first _ ha).ne eq.symm).elim
    rw [onA ha, onA hb] at eq
    exact inj _ ha _ hb (Nat.add_right_cancel eq)
  intro S sub D o tr fwd
  have low : (S ∩ A).card < cap U A := by
    refine small _ inter_subset_right D o
      (fun _ hu _ hv _ hw => tr _ (inter_subset_left hu) _ (inter_subset_left hv) _ (inter_subset_left hw)) ?_
    intro u hu v hv e
    have h := fwd u (inter_subset_left hu) v (inter_subset_left hv) e
    rw [onA (inter_subset_right hu), onA (inter_subset_right hv)] at h
    omega
  have rest : S \ A ⊆ {q} := by
    intro u hu
    obtain ⟨hs, out⟩ := mem_sdiff.mp hu
    exact mem_singleton.mpr ((mem_insert.mp (sub hs)).resolve_right out)
  have := (card_le_card rest).trans_eq (card_singleton _)
  have := card_inter_add_card_sdiff S A
  exact ⟨low, by omega⟩

omit [Fintype V] in
private theorem side_restrict {D : Arcs V} {k f r : V → ℕ} {i : ℕ}
    (inj : ∀ u ∈ insert q A, ∀ v ∈ insert q A, k u = k v → u = v)
    (small : ∀ T ⊆ insert q A, ∀ E, Orients U E → TransitiveOn E T →
      (∀ u ∈ T, ∀ v ∈ T, E u v → k u < k v) →
      (T ∩ A).card < cap U A ∧ T.card < anchoredCap U q (insert q A))
    (same : ∀ u ∈ insert q A, f u = k u + i)
    (mono : ∀ u v, f u < f v → r u < r v)
    (o : Orients U D) (tr : TransitiveOn D S)
    (fw : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) :
    (S ∩ A).card < cap U A ∧ (S ∩ insert q A).card < anchoredCap U q (insert q A) := by
  have low := small (S ∩ insert q A) inter_subset_right D o
    (fun _ hu _ hv _ hw => tr _ (inter_subset_left hu) _ (inter_subset_left hv) _ (inter_subset_left hw))
  rw [inter_assoc, inter_eq_right.mpr (subset_insert q A)] at low
  apply low
  intro u hu v hv e
  obtain ⟨su, au⟩ := mem_inter.mp hu
  obtain ⟨sv, av⟩ := mem_inter.mp hv
  have h := fw _ su _ sv e
  rcases lt_trichotomy (k u) (k v) with l | l | l
  · exact l
  · exact (h.ne (congrArg r (inj u au v av l))).elim
  exact (h.asymm (mono _ _ (by rw [same _ av, same _ au]; omega))).elim

omit [Fintype V] in
private theorem split_size (sub : S ⊆ A ∪ B) :
    S.card ≤ (S ∩ A).card + (S ∩ B).card := by
  have h := card_union_le (S ∩ A) (S ∩ B)
  rwa [← inter_union_distrib_left, inter_eq_left.mpr sub] at h

/-- No connectivity of the two sides is required. The same order
works whether q is selected or not. -/
theorem dual_order (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (dis : Disjoint A B) (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y)
    (qa : q ∉ A) (qb : q ∉ B) (left : ContainsP3 U A) (right : ContainsP3 U B) :
    ∃ r : V → ℕ, Function.Injective r ∧ (∀ v ∈ A ∪ B, r q < r v) ∧
      ∀ S ⊆ insert q (A ∪ B), ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) →
        S.card + 2 ≤ anchoredCap U q (insert q (A ∪ B)) ∧
        (S ∩ A).card < cap U A ∧ (S ∩ insert q A).card < anchoredCap U q (insert q A) ∧
        (S ∩ B).card < cap U B ∧ (S ∩ insert q B).card < anchoredCap U q (insert q B) := by
  obtain ⟨k, ik, fk, sk⟩ := dual_side_order sym loopless qa left
  obtain ⟨j, ij, fj, sj⟩ := dual_side_order sym loopless qb right
  let f (u : V) := if u ∈ B then j u + k q else k u + j q
  have fa (u) (hu : u ∈ insert q A) : f u = k u + j q := by
    apply ite_eq_right
    rcases mem_insert.mp hu with rfl | h
    · exact qb
    exact disjoint_left.mp dis h
  have fb (u) (hu : u ∈ insert q B) : f u = j u + k q := by
    rcases mem_insert.mp hu with rfl | h
    · rw [fa _ (mem_insert_self ..), Nat.add_comm]
    exact ite_eq_left h
  obtain ⟨r, inj, mono⟩ := refine_blocks f
  refine ⟨r, inj, ?_, ?_⟩
  · intro v hv
    apply mono
    rcases mem_union.mp hv with h | h
    · rw [fa _ (mem_insert_self ..), fa _ (mem_insert_of_mem h)]
      exact Nat.add_lt_add_right (fk v h) _
    rw [fb _ (mem_insert_self ..), fb _ (mem_insert_of_mem h)]
    exact Nat.add_lt_add_right (fj v h) _
  intro S sub D o tr fw
  obtain ⟨sa, xa⟩ := side_restrict ik sk fa mono o tr fw
  obtain ⟨sb, xb⟩ := side_restrict ij sj fb mono o tr fw
  refine ⟨?_, sa, xa, sb, xb⟩
  rcases assign_endpoint sym o dis sep qa qb with le | le
  · rw [← insert_union] at sub
    have := split_size sub
    omega
  rw [union_comm A B, ← insert_union] at sub
  have := split_size sub
  omega

/-- A terminal set admits every target between the order bound plus
two and its transitive capacity. -/
theorem order_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    {H : Finset V} (outside : HasPath U (univ \ H)) (hi : t ≤ cap U H)
    (r : V → ℕ) (inj : ∀ u ∈ H, ∀ v ∈ H, r u = r v → u = v)
    (bound : ∀ S ⊆ H, ∀ D, Orients U D → TransitiveOn D S →
      (∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) → S.card + 2 ≤ t) :
    ∃ E, Orients U E ∧ score E = t := by
  by_contra miss
  obtain ⟨_, path⟩ := outside
  obtain ⟨D, R, state, _, _, size, gen⟩ := initial U sym loopless H path
  have init : t ≤ score D := hi.trans (size.symm.trans_le (score_bound D R gen))
  obtain ⟨S, sub, E, o, tr, fwd, big⟩ :=
    selected_order U sym H r inj state init (fun F ofF eq => miss ⟨F, ofF, eq⟩)
  have := bound S sub E o tr fwd
  omega

/-- Both the anchored and ordinary terminal capacities occur. -/
theorem dual_score (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (dis : Disjoint A B) (sep : ∀ x ∈ A, ∀ y ∈ B, ¬ U x y)
    (qa : q ∉ A) (qb : q ∉ B) (left : ContainsP3 U A) (right : ContainsP3 U B)
    (outside : HasPath U (univ \ insert q (A ∪ B)))
    (lo : anchoredCap U q (insert q (A ∪ B)) ≤ t)
    (hi : t ≤ cap U (insert q (A ∪ B))) :
    ∃ E, Orients U E ∧ score E = t := by
  obtain ⟨r, inj, _, bound⟩ := dual_order sym loopless dis sep qa qb left right
  exact order_score sym loopless outside hi r (fun _ _ _ _ h => inj h)
    (fun S sub D o tr fwd => (bound S sub D o tr fwd).1.trans lo)

/-- The two parts may even have edges between them when the capacity
of their union is additive. -/
theorem dual_mixed (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (dis : Disjoint A B) (left : ContainsP3 U A) (right : ContainsP3 U B)
    (outside : HasPath U (univ \ (A ∪ B))) (lo : cap U A + cap U B ≤ t)
    (hi : t ≤ cap U (A ∪ B)) : ∃ E, Orients U E ∧ score E = t := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩ := left
  obtain ⟨k, ik, sk⟩ := excluding_order U sym loopless A ha hb hc ab bc ac gap
  obtain ⟨d, hd, e, he, g, hg, de, eg, dg, miss⟩ := right
  obtain ⟨j, ij, sj⟩ := excluding_order U sym loopless B hd he hg de eg dg miss
  let f (v : V) := if v ∈ A then 2 * k v else 2 * j v + 1
  have inj (u : V) (hu : u ∈ A ∪ B) (v : V) (hv : v ∈ A ∪ B) (eq : f u = f v) :
      u = v := by
    by_cases au : u ∈ A <;> by_cases av : v ∈ A <;> simp only [f, au, av, ite_true, ite_false] at eq
    · exact ik u au v av (by omega)
    · omega
    · omega
    exact ij u ((mem_union.mp hu).resolve_left au) v ((mem_union.mp hv).resolve_left av) (by omega)
  apply order_score sym loopless outside hi f inj
  intro S sub D o tr fw
  have sa : (S ∩ A).card < cap U A := by
    refine sk _ inter_subset_right D o (fun _ u _ v _ w =>
      tr _ (inter_subset_left u) _ (inter_subset_left v) _ (inter_subset_left w)) ?_
    intro u hu v hv edge
    have h := fw u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 edge
    simp only [f, (mem_inter.mp hu).2, (mem_inter.mp hv).2, ite_true] at h
    omega
  have sb : (S ∩ B).card < cap U B := by
    refine sj _ inter_subset_right D o (fun _ u _ v _ w =>
      tr _ (inter_subset_left u) _ (inter_subset_left v) _ (inter_subset_left w)) ?_
    intro u hu v hv edge
    have h := fw u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 edge
    simp only [f, disjoint_right.mp dis (mem_inter.mp hu).2,
      disjoint_right.mp dis (mem_inter.mp hv).2, ite_false] at h
    omega
  have := split_size sub
  omega

end GPInterval.Rank.Pair
