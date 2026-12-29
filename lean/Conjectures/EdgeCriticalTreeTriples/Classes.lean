import Conjectures.EdgeCriticalTreeTriples.OffCover

/-!
# Counting triples by their position relative to a dominating set
-/

namespace EdgeCriticalTreeTriples

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Triples with two vertices in `S` and the third in `A`, counted in ordered pairs. -/
lemma two_mul_card_pairs_le {H F : Finset (Finset V)} (hH : IsTripleSystem H) (S A : Finset V)
    (hF : ∀ h ∈ F, h ∈ H ∧ ∃ x ∈ S, ∃ z ∈ S, ∃ y ∈ A, h = {x, z, y}) :
    2 * #F ≤ ∑ y ∈ A, ∑ x ∈ S, #{z ∈ S | {x, z, y} ∈ H} := by
  let Q : Finset (Σ _ : V, Σ _ : V, V) := A.sigma fun y => S.sigma fun x => {z ∈ S | {x, z, y} ∈ H}
  have hQ : #Q = ∑ y ∈ A, ∑ x ∈ S, #{z ∈ S | {x, z, y} ∈ H} := by
    simp only [Q, card_sigma]
  rw [← hQ]
  let f : (Σ _ : V, Σ _ : V, V) → Finset V := fun q => {q.2.1, q.2.2, q.1}
  have h1 : ∑ h ∈ F, #{q ∈ Q | f q = h} ≤ #Q := by
    rw [← card_biUnion]
    · exact card_le_card fun q hq => by
        obtain ⟨h, -, hq⟩ := mem_biUnion.1 hq; exact (mem_filter.1 hq).1
    · intro h _ h' _ hne
      rw [Function.onFun, disjoint_left]
      intro q hq hq'
      exact hne ((mem_filter.1 hq).2.symm.trans (mem_filter.1 hq').2)
  refine le_trans ?_ h1
  rw [mul_comm, ← smul_eq_mul]
  refine card_nsmul_le_sum _ _ _ fun h hh => ?_
  obtain ⟨hhH, x, hx, z, hz, y, hy, rfl⟩ := hF h hh
  have hne := (triple_ne hH hhH).1
  have h2 : ({⟨y, x, z⟩, ⟨y, z, x⟩} : Finset (Σ _ : V, Σ _ : V, V)) ⊆
      {q ∈ Q | f q = {x, z, y}} := by
    intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · exact mem_filter.2 ⟨mem_sigma.2 ⟨hy, mem_sigma.2 ⟨hx, mem_filter.2 ⟨hz, hhH⟩⟩⟩, rfl⟩
    · rw [mem_singleton] at hq; subst hq
      have e : ({z, x, y} : Finset V) = {x, z, y} := Finset.insert_comm _ _ _
      exact mem_filter.2 ⟨mem_sigma.2 ⟨hy, mem_sigma.2 ⟨hz, mem_filter.2 ⟨hx, by
        change {z, x, y} ∈ H; rw [e]; exact hhH⟩⟩⟩, e⟩
  refine le_trans (le_of_eq ?_) (card_le_card h2)
  rw [card_pair]
  intro h
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact hne h.1

omit [Fintype V] in
/-- Triples with one vertex in each of three sets. -/
lemma card_transversal_le {H F : Finset (Finset V)} (A B C : Finset V)
    (hF : ∀ h ∈ F, h ∈ H ∧ ∃ x ∈ A, ∃ w ∈ B, ∃ y ∈ C, h = {x, w, y}) :
    #F ≤ ∑ x ∈ A, ∑ w ∈ B, #{y ∈ C | {x, w, y} ∈ H} := by
  let Q : Finset (Σ _ : V, Σ _ : V, V) := A.sigma fun x => B.sigma fun w => {y ∈ C | {x, w, y} ∈ H}
  have hQ : #Q = ∑ x ∈ A, ∑ w ∈ B, #{y ∈ C | {x, w, y} ∈ H} := by
    simp only [Q, card_sigma]
  rw [← hQ]
  refine (card_le_card (t := Q.image fun q => {q.1, q.2.1, q.2.2}) fun h hh => ?_).trans
    card_image_le
  obtain ⟨hhH, x, hx, w, hw, y, hy, rfl⟩ := hF h hh
  exact mem_image.2 ⟨⟨x, w, y⟩, mem_sigma.2 ⟨hx, mem_sigma.2 ⟨hw, mem_filter.2 ⟨hy, hhH⟩⟩⟩, rfl⟩

/-- The kinds of triples relative to a partition into `W`, `Y` and `B`. -/
lemma card_le_classes' {H : Finset (Finset V)} (hH : IsTripleSystem H) (W Y B : Finset V)
    (hp : ∀ v, v ∈ W ∨ v ∈ Y ∨ v ∈ B)
    (hoff : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → x ∈ B ∧ z ∈ B) :
    2 * #H ≤ 2 * #{h ∈ H | ∃ x ∈ W, ∃ w ∈ W, ∃ y ∈ (univ : Finset V), h = {x, w, y}} +
      ∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} +
      2 * ∑ x ∈ B, ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} + 2 * (#W * #B * #B) +
      ∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} + 2 * #{h ∈ H | h ⊆ B} := by
  classical
  let K₁ := {h ∈ H | ∃ x ∈ W, ∃ w ∈ W, ∃ y ∈ (univ : Finset V), h = {x, w, y}}
  let K₂ := {h ∈ H | ∃ x ∈ Y, ∃ z ∈ Y, ∃ y ∈ W, h = {x, z, y}}
  let K₃ := {h ∈ H | ∃ x ∈ B, ∃ w ∈ W, ∃ y ∈ Y, h = {x, w, y}}
  let K₄ := {h ∈ H | ∃ x ∈ W, ∃ w ∈ B, ∃ y ∈ B, h = {x, w, y}}
  let K₅ := {h ∈ H | ∃ x ∈ B, ∃ z ∈ B, ∃ y ∈ Y, h = {x, z, y}}
  let K₆ := {h ∈ H | h ⊆ B}
  have hcov : H ⊆ K₁ ∪ K₂ ∪ K₃ ∪ K₄ ∪ K₅ ∪ K₆ := by
    intro h hh
    obtain ⟨a, b, c, -, -, -, rfl⟩ := card_eq_three.1 (hH h hh)
    have p1 : ({a, b, c} : Finset V) = {a, c, b} := by rw [Finset.pair_comm]
    have p2 : ({a, b, c} : Finset V) = {b, a, c} := Finset.insert_comm _ _ _
    have p3 : ({a, b, c} : Finset V) = {b, c, a} := by rw [p2, Finset.pair_comm]
    have p4 : ({a, b, c} : Finset V) = {c, a, b} := by rw [p1, Finset.insert_comm]
    have p5 : ({a, b, c} : Finset V) = {c, b, a} := by rw [p4, Finset.pair_comm]
    -- the vertices sorted by their position
    have main : ∀ x y z, ({a, b, c} : Finset V) = {x, y, z} → (x ∈ W ∧ y ∈ W) ∨
        (x ∈ Y ∧ y ∈ Y ∧ z ∈ W) ∨ (x ∈ B ∧ y ∈ W ∧ z ∈ Y) ∨ (x ∈ W ∧ y ∈ B ∧ z ∈ B) ∨
        (x ∈ B ∧ y ∈ B ∧ z ∈ Y) ∨ (x ∈ B ∧ y ∈ B ∧ z ∈ B) ∨ (z ∈ Y ∧ x ∉ W ∧ y ∉ W) →
        {a, b, c} ∈ K₁ ∪ K₂ ∪ K₃ ∪ K₄ ∪ K₅ ∪ K₆ := by
      intro x y z he h
      simp only [mem_union, K₁, K₂, K₃, K₄, K₅, K₆, mem_filter]
      rcases h with h | h | h | h | h | h | h
      · exact .inl (.inl (.inl (.inl (.inl ⟨hh, x, h.1, y, h.2, z, mem_univ _, he⟩))))
      · exact .inl (.inl (.inl (.inl (.inr ⟨hh, x, h.1, y, h.2.1, z, h.2.2, he⟩))))
      · exact .inl (.inl (.inl (.inr ⟨hh, x, h.1, y, h.2.1, z, h.2.2, he⟩)))
      · exact .inl (.inl (.inr ⟨hh, x, h.1, y, h.2.1, z, h.2.2, he⟩))
      · exact .inl (.inr ⟨hh, x, h.1, y, h.2.1, z, h.2.2, he⟩)
      · refine .inr ⟨hh, ?_⟩
        rw [he]; intro v hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        exacts [h.1, h.2.1, h.2.2]
      · have := hoff x y z (he ▸ hh) h.1 h.2.1 h.2.2
        exact .inl (.inr ⟨hh, x, this.1, y, this.2, z, h.1, he⟩)
    by_cases wa : a ∈ W <;> by_cases wb : b ∈ W <;> by_cases wc : c ∈ W
    · exact main a b c rfl (.inl ⟨wa, wb⟩)
    · exact main a b c rfl (.inl ⟨wa, wb⟩)
    · exact main a c b p1 (.inl ⟨wa, wc⟩)
    · rcases (hp b).resolve_left wb with yb | bb <;> rcases (hp c).resolve_left wc with yc | bc
      · exact main b c a p3 (.inr (.inl ⟨yb, yc, wa⟩))
      · exact main c a b p4 (.inr (.inr (.inl ⟨bc, wa, yb⟩)))
      · exact main b a c p2 (.inr (.inr (.inl ⟨bb, wa, yc⟩)))
      · exact main a b c rfl (.inr (.inr (.inr (.inl ⟨wa, bb, bc⟩))))
    · exact main b c a p3 (.inl ⟨wb, wc⟩)
    · rcases (hp a).resolve_left wa with ya | ba <;> rcases (hp c).resolve_left wc with yc | bc
      · exact main a c b p1 (.inr (.inl ⟨ya, yc, wb⟩))
      · exact main c b a p5 (.inr (.inr (.inl ⟨bc, wb, ya⟩)))
      · exact main a b c rfl (.inr (.inr (.inl ⟨ba, wb, yc⟩)))
      · exact main b a c p2 (.inr (.inr (.inr (.inl ⟨wb, ba, bc⟩))))
    · rcases (hp a).resolve_left wa with ya | ba <;> rcases (hp b).resolve_left wb with yb | bb
      · exact main a b c rfl (.inr (.inl ⟨ya, yb, wc⟩))
      · exact main b c a p3 (.inr (.inr (.inl ⟨bb, wc, ya⟩)))
      · exact main a c b p1 (.inr (.inr (.inl ⟨ba, wc, yb⟩)))
      · exact main c a b p4 (.inr (.inr (.inr (.inl ⟨wc, ba, bb⟩))))
    · rcases (hp a).resolve_left wa with ya | ba
      · exact main b c a p3 (.inr (.inr (.inr (.inr (.inr (.inr ⟨ya, wb, wc⟩))))))
      rcases (hp b).resolve_left wb with yb | bb
      · exact main a c b p1 (.inr (.inr (.inr (.inr (.inr (.inr ⟨yb, wa, wc⟩))))))
      rcases (hp c).resolve_left wc with yc | bc
      · exact main a b c rfl (.inr (.inr (.inr (.inr (.inr (.inr ⟨yc, wa, wb⟩))))))
      · exact main a b c rfl (.inr (.inr (.inr (.inr (.inr (.inl ⟨ba, bb, bc⟩))))))
  have triv : ∀ A B C : Finset V, ∑ x ∈ A, ∑ w ∈ B, #{y ∈ C | {x, w, y} ∈ H} ≤
      #A * #B * #C := by
    intro A B C
    calc ∑ x ∈ A, ∑ w ∈ B, #{y ∈ C | {x, w, y} ∈ H} ≤ ∑ x ∈ A, ∑ w ∈ B, #C :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
      _ = _ := by simp [mul_assoc]
  have c2 : 2 * #K₂ ≤ ∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} :=
    two_mul_card_pairs_le hH Y W fun h hh => by simpa only [K₂, mem_filter] using hh
  have c3 : #K₃ ≤ ∑ x ∈ B, ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} :=
    card_transversal_le B W Y fun h hh => by simpa only [K₃, mem_filter] using hh
  have c4 : #K₄ ≤ #W * #B * #B :=
    (card_transversal_le W B B fun h hh => by simpa only [K₄, mem_filter] using hh).trans
      (triv W B B)
  have c5 : 2 * #K₅ ≤ ∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} :=
    two_mul_card_pairs_le hH B Y fun h hh => by simpa only [K₅, mem_filter] using hh
  have h1 : #H ≤ #K₁ + #K₂ + #K₃ + #K₄ + #K₅ + #K₆ := by
    refine (card_le_card hcov).trans ?_
    iterate 4 refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    exact card_union_le _ _
  change 2 * #H ≤ 2 * #K₁ + _ + _ + _ + _ + 2 * #K₆
  omega

/-- The kinds of triples, with the trivial bound for those with two vertices in `W`. -/
lemma card_le_classes {H : Finset (Finset V)} (hH : IsTripleSystem H) (W Y B : Finset V)
    (hp : ∀ v, v ∈ W ∨ v ∈ Y ∨ v ∈ B)
    (hoff : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → x ∈ B ∧ z ∈ B) :
    2 * #H ≤ 2 * (#W * #W * Fintype.card V) + ∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} +
      2 * ∑ x ∈ B, ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} + 2 * (#W * #B * #B) +
      ∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} + 2 * #{h ∈ H | h ⊆ B} := by
  have h1 := card_le_classes' hH W Y B hp hoff
  have c1 : #{h ∈ H | ∃ x ∈ W, ∃ w ∈ W, ∃ y ∈ (univ : Finset V), h = {x, w, y}} ≤
      #W * #W * Fintype.card V := by
    refine (card_transversal_le W W univ fun h hh => by simpa only [mem_filter] using hh).trans ?_
    calc ∑ x ∈ W, ∑ w ∈ W, #{y | {x, w, y} ∈ H} ≤ ∑ x ∈ W, ∑ w ∈ W, Fintype.card V :=
          sum_le_sum fun _ _ => sum_le_sum fun _ _ => card_le_univ _
      _ = _ := by simp [mul_assoc]
  omega

/-- A sum of sizes is controlled by the union and the intersection. -/
lemma sum_card_le_union_inter (W S : Finset V) (N : V → Finset V) (hN : ∀ w ∈ W, N w ⊆ S) :
    ∑ w ∈ W, #(N w) ≤ (#W - 1) * #S + #{y ∈ S | ∀ w ∈ W, y ∈ N w} := by
  have h1 : ∑ w ∈ W, #(N w) = ∑ y ∈ S, #{w ∈ W | y ∈ N w} := by
    have : ∀ w ∈ W, #(N w) = ∑ y ∈ S, if y ∈ N w then 1 else 0 := by
      intro w hw
      rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hN w hw)]
    rw [sum_congr rfl this, sum_comm]
    exact sum_congr rfl fun y _ => (card_filter _ _).symm
  rw [h1, card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  split_ifs with h
  · have := card_le_card (filter_subset (fun w => y ∈ N w) W); omega
  · push Not at h
    obtain ⟨w, hw, hy⟩ := h
    have : #{w ∈ W | y ∈ N w} < #W := card_lt_card (filter_ssubset.2 ⟨w, hw, hy⟩)
    omega

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {H : Finset (Finset V)}
  {M : ℕ}

/-- The triples inside a set `B`. -/
lemma card_inside_le (hT : T.IsTree) (hfree : ExpansionFree T H) (hM : Big α M) (B : Finset V) :
    #{h ∈ H | h ⊆ B} ≤ Fintype.card α * Fintype.card α * Fintype.card V + #B * #B * M := by
  have h1 := card_heavyTriples_le hT hfree hM
  have h2 : {h ∈ H | h ⊆ B} ⊆ {h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → Hv H M x y} ∪
      {h ∈ H | ∃ x ∈ B, ∃ w ∈ B, ∃ y ∈ (univ : Finset V), h = {x, w, y} ∧ ¬ Hv H M x w} := by
    intro h hh
    obtain ⟨hh, hB⟩ := mem_filter.1 hh
    by_cases hv : ∀ x ∈ h, ∀ y ∈ h, x ≠ y → Hv H M x y
    · exact mem_union_left _ (mem_filter.2 ⟨hh, hv⟩)
    · push Not at hv
      obtain ⟨x, hx, y, hy, hne, hl⟩ := hv
      obtain ⟨z, rfl⟩ := exists_eq_triple hfree.1 hh hx hy hne
      exact mem_union_right _ (mem_filter.2 ⟨hh, x, hB hx, y, hB hy, z, mem_univ _, rfl, not_le.2 hl⟩)
  refine (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add h1 ?_))
  let Q : Finset (Σ _ : V, Σ _ : V, V) := B.sigma fun x => B.sigma fun w =>
    {y | {x, w, y} ∈ H ∧ ¬ Hv H M x w}
  have hQ : #Q ≤ #B * #B * M := by
    simp only [Q, card_sigma]
    calc ∑ x ∈ B, ∑ w ∈ B, #{y | {x, w, y} ∈ H ∧ ¬ Hv H M x w} ≤ ∑ x ∈ B, ∑ w ∈ B, M := by
          refine sum_le_sum fun x _ => sum_le_sum fun w _ => ?_
          by_cases hv : Hv H M x w
          · simp [hv]
          · refine (card_le_card fun y hy => ?_).trans (not_le.1 hv).le
            simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact hy.1
      _ = _ := by simp [mul_assoc]
  refine le_trans ((card_le_card (t := Q.image fun q => {q.1, q.2.1, q.2.2}) ?_).trans
    card_image_le) hQ
  intro h hh
  obtain ⟨hhH, x, hx, w, hw, y, -, rfl, hl⟩ := mem_filter.1 hh
  exact mem_image.2 ⟨⟨x, w, y⟩, mem_sigma.2 ⟨hx, mem_sigma.2 ⟨hw, mem_filter.2 ⟨mem_univ _, hhH, hl⟩⟩⟩, rfl⟩

end EdgeCriticalTreeTriples
