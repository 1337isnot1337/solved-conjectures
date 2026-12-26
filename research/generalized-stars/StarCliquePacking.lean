import StarCliques

/-!
# The clique bound for a given number of edges

Application to Problem 2(b) of Kirsch and Radcliffe (arXiv:2207.02336v2).
Count each i-set according to its degree in the original (i+1)-graph.
When r ≥ i+2, a nonzero degree below the cap gives a strict loss.
Thus every i-set in an r-clique has a full link at equality. The exchange
argument now gives a packing, allowing i-sets outside the blocks.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {H E B : Finset (Finset A)} {i r t : ℕ}

/-- For h ≥ 2 the ratio choose(d,h)/d is strictly smaller than its value
at t whenever 0 < d < t and h ≤ t. -/
private theorem strict_ratio {d h : ℕ} (gap : 2 ≤ h) (fit : h ≤ t) (pos : 0 < d)
    (small : d < t) : d.choose h * t < d * t.choose h := by
  have step : (d-1).choose (h-1) < (t-1).choose (h-1) := by
    have bound := Nat.choose_succ_succ (t-2) (h-2)
    rw [show (t-2).succ = t-1 by omega, show (h-2).succ = h-1 by omega] at bound
    rw [bound]
    exact (Nat.choose_le_choose _ (by omega : d-1 ≤ t-2)).trans_lt
      (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))
  have id (a : ℕ) : a.choose h * h = a * (a-1).choose (h-1) := by
    simpa using Nat.choose_mul (n := a) (show 1 ≤ h by omega)
  apply Nat.lt_of_mul_lt_mul_right (a := h)
  rw [Nat.mul_right_comm (d.choose h), id, Nat.mul_assoc d (t.choose h), id]
  rw [Nat.mul_assoc d]
  apply (Nat.mul_lt_mul_left pos).mpr
  rw [Nat.mul_comm t]
  exact Nat.mul_lt_mul_of_pos_right step (by omega)

private theorem local_ratio (H : Finset (Finset A)) {P : Finset A} (hp : P.card = i)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) (low : linkDegree H P ≤ t) :
    let E := cliques H i r
    linkDegree E P * t ≤ linkDegree H P * t.choose (r-i) ∧
      (linkDegree E P * t = linkDegree H P * t.choose (r-i) →
        linkDegree E P = 0 ∨ GoodLink E r i t P) := by
  let F := cliques H i r
  have bound : linkDegree F P ≤ (linkDegree H P).choose (r-i) := by
    have sub : F.filter (P ⊆ ·) ⊆ (powersetCard r (linkBlock F P)).filter (P ⊆ ·) := by
      intro X hx
      obtain ⟨xf, px⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_linkBlock_of_edge xf px,
        cliques_uniform H i r X xf⟩, px⟩
    refine (card_le_card sub).trans ?_
    rw [card_filter_powersetCard_subset P _ r (subset_linkBlock F P) (by omega),
      ← card_sdiff_of_subset (subset_linkBlock F P), linkBlock, union_sdiff_left, hp]
    exact Nat.choose_le_choose _ (clique_support H r hp)
  rcases low.eq_or_lt with eq | lt
  · rw [eq] at bound
    dsimp only
    rw [eq, Nat.mul_comm t]
    exact ⟨Nat.mul_le_mul_right _ bound, fun e => .inr (Nat.mul_right_cancel (by omega) e)⟩
  by_cases zero : linkDegree H P = 0
  · rw [zero, Nat.choose_eq_zero_of_lt (by omega)] at bound
    have z := Nat.eq_zero_of_le_zero bound
    exact ⟨by change linkDegree F P * t ≤ _; rw [z, Nat.zero_mul]; exact Nat.zero_le _,
      fun _ => .inl z⟩
  have loss := (Nat.mul_le_mul_right t bound).trans_lt
    (strict_ratio (by omega) (by omega) (by omega) lt)
  exact ⟨loss.le, fun e => (loss.ne e).elim⟩

private theorem edge_compare (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    let E := cliques H i r
    E.card * (i+t).choose (i+1) ≤ H.card * (i+t).choose r ∧
      (E.card * (i+t).choose (i+1) = H.card * (i+t).choose r →
        ∀ P : Finset A, P.card = i → linkDegree E P = 0 ∨ GoodLink E r i t P) := by
  let E := cliques H i r
  have upper (P : Finset A) (hp : P ∈ powersetCard i univ) :
      linkDegree E P * t ≤ linkDegree H P * t.choose (r-i) := by
    have h := (mem_powersetCard.mp hp).2
    exact (local_ratio H h gap fit (degree P h)).1
  have sumE : ∑ P ∈ powersetCard i univ, linkDegree E P * t = E.card * r.choose i * t := by
    rw [← sum_mul, sum_linkDegree (cliques_uniform H i r)]
  have sumH : ∑ P ∈ powersetCard i univ, linkDegree H P * t.choose (r-i) =
      H.card * (i+1).choose i * t.choose (r-i) := by rw [← sum_mul, sum_linkDegree u]
  let m := r.choose i * (i+1).choose i
  have mp : 0 < m := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))
  have lhs : E.card * (i+t).choose (i+1) * m = E.card * r.choose i * t * (i+t).choose i := by
    calc
      _ = E.card * r.choose i * ((i+t).choose (i+1) * (i+1).choose i) := by unfold m; ac_rfl
      _ = _ := by
        rw [Nat.choose_mul (Nat.le_succ i), Nat.add_sub_cancel_left, show i.succ-i = 1 by omega,
          Nat.choose_one_right]
        ac_rfl
  have rhs : H.card * (i+t).choose r * m =
      H.card * (i+1).choose i * t.choose (r-i) * (i+t).choose i := by
    calc
      _ = H.card * (i+1).choose i * ((i+t).choose r * r.choose i) := by unfold m; ac_rfl
      _ = _ := by rw [Nat.choose_mul (by omega : i ≤ r), Nat.add_sub_cancel_left]; ac_rfl
  constructor
  · apply Nat.le_of_mul_le_mul_right _ mp
    rw [lhs, rhs, ← sumE, ← sumH]
    exact Nat.mul_le_mul_right _ (sum_le_sum upper)
  intro equality P hp
  have total := Nat.mul_right_cancel (Nat.choose_pos (by omega : i ≤ i+t))
    (lhs.symm.trans ((congrArg (· * m) equality).trans rhs))
  rw [← sumE, ← sumH, sum_eq_sum_iff_of_le upper] at total
  exact (local_ratio H hp gap fit (degree P hp)).2
    (total P (mem_powersetCard.mpr ⟨subset_univ _, hp⟩))

/-- The clique count in terms of the number of edges and the i-degree cap. -/
theorem clique_edge_bound (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    (cliques H i r).card * (i+t).choose (i+1) ≤ H.card * (i+t).choose r :=
  (edge_compare u degree gap fit).1

/-- If every nonempty link attains the maximum, exchange cannot reach a
deficient link in its block. A zero degree would make that block too small. -/
theorem ShortLinks.packing (cap : ShortLinks E i t) (u : Uniform E r)
    (gap : i+2 ≤ r) (fit : r-i ≤ t)
    (full : ∀ P : Finset A, P.card = i → linkDegree E P = 0 ∨ GoodLink E r i t P) :
    ∃ B : Finset (Finset A), Uniform B (i+t) ∧
      (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      E = B.biUnion (powersetCard r) := by
  let B := ((powersetCard i univ).filter (GoodLink E r i t)).image (linkBlock E)
  have block (X : Finset A) (hx : X ∈ B) : X.card = i+t ∧
      ∀ P ⊆ X, P.card = i → GoodLink E r i t P ∧ linkBlock E P = X := by
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hx
    obtain ⟨sq, good⟩ := mem_filter.mp hq
    have size := (mem_powersetCard.mp sq).2
    have wide := ((goodLink_iff cap u size (by omega) fit).mp good).1
    refine ⟨wide, ?_⟩
    rcases cap.walk u gap fit Q size with all | ⟨R, _, hr, bad, eq⟩
    · exact all
    have empty : E.filter (R ⊆ ·) = ∅ := card_eq_zero.mp ((full R hr).resolve_right bad)
    have tiny : linkBlock E R = R := by simp [linkBlock, empty]
    rw [← eq, tiny, hr] at wide
    omega
  refine ⟨B, fun X hx => (block X hx).1, ?_, Subset.antisymm ?_ ?_⟩
  · intro X hx Y hy ne
    apply disjoint_left.mpr
    intro P px py
    obtain ⟨sub, hp⟩ := mem_powersetCard.mp px
    exact ne (((block X hx).2 P sub hp).2.symm.trans
      ((block Y hy).2 P (mem_powersetCard.mp py).1 hp).2)
  · intro F hf
    have size := u F hf
    obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
    have pos : 0 < linkDegree E P := card_pos.mpr ⟨F, mem_filter.mpr ⟨hf, pf⟩⟩
    have good := (full P hp).resolve_left pos.ne'
    exact mem_biUnion.mpr ⟨linkBlock E P, mem_image.mpr ⟨P, mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨subset_univ _, hp⟩, good⟩, rfl⟩,
      mem_powersetCard.mpr ⟨subset_linkBlock_of_edge hf pf, size⟩⟩
  intro F hf
  obtain ⟨X, hx, hf⟩ := mem_biUnion.mp hf
  obtain ⟨fx, hf⟩ := mem_powersetCard.mp hf
  obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
  obtain ⟨good, eq⟩ := (block X hx).2 P (pf.trans fx) hp
  exact ((goodLink_iff cap u hp (by omega) fit).mp good).2 F hf pf (by rwa [eq])

omit [Fintype A] in
private theorem shadow_degree (size : Uniform B (i+t))
    (pack : (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i))
    (P : Finset A) (hp : P.card = i) :
    linkDegree (B.biUnion (powersetCard (i+1))) P ≤ t := by
  let L := (B.biUnion (powersetCard (i+1))).filter (P ⊆ ·)
  change L.card ≤ t
  rcases L.eq_empty_or_nonempty with empty | ⟨F, hf⟩
  · simp [empty]
  obtain ⟨sf, pf⟩ := mem_filter.mp hf
  obtain ⟨X, hx, fx⟩ := mem_biUnion.mp sf
  have px := pf.trans (mem_powersetCard.mp fx).1
  have sub : L ⊆ (powersetCard (i+1) X).filter (P ⊆ ·) := by
    intro G hg
    obtain ⟨sg, pg⟩ := mem_filter.mp hg
    obtain ⟨Y, hy, gy⟩ := mem_biUnion.mp sg
    have xy : X = Y := by
      by_contra ne
      exact disjoint_left.mp (pack hx hy ne) (mem_powersetCard.mpr ⟨px, hp⟩)
        (mem_powersetCard.mpr ⟨pg.trans (mem_powersetCard.mp gy).1, hp⟩)
    exact mem_filter.mpr ⟨by rwa [xy], pg⟩
  refine (card_le_card sub).trans ?_
  rw [card_filter_powersetCard_subset P X (i+1) px (by omega), size X hx, hp]
  simp

/-- Equality for a prescribed number of edges holds exactly for the
(i+1)-shadows of packings of (i+t)-sets with no repeated i-set. -/
theorem clique_packing_iff (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    (Uniform H (i+1) ∧ (∀ P : Finset A, P.card = i → linkDegree H P ≤ t) ∧
      (cliques H i r).card * (i+t).choose (i+1) = H.card * (i+t).choose r) ↔
    ∃ B : Finset (Finset A), Uniform B (i+t) ∧
      (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      H = B.biUnion (powersetCard (i+1)) := by
  constructor
  · rintro ⟨u, degree, count⟩
    have full := (edge_compare u degree gap fit).2 count
    obtain ⟨D, size, pack, eq⟩ := (cliques_short degree r).packing
      (cliques_uniform H i r) gap (by omega) full
    have sub := (clique_shadow_iff size (by omega : i < r) fit).mp eq.ge
    refine ⟨D, size, pack, (eq_of_subset_of_card_le sub ?_).symm⟩
    apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos fit)
    rw [← count, eq, packing_shadow_size size pack (by omega : i ≤ r),
      packing_shadow_size size pack (Nat.le_succ i), Nat.mul_right_comm D.card]
  rintro ⟨D, size, pack, rfl⟩
  have u : Uniform (D.biUnion (powersetCard (i+1))) (i+1) := by
    intro F hf
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hf
    exact (mem_powersetCard.mp h).2
  have degree := shadow_degree size pack
  refine ⟨u, degree, le_antisymm (clique_edge_bound u degree gap fit) ?_⟩
  have sub := (clique_shadow_iff size (by omega : i < r) fit).mpr
    (Subset.refl (D.biUnion (powersetCard (i+1))))
  refine le_trans ?_ (Nat.mul_le_mul_right _ (card_le_card sub))
  rw [packing_shadow_size size pack (Nat.le_succ i),
    packing_shadow_size size pack (by omega : i ≤ r), Nat.mul_right_comm D.card]

end Stars
