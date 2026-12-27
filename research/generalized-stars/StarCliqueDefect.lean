import StarCliquePacking

/-!
# Stability for a fixed number of edges

Retain every (i+t)-clique. Distinct such cliques have disjoint i-shadows.
Charge each remaining r-clique to an i-set with a nonempty, deficient
r-clique link. Its local loss is at least t, and it receives fewer than
choose(i+t,r) charges. The normalized deficit is unchanged on removing
the retained blocks, so the same count controls discarded (i+1)-edges.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A] {H E : Finset (Finset A)} {i r t : ℕ}

private theorem choose_step {a b c : ℕ} (pos : 0 < c) (fit : c ≤ b) (lt : a < b) :
    a.choose c < b.choose c := by
  have step := Nat.choose_succ_succ (b-1) (c-1)
  rw [show (b-1).succ = b by omega, show (c-1).succ = c by omega] at step
  rw [step]
  exact (Nat.choose_le_choose _ (by omega : a ≤ b-1)).trans_lt
    (Nat.lt_add_of_pos_left (Nat.choose_pos (by omega)))

/-- If the d available vertices do not exhaust the budget t, the local
loss is at least t whenever even one h-subset exists. -/
private theorem ratio_loss {d h : ℕ} (gap : 2 ≤ h) (fits : h ≤ d) (small : d < t) :
    (1 + d.choose h) * t ≤ d * t.choose h := by
  have step := choose_step (by omega : 0 < h-1) (by omega : h-1 ≤ t-1)
    (by omega : d-1 < t-1)
  have id (a : ℕ) : a.choose h * h = a * (a-1).choose (h-1) := by
    simpa using Nat.choose_mul (n := a) (show 1 ≤ h by omega)
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < h)
  rw [Nat.mul_right_comm, Nat.add_mul, Nat.one_mul, id, Nat.mul_assoc d (t.choose h), id,
    Nat.mul_left_comm d t, Nat.mul_comm t]
  apply Nat.mul_le_mul_right
  calc
    _ ≤ d + d * (d-1).choose (h-1) := Nat.add_le_add_right fits _
    _ = d * ((d-1).choose (h-1) + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ _ := Nat.mul_le_mul_left d step

private def deficient (E : Finset (Finset A)) (i r t : ℕ) :=
  (powersetCard i univ).filter fun P => 0 < linkDegree E P ∧ ¬ GoodLink E r i t P

private theorem count_deficient (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) :
    let E := cliques H i r
    (deficient E i r t).card * (i+t).choose (i+1) ≤
      r.choose i * (H.card * (i+t).choose r - E.card * (i+t).choose (i+1)) := by
  let E := cliques H i r
  have count : ((deficient E i r t).card + E.card * r.choose i) * t ≤
      H.card * (i+1).choose i * t.choose (r-i) := by
    rw [deficient, card_filter, ← sum_linkDegree (cliques_uniform H i r) i, ← sum_linkDegree u i,
      ← sum_add_distrib, sum_mul, sum_mul]
    refine sum_le_sum fun P mem => ?_
    have hp := (mem_powersetCard.mp mem).2
    let d := linkDegree H P
    have low := degree P hp
    have bound : linkDegree E P ≤ d.choose (r-i) := by
      have sub : E.filter (P ⊆ ·) ⊆ (powersetCard r (linkBlock E P)).filter (P ⊆ ·) := by
        intro F hf
        obtain ⟨ef, pf⟩ := mem_filter.mp hf
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_linkBlock_of_edge ef pf,
          cliques_uniform H i r F ef⟩, pf⟩
      refine (card_le_card sub).trans ?_
      rw [card_filter_powersetCard_subset P _ r (subset_linkBlock E P) (by omega),
        ← card_sdiff_of_subset (subset_linkBlock E P), linkBlock, union_sdiff_left, hp]
      exact Nat.choose_le_choose _ (clique_support H r hp)
    by_cases zero : linkDegree E P = 0
    · simp only [show cliques H i r = E from rfl, zero, lt_self_iff_false,
        false_and, ite_false, Nat.zero_add, Nat.zero_mul, Nat.zero_le]
    rcases low.eq_or_lt with eq | lt
    · rw [eq, Nat.mul_comm t]
      apply Nat.mul_le_mul_right
      have upper := (cliques_short degree r).degree_le (cliques_uniform H i r) hp
      split
      · rename_i bad
        have strict := bad.2
        unfold GoodLink at strict
        rw [Nat.add_comm]
        exact Nat.succ_le_of_lt (lt_of_le_of_ne upper strict)
      · exact (Nat.zero_add _).le.trans upper
    have fits : r-i ≤ d := by
      by_contra! bad
      rw [Nat.choose_eq_zero_of_lt bad] at bound
      exact zero (Nat.eq_zero_of_le_zero bound)
    refine le_trans ?_ (ratio_loss (by omega : 2 ≤ r-i) fits lt)
    apply Nat.mul_le_mul_right
    exact Nat.add_le_add (by split <;> omega) bound
  dsimp only
  rw [Nat.mul_sub]
  apply Nat.le_sub_of_add_le
  rw [← Nat.mul_assoc, Nat.mul_comm _ (E.card), ← Nat.add_mul]
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.le_succ i))
  rw [Nat.mul_assoc, Nat.choose_mul (Nat.le_succ i), Nat.add_sub_cancel_left,
    show i.succ-i=1 by omega, Nat.choose_one_right, Nat.mul_comm _ t, ← Nat.mul_assoc]
  refine (Nat.mul_le_mul_right _ count).trans_eq ?_
  have id := Nat.choose_mul (n := i+t) (by omega : i ≤ r)
  rw [Nat.add_sub_cancel_left] at id
  rw [Nat.mul_assoc _ (t.choose (r-i)), Nat.mul_comm (t.choose (r-i)), ← id, show i.succ = i+1 from rfl]
  ac_rfl

/-- The retained blocks are canonical. All (i+t)-cliques of H together
form a packing, since every contained i-set determines its block. -/
theorem clique_blocks_disjoint
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t) :
    (↑(cliques H i (i+t)) : Set (Finset A)).PairwiseDisjoint (powersetCard i) := by
  have determined (X : Finset A) (hx : X ∈ cliques H i (i+t)) (P : Finset A)
      (hp : P ∈ powersetCard i X) : X = linkBlock (cliques H i (i+t)) P := by
    obtain ⟨px, size⟩ := mem_powersetCard.mp hp
    have sub := subset_linkBlock_of_edge hx px
    exact eq_of_subset_of_card_le sub
      (((cliques_short degree (i+t)).block_card_le size).trans_eq
        (cliques_uniform H i (i+t) X hx).symm)
  intro X hx Y hy ne
  apply disjoint_left.mpr
  exact fun P px py => ne ((determined X hx P px).trans (determined Y hy P py).symm)

private theorem cover_cliques (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    let E := cliques H i r
    E \ (cliques H i (i+t)).biUnion (powersetCard r) ⊆
      (deficient E i r t).biUnion (fun Q => powersetCard r (linkBlock E Q) ∩ E) := by
  let E := cliques H i r
  have cap := cliques_short degree r
  have u := cliques_uniform H i r
  dsimp only
  intro F hf
  obtain ⟨fe, out⟩ := mem_sdiff.mp hf
  have size := u F fe
  obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
  have inside := subset_linkBlock_of_edge fe pf
  rcases cap.walk u gap (by omega) P hp with all | ⟨Q, _, hq, bad, eq⟩
  · let X := linkBlock E P
    have wide : X.card = i+t := ((goodLink_iff cap u hp (by omega) (by omega)).mp
      (all P (subset_linkBlock E P) hp).1).1
    have complete : X ∈ cliques H i (i+t) := by
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, wide⟩, ?_⟩
      intro S hs
      obtain ⟨sx, ss⟩ := mem_powersetCard.mp hs
      obtain ⟨G, sg, gx, gs⟩ := exists_subsuperset_card_eq sx (by omega : S.card ≤ r)
        (by omega : r ≤ X.card)
      obtain ⟨Q, qg, hq⟩ := exists_subset_card_eq (show i ≤ G.card by omega)
      obtain ⟨good, same⟩ := all Q (qg.trans gx) hq
      have ge := ((goodLink_iff cap u hq (by omega) (by omega)).mp good).2
        G gs qg (by rw [same]; exact gx)
      exact (mem_filter.mp ge).2 (mem_powersetCard.mpr ⟨sg, ss⟩)
    exact (out (mem_biUnion.mpr ⟨X, complete, mem_powersetCard.mpr ⟨inside, size⟩⟩)).elim
  have fq : F ⊆ linkBlock E Q := by rw [eq]; exact inside
  have pos : 0 < linkDegree E Q := by
    by_contra! zero
    have empty : E.filter (Q ⊆ ·) = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero zero)
    have tiny : linkBlock E Q = Q := by simp [linkBlock, empty]
    rw [tiny] at fq
    have := card_le_card fq
    omega
  exact mem_biUnion.mpr ⟨Q, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hq⟩, pos, bad⟩,
    mem_inter.mpr ⟨mem_powersetCard.mpr ⟨fq, size⟩, fe⟩⟩

/-- Each deficient link accounts for strictly fewer than choose(i+t,r)
cliques. Its block is too small or at least one r-subset is missing. -/
private theorem discarded_cliques (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    let E := cliques H i r
    let D := H.card * (i+t).choose r - E.card * (i+t).choose (i+1)
    (E \ (cliques H i (i+t)).biUnion (powersetCard r)).card * (i+t).choose (i+1) ≤
      ((i+t).choose r - 1) * (r.choose i * D) := by
  let E := cliques H i r
  let cell (Q : Finset A) := powersetCard r (linkBlock E Q) ∩ E
  have cap := cliques_short degree r
  have bound (Q : Finset A) (hq : Q ∈ deficient E i r t) :
      (cell Q).card ≤ (i+t).choose r - 1 := by
    obtain ⟨mem, _, bad⟩ := mem_filter.mp hq
    have size := (mem_powersetCard.mp mem).2
    apply Nat.le_sub_one_of_lt
    rcases (cap.block_card_le size).eq_or_lt with eq | lt
    · rw [← eq, ← card_powersetCard]
      refine card_lt_card ⟨inter_subset_left, fun sub => bad ?_⟩
      refine (goodLink_iff cap (cliques_uniform H i r) size (by omega) (by omega)).mpr
        ⟨eq, fun F hf _ inside => ?_⟩
      exact (mem_inter.mp (sub (mem_powersetCard.mpr ⟨inside, hf⟩))).2
    refine (card_le_card inter_subset_left).trans_lt ?_
    rw [card_powersetCard]
    exact choose_step (by omega) fit lt
  have total := (card_le_card (cover_cliques degree gap fit)).trans
    (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ bound))
  rw [smul_eq_mul, Nat.mul_comm] at total
  refine (Nat.mul_le_mul_right _ total).trans ?_
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (count_deficient u degree gap)

/-- Edge-normalized stability. Delete the edges outside the (i+1)-shadow
of all (i+t)-cliques. At most choose(r,i) times the edge deficit are
deleted, independently of the number of vertices. The preceding identity
and inequality give a stronger normalized estimate. -/
theorem clique_edge_stability (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    let E := cliques H i r
    let B := cliques H i (i+t)
    let D := H.card * (i+t).choose r - E.card * (i+t).choose (i+1)
    let m := (H \ B.biUnion (powersetCard (i+1))).card
    let e := (E \ B.biUnion (powersetCard r)).card
    Uniform B (i+t) ∧ (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      B.biUnion (powersetCard r) ⊆ E ∧ B.biUnion (powersetCard (i+1)) ⊆ H ∧
      m * (i+t).choose r = D + e * (i+t).choose (i+1) ∧
      m * (i+t).choose r ≤ D + ((i+t).choose r - 1) * (r.choose i * D) ∧
      m ≤ r.choose i * D := by
  let E := cliques H i r
  let B := cliques H i (i+t)
  let D := H.card * (i+t).choose r - E.card * (i+t).choose (i+1)
  let m := (H \ B.biUnion (powersetCard (i+1))).card
  let e := (E \ B.biUnion (powersetCard r)).card
  have size := cliques_uniform H i (i+t)
  have pack := clique_blocks_disjoint degree
  have sub : B.biUnion (powersetCard (i+1)) ⊆ H := by
    intro F hf
    obtain ⟨X, hx, fx⟩ := mem_biUnion.mp hf
    exact (mem_filter.mp hx).2 fx
  have inside := (clique_shadow_iff size (by omega : i < r) fit).mpr sub
  have balance : m * (i+t).choose r = D + e * (i+t).choose (i+1) := by
    have global := clique_edge_bound u degree gap fit
    have lower := Nat.mul_le_mul_right ((i+t).choose (i+1)) (card_le_card inside)
    rw [packing_shadow_size size pack (by omega : i ≤ r)] at lower
    unfold m D e E B
    rw [card_sdiff_of_subset sub, card_sdiff_of_subset inside,
      packing_shadow_size size pack (by omega : i ≤ i+1), packing_shadow_size size pack (by omega : i ≤ r),
      Nat.sub_mul, Nat.sub_mul, Nat.mul_right_comm (cliques H i (i+t)).card]
    omega
  have bound : m * (i+t).choose r ≤ D + ((i+t).choose r - 1) * (r.choose i * D) :=
    balance.le.trans (Nat.add_le_add_left (discarded_cliques u degree gap fit) D)
  refine ⟨size, pack, inside, sub, balance, bound, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos fit)
  have large : D ≤ r.choose i * D := Nat.le_mul_of_pos_left D
    (Nat.choose_pos (by omega : i ≤ r))
  refine bound.trans ((Nat.add_le_add_right large _).trans ?_)
  rw [Nat.mul_comm (r.choose i * D), Nat.add_comm, ← Nat.succ_mul,
    show ((i+t).choose r - 1).succ = (i+t).choose r by have := Nat.choose_pos fit; omega]

end Stars
