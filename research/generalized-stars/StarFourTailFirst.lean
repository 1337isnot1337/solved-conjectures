import StarFourTailBlocks

/-! # A G-triple containing no nonempty F-set

Each of its vertices determines a component, possibly a singleton.
Every vertex outside these components needs its own pair of isolated
vertices of the triple. Counting both parts forces three nontrivial
components, at least two of size three.
-/

namespace Stars.FourTail
open Finset

variable {V : Type*} [DecidableEq V] {F G : Finset V → Prop}

/-- Extend the nontrivial blocks by singleton components. -/
private def Piece (F : Finset V → Prop) (x : V) (P : Finset V) : Prop :=
  x ∈ P ∧ ((Isolated F x ∧ P = {x}) ∨ (¬ Isolated F x ∧ Block F P))

/-- An isolated vertex saves two places in the component count. -/
private theorem piece_count {K : V → Finset V} (hk : ∀ x, Piece F x (K x))
    (C : Finset V) [DecidablePred (Isolated F)] :
    (C.biUnion K).card + 2 * (C.filter (Isolated F)).card ≤ 3 * C.card := by
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C hx ih =>
    rw [biUnion_insert, filter_insert, card_insert_of_notMem hx]
    have cu := card_union_le (K x) (C.biUnion K)
    rcases (hk x).2 with ⟨iso, one⟩ | ⟨act, b⟩
    · rw [ite_eq_left iso, card_insert_of_notMem (notMem_mono (filter_subset _ C) hx)]
      have sz : (K x).card = 1 := by rw [one, card_singleton]
      omega
    · rw [ite_eq_right act]
      have sz := b.hi
      omega

/-- Sharing the same pair would yield two F-triples in an F-four-set. -/
private theorem outside_bound (h : System F G) {X I : Finset V}
    (sep : Disjoint X I)
    (key : ∀ z ∈ X, ∃ T ∈ I.powersetCard 2, F (insert z T)) :
    X.card ≤ I.card.choose 2 := by
  obtain ⟨f, hf⟩ := Classical.skolem.mp (fun z : X => key z z.property)
  let g (z : X) : ↥(I.powersetCard 2) := ⟨f z, (hf z).1⟩
  rw [← card_powersetCard]
  refine card_le_card_of_injective (f := g) ?_
  intro x y eq
  have same : f x = f y := congrArg Subtype.val eq
  obtain ⟨sub, ct⟩ := mem_powersetCard.mp (hf x).1
  have nx : x.val ∉ f x := notMem_mono sub (disjoint_left.mp sep x.property)
  have ny : y.val ∉ f x := notMem_mono sub (disjoint_left.mp sep y.property)
  have fy := (hf y).2
  rw [← same] at fy
  by_contra ne
  have nxy : x.val ∉ insert y.val (f x) :=
    fun m => (mem_insert.mp m).elim (fun e => ne (Subtype.ext e)) nx
  have both : F (insert x.val (insert y.val (f x))) := by
    simpa only [insert_union, union_insert, union_idempotent] using h.fc fy (hf x).2
  exact h.avoid both (by rw [card_insert_of_notMem nxy, card_insert_of_notMem ny, ct])
    (h.inc fy) (by rw [card_insert_of_notMem ny, ct]) (subset_insert _ _)

/-- Extending the uncovered triple by a vertex outside its components
must produce an F-triple with two isolated vertices. -/
private theorem outside_pair (h : System F G) (ns : ∀ x, ¬ F {x})
    {C : Finset V} (cc : C.card = 3) (gc : G C)
    (gap : ¬ ∃ S ⊆ C, S.Nonempty ∧ F S)
    {K : V → Finset V} (hk : ∀ x, Piece F x (K x))
    [DecidablePred (Isolated F)] {z : V} (out : z ∉ C.biUnion K) :
    ∃ T ∈ (C.filter (Isolated F)).powersetCard 2, F (insert z T) := by
  have zc : z ∉ C := fun m => out (mem_biUnion.mpr ⟨z, m, (hk z).1⟩)
  have four : (insert z C).card = 4 := by rw [card_insert_of_notMem zc, cc]
  obtain ⟨S, sub, ne, fs⟩ := h.hitF _ four
  have zs : z ∈ S := by
    by_contra no
    exact gap ⟨S, (subset_insert_iff_of_notMem no).mp sub, ne, fs⟩
  have upper : S.card < 4 := by
    by_contra! ge
    have eq := eq_of_subset_of_card_le sub (four ▸ ge)
    exact h.avoid (eq ▸ fs) four gc cc (subset_insert _ _)
  have sc : S.erase z ⊆ C :=
    (erase_subset_erase z sub).trans (erase_insert_subset z C)
  have sz : (S.erase z).card = 2 := by
    have ce := card_erase_of_mem zs
    have pos := card_pos.mpr ne
    have n1 : S.card ≠ 1 := by
      intro c
      obtain ⟨w, rfl⟩ := card_eq_one.mp c
      exact ns w fs
    have n2 : (S.erase z).card ≠ 1 := by
      intro c
      obtain ⟨w, ew⟩ := card_eq_one.mp c
      have wc := sc (show w ∈ S.erase z by rw [ew]; exact mem_singleton_self _)
      have zw : z ≠ w := fun e => zc (e ▸ wc)
      have pair : F {w,z} := by rw [pair_comm, ← ew, insert_erase zs]; exact fs
      rcases (hk w).2 with ⟨iso, _⟩ | ⟨_, b⟩
      · exact iso z zw.symm pair
      · exact out (mem_biUnion.mpr ⟨w, wc, b.closed (hk w).1 pair⟩)
    omega
  refine ⟨S.erase z, mem_powersetCard.mpr ⟨?_, sz⟩, by rw [insert_erase zs]; exact fs⟩
  intro w mw
  have wc := sc mw
  refine mem_filter.mpr ⟨wc, ?_⟩
  rcases (hk w).2 with ⟨iso, _⟩ | ⟨_, b⟩
  · exact iso
  obtain ⟨y, my, _, pair⟩ := b.edge w (hk w).1
  have yz : y ≠ z := by
    rintro rfl
    exact out (mem_biUnion.mpr ⟨w, wc, my⟩)
  have cs : S.card = 3 := by have ce := card_erase_of_mem zs; omega
  have ys := h.triple_closed fs cs (mem_erase.mp mw).2 pair
  have yc := sc (mem_erase.mpr ⟨yz, ys⟩)
  exact (gap ⟨{w,y}, insert_subset_iff.mpr ⟨wc, singleton_subset_iff.mpr yc⟩,
    insert_nonempty _ _, pair⟩).elim

/-- With the two full triples listed first, any choice of representatives works. -/
private theorem representatives (h : System F G) {P Q R : Finset V}
    (bp : Block F P) (bq : Block F Q) (br : Block F R)
    (pq : Disjoint P Q) (pr : Disjoint P R) (qr : Disjoint Q R)
    (cp : P.card = 3) (cq : Q.card = 3) :
    ∃ x y z, Transversal F G x y z := by
  obtain ⟨x, xp⟩ := card_pos.mp ((by decide : 0 < 2).trans_le bp.lo)
  obtain ⟨y, yq⟩ := card_pos.mp ((by decide : 0 < 2).trans_le bq.lo)
  obtain ⟨z, zr⟩ := card_pos.mp ((by decide : 0 < 2).trans_le br.lo)
  have yp := disjoint_right.mp pq yq
  have zp := disjoint_right.mp pr zr
  have zq := disjoint_right.mp qr zr
  exact ⟨x, y, z, {
    xy := fun e => yp (e ▸ xp)
    xz := fun e => zp (e ▸ xp)
    yz := fun e => zq (e ▸ yq)
    miss := bp.no_triple h xp yp zp
    tx := ⟨P, cp, bp.full, xp, yp, zp⟩
    ty := ⟨Q, cq, bq.full, yq, disjoint_left.mp pq xp, zq⟩
    alt := .inl ⟨⟨bp.no_pair bq h pq xp yq, bp.no_pair br h pr xp zr,
      bq.no_pair br h qr yq zr⟩, bp.no_single bq h pq xp, bq.no_single bp h pq.symm yq,
      br.no_single bp h pr.symm zr⟩ }⟩

/-- Eight points force the three blocks to be distinct and at least two
of their sizes to be three. -/
private theorem three_blocks (h : System F G) {P Q R : Finset V}
    (bp : Block F P) (bq : Block F Q) (br : Block F R)
    (many : 8 ≤ (P ∪ (Q ∪ R)).card) :
    ∃ x y z, Transversal F G x y z := by
  have hp := bp.hi
  have hq := bq.hi
  have hr := br.hi
  have pq := card_union_le P Q
  have pr := card_union_le P R
  have qr := card_union_le Q R
  have dpq : Disjoint P Q := bp.apart bq (by
    intro e
    rw [e, union_left_idem] at many
    omega)
  have dpr : Disjoint P R := bp.apart br (by
    intro e
    rw [← e, union_comm Q P, union_left_idem] at many
    omega)
  have dqr : Disjoint Q R := bq.apart br (by
    intro e
    rw [← e, union_idempotent] at many
    omega)
  have total := card_union_le P (Q ∪ R)
  by_cases cp : P.card = 3
  · by_cases cq : Q.card = 3
    · exact representatives h bp bq br dpq dpr dqr cp cq
    · exact representatives h bp br bq dpr dpq dqr.symm cp (by omega)
  · exact representatives h bq br bp dqr dpq.symm dpr.symm (by omega) (by omega)

/-- For one, two or three isolated points the total is at most seven. -/
private theorem count_cases {q inside outside n : ℕ} (large : 8 ≤ n)
    (q3 : q ≤ 3) (bound : inside + 2 * q ≤ 9)
    (pairs : outside ≤ q.choose 2) (total : outside + inside = n) :
    q = 0 ∧ 8 ≤ inside ∧ n ≤ 9 := by
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;>
    rw [Nat.choose_two_right] at pairs <;> omega

/-- Case 1. A G-triple with no nonempty F-subset forces a partition
into three nontrivial blocks and supplies a transversal across them. -/
theorem case_one [Fintype V] (h : System F G) (large : 8 ≤ Fintype.card V)
    (ns : ∀ x, ¬ F {x}) (gap : ¬ Covered F G) :
    Fintype.card V ≤ 9 ∧ ∃ x y z, Transversal F G x y z := by
  classical
  obtain ⟨C, bad⟩ := not_forall.mp gap
  obtain ⟨cc, rest⟩ := not_imp.mp bad
  obtain ⟨gc, miss⟩ := not_imp.mp rest
  have pieces : ∀ x, ∃ P, Piece F x P := by
    intro x
    by_cases iso : Isolated F x
    · exact ⟨{x}, mem_singleton_self _, .inl ⟨iso, rfl⟩⟩
    obtain ⟨y, fail⟩ := not_forall.mp iso
    obtain ⟨ne, edge⟩ := not_imp.mp fail
    obtain ⟨P, bp, xp, _⟩ := h.block ne (not_not.mp edge)
    exact ⟨P, xp, .inr ⟨iso, bp⟩⟩
  obtain ⟨K, hk⟩ := Classical.skolem.mp pieces
  let I := C.filter (Isolated F)
  let X := univ \ C.biUnion K
  have sep : Disjoint X I := by
    refine disjoint_left.mpr ?_
    intro x mx ix
    exact (mem_sdiff.mp mx).2 (mem_biUnion.mpr ⟨x, (mem_filter.mp ix).1, (hk x).1⟩)
  have pairs := outside_bound h sep (fun _ mx =>
    outside_pair h ns cc gc miss hk (mem_sdiff.mp mx).2)
  have total : X.card + (C.biUnion K).card = Fintype.card V :=
    (card_sdiff_add_card_eq_card (subset_univ _)).trans card_univ
  have sizes := piece_count hk C
  rw [cc] at sizes
  obtain ⟨zero, many, bound⟩ := count_cases large ((card_filter_le _ _).trans cc.le)
    sizes pairs total
  have blocks : ∀ x ∈ C, Block F (K x) := by
    intro x mx
    have act := filter_eq_empty_iff.mp (card_eq_zero.mp zero) mx
    exact ((hk x).2.resolve_left (fun p => act p.1)).2
  refine ⟨bound, ?_⟩
  obtain ⟨a, b, c, _, _, _, rfl⟩ := card_eq_three.mp cc
  rw [biUnion_insert, biUnion_insert, singleton_biUnion] at many
  exact three_blocks h (blocks a (by simp)) (blocks b (by simp)) (blocks c (by simp)) many

end Stars.FourTail
