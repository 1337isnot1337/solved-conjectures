import StarMaxima

/-!
# Equality in the local link bound

For an i-set P, every edge through P lies in its block of at most i+t
vertices. At equality every possible r-edge through P in this block occurs.
When r ≥ i+2, a single exchange inside the block preserves the block even
if the new i-set falls short of the degree bound.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)}
    {P Q : Finset A} {i r t : ℕ}

def linkDegree (E : Finset (Finset A)) (P : Finset A) : ℕ :=
  (E.filter fun F => P ⊆ F).card

def linkBlock (E : Finset (Finset A)) (P : Finset A) : Finset A :=
  P ∪ (E.filter fun F => P ⊆ F).biUnion id

def GoodLink (E : Finset (Finset A)) (r i t : ℕ) (P : Finset A) : Prop :=
  linkDegree E P = t.choose (r-i)

instance (E : Finset (Finset A)) (r i t : ℕ) (P : Finset A) :
    Decidable (GoodLink E r i t P) :=
  inferInstanceAs (Decidable (linkDegree E P = t.choose (r-i)))

theorem subset_linkBlock (E : Finset (Finset A)) (P : Finset A) :
    P ⊆ linkBlock E P := subset_union_left

theorem subset_linkBlock_of_edge {F : Finset A} (hf : F ∈ E) (hp : P ⊆ F) :
    F ⊆ linkBlock E P :=
  (subset_biUnion_of_mem id (mem_filter.mpr ⟨hf, hp⟩)).trans subset_union_right

theorem ShortLinks.block_card_le (cap : ShortLinks E i t) (hp : P.card = i) :
    (linkBlock E P).card ≤ i+t := by
  have count := card_sdiff_add_card_eq_card (subset_linkBlock E P)
  have bound : (linkBlock E P \ P).card ≤ t := by
    rw [linkBlock, union_sdiff_left]
    exact cap P hp
  omega

private theorem link_subset (u : Uniform E r) (P : Finset A) :
    (E.filter fun F => P ⊆ F) ⊆ ((linkBlock E P).powersetCard r).filter (P ⊆ ·) := by
  intro F hf
  obtain ⟨fe, sub⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_linkBlock_of_edge fe sub, u F fe⟩, sub⟩

theorem ShortLinks.degree_le (cap : ShortLinks E i t) (u : Uniform E r) (hp : P.card = i) :
    linkDegree E P ≤ t.choose (r-i) := by
  by_cases h : P.card ≤ r
  · refine (card_le_card (link_subset u P)).trans ?_
    rw [card_filter_powersetCard_subset P _ r (subset_linkBlock E P) h, hp]
    exact Nat.choose_le_choose _ (by have := cap.block_card_le hp; omega)
  have empty : (E.filter fun F => P ⊆ F) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro F hf
    obtain ⟨fe, sub⟩ := mem_filter.mp hf
    exact h ((card_le_card sub).trans_eq (u F fe))
  simp [linkDegree, empty]

private theorem choose_strict_at {a b c : ℕ} (pos : 0 < c) (fit : c ≤ b) (lt : a < b) :
    a.choose c < b.choose c := by
  cases b with
  | zero => omega
  | succ b =>
    cases c with
    | zero => omega
    | succ c =>
      rw [Nat.choose_succ_succ]
      exact (Nat.choose_le_choose _ (Nat.le_of_lt_succ lt)).trans_lt
        (Nat.lt_add_of_pos_left (Nat.choose_pos (Nat.le_of_succ_le_succ fit)))

/-- A full link uses all t available vertices and all extensions through P. -/
theorem goodLink_iff (cap : ShortLinks E i t) (u : Uniform E r) (hp : P.card = i)
    (hi : i < r) (fit : r-i ≤ t) :
    GoodLink E r i t P ↔ (linkBlock E P).card = i+t ∧
      ∀ F : Finset A, F.card = r → P ⊆ F → F ⊆ linkBlock E P → F ∈ E := by
  let L := ((linkBlock E P).powersetCard r).filter (P ⊆ ·)
  have size : L.card = ((linkBlock E P).card-i).choose (r-i) := by
    rw [show L = _ from rfl, card_filter_powersetCard_subset P _ r
      (subset_linkBlock E P) (hp.trans_le hi.le), hp]
  have sub : E.filter (P ⊆ ·) ⊆ L := link_subset u P
  constructor
  · intro good
    have bound : t.choose (r-i) ≤ L.card :=
      (show linkDegree E P = t.choose (r-i) from good).ge.trans (card_le_card sub)
    have full : (linkBlock E P).card = i+t := by
      have small := cap.block_card_le hp
      by_contra ne
      rw [size] at bound
      exact (choose_strict_at (by omega) fit (by omega)).not_ge bound
    rw [full, Nat.add_sub_cancel_left] at size
    have eq : E.filter (P ⊆ ·) = L :=
      eq_of_subset_of_card_le sub (size.le.trans good.ge)
    refine ⟨full, fun F cardF through inside => ?_⟩
    have mem : F ∈ L := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inside, cardF⟩, through⟩
    exact (mem_filter.mp (eq.symm ▸ mem : F ∈ E.filter (P ⊆ ·))).1
  rintro ⟨full, complete⟩
  have eq : E.filter (P ⊆ ·) = L := by
    refine Subset.antisymm sub ?_
    intro F hf
    obtain ⟨h, through⟩ := mem_filter.mp hf
    obtain ⟨inside, cardF⟩ := mem_powersetCard.mp h
    exact mem_filter.mpr ⟨complete F cardF through inside, through⟩
  rw [GoodLink, linkDegree, eq, size, full, Nat.add_sub_cancel_left]

/-- Every x in P's block fits with P and Q into an r-set in that block.
Fullness at P supplies the edge. The bound at Q then forces equality. -/
theorem ShortLinks.block_eq (cap : ShortLinks E i t) (u : Uniform E r) (hp : P.card = i)
    (gap : i+2 ≤ r) (fit : r-i ≤ t) (good : GoodLink E r i t P)
    (hq : Q.card = i) (sub : Q ⊆ linkBlock E P) (near : (P ∪ Q).card ≤ i+1) :
    linkBlock E Q = linkBlock E P := by
  obtain ⟨full, complete⟩ := (goodLink_iff cap u hp (by omega) fit).mp good
  refine (eq_of_subset_of_card_le ?_ ((cap.block_card_le hq).trans_eq full.symm)).symm
  intro x hx
  have inside := insert_subset hx (union_subset (subset_linkBlock E P) sub)
  have enough : (insert x (P ∪ Q)).card ≤ r :=
    (card_insert_le _ _).trans (by omega)
  obtain ⟨F, contain, within, cardF⟩ := exists_subsuperset_card_eq inside enough (by omega)
  have both := (subset_insert _ _).trans contain
  have member := complete F cardF (subset_union_left.trans both) within
  exact subset_linkBlock_of_edge member (subset_union_right.trans both)
    (contain (mem_insert_self _ _))

theorem sum_linkDegree [Fintype A] (u : Uniform E r) (i : ℕ) :
    (∑ P ∈ powersetCard i (univ : Finset A), linkDegree E P) = E.card * r.choose i := by
  let parts := powersetCard i (univ : Finset A)
  have count (F : Finset A) (hf : F ∈ E) :
      (parts.filter (fun P => P ⊆ F)).card = r.choose i := by
    have eq : parts.filter (fun P => P ⊆ F) = powersetCard i F := by
      ext P
      simp only [mem_filter, parts, mem_powersetCard, subset_univ, true_and, and_comm]
    rw [eq, card_powersetCard, u F hf]
  rw [← sum_const_nat count]
  simp only [linkDegree, parts, card_filter]
  exact sum_comm

end Stars
