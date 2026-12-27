import StarEqualCentreDegree

/-! # Fitting the two centres together at degree eleven

At each middle point the base contribution from the two sides is six.
A repeated pair costs three more incidences and the exceptional pair
costs two. The remaining five places force two partitions into pairs.
-/

namespace Stars.Eleven
open Finset

variable {A : Type*} [DecidableEq A]

/-- A centre triple with its marked pair, and two different pairs in the middle. -/
structure Side (C W M P Q : Finset A) : Prop where
  three : C.card = 3
  apart : Disjoint C W
  mc : M ⊆ C
  two : M.card = 2
  pw : P ⊆ W
  pp : P.card = 2
  qw : Q ⊆ W
  qq : Q.card = 2
  ne : P ≠ Q

/-- The two sides have disjoint centres. Both kinds of pairs partition W. -/
structure Paired (V L R W M N P Q P' Q' : Finset A) : Prop where
  cover : L ∪ R ∪ W = V
  apart : Disjoint L R
  four : W.card = 4
  left : Side L W M P Q
  right : Side R W N P' Q'
  repeated : P ∪ P' = W
  exceptional : Q ∪ Q' = W

variable {E H : Finset (Finset A)} {V L R W M N P Q P' Q' : Finset A}

theorem Side.data (l : Side L W M P Q) :
    ∀ T ∈ sideFamily L W M P Q, T ⊆ L ∪ W ∧ T.card = 4 ∧ 2 ≤ (T ∩ L).card :=
  sideFamily_data l.three l.apart l.mc l.two l.pw l.pp l.qw l.qq

theorem Side.eight (l : Side L W M P Q) (four : W.card = 4) :
    (sideFamily L W M P Q).card = 8 :=
  sideFamily_card l.three four l.apart l.mc l.two l.pw l.pp l.qw l.qq l.ne

theorem Paired.data (p : Paired V L R W M N P Q P' Q') :
    let F := sideFamily L W M P Q ∪ sideFamily R W N P' Q'
    Uniform F 4 ∧ (∀ T ∈ F, T ⊆ V) ∧ F.card = 16 := by
  have subL : L ∪ W ⊆ V := p.cover ▸ union_subset_union subset_union_left Subset.rfl
  have subR : R ∪ W ⊆ V := p.cover ▸ union_subset_union subset_union_right Subset.rfl
  refine ⟨?_, ?_, ?_⟩
  · intro T ht
    rcases mem_union.mp ht with h | h
    · exact (p.left.data T h).2.1
    exact (p.right.data T h).2.1
  · intro T ht
    rcases mem_union.mp ht with h | h
    · exact (p.left.data T h).1.trans subL
    exact (p.right.data T h).1.trans subR
  have dis : Disjoint (sideFamily L W M P Q) (sideFamily R W N P' Q') := by
    refine disjoint_left.mpr fun T ht hk => ?_
    have two := (p.left.data T ht).2.2
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (T ∩ L).card by omega)
    obtain ⟨xt, xl⟩ := mem_inter.mp hx
    exact disjoint_left.mp (disjoint_union_right.mpr ⟨p.apart, p.left.apart⟩)
      xl ((p.right.data T hk).1 xt)
  rw [card_union_of_disjoint dis, p.left.eight p.four, p.right.eight p.four]

theorem paired [Fintype A] (s : Setup E H V) (cover : L ∪ R ∪ W = V)
    (apart : Disjoint L R) (four : W.card = 4)
    (l : Side L W M P Q) (r : Side R W N P' Q')
    (hl : sideFamily L W M P Q ⊆ cliques H 2 4)
    (hr : sideFamily R W N P' Q' ⊆ cliques H 2 4) :
    Paired V L R W M N P Q P' Q' := by
  have costs (w) (hw : w ∈ W) :
      (if w ∈ P then 3 else 0) + (if w ∈ P' then 3 else 0) +
      (if w ∈ Q then 2 else 0) + (if w ∈ Q' then 2 else 0) ≤ 5 := by
    let D (C : Finset A) := H.filter fun T => ¬ Disjoint T C ∧ T ⊆ C ∪ W
    let F (C : Finset A) := (D C).filter ({w} ⊆ ·)
    have dl := sideFamily_degree l.three l.apart l.mc l.two l.pw l.pp l.qw l.qq l.ne hl w hw
    have dr := sideFamily_degree r.three r.apart r.mc r.two r.pw r.pp r.qw r.qq r.ne hr w hw
    have dis : Disjoint (F L) (F R) := by
      refine disjoint_left.mpr fun T ht hk => ?_
      obtain ⟨a, ha, al⟩ := not_disjoint_iff.mp (mem_filter.mp (mem_filter.mp ht).1).2.1
      exact disjoint_left.mp (disjoint_union_right.mpr ⟨apart, l.apart⟩)
        al ((mem_filter.mp (mem_filter.mp hk).1).2.2 ha)
    have sub (C : Finset A) : F C ⊆ H.filter ({w} ⊆ ·) :=
      filter_subset_filter _ (filter_subset ..)
    have bound := (card_le_card (union_subset (sub L) (sub R))).trans (s.cap w)
    rw [card_union_of_disjoint dis] at bound
    change _ ≤ (F L).card at dl
    change _ ≤ (F R).card at dr
    omega
  have dp : Disjoint P P' := by
    refine disjoint_left.mpr fun w a b => ?_
    have k := costs w (l.pw a)
    rw [ite_eq_left a, ite_eq_left b] at k
    omega
  have hp : P ∪ P' = W := by
    apply eq_of_subset_of_card_le (union_subset l.pw r.pw)
    rw [card_union_of_disjoint dp, l.pp, r.pp, four]
  have dq : Disjoint Q Q' := by
    refine disjoint_left.mpr fun w a b => ?_
    have hw := l.qw a
    have k := costs w hw
    rw [ite_eq_left a, ite_eq_left b] at k
    rw [← hp, mem_union] at hw
    rcases hw with h | h <;> rw [ite_eq_left h] at k <;> omega
  refine ⟨cover, apart, four, l, r, hp, eq_of_subset_of_card_le (union_subset l.qw r.qw) ?_⟩
  rw [card_union_of_disjoint dq, l.qq, r.qq, four]

end Stars.Eleven
