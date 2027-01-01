import WildRedrawMixed
import WildTightBraid

/-!
# The square bound using mixed pairs

For retained pairs we count the actual old nonroot squares. For mixed
pairs we pay for a seventh square only when the root is on a square
or a hexagon.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Cover the unordered pairs by the two classes and the mixed pairs. -/
private theorem cover (S : Finset C) (w : Finset C → ℕ) :
    (∑ P ∈ (univ : Finset C).powersetCard 2, w P) ≤
      (∑ P ∈ S.powersetCard 2, w P) + (∑ P ∈ (univ \ S).powersetCard 2, w P) +
      ∑ d ∈ S, ∑ a ∈ univ \ S, w {d,a} := by
  let U := univ \ S
  let toPair := fun q : C × C => ({q.1,q.2} : Finset C)
  have inj : Set.InjOn toPair ↑(S ×ˢ U) := by
    rintro ⟨d,a⟩ da ⟨e,b⟩ eb eq
    obtain ⟨hd,ha⟩ := mem_product.mp da
    obtain ⟨he,hb⟩ := mem_product.mp eb
    have := (mem_sdiff.mp ha).2
    have := (mem_sdiff.mp hb).2
    change ({d,a} : Finset C) = {e,b} at eq
    have x : d ∈ ({e,b} : Finset C) := by rw [← eq]; simp
    have y : a ∈ ({e,b} : Finset C) := by rw [← eq]; simp
    simp only [mem_insert,mem_singleton] at x y
    grind
  have sub : (univ : Finset C).powersetCard 2 ⊆
      S.powersetCard 2 ∪ U.powersetCard 2 ∪ (S ×ˢ U).image toPair := by
    intro P hp
    obtain ⟨d,a,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
    by_cases hd : d ∈ S <;> by_cases ha : a ∈ S
    · exact mem_union_left _ (mem_union_left _ (mem_powersetCard.mpr
        ⟨by simp [insert_subset_iff,hd,ha],card_pair ne⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(d,a),by simp [U,hd,ha],rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(a,d),by simp [U,hd,ha],pair_comm ..⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_powersetCard.mpr
        ⟨by simp [U,insert_subset_iff,hd,ha],card_pair ne⟩))
  have add (A B) : (∑ P ∈ A ∪ B, w P) ≤ (∑ P ∈ A, w P) + ∑ P ∈ B, w P :=
    (Nat.le_add_right _ _).trans_eq (sum_union_inter (s₁ := A) (s₂ := B) (f := w))
  refine (sum_le_sum_of_subset sub).trans ((add _ _).trans (Nat.add_le_add (add _ _) ?_))
  rw [sum_image inj,sum_product]

variable {V : Type*} [DecidableEq V] [Fintype V]
  (F G : Factorization V C) (z : V) (S : Finset C)

def nonroot := ∑ P ∈ (univ \ S).powersetCard 2,
  ((pieces F P).filter (z ∉ ·)).card

def mixed := ∑ d ∈ S, ∑ a ∈ univ \ S, (pieces G {d,a}).card

variable {F G z S} (h : FromSteiner F G z S)
include h

theorem FromSteiner.retained :
    (∑ P ∈ (univ \ S).powersetCard 2, (pieces G P).card) ≤
      (33 - S.card).choose 2 + nonroot F z S := by
  have row (P) (hp : P ∈ (univ \ S).powersetCard 2) :
      (pieces G P).card ≤ 1 + ((pieces F P).filter (z ∉ ·)).card := by
    obtain ⟨sub,two⟩ := mem_powersetCard.mp hp
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp two
    let Q := Tight.quad (F.mate a) (F.mate b) z
    have rest : pieces G {a,b} ⊆ insert Q ((pieces F {a,b}).filter (z ∉ ·)) := by
      intro R hr
      obtain ⟨four,stable⟩ := Tight.piece_iff.mp hr
      have st : Tight.Stable F {a,b} R := by
        intro c hc
        rw [← h.keep c (mem_sdiff.mp (sub hc)).2]
        exact stable c hc
      by_cases hz : z ∈ R
      · have u := st a (by simp)
        have v := st b (by simp)
        have eq : Q = R := by
          refine eq_of_subset_of_card_le ?_ ?_
          · simp [Q,Tight.quad,insert_subset_iff,hz,u z hz,v z hz,u _ (v z hz)]
          rw [four,(Tight.partners (F := F) ne).four]
        exact mem_insert.mpr (Or.inl eq.symm)
      exact mem_insert_of_mem (mem_filter.mpr ⟨Tight.piece_iff.mpr ⟨four,st⟩,hz⟩)
    simpa [add_comm] using (card_le_card rest).trans (card_insert_le _ _)
  refine (sum_le_sum row).trans_eq ?_
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),card_powersetCard,
    card_sdiff_of_subset (subset_univ _),card_univ,colour_count F z h.size,mul_one,nonroot]

theorem FromSteiner.mixed_bound :
    mixed G S ≤ S.card * ((33 - S.card) * 6) +
      2 * unchanged F G z S + S.card * (S.card - 1) := by
  have row (d) (hd : d ∈ S) (a) (ha : a ∈ univ \ S) :
      (pieces G {d,a}).card ≤ 6 + (if a ∈ squarePartners G z S d then 1 else 0)
        + (if a ∈ hexPartners G z S d then 1 else 0) := by
    have ne : d ≠ a := fun e => (mem_sdiff.mp ha).2 (e ▸ hd)
    have cap := pieces_le G h.size (card_pair ne)
    by_cases full : (pieces G {d,a}).card = 7
    · by_cases eq : G.mate d (G.mate a z) = G.mate a (G.mate d z)
      · have sq : a ∈ squarePartners G z S d := mem_filter.mpr ⟨ha,eq⟩
        rw [ite_eq_left sq]
        omega
      have hex : a ∈ hexPartners G z S d :=
        mem_filter.mpr ⟨ha,(Tight.pair (F := G) h.size ne full).braid z eq⟩
      rw [ite_eq_left hex]
      omega
    omega
  have atD (d) (hd : d ∈ S) :
      (∑ a ∈ univ \ S, (pieces G {d,a}).card) ≤
        (33 - S.card) * 6 + (squarePartners G z S d).card + (hexPartners G z S d).card := by
    refine (sum_le_sum (row d hd)).trans_eq ?_
    rw [sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl),
      card_sdiff_of_subset (subset_univ _),card_univ,colour_count F z h.size,← card_filter,
      ← card_filter,filter_mem_eq_inter,filter_mem_eq_inter,squarePartners,hexPartners,
      inter_eq_right.mpr (filter_subset ..),
      inter_eq_right.mpr (filter_subset ..)]
  refine (sum_le_sum atD).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl)]
  exact Nat.add_le_add (Nat.add_le_add_left h.mixed_squares _) h.mixed_hexagons

/-- A bound using the ordinary square count in retained pairs. -/
theorem FromSteiner.aggregate :
    let r := S.card
    allSquares G ≤ r.choose 2 * 7 + ((33-r).choose 2 + nonroot F z S) +
      mixed G S := by
  rw [squares_by_colour]
  refine (cover S (fun P => (pieces G P).card)).trans
    (Nat.add_le_add (Nat.add_le_add ?_ h.retained) le_rfl)
  refine (sum_le_sum (s := S.powersetCard 2) fun _ hp =>
    pieces_le G h.size (mem_powersetCard.mp hp).2).trans_eq ?_
  rw [sum_const_nat (fun _ _ => rfl),card_powersetCard]

/-- The first square estimate, valid for all sizes of S. -/
theorem FromSteiner.square_total :
    let r := S.card
    allSquares G ≤ r.choose 2 * 7 + ((33-r).choose 2 + nonroot F z S) +
      (r * ((33-r)*6) + 2 * unchanged F G z S + r*(r-1)) :=
  h.aggregate.trans (Nat.add_le_add_left h.mixed_bound _)

theorem FromSteiner.nine (r : S.card = 9) :
    allSquares G ≤ 1896 + 2 * unchanged F G z S + nonroot F z S := by
  have le := h.square_total
  dsimp only at le
  rw [r,show Nat.choose 9 2 = 36 by decide,
    show Nat.choose (33-9) 2 = 276 by decide] at le
  omega

end WildFour.Factorization.Rooted.Design.Redraw
