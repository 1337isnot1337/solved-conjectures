import WildRedrawSquares
import WildRedrawFaces

/-!
# Ordinary square counts split by colour class

Sum by ordinary four-set instead of by colour pair. The two old
counts in the bound are precisely the retained-retained and mixed
ordinary square counts.
-/

namespace WildFour.Factorization.Rooted.Design.Redraw
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  (F : Factorization V C) (z : V) (S : Finset C)

def onSet (Q : Finset V) := (S ∩ F.doubles Q).card

def cross := ∑ d ∈ S, ∑ a ∈ univ \ S, ((pieces F {d,a}).filter (z ∉ ·)).card

theorem ordinary_filter (P : Finset C) :
    (pieces F P).filter (z ∉ ·) = (quads z).filter (P ⊆ F.doubles ·) := by
  ext Q
  simp only [pieces,quads,pool,mem_filter,mem_powersetCard,subset_erase]
  tauto

theorem nonroot_count :
    nonroot F z S = ∑ Q ∈ quads z, (onSet F (univ \ S) Q).choose 2 := by
  simp only [nonroot,ordinary_filter,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← card_filter,onSet,← card_powersetCard]
  apply congrArg Finset.card
  ext P
  simp [mem_powersetCard,subset_inter_iff,and_assoc,and_comm]

theorem cross_count :
    cross F z S = ∑ Q ∈ quads z, onSet F S Q * onSet F (univ \ S) Q := by
  unfold cross
  rw [← sum_product' S (univ \ S) (fun d a => ((pieces F {d,a}).filter (z ∉ ·)).card)]
  simp only [ordinary_filter,card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← card_filter,onSet,onSet,← card_product]
  apply congrArg Finset.card
  ext p
  simp [insert_subset_iff,and_assoc,and_left_comm]

private theorem root_split {d a : C} (da : d ≠ a) (ha : a ∈ univ \ S) :
    (pieces F {d,a}).card ≤
      ((pieces F {d,a}).filter (z ∉ ·)).card + (if a ∈ squarePartners F z S d then 1 else 0) := by
  let Q := Tight.quad (F.mate d) (F.mate a) z
  let R := (pieces F {d,a}).filter (z ∈ ·)
  have cut : R ⊆ {Q} := by
    intro X hx
    obtain ⟨p,m⟩ := mem_filter.mp hx
    obtain ⟨four,st⟩ := Tight.piece_iff.mp p
    have g := st d (by simp)
    have f := st a (by simp)
    apply mem_singleton.mpr
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · simp [Q,Tight.quad,insert_subset_iff,m,g z m,f z m,g _ (f z m)]
    rw [four,(Tight.partners (F := F) da).four]
  have le : R.card ≤ if a ∈ squarePartners F z S d then 1 else 0 := by
    split
    · exact (card_le_card cut).trans (card_singleton Q).le
    next no =>
      have ne : F.mate d (F.mate a z) ≠ F.mate a (F.mate d z) :=
        fun e => no (mem_filter.mpr ⟨ha,e⟩)
      apply Nat.le_zero.mpr
      apply card_eq_zero.mpr
      refine filter_eq_empty_iff.mpr fun X hx m => ?_
      exact (Tight.outside_square.mpr ⟨X,hx,m⟩) ((Tight.misses da).mpr ne)
  have eq := card_filter_add_card_filter_not (s := pieces F {d,a}) (fun X => z ∈ X)
  unfold R at le
  omega

variable {F z S} {G : Factorization V C} (h : FromSteiner F G z S)
include h

theorem FromSteiner.mixed_split :
    mixed G S ≤ cross G z S + 2 * unchanged F G z S := by
  refine le_trans ?_ (Nat.add_le_add_left h.mixed_squares _)
  rw [mixed,cross,← sum_add_distrib]
  refine sum_le_sum fun d hd => ?_
  have le := sum_le_sum (s := univ \ S) fun a ha =>
    root_split G z S (show d ≠ a from fun e => (mem_sdiff.mp ha).2 (e ▸ hd)) ha
  rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,squarePartners,
    inter_eq_right.mpr (filter_subset ..)] at le
  exact le

theorem FromSteiner.same_retained (Q : Finset V) :
    onSet G (univ \ S) Q = onSet F (univ \ S) Q := by
  unfold onSet
  apply congrArg Finset.card
  ext a
  by_cases inside : a ∈ S
  · simp [inside]
  rw [mem_inter,mem_inter,Factorization.doubles,Factorization.doubles,mem_filter,mem_filter]
  simp only [ends,h.keep a inside]

end WildFour.Factorization.Rooted.Design.Redraw
