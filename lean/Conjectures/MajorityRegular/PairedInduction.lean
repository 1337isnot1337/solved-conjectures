module

public import Conjectures.MajorityRegular.PairedPivots
public import Conjectures.MajorityRegular.ProfileChecks

/-!
# Closing the induction and coloring from three-element lists
-/

@[expose] public section

namespace RegularMajority.Paired
open Finset
open RegularMajority.ListBound (listTests)
noncomputable section
open scoped Classical

variable {V I : Type*} [Fintype V] {t : Tests V I} {S : System V I}

/-- Close all four estimates at the same number of surviving tests.
All uses of the estimates in the gain analysis were on smaller systems. -/
theorem safe (ht : Setup t) (cert : Certificate) (hf : Fits t S) : Safe t S := by
  suffices aux : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → Safe t R from
    aux S.keys.card S rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hn hr
    have earlier : Prior t n := fun A ha hl => ih _ hl A rfl ha
    refine ⟨?_,?_,?_,fun _ => site_prices ht earlier hr hn.le⟩
    · intro i hi T hT v hu hv
      exact (single_pivot ht earlier hr hn.le hi hT hu hv).1
    · intro i hi T hT v hu hv
      exact (single_pivot ht earlier hr hn.le hi hT hu hv).2
    · intro i j _ _ ne ce T ha hb v hu hw hv hm
      exact joint_pivot ht cert earlier hr hn.le ne ce ha hb hu hw hv hm

theorem survival (ht : Setup t) (cert : Certificate) (hf : Fits t S) : 0 < Z t 38 S := by
  have pre : ∀ n : ℕ, ∀ R : System V I, R.keys.card = n → Fits t R → 0 < Z t 38 R := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro R hn hr
      by_cases he : R.keys = ∅
      · simp [Z,accepts,he,mass,mark]
      obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr he
      have smaller := (RegularMajority.ListBound.omitted hi hn.le).1
      have before := ih _ smaller (excise R {i}) rfl hr
      have hctrl : Earlier t 38 weight n := fun _ h _ => (safe ht cert h).ctrl
      exact lt_of_lt_of_le (mul_pos (sub_pos.mpr account.small) before)
        (RegularMajority.normalized_drop ht.toLimited account hctrl hr hn.le hi)
  exact pre _ S rfl hf

theorem feasible [Fintype I] (ht : Setup t) (cert : Certificate) :
    ∃ c, ∀ i, ¬violation t 38 i (t.trials i) c := by
  let S : System V I := ⟨univ, t.trials⟩
  have positive := survival ht cert (S := S) (fun _ => Subset.rfl)
  by_contra! hn
  have hz : Z t 38 S = 0 := by
    apply sum_eq_zero
    intro c _
    obtain ⟨i,hi⟩ := hn c
    have h : ¬accepts t 38 S c := fun H => H i (mem_univ i) hi
    simp [h,mark]
  exact positive.ne' hz

variable {α : Type*} {D : V → V → Prop}

def graph_setup (f : V → Label ↪ α) (p : Scheme V) (F : V → Finset V)
    (hloop : ∀ x, ¬D x x) (hcol : ∀ y, (col D y).card ≤ 78)
    (hf : ∀ x, F x ⊆ row D x) (hn : ∀ x, (F x).card = 77) :
    Setup (listTests f p F) := by
  refine ⟨RegularMajority.ListBound.graph_setup (s := 38) f p F hloop hcol hf hn,F,hn,
    fun _ => filter_subset _ _,col D,hcol,?_,?_⟩
  · intro x y h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hf x h)).2⟩
  intro i j he ne x eq
  change i.1 = j.1 at he
  change pin p i.1 x i.2 = pin p j.1 x j.2 at eq
  rw [he] at eq
  exact ne (Prod.ext he ((pin p j.1 x).injective eq))

/-- The majority list theorem for the 77 and 78 range, with the verified integer comparison. -/
theorem list_window
    (hloop : ∀ x, ¬D x x)
    (hrow : ∀ x, 77 ≤ (row D x).card ∧ (row D x).card ≤ 78)
    (hcol : ∀ y, (col D y).card ≤ 78)
    (lists : V → Finset α) (hl : ∀ x, (lists x).card = 3) :
    ∃ c : V → α, (∀ x, c x ∈ lists x) ∧
      ∀ x, 2 * ((row D x).filter fun y => c y = c x).card ≤ (row D x).card := by
  let e : ∀ x, Label ≃ (lists x) := fun x =>
    Fintype.equivOfCardEq (by simp [Label,hl])
  let f : V → Label ↪ α := fun x => (e x).toEmbedding.trans (Function.Embedding.subtype _)
  choose p hp using fun x y => complete_matching (f x) (f y)
  choose F hf hn using fun x => exists_subset_card_eq (hrow x).1
  obtain ⟨c,hc⟩ := feasible (graph_setup f p F hloop hcol hf hn) Counts.deficit
  refine ⟨fun x => f x (c x),fun x => (e x (c x)).2,fun x => ?_⟩
  let same := fun y => f y (c y) = f x (c x)
  have good : ((F x).filter same).card ≤ 38 := by
    by_contra! h
    apply hc (x,c x)
    refine ⟨by simp [listTests,target,pin],le_trans h (card_le_card ?_)⟩
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    have hne : x ≠ y := by
      rintro rfl
      exact hloop _ (mem_filter.mp (hf _ hy')).2
    have hhit : c y = target p (x,c x) y := by
      simpa only [target,pin,ite_eq_right hne] using hp x y _ _ he.symm
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hy',by rw [← hhit]; exact he⟩,hhit⟩
  have sub : (row D x).filter same ⊆ (F x).filter same ∪ (row D x \ F x) := by
    intro y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    by_cases hm : y ∈ F x
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,he⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hy',hm⟩)
  have le := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset (hf x),hn] at le
  have := hrow x
  change 2 * ((row D x).filter same).card ≤ _
  omega

end
end RegularMajority.Paired
