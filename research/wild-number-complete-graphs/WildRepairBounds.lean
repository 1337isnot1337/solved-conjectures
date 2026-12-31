import WildRepairIncidence

/-!
# Counting pairs of exchanges on disjoint blocks

On a block of maximum degree, count the other endpoints. Repetitions
among them have been charged at both blocks. Removing this overcount
is useful when most exchanges are present in both directions.
-/

namespace WildExchange.Double
open Finset

private def ordered {A : Type*} [DecidableEq A] (S : Finset A) :=
  (S ×ˢ S).filter fun p => p.1 ≠ p.2

private theorem size_ordered {A : Type*} [DecidableEq A] (S : Finset A) :
    (ordered S).card = S.card*(S.card-1) := by
  have eq : ordered S = S.offDiag := by ext; simp [ordered,and_assoc]
  rw [eq,offDiag_card]
  rw [Nat.mul_sub,mul_one]

private def both (f : Port → Port) (b i : Block) :=
  (onRow f b) ∩ onRow f i

private def overlaps (f : Port → Port) (b i : Block) :=
  if i = b then ∅ else both f b i

private theorem tally {f : Port → Port} (far : Far f) (b : Block) :
    (∑ i, (overlaps f b i).card) = (onRow f b).card := by
  have eq (i) : overlaps f b i = (onRow f b).filter fun e => i ∈ (rows e).erase b := by
    by_cases h : i = b
    · simp [overlaps,h]
    ext
    simp [overlaps,h,both,onRow,and_assoc,and_left_comm]
  have count (e) (he : e ∈ onRow f b) : ((rows e).erase b).card = 1 := by
    rw [card_erase_of_mem (mem_filter.mp he).2,off far (mem_filter.mp he).1]
  simp_rw [eq]
  calc
    _ = ∑ i : Block, ∑ e ∈ onRow f b, if i ∈ (rows e).erase b then 1 else 0 := by simp
    _ = ∑ e ∈ onRow f b, ((rows e).erase b).card := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      generalize (rows x).erase b = S
      simp
    _ = _ := by rw [sum_congr rfl count]; simp

private theorem repeated {f : Port → Port} (far : Far f) (b : Block) :
    2*((onRow f b).card-10) ≤ ∑ i, (ordered (overlaps f b i)).card := by
  have bound (i : Block) (_hi : i ∈ (univ.erase b)) :
      2*(overlaps f b i).card ≤ (ordered (overlaps f b i)).card+2 := by
    rw [size_ordered]
    generalize (overlaps f b i).card = n
    cases n with
    | zero => decide
    | succ t =>
      rw [Nat.succ_sub_one]
      cases t with
      | zero => decide
      | succ a => nlinarith
  have u := sum_le_sum bound
  rw [← mul_sum,sum_add_distrib,sum_const,Nat.nsmul_eq_mul] at u
  have v := tally far b
  rw [← sum_erase_add _ _ (mem_univ b)] at v ⊢
  have hb : overlaps f b b = ∅ := by simp [overlaps]
  have nb : (univ.erase b).card = 10 := by simp [Block]
  rw [hb,card_empty] at v
  omega
def independent (f : Port → Port) :=
  (ordered (moves f)).filter fun w => Disjoint (rows w.1) (rows w.2)

private def touch {Z : Type*} (S : Finset Z) (T : Z → Finset Block) (b : Block) :=
  S.filter fun z => b ∈ T z

private def repeatAt {Z : Type*} [DecidableEq Z] (S : Finset Z)
    (T : Z → Finset Block) (b i : Block) :=
  if i = b then ∅ else touch S T b ∩ touch S T i

private def freePairs {Z : Type*} [DecidableEq Z] (S : Finset Z) (T : Z → Finset Block) :=
  (ordered S).filter fun w => Disjoint (T w.1) (T w.2)

private theorem collision {Z : Type*} [DecidableEq Z] (S : Finset Z)
    (T : Z → Finset Block) (b : Block) :
    (ordered S).card + (∑ i, (ordered (repeatAt S T b i)).card) ≤
      (freePairs S T).card + ∑ i, (ordered (touch S T i)).card := by
  let A := fun i => ordered (touch S T i)
  let B := fun i => ordered (repeatAt S T b i)
  have sub (i) : B i ⊆ A i := by
    have le : repeatAt S T b i ⊆ touch S T i := by
      unfold repeatAt
      split
      · exact empty_subset _
      exact inter_subset_right
    exact filter_subset_filter _ (product_subset_product le le)
  have cover : ordered S ⊆ freePairs S T ∪ univ.biUnion (fun i => A i \ B i) := by
    rintro ⟨s,t⟩ h
    by_cases d : Disjoint (T s) (T t)
    · exact mem_union_left _ (mem_filter.mpr ⟨h,d⟩)
    obtain ⟨⟨hs,ht⟩,ne⟩ := (show (s ∈ S ∧ t ∈ S) ∧ s ≠ t from by
      simpa [ordered] using h)
    apply mem_union_right
    have atrow (i) (hi : i ∈ T s ∧ i ∈ T t) : (s,t) ∈ A i :=
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨hs,hi.1⟩,
        mem_filter.mpr ⟨ht,hi.2⟩⟩,ne⟩
    by_cases also : b ∈ T s ∧ b ∈ T t
    · exact mem_biUnion.mpr ⟨b,mem_univ _,mem_sdiff.mpr ⟨atrow _ also,
        by simp [B,repeatAt,ordered]⟩⟩
    obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp d
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨atrow _ ⟨hi,hj⟩,?_⟩⟩
    by_cases e : i = b
    · exact (also (e ▸ And.intro hi hj)).elim
    intro hh
    simp only [B,repeatAt,ite_eq_right e,ordered,mem_filter,mem_product,mem_inter,touch] at hh
    exact also ⟨hh.1.1.1.2,hh.1.2.1.2⟩
  have le := (card_le_card cover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  apply (Nat.add_le_add_right le (∑ i, (B i).card)).trans
  rw [add_assoc,← sum_add_distrib]
  apply Nat.add_le_add_left
  exact sum_le_sum fun i _ => (card_sdiff_add_card_eq_card (sub i)).le

theorem ordered_repairs {f : Port → Port} (far : Far f) (cap : Limited f) :
    200 ≤ (independent f).card := by
  obtain ⟨b,bound⟩ := threshold far cap
  have count : (ordered (moves f)).card + (∑ i, (ordered (overlaps f b i)).card) ≤
      (independent f).card + ∑ i, (ordered (onRow f i)).card := collision (moves f) rows b
  have twice := repeated far b
  rw [size_ordered] at count
  have eq : (∑ i, (ordered (onRow f i)).card) =
      ∑ i, (onRow f i).card*((onRow f i).card-1) :=
    sum_congr rfl fun _ _ => size_ordered _
  rw [eq] at count
  omega

theorem independent_iff {f : Port → Port} {s t : Token} :
    (s,t) ∈ independent f ↔ s ∈ moves f ∧ t ∈ moves f ∧ Disjoint (rows s) (rows t) ∧ s ≠ t := by
  simp only [independent,ordered,mem_filter,mem_product]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.2,h.1.2⟩, fun h => ⟨⟨⟨h.1,h.2.1⟩,h.2.2.2⟩,h.2.2.1⟩⟩

end WildExchange.Double

/-! # Representing unordered exchanges by their forcing labels -/

namespace WildExchange.Double
open Finset

variable {f : Port → Port}

attribute [local irreducible] independent

noncomputable def origin (f : Port → Port) (s : Token) : Port := by
  classical
  exact if h : ∃ p, pair f p = s then h.choose else (0,0)

theorem realizes {s} (h : s ∈ moves f) : pair f (origin f s) = s := by
  unfold origin
  obtain ⟨p,_,eq⟩ := mem_image.mp h
  have a : ∃ p, pair f p = s := ⟨p,eq⟩
  rw [dite_eq_left a]
  exact a.choose_spec

theorem membership {s t} (h : (s,t) ∈ independent f) :
    s ∈ moves f ∧ t ∈ moves f ∧ Disjoint (rows s) (rows t) := by
  have u := independent_iff.mp h
  exact ⟨u.1,u.2.1,u.2.2.1⟩

theorem apart {s t} (h : (s,t) ∈ independent f) :
    (t,s) ∈ independent f := by
  obtain ⟨hs,ht,d,diff⟩ := independent_iff.mp h
  exact independent_iff.mpr ⟨ht,hs,d.symm,diff.symm⟩

noncomputable def act (f : Port → Port) (s : Token) : Move :=
  (origin f s, f (origin f s))

variable {V : Type*}

noncomputable def start (P : Layout V) (f : Port → Port) (e : Token × Token) :=
  change (change P (act f e.1)) (act f e.2)

def together (Q : Layout V) (x y : V) := row (Q.symm x) = row (Q.symm y)

def separated (s t : Move) : Prop :=
  s.1.1 ≠ s.2.1 ∧ t.1.1 ≠ t.2.1 ∧
  s.1.1 ≠ t.1.1 ∧ s.1.1 ≠ t.2.1 ∧ s.2.1 ≠ t.1.1 ∧ s.2.1 ≠ t.2.1

theorem commute (Q : Layout V) (s t : Move) (sep : separated s t) :
    change (change Q s) t = change (change Q t) s := by
  have a : s.1 ≠ t.1 := fun e => sep.2.2.1 (congrArg Prod.fst e)
  have b : s.1 ≠ t.2 := fun e => sep.2.2.2.1 (congrArg Prod.fst e)
  have c : s.2 ≠ t.1 := fun e => sep.2.2.2.2.1 (congrArg Prod.fst e)
  have d : s.2 ≠ t.2 := fun e => sep.2.2.2.2.2 (congrArg Prod.fst e)
  apply Equiv.ext
  intro x
  by_cases m : x = some s.1
  · subst x
    simp [change,Equiv.swap_apply_def,a,b,c,d]
  by_cases n : x = some s.2
  · subst x
    simp [change,Equiv.swap_apply_def,a,b,c,d]
  by_cases l : x = some t.1
  · subst x
    simp [change,Equiv.swap_apply_def,a.symm,b.symm,c.symm,d.symm]
  by_cases r : x = some t.2
  · subst x
    simp [change,Equiv.swap_apply_def,a.symm,b.symm,c.symm,d.symm]
  simp [change,Equiv.swap_apply_def,m,n,l,r]

theorem separated_of {s t} (far : Far f)
    (h : (s,t) ∈ independent f) :
    separated (act f s) (act f t) := by
  obtain ⟨a,b,d⟩ := membership h
  have lefts := (rows_pair f (origin f s)).symm.trans (congrArg rows (realizes a))
  have rights := (rows_pair f (origin f t)).symm.trans (congrArg rows (realizes b))
  rw [← lefts,← rights] at d
  have q := disjoint_left.mp d
  refine ⟨(far _).symm,(far _).symm,?_,?_,?_,?_⟩
  all_goals
    simp only [act]
    intro eq
    first
      | exact q (mem_insert_self _ _) (by rw [eq]; simp)
      | exact q (mem_insert_of_mem (mem_singleton_self _)) (by rw [eq]; simp)

theorem commutes (P : Layout V) (far : Far f) {e} (h : e ∈ independent f) :
    start P f e = start P f e.swap := by
  obtain ⟨u,v⟩ := e
  exact commute P _ _ (separated_of far h)

end WildExchange.Double
