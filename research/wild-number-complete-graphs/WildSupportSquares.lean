import WildSupport

/-!
# Root squares and the multiplicity histogram

The two walks of length two from the root using two different colours
end at the same point exactly when those colours close a common triple.
Count these colour pairs without choosing an order for the colours.
-/

namespace WildFour.Factorization.Rooted.Design
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) (z : V)

/-- Closure of a rooted triple is exactly membership in the set of labels. -/
theorem closes {T : Finset V} (ht : T ∈ (pool z).powersetCard 3) (c : C) :
    c ∈ F.doubles (insert z T) ↔ ∀ x ∈ insert z T, F.mate c x ∈ insert z T := by
  obtain ⟨sub,three⟩ := mem_powersetCard.mp ht
  have out : z ∉ T := fun hz => notMem_erase z _ (sub hz)
  have four : (insert z T).card = 4 := by rw [card_insert_of_notMem out,three]
  rw [doubles, mem_filter, ends, ← four, card_filter_eq_iff, and_iff_right (mem_univ _)]

omit [DecidableEq V] [Fintype V] [Fintype C] in
private theorem shape {c d : C} (ne : c ≠ d) :
    let a := F.mate c z
    let b := F.mate d z
    let u := F.mate c b
    a ≠ b ∧ a ≠ u ∧ b ≠ u ∧ u ≠ z := by
  have ab : F.mate c z ≠ F.mate d z := (F.colour_mate_inj z).ne ne
  refine ⟨ab, (F.mate_inj c).ne (F.ne d z).symm, (F.ne _ _).symm, fun h => ab ?_⟩
  rw [← h, F.invol, h]

/-- Every candidate colour pair determines the three points of any
common triple, even before checking the last edge. -/
private theorem determined {c d : C} (ne : c ≠ d) {T : Finset V}
    (ht : T ∈ blocks F z) (hc : c ∈ F.doubles (insert z T))
    (hd : d ∈ F.doubles (insert z T)) :
    T = {F.mate c z, F.mate d z, F.mate c (F.mate d z)} := by
  obtain ⟨ab,au,bu,uz⟩ := shape F z ne
  have cc := (closes F z (mem_filter.mp ht).1 c).mp hc
  have cd := (closes F z (mem_filter.mp ht).1 d).mp hd
  have a := (mem_insert.mp (cc z (mem_insert_self ..))).resolve_left (F.ne c z)
  have b := (mem_insert.mp (cd z (mem_insert_self ..))).resolve_left (F.ne d z)
  have u := (mem_insert.mp (cc _ (mem_insert_of_mem b))).resolve_left uz
  symm
  refine eq_of_subset_of_card_le (insert_subset a (insert_subset b
    (singleton_subset_iff.mpr u))) ?_
  rw [(block F z ht).2.1, card_eq_three.mpr ⟨_,_,_,ab,au,bu,rfl⟩]

/-- Alternating square criterion, with uniqueness of the corresponding triple. -/
theorem square_iff {c d : C} (ne : c ≠ d) :
    F.mate c (F.mate d z) = F.mate d (F.mate c z) ↔
      ∃! T : Finset V, T ∈ blocks F z ∧ c ∈ F.doubles (insert z T) ∧
        d ∈ F.doubles (insert z T) := by
  obtain ⟨ab,au,bu,uz⟩ := shape F z ne
  constructor
  · intro e
    let T : Finset V := {F.mate c z, F.mate d z, F.mate c (F.mate d z)}
    have ht : T ∈ (pool z).powersetCard 3 := mem_powersetCard.mpr
      ⟨by simp [T,insert_subset_iff,pool,F.ne,uz], card_eq_three.mpr ⟨_,_,_,ab,au,bu,rfl⟩⟩
    have hc : c ∈ F.doubles (insert z T) := by
      rw [closes F z ht]
      simp [T,F.invol]
    have hd : d ∈ F.doubles (insert z T) := by
      rw [closes F z ht]
      simp [T,e,F.invol]
    exact ⟨T, ⟨mem_filter.mpr ⟨ht,card_pos.mpr ⟨c,hc⟩⟩,hc,hd⟩,
      fun _ h => determined F z ne h.1 h.2.1 h.2.2⟩
  rintro ⟨T,⟨ht,hc,hd⟩,_⟩
  have m := (determined F z ne ht hc hd).symm.trans (determined F z ne.symm ht hd hc)
  have u : F.mate c (F.mate d z) ∈
      ({F.mate d z,F.mate c z,F.mate d (F.mate c z)} : Finset V) := by rw [← m]; simp
  simpa [bu.symm,au.symm] using u

variable [DecidableEq C]

def squares : Finset (Finset C) :=
  ((univ : Finset C).powersetCard 2).filter fun P => ∃ c ∈ P, ∃ d ∈ P,
    c ≠ d ∧ F.mate c (F.mate d z) = F.mate d (F.mate c z)

private theorem common {P : Finset C} (hp : P ∈ (univ : Finset C).powersetCard 2) :
    ((blocks F z).filter fun T => P ⊆ F.doubles (insert z T)).card =
      if P ∈ squares F z then 1 else 0 := by
  obtain ⟨c,d,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp hp).2
  have sq : ({c,d} : Finset C) ∈ squares F z ↔
      F.mate c (F.mate d z) = F.mate d (F.mate c z) := by
    rw [squares,mem_filter,and_iff_right hp]
    simp [ne,ne.symm,eq_comm]
  rw [if_congr sq rfl rfl]
  simp only [insert_subset_iff, singleton_subset_iff]
  split
  next e =>
    obtain ⟨T,h,u⟩ := (square_iff F z ne).mp e
    apply card_eq_one.mpr
    refine ⟨T, ?_⟩
    ext X
    rw [mem_filter,mem_singleton]
    exact ⟨fun hX => u X hX, fun eq => eq.symm ▸ h⟩
  next e =>
    apply card_eq_zero.mpr
    refine filter_eq_empty_iff.mpr fun T ht h => e ((square_iff F z ne).mpr ?_)
    exact ⟨T,⟨ht,h⟩,fun X hx => (determined F z ne hx.1 hx.2.1 hx.2.2).trans
      (determined F z ne ht h.1 h.2).symm⟩

/-- Restricting both labels to a subfamily counts the corresponding
root squares. This will also control the effect of redrawing colours. -/
theorem square_count_on (S : Finset C) :
    ((S.powersetCard 2).filter (· ∈ squares F z)).card =
      ∑ T ∈ blocks F z, (S ∩ F.doubles (insert z T)).card.choose 2 := by
  rw [card_filter]
  calc
    _ = ∑ P ∈ S.powersetCard 2,
        ((blocks F z).filter fun T => P ⊆ F.doubles (insert z T)).card := by
      refine sum_congr rfl fun P hp => ?_
      exact (common F z (powersetCard_mono (subset_univ _) hp)).symm
    _ = _ := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun T _ => ?_
      rw [← card_filter, ← card_powersetCard]
      apply congrArg Finset.card
      ext P
      simp [mem_powersetCard,subset_inter_iff,and_assoc,and_left_comm,and_comm]

theorem square_count :
    (squares F z).card = ∑ T ∈ blocks F z, (wt F z T).choose 2 := by
  have h := square_count_on F z univ
  have sub : squares F z ⊆ (univ : Finset C).powersetCard 2 := filter_subset ..
  rw [filter_mem_eq_inter, inter_eq_right.mpr sub] at h
  simpa [wt] using h

include F z in
omit [DecidableEq C] in
/-- Count the colours by the mate of the root. -/
theorem colour_count (nv : Fintype.card V = 34) : Fintype.card C = 33 := by
  apply Eq.trans _ (size z nv)
  rw [← card_univ]
  refine card_bij (fun c _ => F.mate c z) (fun c _ => mem_erase.mpr ⟨F.ne c z,mem_univ _⟩)
    (fun _ _ _ _ e => F.colour_mate_inj z e) ?_
  intro x hx
  exact ⟨F.colour z x,mem_univ _,(F.edge _ _ _ (mem_erase.mp hx).1.symm).mp rfl⟩

/-- Put L = 528 - m and R = number of root squares. Dividing by
528 gives the three histogram formulae and δ ≤ ρ ≤ 3δ/2. -/
theorem histogram (nv : Fintype.card V = 34) :
    let L := 528 - (blocks F z).card
    let R := (squares F z).card
    hist F z 1 + 3 * L = 528 + R ∧ hist F z 2 + 2 * R = 3 * L ∧
    hist F z 3 + L = R ∧ L ≤ R ∧ 2 * R ≤ 3 * L := by
  have h := distribution F z (show blocks F z ⊆ blocks F z from Subset.rfl)
  dsimp only at h
  rw [labels F z nv, ← square_count F z] at h
  dsimp only [hist]
  omega

/-- A square is counted by its four vertices and the unordered pair
of colours pairing them internally. -/
def allSquares := ∑ Q ∈ (univ : Finset V).powersetCard 4, (F.doubles Q).card.choose 2

/-- Each alternating square can be rooted at any of its four vertices. -/
theorem square_sum : (∑ z, (squares F z).card) = 4 * allSquares F := by
  have row (z : V) (_ : z ∈ (univ : Finset V)) :
      (squares F z).card = ∑ T ∈ (univ : Finset V).powersetCard 3,
        if z ∉ T then (F.doubles (insert z T)).card.choose 2 else 0 := by
    have eq : ((univ : Finset V).powersetCard 3).filter (z ∉ ·) = (pool z).powersetCard 3 := by
      ext T
      simp [mem_powersetCard,pool,subset_erase,and_comm]
    rw [square_count F z,← sum_filter,eq,blocks,faces]
    exact sum_filter_of_ne fun T _ ne => Nat.pos_of_ne_zero fun h =>
      ne (by rw [h]; decide)
  rw [sum_congr rfl row,sum_comm]
  simp_rw [← sum_filter,filter_notMem_eq_sdiff]
  rw [← face_sum (S := univ) 3 (fun Q _ => (F.doubles Q).card.choose 2),
    allSquares,mul_sum]
  refine sum_congr rfl fun Q hQ => ?_
  rw [sum_const_nat (fun _ _ => rfl),card_powersetCard,(mem_powersetCard.mp hQ).2]
  rfl

/-- With a free choice of root, the same root gives a lower bound
on the square count and therefore on the number of repeated labels. -/
theorem choose_root (nv : Fintype.card V = 34) :
    ∃ z : V, 2 * allSquares F ≤ 17 * (squares F z).card ∧
      4 * allSquares F ≤ 51 * (528 - (blocks F z).card) := by
  suffices h : ∃ z : V, 2 * allSquares F ≤ 17 * (squares F z).card by
    obtain ⟨z,hz⟩ := h
    have := (histogram F z nv).2.2.2.2
    exact ⟨z,hz,by omega⟩
  by_contra! h
  have pos : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ,nv]; decide)
  have lt := sum_lt_sum_of_nonempty pos fun z _ => h z
  rw [← mul_sum,square_sum,sum_const_nat (fun _ _ => rfl),card_univ,nv] at lt
  omega

/-- Alternating squares of a specified pair of colours. -/
def pieces (P : Finset C) :=
  ((univ : Finset V).powersetCard 4).filter fun Q => P ⊆ F.doubles Q

omit [Fintype V] [DecidableEq C] in
private theorem whole {Q : Finset V} (four : Q.card = 4)
    {c : C} (hc : c ∈ F.doubles Q) {x : V} (hx : x ∈ Q) : F.mate c x ∈ Q := by
  rw [doubles,mem_filter,ends,← four,card_filter_eq_iff] at hc
  exact hc.2 _ hx

private theorem locate {c d : C} (ne : c ≠ d) {Q : Finset V}
    (hq : Q ∈ pieces F {c,d}) {x : V} (hx : x ∈ Q) :
    Q = {x, F.mate c x, F.mate d x, F.mate c (F.mate d x)} := by
  obtain ⟨card,sub⟩ := mem_filter.mp hq
  have four := (mem_powersetCard.mp card).2
  have h : Q.erase x ∈ (pool x).powersetCard 3 := by
    refine mem_powersetCard.mpr ⟨erase_subset_erase _ (subset_univ _),?_⟩
    rw [card_erase_of_mem hx,four]
  rw [← insert_erase hx] at sub
  have pos := card_le_card sub
  rw [card_pair ne] at pos
  have b : Q.erase x ∈ blocks F x := mem_filter.mpr ⟨h,le_trans (by decide : 1 ≤ 2) pos⟩
  rw [← insert_erase hx, determined F x ne b (sub (mem_insert_self ..)) (sub (by simp))]

/-- The union of two colours cannot leave only two vertices outside
their squares, since both colours must match those two vertices. -/
theorem pieces_le (nv : Fintype.card V = 34) {P : Finset C} (hp : P.card = 2) :
    (pieces F P).card ≤ 7 := by
  obtain ⟨c,d,ne,rfl⟩ := card_eq_two.mp hp
  let A := pieces F {c,d}
  let U := A.biUnion id
  have dis : (A : Set (Finset V)).PairwiseDisjoint id := by
    intro S hS T hT st
    exact disjoint_left.mpr fun x hx ht =>
      st ((locate F ne hS hx).trans (locate F ne hT ht).symm)
  have q : U.card = A.card * 4 := by
    rw [show U = A.biUnion id from rfl,card_biUnion dis]
    exact sum_const_nat fun T hT => (mem_powersetCard.mp (mem_filter.mp hT).1).2
  have rest : (univ \ U).card + U.card = 34 := by
    rw [card_sdiff_add_card_eq_card (subset_univ _),card_univ,nv]
  have holds {k : C} (hk : k ∈ ({c,d} : Finset C)) {x : V} (hx : x ∈ univ \ U) :
      F.mate k x ∈ univ \ U := by
    refine mem_sdiff.mpr ⟨mem_univ _,fun h => (mem_sdiff.mp hx).2 ?_⟩
    obtain ⟨T,ht,m⟩ := mem_biUnion.mp h
    refine mem_biUnion.mpr ⟨T,ht,?_⟩
    have b := mem_filter.mp ht
    simpa [F.invol] using whole F (mem_powersetCard.mp b.1).2 (b.2 hk) m
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (univ \ U).card by omega)
  have dist : F.mate c x ≠ F.mate d x := (F.colour_mate_inj x).ne ne
  have sub : ({x, F.mate c x, F.mate d x} : Finset V) ⊆ univ \ U :=
    insert_subset hx (insert_subset (holds (mem_insert_self ..) hx)
      (singleton_subset_iff.mpr (holds (by simp) hx)))
  have bound := card_le_card sub
  rw [card_eq_three.mpr ⟨_,_,_,(F.ne _ _).symm,(F.ne _ _).symm,dist,rfl⟩] at bound
  change A.card ≤ 7
  omega

theorem all_bound (nv : Fintype.card V = 34) : allSquares F ≤ 3696 := by
  have nz : (univ : Finset V).Nonempty := card_pos.mp (by rw [card_univ,nv]; decide)
  obtain ⟨z,_⟩ := nz
  have h := sum_le_sum (s := (univ : Finset C).powersetCard 2)
    fun P hP => pieces_le F nv (mem_powersetCard.mp hP).2
  rw [sum_const,card_powersetCard,card_univ,colour_count F z nv] at h
  apply le_trans _ h
  apply le_of_eq
  simp only [pieces, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun Q _ => ?_
  rw [← card_filter,← card_powersetCard]
  apply congrArg Finset.card
  ext P
  simp [mem_powersetCard,and_comm]

end WildFour.Factorization.Rooted.Design
