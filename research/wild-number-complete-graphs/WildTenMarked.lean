import WildTenCounts

/-!
# A missing colour from an empty row leads to a heavy row

Join an empty row e to f by a colour absent from the seven-set O.
If f uses m tripled colours into O, the seven-sets containing e and f
have total excess 8m−14 above weight seven. For m = 2, marking the two
ordinary endpoints forces a contradiction by counting deletions twice.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
    {O : Finset V} {e f i j : V}

omit [Fintype C] in
private theorem ends_drop (hi : i ∈ O) (c : C) :
    (F.ends (O.erase i) c).card = (F.ends O c).card ∨
    (F.ends (O.erase i) c).card + 2 = (F.ends O c).card := by
  have h := F.insert_count (notMem_erase i O) c
  rw [insert_erase hi] at h
  split at h <;> omega

/-- Six of the seven used colours lose one edge when i is deleted. -/
private theorem weight_drop (size : O.card = 7) (full : F.TenFull O) (hi : i ∈ O) :
    (F.collisions (O.erase i)).card = 9 := by
  let n c := (F.ends (O.erase i) c).card
  have term (c : C) (_ : c ∈ univ) :
      n c * (n c - 2) + 24 * (if (F.ends O c).card = 6 then 1 else 0) = 8 * n c := by
    have cases : (n c = 0 ∧ (F.ends O c).card = 0) ∨
        ((n c = 4 ∨ n c = 6) ∧ (F.ends O c).card = 6) := by
      have := F.ends_drop hi c
      have := full c
      unfold n
      omega
    rcases cases with ⟨h, g⟩ | ⟨h | h, g⟩ <;> rw [h, g] <;> decide
  have total := sum_congr rfl term
  unfold n at total
  rw [sum_add_distrib, ← F.collision_mass, ← mul_sum, ← card_filter, ← mul_sum,
    F.mass, card_erase_of_mem hi, size] at total
  have triples := F.ten_triples size full
  unfold WildFour.Factorization.triples at triples
  omega

/-- Every used colour survives deleting two vertices, with either one
or two edges. -/
private theorem weight_drop_two (size : O.card = 7) (full : F.TenFull O)
    (hi : i ∈ O) (hj : j ∈ O.erase i) :
    (F.collisions ((O.erase i).erase j)).card = 3 := by
  let n c := (F.ends ((O.erase i).erase j) c).card
  have term (c : C) (_ : c ∈ univ) :
      n c * (n c - 2) + 8 * (if (F.ends O c).card = 6 then 1 else 0) = 4 * n c := by
    have cases : (n c = 0 ∧ (F.ends O c).card = 0) ∨
        ((n c = 2 ∨ n c = 4) ∧ (F.ends O c).card = 6) := by
      have := F.ends_drop hi c
      have := F.ends_drop hj c
      have := full c
      have le : n c ≤ ((O.erase i).erase j).card := card_filter_le _ _
      rw [card_erase_of_mem hj, card_erase_of_mem hi, size] at le
      unfold n at *
      omega
    rcases cases with ⟨h, g⟩ | ⟨h | h, g⟩ <;> rw [h, g] <;> decide
  have total := sum_congr rfl term
  unfold n at total
  rw [sum_add_distrib, ← F.collision_mass, ← mul_sum, ← card_filter, ← mul_sum,
    F.mass, card_erase_of_mem hj, card_erase_of_mem hi, size] at total
  have triples := F.ten_triples size full
  unfold WildFour.Factorization.triples at triples
  omega

/-- Inserting x adds one collision for each old edge matched to a spoke. -/
private theorem gain (out : e ∉ O) :
    2 * (F.collisions (insert e O)).card =
      2 * (F.collisions O).card + ∑ c, if F.mate c e ∈ O then (F.ends O c).card else 0 := by
  have step (c : C) (_ : c ∈ univ) :
      (F.ends (insert e O) c).card * ((F.ends (insert e O) c).card - 2) =
      (F.ends O c).card * ((F.ends O c).card - 2) +
        4 * (if F.mate c e ∈ O then (F.ends O c).card else 0) := by
    rw [F.insert_count out]
    split
    · have := F.endpoints_even O c
      rw [Nat.add_sub_cancel, Nat.add_mul, Nat.mul_sub]
      by_cases h : (F.ends O c).card = 0
      · simp [h]
      have many : 2 * (F.ends O c).card ≤ (F.ends O c).card * (F.ends O c).card :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm (F.ends O c).card 2]
      omega
    simp
  have total := sum_congr rfl step
  rw [sum_add_distrib, ← F.collision_mass, ← F.collision_mass, ← mul_sum] at total
  omega

private def tenMarks (O : Finset V) (f : V) : Finset V :=
  (F.tenRow O f).image fun c => F.mate c f

private theorem marks_sub : F.tenMarks O f ⊆ O := by
  intro x hx
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hx
  exact (mem_filter.mp hc).2

private theorem empty_drop (size : O.card = 7) (full : F.TenFull O)
    (he : F.TenEmpty O e) (hi : i ∈ O) :
    (F.collisions (insert e (O.erase i))).card = 9 := by
  have out : e ∉ O.erase i := fun h => he.1 (mem_erase.mp h).2
  have step := F.gain out
  have term (c : C) (_ : c ∈ univ) :
      (if F.mate c e ∈ O.erase i then (F.ends (O.erase i) c).card else 0) = 0 := by
    split
    · rename_i mem
      have hz := he.2 _ (mem_erase.mp mem).2
      rw [F.mate_colour] at hz
      have := F.ends_drop hi c
      omega
    rfl
  rw [sum_eq_zero term, F.weight_drop size full hi] at step
  omega

/-- Once one marked endpoint is deleted, each other marked endpoint
accounts for exactly two new collisions. -/
private theorem mark_drop (size : O.card = 7) (full : F.TenFull O)
    (hf : f ∉ O) (two : (F.tenMarks O f).card = 2) (mark : i ∈ F.tenMarks O f) :
    (F.collisions (insert f (O.erase i))).card = 11 := by
  have hi := F.marks_sub mark
  have out : f ∉ O.erase i := fun h => hf (mem_erase.mp h).2
  let p (x : V) : ℕ := if x = i then 0 else 4
  have total : (∑ c, if F.mate c f ∈ O.erase i then (F.ends (O.erase i) c).card else 0) =
      ∑ x ∈ F.tenMarks O f, p x := by
    rw [tenMarks, sum_image (F.colour_mate_inj f).injOn, tenRow, sum_filter, triples, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    have drop := F.ends_drop hi c
    rcases full c with h | h
    · have empty : (F.ends (O.erase i) c).card = 0 := by omega
      simp [h, empty]
    rw [ite_eq_left h]
    by_cases hit : F.mate c f ∈ O.erase i
    · obtain ⟨ne, mem⟩ := mem_erase.mp hit
      have inside : F.ends (O.erase i) c ⊆ (O.erase i).erase (F.mate c f) := by
        intro x hx
        obtain ⟨mem, hx⟩ := mem_filter.mp hx
        refine mem_erase.mpr ⟨?_, mem⟩
        rintro rfl
        rw [F.invol] at hx
        exact out hx
      have le := card_le_card inside
      rw [card_erase_of_mem hit, card_erase_of_mem hi, size] at le
      rw [ite_eq_left hit, ite_eq_left mem]
      unfold p
      rw [ite_eq_right ne]
      omega
    rw [ite_eq_right hit]
    unfold p
    split
    · rename_i mem
      have eq : F.mate c f = i := by
        by_contra ne
        exact hit (mem_erase.mpr ⟨ne, mem⟩)
      simp [eq]
    rfl
  have sum := sum_erase_add _ p mark
  have eq (x) (hx : x ∈ (F.tenMarks O f).erase i) : p x = 4 := ite_eq_right (mem_erase.mp hx).1
  rw [sum_const_nat eq, card_erase_of_mem mark, two, show p i = 0 by simp [p]] at sum
  have step := F.gain out
  rw [total, ← sum, F.weight_drop size full hi] at step
  omega

/-- Removing both marks leaves five possible colours for a collision
between the two stars, and no new collision with an ordinary edge. -/
private theorem marks_drop (nc : Fintype.card C = 15) (size : O.card = 7)
    (full : F.TenFull O) (he : F.TenEmpty O e) (hf : f ∉ O) (ne : e ≠ f)
    (zero : (F.ends O (F.colour e f)).card = 0)
    (marks : F.tenMarks O f = {i,j}) (hi : i ∈ O) (hj : j ∈ O.erase i) :
    (F.collisions (insert e (insert f ((O.erase i).erase j)))).card ≤ 8 := by
  let X := (O.erase i).erase j
  have sub : X ⊆ O := (erase_subset _ _).trans (erase_subset _ _)
  have five : X.card = 5 := by
    unfold X
    rw [card_erase_of_mem hj, card_erase_of_mem hi, size]
  have out : f ∉ X := fun h => hf (sub h)
  have out' : e ∉ insert f X :=
    fun h => (mem_insert.mp h).elim ne (fun h => he.1 (sub h))
  have none (c : C) (hz : (F.ends O c).card = 0) : (F.ends X c).card = 0 := by
    have := F.ends_drop hi c
    have := F.ends_drop hj c
    unfold X
    omega
  have term (c : C) (_ : c ∈ univ) :
      (if F.mate c f ∈ X then (F.ends X c).card else 0) = 0 := by
    split
    · rename_i hit
      apply none c
      apply (full c).resolve_right
      intro used
      have mem : F.mate c f ∈ F.tenMarks O f := mem_image_of_mem _
        (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, used⟩, sub hit⟩)
      rw [marks, mem_insert, mem_singleton] at mem
      exact (mem.elim (mem_erase.mp (mem_erase.mp hit).2).1 (mem_erase.mp hit).1).elim
    rfl
  have base := F.gain out
  rw [sum_eq_zero term, show (F.collisions X).card = 3 from F.weight_drop_two size full hi hj]
    at base
  have extra (c : C) (_ : c ∈ univ) :
      (if F.mate c e ∈ insert f X then (F.ends (insert f X) c).card else 0) ≤
        2 * (if F.mate c f ∈ X then 1 else 0) := by
    split
    · rename_i hit
      have empty := (F.ten_completed nc size full he hf ne zero c).mp (insert_subset_insert f sub hit)
      rw [F.insert_count out, none c empty]
      split <;> decide
    exact Nat.zero_le _
  have bound := sum_le_sum extra
  rw [← mul_sum, ← card_filter] at bound
  have few : (univ.filter fun c => F.mate c f ∈ X).card ≤ X.card :=
    card_le_card_of_injOn _ (fun _ hc => (mem_filter.mp hc).2) (F.colour_mate_inj f).injOn
  have step := F.gain out'
  change (F.collisions (insert e (insert f X))).card ≤ 8
  omega

/-- Separate the deletion of the exterior point from ordinary deletions. -/
private theorem drop_one_sum (he : e ∉ O) :
    (∑ i ∈ O, (F.collisions (insert e (O.erase i))).card) + (F.collisions O).card =
    (O.card+1-4) * (F.collisions (insert e O)).card := by
  have total := F.erase_weight_sum (insert e O)
  rw [sum_insert he, erase_insert he, card_insert_of_notMem he] at total
  rw [← total, Nat.add_comm]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [erase_insert_of_ne (show e ≠ i from fun eq => he (eq.symm ▸ hi))]

private theorem drop_two_sum (he : e ∉ O) (hf : f ∉ O) (ne : e ≠ f) :
    (∑ i ∈ O, (F.collisions (insert e (insert f (O.erase i)))).card) +
      (F.collisions (insert e O)).card + (F.collisions (insert f O)).card =
      (O.card+2-4) * (F.collisions (insert e (insert f O))).card := by
  have out : e ∉ insert f O := by simp [ne, he]
  have total := F.erase_weight_sum (insert e (insert f O))
  rw [sum_insert out, erase_insert out, sum_insert hf, erase_insert_of_ne ne,
    erase_insert hf, card_insert_of_notMem out, card_insert_of_notMem hf] at total
  rw [← total, Nat.add_comm, Nat.add_comm _ (F.collisions (insert e O)).card]
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [erase_insert_of_ne (show e ≠ i from fun eq => he (eq.symm ▸ hi)),
    erase_insert_of_ne (show f ≠ i from fun eq => hf (eq.symm ▸ hi))]

private def tenPair (O : Finset V) (e f i j : V) : ℕ :=
  (F.collisions (insert e (insert f ((O.erase i).erase j)))).card

private def tenSum (O : Finset V) (e f i : V) : ℕ :=
  ∑ j ∈ O.erase i, F.tenPair O e f i j

private theorem row_identity (size : O.card = 7) (he : e ∉ O) (hf : f ∉ O)
    (ne : e ≠ f) (hi : i ∈ O) :
    F.tenSum O e f i + (F.collisions (insert e (O.erase i))).card +
      (F.collisions (insert f (O.erase i))).card =
      4 * (F.collisions (insert e (insert f (O.erase i)))).card := by
  have total := F.drop_two_sum (O := O.erase i)
    (fun h => he (mem_erase.mp h).2) (fun h => hf (mem_erase.mp h).2) ne
  rw [card_erase_of_mem hi, size] at total
  exact total

/-- Each pair is counted in both orders. Summing the row identities
gives 266 + 16m against the lower bound of 42 times seven. -/
private theorem rows_total (nc : Fintype.card C = 15) (size : O.card = 7) (full : F.TenFull O)
    (he : F.TenEmpty O e) (hf : f ∉ O) (ne : e ≠ f)
    (zero : (F.ends O (F.colour e f)).card = 0) :
    (∑ i ∈ O, F.tenSum O e f i) = 266 + 16 * (F.tenRow O f).card := by
  have total := sum_congr rfl fun _ hi => F.row_identity size he.1 hf ne hi
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum] at total
  have a := F.drop_one_sum he.1
  have b := F.drop_one_sum hf
  have c := F.drop_two_sum he.1 hf ne
  have e0 := (F.ten_row_empty full he.1).mpr he
  have we := F.ten_weight_one size full he.1
  have wf := F.ten_weight_one size full hf
  have w := F.ten_weight size full
  have both := F.ten_weight_two nc size full he hf ne zero
  rw [size] at a b c
  omega

variable [Fintype V]

/-- The exterior neighbour of an empty row in a missing colour
has at least three spokes carrying tripled colours. -/
theorem ten_heavy (_nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (strong : F.TenStrong O) (full : F.TenFull O) (he : F.TenEmpty O e)
    (hf : f ∉ O) (ne : e ≠ f) (zero : (F.ends O (F.colour e f)).card = 0) :
    3 ≤ (F.tenRow O f).card := by
  have size := strong.size
  have total := F.rows_total nc size full he hf ne zero
  have low (x) (hx : x ∈ O) (y) (hy : y ∈ O.erase x) : 7 ≤ F.tenPair O e f x y := by
    let X := (O.erase x).erase y
    have sub : X ⊆ O := (erase_subset _ _).trans (erase_subset _ _)
    have out : f ∉ X := fun h => hf (sub h)
    have out' : e ∉ insert f X :=
      fun h => (mem_insert.mp h).elim ne (fun h => he.1 (sub h))
    apply strong.two (insert e (insert f X))
    · rw [card_insert_of_notMem out', card_insert_of_notMem out]
      unfold X
      rw [card_erase_of_mem hy, card_erase_of_mem hx, size]
    refine (card_le_card ?_).trans_eq (card_pair ne)
    intro z hz
    obtain ⟨inside, outside⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp inside with rfl | rest
    · exact mem_insert_self _ _
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr
      ((mem_insert.mp rest).resolve_right fun h => outside (sub h))))
  have base (x) (hx : x ∈ O) : 42 ≤ F.tenSum O e f x := by
    have b := sum_le_sum (low x hx)
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hx, size] at b
    exact b
  have bound := sum_le_sum base
  rw [sum_const, nsmul_eq_mul, size, total] at bound
  by_contra small
  have two : (F.tenRow O f).card = 2 := by omega
  have count : (F.tenMarks O f).card = 2 := by
    rw [tenMarks, card_image_of_injective _ (F.colour_mate_inj f), two]
  -- At a mark the row sum plus 9 + 11 is divisible by four.
  have extra (x) (hx : x ∈ F.tenMarks O f) : 44 ≤ F.tenSum O e f x := by
    have mem := F.marks_sub hx
    have row := F.row_identity size he.1 hf ne mem
    rw [F.empty_drop size full he mem, F.mark_drop size full hf count hx] at row
    have := base x mem
    omega
  obtain ⟨i, j, diff, marks⟩ := card_eq_two.mp count
  have mi : i ∈ F.tenMarks O f := by simp [marks]
  have mj : j ∈ F.tenMarks O f := by simp [marks]
  have hi := F.marks_sub mi
  have hj := mem_erase.mpr ⟨diff.symm, F.marks_sub mj⟩
  have sym (x y) : F.tenPair O e f x y = F.tenPair O e f y x := by
    unfold tenPair
    rw [erase_right_comm]
  rw [two] at total
  exact marked_sum _ size sym low total hi hj (extra i mi) (extra j mj)
    (F.marks_drop nc size full he hf ne zero marks hi hj)

end WildFour.Factorization
