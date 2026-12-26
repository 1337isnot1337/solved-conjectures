import WildSevenRows

/-!
# Pivots outside an ordinary seven-set

A pivot attains the minimum extension weight for its role. We count
actual centres, so their stars have the actual joining edges of the
factorization. The finite searches may relax consistency of those joins.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] (F : Factorization V C)
  {O B : Finset V} {b : ℕ}

/-- Exterior centres whose eight-set weight exceeds the lower bound
by j. For the two searches, b is 16 or 18 and the bound for
an exceptional centre is always 15. -/
def centres (O B : Finset V) (b j : ℕ) : Finset V :=
  Bᶜ.filter fun x => (F.collisions (insert x B)).card = (if x ∈ O then b else 15) + j

omit [Fintype V] in
private theorem centre_lower (row : F.WeightRow O 8 b 15 13) (sub : B ⊆ O)
    (sz : B.card = 7) {x : V} (hx : x ∉ B) :
    (if x ∈ O then b else 15) ≤ (F.collisions (insert x B)).card := by
  have bound := row (insert x B) (by rw [card_insert_of_notMem hx, sz])
  split
  · rename_i h
    rw [insert_sdiff_of_mem _ h, sdiff_eq_empty_iff_subset.mpr sub, card_empty] at bound
    exact bound (by decide)
  · rename_i h
    rw [insert_sdiff_of_notMem _ h, sdiff_eq_empty_iff_subset.mpr sub,
      insert_empty_eq, card_singleton] at bound
    exact bound (by decide)

/-- Charge one unit above the lower bound everywhere. A pivot cancels
that charge. Within X, every centre outside levels zero and one
contributes at least one additional unit. -/
private theorem centre_budget (nv : Fintype.card V = 16) (size : O.card = 10)
    (row : F.WeightRow O 8 b 15 13) (sub : B ⊆ O) (sz : B.card = 7) (X : Finset V) :
    3 * (b + 1) + 6 * 16 + (Bᶜ ∩ X).card ≤
      105 + 5 * (F.collisions B).card + (F.centres O B b 0).card +
        (F.centres O B b 0 ∩ X).card + (F.centres O B b 1 ∩ X).card := by
  let w (x : V) := (F.collisions (insert x B)).card
  let a (x : V) := if x ∈ O then b else 15
  have step (x : V) (hx : x ∈ Bᶜ) :
      (if x ∈ O then b + 1 else 16) + (if x ∈ X then 1 else 0) ≤
        w x + (if w x = a x + 0 then 1 else 0) +
        (if w x = a x + 0 ∧ x ∈ X then 1 else 0) +
        (if w x = a x + 1 ∧ x ∈ X then 1 else 0) := by
    have lo : a x ≤ w x := F.centre_lower row sub sz (mem_compl.mp hx)
    have next : (if x ∈ O then b + 1 else 16) = a x + 1 := by
      unfold a
      split <;> rfl
    rw [next]
    by_cases h : x ∈ X <;> simp [h] <;> split_ifs <;> omega
  have total := sum_le_sum step
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    exterior_roles nv size sub, sz, ← card_filter, filter_mem_eq_inter,
    ← card_filter, ← card_filter, ← card_filter] at total
  unfold w a at total
  rw [F.extension_seven_sum nv sz] at total
  unfold centres
  rw [← filter_filter, filter_mem_eq_inter, ← filter_filter, filter_mem_eq_inter] at total
  exact total

/-- In a base of weight eight, take all pivots and count the two
roles separately at the next level. The last two bounds are written
without subtraction to include nonpositive requirements. -/
def EightPivots (O B : Finset V) : Prop :=
  let P := F.centres O B 16 0
  let Q := F.centres O B 16 1
  2 ≤ P.card ∧ (P ∩ O).card ≤ 3 ∧ (P ∩ Oᶜ).card ≤ 6 ∧
    5 ≤ P.card + (P ∩ O).card + (Q ∩ O).card ∧
    8 ≤ P.card + (P ∩ Oᶜ).card + (Q ∩ Oᶜ).card

omit [Fintype C] in
private theorem exterior_ordinary (sub : B ⊆ O) (size : O.card = 10) (sz : B.card = 7) :
    (Bᶜ ∩ O).card = 3 := by
  have eq : Bᶜ ∩ O = O \ B := by ext x; simp [and_comm]
  rw [eq, card_sdiff_of_subset sub, sz, size]

theorem eight_pivots (nv : Fintype.card V = 16) (size : O.card = 10)
    (row : F.WeightRow O 8 16 15 13) (sub : B ⊆ O) (sz : B.card = 7)
    (weight : (F.collisions B).card = 8) : F.EightPivots O B := by
  have lo := F.centre_budget nv size row sub sz ∅
  have ordinary := F.centre_budget nv size row sub sz O
  have exceptional := F.centre_budget nv size row sub sz Oᶜ
  have card := exterior_ordinary sub size sz
  have exc : Oᶜ.card = 6 := by rw [card_compl, nv, size]
  have ordBound : (F.centres O B 16 0 ∩ O).card ≤ (Bᶜ ∩ O).card :=
    card_le_card (inter_subset_inter (filter_subset _ _) (Subset.refl _))
  have excBound : (F.centres O B 16 0 ∩ Oᶜ).card ≤ Oᶜ.card := card_le_card inter_subset_right
  simp only [inter_empty, card_empty] at lo
  rw [inter_eq_right.mpr (compl_subset_compl.mpr sub)] at exceptional
  unfold EightPivots
  omega

/-- The three alternatives for a triangle of pivots in the final
search. Its additional ordinary centre, when needed, has extension
weight nineteen and thus contributes ten new collisions. -/
def NinePivots (O B : Finset V) : Prop :=
  let P := F.centres O B 18 0
  ∃ T ⊆ P, T.card = 3 ∧
    (T ⊆ O ∨ (P \ T).Nonempty ∨ ∃ x ∈ O \ B, x ∉ T ∧ (F.collisions (insert x B)).card = 19)

theorem nine_pivots (nv : Fintype.card V = 16) (size : O.card = 10)
    (row : F.WeightRow O 8 18 15 13) (sub : B ⊆ O) (sz : B.card = 7)
    (weight : (F.collisions B).card = 9) : F.NinePivots O B := by
  have lo := F.centre_budget nv size row sub sz ∅
  have ordinary := F.centre_budget nv size row sub sz O
  simp only [inter_empty, card_empty] at lo
  rw [exterior_ordinary sub size sz] at ordinary
  have enough : 3 ≤ (F.centres O B 18 0).card := by omega
  obtain ⟨T, inc, count⟩ := exists_subset_card_eq enough
  refine ⟨T, inc, count, ?_⟩
  by_cases allOrd : T ⊆ O
  · exact Or.inl allOrd
  by_cases allPivots : F.centres O B 18 0 ⊆ T
  · have eq := Subset.antisymm allPivots inc
    rw [eq] at ordinary
    have few : (T ∩ O).card < 3 := by
      by_contra many
      have h : T ∩ O = T := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact allOrd (inter_eq_left.mp h)
    obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (F.centres O B 18 1 ∩ O).card by omega)
    obtain ⟨hnext, hxO⟩ := mem_inter.mp hx
    obtain ⟨outer, value⟩ := mem_filter.mp hnext
    rw [ite_eq_left hxO] at value
    refine Or.inr (Or.inr ⟨x, mem_sdiff.mpr ⟨hxO, mem_compl.mp outer⟩, ?_, value⟩)
    intro hxT
    have pivot := (mem_filter.mp (inc hxT)).2
    rw [ite_eq_left hxO] at pivot
    omega
  exact Or.inr (Or.inl (sdiff_nonempty.mpr allPivots))

end WildFour.Factorization
