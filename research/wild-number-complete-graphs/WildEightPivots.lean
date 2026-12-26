import WildEightOne

/-!
# Pivots and the spoke rule on nine designated vertices

Level zero consists of the pivots. Level one consists of centres whose
eight-set weight exceeds the lower bound for their role by one. We
bound the number outside both levels and use the injectivity of the
mate map at a fixed base position to find a level-one spoke.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C]
  (F : Factorization V C) {O B : Finset V} {w : ℕ}

/-- The first bound gives at least one pivot at weight eight. The second
bounds the number of centres available at level one. After choosing all
pivots and any further centres, D is a set of still unfilled colours at
a fixed position. Extra restrictions may exclude the centres in bad. -/
def NineSpokes (O B : Finset V) (w : ℕ) : Prop :=
  let P := F.centres O B (2*w) 0
  let Q := F.centres O B (2*w) 1
  9 ≤ P.card + w ∧ 18 ≤ 2*P.card + w + Q.card ∧
    ∀ U ⊆ Bᶜ, P ⊆ U → ∀ i ∈ B, ∀ bad : Finset V, ∀ D : Finset C,
      (∀ c ∈ D, F.mate c i ∈ Bᶜ \ U) →
      P.card + w + bad.card < D.card + 9 →
      ∃ c ∈ D, F.mate c i ∈ Q \ bad

omit [Fintype V] in
private theorem nine_centre_lower (row : F.WeightRow O 8 (2*w) 15 13) (sub : B ⊆ O)
    (sz : B.card = 7) {x : V} (hx : x ∉ B) :
    (if x ∈ O then 2*w else 15) ≤ (F.collisions (insert x B)).card := by
  have bound := row (insert x B) (by rw [card_insert_of_notMem hx, sz])
  split
  · rename_i h
    rw [insert_sdiff_of_mem _ h, sdiff_eq_empty_iff_subset.mpr sub, card_empty] at bound
    exact bound (by decide)
  · rename_i h
    rw [insert_sdiff_of_notMem _ h, sdiff_eq_empty_iff_subset.mpr sub,
      insert_empty_eq, card_singleton] at bound
    exact bound (by decide)

/-- R contains all exterior centres above level one. -/
theorem nine_spokes (nv : Fintype.card V = 16) (size : O.card = 9)
    (row : F.WeightRow O 8 (2*w) 15 13) (sub : B ⊆ O) (sz : B.card = 7)
    (wt : (F.collisions B).card = w) : F.NineSpokes O B w := by
  let P := F.centres O B (2*w) 0
  let Q := F.centres O B (2*w) 1
  let R := Bᶜ \ (P ∪ Q)
  have step (x : V) (hx : x ∈ Bᶜ) :
      (if x ∈ O then 2*w+1 else 16) + (if x ∈ R then 1 else 0) ≤
        (F.collisions (insert x B)).card + (if x ∈ P then 1 else 0) := by
    have out := mem_compl.mp hx
    have lo := F.nine_centre_lower row sub sz out
    by_cases ho : x ∈ O <;>
      simp [R, P, Q, centres, out, ho] at lo ⊢ <;> split_ifs <;> omega
  have total := sum_le_sum step
  have incP : P ⊆ Bᶜ := filter_subset _ _
  have incR : R ⊆ Bᶜ := sdiff_subset
  rw [sum_add_distrib, sum_add_distrib, nine_exterior_roles nv size sub, sz,
    ← card_filter, filter_mem_eq_inter, inter_eq_right.mpr incR,
    F.extension_seven_sum nv sz, wt, ← card_filter, filter_mem_eq_inter,
    inter_eq_right.mpr incP] at total
  have budget : 9 + R.card ≤ P.card + w := by omega
  have cover : Bᶜ ⊆ R ∪ (P ∪ Q) := by
    intro x hx
    by_cases h : x ∈ P ∪ Q
    · exact mem_union_right _ h
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
  have bound := (card_le_card cover).trans (card_union_le R (P ∪ Q))
  rw [card_compl, nv, sz] at bound
  have pair := card_union_le P Q
  change 9 ≤ P.card + w ∧ 18 ≤ 2*P.card + w + Q.card ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro U _ hp i _ bad D slots many
  by_contra none
  have few : D.card ≤ (R ∪ bad).card := by
    apply card_le_card_of_injOn (fun c => F.mate c i) _ (F.colour_mate_inj i).injOn
    intro c hc
    obtain ⟨out, unused⟩ := mem_sdiff.mp (slots c hc)
    by_cases blocked : F.mate c i ∈ bad
    · exact mem_union_right _ blocked
    have notNext : F.mate c i ∉ Q :=
      fun q => none ⟨c,hc,mem_sdiff.mpr ⟨q,blocked⟩⟩
    exact mem_union_left _ (mem_sdiff.mpr ⟨out,
      fun h => (mem_union.mp h).elim (fun p => unused (hp p)) notNext⟩)
  have := few.trans (card_union_le R bad)
  change P.card + w + bad.card < D.card + 9 at many
  omega

omit [Fintype C] in
/-- The remaining role counts after any partial choice of centres. -/
theorem nine_remaining_roles (nv : Fintype.card V = 16) (size : O.card = 9)
    (sub : B ⊆ O) (sz : B.card = 7) {U : Finset V} (outside : U ⊆ Bᶜ) :
    ((Bᶜ ∩ O) \ U).card = 2 - (U ∩ O).card ∧
      (Oᶜ \ U).card = 7 - (U ∩ Oᶜ).card := by
  have ordinary : (Bᶜ ∩ O).card = 2 := by
    have eq : Bᶜ ∩ O = O \ B := by ext x; simp [and_comm]
    rw [eq, card_sdiff_of_subset sub, sz, size]
  have eq : U ∩ (Bᶜ ∩ O) = U ∩ O := by
    rw [← inter_assoc, inter_eq_left.mpr outside]
  rw [card_sdiff, eq, ordinary, card_sdiff, card_compl, nv, size]
  exact ⟨rfl, rfl⟩

/-- To require both a particular role and zero excess at a fixed tight
six-set, allow for all unchosen centres of the wrong role and all units
of excess still available. -/
theorem nine_filtered_spoke (spokes : F.NineSpokes O B w)
    {U wrong : Finset V} {D : Finset C} {i : V}
    (sub : U ⊆ Bᶜ) (pivots : F.centres O B (2*w) 0 ⊆ U) (hi : i ∈ B)
    (slots : ∀ c ∈ D, F.mate c i ∈ Bᶜ \ U)
    (debit : V → ℕ) (total : (∑ x ∈ Bᶜ, debit x) ≤ 2)
    (many : (F.centres O B (2*w) 0).card + w + (wrong \ U).card +
      (2 - ∑ x ∈ U, debit x) < D.card + 9) :
    ∃ c ∈ D, F.mate c i ∈ F.centres O B (2*w) 1 ∧
      F.mate c i ∉ wrong ∧ debit (F.mate c i) = 0 := by
  let positive := (Bᶜ \ U).filter fun x => 0 < debit x
  have count : positive.card ≤ ∑ x ∈ Bᶜ \ U, debit x := by
    unfold positive
    rw [card_filter]
    exact sum_le_sum fun x _ => by split <;> omega
  have budget := sum_sdiff sub (f := debit)
  let bad := (wrong \ U) ∪ positive
  have small : bad.card ≤ (wrong \ U).card + positive.card := card_union_le _ _
  obtain ⟨c, hc, ok⟩ := spokes.2.2 U sub pivots i hi bad D slots (by omega)
  obtain ⟨next, good⟩ := mem_sdiff.mp ok
  have out := slots c hc
  refine ⟨c, hc, next, fun h => good (mem_union_left _ (mem_sdiff.mpr
    ⟨h, (mem_sdiff.mp out).2⟩)), ?_⟩
  by_contra nonzero
  exact good (mem_union_right _ (mem_filter.mpr ⟨out, Nat.pos_of_ne_zero nonzero⟩))

end WildFour.Factorization
