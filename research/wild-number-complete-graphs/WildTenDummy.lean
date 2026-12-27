import WildTenFour
import WildTenRows

/-!
# The graph on seven ordinary columns and one dummy

Remove an independent triple containing the dummy. The two rows
together with the five remaining columns use each colour once or
twice, so their weight is six. This contradicts the lower bound of
seven for sets with two exceptions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)
    {O X Z : Finset V} {e f : V}

/-- A colour with three edges in O has one or two edges on five
columns. It has just one if both omitted columns have mates there. -/
private theorem ten_internal (size : O.card = 7) (sub : X ⊆ O) (five : X.card = 5)
    {c : C} (six : (F.ends O c).card = 6) :
    (2 ≤ (F.ends X c).card ∧ (F.ends X c).card ≤ 4) ∧
    ((∀ x ∈ O \ X, F.mate c x ∈ X) → (F.ends X c).card = 2) := by
  have two : (O \ X).card = 2 := by rw [card_sdiff_of_subset sub, size, five]
  obtain ⟨x, y, ne, pair⟩ := card_eq_two.mp two
  have hx : x ∈ O \ X := by rw [pair]; simp
  have hy : y ∈ O \ X := by rw [pair]; simp
  have out : x ∉ insert y X := fun h =>
    (mem_insert.mp h).elim ne (mem_sdiff.mp hx).2
  have eq : insert x (insert y X) = O := by
    simpa only [pair, insert_union, singleton_union] using sdiff_union_of_subset sub
  rw [← eq, F.insert_count out, F.insert_count (mem_sdiff.mp hy).2] at six
  have upper : (F.ends X c).card ≤ X.card := card_le_card (filter_subset _ _)
  have even := F.endpoints_even X c
  refine ⟨by split_ifs at six <;> omega, ?_⟩
  intro mates
  rw [ite_eq_left (mates y hy), ite_eq_left (mem_insert_of_mem (mates x hx))] at six
  omega

variable [Fintype C]

/-- Permutation avoidance supplies every missing colour on the two
rows. Matching avoidance leaves only one edge of the colour of ef
among the five retained columns. -/
private theorem ten_dummy_weight (nc : Fintype.card C = 15) (size : O.card = 7)
    (full : F.TenFull O) (he : F.TenEmpty O e) (hf : F.TenEmpty O f) (ef : e ≠ f)
    (sub : X ⊆ O) (five : X.card = 5)
    (used : ∀ c, (F.ends O c).card = 0 → F.mate c e ∈ X ∨ F.mate c f ∈ X)
    (mates : ∀ x ∈ O \ X, F.mate (F.colour e f) x ∈ X) :
    ∃ B : Finset V, B.card = 7 ∧ (B \ O).card = 2 ∧ (F.collisions B).card = 6 := by
  let B := insert e (insert f X)
  have outF : f ∉ X := fun h => hf.1 (sub h)
  have outE : e ∉ insert f X :=
    fun h => (mem_insert.mp h).elim ef (fun hx => he.1 (sub hx))
  have seven : B.card = 7 := by
    unfold B
    rw [card_insert_of_notMem outE, card_insert_of_notMem outF, five]
  refine ⟨B, seven, ?_, ?_⟩
  · unfold B
    rw [insert_sdiff_of_notMem _ he.1, insert_sdiff_of_notMem _ hf.1,
      sdiff_eq_empty_iff_subset.mpr sub]
    exact card_pair ef
  have counts (c : C) : 2 ≤ (F.ends B c).card ∧ (F.ends B c).card ≤ 4 := by
    unfold B
    rw [F.insert_count outE, F.insert_count outF]
    rcases full c with zero | six
    · have inc : F.ends X c ⊆ F.ends O c := fun _ hx =>
        mem_filter.mpr ⟨sub (mem_filter.mp hx).1, sub (mem_filter.mp hx).2⟩
      have := card_le_card inc
      rcases used c zero with h | h
      · rw [ite_eq_left (mem_insert_of_mem h)]
        split <;> omega
      rw [ite_eq_left h]
      split <;> omega
    have miss (g : V) (hg : F.TenEmpty O g) : F.mate c g ∉ X := by
      intro h
      have bad := hg.2 _ (sub h)
      rw [F.mate_colour] at bad
      omega
    obtain ⟨bounds, sharp⟩ := F.ten_internal size sub five six
    rw [ite_eq_right (miss f hf)]
    split
    · rename_i hit
      have eq := (F.edge c e f ef).mpr ((mem_insert.mp hit).resolve_right (miss e he))
      have two := sharp (eq ▸ mates)
      omega
    omega
  have all : F.missing B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    exact (counts c).1.not_gt (by rw [(mem_filter.mp hc).2]; decide)
  have few : F.triples B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    exact (counts c).2.not_gt (by rw [(mem_filter.mp hc).2]; decide)
  obtain ⟨edges, weight⟩ := F.seven_counts nc seven
  rw [all, few, card_empty] at edges
  rw [few, card_empty] at weight
  omega

variable [Fintype V]

/-- Four empty rows cannot coexist with the lower bounds when all
ordinary colours have multiplicity zero or three. -/
theorem ten_rows_impossible (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (strong : F.TenStrong O) (full : F.TenFull O)
    (size : Z.card = 4) (empty : ∀ e ∈ Z, F.TenEmpty O e) : False := by
  obtain ⟨L, p, read, corr⟩ := F.ten_rows nv nc strong full empty
  have cols : Fintype.card (Option ↥O) = 8 := by
    rw [Fintype.card_option, Fintype.card_coe, strong.size]
  have nrows : Fintype.card ↥Z = 4 := by rw [Fintype.card_coe, size]
  obtain ⟨e, f, ne, I, three, dummy, avoid⟩ := L.independent_four cols nrows none
  obtain ⟨_, perm, matching⟩ := corr e f ne
  have he := empty e.val e.property
  have hf := empty f.val f.property
  have ef : e.val ≠ f.val := fun h => ne (Subtype.ext h)
  -- Project the two ordinary members of the triple back into O.
  let D := I.eraseNone.image Subtype.val
  have inc : D ⊆ O := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact y.property
  let X := O \ D
  have sub : X ⊆ O := sdiff_subset
  have five : X.card = 5 := by
    unfold X
    rw [card_sdiff_of_subset inc, strong.size]
    unfold D
    rw [card_image_of_injective _ Subtype.val_injective, card_eraseNone_of_mem dummy, three]
  have kept (z : Option ↥O) (hz : z ∉ I) : ∃ x : ↥O, z = some x ∧ x.val ∈ X := by
    cases z with
    | none => exact (hz dummy).elim
    | some x =>
      refine ⟨x, rfl, mem_sdiff.mpr ⟨x.property, ?_⟩⟩
      intro gone
      obtain ⟨y, hy, eq⟩ := mem_image.mp gone
      exact hz (Subtype.val_injective eq ▸ mem_eraseNone.mp hy)
  -- A missing colour lost at f is retained at e, even when f puts it at none.
  have used (c : C) (zero : (F.ends O c).card = 0) :
      F.mate c e.val ∈ X ∨ F.mate c f.val ∈ X := by
    let d : ↥(F.missing O) := ⟨c, mem_filter.mpr ⟨mem_univ _, zero⟩⟩
    have edge (g : ↥Z) (z : Option ↥O) (hz : z ∉ I) (eq : p g z = d) :
        F.mate c g.val ∈ X := by
      obtain ⟨x, rfl, hx⟩ := kept z hz
      have diff : g.val ≠ x.val := fun h => (empty _ g.property).1 (h.symm ▸ x.property)
      have col : F.colour g.val x.val = c := (read g x).symm.trans (congrArg Subtype.val eq)
      rwa [(F.edge _ _ _ diff).mp col]
    obtain ⟨z, hz⟩ := (p f).surjective d
    by_cases h : z ∈ I
    · exact Or.inl (edge e _ (avoid z h).1 ((perm z).trans hz))
    exact Or.inr (edge f z h hz)
  -- Neither omitted ordinary column pairs with the dummy or the other omission.
  have mates (x : V) (hx : x ∈ O \ X) : F.mate (F.colour e.val f.val) x ∈ X := by
    unfold X at hx
    rw [Finset.sdiff_sdiff_eq_self inc] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    obtain ⟨z, eq, hz⟩ := kept _ (avoid _ (mem_eraseNone.mp hy)).2
    rwa [(matching y z).mp eq]
  obtain ⟨B, seven, two, six⟩ := F.ten_dummy_weight nc strong.size full he hf ef sub five used mates
  have := strong.two B seven two.le
  omega

end WildFour.Factorization
