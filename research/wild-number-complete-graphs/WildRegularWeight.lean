import WildRegularDefs

/-!
# An independent triple gives weight six

Keep five columns after deleting the independent triple, then add the
two rows. Every crossing colour occurs at least once by avoidance of
the relative permutation. Each internal colour already occurs among
the five columns. The only one repeated by the row pair has just one
edge among the columns by matching avoidance. Thus every colour occurs
once or twice, giving exactly six collisions.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C) {O X : Finset V}

/-- An internal matching on eight vertices has one or two edges on
any five. If the three omitted vertices are independent it has one. -/
private theorem internal_five (size : O.card = 8) (sub : X ⊆ O) (five : X.card = 5)
    (c : C) (inside : ∀ x ∈ O, F.mate c x ∈ O) :
    (2 ≤ (F.ends X c).card ∧ (F.ends X c).card ≤ 4) ∧
    ((∀ x ∈ O \ X, F.mate c x ∈ X) → (F.ends X c).card = 2) := by
  have rest := card_sdiff_of_subset sub
  have inc : F.ends X c ⊆ X := filter_subset _ _
  have total := card_sdiff_add_card_eq_card inc
  have upper : (X \ F.ends X c).card ≤ (O \ X).card := by
    apply card_le_card_of_injOn (F.mate c) _ (F.mate_inj c).injOn
    intro x hx
    obtain ⟨hx, out⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨inside x (sub hx), fun h => out (mem_filter.mpr ⟨hx, h⟩)⟩
  have even := F.endpoints_even X c
  refine ⟨by omega, ?_⟩
  intro independent
  have lower : (O \ X).card ≤ (X \ F.ends X c).card := by
    apply card_le_card_of_injOn (F.mate c) _ (F.mate_inj c).injOn
    intro x hx
    refine mem_sdiff.mpr ⟨independent x hx, ?_⟩
    intro h
    have wrong := (mem_filter.mp h).2
    rw [F.invol] at wrong
    exact (mem_sdiff.mp hx).2 wrong
  omega

variable [Fintype V] [Fintype C]

/-- The two rows together with the five columns outside an independent
triple give a seven-set of weight six. -/
theorem regular_weight (nv : Fintype.card V = 16) (nc : Fintype.card C = 15)
    (size : O.card = 8) (reg : (F.mixedTeam O).card = 0)
    {L : LatinPairs ↥O ↥(Oᶜ)} {e f : ↥(Oᶜ)} (ne : e ≠ f)
    (corr : ∀ x, F.colour e.val (L.P e f x).val = F.colour f.val x.val ∧
      (L.M e f x).val = F.mate (F.colour e.val f.val) x.val)
    {I : Finset ↥O} (three : I.card = 3) (avoid : Avoids (L.P e f) (L.M e f) I) :
    (F.collisions (insert e.val (insert f.val (O \ I.image Subtype.val)))).card = 6 := by
  let X := O \ I.image Subtype.val
  let B := insert e.val (insert f.val X)
  have sub : X ⊆ O := sdiff_subset
  have inc : I.image Subtype.val ⊆ O := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    exact x.property
  have five : X.card = 5 := by
    unfold X
    rw [card_sdiff_of_subset inc, card_image_of_injective _ Subtype.val_injective, three, size]
  have kept (x : ↥O) (out : x ∉ I) : x.val ∈ X := by
    refine mem_sdiff.mpr ⟨x.property, ?_⟩
    intro h
    obtain ⟨y, hy, eq⟩ := mem_image.mp h
    exact out (Subtype.val_injective eq ▸ hy)
  have ef : e.val ≠ f.val := fun eq => ne (Subtype.ext eq)
  have he : e.val ∉ O := mem_compl.mp e.property
  have hf : f.val ∉ O := mem_compl.mp f.property
  have outF : f.val ∉ X := fun h => hf (sub h)
  have outE : e.val ∉ insert f.val X := fun h =>
    (mem_insert.mp h).elim ef (fun hx => he (sub hx))
  have seven : B.card = 7 := by
    unfold B
    rw [card_insert_of_notMem outE, card_insert_of_notMem outF, five]
  have counts (c : C) : 2 ≤ (F.ends B c).card ∧ (F.ends B c).card ≤ 4 := by
    unfold B
    rw [F.insert_count outE, F.insert_count outF]
    by_cases cross : (F.ends O c).card = 0
    · have zero : (F.ends X c).card = 0 := by
        have h : F.ends X c ⊆ F.ends O c := fun _ hx =>
          mem_filter.mpr ⟨sub (mem_filter.mp hx).1, sub (mem_filter.mp hx).2⟩
        have := card_le_card h
        omega
      have ord : F.mate c f.val ∈ O := by
        apply notMem_compl.mp
        intro bad
        have pos : 0 < (F.ends Oᶜ c).card :=
          card_pos.mpr ⟨f.val, mem_filter.mpr ⟨f.property, bad⟩⟩
        rw [F.team_ends_compl nv size, cross] at pos
        omega
      let x : ↥O := ⟨F.mate c f.val, ord⟩
      by_cases hx : x ∈ I
      · have eq : F.mate c e.val = (L.P e f x).val := by
          apply (F.edge c e.val (L.P e f x).val
            (fun h => he (h.symm ▸ (L.P e f x).property))).mp
          rw [(corr x).1]
          exact (F.edge c f.val x.val (fun h => hf (h.symm ▸ x.property))).mpr rfl
        have h : F.mate c e.val ∈ insert f.val X :=
          mem_insert_of_mem (eq.symm ▸ kept _ (avoid x hx).1)
        rw [ite_eq_left h]
        split <;> omega
      have h : F.mate c f.val ∈ X := kept x hx
      rw [ite_eq_left h]
      split <;> omega
    have full : (F.ends O c).card = 8 := by
      by_contra bad
      have h := F.mem_mixedTeam.mpr ⟨cross, bad⟩
      rw [card_eq_zero.mp reg] at h
      exact notMem_empty _ h
    have inside (x : V) (hx : x ∈ O) : F.mate c x ∈ O := by
      have eq : F.ends O c = O :=
        eq_of_subset_of_card_le (filter_subset _ _) (by rw [size, full])
      exact (mem_filter.mp (show x ∈ F.ends O c by rwa [eq])).2
    have outside (y : V) (hy : y ∉ O) : F.mate c y ∉ X := by
      intro h
      have bad := inside _ (sub h)
      rw [F.invol] at bad
      exact hy bad
    obtain ⟨bounds, sharp⟩ := F.internal_five size sub five c inside
    rw [ite_eq_right (outside _ hf)]
    split
    · rename_i hit
      have eq := (F.edge c _ _ ef).mpr ((mem_insert.mp hit).resolve_right (outside _ he))
      have two : (F.ends X c).card = 2 := by
        apply sharp
        unfold X
        rw [Finset.sdiff_sdiff_eq_self inc]
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        rw [← eq, ← (corr x).2]
        exact kept _ (avoid x hx).2
      omega
    omega
  have used : F.missing B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    exact (counts c).1.not_gt (by rw [(mem_filter.mp hc).2]; decide)
  have few : F.triples B = ∅ := by
    apply eq_empty_of_forall_notMem
    intro c hc
    exact (counts c).2.not_gt (by rw [(mem_filter.mp hc).2]; decide)
  obtain ⟨edges, weight⟩ := F.seven_counts nc seven
  rw [used, few, card_empty] at edges
  rw [few, card_empty] at weight
  change (F.collisions B).card = 6
  omega

end WildFour.Factorization
