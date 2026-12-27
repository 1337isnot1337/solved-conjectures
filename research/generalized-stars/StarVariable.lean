import StarSteiner

/-!
# Complete links with two possible block sizes

We adapt Lemma 44 of Rachel Kirsch and Jamie Radcliffe, *Many cliques
in bounded-degree hypergraphs* (arXiv:2207.02336). For neighbouring
i-sets, completeness gives one inclusion between their blocks. Applying
the same argument in reverse gives equality even when the sizes may vary.
-/

namespace Stars
open Finset

/-- When each i-link consists of every possible extension in its block of
size k or w, the blocks cover each i-set exactly once and their r-shadow
is precisely the original family. A block of size i records an isolated
i-set and contributes no r-sets. -/
theorem variable_blocks_all {A : Type*} [DecidableEq A] {V : Finset A}
    {E : Finset (Finset A)} {i k r w : ℕ}
    (u : Uniform E r) (sub : ∀ e ∈ E, e ⊆ V) (gap : i+2 ≤ r) (fit : r ≤ k)
    (width : w = i ∨ r ≤ w)
    (localFull : ∀ P : Finset A, P ⊆ V → P.card = i →
      let B := linkBlock E P
      (B.card = k ∨ B.card = w) ∧
        (∀ F : Finset A, F.card = r → P ⊆ F → F ⊆ B → F ∈ E)) :
    ∃ B : Finset (Finset A), (∀ X ∈ B, X ⊆ V) ∧
      (∀ X ∈ B, X.card = k ∨ X.card = w) ∧
      (∀ P : Finset A, P ⊆ V → P.card = i → ∃! X, X ∈ B ∧ P ⊆ X) ∧
      E = B.biUnion (powersetCard r) := by
  have within (P : Finset A) (pv : P ⊆ V) : linkBlock E P ⊆ V := by
    intro x hx
    rcases mem_union.mp hx with xp | xe
    · exact pv xp
    obtain ⟨F, hf, xf⟩ := mem_biUnion.mp xe
    exact sub F (mem_filter.mp hf).1 xf
  have forward (P Q : Finset A) (pv : P ⊆ V) (hp : P.card = i) (hq : Q.card = i)
      (inBlock : Q ⊆ linkBlock E P) (near : (P ∪ Q).card ≤ i+1) :
      linkBlock E P ⊆ linkBlock E Q := by
    obtain ⟨size, full⟩ := localFull P pv hp
    by_cases small : (linkBlock E P).card = i
    · have eq := eq_of_subset_of_card_le inBlock (small.trans hq.symm).le
      rw [← eq]
      exact subset_linkBlock E Q
    intro x hx
    have inside := insert_subset hx (union_subset (subset_linkBlock E P) inBlock)
    have enough : (insert x (P ∪ Q)).card ≤ r := (card_insert_le _ _).trans (by omega)
    obtain ⟨F, through, fx, hf⟩ := exists_subsuperset_card_eq inside enough (by omega)
    have both := (subset_insert _ _).trans through
    have edge := full F hf (subset_union_left.trans both) fx
    exact subset_linkBlock_of_edge edge (subset_union_right.trans both) (through (mem_insert_self ..))
  let B := (powersetCard i V).image (linkBlock E)
  have contained (X : Finset A) (hx : X ∈ B) : X ⊆ V := by
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hx
    exact within P (mem_powersetCard.mp hp).1
  have same (X : Finset A) (hx : X ∈ B) (P : Finset A) (px : P ⊆ X)
      (hp : P.card = i) : linkBlock E P = X := by
    have xv := contained X hx
    obtain ⟨Q, hq, start⟩ := mem_image.mp hx
    have step (R S : Finset A) (rx : R ⊆ X) (hr : R.card = i) (sx : S ⊆ X)
        (hs : S.card = i) (_ : True) (eq : linkBlock E R = X) (near : (R ∪ S).card ≤ i+1) :
        linkBlock E S = X := by
      have rs := forward R S (rx.trans xv) hr hs (by rwa [eq]) near
      have sr := forward S R (sx.trans xv) hs hr ((subset_linkBlock E R).trans rs)
        (by rwa [union_comm])
      exact (Subset.antisymm sr rs).trans eq
    rcases exchange_walk (fun _ => True) (linkBlock E) (by rw [← start]; exact subset_linkBlock E Q)
        (mem_powersetCard.mp hq).2 start step with all | ⟨_, _, _, bad, _⟩
    · exact (all P px hp).2
    exact (bad trivial).elim
  have mem (P : Finset A) (pv : P ⊆ V) (hp : P.card = i) : linkBlock E P ∈ B :=
    mem_image.mpr ⟨P, mem_powersetCard.mpr ⟨pv, hp⟩, rfl⟩
  refine ⟨B, contained, ?_, ?_, ?_⟩
  · intro X hx
    obtain ⟨P, h, rfl⟩ := mem_image.mp hx
    obtain ⟨pv, hp⟩ := mem_powersetCard.mp h
    exact (localFull P pv hp).1
  · intro P pv hp
    refine ⟨linkBlock E P, ⟨mem P pv hp, subset_linkBlock E P⟩, ?_⟩
    exact fun X h => (same X h.1 P h.2 hp).symm
  ext F
  constructor
  · intro he
    have size := u F he
    obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
    exact mem_biUnion.mpr ⟨_, mem P (pf.trans (sub F he)) hp,
      mem_powersetCard.mpr ⟨subset_linkBlock_of_edge he pf, size⟩⟩
  intro he
  obtain ⟨X, hx, hf⟩ := mem_biUnion.mp he
  obtain ⟨fx, size⟩ := mem_powersetCard.mp hf
  obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
  have px := pf.trans fx
  exact (localFull P (px.trans (contained X hx)) hp).2 F size pf (by rwa [same X hx P px hp])

end Stars
