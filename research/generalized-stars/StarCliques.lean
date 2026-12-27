import StarStability

/-!
# Cliques of a hypergraph with bounded codegrees

Application to Problem 2(a) of Kirsch and Radcliffe (arXiv:2207.02336v2).
Let H be (i+1)-uniform. A vertex in the support of the i-link of the
r-cliques of H extends that i-set to an edge of H. The link results
therefore apply to the cliques. Incidence counting then transfers the
conclusion back to the edges of H.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] [Fintype A]
    {H B : Finset (Finset A)} {P : Finset A} {i r t : ℕ}

/-- The r-sets whose every (i+1)-subset is an edge of H. -/
def cliques (H : Finset (Finset A)) (i r : ℕ) : Finset (Finset A) :=
  (powersetCard r univ).filter fun X => powersetCard (i+1) X ⊆ H

theorem cliques_uniform (H : Finset (Finset A)) (i r : ℕ) :
    Uniform (cliques H i r) r :=
  fun _ hx => (mem_powersetCard.mp (mem_filter.mp hx).1).2

/-- Inserting a vertex outside P into P gives an injection from the link
support of the clique family to the edges of H containing P. -/
theorem clique_support (H : Finset (Finset A)) (r : ℕ) (hp : P.card = i) :
    ((((cliques H i r).filter fun F => P ⊆ F).biUnion id) \ P).card ≤ linkDegree H P := by
  apply card_le_card_of_injOn (fun x => insert x P)
  · intro x hx
    obtain ⟨mem, out⟩ := mem_sdiff.mp hx
    obtain ⟨F, hf, xf⟩ := mem_biUnion.mp mem
    obtain ⟨cl, pf⟩ := mem_filter.mp hf
    exact mem_filter.mpr ⟨(mem_filter.mp cl).2 (mem_powersetCard.mpr
      ⟨insert_subset xf pf, by rw [card_insert_of_notMem out, hp]⟩), subset_insert _ _⟩
  intro x hx y _ eq
  change insert x P = insert y P at eq
  have mem : x ∈ insert y P := eq ▸ mem_insert_self x P
  exact (mem_insert.mp mem).resolve_right (mem_sdiff.mp hx).2

theorem cliques_short (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (r : ℕ) : ShortLinks (cliques H i r) i t :=
  fun P hp => (clique_support H r hp).trans (degree P hp)

private theorem incidence_count (u : Uniform H r)
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t) :
    H.card * r.choose i ≤ (Fintype.card A).choose i * t := by
  rw [← sum_linkDegree u i]
  refine (sum_le_card_nsmul _ _ t (fun P hp => degree P (mem_powersetCard.mp hp).2)).trans ?_
  simp

/-- Count the cliques by their i-subsets. -/
theorem clique_bound (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (r : ℕ) :
    (cliques H i r).card * r.choose i ≤ (Fintype.card A).choose i * t.choose (r-i) :=
  incidence_count (cliques_uniform H i r) fun _ hp =>
    (cliques_short degree r).degree_le (cliques_uniform H i r) hp

/-- If the r-subsets of each block are cliques, then the entire (i+1)-shadow
belongs to H, since every (i+1)-set in a block extends to an r-set there. -/
theorem clique_shadow_iff {k : ℕ} (u : Uniform B k) (hi : i < r) (fit : r ≤ k) :
    B.biUnion (powersetCard r) ⊆ cliques H i r ↔ B.biUnion (powersetCard (i+1)) ⊆ H := by
  constructor
  · intro sub X hx
    obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp hx
    obtain ⟨xy, size⟩ := mem_powersetCard.mp mem
    obtain ⟨F, xf, fy, rf⟩ := exists_subsuperset_card_eq xy (size.trans_le hi)
      (fit.trans_eq (u Y hy).symm)
    have h := sub (mem_biUnion.mpr ⟨Y, hy, mem_powersetCard.mpr ⟨fy, rf⟩⟩)
    exact (mem_filter.mp h).2 (mem_powersetCard.mpr ⟨xf, size⟩)
  intro sub F hf
  obtain ⟨Y, hy, mem⟩ := mem_biUnion.mp hf
  obtain ⟨fy, size⟩ := mem_powersetCard.mp mem
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, size⟩, ?_⟩
  exact fun X hx => sub (mem_biUnion.mpr ⟨Y, hy, powersetCard_mono fy hx⟩)

/-- Equality for the clique count characterizes Steiner shadows in the case
of bounded i-degrees in an (i+1)-graph, provided r ≥ i+2. -/
theorem clique_steiner_iff (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    (Uniform H (i+1) ∧ (∀ P : Finset A, P.card = i → linkDegree H P ≤ t) ∧
      (cliques H i r).card * r.choose i = (Fintype.card A).choose i * t.choose (r-i)) ↔
    ∃ B, IsSteiner B i (i+t) ∧ H = B.biUnion (powersetCard (i+1)) := by
  constructor
  · rintro ⟨u, degree, count⟩
    obtain ⟨D, design, eq⟩ := (steiner_iff gap fit).mp
      ⟨cliques_uniform H i r, cliques_short degree r, count⟩
    have sub := (clique_shadow_iff design.1 (by omega : i < r) fit).mp eq.ge
    obtain ⟨_, _, size⟩ := design.attains (Nat.lt_succ_self i) (by omega)
    rw [show i.succ - i = 1 by omega, Nat.choose_one_right] at size
    exact ⟨D, design, (eq_of_subset_of_card_le sub
      (Nat.le_of_mul_le_mul_right ((incidence_count u degree).trans_eq size.symm)
        (Nat.choose_pos (Nat.le_succ i)))).symm⟩
  rintro ⟨D, design, rfl⟩
  obtain ⟨u, cap, _⟩ := design.attains (Nat.lt_succ_self i) (by omega)
  have degree (P : Finset A) (hp : P.card = i) :
      linkDegree (D.biUnion (powersetCard (i+1))) P ≤ t := by
    simpa using cap.degree_le u hp
  refine ⟨u, degree, le_antisymm (clique_bound degree r) ?_⟩
  obtain ⟨_, _, count⟩ := design.attains (by omega : i < r) fit
  rw [← count]
  exact Nat.mul_le_mul_right _ (card_le_card
    ((clique_shadow_iff design.1 (by omega : i < r) fit).mpr Subset.rfl))

omit [Fintype A] in
/-- The j-shadows of distinct blocks in an i-packing are disjoint for j ≥ i. -/
theorem packing_shadow_size {j k : ℕ} (u : Uniform B k)
    (pack : (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i)) (ij : i ≤ j) :
    (B.biUnion (powersetCard j)).card = B.card * k.choose j := by
  have dis : (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard j) := by
    intro X hx Y hy ne
    apply disjoint_left.mpr
    intro F xf yf
    obtain ⟨fx, size⟩ := mem_powersetCard.mp xf
    obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (ij.trans_eq size.symm)
    exact disjoint_left.mp (pack hx hy ne)
      (mem_powersetCard.mpr ⟨pf.trans fx, hp⟩)
      (mem_powersetCard.mpr ⟨pf.trans (mem_powersetCard.mp yf).1, hp⟩)
  exact (card_biUnion dis).trans (sum_const_nat fun X hx => by rw [card_powersetCard, u X hx])

private theorem packing_incidence (i t : ℕ) :
    (i+t).choose (i+1) * (i+1).choose i = (i+t).choose i * t := by
  rw [Nat.choose_mul (Nat.le_succ i), Nat.add_sub_cancel_left, show i.succ - i = 1 by omega,
    Nat.choose_one_right]

/-- Each covered i-set already uses its entire degree budget. Count the
remaining edges from the remaining i-sets. -/
theorem uncovered_edges (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (size : Uniform B (i+t))
    (pack : (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i))
    (sub : B.biUnion (powersetCard (i+1)) ⊆ H) :
    (H \ B.biUnion (powersetCard (i+1))).card * (i+1).choose i ≤
      (powersetCard i univ \ B.biUnion (powersetCard i)).card * t := by
  have cover : B.biUnion (powersetCard i) ⊆ powersetCard i univ := by
    intro P hp
    obtain ⟨_, _, mem⟩ := mem_biUnion.mp hp
    exact powersetCard_mono (subset_univ _) mem
  rw [card_sdiff_of_subset sub, card_sdiff_of_subset cover, card_powersetCard, card_univ,
    packing_shadow_size size pack (Nat.le_succ i), packing_shadow_size size pack le_rfl,
    Nat.sub_mul, Nat.sub_mul, Nat.mul_assoc B.card, packing_incidence, Nat.mul_assoc B.card]
  exact Nat.sub_le_sub_right (incidence_count u degree) _

/-- The same packing controls the uncovered i-sets, the discarded r-cliques
and the edges of the original (i+1)-graph outside its shadow. -/
theorem clique_stability (u : Uniform H (i+1))
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t)
    (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    let E := cliques H i r
    let D := linkDeficit E r i t
    ∃ B : Finset (Finset A), Uniform B (i+t) ∧
      (↑B : Set (Finset A)).PairwiseDisjoint (powersetCard i) ∧
      B.biUnion (powersetCard r) ⊆ E ∧ B.biUnion (powersetCard (i+1)) ⊆ H ∧
      (powersetCard i univ \ B.biUnion (powersetCard i)).card ≤ (i+t).choose i * D ∧
      (E \ B.biUnion (powersetCard r)).card ≤ ((i+t).choose r - 1) * D ∧
      (H \ B.biUnion (powersetCard (i+1))).card ≤ (i+t).choose (i+1) * D := by
  obtain ⟨B, size, pack, inside, left, discarded⟩ :=
    (cliques_short degree r).stability (cliques_uniform H i r) gap (by omega)
  have sub := (clique_shadow_iff size (by omega : i < r) fit).mp inside
  refine ⟨B, size, pack, inside, sub, left, discarded, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.choose_pos (Nat.le_succ i))
  refine (uncovered_edges u degree size pack sub).trans ((Nat.mul_le_mul_right t left).trans ?_)
  rw [Nat.mul_right_comm, Nat.mul_right_comm ((i+t).choose (i+1)), packing_incidence]

end Stars
