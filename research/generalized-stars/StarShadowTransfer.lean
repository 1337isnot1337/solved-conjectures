import StarHostRank

/-!
# Finite transfer between bounded supports and bounded host degrees

Taking an s-shadow preserves the support bound. When the degree cap
allows that shadow and in turn bounds the supports of all r-cliques,
the two problems have the same maximum on every finite vertex set.
The proof requires no equality in a numerical upper bound.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)}
    {i j r t D : ℕ}

/-- Every vertex in a link support of the shadow already belongs to the
same link support of the original family. -/
theorem ShortLinks.shadow (cap : ShortLinks E i t) (s : ℕ) :
    ShortLinks (E.biUnion (powersetCard s)) i t := by
  intro P hp
  refine (card_le_card ?_).trans (cap P hp)
  intro x hx
  obtain ⟨inside, out⟩ := mem_sdiff.mp hx
  obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp inside
  obtain ⟨mem, py⟩ := mem_filter.mp hy
  obtain ⟨F, hf, sub⟩ := mem_biUnion.mp mem
  have yf := (mem_powersetCard.mp sub).1
  exact mem_sdiff.mpr ⟨mem_biUnion.mpr
    ⟨F, mem_filter.mpr ⟨hf, py.trans yf⟩, yf xy⟩, out⟩

private theorem uniform_shadow (E : Finset (Finset A)) (s : ℕ) :
    Uniform (E.biUnion (powersetCard s)) s := by
  intro Y hy
  obtain ⟨_, _, sub⟩ := mem_biUnion.mp hy
  exact (mem_powersetCard.mp sub).2

theorem ShortLinks.shadow_degree (cap : ShortLinks E i t) (s : ℕ)
    (P : Finset A) (hp : P.card = i) :
    linkDegree (E.biUnion (powersetCard s)) P ≤ t.choose (s-i) :=
  (cap.shadow s).degree_le (uniform_shadow E s) hp

section
variable [Fintype A]

/-- An r-family consists of cliques of H exactly when H contains its shadow. -/
theorem subset_cliques_iff_shadow (u : Uniform E r) :
    E ⊆ cliques H j r ↔ E.biUnion (powersetCard (j+1)) ⊆ H := by
  constructor
  · intro sub X hx
    obtain ⟨F, hf, xf⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp (sub hf)).2 xf
  intro sub F hf
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, u F hf⟩, ?_⟩
  exact fun X hx => sub (mem_biUnion.mpr ⟨F, hf, hx⟩)

theorem cliques_short_of_range
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ D)
    (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (range : (j = i ∧ D = t) ∨ HostRankRoom (r-i) (j+1-i) t D) :
    ShortLinks (cliques H j r) i t := by
  rcases range with ⟨rfl, rfl⟩ | room
  · exact cliques_short degree r
  exact cliques_short_of_room degree low high fit room

/-- The shadow itself witnesses the host condition in the forward direction. -/
theorem shortLinks_iff_clique_subfamily (u : Uniform E r)
    (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (budget : t.choose (j+1-i) ≤ D)
    (range : (j = i ∧ D = t) ∨ HostRankRoom (r-i) (j+1-i) t D) :
    ShortLinks E i t ↔ ∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = i → linkDegree H P ≤ D) ∧ E ⊆ cliques H j r := by
  constructor
  · intro cap
    exact ⟨_, uniform_shadow E (j+1), fun P hp => (cap.shadow_degree _ P hp).trans budget,
      (subset_cliques_iff_shadow u).mpr Subset.rfl⟩
  rintro ⟨H, _, degree, sub⟩
  exact (cliques_short_of_range degree low high fit range).mono sub

/-- Equality of the two optimization problems at every lower threshold.
The shadow can introduce additional cliques, so this uses inequalities. -/
theorem clique_threshold_iff (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (budget : t.choose (j+1-i) ≤ D)
    (range : (j = i ∧ D = t) ∨ HostRankRoom (r-i) (j+1-i) t D) (m : ℕ) :
    (∃ H : Finset (Finset A), Uniform H (j+1) ∧
      (∀ P : Finset A, P.card = i → linkDegree H P ≤ D) ∧ m ≤ (cliques H j r).card) ↔
    ∃ E : Finset (Finset A), Uniform E r ∧ ShortLinks E i t ∧ m ≤ E.card := by
  constructor
  · rintro ⟨H, _, degree, many⟩
    exact ⟨_, cliques_uniform H j r, cliques_short_of_range degree low high fit range, many⟩
  rintro ⟨E, u, cap, many⟩
  obtain ⟨H, size, degree, sub⟩ :=
    (shortLinks_iff_clique_subfamily u low high fit budget range).mp cap
  exact ⟨H, size, degree, many.trans (card_le_card sub)⟩

end

variable {n : ℕ}

/-- On n vertices the host maximum exists and equals the support maximum. -/
theorem clique_linkMaximum_isGreatest (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (budget : t.choose (j+1-i) ≤ D)
    (range : (j = i ∧ D = t) ∨ HostRankRoom (r-i) (j+1-i) t D) (n : ℕ) :
    IsGreatest {m : ℕ | ∃ H : Finset (Finset (Fin n)), Uniform H (j+1) ∧
      (∀ P : Finset (Fin n), P.card = i → linkDegree H P ≤ D) ∧
      (cliques H j r).card = m} (linkMaximum r n i t) := by
  have best := linkMaximum_isGreatest r n i t
  have upper (H : Finset (Finset (Fin n)))
      (degree : ∀ P : Finset (Fin n), P.card = i → linkDegree H P ≤ D) :
      (cliques H j r).card ≤ linkMaximum r n i t :=
    best.2 ⟨_, ⟨cliques_uniform H j r, cliques_short_of_range degree low high fit range⟩, rfl⟩
  constructor
  · obtain ⟨E, ⟨u, cap⟩, eq⟩ := best.1
    obtain ⟨H, size, degree, many⟩ :=
      (clique_threshold_iff (A := Fin n) low high fit budget range _).mpr
        ⟨E, u, cap, eq.ge⟩
    exact ⟨H, size, degree, le_antisymm (upper H degree) many⟩
  rintro m ⟨H, _, degree, rfl⟩
  exact upper H degree

/-- An optimal family whose shadow is contained in an admissible host
is exactly the full clique family of that host. -/
theorem cliques_eq_of_optimal_shadow {E H : Finset (Finset (Fin n))}
    (degree : ∀ P : Finset (Fin n), P.card = i → linkDegree H P ≤ D)
    (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (range : (j = i ∧ D = t) ∨ HostRankRoom (r-i) (j+1-i) t D)
    (u : Uniform E r) (size : E.card = linkMaximum r n i t)
    (sub : E.biUnion (powersetCard (j+1)) ⊆ H) :
    cliques H j r = E := by
  have cap := cliques_short_of_range degree low high fit range
  have upper := (linkMaximum_isGreatest r n i t).2 ⟨_, ⟨cliques_uniform H j r, cap⟩, rfl⟩
  exact (eq_of_subset_of_card_le ((subset_cliques_iff_shadow u).mpr sub)
    (upper.trans_eq size.symm)).symm

/-- For an admissible host, attaining the common maximum is equivalent
to containing the shadow of some optimal support-capped family. -/
theorem clique_linkMaximum_iff {H : Finset (Finset (Fin n))}
    (degree : ∀ P : Finset (Fin n), P.card = i → linkDegree H P ≤ D)
    (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t)
    (range : (j = i ∧ D = t) ∨ HostRankRoom (r-i) (j+1-i) t D) :
    (cliques H j r).card = linkMaximum r n i t ↔
      ∃ E : Finset (Finset (Fin n)), Uniform E r ∧ ShortLinks E i t ∧
        E.card = linkMaximum r n i t ∧ E.biUnion (powersetCard (j+1)) ⊆ H := by
  constructor
  · intro eq
    have u := cliques_uniform H j r
    exact ⟨_, u, cliques_short_of_range degree low high fit range, eq,
      (subset_cliques_iff_shadow u).mp Subset.rfl⟩
  rintro ⟨E, u, _, size, sub⟩
  rwa [cliques_eq_of_optimal_shadow degree low high fit range u size sub]

end Stars
