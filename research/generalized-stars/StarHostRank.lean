import StarResidual
import StarCliques

/-!
# A degree condition forcing small clique-link supports

Chakraborti and Loh, *Extremal graphs with local covering conditions*,
Proposition 1.1 and Section 2 (https://arxiv.org/pdf/1909.04873v2#page=7),
minimize the number of u-cliques in a graph covered by m-cliques. We use
their cover counting argument on the u-shadow itself, counting only subsets
inside the specified m-sets. Each new member can repeat only subsets of its
overlap with the preceding union. Discrete convexity bounds the total loss.

Applying this to the residual clique family through every i-set gives
a range of higher uniformities in Problem 1(a) of Kirsch and Radcliffe
(https://arxiv.org/pdf/2207.02336v2#page=19).
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E H : Finset (Finset A)} {m u i j r t : ℕ}

/-- Charge repeated u-subsets to repeated vertices, in groups of at most m. -/
theorem shadow_rounding (size : Uniform E m) (pos : 0 < m) (hu : 1 ≤ u) :
    E.card * m.choose u ≤ (E.biUnion (powersetCard u)).card +
      rounded (E.card * m - (E.biUnion id).card) m u := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert X E out ih =>
    have hx := size X (mem_insert_self _ _)
    have old : Uniform E m := fun Y hy => size Y (mem_insert_of_mem hy)
    have limit := card_biUnion_le_card_mul E id m fun Y hy => (old Y hy).le
    have count := card_union_add_card_inter X (E.biUnion id)
    rw [hx] at count
    have overlap : (X ∩ E.biUnion id).card ≤ m :=
      (card_le_card inter_subset_left).trans_eq hx
    have step := rounded_step (n := E.card * m - (E.biUnion id).card) overlap pos hu
    have sub : powersetCard u X ∩ E.biUnion (powersetCard u) ⊆
        powersetCard u (X ∩ E.biUnion id) := by
      intro T ht
      obtain ⟨tx, tu⟩ := mem_powersetCard.mp (mem_inter.mp ht).1
      obtain ⟨Y, hy, ty⟩ := mem_biUnion.mp (mem_inter.mp ht).2
      exact mem_powersetCard.mpr ⟨subset_inter tx fun v hv =>
        mem_biUnion.mpr ⟨Y, hy, (mem_powersetCard.mp ty).1 hv⟩, tu⟩
    have repeated := card_le_card sub
    rw [card_powersetCard] at repeated
    have both := card_union_add_card_inter (powersetCard u X) (E.biUnion (powersetCard u))
    rw [card_powersetCard, hx] at both
    rw [card_insert_of_notMem out, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.one_mul,
      biUnion_insert, biUnion_insert, id_eq,
      show E.card * m + m - (X ∪ E.biUnion id).card =
        E.card * m - (E.biUnion id).card + (X ∩ E.biUnion id).card by omega]
    specialize ih old
    omega

private theorem rounded_mono_size {x y : ℕ} (xy : x ≤ y) (pos : 0 < m) (hu : 1 ≤ u) :
    rounded x m u ≤ rounded y m u := by
  induction y, xy using Nat.le_induction with
  | base => exact le_rfl
  | succ y _ ih =>
    exact ih.trans ((Nat.le_add_left _ _).trans (rounded_step (x := 1) pos pos hu))

/-- If the support has at least q m − b vertices with b < m, the u-shadow
has at least q complete contributions less one overlap of size b. -/
theorem shadow_support_bound {q b : ℕ} (size : Uniform E m) (hu : 1 ≤ u) (small : b < m)
    (support : q * m ≤ (E.biUnion id).card + b) :
    q * m.choose u ≤ (E.biUnion (powersetCard u)).card + b.choose u := by
  have limit := card_biUnion_le_card_mul E id m fun Y hy => (size Y hy).le
  have enough : q ≤ E.card := by
    by_contra! bad
    have prod := Nat.mul_le_mul_right m bad
    rw [Nat.succ_mul] at prod
    omega
  have excess : E.card * m - (E.biUnion id).card ≤ (E.card - q) * m + b := by
    rw [Nat.sub_mul]
    omega
  have pos : 0 < m := by omega
  have step := rounded_mono_size excess pos hu
  rw [rounded_eval small, Nat.sub_mul] at step
  have total := shadow_rounding size pos hu
  have prod := Nat.mul_le_mul_right (m.choose u) enough
  omega

/-- A support of t+1 vertices would need strictly more than the degree cap. -/
def HostRankRoom (m u t D : ℕ) : Prop :=
  D + (2*m - (t+1)).choose u < 2*m.choose u

/-- Specialize to the degree of the complete host on i+t vertices. -/
def HostRankGap (m u t : ℕ) : Prop := HostRankRoom m u t (t.choose u)

variable {D : ℕ}

theorem support_of_shadow_cap (size : Uniform E m) (hu : 1 ≤ u) (pos : 0 < m) (fit : m ≤ t)
    (gap : HostRankRoom m u t D) (cap : (E.biUnion (powersetCard u)).card ≤ D) :
    (E.biUnion id).card ≤ t := by
  by_contra! bad
  have bound := shadow_support_bound (q := 2) (b := 2*m - (t+1)) size hu
    (by omega) (by omega)
  exact gap.not_ge (bound.trans (Nat.add_le_add_right cap _))

/-- Only the s-shadow of the r-family needs to satisfy the degree bound. -/
theorem ShortLinks.of_shadow_room {s : ℕ} (size : Uniform E r)
    (sub : E.biUnion (powersetCard s) ⊆ H)
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ D)
    (low : i < s) (high : s ≤ r) (fit : r ≤ i+t) (gap : HostRankRoom (r-i) (s-i) t D) :
    ShortLinks E i t := by
  intro P hp
  have localSize : Uniform (linkFamily E P) (r-i) := by
    intro X hx
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hx
    obtain ⟨ef, pf⟩ := mem_filter.mp hf
    rw [card_sdiff_of_subset pf, size F ef, hp]
  have shadow : (linkFamily E P).biUnion (powersetCard (s-i)) ⊆ linkFamily H P := by
    intro X hx
    obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp hx
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hy
    obtain ⟨ef, pf⟩ := mem_filter.mp hf
    obtain ⟨xf, sx⟩ := mem_powersetCard.mp xy
    have dis : Disjoint X P := disjoint_left.mpr fun _ hv => (mem_sdiff.mp (xf hv)).2
    have xp : X ∪ P ∈ H := sub (mem_biUnion.mpr ⟨F, ef, mem_powersetCard.mpr
      ⟨union_subset (xf.trans sdiff_subset) pf,
        by rw [card_union_of_disjoint dis, sx, hp]; omega⟩⟩)
    refine mem_image.mpr ⟨X ∪ P, mem_filter.mpr ⟨xp, subset_union_right⟩, ?_⟩
    ext v
    simp only [mem_sdiff, mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, disjoint_left.mp dis h⟩⟩
  have cap := (card_le_card shadow).trans ((linkFamily_card H P).trans_le (degree P hp))
  refine le_trans (card_le_card ?_) (support_of_shadow_cap localSize (by omega) (by omega)
    (by omega) gap cap)
  intro v hv
  obtain ⟨h, out⟩ := mem_sdiff.mp hv
  obtain ⟨F, hf, vf⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨F \ P, mem_image.mpr ⟨F, hf, rfl⟩, mem_sdiff.mpr ⟨vf, out⟩⟩

theorem ShortLinks.of_shadow_gap {s : ℕ} (size : Uniform E r)
    (sub : E.biUnion (powersetCard s) ⊆ H)
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t.choose (s-i))
    (low : i < s) (high : s ≤ r) (fit : r ≤ i+t) (gap : HostRankGap (r-i) (s-i) t) :
    ShortLinks E i t :=
  ShortLinks.of_shadow_room size sub degree low high fit gap

variable [Fintype A]

/-- Transfer a codegree cap on a (j+1)-uniform host to the support cap
on its r-cliques. Edges of other sizes, if present, can be ignored. -/
theorem cliques_short_of_room
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ D)
    (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t) (gap : HostRankRoom (r-i) (j+1-i) t D) :
    ShortLinks (cliques H j r) i t := by
  refine ShortLinks.of_shadow_room (cliques_uniform H j r) ?_ degree low high fit gap
  intro X hx
  obtain ⟨F, hf, xf⟩ := mem_biUnion.mp hx
  exact (mem_filter.mp hf).2 xf

theorem cliques_short_of_gap
    (degree : ∀ P : Finset A, P.card = i → linkDegree H P ≤ t.choose (j+1-i))
    (low : i < j+1) (high : j+1 ≤ r) (fit : r ≤ i+t) (gap : HostRankGap (r-i) (j+1-i) t) :
    ShortLinks (cliques H j r) i t :=
  cliques_short_of_room degree low high fit gap

/-- The rounded bound on the entire vertex set, using the degree cap
at level i+1 and summing the clique counts at level i. -/
theorem cliques_rounded_of_room
    (degree : ∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ D)
    (low : i+1 < j+1) (high : j+1 ≤ r) (room : i+3 ≤ r) (fit : r ≤ i+1+t)
    (gap : HostRankRoom (r-(i+1)) (j+1-(i+1)) t D) :
    (cliques H j r).card * r.choose i ≤
      (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) :=
  (cliques_short_of_room degree low high fit gap).rounded_bound (cliques_uniform H j r) room

theorem cliques_rounded_of_gap
    (degree : ∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t.choose (j+1-(i+1)))
    (low : i+1 < j+1) (high : j+1 ≤ r) (room : i+3 ≤ r) (fit : r ≤ i+1+t)
    (gap : HostRankGap (r-(i+1)) (j+1-(i+1)) t) :
    (cliques H j r).card * r.choose i ≤
      (Fintype.card A).choose i * rounded (Fintype.card A-i) (t+1) (r-i) :=
  cliques_rounded_of_room degree low high room fit gap

/-- In particular, for a vertex degree cap there is no averaging loss. -/
theorem cliques_vertex_rounded_of_room
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ D)
    (low : 1 ≤ j) (high : j+1 ≤ r) (room : 3 ≤ r) (fit : r ≤ t+1)
    (gap : HostRankRoom (r-1) j t D) :
    (cliques H j r).card ≤ rounded (Fintype.card A) (t+1) r := by
  simpa using cliques_rounded_of_room (H := H) (j := j) (i := 0) (r := r) (t := t)
    degree (by omega) high room (by omega) (by simpa using gap)

theorem cliques_vertex_rounded_of_gap
    (degree : ∀ P : Finset A, P.card = 1 → linkDegree H P ≤ t.choose j)
    (low : 1 ≤ j) (high : j+1 ≤ r) (room : 3 ≤ r) (fit : r ≤ t+1)
    (gap : HostRankGap (r-1) j t) :
    (cliques H j r).card ≤ rounded (Fintype.card A) (t+1) r :=
  cliques_vertex_rounded_of_room degree low high room fit gap

end Stars
