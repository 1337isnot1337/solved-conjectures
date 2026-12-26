import StarLocal
import StarWalk

/-!
# Equality under a bound on link supports

The exchange argument follows Lemma 44 of Kirsch and Radcliffe,
Many cliques in bounded-degree hypergraphs (arXiv:2207.02336v2).
When at least two vertices remain after the prefix, equality forces
the host to consist of the r-subsets of a Steiner system. Its blocks
can be recovered from the links, independently of the presentation.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E B : Finset (Finset A)} {i k r t : ℕ}

/-- A Steiner system with blocks of size k. Every i-set lies in exactly one block. -/
def IsSteiner (B : Finset (Finset A)) (i k : ℕ) : Prop :=
  Uniform B k ∧ ∀ P : Finset A, P.card = i → ∃! X, X ∈ B ∧ P ⊆ X

/-- The edges through P are exactly the r-subsets through P of its unique block.
Every vertex of this block can be reached by one such edge. -/
theorem IsSteiner.linkBlock_eq (design : IsSteiner B i k) (hi : i < r) (fit : r ≤ k)
    {P X : Finset A} (hp : P.card = i) (hx : X ∈ B) (px : P ⊆ X) :
    linkBlock (B.biUnion (powersetCard r)) P = X := by
  apply Subset.antisymm
  · intro v hv
    rcases mem_union.mp hv with vp | ve
    · exact px vp
    obtain ⟨e, he, mem⟩ := mem_biUnion.mp ve
    obtain ⟨edge, pe⟩ := mem_filter.mp he
    obtain ⟨Y, hy, sub⟩ := mem_biUnion.mp edge
    have ey := (mem_powersetCard.mp sub).1
    rw [(design.2 P hp).unique ⟨hx, px⟩ ⟨hy, pe.trans ey⟩]
    exact ey mem
  intro v hv
  have sub : insert v P ⊆ X := insert_subset hv px
  obtain ⟨e, pe, ex, size⟩ := exists_subsuperset_card_eq sub
    ((card_insert_le v P).trans (by omega : P.card+1 ≤ r)) (fit.trans_eq (design.1 X hx).symm)
  have edge : e ∈ B.biUnion (powersetCard r) :=
    mem_biUnion.mpr ⟨X, hx, mem_powersetCard.mpr ⟨ex, size⟩⟩
  exact subset_linkBlock_of_edge edge ((subset_insert _ _).trans pe) (pe (mem_insert_self ..))

/-- Propagation through a block either reaches every i-set with a full link
or finds an i-set whose degree falls short inside the same block. -/
theorem ShortLinks.walk (cap : ShortLinks E i t) (u : Uniform E r) (gap : i+2 ≤ r)
    (fit : r-i ≤ t) (P : Finset A) (hp : P.card = i) :
    (∀ Q ⊆ linkBlock E P, Q.card = i → GoodLink E r i t Q ∧ linkBlock E Q = linkBlock E P) ∨
      ∃ Q ⊆ linkBlock E P, Q.card = i ∧ ¬ GoodLink E r i t Q ∧ linkBlock E Q = linkBlock E P :=
  exchange_walk (GoodLink E r i t) (linkBlock E) (subset_linkBlock E P) hp rfl
    (fun _ _ _ hr sub hs good eq near =>
      (cap.block_eq u hr gap fit good hs (by rwa [eq]) near).trans eq)

variable [Fintype A]

/-- The blocks are uniquely determined by the family of r-subsets. -/
theorem IsSteiner.recover (design : IsSteiner B i k) (hi : i < r) (fit : r ≤ k) :
    (powersetCard i univ).image (linkBlock (B.biUnion (powersetCard r))) = B := by
  ext X
  constructor
  · intro hx
    obtain ⟨P, hp, rfl⟩ := mem_image.mp hx
    have card := (mem_powersetCard.mp hp).2
    obtain ⟨Y, ⟨hy, py⟩, _⟩ := design.2 P card
    rwa [design.linkBlock_eq hi fit card hy py]
  intro hx
  obtain ⟨P, px, hp⟩ := exists_subset_card_eq (show i ≤ X.card from
    (hi.le.trans fit).trans_eq (design.1 X hx).symm)
  exact mem_image.mpr ⟨P, mem_powersetCard.mpr ⟨subset_univ _, hp⟩,
    design.linkBlock_eq hi fit hp hx px⟩

/-- Equality in the incidence bound holds exactly when every degree is maximal. -/
theorem ShortLinks.equality_iff (cap : ShortLinks E i t) (u : Uniform E r) :
    E.card * r.choose i = (Fintype.card A).choose i * t.choose (r-i) ↔
      ∀ P : Finset A, P.card = i → GoodLink E r i t P := by
  let parts := powersetCard i (univ : Finset A)
  have upper (P : Finset A) (hp : P ∈ parts) : linkDegree E P ≤ t.choose (r-i) :=
    cap.degree_le u (mem_powersetCard.mp hp).2
  have count : ∑ _P ∈ parts, t.choose (r-i) = (Fintype.card A).choose i * t.choose (r-i) := by
    simp [parts]
  rw [← sum_linkDegree u i, ← count, sum_eq_sum_iff_of_le upper]
  exact ⟨fun good P hp => good P (mem_powersetCard.mpr ⟨subset_univ _, hp⟩),
    fun good P hp => good P (mem_powersetCard.mp hp).2⟩

/-- A Steiner system produces equality, even in the case r = i+1. -/
theorem IsSteiner.attains (design : IsSteiner B i (i+t)) (hi : i < r) (fit : r ≤ i+t) :
    let F := B.biUnion (powersetCard r)
    Uniform F r ∧ ShortLinks F i t ∧
      F.card * r.choose i = (Fintype.card A).choose i * t.choose (r-i) := by
  let F := B.biUnion (powersetCard r)
  have uniform : Uniform F r := by
    intro e he
    obtain ⟨X, _, sub⟩ := mem_biUnion.mp he
    exact (mem_powersetCard.mp sub).2
  have cap : ShortLinks F i t := by
    intro P hp
    obtain ⟨X, ⟨hx, px⟩, _⟩ := design.2 P hp
    have size : (linkBlock F P \ P).card = t := by
      rw [design.linkBlock_eq hi fit hp hx px, card_sdiff_of_subset px, design.1 X hx, hp]
      omega
    rw [linkBlock, union_sdiff_left] at size
    exact size.le
  refine ⟨uniform, cap, (cap.equality_iff uniform).mpr ?_⟩
  intro P hp
  obtain ⟨X, ⟨hx, px⟩, _⟩ := design.2 P hp
  apply (goodLink_iff cap uniform hp hi (by omega)).mpr
  rw [design.linkBlock_eq hi fit hp hx px]
  exact ⟨design.1 X hx, fun _ he _ ex =>
    mem_biUnion.mpr ⟨X, hx, mem_powersetCard.mpr ⟨ex, he⟩⟩⟩

/-- For r ≥ i+2 the incidence bound is attained exactly by the r-subsets
of the blocks of a Steiner system. By IsSteiner.recover this system is unique. -/
theorem steiner_iff (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    (Uniform E r ∧ ShortLinks E i t ∧
      E.card * r.choose i = (Fintype.card A).choose i * t.choose (r-i)) ↔
    ∃ B, IsSteiner B i (i+t) ∧ E = B.biUnion (powersetCard r) := by
  constructor
  · rintro ⟨u, cap, equality⟩
    have good := (cap.equality_iff u).mp equality
    have full (P : Finset A) (hp : P.card = i) :=
      (goodLink_iff cap u hp (by omega) (by omega)).mp (good P hp)
    let D := (powersetCard i univ).image (linkBlock E)
    have same (X : Finset A) (hx : X ∈ D) (P : Finset A) (hp : P.card = i)
        (px : P ⊆ X) : linkBlock E P = X := by
      obtain ⟨Q, hq, rfl⟩ := mem_image.mp hx
      rcases cap.walk u gap (by omega) Q (mem_powersetCard.mp hq).2 with all | ⟨R, _, hr, bad, _⟩
      · exact (all P px hp).2
      exact (bad (good R hr)).elim
    have mem (P : Finset A) (hp : P.card = i) : linkBlock E P ∈ D :=
      mem_image.mpr ⟨P, mem_powersetCard.mpr ⟨subset_univ _, hp⟩, rfl⟩
    refine ⟨D, ⟨?_, ?_⟩, ?_⟩
    · intro X hx
      obtain ⟨P, hp, rfl⟩ := mem_image.mp hx
      exact (full P (mem_powersetCard.mp hp).2).1
    · intro P hp
      refine ⟨linkBlock E P, ⟨mem P hp, subset_linkBlock E P⟩, ?_⟩
      exact fun X hx => (same X hx.1 P hp hx.2).symm
    ext F
    constructor
    · intro he
      have size := u F he
      obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
      exact mem_biUnion.mpr ⟨_, mem P hp,
        mem_powersetCard.mpr ⟨subset_linkBlock_of_edge he pf, size⟩⟩
    intro he
    obtain ⟨X, hx, hf⟩ := mem_biUnion.mp he
    obtain ⟨fx, size⟩ := mem_powersetCard.mp hf
    obtain ⟨P, pf, hp⟩ := exists_subset_card_eq (show i ≤ F.card by omega)
    exact (full P hp).2 F size pf (by rwa [same X hx P hp (pf.trans fx)])
  rintro ⟨D, design, rfl⟩
  exact design.attains (by omega) fit

/-- The numerical upper bound is sharp precisely when the design exists. -/
theorem linkMaximum_eq_iff_steiner {n : ℕ} (gap : i+2 ≤ r) (fit : r ≤ i+t) :
    linkMaximum r n i t * r.choose i = n.choose i * t.choose (r-i) ↔
    ∃ B : Finset (Finset (Fin n)), IsSteiner B i (i+t) := by
  have top := linkMaximum_isGreatest r n i t
  constructor
  · intro equality
    obtain ⟨E, ⟨u, cap⟩, size⟩ := top.1
    obtain ⟨B, design, _⟩ :=
      (steiner_iff gap fit).mp ⟨u, cap, by rwa [Fintype.card_fin, size]⟩
    exact ⟨B, design⟩
  rintro ⟨B, design⟩
  obtain ⟨u, cap, count⟩ := design.attains (by omega : i < r) fit
  rw [Fintype.card_fin] at count
  apply le_antisymm (linkMaximum_bound r n i t)
  rw [← count]
  exact Nat.mul_le_mul_right _ (top.2 ⟨_, ⟨u, cap⟩, rfl⟩)

end Stars
