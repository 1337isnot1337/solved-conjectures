import StarDeletion
import StarComplete
import StarVariable
import StarSingle
import StarRigidLink
import StarLeftover

/-!
# Recovering a deleted point from equality

A residue of t modulo t+1 means that every link one level below the
support cap is short of a whole block by one point. Equality forces
exactly one shortened block in each of these links. Adding the same
point to every short block recovers a design.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A]
    {E H : Finset (Finset A)} {i t r : ℕ}

/-- The reconstructed blocks before the deleted point is restored. -/
private theorem punctured_blocks (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (fit : r ≤ i+t) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (rem : (V.card-i) % (t+1) = t)
    (eq : E.card * r.choose i = V.card.choose i * rounded (V.card-i) (t+1) (r-i)) :
    ∃ B : Finset (Finset A), (∀ X ∈ B, X ⊆ V) ∧
      (∀ X ∈ B, X.card = i+1+t ∨ X.card = i+t) ∧
      (∀ P : Finset A, P ⊆ V → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X) ∧
      (∀ P : Finset A, P ⊆ V → P.card = i → ∃! X, X ∈ B ∧ P ⊆ X ∧ X.card = i+t) ∧
      E = B.biUnion (powersetCard r) := by
  have pred : i+1+t-1 = i+t := by omega
  obtain ⟨B, inside, shapes, cover, shadow⟩ :=
    variable_blocks u sub (i := i+1) gap (show r < i+1+t by omega)
      (by rw [pred]; exact cap.rigid_link u gap fit V sub rem eq)
  rw [pred] at shapes
  refine ⟨B, inside, shapes, cover, ?_, shadow⟩
  intro P pv hp
  have count := cap.rounded_local_eq u gap V sub eq P pv hp
  rw [shadow] at count
  exact single_short inside shapes cover gap fit rem P pv hp count

variable [Fintype A]

private theorem restore {B : Finset (Finset A)} (z : A) (ht : 1 ≤ t)
    (inside : ∀ X ∈ B, X ⊆ univ.erase z)
    (shapes : ∀ X ∈ B, X.card = i+1+t ∨ X.card = i+t)
    (cover : ∀ P : Finset A, P ⊆ univ.erase z → P.card = i+1 → ∃! X, X ∈ B ∧ P ⊆ X)
    (small : ∀ P : Finset A, P ⊆ univ.erase z → P.card = i →
      ∃! X, X ∈ B ∧ P ⊆ X ∧ X.card = i+t) :
    ∃ D, IsSteiner D (i+1) (i+1+t) ∧ ∀ j, puncture D z j = B.biUnion (powersetCard j) := by
  refine ⟨addPoint z (i+1+t) B, complete_design z (by omega)
    (fun X hx => (subset_erase.mp (inside X hx)).2) ?_
    (fun P out => cover P (subset_erase.mpr ⟨subset_univ _, out⟩)) ?_⟩
  · rw [show i+1+t-1 = i+t by omega]
    exact shapes
  rw [show i+1+t-1 = i+t by omega]
  exact fun P out => small P (subset_erase.mpr ⟨subset_univ _, out⟩)

/-- Equality in the one-point residue class for the bounded-support problem. -/
theorem punctured_iff (z : A) (gap : i+3 ≤ r) (fit : r ≤ i+t)
    (rem : (Fintype.card A - 1 - i) % (t+1) = t) :
    (Uniform E r ∧ ShortLinks E (i+1) t ∧ (∀ e ∈ E, z ∉ e) ∧
      E.card * r.choose i = (Fintype.card A - 1).choose i *
        rounded (Fintype.card A - 1 - i) (t+1) (r-i)) ↔
    ∃ D, IsSteiner D (i+1) (i+1+t) ∧ E = puncture D z r := by
  constructor
  · rintro ⟨u, cap, out, eq⟩
    have size : (univ.erase z).card = Fintype.card A - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    obtain ⟨B, inside, shapes, cover, small, shadow⟩ := punctured_blocks cap u gap fit
      (univ.erase z) (fun e he => subset_erase.mpr ⟨subset_univ _, out e he⟩)
      (by rwa [size]) (by rwa [size])
    obtain ⟨D, design, back⟩ := restore z (by omega : 1 ≤ t) inside shapes cover small
    exact ⟨D, design, shadow.trans (back r).symm⟩
  rintro ⟨D, design, rfl⟩
  exact design.deleted z gap (by omega)

/-- The classification for all hosts, including edges that a priori
need not belong to a clique. -/
theorem punctured_cliques_iff (z : A) (gap : i+3 ≤ r) (fit : r ≤ i+t)
    (rem : (Fintype.card A - 1 - i) % (t+1) = t) :
    (Uniform H (i+2) ∧ (∀ P : Finset A, P.card = i+1 → linkDegree H P ≤ t) ∧
      (∀ e ∈ H, z ∉ e) ∧ (cliques H (i+1) r).card * r.choose i =
        (Fintype.card A - 1).choose i * rounded (Fintype.card A - 1 - i) (t+1) (r-i)) ↔
    ∃ D, IsSteiner D (i+1) (i+1+t) ∧ H = puncture D z (i+2) := by
  constructor
  · rintro ⟨u, degree, out, eq⟩
    have size : (univ.erase z).card = Fintype.card A - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ]
    obtain ⟨B, inside, shapes, cover, small, shadow⟩ := punctured_blocks (cliques_short degree r)
      (cliques_uniform _ _ _) gap fit (univ.erase z)
      (fun e he => subset_erase.mpr ⟨subset_univ _, cliques_avoid z out gap e he⟩)
      (by rwa [size]) (by rwa [size])
    obtain ⟨D, design, back⟩ := restore z (by omega : 1 ≤ t) inside shapes cover small
    refine ⟨D, design, Eq.trans ?_ (back (i+2)).symm⟩
    apply leftover_edges inside shapes cover small u
      (fun e he => subset_erase.mpr ⟨subset_univ _, out e he⟩) degree
    intro X hx
    obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp hx
    obtain ⟨xy, sx⟩ := mem_powersetCard.mp xy
    obtain ⟨F, xf, fy, sf⟩ := exists_subsuperset_card_eq xy (by omega : X.card ≤ r)
      (show r ≤ Y.card by rcases shapes Y hy with h | h <;> omega)
    have hf : F ∈ cliques H (i+1) r := by
      rw [shadow]
      exact mem_biUnion.mpr ⟨Y, hy, mem_powersetCard.mpr ⟨fy, sf⟩⟩
    exact (mem_filter.mp hf).2 (mem_powersetCard.mpr ⟨xf, sx⟩)
  rintro ⟨D, design, rfl⟩
  obtain ⟨u, deg, out, eq⟩ := design.deleted_cliques z gap (by omega)
  exact ⟨u, deg, out, by rw [eq]; exact (design.deleted z gap (by omega)).2.2.2⟩

end Stars
