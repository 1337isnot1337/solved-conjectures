import Conjectures.BergeFulkersonForest
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card

/-!
The reverse of the projection in Farzan Ahmed Hossain's #2690, with
a count of the lifts for a fixed *indexed* Berge–Fulkerson cover.
-/
namespace BergeFulkersonForest
open Finset

variable {E V : Type*} [DecidableEq E]

/-- Membership labels for a given edge. Equal matchings at different
indices still contribute separate labels. -/
def labels (M : Fin 6 → Finset E) (e : E) : Finset (Fin 6) :=
  univ.filter fun t => e ∈ M t

@[simp] lemma mem_labels {M : Fin 6 → Finset E} {e : E} {t : Fin 6} :
    t ∈ labels M e ↔ e ∈ M t := by simp [labels]

abbrev Assignments (M : Fin 6 → Finset E) := (e : E) → (Fin 2 ≃ ↥(labels M e))

def assign {M : Fin 6 → Finset E} (s : Assignments M) (d : E × Fin 2) : Fin 6 :=
  (s d.1 d.2).val

def ProjectsTo (M : Fin 6 → Finset E) (f : E × Fin 2 → Fin 6) : Prop :=
  ∀ e t, e ∈ M t ↔ ∃ i, f (e, i) = t

lemma assign_projects {M : Fin 6 → Finset E} (s : Assignments M) :
    ProjectsTo M (assign s) := by
  intro e t
  constructor
  · intro h
    obtain ⟨i, hi⟩ := (s e).surjective ⟨t, mem_labels.mpr h⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  · rintro ⟨i, rfl⟩
    exact mem_labels.mp (s e i).property

lemma assign_injective (M : Fin 6 → Finset E) :
    Function.Injective (assign (M := M)) := by
  intro s t h
  funext e
  apply Equiv.ext
  intro i
  exact Subtype.ext (congrFun h (e, i))

lemma range_assign (M : Fin 6 → Finset E) (htwo : ∀ e, (labels M e).card = 2) :
    Set.range (assign (M := M)) = {f | ProjectsTo M f} := by
  ext f
  constructor
  · rintro ⟨s, rfl⟩
    exact assign_projects s
  · intro h
    change ProjectsTo M f at h
    let g : (e : E) → Fin 2 → ↥(labels M e) :=
      fun e i => ⟨f (e, i), mem_labels.mpr ((h e _).mpr ⟨i, rfl⟩)⟩
    have hg : ∀ e, Function.Bijective (g e) := by
      intro e
      apply (Fintype.bijective_iff_surjective_and_card _).mpr
      refine ⟨?_, by simp only [Fintype.card_fin, Fintype.card_coe, htwo]⟩
      intro t
      obtain ⟨i, hi⟩ := (h e t.val).mp (mem_labels.mp t.property)
      exact ⟨i, Subtype.ext hi⟩
    exact ⟨fun e => Equiv.ofBijective (g e) (hg e), rfl⟩

/-- Per-edge choices of which copy carries which label are independent. -/
lemma count_assignments [Fintype E] (M : Fin 6 → Finset E)
    (htwo : ∀ e, (labels M e).card = 2) :
    {f | ProjectsTo M f}.ncard = 2 ^ Fintype.card E := by
  classical
  rw [← range_assign M htwo, Set.ncard_range_of_injective (assign_injective M),
    Nat.card_eq_fintype_card, Fintype.card_pi]
  have hc : ∀ e, Fintype.card (Fin 2 ≃ ↥(labels M e)) = 2 := by
    intro e
    let b : Fin 2 ≃ ↥(labels M e) :=
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, htwo])).symm
    rw [Fintype.card_equiv b, Fintype.card_fin]
    decide
  simp only [hc, prod_const, card_univ]

variable [DecidableEq V]

lemma assign_matching [Fintype E] {ends : E → Sym2 V} {M : Fin 6 → Finset E}
    (hm : ∀ t, IsPerfectMatching ends (M t)) (s : Assignments M) (t : Fin 6) :
    IsPerfectMatching (doubled ends) (univ.filter fun d => assign s d = t) := by
  intro v
  obtain ⟨e, he⟩ := card_eq_one.mp (hm t v)
  have key (x : E) : x ∈ M t ∧ v ∈ ends x ↔ x = e := by
    rw [← mem_filter (p := fun u => v ∈ ends u), he, mem_singleton]
  obtain ⟨het, hv⟩ := (key e).mpr rfl
  obtain ⟨i, hi⟩ := (assign_projects s e t).mp het
  apply card_eq_one.mpr
  refine ⟨(e, i), ?_⟩
  apply Finset.ext
  rintro ⟨x, j⟩
  rw [mem_filter, mem_filter, mem_singleton, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨hx, hvx⟩
    have hxe := (key x).mp ⟨(assign_projects s x t).mpr ⟨j, hx⟩, hvx⟩
    subst x
    have hji := (s e).injective (show s e j = s e i from Subtype.ext (hx.trans hi.symm))
    rw [hji]
  · intro h
    cases h
    exact ⟨hi, hv⟩

/-- All colourings projecting to a given indexed cover are perfect on
each colour. Both copies are labelled, as are the six matchings. -/
theorem count_lifts [Fintype E] {ends : E → Sym2 V} (M : Fin 6 → Finset E)
    (hm : ∀ t, IsPerfectMatching ends (M t)) (htwo : ∀ e, (labels M e).card = 2) :
    {f | ProjectsTo M f ∧ ∀ t, IsPerfectMatching (doubled ends)
      (univ.filter fun d => f d = t)}.ncard = 2 ^ Fintype.card E := by
  have he : {f | ProjectsTo M f ∧ ∀ t, IsPerfectMatching (doubled ends)
      (univ.filter fun d => f d = t)} = {f | ProjectsTo M f} := by
    apply Set.ext
    intro f
    refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
    rw [← range_assign M htwo] at h
    obtain ⟨s, rfl⟩ := h
    exact assign_matching hm s
  rw [he, count_assignments M htwo]

theorem cover_iff_six [Fintype E] [Fintype V] (ends : E → Sym2 V) :
    HasBergeFulkersonCover ends ↔
      ∃ f : E × Fin 2 → Fin 6, ∀ t, IsPerfectMatching (doubled ends)
        (univ.filter fun d => f d = t) := by
  constructor
  · rintro ⟨M, hm, htwo⟩
    let s : Assignments M := fun e =>
      (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact htwo e)).symm
    exact ⟨assign s, assign_matching hm s⟩
  · rintro ⟨f, hf⟩
    exact bergeFulkerson_of_six ends f hf

end BergeFulkersonForest
