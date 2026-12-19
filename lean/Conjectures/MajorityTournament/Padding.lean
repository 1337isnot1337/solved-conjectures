module

public import Conjectures.MajorityTournament.Index
public import Mathlib.Data.Finset.Sum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Removing the divisibility and size conditions

Add a totally ordered set of new vertices that beat all old vertices.
This preserves every old row. The added vertices have degree greater than
three as soon as a nonempty reduced instance is padded.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament
open Finset
open scoped Classical

variable {α : Type*} {V : Finset α} {G : α → α → Prop}

namespace Extension
def vertexSet (V : Finset α) (k : ℕ) := V.disjSum (range k)

def edge (G : α → α → Prop) : α ⊕ ℕ → α ⊕ ℕ → Prop
  | .inl u, .inl v => G u v
  | .inl _, .inr _ => False
  | .inr _, .inl _ => True
  | .inr u, .inr v => v < u

theorem tournament (h : Tournament V G) (k : ℕ) :
    Tournament (vertexSet V k) (edge G) := by
  constructor
  · rintro (v|v) hv
    · exact h.loopless v (inl_mem_disjSum.mp hv)
    · exact Nat.lt_irrefl _
  · rintro (x|x) hx (y|y) hy hxy
    · exact h.pair x (inl_mem_disjSum.mp hx) y (inl_mem_disjSum.mp hy)
        (fun e => hxy (congrArg Sum.inl e))
    · simp [edge]
    · simp [edge]
    · have : x ≠ y := fun e => hxy (congrArg Sum.inr e)
      simp only [edge]
      omega

theorem wins_old (V : Finset α) (G : α → α → Prop) (k : ℕ) (x : α) :
    (wins V G x).image (Sum.inl : α → α ⊕ ℕ) =
    wins (vertexSet V k) (edge G) (.inl x) := by
  ext (v|v) <;> simp [wins, vertexSet, edge]

theorem degree_old (V : Finset α) (G : α → α → Prop) (k : ℕ) (x : α) :
    deg (vertexSet V k) (edge G) (.inl x) = deg V G x := by
  unfold deg
  rw [← wins_old, card_image_of_injective _ Sum.inl_injective]

theorem degree_new (V : Finset α) (G : α → α → Prop) (k i : ℕ) :
    V.card ≤ deg (vertexSet V k) (edge G) (.inr i) := by
  refine card_le_card_of_injOn (Sum.inl : α → α ⊕ ℕ) ?_ Sum.inl_injective.injOn
  intro x hx
  exact mem_filter.mpr ⟨inl_mem_disjSum.mpr hx, trivial⟩

theorem size (h : Tournament V G) (hr : Reduced V G) (ne : V.Nonempty) :
    4 ≤ V.card := by
  obtain ⟨x,hx⟩ := ne
  have hs : wins V G x ⊆ V := filter_subset _ _
  have hss : wins V G x ⊂ V :=
    (ssubset_iff_of_subset hs).mpr ⟨x, hx, fun q => h.loopless x hx (mem_filter.mp q).2⟩
  exact lt_of_le_of_lt (hr.1 x hx) (card_lt_card hss)

theorem reduced (hr : Reduced V G) (hs : 4 ≤ V.card) (k : ℕ) :
    Reduced (vertexSet V k) (edge G) := by
  have hnew : ∀ j, 4 ≤ deg (vertexSet V k) (edge G) (.inr j) :=
    fun j => hs.trans (degree_new V G k j)
  constructor
  · rintro (x|x) hx
    · rw [degree_old]
      exact hr.1 x (inl_mem_disjSum.mp hx)
    · exact Nat.le_trans (by decide : 3 ≤ 4) (hnew x)
  · rintro (x|x) hx (y|y) hy ex ey
    · rw [degree_old] at ex ey
      exact congrArg Sum.inl (hr.2 x (inl_mem_disjSum.mp hx) y (inl_mem_disjSum.mp hy) ex ey)
    · have := hnew y
      omega
    · have := hnew x
      omega
    · have := hnew x
      omega

theorem restrict_score (V : Finset α) (G : α → α → Prop) (k : ℕ) (c : α ⊕ ℕ → Color) :
    score V G (c ∘ Sum.inl) ≤ score (vertexSet V k) (edge G) c := by
  have incl : V.image (Sum.inl : α → α ⊕ ℕ) ⊆ vertexSet V k := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact inl_mem_disjSum.mpr hx
  calc
    _ = ∑ x ∈ V, rowScore (vertexSet V k) (edge G) c (.inl x) := by
      apply sum_congr rfl
      intro x hx
      exact (image_row Sum.inl_injective.injOn hx (wins_old V G k x)
        (c := c ∘ Sum.inl) (d := c) (fun _ _ => rfl)).symm
    _ = ∑ y ∈ V.image Sum.inl, rowScore (vertexSet V k) (edge G) c y :=
      (sum_image Sum.inl_injective.injOn).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => Nat.zero_le _)

end Extension

/-- Restriction to the original vertices preserves the starting score bound. -/
theorem start_of_ordered (h : Tournament V G) (hr : Reduced V G)
    (ordered : ∀ (m : ℕ), 160 ≤ m → ∀ H : ℕ → ℕ → Prop, Ordered (3*m) H →
      Reduced (range (3*m)) H → ∃ c : ℕ → Color, score (range (3*m)) H c ≤ 18) :
    ∃ c : α → Color, score V G c ≤ 18 := by
  by_cases ne : V.Nonempty
  · let m := V.card + 160
    let k := 3*m - V.card
    have ek : (Extension.vertexSet V k).card = 3*m := by
      simp only [Extension.vertexSet, card_disjSum, card_range]
      unfold k m
      omega
    have ht := Extension.tournament h k
    have hr' := Extension.reduced hr (Extension.size h hr ne) k
    let _ : Inhabited (α ⊕ ℕ) := ⟨Sum.inr 0⟩
    obtain ⟨f,hb,ho⟩ := Insertion.order_exists _ ht
    rw [ek] at hb ho
    obtain ⟨c,hc⟩ := ordered m (by unfold m; omega) _ ho (pull_reduced hb hr')
    obtain ⟨d,hd⟩ := push_score hb (Extension.edge G) c
    exact ⟨d ∘ Sum.inl, (Extension.restrict_score V G k d).trans (hd.le.trans hc)⟩
  · refine ⟨fun _ => 0,?_⟩
    simp only [score,not_nonempty_iff_eq_empty.mp ne, sum_empty, Nat.zero_le]

end MajorityTournament
