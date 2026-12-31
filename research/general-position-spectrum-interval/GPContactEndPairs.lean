import GPContactEndReach

/-! # Pair constraints along the two paths

Apply the collinearity counts in GPModuleRoutes.lean with the distance
from w to each vertex of B supplied by the original orientation D.
-/

namespace GPInterval.Rank.Pair.Top.ContactEnd.Arc
open Finset Two
open ModuleArc (joined)

variable {V : Type*} [DecidableEq V] {U D E : Arcs V} {A B S T : Finset V}
    {r s : V → ℕ} {L R w f h : V}

/-- Every selected point is first or last in the induced order. -/
private theorem line_bound (gen : General E S) (sub : T ⊆ S)
    (inj : ∀ x ∈ T, ∀ y ∈ T, r x = r y → x = y)
    (geo : ∀ x ∈ T, ∀ y ∈ T, r x ≤ r y → Geo E x y (r y - r x)) :
    T.card ≤ 2 := by
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨u, hu, low⟩ := exists_min_image T r (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨v, hv, high⟩ := exists_max_image T r (nonempty_iff_ne_empty.mpr empty)
  have ends : T ⊆ {u, v} := by
    intro x hx
    simp only [mem_insert, mem_singleton]
    by_contra! mid
    have ux := (low x hx).lt_of_ne fun eq => mid.1 (inj x hx u hu eq.symm)
    have xv := (high x hx).lt_of_ne fun eq => mid.2 (inj x hx v hv eq)
    exact gen u (sub hu) x (sub hx) v (sub hv) mid.1.symm mid.2
      (ne_of_apply_ne r (ux.trans xv).ne) (joined (geo _ hu _ hx ux.le)
        (geo _ hx _ hv xv.le) (geo _ hu _ hv (ux.trans xv).le) (by omega))
  exact (card_le_card ends).trans card_le_two

variable [Fintype V] (d : Arc U D A B r s L R w f h)
include d

/-- A common bound before and after changing an endpoint. The set T
contains the vertices of A that retain their forward distances. -/
theorem pair_bounds (sub : T ⊆ A) (gen : General E S)
    (aa : ∀ x ∈ T, ∀ y ∈ T, r x ≤ r y → Geo E x y (r y - r x))
    (bb : ∀ x ∈ B, ∀ y ∈ B, s x ≤ s y → Geo E x y (s y - s x))
    (ab : ∀ x ∈ T, ∀ y ∈ B, r x ≤ r w →
      Geo E x y (r w - r x + len D w y))
    (ba : ∀ x ∈ B, ∀ y ∈ T, r w ≤ r y →
      Geo E x y (B.card - s x + (r y - r w))) :
    (S ∩ T).card ≤ 2 ∧ (S ∩ B).card ≤ 2 ∧
    (∀ a ∈ S ∩ T, ∀ c ∈ S ∩ T, ∀ b ∈ S ∩ B, r a < r c → r a < r w ∧ r w < r c) ∧
    (∀ c ∈ S ∩ T, r w ≤ r c → (S ∩ B).card ≤ 1) := by
  have sep {x y} (hx : x ∈ T) (hy : y ∈ B) : x ≠ y :=
    fun eq => disjoint_left.mp d.dis (sub hx) (eq.symm ▸ hy)
  refine ⟨line_bound (r := r) gen inter_subset_left
    (fun _ hx _ hy => d.left.inj _ (sub (mem_inter.mp hx).2) _ (sub (mem_inter.mp hy).2))
    (fun _ hx _ hy => aa _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2),
    line_bound (r := s) gen inter_subset_left
      (fun _ hx _ hy => d.right.inj _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2)
      (fun _ hx _ hy => bb _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2), ?_, ?_⟩
  · intro a ha c hc b hb ac
    obtain ⟨as', at'⟩ := mem_inter.mp ha
    obtain ⟨cs, ct⟩ := mem_inter.mp hc
    obtain ⟨bs, bt⟩ := mem_inter.mp hb
    have ne := ne_of_apply_ne r ac.ne
    have mid := aa a at' c ct ac.le
    constructor
    · refine lt_of_not_ge fun wa => gen b bs a as' c cs (sep at' bt).symm ne (sep ct bt).symm ?_
      exact joined (ba b bt a at' wa) mid (ba b bt c ct (by omega)) (by omega)
    refine lt_of_not_ge fun cw => gen a as' c cs b bs ne (sep ct bt) (sep at' bt) ?_
    exact joined mid (ab c ct b bt cw) (ab a at' b bt (by omega)) (by omega)
  intro c hc wc
  obtain ⟨cs, ct⟩ := mem_inter.mp hc
  have no (x) (hx : x ∈ S ∩ B) (y) (hy : y ∈ S ∩ B) (xy : s x < s y) : False := by
    obtain ⟨xs, xb⟩ := mem_inter.mp hx
    obtain ⟨ys, yb⟩ := mem_inter.mp hy
    have := d.right.lt y yb
    exact gen x xs y ys c cs (ne_of_apply_ne s xy.ne) (sep ct yb).symm (sep ct xb).symm
      (joined (bb x xb y yb xy.le) (ba y yb c ct wc) (ba x xb c ct wc) (by omega))
  apply card_le_one.mpr
  intro x hx y hy
  exact d.right.inj _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2
    (le_antisymm (le_of_not_gt (no y hy x hx)) (le_of_not_gt (no x hx y hy)))

theorem base_pairs (gen : General D S) :
    (S ∩ A).card ≤ 2 ∧ (S ∩ B).card ≤ 2 ∧
    (∀ a ∈ S ∩ A, ∀ c ∈ S ∩ A, ∀ b ∈ S ∩ B, r a < r c → r a < r w ∧ r w < r c) ∧
    (∀ c ∈ S ∩ A, r w ≤ r c → (S ∩ B).card ≤ 1) :=
  d.pair_bounds (Subset.refl A) gen (fun _ ha _ hb => d.geoA ha hb)
    (fun _ ha _ hb => d.geoB ha hb) (fun _ ha _ hb => d.geoAB ha hb)
    (fun _ ha _ hb => d.geoBA ha hb)

end GPInterval.Rank.Pair.Top.ContactEnd.Arc
