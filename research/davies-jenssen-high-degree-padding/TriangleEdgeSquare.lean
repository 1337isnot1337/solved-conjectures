import TriangleEdgeLow

/-! Neighbourhood comparisons in graphs without four-cycles. -/

open Finset SimpleGraph
open scoped Classical
namespace TriangleFreeIndependenceRatio.Edge
noncomputable section

universe u
variable {V : Type u} {G : SimpleGraph V} {S T A B : Finset V} {v w x y z : V}

/-- Every degree-two vertex has only degree-two neighbours. -/
def Paired (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ v ∈ S, d G S v = 2 → ∀ x ∈ nb G S v, d G S x = 2

/-- With a common cap on the weight at degree two, two adjacent
degree-two vertices would force a square if one sees a vertex of degree three. -/
theorem pairing (ht : G.CliqueFree 3) (sq : NoSquare G S) (low : MinDegreeAtLeast G S 2)
    (cap : ∀ v ∈ S, d G S v = 2 → weight G S v ≤ 5)
    (child : ∀ v ∈ S, d G S v = 2 → weight G S v = 5 →
      MinDegreeAtLeast G (rest G S v) 2 ∧ Paired G (rest G S v)) : Paired G S := by
  intro v hv dv t ht'
  obtain ⟨hts, vt⟩ := mem_nb.mp ht'
  by_contra ne
  obtain ⟨x, hx, vx, xt, nv, wv⟩ := two dv hts vt
  have vc := cap v hv dv
  have t₀ := low t hts
  have x₀ := low x hx
  have dx : d G S x = 2 := by omega
  have dt : d G S t = 3 := by omega
  obtain ⟨y, hy, xy, yv, nx, wx⟩ := two dx hv vx.symm
  have lm := (child v hv dv (by omega)).1
  have yr := outside ht vx xy hy yv
  have y₂ := lm _ yr
  have y₁ := lost (smaller G hv).1 hx (away vx) xy.symm
  have xc := cap x hx dx
  obtain ⟨lx, px⟩ := child x hx dx (by omega)
  have tr := outside ht vx.symm vt hts xt.symm
  have lt := lx _ tr
  have tt := lost (smaller G hx).1 hv (away vx.symm) vt.symm
  have et : d G (rest G S x) t = 2 := by omega
  have yt : y ≠ t := by
    intro he
    exact no_tri ht vx vt (he ▸ xy)
  have force : ∀ z ∈ (nb G S t).erase v, G.Adj y z := by
    intro z hz
    obtain ⟨zv, hz⟩ := mem_erase.mp hz
    obtain ⟨hz, tz⟩ := mem_nb.mp hz
    have zr := outside ht vt tz hz zv
    have z₂ := lm _ zr
    have z₁ := lost (smaller G hv).1 hts (away vt) tz.symm
    have zx : z ≠ x := fun he => no_tri ht vt vx (he ▸ tz)
    have xz : ¬ G.Adj x z := by
      intro xz
      exact xt (sq v hv z hz zv.symm x hx t hts vx vt xz.symm tz.symm)
    have zr' : z ∈ rest G S x := mem_rest.mpr ⟨hz, zx, xz⟩
    have dz := px _ tr et _ (mem_nb.mpr ⟨zr', tz⟩)
    by_contra h
    have de : d G (rest G S x) z = d G S z := by
      apply d_same (smaller G hx).1
      intro a ha za
      apply mem_sdiff.mpr
      refine ⟨ha, ?_⟩
      rw [nx]
      simp only [mem_insert, mem_singleton]
      rintro (rfl|rfl|rfl)
      · exact xz za.symm
      · exact (mem_rest.mp zr).2.2 za.symm
      · exact h za.symm
    omega
  have tv : v ∈ nb G S t := mem_nb.mpr ⟨hv, vt.symm⟩
  have h₂ : #((nb G S t).erase v) = 2 := by
    rw [card_erase_of_mem tv, show #(nb G S t) = 3 from dt]
  obtain ⟨a, c, ac, eq⟩ := card_eq_two.mp h₂
  have ha : a ∈ (nb G S t).erase v := by simp [eq]
  have hc : c ∈ (nb G S t).erase v := by simp [eq]
  obtain ⟨as', ta⟩ := mem_nb.mp (mem_erase.mp ha).2
  obtain ⟨cs, tc⟩ := mem_nb.mp (mem_erase.mp hc).2
  exact ac (sq y hy t hts yt a as' c cs (force a ha) (force c hc) ta tc)

/-- At minimum degree two each neighbour of v has a neighbour outside the deleted star. -/
theorem next_point (ht : G.CliqueFree 3) (low : MinDegreeAtLeast G S 2)
    (hx : x ∈ S) (vx : G.Adj v x) :
    ∃ y ∈ rest G S v, G.Adj x y := by
  obtain ⟨y, hy, ne⟩ := exists_mem_ne (show 1 < #(nb G S x) from low x hx) v
  obtain ⟨hy, xy⟩ := mem_nb.mp hy
  exact ⟨y, outside ht vx xy hy ne, xy⟩

theorem cannot_stay_four (ht : G.CliqueFree 3) (low : MinDegreeAtLeast G S 2) (high : MaxDegreeAtMost G S 4)
    (hv : v ∈ S) (h : MinDegreeAtLeast G (rest G S v) 4) : False := by
  obtain ⟨x, hx, _⟩ := exists_mem_ne (show 1 < #(nb G S v) from low v hv) v
  obtain ⟨hx, vx⟩ := mem_nb.mp hx
  obtain ⟨y, hy, xy⟩ := next_point ht low hx vx
  have a := lost (smaller G hv).1 hx (away vx) xy.symm
  have c := high y (mem_rest.mp hy).1
  have k := h y hy
  omega

theorem restrict_two (h : MinDegreeAtLeast G S 3) : MinDegreeAtLeast G S 2 :=
  fun x hx => le_trans (by decide) (h x hx)

end
end TriangleFreeIndependenceRatio.Edge
