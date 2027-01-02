import Conjectures.Erdos813LocalTriangle.Counts

/-!
# Edges among the rows, equation (12)

The center of a configuration is moved to an endpoint of the counted edge.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

/-- Labels at the new center `u` outside the isolated class with a contributing support. -/
def far (G : SimpleGraph V) (X : V → Finset V) (u : V) : Finset V :=
  univ.filter fun z => z ≠ u ∧ z ∉ iso G u ∧
    ∃ v w, G.Adj v w ∧ G.Adj u v ∧ G.Adj u w ∧ z ∈ X v ∧ z ∈ X w

lemma supp_of_mem {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {u v w z : V} (h1 : G.Adj v w)
    (h2 : G.Adj u v) (h3 : G.Adj u w) (h4 : z ∈ X v) (h5 : z ∈ X w) : Supp G u z v w :=
  ⟨h1, h2, h3, (mem_nb.1 (hX v h4)).symm, (mem_nb.1 (hX w h5)).symm⟩

theorem Good.card_far (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) (u : V) :
    #(far G X u) ≤ A * (2 * A + 1) := by
  refine card_le_of_degree G _ _ _ (fun T _ hT => h.ind T hT) fun z hz => ?_
  obtain ⟨-, hzu, -, v, w, h1, h2, h3, h4, h5⟩ := mem_filter.1 hz
  have hzv := mem_nb.1 (hX v h4)
  have hzw := mem_nb.1 (hX w h5)
  have hsub : nb G z ∩ far G X u ⊆ (nb G z ∩ nb G v) ∪ (nb G z ∩ nb G w) := by
    intro z' hz'
    obtain ⟨ha, hz'⟩ := mem_inter.1 hz'
    obtain ⟨-, hzu', -, v', w', k1, k2, k3, k4, k5⟩ := mem_filter.1 hz'
    have hv' := hX v' k4
    have hw' := hX w' k5
    rw [← inter_union_distrib_left]
    refine mem_inter.2 ⟨ha, ?_⟩
    rcases h.meet hzu hzu' (supp_of_mem hX h1 h2 h3 h4 h5) (supp_of_mem hX k1 k2 k3 k4 k5)
      (mem_nb.1 ha) with e | e | e | e
    · exact mem_union_left _ (e ▸ hv')
    · exact mem_union_left _ (e ▸ hw')
    · exact mem_union_right _ (e ▸ hv')
    · exact mem_union_right _ (e ▸ hw')
  have := card_le_card hsub
  have := card_union_le (nb G z ∩ nb G v) (nb G z ∩ nb G w)
  have := h.common hzv.symm
  have := h.common hzw.symm
  omega

/-- The total weight of the supports of one label outside the isolated class. -/
theorem Good.far_weight (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) (L : ℕ)
    (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) {u z : V} (hz : z ∈ far G X u) :
    ∑ v ∈ nb G u, ∑ w ∈ nb G u ∩ nb G v, (if z ∈ X v ∧ z ∈ X w then tt X v w else 0) ≤ 4 * L := by
  obtain ⟨-, hzu, hzi, -⟩ := mem_filter.1 hz
  obtain ⟨x, y, hxy⟩ := h.cover hzu hzi
  let g : V → V → ℕ := fun v w => if G.Adj v w ∧ z ∈ X v ∧ z ∈ X w then tt X v w else 0
  have gsymm : ∀ v w, g v w = g w v := by
    intro v w
    simp only [g, tt_comm X v w, G.adj_comm v w]
    congr 1
    simp only [eq_iff_iff]; tauto
  have hg : ∀ x, ∑ w, g x w ≤ L := by
    intro x
    by_cases hx : z ∈ X x
    · refine le_trans (le_of_eq ?_) (hL x z hx)
      rw [LL, nb, filter_filter, sum_filter]
      exact sum_congr rfl fun w _ => by simp [g, hx]
    · simp [g, hx]
  have hpt : ∀ v ∈ nb G u, ∀ w ∈ nb G u ∩ nb G v,
      (if z ∈ X v ∧ z ∈ X w then tt X v w else 0) ≤
      ((if x = v then g v w else 0) + if x = w then g v w else 0) +
      ((if y = v then g v w else 0) + if y = w then g v w else 0) := by
    intro v hv w hw
    obtain ⟨hw, hvw⟩ := mem_inter.1 hw
    have hvw := mem_nb.1 hvw
    by_cases hc : z ∈ X v ∧ z ∈ X w
    · have e : g v w = tt X v w := by simp [g, hvw, hc]
      rw [ite_eq_left hc, e]
      rcases hxy v w (supp_of_mem hX hvw (mem_nb.1 hv) (mem_nb.1 hw) hc.1 hc.2) with r | r | r | r <;>
        rw [ite_eq_left r] <;> omega
    · simp [hc]
  have hs1 : ∀ x, ∑ v, ∑ w, (if x = v then g v w else 0) ≤ L := by
    intro x
    rw [sum_comm]
    simpa using hg x
  have hs2 : ∀ x, ∑ v, ∑ w, (if x = w then g v w else 0) ≤ L := by
    intro x
    simp only [gsymm _ x, sum_ite_eq, mem_univ, ite_true]
    exact hg x
  calc _ ≤ ∑ v ∈ nb G u, ∑ w ∈ nb G u ∩ nb G v, _ :=
        sum_le_sum fun v hv => sum_le_sum fun w hw => hpt v hv w hw
    _ ≤ ∑ v, ∑ w, (((if x = v then g v w else 0) + if x = w then g v w else 0) +
          ((if y = v then g v w else 0) + if y = w then g v w else 0)) :=
        (sum_le_sum fun v _ => sum_le_sum_of_subset (subset_univ _)).trans
          (sum_le_sum_of_subset (subset_univ _))
    _ ≤ _ := by
        simp only [sum_add_distrib]
        have := hs1 x
        have := hs1 y
        have := hs2 x
        have := hs2 y
        omega

/-- Equation (12) with the degree bound `A`, over ordered pairs. -/
theorem Good.edges_among (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u)
    (R : V → Finset V) (hR : ∀ v, R v ⊆ nb G v) (hsym : ∀ u v, u ∈ R v → v ∈ R u) (L : ℕ)
    (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) :
    ∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, tt X v w * (tt X v w - 1) ≤
      L * P1 G X R + 12 * L * A ^ 2 * Fintype.card V := by
  have e : ∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, tt X v w * (tt X v w - 1) =
      ∑ u, ∑ v ∈ R u, ∑ w ∈ nb G u ∩ R v, tt X v w * (tt X v w - 1) :=
    sum_comm' fun u v => by
      simp only [mem_univ, true_and, and_true]
      exact ⟨hsym _ _, hsym _ _⟩
  rw [e, P1, mul_sum, mul_comm (12 * L * A ^ 2), ← card_univ, ← smul_eq_mul (#univ), ← sum_const,
    ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  have hpt : ∀ v ∈ R u, ∀ w ∈ nb G u ∩ nb G v, tt X v w * (tt X v w - 1) ≤
      ∑ z ∈ iso G u ∩ X v, (if z ∈ X w then tt X v w else 0) +
      ∑ z ∈ far G X u, if z ∈ X v ∧ z ∈ X w then tt X v w else 0 := by
    intro v hv w hw
    obtain ⟨hw, hvw⟩ := mem_inter.1 hw
    rw [← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, ← add_mul,
      mul_comm]
    gcongr
    refine le_trans (pred_card_le_card_erase (a := u)) ?_
    refine le_trans (card_le_card fun z hz => ?_) (card_union_le _ _)
    obtain ⟨hzu, hz⟩ := mem_erase.1 hz
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    by_cases hi : z ∈ iso G u
    · exact mem_union_left _ (by simp [hi, h1, h2])
    · refine mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hzu, hi, v, w, ?_⟩, h1, h2⟩)
      exact ⟨mem_nb.1 hvw, mem_nb.1 (hR u hv), mem_nb.1 hw, h1, h2⟩
  calc ∑ v ∈ R u, ∑ w ∈ nb G u ∩ R v, tt X v w * (tt X v w - 1)
      ≤ ∑ v ∈ R u, ∑ w ∈ nb G u ∩ nb G v, tt X v w * (tt X v w - 1) :=
        sum_le_sum fun v _ => sum_le_sum_of_subset (inter_subset_inter_left (hR v))
    _ ≤ ∑ v ∈ R u, ∑ w ∈ nb G u ∩ nb G v, _ :=
        sum_le_sum fun v hv => sum_le_sum fun w hw => hpt v hv w hw
    _ = ∑ v ∈ R u, ∑ w ∈ nb G u ∩ nb G v, ∑ z ∈ iso G u ∩ X v, (if z ∈ X w then tt X v w else 0) +
        ∑ v ∈ R u, ∑ w ∈ nb G u ∩ nb G v, ∑ z ∈ far G X u,
          (if z ∈ X v ∧ z ∈ X w then tt X v w else 0) := by
        simp only [sum_add_distrib]
    _ ≤ L * ∑ v ∈ R u, bb G X u v + 12 * L * A ^ 2 := by
        refine Nat.add_le_add ?_ ?_
        · rw [mul_sum]
          refine sum_le_sum fun v _ => ?_
          rw [sum_comm, bb, mul_comm, ← smul_eq_mul]
          refine sum_le_card_nsmul _ _ _ fun z hz => ?_
          refine le_trans ?_ (hL v z (mem_inter.1 hz).2)
          rw [LL, sum_filter]
          exact sum_le_sum_of_subset inter_subset_right
        · calc _ = ∑ z ∈ far G X u, ∑ v ∈ R u, ∑ w ∈ nb G u ∩ nb G v,
                  (if z ∈ X v ∧ z ∈ X w then tt X v w else 0) := by
                rw [sum_comm]; exact sum_congr rfl fun v _ => sum_comm
            _ ≤ ∑ z ∈ far G X u, 4 * L := by
                refine sum_le_sum fun z hz => ?_
                exact (sum_le_sum_of_subset (hR u)).trans (h.far_weight hX L hL hz)
            _ ≤ (A * (2 * A + 1)) * (4 * L) := by
                rw [sum_const, smul_eq_mul]; gcongr; exact h.card_far hX u
            _ ≤ (3 * A ^ 2) * (4 * L) := by
                have := Nat.le_self_pow two_ne_zero A
                exact Nat.mul_le_mul_right _ (by nlinarith)
            _ = _ := by ring

end Erdos813LocalTriangle
