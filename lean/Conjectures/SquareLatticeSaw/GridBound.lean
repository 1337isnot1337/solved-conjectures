import Conjectures.SquareLatticeSaw.Grid
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Section 3, conclusion: `μ ≤ b_w [(2d)^2 w^{2d}]^{1/w}`

For a fixed grid, the walks of length `m` from `x` with exactly `K` cuts have weight at most
`2d N^2 B^K` at `z = z_w`, with `N` a constant depending only on `d, w` and
`B = (2d)^2 w^{2d}`. Avoidance between different pieces is dropped.
-/

namespace SquareLatticeSaw

open Finset Filter Topology

variable {d : ℕ}

theorem sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    have h := sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t i ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

section Grid

variable (o : Pt d) (w : ℕ)

/-- Walks of length `m` from `y` with exactly `K` cut edges. -/
noncomputable def cutSaws (y : Pt d) (m K : ℕ) : Finset (List (Pt d)) :=
  (saws y m).filter fun γ => cuts o w γ = K

/-- Walks inside the cell of `x`, starting at `x`. -/
noncomputable def cellSaws (x : Pt d) : Finset (List (Pt d)) := sawsIn (box (corner o w x) w) x

/-- The next entry vertex after a piece `α` and an exit direction `e`. -/
def nextEntry (x : Pt d) (p : List (Pt d) × (Fin d × Bool)) : Pt d := p.1.getLastD x + dir p.2

/-- The exit weight `∑_{α, e cut} z^{|α|+1}` of the cell of `x`. -/
noncomputable def exitWeight (z : ℝ) (x : Pt d) : ℝ :=
  ∑ p ∈ cellSaws o w x ×ˢ (univ : Finset (Fin d × Bool)),
    if Cut o w (p.1.getLastD x) (nextEntry x p) then z ^ (len p.1 + 1) else 0

end Grid

theorem mem_cellSaws_of_cuts_zero {o : Pt d} {w : ℕ} (hw : 1 ≤ w) {x : Pt d} {γ : List (Pt d)}
    (hs : IsSAW x γ) (h0 : cuts o w γ = 0) : γ ∈ cellSaws o w x := by
  obtain ⟨t, rfl⟩ := hs.eq_cons
  refine mem_sawsIn.mpr ⟨hs, fun v hv => ?_⟩
  have hc := cuts_zero_cellOf h0 v hv
  rw [← corner_eq_of_cellOf hc]
  exact mem_box_corner hw v

/-- One step of the decomposition at the first cut. -/
theorem cutSaws_succ_subset {o : Pt d} {w : ℕ} (hw : 1 ≤ w) (x : Pt d) (m K : ℕ) :
    cutSaws o w x m (K + 1) ⊆ (cellSaws o w x ×ˢ (univ : Finset (Fin d × Bool))).biUnion fun p =>
      if Cut o w (p.1.getLastD x) (nextEntry x p) then
        (cutSaws o w (nextEntry x p) (m - len p.1 - 1) K).image (p.1 ++ ·) else ∅ := by
  classical
  intro γ hγ
  obtain ⟨hγ1, hcut⟩ := mem_filter.mp hγ
  obtain ⟨hs, hl⟩ := mem_saws.mp hγ1
  obtain ⟨i, hi, h0, hc, h3⟩ := first_cut (o := o) (w := w) γ (by omega)
  have hadj : Adj γ[i] γ[i + 1] := List.isChain_iff_getElem.mp hs.2.1 i hi
  obtain ⟨e, he⟩ := hadj
  set α := γ.take (i + 1)
  have hα : α.getLastD x = γ[i] := getLastD_take (by omega) x
  have hlenα : len α = i := by simp [α, len]; omega
  refine mem_biUnion.mpr ⟨(α, e), mem_product.mpr ⟨?_, mem_univ _⟩, ?_⟩
  · exact mem_cellSaws_of_cuts_zero hw (hs.take _ (by omega)) h0
  · have hcut' : Cut o w (α.getLastD x) (nextEntry x (α, e)) := by
      simp only [nextEntry, hα, ← he]; exact hc
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcut')]
    refine mem_image.mpr ⟨γ.drop (i + 1), mem_filter.mpr ⟨mem_saws.mpr ⟨?_, ?_⟩, by omega⟩,
      List.take_append_drop _ _⟩
    · have : nextEntry x (α, e) = γ[i + 1] := by simp only [nextEntry, hα, he]
      rw [this]; exact hs.drop _ hi
    · simp only [List.length_drop, hlenα]; omega

theorem crude_one_le (hd : 1 ≤ d) {w : ℕ} (hw : 1 ≤ w) : 1 ≤ crude d w := by
  unfold crude
  have h : 0 ∈ range (w ^ d) := mem_range.mpr (pow_pos (by omega) _)
  calc (1 : ℝ) = ((2 * d : ℕ) : ℝ) ^ 0 := by simp
    _ ≤ _ := single_le_sum (f := fun n => ((2 * d : ℕ) : ℝ) ^ n) (fun n _ => by positivity) h

theorem card_cellSaws_le (o : Pt d) (w : ℕ) (x : Pt d) :
    ((cellSaws o w x).card : ℝ) ≤ crude d w := by
  have := card_sawsIn_le (box (corner o w x) w) x
  rw [card_box] at this
  unfold crude
  exact_mod_cast this

theorem W_cellSaws_le {o : Pt d} {w : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (x : Pt d) :
    W z (cellSaws o w x) ≤ crude d w := by
  refine le_trans ?_ (card_cellSaws_le o w x)
  unfold W
  calc ∑ γ ∈ cellSaws o w x, wt z γ ≤ ∑ _γ ∈ cellSaws o w x, (1 : ℝ) :=
        sum_le_sum fun γ _ => pow_le_one₀ hz0 hz1
    _ = _ := by simp

theorem exitWeight_le_crude {o : Pt d} {w : ℕ} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (x : Pt d) :
    exitWeight o w z x ≤ 2 * d * crude d w := by
  unfold exitWeight
  calc _ ≤ ∑ _p ∈ cellSaws o w x ×ˢ (univ : Finset (Fin d × Bool)), (1 : ℝ) := by
        refine sum_le_sum fun p _ => ?_
        split_ifs
        · exact pow_le_one₀ hz0 hz1
        · exact zero_le_one
    _ = (cellSaws o w x).card * (2 * d) := by
        rw [sum_const, card_product, card_univ, Fintype.card_prod, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ crude d w * (2 * d) := by gcongr; exact card_cellSaws_le o w x
    _ = _ := by ring

theorem exitWeight_nonneg (o : Pt d) (w : ℕ) {z : ℝ} (hz0 : 0 ≤ z) (x : Pt d) :
    0 ≤ exitWeight o w z x :=
  sum_nonneg fun p _ => by split_ifs <;> positivity

theorem getLastD_mem_of_mem_cellSaws {o : Pt d} {w : ℕ} {x : Pt d} {α : List (Pt d)}
    (hα : α ∈ cellSaws o w x) : α.getLastD x ∈ box (corner o w x) w ∧ α.getLastD x ∈ α := by
  obtain ⟨hs, hb⟩ := mem_sawsIn.mp hα
  obtain ⟨t, rfl⟩ := hs.eq_cons
  have : (x :: t).getLastD x ∈ x :: t := by
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
    exact List.getLast_mem _
  exact ⟨hb _ this, this⟩

/-- Exit sums over a subfamily `G` of the pieces of a cell, grouped by the exit vertex:
`|R| · M · 2d z`, where `R` contains all last vertices and `M` bounds the weight of the
pieces of `G` ending at any face vertex. -/
theorem exit_sum_le {o : Pt d} {w : ℕ} (hw : 1 ≤ w) {x : Pt d} {z : ℝ} (hz : 0 ≤ z)
    (G : Finset (List (Pt d))) (hG : G ⊆ cellSaws o w x) (R : Finset (Pt d))
    (hR : ∀ α ∈ G, α.getLastD x ∈ R) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q, OnFace (corner o w x) w q → W z (G.filter fun α => α.getLastD x = q) ≤ M) :
    ∑ p ∈ G ×ˢ (univ : Finset (Fin d × Bool)),
      (if Cut o w (p.1.getLastD x) (nextEntry x p) then z ^ (len p.1 + 1) else 0) ≤
      R.card * (M * (2 * d * z)) := by
  classical
  rw [sum_product, ← sum_fiberwise_of_maps_to hR]
  calc ∑ q ∈ R, ∑ α ∈ G with α.getLastD x = q,
        ∑ e : Fin d × Bool, (if Cut o w (α.getLastD x) (nextEntry x (α, e))
          then z ^ (len α + 1) else 0)
      ≤ ∑ _q ∈ R, M * (2 * d * z) := by
        refine sum_le_sum fun q hq => ?_
        have e1 : ∀ α ∈ G.filter (fun α => α.getLastD x = q),
            ∑ e : Fin d × Bool, (if Cut o w (α.getLastD x) (nextEntry x (α, e))
              then z ^ (len α + 1) else 0) =
            wt z α * (z * ((univ : Finset (Fin d × Bool)).filter
              fun e => Cut o w q (q + dir e)).card) := by
          intro α hα
          have hq' := (mem_filter.mp hα).2
          simp only [nextEntry, hq']
          rw [← sum_filter, sum_const, nsmul_eq_mul, wt, pow_succ]; ring
        rw [sum_congr rfl e1, ← sum_mul]
        by_cases hcut : ((univ : Finset (Fin d × Bool)).filter
            fun e => Cut o w q (q + dir e)).Nonempty
        · obtain ⟨e, he⟩ := hcut
          by_cases hG' : (G.filter fun α => α.getLastD x = q).Nonempty
          · obtain ⟨α, hα⟩ := hG'
            have hqC : q ∈ box (corner o w x) w := by
              rw [← (mem_filter.mp hα).2]
              exact (getLastD_mem_of_mem_cellSaws (hG (mem_filter.mp hα).1)).1
            have hqf := (onFace_of_cut hw (adj_add_dir q e) (mem_filter.mp he).2).1
            rw [corner_eq_of_cellOf (cellOf_eq_of_mem hw hqC)] at hqf
            have hcard : (((univ : Finset (Fin d × Bool)).filter
                fun e => Cut o w q (q + dir e)).card : ℝ) ≤ 2 * d := by
              have := card_filter_le (univ : Finset (Fin d × Bool)) fun e => Cut o w q (q + dir e)
              rw [card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at this
              exact_mod_cast (by omega : _ ≤ 2 * d)
            exact mul_le_mul (hM q hqf)
              (by rw [mul_comm _ z]; exact mul_le_mul_of_nonneg_left hcard hz)
              (by positivity) hM0
          · rw [not_nonempty_iff_eq_empty.mp hG']; simp
            positivity
        · rw [not_nonempty_iff_eq_empty.mp hcut]; simp
          positivity
    _ = R.card * (M * (2 * d * z)) := by rw [sum_const, nsmul_eq_mul]

theorem filter_last_subset_pq {o : Pt d} {w : ℕ} {x q : Pt d} {G : Finset (List (Pt d))}
    (hG : G ⊆ cellSaws o w x) :
    G.filter (fun α => α.getLastD x = q) ⊆ pq (box (corner o w x) w) x q := by
  intro α hα
  obtain ⟨hα1, hα2⟩ := mem_filter.mp hα
  obtain ⟨hs, hb⟩ := mem_sawsIn.mp (hG hα1)
  refine mem_pq.mpr ⟨⟨hs, hb⟩, ?_⟩
  obtain ⟨t, rfl⟩ := hs.eq_cons
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)] at hα2
  rw [List.getLast?_eq_some_getLast (by simp)]; simpa using hα2

/-- **Exit weight of an entry cell.** For an entry vertex on a face,
`∑_{α, e cut} z_w^{|α|+1} ≤ 2d w^{2d} b_w`. -/
theorem exitWeight_le_face {o : Pt d} {w : ℕ} (hw : 1 ≤ w) {x : Pt d}
    (hx : OnFace (corner o w x) w x) :
    exitWeight o w (zw d w) x ≤ 2 * d * (w : ℝ) ^ (2 * d) * bw d w := by
  classical
  have hz := zw_pos d w
  have hzZ : zw d w * bw d w = 1 := by simp only [bw]; exact mul_inv_cancel₀ hz.ne'
  refine (exit_sum_le hw hz.le (cellSaws o w x) (subset_refl _) (box (corner o w x) w)
    (fun α hα => (getLastD_mem_of_mem_cellSaws hα).1) (by positivity)
    (M := (w : ℝ) ^ d * bw d w ^ 2) fun q hq =>
      (W_mono hz.le (filter_last_subset_pq (subset_refl _))).trans (cell_bound hx hq)).trans ?_
  rw [card_box]; push_cast
  rw [show 2 * d = d + d by ring, pow_add]
  have : bw d w ^ 2 * zw d w = bw d w := by
    rw [sq, mul_assoc, mul_comm (bw d w) (zw d w), hzZ, mul_one]
  linear_combination (2 * d * (w : ℝ) ^ d * (w : ℝ) ^ d) * this

end SquareLatticeSaw
