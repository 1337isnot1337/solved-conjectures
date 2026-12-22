import Conjectures.ErdosFaudreeOrdmanFourSquareAdaptive
import Conjectures.ErdosFaudreeOrdmanFourSquareUniform

/-! Transfer the two square row tests to the stationary weighted cap.
All row sums can be upper bounds, while the cap and slope always use
the original dual scores. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift Packing
noncomputable section

variable {Y : Face → Face → ℝ} {x z : Face → ℝ} {S : Face → Prop}

private theorem from_rows {A r : Face → ℝ} {θ b : ℝ}
    (h : Dual (masks 4) Y) (hx : Stationary Y x)
    (hz : ∀ i, 0 ≤ z i) (supp : ∀ i, 0 < z i → 0 < x i)
    (hmass : ∀ i, mass Y z i ≤ A i) (ht : 0 ≤ θ) (hb : 0 ≤ b)
    (pos : 0 < θ + b*∑ i, z i) (nn : ∀ i, 0 ≤ r i)
    (row : ∀ i, r i + b*A i ≤ 1/7*(θ + b*∑ j, z j))
    (cell : ∀ i j, 0 < Y i j → i.card ≤ j.card →
      Covers (Y i j) (gram (system true) i j) (r i) (r j) θ) : bilinear x Y x ≤ 1/7 := by
  let w (i : Face) := b*z i
  have eq : ∑ i, w i = b * ∑ i, z i := (mul_sum _ _ _).symm
  have ev (i) : mass Y w i = b*mass Y z i := by
    simp only [mass,w,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  refine hx.star_bound (z:=w) (r:=r) h (system_coordinates true)
    (fun i => mul_nonneg hb (hz i)) (fun i hi => supp i (pos_of_mul_pos_right hi hb))
    ht (by rwa [eq]) (fun i _ => nn i) ?_ ?_
  · intro i _
    rw [eq,ev]
    exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (hmass i) hb) _) (row i)
  intro i j _ _ hp
  rcases le_total i.card j.card with le|le
  · exact cell i j hp le
  have gs : gram (system true) j i = gram (system true) i j :=
    sum_congr rfl fun _ _ => mul_comm _ _
  have co := (cell j i ((h.sym i j) ▸ hp) le).flip
  rw [gs,h.sym j i] at co
  exact co

theorem uniform_bound {A : Face → ℝ}
    (h : Dual (masks 4) Y) (hx : Stationary Y x)
    (hz : ∀ i, 0 ≤ z i) (supp : ∀ i, 0 < z i → 0 < x i)
    (total : ∑ i, z i = 4) (hmass : ∀ i, mass Y z i ≤ A i) (ha : ∀ i, A i ≤ 1)
    (inside : ∀ i j, 0 < Y i j → S i → S j → A i + A j ≤ 93/100)
    (outside : ∀ i j, 0 < Y i j → ¬(S i ∧ S j) → A i + A j ≤ 1473/1000 - Y i j) :
    bilinear x Y x ≤ 1/7 := by
  refine from_rows (r:=fun i => uniformRow (A i)) (θ:=1) (b:=1/20) h hx hz supp hmass
    zero_le_one (by norm_num) (by rw [total]; norm_num) (fun i => uniform_nn (ha i)) ?_ ?_
  · intro i
    rw [total]
    unfold uniformRow
    exact le_of_eq (by ring)
  intro i j hp le
  apply uniform_pair hp (geometry h hp le).1 (ha i) (ha j)
  by_cases e : S i ∧ S j
  · exact .inl (inside i j hp e.1 e.2)
  exact .inr (outside i j hp e)

private theorem second_not_leaf (h : Dual (masks 4) Y) {i j : Face}
    (hp : 0 < Y i j) (le : i.card ≤ j.card) : j.card ≠ 1 := by
  obtain ⟨k,hi,hj⟩ := h.present i j hp.ne'
  intro he
  have single (s : Face) (hk : s ∈ masks 4 k) (hs : s.card ≤ 1) : {k} = s :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hk).2) (by simpa using hs)
  have eq := (single i hi (le.trans he.le)).symm.trans (single j hj he.le)
  rw [eq] at hp
  exact hp.not_ge (h.diagonal _)

theorem adaptive_bound {Q : Face → ℝ} {D : ℝ}
    (h : Dual (masks 4) Y) (hx : Stationary Y x)
    (hz : ∀ i, 0 ≤ z i) (supp : ∀ i, 0 < z i → 0 < x i)
    (total : ∑ i, z i = 1) (hmass : ∀ i, mass Y z i ≤ Q i) (hd : 0 ≤ D)
    (card : ∀ i, S i → i.card = 2)
    (sq : ∀ i, S i → Q i ≤ 1/7-D)
    (leaf : ∀ i, i.card = 1 → Q i ≤ 1/7+9/10*D)
    (rest : ∀ i, ¬ S i → i.card ≠ 1 → Q i ≤ 1/7+4/10*D)
    (both : ∀ i j, ¬ S i → ¬ S j → i.card ≠ 1 → j.card ≠ 1 →
      51/100 ≤ Y i j → Q i+Q j ≤ 2/7-45/100*D)
    (mixed : ∀ i j, ¬ S i → ¬ S j → i.card = 1 → j.card ≠ 1 →
      51/100 ≤ Y i j → Q i+Q j ≤ 2/7)
    (large : ∀ i j, ¬ S i → ¬ S j → i.card = 1 → j.card ≠ 1 →
      56/100 ≤ Y i j → Q i+Q j ≤ 2/7-45/100*D) :
    bilinear x Y x ≤ 1/7 := by
  have better (i : Face) (hi : i.card ≠ 1) : Q i ≤ 1/7+4/10*D := by
    by_cases e : S i
    · linarith only [hd,sq _ e]
    exact rest _ e hi
  have all (i : Face) : Q i ≤ 1/7+9/10*D := by
    by_cases e : i.card = 1
    · exact leaf i e
    linarith only [hd,better _ e]
  refine from_rows (r:=fun i => adaptiveRow D (Q i)) (θ:=D) (b:=22/1000) h hx hz supp hmass
    hd (by norm_num) (by rw [total]; linarith only [hd])
    (fun i => adaptive_nn hd (all i)) ?_ ?_
  · intro i
    rw [total]
    unfold adaptiveRow
    exact le_of_eq (by ring)
  intro i j hp le
  have hj := second_not_leaf h hp le
  obtain ⟨floor,extra⟩ := geometry h hp le
  by_cases si : S i
  · exact adaptive_square hp floor hd (sq i si) (better j hj)
  by_cases sj : S j
  · by_cases hi : i.card = 1
    · exact (adaptive_singleton hp (extra hi (card j sj)) hd (sq j sj) (leaf i hi)).flip
    exact (adaptive_square hp floor hd (sq j sj) (better i hi)).flip
  apply adaptive_outside hp floor hd (all i) (better j hj)
  · intro h₁
    by_cases hi : i.card = 1
    · exact mixed i j si sj hi hj h₁
    linarith only [hd,both i j si sj hi hj h₁]
  intro h₂
  by_cases hi : i.card = 1
  · exact large i j si sj hi hj h₂
  exact both i j si sj hi hj (by linarith only [h₂])

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
