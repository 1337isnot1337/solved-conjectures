import Conjectures.ErdosFaudreeOrdmanMatchedScore

/-! The existing two-margin optimization supplies a fractional matching.
Symmetrize an optimal coupling, keep its positive-score cells and
recouple the remaining margins by a product. Optimality forces every
residual pair to have zero weight. -/

namespace ErdosFaudreeOrdmanRectangle.Matching
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {x r : I → ℝ} {p W : I → I → ℝ}

private theorem symmetric_optimum (hs : ∀ i j, W i j = W j i)
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    ∃ p ∈ feasible x x, (∀ i j, p i j = p j i) ∧ ∀ q ∈ feasible x x, score W q ≤ score W p := by
  obtain ⟨p,hp,best⟩ := optimum W hx hx sx sx
  let a (i j : I) := (p i j + p j i) / 2
  have row (i : I) : ∑ j, a i j = x i := by
    unfold a
    rw [← sum_div,sum_add_distrib,hp.2.1,hp.2.2]
    ring
  have ha (i j : I) : a i j = a j i := by unfold a; rw [add_comm]
  have flip : ∑ i, ∑ j, p j i * W i j = score W p := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hs i j]
  have eq : score W a = score W p := by
    simp only [score,a,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib]
    rw [flip]
    unfold score
    ring
  refine ⟨a,⟨fun i j => div_nonneg (add_nonneg (hp.1 _ _) (hp.1 _ _)) (by norm_num),
    row,fun j => ?_⟩,ha,fun q hq => (best q hq).trans_eq eq.symm⟩
  exact (sum_congr rfl fun i _ => ha i j).trans (row j)

private def fill (r : I → ℝ) (i j : I) := r i * r j / ∑ k, r k

private theorem fill_row (hr : ∀ i, 0 ≤ r i) (i : I) : ∑ j, fill r i j = r i := by
  unfold fill
  rw [← sum_div,← mul_sum]
  rcases (hr i).eq_or_lt with he|hp
  · simp [← he]
  exact mul_div_cancel_right₀ _ (hp.trans_le (single_le_sum (fun j _ => hr j) (mem_univ i))).ne'

private theorem fill_pos (hr : ∀ i, 0 ≤ r i) {i j : I} (hi : 0 < r i) (hj : 0 < r j) :
    0 < fill r i j :=
  div_pos (mul_pos hi hj) (hi.trans_le (single_le_sum (fun k _ => hr k) (mem_univ i)))

structure Split (W : I → I → ℝ) (x : I → ℝ) (p : I → I → ℝ) (r : I → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ p i j
  sym : ∀ i j, p i j = p j i
  high : ∀ i j, 0 < p i j → 0 < W i j
  rest : ∀ i, 0 ≤ r i
  margin : ∀ i, (∑ j, p i j) + r i = x i
  zero : ∀ k l, 0 < r k → 0 < r l → W k l = 0
  swap : ∀ i j k l, 0 < p i j → 0 < p k l → W i l + W k j ≤ W i j + W k l
  spare : ∀ i j k l, 0 < p i j → 0 < r k → 0 < r l → W i k + W j l ≤ W i j

theorem split_exists (hn : ∀ i j, 0 ≤ W i j) (hs : ∀ i j, W i j = W j i)
    (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) : ∃ p r, Split W x p r := by
  obtain ⟨q,hq,sym,best⟩ := symmetric_optimum hs hx sx
  let p (i j : I) := if 0 < W i j then q i j else 0
  let r (i : I) := x i - ∑ j, p i j
  have hp (i j : I) : 0 ≤ p i j := by unfold p; split <;> first | exact hq.1 i j | exact le_rfl
  have ps (i j : I) : p i j = p j i := by unfold p; rw [hs i j,sym i j]
  have pw (i j : I) (hp : 0 < p i j) : 0 < W i j := by
    by_contra h
    simp [p,h] at hp
  have hr (i : I) : 0 ≤ r i := by
    apply sub_nonneg.mpr
    refine (sum_le_sum (s:=univ) (g:=q i) ?_).trans_eq (hq.2.1 i)
    intro j _
    unfold p
    split
    · exact le_rfl
    exact hq.1 i j
  have hf (i j : I) : 0 ≤ fill r i j :=
    div_nonneg (mul_nonneg (hr i) (hr j)) (sum_nonneg fun k _ => hr k)
  let t (i j : I) := p i j + fill r i j
  have ht : t ∈ feasible x x := by
    have row (i : I) : ∑ j, t i j = x i := by
      simp only [t,sum_add_distrib,fill_row hr,r]
      ring
    refine ⟨fun i j => add_nonneg (hp i j) (hf i j),row,fun j => ?_⟩
    refine (sum_congr rfl ?_).trans (row j)
    intro i _
    unfold t fill
    rw [ps i j,mul_comm (r i)]
  have he : score W t = score W q + score W (fill r) := by
    unfold score
    simp only [t,add_mul,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rcases (hn i j).eq_or_lt with hz|h
    · rw [← hz,mul_zero,mul_zero]
    simp [p,h]
  have nz (i j : I) : 0 ≤ fill r i j * W i j := mul_nonneg (hf _ _) (hn _ _)
  have hz : score W (fill r) = 0 := by
    refine le_antisymm (by linarith [best t ht])
      (sum_nonneg fun i _ => sum_nonneg fun j _ => nz i j)
  have eq : score W t = score W q := by rw [he,hz,add_zero]
  have opt (f) (h : f ∈ feasible x x) := (best f h).trans_eq eq.symm
  have zero (k l : I) (hk : 0 < r k) (hl : 0 < r l) : W k l = 0 := by
    have hrow := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
      (s:=univ) fun j _ => nz i j)).mp hz k (mem_univ k)
    have cell := (sum_eq_zero_iff_of_nonneg (fun j _ => nz k j)).mp hrow l (mem_univ l)
    exact (mul_eq_zero.mp cell).resolve_left (fill_pos hr hk hl).ne'
  have pos (i j : I) (h : 0 < p i j) : 0 < t i j := add_pos_of_pos_of_nonneg h (hf i j)
  refine ⟨p,r,hp,ps,pw,hr,fun i => by unfold r; ring,zero,
    fun i j k l ij kl => exchange ht opt (pos i j ij) (pos k l kl),?_⟩
  intro i j k l hij hk hl
  have hlk : 0 < t l k := add_pos_of_nonneg_of_pos (hp l k) (fill_pos hr hl hk)
  have h := exchange ht opt (pos i j hij) hlk
  rwa [zero l k hl hk,add_zero,hs l j] at h

theorem Split.left (h : Split W x p r) {i j : I} (hp : 0 < p i j) : 0 < x i := by
  rw [← h.margin i]
  exact add_pos_of_pos_of_nonneg
    (hp.trans_le (single_le_sum (fun k _ => h.nn i k) (mem_univ j))) (h.rest i)

theorem Split.remaining (h : Split W x p r) {i : I} (hi : 0 < r i) : 0 < x i := by
  rw [← h.margin i]
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun j _ => h.nn i j) hi

variable {C : Type} {S : C → Finset I} {Y : I → I → ℝ} {s : Finset I}

/-- At most one of the two crossed matchings can contribute. -/
theorem Split.between_le (h : Split (bonus Y) x p r) (hd : Dual S Y)
    (cl : Clique S s) (hx : On s x) {i j k l : I} (ij : 0 < p i j) (kl : 0 < p k l) :
    between (bonus Y) i j k l ≤ bonus Y i j + bonus Y k l := by
  have ji : 0 < p j i := (h.sym i j) ▸ ij
  have lk : 0 < p l k := (h.sym k l) ▸ kl
  have mem {a b : I} (ha : 0 < p a b) := hx.mem a (h.left ha)
  have swap := h.swap i j l k ij lk
  rw [bonus_sym hd l j,bonus_sym hd l k] at swap
  unfold between
  rcases (bonus_nn Y i k).eq_or_lt with hik|hik
  · rcases (bonus_nn Y j l).eq_or_lt with hjl|hjl
    · have aux := h.swap i j k l ij kl
      rw [bonus_sym hd k j] at aux
      linarith
    have a := triangle hd (h.high j i ji) hjl (cl _ (mem ij) _ (mem lk))
    have b := triangle hd (h.high l k lk) (by rw [bonus_sym hd l j]; exact hjl)
      (cl _ (mem kl) _ (mem ji))
    rw [bonus_sym hd k j] at b
    linarith
  have a := triangle hd (h.high i j ij) hik (cl _ (mem ji) _ (mem kl))
  have b := triangle hd (h.high k l kl) (by rw [bonus_sym hd k i]; exact hik)
    (cl _ (mem lk) _ (mem ij))
  rw [bonus_sym hd l i] at b
  linarith

end
end ErdosFaudreeOrdmanRectangle.Matching
