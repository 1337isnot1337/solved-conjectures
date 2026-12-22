import Conjectures.ErdosFaudreeOrdmanFourStarGram

/-! The residual squared norm is split over the ordered triples that
meet the mask in exactly two labels. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset Lift
noncomputable section

open Packing Allocation

def labelSize (s : Bool) : ℕ → ℝ
  | 1 => 1
  | 2 => 51627/100000
  | 3 => if s then 51350/100000 else 53100/100000
  | 4 => 1/2
  | _ => 0

def residual (s : Bool) (a : ℕ) : ℝ :=
  (1 - a * (labelSize s a)^2) / (commonTriples 4 a a a : ℝ)

def system (s : Bool) (i : Face) : Axis 4 → ℝ
  | .inl x => if x ∈ i then labelSize s i.card else 0
  | .inr (x,y,z) => triple i x y z * Real.sqrt (residual s i.card)

variable (s : Bool)

theorem system_nn (i : Face) (k : Axis 4) : 0 ≤ system s i k := by
  rcases k with x|⟨x,y,z⟩
  · have le : i.card ≤ 4 := card_le_univ i |>.trans (by simp)
    simp only [system]
    split
    · generalize i.card = a at *
      interval_cases a <;> cases s <;> norm_num [labelSize]
    · exact le_rfl
  have hf (a b c) : 0 ≤ flag i a b c := by unfold flag; split <;> norm_num
  exact mul_nonneg (add_nonneg (add_nonneg (hf _ _ _) (hf _ _ _))
    (hf _ _ _)) (Real.sqrt_nonneg _)

private theorem inside (i : Face) (x y z : Fin 4)
    (h : 0 < system s i (.inr (x,y,z))) :
    x ∈ i ∧ y ∈ i ∨ y ∈ i ∧ z ∈ i ∨ z ∈ i ∧ x ∈ i := by
  by_contra! no
  have hx : flag i x y z = 0 := ite_eq_right (fun a => no.1 a.1 a.2.1)
  have hy : flag i y z x = 0 := ite_eq_right (fun a => no.2.1 a.1 a.2.1)
  have hz : flag i z x y = 0 := ite_eq_right (fun a => no.2.2 a.1 a.2.1)
  simp [system, triple, hx, hy, hz] at h

theorem system_clique (i j : Face) (k : Axis 4)
    (h : 0 < system s i k) (m : 0 < system s j k) : meet (masks 4) i j := by
  simp only [meet, masks, mem_filter, mem_univ, true_and]
  rcases k with x|⟨x,y,z⟩
  · refine ⟨x,?_,?_⟩
    · by_contra n; simp [system,n] at h
    · by_contra n; simp [system,n] at m
  have hi := inside s i _ _ _ h
  have hj := inside s j _ _ _ m
  rcases hi with h1|h1|h1 <;> rcases hj with h2|h2|h2 <;>
    first | exact ⟨x,by tauto,by tauto⟩ | exact ⟨y,by tauto,by tauto⟩ | exact ⟨z,by tauto,by tauto⟩

def starDot (a b d : ℕ) : ℝ :=
  d * (labelSize s a * labelSize s b) +
    (commonTriples 4 a b d : ℝ) * (Real.sqrt (residual s a) * Real.sqrt (residual s b))

theorem system_gram (i j : Face) :
    gram (system s) i j = starDot s i.card j.card (i ∩ j).card := by
  have eql (x : Fin 4) : system s i (.inl x) * system s j (.inl x) =
      if x ∈ i ∩ j then labelSize s i.card * labelSize s j.card else 0 := by
    simp only [system, mem_inter]
    split_ifs <;> first | ring1 | tauto
  have eqt (x y z : Fin 4) : system s i (.inr (x,y,z)) * system s j (.inr (x,y,z)) =
      triple i x y z * triple j x y z *
        (Real.sqrt (residual s i.card) * Real.sqrt (residual s j.card)) := by
    simp only [system]
    ring
  rw [gram, Fintype.sum_sum_type]
  simp only [eql, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, Fintype.sum_prod_type,
    eqt, ← sum_mul]
  have hc := triple_count i j
  unfold count3 at hc
  rw [hc, starDot]

private theorem residual_nn (a : ℕ) (ha : a ≤ 4) : 0 ≤ residual s a := by
  interval_cases a <;> cases s <;> norm_num [residual,commonTriples,labelSize]

theorem system_coordinates : Coordinates (masks 4) (system s) := by
  refine ⟨system_nn s, system_clique s, fun i => ?_⟩
  rw [system_gram,inter_self,starDot,Real.mul_self_sqrt (residual_nn s i.card
    (card_le_univ i |>.trans (by simp)))]
  have le : i.card ≤ 4 := card_le_univ i |>.trans (by simp)
  generalize i.card = a at *
  interval_cases a <;> cases s <;> norm_num [residual,commonTriples,labelSize]

private theorem pay {u x y z : ℝ} (hy : 0 ≤ y)
    (h : u ≤ 100000*x ∨ 0 < y ∧ ((u/100000 - x)/y)^2 ≤ z) :
    u ≤ 100000 * (x + y * Real.sqrt z) := by
  rcases h with hu|⟨hp,hz⟩
  · linarith [mul_nonneg hy (Real.sqrt_nonneg z)]
  have e := (div_le_iff₀ hp).mp (Real.le_sqrt_of_sq_le hz)
  linarith

set_option maxHeartbeats 800000 in
private theorem pair (a b d : ℕ) (hd : 1 ≤ d) (hda : d ≤ a) (hab : a ≤ b)
    (hb : b ≤ 4) (hu : a+b ≤ 4+d) (hn : d ≠ a ∨ d ≠ b) :
    (starGram s a b d : ℝ) ≤ 100000 * starDot s a b d := by
  have ha : 1 ≤ a := by omega
  have hm : a ≤ 3 := by omega
  rw [starDot, ← Real.sqrt_mul (residual_nn s a (by omega))]
  interval_cases a <;> interval_cases b <;> interval_cases d <;> try omega
  all_goals cases s <;> apply pay <;> norm_num [starGram,labelSize,residual,commonTriples]

theorem star_lower {i j : Face} (h : meet (masks 4) i j) (ne : i ≠ j) (le : i.card ≤ j.card) :
    (starGram s i.card j.card (i ∩ j).card : ℝ) ≤ 100000 * gram (system s) i j := by
  rw [system_gram]
  simp only [meet,masks,mem_filter,mem_univ,true_and] at h
  obtain ⟨k,hi,hj⟩ := h
  have hd : 1 ≤ (i ∩ j).card := card_pos.mpr ⟨k,mem_inter.mpr ⟨hi,hj⟩⟩
  have hc (a : Face) : a.card ≤ 4 := card_le_univ a |>.trans (by simp)
  refine pair s _ _ _ hd (card_le_card inter_subset_left) le (hc j) ?_ ?_
  · have eq := card_union_add_card_inter i j
    have := hc (i ∪ j)
    omega
  · by_contra! he
    exact ne ((eq_of_subset_of_card_le inter_subset_left he.1.ge).symm.trans
      (eq_of_subset_of_card_le inter_subset_right he.2.ge))

theorem star_coordinates (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d) (hp : 0 < c+d) :
    ∃ v : Face → StarAxis → ℝ, Coordinates (masks 4) v ∧
      ∀ i j : Face, meet (masks 4) i j → i ≠ j → i.card ≤ j.card →
        c*(starGram true i.card j.card (i∩j).card : ℝ) +
        d*(starGram false i.card j.card (i∩j).card : ℝ) ≤ (c+d)*100000*gram v i j := by
  let v (i : Face) : StarAxis → ℝ :=
    Sum.elim (fun a => Real.sqrt (c/(c+d)) * system true i a)
      (fun a => Real.sqrt (d/(c+d)) * system false i a)
  have eq (i j : Face) : (c+d) * gram v i j =
      c * gram (system true) i j + d * gram (system false) i j := by
    rw [gram, Fintype.sum_sum_type]
    simp only [v,Sum.elim_inl,Sum.elim_inr,mul_mul_mul_comm (Real.sqrt _) _
      (Real.sqrt _),Real.mul_self_sqrt (div_nonneg hc hp.le),
      Real.mul_self_sqrt (div_nonneg hd hp.le), ← mul_sum, gram]
    field_simp
  refine ⟨v,⟨?_,?_,?_⟩,?_⟩
  · rintro i (k|k)
    · exact mul_nonneg (Real.sqrt_nonneg _) (system_nn true i k)
    · exact mul_nonneg (Real.sqrt_nonneg _) (system_nn false i k)
  · rintro i j (k|k) u w
    · exact system_clique true i j k
        (pos_of_mul_pos_right u (Real.sqrt_nonneg _))
        (pos_of_mul_pos_right w (Real.sqrt_nonneg _))
    · exact system_clique false i j k
        (pos_of_mul_pos_right u (Real.sqrt_nonneg _))
        (pos_of_mul_pos_right w (Real.sqrt_nonneg _))
  · intro i
    apply le_of_mul_le_mul_left _ hp
    rw [eq, mul_one]
    exact add_le_add (mul_le_of_le_one_right hc ((system_coordinates true).norm i))
      (mul_le_of_le_one_right hd ((system_coordinates false).norm i))
  intro i j meet ne le
  linarith only [eq i j,mul_le_mul_of_nonneg_left (star_lower true meet ne le) hc,
    mul_le_mul_of_nonneg_left (star_lower false meet ne le) hd]

end
end ErdosFaudreeOrdmanRectangle.Four
