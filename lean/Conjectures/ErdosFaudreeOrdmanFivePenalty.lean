import Conjectures.ErdosFaudreeOrdmanMatchedScore

/-! Diagonal penalties for positive scores, with each penalty capped
at two. The list inequalities only require a single random group. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Matching
open scoped Classical
noncomputable section

variable {I C : Type} {S : C → Finset I} {Y : I → I → ℝ} {i j : I}

def penalty (Y : I → I → ℝ) (i : I) := min 2 (negative Y i i)

theorem penalty_le (Y : I → I → ℝ) (i : I) : penalty Y i ≤ 2 := min_le_left _ _

theorem penalty_raw (Y : I → I → ℝ) (i : I) : penalty Y i ≤ negative Y i i :=
  min_le_right _ _

theorem penalty_nn (Y : I → I → ℝ) (i : I) : 0 ≤ penalty Y i :=
  le_min (by norm_num) (le_max_left _ _)

theorem profile_penalty (h : Dual S Y) (hp : 0 < Y i j) :
    2*Y i j-1 ≤ penalty Y i ∧ Y i j-1/3 ≤ penalty Y i ∧
      4*Y i j-1 ≤ penalty Y i + penalty Y j := by
  obtain ⟨c,hi,hj⟩ := h.present i j hp.ne'
  have p (k l : I) (hk : k ∈ S c) (hl : l ∈ S c) :
      2*Y k l-1 ≤ penalty Y k ∧ Y k l-1/3 ≤ penalty Y k := by
    have e (a : Fin 3) : ![k,k,l] a ∈ S c := by fin_cases a <;> assumption
    have f (a : Fin 4) : ![k,k,k,l] a ∈ S c := by fin_cases a <;> assumption
    have h1 := h.profile _ ![k,k,l] (fun a b _ => ⟨c,e a,e b⟩)
    have h2 := h.profile _ ![k,k,k,l] (fun a b _ => ⟨c,f a,f b⟩)
    simp [Fin.sum_univ_succ] at h1 h2
    have nn : -Y k k ≤ negative Y k k := le_max_right _ _
    constructor <;> apply le_min <;> linarith [h.sym k l,h.entry k l]
  have a := p i j hi hj
  have b := p j i hj hi
  rw [h.sym j i] at b
  refine ⟨a.1,a.2,?_⟩
  have e (u : Fin 4) : ![i,i,j,j] u ∈ S c := by fin_cases u <;> assumption
  have p4 := h.profile _ ![i,i,j,j] (fun x y _ => ⟨c,e x,e y⟩)
  simp [Fin.sum_univ_succ] at p4
  have sum : 4*Y i j-1 ≤ negative Y i i + negative Y j j := by
    linarith only [p4,h.sym i j,show -Y i i ≤ negative Y i i from le_max_right _ _,
      show -Y j j ≤ negative Y j j from le_max_right _ _]
  rcases min_choice 2 (negative Y i i) with hi'|hi'
  · change penalty Y i = 2 at hi'
    linarith [b.1,h.entry i j]
  rcases min_choice 2 (negative Y j j) with hj'|hj'
  · change penalty Y j = 2 at hj'
    linarith [a.1,h.entry i j]
  rw [penalty,penalty,hi',hj']
  exact sum

variable [Fintype I]

def atom (i k : I) : ℝ := if k = i then 1 else 0

omit [Fintype I] in
private theorem atom_on {s : Finset I} (hi : i ∈ s) : On s (atom i) := by
  refine ⟨fun k => ?_,fun k hk => ?_⟩
  · unfold atom; split <;> norm_num
  have e : k = i := by by_contra hn; simp [atom,hn] at hk
  exact e ▸ hi

theorem atom_form (Y : I → I → ℝ) (i j : I) :
    bilinear (atom i) Y (atom j) = Y i j := by simp [bmass,mass,atom]

theorem one_group (h : Dual S Y) {s : Finset I} (cl : Clique S s) (hi : i ∈ s)
    {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (f : Fin n → I) (hf : ∀ k, f k ∈ s) :
    base Y f + 2*u*(∑ k, Y (f k) i) + u^2*Y i i ≤ 2 := by
  have he := (realized_zero h cl).free h cl (atom_on hi) hu
  rw [zero_add] at he
  have key := he n f hf
  rw [bscale,bscale',atom_form] at key
  have eq : cross Y f (u • atom i) = (∑ k, Y (f k) i) * u := by
    simp [cross,mass,atom,← sum_mul]
  rw [eq] at key
  linarith only [key]

private theorem single_bound (h : Dual S Y) (hp : 0 < Y i j) :
    (Y i j)^2 ≤ 2*negative Y i i := by
  obtain ⟨c,hi,hj⟩ := h.present i j hp.ne'
  have cl : Clique S (S c) := fun _ hu _ hv => ⟨c,hu,hv⟩
  have key := one_group h cl hi (by positivity : 0 ≤ 2/Y i j) ![j] (by
    intro k; fin_cases k; exact hj)
  simp [base,h.sym j i] at key
  field_simp at key
  linarith only [key,show -Y i i ≤ negative Y i i from le_max_right _ _]

private theorem raw_product (h : Dual S Y) (hp : 0 < Y i j) :
    (Y i j)^2 ≤ negative Y i i * negative Y j j := by
  obtain ⟨c,hi,hj⟩ := h.present i j hp.ne'
  have cl : Clique S (S c) := fun _ hu _ hv => ⟨c,hu,hv⟩
  have hh : 0 < negative Y i i := by linarith [single_bound h hp,sq_pos_of_pos hp]
  have u : On (S c) (Y i j • atom i + negative Y i i • atom j) := by
    constructor
    · intro k
      exact add_nonneg (mul_nonneg hp.le ((atom_on hi).nn k))
        (mul_nonneg hh.le ((atom_on hj).nn k))
    intro k hk
    by_contra hn
    have h1 : k ≠ i := by rintro rfl; contradiction
    have h2 : k ≠ j := by rintro rfl; contradiction
    simp [atom,h1,h2] at hk
  have key := u.nonpos h cl
  simp only [bleft,bright,bscale,bscale',atom_form,h.sym j i] at key
  have ei : Y i i = -negative Y i i := by rw [negative,max_eq_right
    (neg_nonneg.mpr (h.diagonal i)),neg_neg]
  have ej : Y j j = -negative Y j j := by rw [negative,max_eq_right
    (neg_nonneg.mpr (h.diagonal j)),neg_neg]
  rw [ei,ej] at key
  apply le_of_mul_le_mul_left _ hh
  linarith only [key]

theorem penalty_product (h : Dual S Y) (hp : 0 < Y i j) :
    (Y i j)^2 ≤ penalty Y i * penalty Y j := by
  have a := single_bound h hp
  have b := single_bound h ((h.sym i j) ▸ hp : 0 < Y j i)
  rw [h.sym j i] at b
  unfold penalty
  rcases min_choice 2 (negative Y i i) with hi|hi <;>
    rcases min_choice 2 (negative Y j j) with hj|hj <;> rw [hi,hj]
  · nlinarith [h.entry i j]
  · exact b
  · rw [mul_comm]; exact a
  exact raw_product h hp

theorem penalty_pos (h : Dual S Y) (hp : 0 < Y i j) : 0 < penalty Y i :=
  pos_of_mul_pos_left ((sq_pos_of_pos hp).trans_le (penalty_product h hp)) (penalty_nn _ _)

end
end ErdosFaudreeOrdmanRectangle.Five
