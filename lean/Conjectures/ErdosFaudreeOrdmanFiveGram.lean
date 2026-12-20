import Conjectures.ErdosFaudreeOrdmanFiveEntries
import Conjectures.ErdosFaudreeOrdmanPackGram

/-! Coordinates for the five-label star calculation. The squared
coordinates are integers in units of 1/36000. Each unordered triple
is represented in six orders. The two tables give lower bounds on
the scalar products in units of 1/10^8. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing
noncomputable section

private def labelRoot : ℕ → ℕ → ℕ
  | 1, 1 => 100000000
  | 1, 2 => 54772255
  | 1, 3 => 45276925
  | 1, 4 => 45825756
  | 1, 5 => 44721359
  | 2, 2 => 30000000
  | 2, 3 => 24799193
  | 2, 4 => 25099800
  | 2, 5 => 24494897
  | 3, 3 => 20500000
  | 3, 4 => 20748493
  | 3, 5 => 20248456
  | 4, 4 => 21000000
  | 4, 5 => 20493901
  | 5, 5 => 20000000
  | _, _ => 0

private def tripleRoot : ℕ → ℕ → ℕ
  | 2, 2 => 13333333
  | 2, 3 => 9249624
  | 2, 4 => 5962847
  | 3, 3 => 6416666
  | 3, 4 => 4136557
  | 4, 4 => 2666666
  | _, _ => 0

def dot (a b d : ℕ) : ℕ :=
  d * labelRoot (min a b) (max a b) +
    commonTriples 5 a b d * tripleRoot (min a b) (max a b) / 6

def angles (L T : ℕ → ℝ) (i : Face) : Axis 5 → ℝ
  | .inl c => if c ∈ i then L i.card else 0
  | .inr (x,y,z) => triple i x y z * T i.card

theorem angles_gram (L T : ℕ → ℝ) (i j : Face) :
    gram (angles L T) i j =
      (↑(i ∩ j).card * (L i.card * L j.card) +
        ↑(commonTriples 5 i.card j.card (i ∩ j).card) * (T i.card * T j.card)) := by
  have labels (c : Fin 5) : angles L T i (.inl c) * angles L T j (.inl c) =
      if c ∈ i ∩ j then L i.card * L j.card else 0 := by
    simp only [angles,mem_inter]
    split_ifs <;> first | ring1 | tauto
  have triples (x y z : Fin 5) :
      angles L T i (.inr (x,y,z)) * angles L T j (.inr (x,y,z)) =
      triple i x y z * triple j x y z * (T i.card * T j.card) := by
    simp only [angles]
    ring
  rw [gram,Fintype.sum_sum_type]
  simp only [labels,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,Fintype.sum_prod_type,
    triples,← sum_mul]
  have hc := triple_count i j
  unfold count3 at hc
  rw [hc]

theorem angles_nn {L T : ℕ → ℝ} (hl : ∀ a, 0 ≤ L a) (ht : ∀ a, 0 ≤ T a)
    (i : Face) (s : Axis 5) : 0 ≤ angles L T i s := by
  rcases s with x | ⟨x,y,z⟩
  · simp only [angles]
    split
    · exact hl _
    exact le_rfl
  have hf (a b c) : 0 ≤ flag i a b c := by unfold flag; split <;> norm_num
  exact mul_nonneg (add_nonneg (add_nonneg (hf _ _ _) (hf _ _ _)) (hf _ _ _)) (ht _)

private theorem inside {L T : ℕ → ℝ} (i : Face) (x y z : Fin 5)
    (h : 0 < angles L T i (.inr (x,y,z))) :
    x ∈ i ∧ y ∈ i ∨ y ∈ i ∧ z ∈ i ∨ z ∈ i ∧ x ∈ i := by
  by_contra! no
  have hx : flag i x y z = 0 := ite_eq_right (fun a => no.1 a.1 a.2.1)
  have hy : flag i y z x = 0 := ite_eq_right (fun a => no.2.1 a.1 a.2.1)
  have hz : flag i z x y = 0 := ite_eq_right (fun a => no.2.2 a.1 a.2.1)
  simp [angles,triple,hx,hy,hz] at h

theorem angles_clique (L T : ℕ → ℝ) (i j : Face) (s : Axis 5)
    (h : 0 < angles L T i s) (k : 0 < angles L T j s) : meet (masks 5) i j := by
  simp only [meet,masks,mem_filter,mem_univ,true_and]
  rcases s with x | ⟨x,y,z⟩
  · refine ⟨x,?_,?_⟩
    · by_contra n; simp [angles,n] at h
    · by_contra n; simp [angles,n] at k
  have hi := inside i _ _ _ h
  have hj := inside j _ _ _ k
  rcases hi with h1|h1|h1 <;> rcases hj with h2|h2|h2 <;>
    first | exact ⟨x,by tauto,by tauto⟩ | exact ⟨y,by tauto,by tauto⟩ | exact ⟨z,by tauto,by tauto⟩

private def l : ℕ → ℕ
  | 1 => 36000
  | 2 => 10800
  | 3 => 7380
  | 4 => 7560
  | 5 => 7200
  | _ => 0

private def t : ℕ → ℕ
  | 2 => 800
  | 3 => 385
  | 4 => 160
  | _ => 0

def star := angles (fun a => Real.sqrt ((l a:ℝ)/36000)) (fun a => Real.sqrt ((t a:ℝ)/36000))

theorem star_data : Allocation.Coordinates (masks 5) star := by
  refine ⟨angles_nn (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _),
    angles_clique _ _,?_⟩
  intro i
  have table : ∀ a ∈ range 6, a*l a + commonTriples 5 a a a * t a ≤ 36000 := by decide +kernel
  have size : i.card ≤ 5 := by simpa using card_le_univ i
  have h : (i.card:ℝ)*l i.card + (commonTriples 5 i.card i.card i.card:ℝ)*t i.card ≤ 36000 :=
    by exact_mod_cast table i.card (mem_range.mpr (by omega))
  rw [star,angles_gram,inter_self,← pow_two,← pow_two,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  linarith

private theorem root_lower {m n z p : ℕ} (h : (z*36000)^2 ≤ p^2*m*n) :
    (z:ℝ) ≤ p * (Real.sqrt ((m:ℝ)/36000) * Real.sqrt ((n:ℝ)/36000)) := by
  have hk : ((z:ℝ)*36000)^2 ≤ (p:ℝ)^2*m*n := by exact_mod_cast h
  have he : (z:ℝ)^2 ≤ (p * (Real.sqrt ((m:ℝ)/36000) * Real.sqrt ((n:ℝ)/36000)))^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [hk]
  exact le_of_sq_le_sq he (by positivity)

theorem dot_le (i j : Face) :
    (dot i.card j.card (i ∩ j).card : ℝ) ≤ 10^8 * gram star i j := by
  have table : ∀ a ∈ range 6, ∀ b ∈ range 6,
      (labelRoot (min a b) (max a b) * 36000)^2 ≤ 100000000^2*l a*l b ∧
      (tripleRoot (min a b) (max a b) * 36000)^2 ≤ 600000000^2*t a*t b := by decide +kernel
  have sm (x : Face) : x.card ∈ range 6 := mem_range.mpr (by
    have hu : x.card ≤ 5 := by simpa using card_le_univ x
    omega)
  obtain ⟨hl,ht⟩ := table _ (sm i) _ (sm j)
  have h1 := mul_le_mul_of_nonneg_left (root_lower hl) (Nat.cast_nonneg (α:=ℝ) (i ∩ j).card)
  let u := commonTriples 5 i.card j.card (i ∩ j).card
  let z := tripleRoot (min i.card j.card) (max i.card j.card)
  have h2 := mul_le_mul_of_nonneg_left (root_lower ht) (Nat.cast_nonneg (α:=ℝ) u)
  have h3 : 6*(↑(u*z/6) : ℝ) ≤ (u:ℝ)*z := by exact_mod_cast Nat.mul_div_le (u*z) 6
  rw [star,angles_gram,dot,Nat.cast_add,Nat.cast_mul]
  unfold z u at *
  push_cast at h1 h2
  linarith only [h1,h2,h3]

end
end ErdosFaudreeOrdmanRectangle.Five
