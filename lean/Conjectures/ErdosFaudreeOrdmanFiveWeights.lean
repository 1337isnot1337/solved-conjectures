import Conjectures.ErdosFaudreeOrdmanFiveCounts
import Conjectures.ErdosFaudreeOrdmanFiveLocal

/-! A positive test vector for each selected group. For centers of size
two or four we can use the larger error on every doubleton–triple pair,
even when these neighbors only share a single label. -/

namespace ErdosFaudreeOrdmanRectangle.Five
open Finset Lift Packing Allocation
open scoped Classical
noncomputable section

def rate (a : ℕ) (h : ℝ) (b d : ℕ) : ℝ :=
  if a = 3 then
    if h < 1/6 then (if b = 3 ∧ d = 3 then 3/7 else 0)
    else if b = 2 ∧ d = 2 then 25/1000 else
      if b = 3 ∧ d = 3 then 150/1000 else 265/1000
  else if b+d = 5 then 200/1000 else 80/1000

def weight (a b : ℕ) : ℝ := if a = 3 ∧ b = 2 then 85 else 100

def errors (i : Face) (h : ℝ) (j k : Face) : ℝ :=
  if j = k then 0 else rate i.card h j.card k.card

def test (i : Face) (c : Label) (k : Face) : ℝ :=
  if k ∈ cluster i c then weight i.card k.card else 0

theorem rate_nn (a : ℕ) (h : ℝ) (b d : ℕ) : 0 ≤ rate a h b d := by
  unfold rate
  split_ifs <;> norm_num

theorem errors_cost (i : Face) (h : ℝ) : Cost (errors i h) where
  sym j k := by simp only [errors,rate,eq_comm (a:=j) (b:=k),and_comm,add_comm]
  nn j k := by unfold errors; split; exacts [le_rfl,rate_nn _ _ _ _]

theorem test_nn (i : Face) (c : Label) (j : Face) : 0 ≤ test i c j := by
  unfold test weight
  split_ifs <;> norm_num

variable {i j : Face} {c : Label}

private theorem full_row (h : ℝ) (hj : j ∈ cluster i c) :
    ∑ k ∈ cluster i c, rate i.card h j.card k.card * weight i.card k.card ≤
      (1 + rate i.card h j.card j.card) * weight i.card j.card := by
  rw [by_size (fun d => rate i.card h j.card d * weight i.card d)]
  have hs := (edge_sizes (mem_cluster.mp hj).1).2
  rcases counts hj with ⟨a,b,d,e⟩|⟨a,b,d,e⟩|⟨a,b,d,e⟩|⟨a,b,d,e⟩
  · have z : j.card = 2 ∨ j.card = 3 ∨ j.card = 4 := by omega
    rcases z with r|r|r <;> norm_num [rate,weight,a,r] <;> linarith
  · have z : j.card = 3 ∨ j.card = 4 := by omega
    rcases z with r|r <;> norm_num [rate,weight,a,r] <;> linarith
  · have z : j.card = 2 ∨ j.card = 3 := by omega
    by_cases f : h < 1/6 <;> rcases z with r|r <;> norm_num [rate,weight,a,r,f] <;> linarith
  have r : j.card = 2 := by omega
  norm_num [rate,weight,a,r]
  linarith

theorem test_bound (h : ℝ) (j : Face) (hj : j ∈ cluster i c) :
    0 < test i c j ∧ mass (errors i h) (test i c) j ≤ test i c j := by
  rw [test,ite_eq_left hj]
  constructor
  · unfold weight; split <;> norm_num
  have eq : mass (errors i h) (test i c) j =
      ∑ k ∈ cluster i c, errors i h j k * weight i.card k.card := by
    simp [mass,test,mul_ite]
  rw [eq]
  let f (k : Face) := rate i.card h j.card k.card * weight i.card k.card
  have off : (∑ k ∈ cluster i c, errors i h j k * weight i.card k.card) =
      (∑ k ∈ cluster i c, f k) - f j := by
    rw [← sum_erase_eq_sub hj]
    rw [← sum_erase_add _ _ hj]
    simp only [errors,ite_true,zero_mul,add_zero]
    exact sum_congr rfl fun k hk => by rw [ite_eq_right (ne_of_mem_erase hk).symm]
  rw [off]
  unfold f
  linarith only [full_row h hj]

end
end ErdosFaudreeOrdmanRectangle.Five
