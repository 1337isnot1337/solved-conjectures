import Conjectures.SumCurveCurve

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

def flag (A : Finset ℤ) (a : ℤ) (i : ℕ) : ℝ :=
  if (i:ℤ) + a ∈ A then 1 else 0

def marks (A : Finset ℤ) := flag A 1

def double (A : Finset ℤ) := A.image (fun x => x+x)

theorem flag_nonneg (A : Finset ℤ) (a : ℤ) (i : ℕ) : 0 ≤ flag A a i := by
  unfold flag
  split <;> norm_num

theorem flag_total {a : ℤ} (ha : ∀ x ∈ A, a ≤ x ∧ x < n+a) :
    total n (flag A a) = A.card := by
  have hc : ((range n).filter (fun i : ℕ => (i:ℤ) + a ∈ A)).card = A.card := by
    apply card_bij (fun (i : ℕ) _ => (i:ℤ) + a)
    · exact fun _ hi => (mem_filter.mp hi).2
    · intro i _ j _ hij
      omega
    intro x hx
    have := ha x hx
    refine ⟨(x-a).toNat,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,by omega⟩
    rwa [show (((x-a).toNat:ℕ):ℤ) + a = x by omega]
  simp only [total,flag,← sum_filter,sum_const,nsmul_eq_mul,mul_one,hc]

theorem Inside.marks_profile (ha : Inside n A) : Profile n (marks A) := by
  refine ⟨flag_nonneg _ _,fun i hi => ?_⟩
  have h : (i:ℤ) + 1 ∉ A := fun hh => by
    have := mem_Icc.mp (ha hh)
    omega
  exact ite_eq_right h

theorem Inside.total_marks (ha : Inside n A) : total n (marks A) = A.card := by
  apply flag_total
  intro x hx
  have := mem_Icc.mp (ha hx)
  omega

theorem Inside.total_sums (ha : Inside n A) : total (2*n) (flag (sums A) 2) = (sums A).card := by
  apply flag_total
  intro z hz
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hz
  have hx := mem_Icc.mp (ha (mem_product.mp hp).1)
  have hy := mem_Icc.mp (ha (mem_product.mp hp).2)
  omega

theorem Inside.total_double (ha : Inside n A) : total (2*n) (flag (double A) 2) ≤ A.card := by
  rw [flag_total]
  · exact_mod_cast (card_image_le (f:=fun x : ℤ => x+x) (s:=A))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have := mem_Icc.mp (ha hx)
  omega

end
end SumCurve
