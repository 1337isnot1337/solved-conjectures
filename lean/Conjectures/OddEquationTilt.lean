import Conjectures.OddEquationMatch

/-! A single rational displacement rule for all blocks. -/
namespace OddEquation
open Finset
noncomputable section

variable {B : Type} {E : B → Law} {e : Law} {s : Choice E e} {c : B}

def tilt (E : B → Law) (k : ℕ) (η : ℝ) (v : Center E) : ℝ :=
  -align (E v.1).a (E v.1).pivot v.2.val * (k-η)

def moved (z : Center E → ℝ) (k : ℕ) (η ρ : ℝ) (v : Center E) : ℝ :=
  z v + ρ * tilt E k η v

namespace Match
variable (p : Match (e:=e) s c)

theorem aligned (l : (E c).Label) :
    align e.a p.m (p.j l) = align (E c).a (E c).pivot l.val := by
  unfold align
  rw [p.pivot_eq,p.match_eq,prod_dir p.nz ((E c).nonzero _),prod_dir p.nz ((E c).normal_ne _),
    mul_mul_mul_comm,dir_self,one_mul]
  rfl

include p in
theorem at_face {z : Center E → ℝ} (hz : faces E z) : score e.a s z = 0 := by
  rw [p.toSelection.score_sum,p.top,p.pivot_eq]
  simp_rw [p.match_eq,mul_assoc p.factor]
  rw [← mul_sum,hz.2]
  simp [base]

theorem tilt_sum (k : ℕ) (η : ℝ) :
    ∑ l, (e.a (p.j l):ℝ) * tilt E k η ⟨c,l⟩ =
      -(dir (e.a p.m) * ((k:ℝ)-η) * mass e.a (univ.erase p.m)) := by
  rw [mass,← p.image_eq,sum_image p.inj.injOn, mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro l _
  change (e.a (p.j l):ℝ) * (-align (E c).a (E c).pivot l.val * (k-η)) = _
  rw [← p.aligned,align]
  have h := dir_apply (e.a (p.j l))
  linear_combination -dir (e.a p.m) * ((k:ℝ)-η) * h

theorem at_moved {z : Center E → ℝ} (hz : faces E z) (k : ℕ) (η ρ : ℝ) :
    score e.a s (moved z k η ρ) = push k e.a (univ.erase p.m) p.m η ρ := by
  have h := p.at_face hz
  rw [p.toSelection.score_sum,p.top] at h ⊢
  have he : ∀ l, (e.a (p.j l):ℝ) * moved z k η ρ ⟨c,l⟩ =
      (e.a (p.j l):ℝ)*z ⟨c,l⟩ + ρ*((e.a (p.j l):ℝ)*tilt E k η ⟨c,l⟩) :=
    fun l => by unfold moved;ring
  simp_rw [he]
  rw [sum_add_distrib,← mul_sum,p.tilt_sum,push]
  simp only [base] at h ⊢
  linear_combination h

end Match
end
end OddEquation
