import Conjectures.OddEquationSelection

/-! A nonconstant knot at generic centers is a copy of a chosen face. -/
namespace OddEquation
open Finset
noncomputable section

variable {B : Type} {E : B → Law} {e : Law} {s : Choice E e} {c : B}

/-- The test and the block agree up to a scaling and reordering. -/
structure Match {B : Type} {E : B → Law} {e : Law} (s : Choice E e) (c : B)
    extends Selection (e:=e) s c where
  top : s m = .inl true
  factor : ℝ
  nz : factor ≠ 0
  pivot_eq : (e.a m:ℝ) = factor * ((E c).a (E c).pivot:ℝ)
  match_eq : ∀ l, (e.a (j l):ℝ) = factor * (E c).normal l

namespace Selection
variable (p : Selection (e:=e) s c)

theorem score_sum (x : Center E → ℝ) : score e.a s x =
    (e.a p.m:ℝ) * base x (s p.m) + ∑ l, (e.a (p.j l):ℝ) * x ⟨c,l⟩ := by
  rw [score,form,← add_sum_erase _ _ (mem_univ p.m),← p.image_eq,sum_image p.inj.injOn]
  simp only [Function.comp_apply,p.assign,base]

variable [DecidableEq B] {z : Center E → ℝ}

include p in
theorem matching (hz : faces E z) (hs : score e.a s z = 0)
    {t : ℝ} (ht : t ≠ 0) (h : ∀ j, grouped e.a s ⟨c,j⟩ = t * (E c).normal j) :
    Nonempty (Match (e:=e) s c) := by
  have he (l : (E c).Label) : (e.a (p.j l):ℝ) = t * (E c).normal l :=
    (group_at (a:=e.a) (p.assign l) p.mark_inj).symm.trans (h l)
  have hv : (e.a p.m:ℝ) * base z (s p.m) = t * ((E c).a (E c).pivot:ℝ) := by
    rw [p.score_sum] at hs
    simp_rw [he,mul_assoc t] at hs
    rw [← mul_sum,hz.2] at hs
    linarith
  have htop : s p.m = .inl true := by
    have hne := mul_ne_zero ht ((E c).nonzero (E c).pivot)
    have hend := p.endpt
    cases h' : s p.m with
    | inl b =>
      cases b
      · rw [h'] at hv
        change (e.a p.m:ℝ) * 0 = _ at hv
        rw [mul_zero] at hv
        exact (hne hv.symm).elim
      · rfl
    | inr g => rw [h'] at hend; contradiction
  rw [htop,base,ite_eq_left rfl,mul_one] at hv
  exact ⟨⟨p,htop,t,ht,hv,he⟩⟩

end Selection

theorem canonical (E : B → Law) (b : B) :
    ∃ s : Choice E (E b), Nonempty (Match (e:=E b) s b) := by
  let e := E b
  let s : Choice E (E b) := fun i => if h : i ≠ e.pivot then .inr ⟨b,⟨i,h⟩⟩ else .inl true
  have ht : s e.pivot = .inl true := by simp [s]
  have he : univ.image (Subtype.val : e.Label → e.I) = univ.erase e.pivot := by
    ext i; simp
  let p : Selection (e:=E b) s b :=
    ⟨e.pivot,Subtype.val,Subtype.val_injective,he,fun l => by simp [s]; exact l.property,by rw [ht];rfl⟩
  exact ⟨s,⟨⟨p,ht,1,one_ne_zero,(one_mul _).symm,fun _ => (one_mul _).symm⟩⟩⟩

end
end OddEquation
