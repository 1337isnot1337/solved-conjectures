import Conjectures.FourierPlanesBasic

/-! The two ordered products from a and b are equal and nonzero,
so the zero autocorrelation supplies a second unordered pair. -/

namespace FourierDim.Planes
open Finset
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
variable {a b x y : G}

theorem different (ne : a ≠ b) : a+b ≠ 0 := by
  intro h
  exact ne (add_right_cancel (h.trans (Pairs.twice b).symm))

theorem disjoint (ne : a ≠ b) (ax : a ≠ x) (bx : b ≠ x) (eq : x+y = a+b) :
    separate (a,b,x,y) := by
  have xy : x ≠ y := by
    rintro rfl
    exact different ne (eq.symm.trans (Pairs.twice _))
  have ay : a ≠ y := by
    rintro rfl
    exact bx (add_right_cancel ((add_comm b a).trans eq.symm))
  have by' : b ≠ y := by
    rintro rfl
    exact ax (add_right_cancel eq.symm)
  exact ⟨ne,ax,ay,bx,by',xy⟩

variable [DecidableEq G] [Fintype G]
variable {f : G → ℝ}

theorem second (corr : ∀ t : G, t ≠ 0 → ∑ u, f u * f (u+t) = 0)
    (ha : a ∈ Pairs.support f) (hb : b ∈ Pairs.support f) (ne : a ≠ b) :
    ∃ x ∈ Pairs.support f, ∃ y ∈ Pairs.support f, separate (a,b,x,y) ∧ x+y = a+b := by
  have ex : ∃ x, a ≠ x ∧ b ≠ x ∧ f x * f (x+(a+b)) ≠ 0 := by
    by_contra bad
    have cut : (∑ x ∈ ({a,b} : Finset G), f x * f (x+(a+b))) =
        ∑ x, f x * f (x+(a+b)) := by
      refine sum_subset (subset_univ _) ?_
      intro x _ hx
      by_contra hit
      exact bad ⟨x,fun e => hx (by rw [← e]; simp),fun e => hx (by rw [← e]; simp),hit⟩
    have ba : b+(a+b) = a := by rw [add_comm b,Pairs.flip]
    have zero := cut.trans (corr _ (different ne))
    rw [sum_pair ne,Pairs.drop_two,ba] at zero
    have prod := mul_ne_zero (mem_filter.mp ha).2 (mem_filter.mp hb).2
    exact prod (by linarith only [zero])
  obtain ⟨x,ax,bx,hit⟩ := ex
  have eq := Pairs.drop_two x (a+b)
  exact ⟨x,mem_filter.mpr ⟨mem_univ _,left_ne_zero_of_mul hit⟩,
    x+(a+b),mem_filter.mpr ⟨mem_univ _,right_ne_zero_of_mul hit⟩,disjoint ne ax bx eq,eq⟩

end
end FourierDim.Planes
