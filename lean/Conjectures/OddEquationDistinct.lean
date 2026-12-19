import Conjectures.OddEquationLaw

/-! A positive solution with pairwise distinct coordinates. -/
namespace OddEquation
open Finset
noncomputable section

def pair {I : Type} [DecidableEq I] (v : I → ℝ) (i j k : I) :=
  (if k = i then v j else 0) - (if k = j then v i else 0)

theorem pair_Q {I : Type} [DecidableEq I] {v : I → ℝ} (hv : RationalVec v)
    (i j : I) : RationalVec (pair v i j) :=
  fun _ => ((hv j).ite Q.zero).sub ((hv i).ite Q.zero)

theorem pair_sum {I : Type} [Fintype I] [DecidableEq I] (u v : I → ℝ) (i j : I) :
    ∑ k, u k * pair v i j k = u i*v j - u j*v i := by
  simp only [pair,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  simp

namespace Law
variable (e : Law)

theorem third (i j : e.I) : ∃ k, k ≠ i ∧ k ≠ j := by
  have hn : ((univ.erase i).erase j).Nonempty := by
    rw [← Finset.card_pos]
    have hl := e.lower
    have ht : (univ.erase i).card ≤ ((univ.erase i).erase j).card + 1 := by
      by_cases h : j ∈ univ.erase i
      · rw [card_erase_of_mem h]; omega
      · rw [erase_eq_of_notMem h];omega
    rw [e.erase_card] at ht
    omega
  obtain ⟨k,hk⟩ := hn
  exact ⟨k,(mem_erase.mp (mem_erase.mp hk).2).1,(mem_erase.mp hk).1⟩

theorem distinct_vector :
    ∃ x : e.I → ℝ, (RationalVec x ∧ form e.a x = 0) ∧
      (∀ i, 0 < x i) ∧ Function.Injective x := by
  let aff := fun x => RationalVec x ∧ form e.a x = 0
  let good := fun x : e.I → ℝ => ∀ i, 0 < x i
  let D := fun p : e.I × e.I => fun x : e.I → ℝ => x p.1 - x p.2
  have ha : ∀ x y t, aff x → aff y → Q t → aff (blend x y t) := by
    intro x y t hx hy ht
    exact ⟨rational_blend hx.1 hy.1 ht, by rw [form_blend,hx.2,hy.2];ring⟩
  have hg : ∀ x y, good x → Near (good ∘ blend x y) := by
    intro x y hx
    exact Near.all (F:=fun i t => 0 < x i+t*(y i-x i)) fun i => Near.pos (hx i) _
  have hd : ∀ p x y t, D p (blend x y t) = D p x+t*(D p y-D p x) := by
    intro p x y t;unfold D blend;ring
  obtain ⟨x,hx,h,h'⟩ := avoid aff good D ha hg hd e.pos_vector
  refine ⟨x,hx,h,?_⟩
  intro i j he
  by_contra hij
  obtain ⟨k,hki,hkj⟩ := e.third i j
  let v : e.I → ℝ := fun i => e.a i
  have hy : aff (pair v i k) := by
    refine ⟨pair_Q (fun i => Q.int _) _ _,?_⟩
    change ∑ j, v j * pair v i k j = 0
    rw [pair_sum,mul_comm,sub_self]
  have hu := h' (i,j) (sub_eq_zero.mpr he) _ hy
  exact e.nonzero k (by simpa [D,pair,v,hki.symm,hkj.symm,Ne.symm hij] using hu)

end Law
end
end OddEquation
