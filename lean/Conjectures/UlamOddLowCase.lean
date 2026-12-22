import Conjectures.UlamOddApply
import Conjectures.UlamOddOrientationDefs
import Conjectures.UlamOddLossResult

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Low Duo

theorem low (hd : 2 ≤ d) (align : Align.Lemma d) : Case d false := by
  obtain ⟨c,pc,get⟩ := align (Low.budget d) (coeff d) (coeff_one d)
  let u : ℝ := 1+2*(d:ℝ)^2
  have pu : 0 < u := by unfold u; positivity
  refine ⟨min 1 (c/u),lt_min zero_lt_one (div_pos pc pu),min_le_left _ _,?_⟩
  filter_upwards [windows hd,removals hd,get] with n limits delete fit
  intro A B m t x a b left right hm et mid px cx _zero bound small
  have s := limits mid
  have pt := s.positive
  have pl := s.pl
  let h := ⌈x*t*log n/denom d n t⌉₊
  have hh : h ≤ Align.height n t := by
    apply Nat.ceil_mono
    rw [mul_assoc]
    exact (div_le_self (by positivity) (denom_one _ _ _)).trans
      (mul_le_of_le_one_left (by positivity) (cx.trans (min_le_left _ _)))
  have cost : x*t*log n*u ≤ c*t*log n := by
    rw [show x*t*log n*u = x*u*t*log n by ring]
    have j := (le_div_iff₀ pu).mp (cx.trans (min_le_right _ _))
    gcongr
  by_contra no
  obtain ⟨W,C,T,w,l,k,st⟩ := stop a b (by unfold arity; omega) s.pbig no
  have w' := w.trans (Nat.mul_le_mul_left _ hh)
  have l' := l.trans (Nat.mul_le_mul_left _ hh)
  have k' := k.trans (Nat.mul_le_mul_left _ hh)
  obtain ⟨ha,hb,f⟩ := delete mid et hm left right bound small W C w' k'
  have a' : Uniform (arity d) (avoid A W) := fun _ he => a _ (mem_avoid.mp he).1
  have b' : Uniform (arity d) (avoid B C) := fun _ he => b _ (mem_avoid.mp he).1
  have eq : (n:ℝ)^d*t^(d+1) = m := by rw [et,scale_pow s.pn]
  have hit := s.small_case a' b' (by rw [eq]; exact_mod_cast ha)
    (by rw [eq]; exact_mod_cast hb) f st l' hh cost rfl (fit mid)
  obtain ⟨F,sub,v,j,many⟩ := hit.symm
  exact no ⟨F,sub.trans (avoid_sub _ _),v,fun _ he => (mem_avoid.mp (j _ he)).1,many⟩

end
end Ulam.Odd
