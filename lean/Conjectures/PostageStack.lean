import Conjectures.PostageShape

namespace Postage.Lift
open Finset
noncomputable section

variable {h p q s k D H : ℕ} {V E : Type} [Fintype E] [DecidableEq E]
  {G : Board h V E} {a : E} {e : Fin h → V} {o : Fin h}

variable {L : V → Cell h E}

theorem Layout.total_stack (hl : Layout G o L) (a : E) (e : Fin h → V)
    (x : Col h E → ℝ) :
    ∑ r, ran (stack L o a e) x r = x none + ∑ i, x (first E i) := by
  simp only [stacked,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [sum_comm]
  simp only [hl.total,vec,first]

theorem Layout.port_stack (hl : Layout G o L) (he : Fits G a e)
    (x : Col h E → ℝ) (j : Fin h) :
    ran (stack L o a e) x (port a j) =
      if j = o then x none else x (first E j) := by
  rw [stacked]
  simp only [fun i => hl.select a (e i) i (he.1 i),vec,first,port,
    Option.some.injEq,Sum.inl.injEq,Prod.mk.injEq]
  by_cases hj : j = o <;> simp [hj]

theorem stack_blocks (L : V → Cell h E) (a : E) (e : Fin h → V)
    (x : Col h E → ℤ) (hx : x none = 0) :
    act (stack L o a e) x = ∑ i, act (L (e i)) (block x i) := by
  ext r
  simp [act,Fintype.sum_option,Fintype.sum_prod_type,stack,block,hx,Finset.sum_apply]

theorem stack_injective (hl : Layout G o L) (he : Fits G a e)
    (hs : ∀ (x y : Col h E → ℝ), ran (stack L o a e) x = ran (stack L o a e) y →
      (∀ i, x (first E i) = y (first E i)) → ∀ i z, x (some (i,some z)) = y (some (i,some z))) :
    Function.Injective (ran (stack L o a e)) := by
  intro x y hxy
  have hnone : x none = y none := by
    simpa only [hl.port_stack he,ite_true] using congrFun hxy (port a o)
  have hp (j : Fin h) (hj : j ≠ o) : x (first E j) = y (first E j) := by
    simpa [hl.port_stack he,hj] using congrFun hxy (port a j)
  have hu := hl.total_stack a e x
  rw [hxy,hl.total_stack,hnone,add_right_inj,← add_sum_erase _ _ (mem_univ o),
    ← add_sum_erase _ (fun i => x (first E i)) (mem_univ o)] at hu
  rw [sum_congr (s₂ := univ.erase o) rfl (fun j hj => hp j (mem_erase.mp hj).1),
    add_left_inj] at hu
  have hn (i : Fin h) : x (first E i) = y (first E i) := by
    by_cases hi : i = o
    · subst i
      exact hu.symm
    exact hp i hi
  funext t
  rcases t with (_|⟨i,_|z⟩)
  · exact hnone
  · exact hn i
  exact hs x y hxy hn i z

end
end Postage.Lift
