import Conjectures.MooreRouteDefs

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d t : ℕ} {x y a b : V}

theorem defect_add (diam : G.ediam ≤ ↑(3:ℕ)) (x y : V) :
    defect G x y + 1 = (ball G 3 x y).card :=
  Nat.sub_add_cancel (diam_one_le diam x y)

theorem defect_row (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑(3:ℕ)) (x : V) :
    ∑ y, defect G x y = M d 3 - Fintype.card V := by
  have eq : ∑ y, (defect G x y + 1) = M d 3 := by
    simp_rw [defect_add diam]
    exact volume_regular reg 3 x
  simp [sum_add_distrib] at eq
  omega

theorem defect_eq (diam : G.ediam ≤ ↑(3:ℕ)) (x y : V) :
    defect G x y + 1 = (ball G 2 x y).card + w G x y := by
  rw [defect_add diam,w_eq,ball_step G 2]

theorem pool_size (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    (pool G x).card = ∑ y, if 2 ≤ w G x y then w G x y else 0 := by
  rw [card_eq_sum_card_fiberwise (f:=fun p : (V × V) × V => p.2) (t:=univ)
    (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro y _
  split
  next hy =>
    unfold w
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · rintro ⟨⟨a,b⟩,u⟩ hp
      obtain ⟨h,e⟩ := mem_filter.mp hp
      subst y
      exact (mem_pool.mp h).1
    · intro p hp q hq e
      exact Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
    · rintro ⟨a,b⟩ hp
      exact ⟨((a,b),y),mem_filter.mpr ⟨mem_pool.mpr ⟨hp,hy⟩,rfl⟩,rfl⟩
  next hy =>
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨⟨a,b⟩,u⟩ hp
    obtain ⟨h,e⟩ := mem_filter.mp hp
    subst y
    exact hy (mem_pool.mp h).2

theorem pool_bound (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑(3:ℕ)) (x : V) :
    (pool G x).card ≤ 2*(M d 3 - Fintype.card V) := by
  rw [pool_size,← defect_row reg diam x,mul_sum]
  apply sum_le_sum
  intro y _
  have eq := defect_eq diam x y
  split <;> omega

theorem list_bound {I : Type} {X : Finset I} {S : Finset V} {T : ℕ} (f : I → V)
    (h : ∀ v ∈ S, T ≤ (X.filter fun p => f p = v).card) :
    S.card*T ≤ X.card := by
  rw [card_eq_sum_card_fiberwise (f:=f) (t:=univ)
    (fun _ _ => mem_univ _)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun _ _ _ => Nat.zero_le _))
  simpa only [sum_const,smul_eq_mul] using sum_le_sum h

theorem L_bound (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑(3:ℕ)) (t : ℕ) (x : V) :
    (L G t x).card*t^2 ≤ 2*(M d 3 - Fintype.card V) :=
  le_trans (list_bound (fun p : (V × V) × V => p.1.1) (fun _ ha => mem_L.mp ha))
    (pool_bound reg diam x)

theorem R_bound (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑(3:ℕ)) (t : ℕ) (x : V) :
    (R G t x).card*t ≤ 2*(M d 3 - Fintype.card V) :=
  le_trans (list_bound (fun p : (V × V) × V => p.1.2) (fun _ hb => mem_R.mp hb))
    (pool_bound reg diam x)

end
end MooreGap.Route
